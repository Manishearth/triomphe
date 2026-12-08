use alloc::alloc::{handle_alloc_error, Global, Layout};
use alloc::boxed::Box;
use alloc::vec::Vec;
use core::alloc::Allocator;
use core::convert::TryFrom;
use core::iter::FromIterator;
use core::marker::PhantomData;
use core::mem::{self, ManuallyDrop, MaybeUninit};
use core::ops::{Deref, DerefMut};
use core::ptr::{self, addr_of_mut};

#[cfg(feature = "serde")]
use serde::{Deserialize, Serialize};

use crate::iterator_as_exact_size_iterator::IteratorAsExactSizeIterator;
use crate::{mdref, AllocError, HeaderSlice};

use super::{Arc, ArcInner};

/// An `Arc` that is known to be uniquely owned
///
/// When `Arc`s are constructed, they are known to be
/// uniquely owned. In such a case it is safe to mutate
/// the contents of the `Arc`. Normally, one would just handle
/// this by mutating the data on the stack before allocating the
/// `Arc`, however it's possible the data is large or unsized
/// and you need to heap-allocate it earlier in such a way
/// that it can be freely converted into a regular `Arc` once you're
/// done.
///
/// `UniqueArc` exists for this purpose, when constructed it performs
/// the same allocations necessary for an `Arc`, however it allows mutable access.
/// Once the mutation is finished, you can call `.shareable()` and get a regular `Arc`
/// out of it.
///
/// ```rust
/// # use triomphe::UniqueArc;
/// let data = [1, 2, 3, 4, 5];
/// let mut x = UniqueArc::new(data);
/// x[4] = 7; // mutate!
/// let y = x.shareable(); // y is an Arc<T>
/// ```
#[repr(transparent)]
pub struct UniqueArc<T: ?Sized, A: Allocator = Global>(Arc<T, A>);

// Uniquene ownership means that we can support weaker bounds than `T: Send + Sync`.
// Thus, these impls can follow the precedent of std's `Box`, not `Arc`.
unsafe impl<T: ?Sized + Send, A: Allocator + Send> Send for UniqueArc<T, A> {}
unsafe impl<T: ?Sized + Sync, A: Allocator + Sync> Sync for UniqueArc<T, A> {}

impl<T> UniqueArc<T> {
    #[inline]
    /// Construct a new UniqueArc
    pub fn new(data: T) -> Self {
        UniqueArc(Arc::new(data))
    }

    /// Fallible version of [`UniqueArc::new`].
    ///
    /// Returns `Err(AllocError)` instead of aborting on allocation failure.
    #[inline]
    pub fn try_new(data: T) -> Result<Self, AllocError> {
        Arc::try_new(data).map(UniqueArc)
    }

    /// Construct an uninitialized arc
    #[inline]
    pub fn new_uninit() -> UniqueArc<MaybeUninit<T>> {
        UniqueArc::new_uninit_in(Global)
    }

    /// Fallible version of [`UniqueArc::new_uninit`].
    ///
    /// Returns `Err(AllocError)` instead of aborting on allocation failure.
    #[inline]
    pub fn try_new_uninit() -> Result<UniqueArc<MaybeUninit<T>>, AllocError> {
        UniqueArc::try_new_uninit_in(Global)
    }

    // Only implemented for `Global`: freeing via `Box::from_raw` assumes the global
    // allocator. Supporting a custom allocator means moving it out of the `ArcInner`
    // before deallocating; that is deferred to a follow-up PR.
    /// Gets the inner value of the unique arc
    pub fn into_inner(this: Self) -> T {
        // Wrap the Arc in a `ManuallyDrop` so that its drop routine never runs
        let this = ManuallyDrop::new(this.0);
        debug_assert!(
            this.is_unique(),
            "attempted to call `.into_inner()` on a `UniqueArc` with a non-zero ref count",
        );

        // Safety: We have exclusive access to the inner data and the
        //         arc will not perform its drop routine since we've
        //         wrapped it in a `ManuallyDrop`
        unsafe { Box::from_raw(this.ptr()).data }
    }
}

impl<T, A: Allocator> UniqueArc<T, A> {
    /// Construct a new `UniqueArc` using the provided allocator.
    #[inline]
    pub fn new_in(data: T, allocator: A) -> Self {
        UniqueArc(Arc::new_in(data, allocator))
    }

    /// Fallible version of [`UniqueArc::new_in`].
    ///
    /// Returns `Err(AllocError)` instead of aborting on allocation failure.
    #[inline]
    pub fn try_new_in(data: T, allocator: A) -> Result<Self, AllocError> {
        Arc::try_new_in(data, allocator).map(UniqueArc)
    }

    /// Construct an uninitialized arc using the provided allocator.
    #[inline]
    pub fn new_uninit_in(allocator: A) -> UniqueArc<MaybeUninit<T>, A> {
        match Self::try_new_uninit_in(allocator) {
            Ok(arc) => arc,
            Err(AllocError) => handle_alloc_error(Layout::new::<ArcInner<MaybeUninit<T>, A>>()),
        }
    }

    /// Fallible version of [`UniqueArc::new_uninit_in`].
    ///
    /// Returns `Err(AllocError)` instead of aborting on allocation failure.
    #[inline]
    pub fn try_new_uninit_in(allocator: A) -> Result<UniqueArc<MaybeUninit<T>, A>, AllocError> {
        // Safety: the closure only changes the type of the pointer, and the layout is
        // that of `MaybeUninit<T>`, which needs no initialization.
        let inner = unsafe {
            Arc::<MaybeUninit<T>, A>::try_allocate_for_layout_in(
                Layout::new::<MaybeUninit<T>>(),
                allocator,
                |mem| mem as *mut ArcInner<MaybeUninit<T>, A>,
            )?
        };

        Ok(UniqueArc(Arc {
            p: inner,
            phantom: PhantomData,
        }))
    }
}

impl<T: ?Sized, A: Allocator> UniqueArc<T, A> {
    /// Convert to a shareable `Arc<T>` once we're done mutating it
    #[inline]
    pub const fn shareable(self) -> Arc<T, A> {
        let this = ManuallyDrop::new(self);
        // Safety: UniqueArc isn't drop, just the inner Arc is
        unsafe { mem::transmute_copy(&mdref(&this).0) }
    }

    /// Creates a new [`UniqueArc`] from the given [`Arc`].
    ///
    /// An unchecked alternative to `Arc::try_unique()`
    ///
    /// # Safety
    ///
    /// The given `Arc` must have a reference count of exactly one
    ///
    pub(crate) unsafe fn from_arc(arc: Arc<T, A>) -> Self {
        debug_assert_eq!(Arc::count(&arc), 1);
        Self(arc)
    }

    /// Creates a new `&mut `[`UniqueArc`] from the given `&mut `[`Arc`].
    ///
    /// An unchecked alternative to `Arc::try_as_unique()`
    ///
    /// # Safety
    ///
    /// The given `Arc` must have a reference count of exactly one
    pub(crate) unsafe fn from_arc_ref(arc: &mut Arc<T, A>) -> &mut Self {
        unsafe {
            debug_assert_eq!(Arc::count(arc), 1);

            // Safety: caller guarantees that `arc` is unique,
            //         `UniqueArc` is `repr(transparent)`
            &mut *(arc as *mut Arc<T, A> as *mut UniqueArc<T, A>)
        }
    }
}

impl<T, A: Allocator> UniqueArc<MaybeUninit<T>, A> {
    /// Calls `MaybeUninit::write` on the contained value.
    pub fn write(&mut self, val: T) -> &mut T {
        unsafe {
            // Casting *mut MaybeUninit<T> -> *mut T is always fine
            let ptr = self.as_mut_ptr() as *mut T;

            // Safety: We have exclusive access to the inner data
            ptr.write(val);

            // Safety: the pointer was just written to
            &mut *ptr
        }
    }

    /// Obtain a mutable pointer to the stored `MaybeUninit<T>`.
    pub const fn as_mut_ptr(&mut self) -> *mut MaybeUninit<T> {
        unsafe { addr_of_mut!((*self.0.ptr()).data) }
    }

    /// Convert to an initialized Arc.
    ///
    /// # Safety
    ///
    /// This function is equivalent to `MaybeUninit::assume_init` and has the
    /// same safety requirements. You are responsible for ensuring that the `T`
    /// has actually been initialized before calling this method.
    #[inline]
    pub const unsafe fn assume_init(this: Self) -> UniqueArc<T, A> {
        let this = ManuallyDrop::new(this);
        UniqueArc(Arc {
            p: mdref(&this).0.p.cast(),
            phantom: PhantomData,
        })
    }
}

impl<T> UniqueArc<[MaybeUninit<T>]> {
    /// Create a `UniqueArc` containing an array `[MaybeUninit<T>]` of `len`.
    pub fn new_uninit_slice(len: usize) -> Self {
        Self::new_uninit_slice_in(len, Global)
    }

    /// Fallible version of [`UniqueArc::new_uninit_slice`].
    ///
    /// Returns `Err(AllocError)` instead of aborting on allocation failure.
    pub fn try_new_uninit_slice(len: usize) -> Result<Self, AllocError> {
        Self::try_new_uninit_slice_in(len, Global)
    }
}

impl<T, A: Allocator> UniqueArc<[MaybeUninit<T>], A> {
    /// Create a `UniqueArc` containing an array `[MaybeUninit<T>]` of `len`, using the
    /// provided allocator.
    pub fn new_uninit_slice_in(len: usize, allocator: A) -> Self {
        // Safety (although no unsafe is required):
        // - `ArcInner` is properly allocated and initialized.
        //   - `()` and `[MaybeUninit<T>]` do not require special initialization
        // - The `Arc` is just created and so -- unique.
        let arc: Arc<HeaderSlice<(), [MaybeUninit<T>]>, A> =
            UniqueArc::from_header_and_uninit_slice_in((), len, allocator).0;
        UniqueArc(arc.into())
    }

    /// Fallible version of [`UniqueArc::new_uninit_slice_in`].
    ///
    /// Returns `Err(AllocError)` instead of aborting on allocation failure.
    pub fn try_new_uninit_slice_in(len: usize, allocator: A) -> Result<Self, AllocError> {
        let arc: Arc<HeaderSlice<(), [MaybeUninit<T>]>, A> =
            UniqueArc::try_from_header_and_uninit_slice_in((), len, allocator)?.0;
        Ok(UniqueArc(arc.into()))
    }

    /// # Safety
    ///
    /// Must initialize all fields before calling this function.
    #[inline]
    pub const unsafe fn assume_init_slice(this: Self) -> UniqueArc<[T], A> {
        unsafe { UniqueArc(this.shareable().assume_init()) }
    }
}

impl<H, T> UniqueArc<HeaderSlice<H, [MaybeUninit<T>]>> {
    /// Creates an Arc for a HeaderSlice using the given header struct and allocated space
    /// for an uninitialized slice of length `len`.
    #[inline]
    pub fn from_header_and_uninit_slice(header: H, len: usize) -> Self {
        Self::from_header_and_uninit_slice_in(header, len, Global)
    }

    /// Fallible version of [`UniqueArc::from_header_and_uninit_slice`].
    ///
    /// Returns `Err(AllocError)` instead of aborting on allocation failure.
    #[inline]
    pub fn try_from_header_and_uninit_slice(header: H, len: usize) -> Result<Self, AllocError> {
        Self::try_from_header_and_uninit_slice_in(header, len, Global)
    }
}

impl<H, T, A: Allocator> UniqueArc<HeaderSlice<H, [MaybeUninit<T>]>, A> {
    /// Version of [`UniqueArc::from_header_and_uninit_slice`] that allocates with
    /// `allocator`.
    #[inline]
    pub fn from_header_and_uninit_slice_in(header: H, len: usize, allocator: A) -> Self {
        let inner = Arc::<HeaderSlice<H, [MaybeUninit<T>]>, A>::allocate_for_header_and_slice_in(
            len, allocator,
        );

        unsafe {
            // Safety: inner is a valid pointer, so this can't go out of bounds
            let dst = addr_of_mut!((*inner.as_ptr()).data.header);

            // Safety: `dst` is valid for writes (just allocated)
            ptr::write(dst, header);
        }

        // Safety: ptr is valid & the inner structure is initialized.
        // We wrote the header above and the slice can stay uninitialized as it's [MaybeUninit<T>]
        Self(Arc {
            p: inner,
            phantom: PhantomData,
        })
    }

    /// Fallible version of [`UniqueArc::from_header_and_uninit_slice_in`].
    ///
    /// Returns `Err(AllocError)` instead of aborting on allocation failure.
    #[inline]
    pub fn try_from_header_and_uninit_slice_in(
        header: H,
        len: usize,
        allocator: A,
    ) -> Result<Self, AllocError> {
        let inner =
            Arc::<HeaderSlice<H, [MaybeUninit<T>]>, A>::try_allocate_for_header_and_slice_in(
                len, allocator,
            )?;

        unsafe {
            // Safety: inner is a valid pointer, so this can't go out of bounds
            let dst = addr_of_mut!((*inner.as_ptr()).data.header);

            // Safety: `dst` is valid for writes (just allocated)
            ptr::write(dst, header);
        }

        // Safety: ptr is valid & the inner structure is initialized.
        // We wrote the header above and the slice can stay uninitialized as it's [MaybeUninit<T>]
        Ok(Self(Arc {
            p: inner,
            phantom: PhantomData,
        }))
    }

    /// # Safety
    ///
    /// Must initialize all fields before calling this function.
    #[inline]
    pub const unsafe fn assume_init_slice_with_header(self) -> UniqueArc<HeaderSlice<H, [T]>, A> {
        unsafe { core::mem::transmute(self) }
    }
}

impl<T: ?Sized, A: Allocator> TryFrom<Arc<T, A>> for UniqueArc<T, A> {
    type Error = Arc<T, A>;

    fn try_from(arc: Arc<T, A>) -> Result<Self, Self::Error> {
        Arc::try_unique(arc)
    }
}

impl<T: ?Sized, A: Allocator> Deref for UniqueArc<T, A> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        &self.0
    }
}

#[cfg(feature = "stable_deref_trait")]
unsafe impl<T: ?Sized, A: Allocator> stable_deref_trait::StableDeref for UniqueArc<T, A> {}

impl<T: ?Sized, A: Allocator> DerefMut for UniqueArc<T, A> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        // We know this to be uniquely owned
        unsafe { &mut (*self.0.ptr()).data }
    }
}

impl<A> FromIterator<A> for UniqueArc<[A]> {
    fn from_iter<T: IntoIterator<Item = A>>(iter: T) -> Self {
        let iter = iter.into_iter();
        let (lower, upper) = iter.size_hint();
        let arc: Arc<[A]> = if Some(lower) == upper {
            let iter = IteratorAsExactSizeIterator::new(iter);
            Arc::from_header_and_iter((), iter).into()
        } else {
            let vec = iter.collect::<Vec<_>>();
            Arc::from(vec)
        };
        // Safety: We just created an `Arc`, so it's unique.
        unsafe { UniqueArc::from_arc(arc) }
    }
}

// Safety:
// This leverages the correctness of Arc's CoerciblePtr impl. Additionally, we must ensure that
// this can not be used to violate the safety invariants of UniqueArc, which require that we can not
// duplicate the Arc, such that replace_ptr returns a valid instance. This holds since it consumes
// a unique owner of the contained ArcInner.
#[cfg(feature = "unsize")]
unsafe impl<T, U: ?Sized, A: Allocator> unsize::CoerciblePtr<U> for UniqueArc<T, A> {
    type Pointee = T;
    type Output = UniqueArc<U, A>;

    fn as_sized_ptr(&mut self) -> *mut T {
        // Dispatch to the contained field.
        unsize::CoerciblePtr::<U>::as_sized_ptr(&mut self.0)
    }

    unsafe fn replace_ptr(self, new: *mut U) -> UniqueArc<U, A> {
        unsafe {
            // Dispatch to the contained field, work around conflict of destructuring and Drop.
            let inner = ManuallyDrop::new(self);
            UniqueArc(ptr::read(&inner.0).replace_ptr(new))
        }
    }
}

#[cfg(feature = "serde")]
impl<'de, T: Deserialize<'de>> Deserialize<'de> for UniqueArc<T> {
    fn deserialize<D>(deserializer: D) -> Result<UniqueArc<T>, D::Error>
    where
        D: ::serde::de::Deserializer<'de>,
    {
        T::deserialize(deserializer).map(UniqueArc::new)
    }
}

#[cfg(feature = "serde")]
impl<T: Serialize> Serialize for UniqueArc<T> {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: ::serde::ser::Serializer,
    {
        (**self).serialize(serializer)
    }
}

#[cfg(test)]
mod tests {
    use crate::{Arc, HeaderSliceWithLengthUnchecked, HeaderWithLength, UniqueArc};
    use core::{convert::TryFrom, mem::MaybeUninit};

    #[test]
    fn unique_into_inner() {
        let unique = UniqueArc::new(10u64);
        assert_eq!(UniqueArc::into_inner(unique), 10);
    }

    #[test]
    fn try_new() {
        let unique = UniqueArc::try_new(10u64).unwrap();
        assert_eq!(UniqueArc::into_inner(unique), 10);
    }

    #[test]
    fn try_new_uninit() {
        let mut arc: UniqueArc<MaybeUninit<_>> = UniqueArc::try_new_uninit().unwrap();
        arc.write(999);

        let arc = unsafe { UniqueArc::assume_init(arc) };
        assert_eq!(*arc, 999);
    }

    #[test]
    fn try_new_uninit_slice() {
        let mut arc: UniqueArc<[MaybeUninit<u16>]> = UniqueArc::try_new_uninit_slice(3).unwrap();
        arc.fill(MaybeUninit::new(2));
        let arc = unsafe { UniqueArc::assume_init_slice(arc) }.shareable();
        assert_eq!(&*arc, [2, 2, 2]);
    }

    #[test]
    fn try_from_header_and_uninit_slice() {
        let mut uarc: UniqueArc<HeaderSliceWithLengthUnchecked<u8, MaybeUninit<u16>>> =
            UniqueArc::try_from_header_and_uninit_slice(HeaderWithLength::new(1, 3), 3).unwrap();
        uarc.slice.fill(MaybeUninit::new(2));
        let arc = unsafe { uarc.assume_init_slice_with_header() }.shareable();
        assert_eq!(arc.header.header, 1);
        assert_eq!(&arc.slice, [2, 2, 2]);
    }

    #[test]
    fn try_from_arc() {
        let x = Arc::new(10_000);
        let y = x.clone();

        assert!(UniqueArc::try_from(x).is_err());
        assert_eq!(
            UniqueArc::into_inner(UniqueArc::try_from(y).unwrap()),
            10_000,
        );
    }

    #[test]
    #[allow(deprecated)]
    fn maybeuninit_smoke() {
        let mut arc: UniqueArc<MaybeUninit<_>> = UniqueArc::new_uninit();
        arc.write(999);

        let arc = unsafe { UniqueArc::assume_init(arc) };
        assert_eq!(*arc, 999);
    }

    #[test]
    fn from_header_and_uninit_slice() {
        let mut uarc: UniqueArc<HeaderSliceWithLengthUnchecked<u8, MaybeUninit<u16>>> =
            UniqueArc::from_header_and_uninit_slice(HeaderWithLength::new(1, 3), 3);
        uarc.slice.fill(MaybeUninit::new(2));
        let arc = unsafe { uarc.assume_init_slice_with_header() }.shareable();
        assert!(arc.is_unique());
        // Using clone to that the layout generated in new_uninit_slice is compatible
        // with ArcInner.
        let arcs = [
            arc.clone(),
            arc.clone(),
            arc.clone(),
            arc.clone(),
            arc.clone(),
        ];
        // Similar for ThinArc
        let thin = Arc::into_thin(arc.clone());
        assert_eq!(7, Arc::count(&arc));
        // If the layout is not compatible, then the data might be corrupted.
        assert_eq!(arc.header.header, 1);
        assert_eq!(&arc.slice, [2, 2, 2]);
        assert_eq!(thin.header.header, 1);
        assert_eq!(&thin.slice, [2, 2, 2]);

        // Drop the arcs and check the count and the content to
        // make sure it isn't corrupted.
        drop(arcs);
        drop(thin);
        assert!(arc.is_unique());
        assert_eq!(arc.header.header, 1);
        assert_eq!(&arc.slice, [2, 2, 2]);
    }

    #[test]
    fn custom_allocator() {
        use crate::test_alloc::{CountingAllocator, Counts};

        let counts = Counts::default();
        let alloc = CountingAllocator(&counts);

        let mut unique = Arc::try_unique(Arc::new_in(1, alloc)).unwrap();
        *unique += 1;
        let shared = unique.shareable();
        let unique = UniqueArc::try_from(shared).unwrap();
        assert_eq!(*unique, 2);
        drop(unique);

        let unique = Arc::into_unique(Arc::new_in(3, alloc)).unwrap();
        drop(unique);

        let mut shared = Arc::new_in(4, alloc);
        let other = shared.clone();
        **Arc::make_unique(&mut shared) += 1;
        assert_eq!((*shared, *other), (5, 4));
        drop(other);
        assert!(Arc::get_unique(&mut shared).is_some());
        drop(shared);

        let uninit = Arc::try_unique(Arc::new_in(MaybeUninit::new(6), alloc)).unwrap();
        assert_eq!(*unsafe { UniqueArc::assume_init(uninit) }, 6);

        assert_eq!(counts.get(), (5, 5));
    }

    #[test]
    fn custom_allocator_constructors() {
        use crate::test_alloc::{CountingAllocator, Counts};
        use crate::HeaderSlice;

        type UninitSlice = [MaybeUninit<u16>];
        // A `u8` header before `u32` elements forces padding between the header and the
        // slice, so a wrong slice offset reads or writes the wrong bytes.
        type UninitHeaderSlice = HeaderSlice<u8, [MaybeUninit<u32>]>;

        // `CountingAllocator` is over-aligned and stored in `ArcInner`, so `data` is not at
        // its `Global` offset; pointer math that ignores the allocator breaks here.
        let counts = Counts::default();
        let alloc = CountingAllocator(&counts);

        let mut unique = UniqueArc::new_in(1, alloc);
        *unique += 1;
        assert_eq!(*unique.shareable(), 2);
        assert_eq!(*UniqueArc::try_new_in(3, alloc).unwrap(), 3);

        let mut uninit = UniqueArc::<u64, _>::new_uninit_in(alloc);
        uninit.write(4);
        assert_eq!(*unsafe { UniqueArc::assume_init(uninit) }, 4);
        let mut uninit = UniqueArc::<u64, _>::try_new_uninit_in(alloc).unwrap();
        uninit.write(5);
        assert_eq!(*unsafe { UniqueArc::assume_init(uninit) }, 5);

        let mut slice = UniqueArc::<UninitSlice, _>::new_uninit_slice_in(3, alloc);
        for (i, x) in slice.iter_mut().enumerate() {
            x.write(i as u16);
        }
        assert_eq!(*unsafe { UniqueArc::assume_init_slice(slice) }, [0, 1, 2]);
        // An empty slice still allocates the `ArcInner` header, so it must be freed too.
        let slice = UniqueArc::<UninitSlice, _>::try_new_uninit_slice_in(0, alloc).unwrap();
        assert!(unsafe { UniqueArc::assume_init_slice(slice) }.is_empty());

        let mut hs =
            UniqueArc::<UninitHeaderSlice, _>::from_header_and_uninit_slice_in(6, 2, alloc);
        hs.slice[0].write(7);
        hs.slice[1].write(8);
        let hs = unsafe { hs.assume_init_slice_with_header() };
        assert_eq!((hs.header, &hs.slice), (6, &[7, 8][..]));
        // Shadowing `hs` below would not drop this one, so free it before the final count.
        drop(hs);

        let mut hs =
            UniqueArc::<UninitHeaderSlice, _>::try_from_header_and_uninit_slice_in(9, 1, alloc)
                .unwrap();
        hs.slice[0].write(10);
        let hs = unsafe { hs.assume_init_slice_with_header() };
        assert_eq!((hs.header, &hs.slice), (9, &[10][..]));
        drop(hs);

        // One allocation per constructor above, and every one was freed through `alloc`.
        assert_eq!(counts.get(), (8, 8));
    }
}
