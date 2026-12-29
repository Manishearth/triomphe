use alloc::alloc::Global;
use core::alloc::Allocator;
use core::cmp::Ordering;
use core::ffi::c_void;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::iter::{ExactSizeIterator, Iterator};
use core::marker::PhantomData;
use core::mem::ManuallyDrop;
use core::ops::Deref;
use core::panic::{RefUnwindSafe, UnwindSafe};
use core::ptr;

use super::{Arc, ArcInner, HeaderSlice, HeaderSliceWithLengthProtected, HeaderWithLength};
use crate::header::HeaderSliceWithLengthUnchecked;
use crate::{mdref, AllocError};

type ThinArcInner<H, T, A> = ArcInner<HeaderSlice<HeaderWithLength<H>, [T; 0]>, A>;

/// A "thin" `Arc` containing dynamically sized data
///
/// This is functionally equivalent to `Arc<(H, [T])>`
///
/// When you create an `Arc` containing a dynamically sized type
/// like `HeaderSlice<H, [T]>`, the `Arc` is represented on the stack
/// as a "fat pointer", where the length of the slice is stored
/// alongside the `Arc`'s pointer. In some situations you may wish to
/// have a thin pointer instead, perhaps for FFI compatibility
/// or space efficiency.
///
/// Note that we use `[T; 0]` in order to have the right alignment for `T`.
///
/// `ThinArc` solves this by storing the length in the allocation itself,
/// via `HeaderSliceWithLengthProtected`.
#[repr(transparent)]
pub struct ThinArc<H, T, A: Allocator = Global> {
    // We can pointer-cast between this target type
    // of `ArcInner<HeaderSlice<HeaderWithLength<H>, [T; 0]>`
    // and the types
    // `ArcInner<HeaderSliceWithLengthProtected<H, T>>` and
    // `ArcInner<HeaderSliceWithLengthUnchecked<H, T>>` (= `ArcInner<HeaderSlice<HeaderWithLength<H>, [T]>>`).
    // [By adding appropriate length metadata to the pointer.]
    // All types involved are #[repr(C)] or #[repr(transparent)], to ensure the safety of such casts
    // (in particular `HeaderSlice`, `HeaderWithLength`, `HeaderSliceWithLengthProtected`).
    //
    // The safe API of `ThinArc` ensures that the length in the `HeaderWithLength`
    // corretcly set - or verified - upon creation of a `ThinArc` and can't be modified
    // to fall out of sync with the true slice length for this value & allocation.
    ptr: ptr::NonNull<ThinArcInner<H, T, A>>,
    phantom: PhantomData<(H, T)>,
}

unsafe impl<H: Sync + Send, T: Sync + Send, A: Allocator + Send + Sync> Send for ThinArc<H, T, A> {}
unsafe impl<H: Sync + Send, T: Sync + Send, A: Allocator + Send + Sync> Sync for ThinArc<H, T, A> {}

impl<H: RefUnwindSafe, T: RefUnwindSafe, A: Allocator + RefUnwindSafe> UnwindSafe
    for ThinArc<H, T, A>
{
}

// Synthesize a fat pointer from a thin pointer.
//
// See the comment around the analogous operation in from_header_and_iter.
#[inline]
const fn thin_to_thick<H, T, A: Allocator>(
    arc: &ThinArc<H, T, A>,
) -> *mut ArcInner<HeaderSliceWithLengthProtected<H, T>, A> {
    let thin = arc.ptr.as_ptr();
    let len = unsafe { (*thin).data.header.length };
    let fake_slice = ptr::slice_from_raw_parts_mut(thin as *mut T, len);

    fake_slice as *mut ArcInner<HeaderSliceWithLengthProtected<H, T>, A>
}

impl<H, T, A: Allocator> ThinArc<H, T, A> {
    /// Temporarily converts |self| into a bonafide Arc and exposes it to the
    /// provided callback. The refcount is not modified.
    #[inline]
    pub fn with_arc<F, U>(&self, f: F) -> U
    where
        F: FnOnce(&Arc<HeaderSliceWithLengthUnchecked<H, T>, A>) -> U,
    {
        // Synthesize transient Arc, which never touches the refcount of the ArcInner.
        let transient = ManuallyDrop::new(Arc::from_protected(unsafe {
            Arc::from_raw_inner(thin_to_thick(self))
        }));

        // Expose the transient Arc to the callback, which may clone it if it wants
        // and forward the result to the user
        f(&transient)
    }

    /// Temporarily converts |self| into a bonafide Arc and exposes it to the
    /// provided callback. The refcount is not modified.
    #[inline]
    fn with_protected_arc<F, U>(&self, f: F) -> U
    where
        F: FnOnce(&Arc<HeaderSliceWithLengthProtected<H, T>, A>) -> U,
    {
        // Synthesize transient Arc, which never touches the refcount of the ArcInner.
        let transient = ManuallyDrop::new(unsafe { Arc::from_raw_inner(thin_to_thick(self)) });

        // Expose the transient Arc to the callback, which may clone it if it wants
        // and forward the result to the user
        f(&transient)
    }

    /// Temporarily converts |self| into a bonafide Arc and exposes it to the
    /// provided callback. The refcount is not modified.
    #[inline]
    pub fn with_arc_mut<F, U>(&mut self, f: F) -> U
    where
        F: FnOnce(&mut Arc<HeaderSliceWithLengthProtected<H, T>, A>) -> U,
    {
        // It is possible for the user to replace the Arc entirely here. If so, we need to update the ThinArc as well
        // whenever this method exits. We do this with a drop guard to handle the panicking case
        struct DropGuard<'a, H, T, A: Allocator> {
            transient: ManuallyDrop<Arc<HeaderSliceWithLengthProtected<H, T>, A>>,
            this: &'a mut ThinArc<H, T, A>,
        }

        impl<'a, H, T, A: Allocator> Drop for DropGuard<'a, H, T, A> {
            fn drop(&mut self) {
                // This guard is only dropped when the same debug_assert already succeeded
                // or while panicking. This has the effect that, if the debug_assert fails, we abort!
                // This should never fail, unless a user used `transmute` to violate the invariants of
                // `HeaderSliceWithLengthProtected`.
                // In this case, there is no sound fallback other than aborting.
                debug_assert_eq!(
                    self.transient.length(),
                    self.transient.slice().len(),
                    "Length needs to be correct for ThinArc to work"
                );
                // Safety: We're still in the realm of Protected types so this cast is safe
                self.this.ptr = self.transient.p.cast();
            }
        }

        // Synthesize transient Arc, which never touches the refcount of the ArcInner.
        let transient = ManuallyDrop::new(unsafe { Arc::from_raw_inner(thin_to_thick(self)) });

        let mut guard = DropGuard {
            transient,
            this: self,
        };

        // Expose the transient Arc to the callback, which may clone it if it wants
        // and forward the result to the user
        let ret = f(&mut guard.transient);

        // deliberately checked both here AND in the `DropGuard`
        debug_assert_eq!(
            guard.transient.length(),
            guard.transient.slice().len(),
            "Length needs to be correct for ThinArc to work"
        );

        ret
    }
}

impl<H, T> ThinArc<H, T, Global> {
    /// # Safety
    ///
    /// Constructs an ThinArc from a raw pointer.
    ///
    /// The raw pointer must have been previously returned by a call to
    /// ThinArc::into_raw on a `ThinArc` in the global allocator. For another allocator, see
    /// [`ThinArc::from_raw_in`]; this function is not generic over the allocator so that a
    /// call which does not otherwise say which allocator it means has one.
    ///
    /// The user of from_raw has to make sure a specific value of T is only dropped once.
    ///
    /// This function is unsafe because improper use may lead to memory unsafety,
    /// even if the returned ThinArc is never accessed.
    #[inline]
    pub const unsafe fn from_raw(ptr: *const c_void) -> Self {
        // SAFETY: The caller's, for the global allocator.
        unsafe { ThinArc::from_raw_in(ptr) }
    }

    /// Creates a `ThinArc` for a HeaderSlice using the given header struct and
    /// iterator to generate the slice.
    pub fn from_header_and_iter<I>(header: H, items: I) -> Self
    where
        I: Iterator<Item = T> + ExactSizeIterator,
    {
        let header = HeaderWithLength::new(header, items.len());
        Arc::into_thin(Arc::from_header_and_iter(header, items))
    }

    /// Fallible version of [`ThinArc::from_header_and_iter`].
    ///
    /// Returns `Err(AllocError)` instead of aborting on allocation failure.
    pub fn try_from_header_and_iter<I>(header: H, items: I) -> Result<Self, AllocError>
    where
        I: Iterator<Item = T> + ExactSizeIterator,
    {
        let header = HeaderWithLength::new(header, items.len());
        Ok(Arc::into_thin(Arc::try_from_header_and_iter(
            header, items,
        )?))
    }

    /// Creates a `ThinArc` for a HeaderSlice using the given header struct and
    /// a slice to copy.
    pub fn from_header_and_slice(header: H, items: &[T]) -> Self
    where
        T: Copy,
    {
        let header = HeaderWithLength::new(header, items.len());
        Arc::into_thin(Arc::from_header_and_slice(header, items))
    }

    /// Fallible version of [`ThinArc::from_header_and_slice`].
    ///
    /// Returns `Err(AllocError)` instead of aborting on allocation failure.
    pub fn try_from_header_and_slice(header: H, items: &[T]) -> Result<Self, AllocError>
    where
        T: Copy,
    {
        let header = HeaderWithLength::new(header, items.len());
        Ok(Arc::into_thin(Arc::try_from_header_and_slice(
            header, items,
        )?))
    }
}

impl<H, T, A: Allocator> ThinArc<H, T, A> {
    /// Version of [`ThinArc::from_header_and_iter`] that allocates with `allocator`.
    pub fn from_header_and_iter_in<I>(header: H, items: I, allocator: A) -> Self
    where
        I: Iterator<Item = T> + ExactSizeIterator,
    {
        let header = HeaderWithLength::new(header, items.len());
        Arc::into_thin(Arc::from_header_and_iter_in(header, items, allocator))
    }

    /// Version of [`ThinArc::try_from_header_and_iter`] that allocates with `allocator`.
    pub fn try_from_header_and_iter_in<I>(
        header: H,
        items: I,
        allocator: A,
    ) -> Result<Self, AllocError>
    where
        I: Iterator<Item = T> + ExactSizeIterator,
    {
        let header = HeaderWithLength::new(header, items.len());
        Ok(Arc::into_thin(Arc::try_from_header_and_iter_in(
            header, items, allocator,
        )?))
    }

    /// Returns the address on the heap of the ThinArc itself -- not the T
    /// within it -- for memory reporting.
    #[inline]
    #[deprecated(since = "0.1.18", note = "use heap_ptr, it does the same thing")]
    pub const fn ptr(&self) -> *const c_void {
        self.heap_ptr()
    }

    /// Returns the address on the heap of the Arc itself -- not the T within it -- for memory
    /// reporting.
    #[inline]
    pub const fn heap_ptr(&self) -> *const c_void {
        self.ptr.cast().as_ptr()
    }

    /// Returns a pointer to the data in the `ThinArc`, similar to `deref`, but for raw pointers.
    /// Does not modify the refcount.
    /// The pointer is valid for as long as there are strong counts in the ThinArc.
    pub const fn data_ptr(&self) -> *const HeaderSliceWithLengthUnchecked<H, T> {
        // SAFETY: the raw borrow operator and the `raw_inner` function both require the
        // allocation to be large enough. In a valid `ThinArc` the length field matches the
        // allocation.
        //
        // the raw borrow operator does not create intermediate references
        unsafe { HeaderSliceWithLengthProtected::raw_inner(&raw const (*thin_to_thick(self)).data) }
    }

    /// # Safety
    ///
    /// Constructs an ThinArc from a raw pointer. This is [`ThinArc::from_raw`] for a
    /// `ThinArc` in any allocator.
    ///
    /// The raw pointer must have been previously returned by a call to
    /// ThinArc::into_raw on a `ThinArc` with the same allocator type `A`.
    ///
    /// The user of from_raw_in has to make sure a specific value of T is only dropped once.
    ///
    /// This function is unsafe because improper use may lead to memory unsafety,
    /// even if the returned ThinArc is never accessed.
    #[inline]
    pub const unsafe fn from_raw_in(ptr: *const c_void) -> Self {
        unsafe {
            Self {
                ptr: ptr::NonNull::new_unchecked(ptr as *mut c_void).cast(),
                phantom: PhantomData,
            }
        }
    }

    /// Consume ThinArc and returned the wrapped pointer.
    #[inline]
    pub const fn into_raw(self) -> *const c_void {
        let this = ManuallyDrop::new(self);
        mdref(&this).heap_ptr()
    }

    /// Provides a raw pointer to the data.
    /// The counts are not affected in any way and the ThinArc is not consumed.
    /// The pointer is valid for as long as there are strong counts in the ThinArc.
    #[inline]
    #[deprecated(since = "0.1.18", note = "use heap_ptr, it does the same thing")]
    pub const fn as_ptr(&self) -> *const c_void {
        self.heap_ptr()
    }

    /// The reference count of this `Arc`.
    ///
    /// The number does not include borrowed pointers,
    /// or temporary `Arc` pointers created with functions like
    /// [`ArcBorrow::with_arc`](crate::ArcBorrow::with_arc).
    ///
    /// The function is called `strong_count` to mirror `std::sync::Arc::strong_count`,
    /// however `triomphe::Arc` does not support weak references.
    #[inline]
    pub fn strong_count(this: &Self) -> usize {
        Self::with_arc(this, Arc::strong_count)
    }
}

impl<H, T, A: Allocator> Deref for ThinArc<H, T, A> {
    type Target = HeaderSliceWithLengthUnchecked<H, T>;

    #[inline]
    fn deref(&self) -> &Self::Target {
        // SAFETY: the pointer points to a valid allocation (guaranteed by `data_ptr`)
        // The lifetime of the reference is bound to the self parameter so it cannot be used after invalidation
        // The length field cannot be modified, as a immutable reference is created
        unsafe { &*self.data_ptr() }
    }
}

#[cfg(feature = "stable_deref_trait")]
unsafe impl<H, T, A: Allocator> stable_deref_trait::StableDeref for ThinArc<H, T, A> {}
#[cfg(feature = "stable_deref_trait")]
unsafe impl<H, T, A: Allocator> stable_deref_trait::CloneStableDeref for ThinArc<H, T, A> {}

// Safety: `ThinArc` is `StableDeref`, and a clone owns a strong reference to the same allocation.
#[cfg(feature = "yoke")]
unsafe impl<H, T, A: Allocator> yoke::CloneableCart for ThinArc<H, T, A> {}

impl<H, T, A: Allocator> Clone for ThinArc<H, T, A> {
    #[inline]
    fn clone(&self) -> Self {
        ThinArc::with_protected_arc(self, |a| Arc::protected_into_thin(a.clone()))
    }
}

impl<H, T, A: Allocator> Drop for ThinArc<H, T, A> {
    #[inline]
    fn drop(&mut self) {
        let _ = Arc::protected_from_thin(ThinArc {
            ptr: self.ptr,
            phantom: PhantomData,
        });
    }
}

impl<H, T, A: Allocator> Arc<HeaderSliceWithLengthUnchecked<H, T>, A> {
    /// Converts an `Arc` into a `ThinArc`. This consumes the `Arc`, so the refcount
    /// is not modified.
    ///
    /// # Safety
    /// Assumes that the header length matches the slice length.
    #[inline]
    unsafe fn into_thin_unchecked(a: Self) -> ThinArc<H, T, A> {
        // Safety: invariant bubbled up
        let this_protected: Arc<HeaderSliceWithLengthProtected<H, T>, A> =
            unsafe { Arc::from_unprotected_unchecked(a) };

        Arc::protected_into_thin(this_protected)
    }

    /// Converts an `Arc` into a `ThinArc`. This consumes the `Arc`, so the refcount
    /// is not modified.
    #[inline]
    pub fn into_thin(a: Self) -> ThinArc<H, T, A> {
        assert_eq!(
            a.header.length,
            a.slice.len(),
            "Length needs to be correct for ThinArc to work"
        );
        // Safety: invariant checked in assertion above
        unsafe { Self::into_thin_unchecked(a) }
    }

    /// Converts a `ThinArc` into an `Arc`. This consumes the `ThinArc`, so the refcount
    /// is not modified.
    #[inline]
    pub const fn from_thin(a: ThinArc<H, T, A>) -> Self {
        Self::from_protected(Arc::<HeaderSliceWithLengthProtected<H, T>, A>::protected_from_thin(a))
    }

    /// Converts an `Arc` into a `ThinArc`. This consumes the `Arc`, so the refcount
    /// is not modified.
    #[inline]
    const fn from_protected(a: Arc<HeaderSliceWithLengthProtected<H, T>, A>) -> Self {
        // Safety: HeaderSliceWithLengthProtected and HeaderSliceWithLengthUnchecked have the same layout
        // The whole `Arc` should also be layout compatible (as a transparent wrapper around `NonNull` pointers with the same
        // metadata type) but we still conservatively avoid a direct transmute here and use a pointer-cast instead.
        unsafe { Arc::from_raw_inner(Arc::into_raw_inner(a) as _) }
    }
}

impl<H, T, A: Allocator> Arc<HeaderSliceWithLengthProtected<H, T>, A> {
    /// Converts an `Arc` into a `ThinArc`. This consumes the `Arc`, so the refcount
    /// is not modified.
    #[inline]
    pub const fn protected_into_thin(a: Self) -> ThinArc<H, T, A> {
        debug_assert!(
            a.inner().data.length() == a.inner().data.slice().len(),
            "Length needs to be correct for ThinArc to work"
        );

        let fat_ptr: *mut ArcInner<HeaderSliceWithLengthProtected<H, T>, A> =
            Arc::into_raw_inner(a);
        // Safety: The pointer comes from a valid Arc, and HeaderSliceWithLengthProtected has the correct length invariant
        let thin_ptr: *mut ThinArcInner<H, T, A> = fat_ptr.cast();
        ThinArc {
            ptr: unsafe { ptr::NonNull::new_unchecked(thin_ptr) },
            phantom: PhantomData,
        }
    }

    /// Converts a `ThinArc` into an `Arc`. This consumes the `ThinArc`, so the refcount
    /// is not modified.
    #[inline]
    pub const fn protected_from_thin(a: ThinArc<H, T, A>) -> Self {
        let a = ManuallyDrop::new(a);
        let ptr = thin_to_thick(mdref(&a));
        unsafe { Arc::from_raw_inner(ptr) }
    }

    /// Obtains a HeaderSliceWithLengthProtected from an unchecked HeaderSliceWithLengthUnchecked, wrapped in an Arc
    ///
    /// # Safety
    /// Assumes that the header length matches the slice length.
    #[inline]
    const unsafe fn from_unprotected_unchecked(
        a: Arc<HeaderSliceWithLengthUnchecked<H, T>, A>,
    ) -> Self {
        // Safety: HeaderSliceWithLengthProtected and HeaderSliceWithLengthUnchecked have the same layout
        // and the safety invariant on HeaderSliceWithLengthProtected.inner is bubbled up
        // The whole `Arc` should also be layout compatible (as a transparent wrapper around `NonNull` pointers with the same
        // metadata type) but we still conservatively avoid a direct transmute here and use a pointer-cast instead.
        unsafe { Arc::from_raw_inner(Arc::into_raw_inner(a) as _) }
    }
}

impl<H: PartialEq, T: PartialEq, A: Allocator> PartialEq for ThinArc<H, T, A> {
    #[inline]
    fn eq(&self, other: &ThinArc<H, T, A>) -> bool {
        ThinArc::with_arc(self, |a| ThinArc::with_arc(other, |b| *a == *b))
    }
}

impl<H: Eq, T: Eq, A: Allocator> Eq for ThinArc<H, T, A> {}

impl<H: PartialOrd, T: PartialOrd, A: Allocator> PartialOrd for ThinArc<H, T, A> {
    #[inline]
    fn partial_cmp(&self, other: &ThinArc<H, T, A>) -> Option<Ordering> {
        ThinArc::with_arc(self, |a| ThinArc::with_arc(other, |b| a.partial_cmp(b)))
    }
}

impl<H: Ord, T: Ord, A: Allocator> Ord for ThinArc<H, T, A> {
    #[inline]
    fn cmp(&self, other: &ThinArc<H, T, A>) -> Ordering {
        ThinArc::with_arc(self, |a| ThinArc::with_arc(other, |b| a.cmp(b)))
    }
}

impl<H: Hash, T: Hash, A: Allocator> Hash for ThinArc<H, T, A> {
    fn hash<HSR: Hasher>(&self, state: &mut HSR) {
        ThinArc::with_arc(self, |a| a.hash(state))
    }
}

impl<H: fmt::Debug, T: fmt::Debug, A: Allocator> fmt::Debug for ThinArc<H, T, A> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

impl<H, T, A: Allocator> fmt::Pointer for ThinArc<H, T, A> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        fmt::Pointer::fmt(&self.heap_ptr(), f)
    }
}

#[cfg(test)]
mod tests {
    use crate::{Arc, HeaderWithLength, ThinArc};
    use alloc::vec;
    use core::clone::Clone;
    use core::ops::Drop;
    use core::sync::atomic;
    use core::sync::atomic::Ordering::{Acquire, SeqCst};

    #[derive(PartialEq)]
    struct Canary(*mut atomic::AtomicUsize);

    impl Drop for Canary {
        fn drop(&mut self) {
            unsafe {
                (*self.0).fetch_add(1, SeqCst);
            }
        }
    }

    #[test]
    fn empty_thin() {
        let header = HeaderWithLength::new(100u32, 0);
        let x = Arc::from_header_and_iter(header, core::iter::empty::<i32>());
        let y = Arc::into_thin(x.clone());
        assert_eq!(y.header.header, 100);
        assert!(y.slice.is_empty());
        assert_eq!(x.header.header, 100);
        assert!(x.slice.is_empty());
    }

    #[test]
    fn try_from_header_and_iter_thin() {
        let a = ThinArc::try_from_header_and_iter(42u32, vec![1u16, 2, 3].into_iter()).unwrap();
        assert_eq!(a.header.header, 42);
        assert_eq!(&a.slice, [1, 2, 3]);
    }

    #[test]
    fn try_from_header_and_slice_thin() {
        let a = ThinArc::try_from_header_and_slice(42u32, &[1u16, 2, 3]).unwrap();
        assert_eq!(a.header.header, 42);
        assert_eq!(&a.slice, [1, 2, 3]);
    }

    #[test]
    fn thin_assert_padding() {
        #[derive(Clone, Default)]
        #[repr(C)]
        struct Padded {
            i: u16,
        }

        // The header will have more alignment than `Padded`
        let header = HeaderWithLength::new(0i32, 2);
        let items = vec![Padded { i: 0xdead }, Padded { i: 0xbeef }];
        let a = ThinArc::from_header_and_iter(header, items.into_iter());
        assert_eq!(a.slice.len(), 2);
        assert_eq!(a.slice[0].i, 0xdead);
        assert_eq!(a.slice[1].i, 0xbeef);
    }

    #[test]
    #[allow(clippy::redundant_clone, clippy::eq_op)]
    fn slices_and_thin() {
        let mut canary = atomic::AtomicUsize::new(0);
        let c = Canary(&mut canary as *mut atomic::AtomicUsize);
        let v = vec![5, 6];
        let header = HeaderWithLength::new(c, v.len());
        {
            let x = Arc::into_thin(Arc::from_header_and_slice(header, &v));
            let y = ThinArc::with_arc(&x, |q| q.clone());
            let _ = y.clone();
            let _ = x == x;
            Arc::from_thin(x.clone());
        }
        assert_eq!(canary.load(Acquire), 1);
    }

    #[test]
    #[allow(clippy::redundant_clone, clippy::eq_op)]
    fn iter_and_thin() {
        let mut canary = atomic::AtomicUsize::new(0);
        let c = Canary(&mut canary as *mut atomic::AtomicUsize);
        let v = vec![5, 6];
        let header = HeaderWithLength::new(c, v.len());
        {
            let x = Arc::into_thin(Arc::from_header_and_iter(header, v.into_iter()));
            let y = ThinArc::with_arc(&x, |q| q.clone());
            let _ = y.clone();
            let _ = x == x;
            Arc::from_thin(x.clone());
        }
        assert_eq!(canary.load(Acquire), 1);
    }

    #[test]
    fn into_raw_and_from_raw() {
        let mut canary = atomic::AtomicUsize::new(0);
        let c = Canary(&mut canary as *mut atomic::AtomicUsize);
        let v = vec![5, 6];
        let header = HeaderWithLength::new(c, v.len());
        {
            type ThinArcCanary = ThinArc<Canary, u32>;
            let x: ThinArcCanary = Arc::into_thin(Arc::from_header_and_iter(header, v.into_iter()));
            let ptr = x.heap_ptr();

            assert_eq!(x.into_raw(), ptr);

            let _x = unsafe { ThinArcCanary::from_raw(ptr) };
        }
        assert_eq!(canary.load(Acquire), 1);
    }

    #[test]
    fn thin_eq_and_cmp() {
        [
            [("*", &b"AB"[..]), ("*", &b"ab"[..])],
            [("*", &b"AB"[..]), ("*", &b"a"[..])],
            [("*", &b"A"[..]), ("*", &b"ab"[..])],
            [("A", &b"*"[..]), ("a", &b"*"[..])],
            [("a", &b"*"[..]), ("A", &b"*"[..])],
            [("AB", &b"*"[..]), ("a", &b"*"[..])],
            [("A", &b"*"[..]), ("ab", &b"*"[..])],
        ]
        .iter()
        .for_each(|[lt @ (lh, ls), rt @ (rh, rs)]| {
            let l = ThinArc::from_header_and_slice(lh, ls);
            let r = ThinArc::from_header_and_slice(rh, rs);

            assert_eq!(l, l);
            assert_eq!(r, r);

            assert_ne!(l, r);
            assert_ne!(r, l);

            assert_eq!(l <= l, lt <= lt, "{lt:?} <= {lt:?}");
            assert_eq!(l >= l, lt >= lt, "{lt:?} >= {lt:?}");

            assert_eq!(l < l, lt < lt, "{lt:?} < {lt:?}");
            assert_eq!(l > l, lt > lt, "{lt:?} > {lt:?}");

            assert_eq!(r <= r, rt <= rt, "{rt:?} <= {rt:?}");
            assert_eq!(r >= r, rt >= rt, "{rt:?} >= {rt:?}");

            assert_eq!(r < r, rt < rt, "{rt:?} < {rt:?}");
            assert_eq!(r > r, rt > rt, "{rt:?} > {rt:?}");

            assert_eq!(l < r, lt < rt, "{lt:?} < {rt:?}");
            assert_eq!(r > l, rt > lt, "{rt:?} > {lt:?}");
        })
    }

    #[test]
    fn thin_eq_and_partial_cmp() {
        [
            [(0.0, &[0.0, 0.0][..]), (1.0, &[0.0, 0.0][..])],
            [(1.0, &[0.0, 0.0][..]), (0.0, &[0.0, 0.0][..])],
            [(0.0, &[0.0][..]), (0.0, &[0.0, 0.0][..])],
            [(0.0, &[0.0, 0.0][..]), (0.0, &[0.0][..])],
            [(0.0, &[1.0, 2.0][..]), (0.0, &[10.0, 20.0][..])],
        ]
        .iter()
        .for_each(|[lt @ (lh, ls), rt @ (rh, rs)]| {
            let l = ThinArc::from_header_and_slice(lh, ls);
            let r = ThinArc::from_header_and_slice(rh, rs);

            assert_eq!(l, l);
            assert_eq!(r, r);

            assert_ne!(l, r);
            assert_ne!(r, l);

            assert_eq!(l <= l, lt <= lt, "{lt:?} <= {lt:?}");
            assert_eq!(l >= l, lt >= lt, "{lt:?} >= {lt:?}");

            assert_eq!(l < l, lt < lt, "{lt:?} < {lt:?}");
            assert_eq!(l > l, lt > lt, "{lt:?} > {lt:?}");

            assert_eq!(r <= r, rt <= rt, "{rt:?} <= {rt:?}");
            assert_eq!(r >= r, rt >= rt, "{rt:?} >= {rt:?}");

            assert_eq!(r < r, rt < rt, "{rt:?} < {rt:?}");
            assert_eq!(r > r, rt > rt, "{rt:?} > {rt:?}");

            assert_eq!(l < r, lt < rt, "{lt:?} < {rt:?}");
            assert_eq!(r > l, rt > lt, "{rt:?} > {lt:?}");
        })
    }

    #[test]
    fn with_arc_mut() {
        let mut arc: ThinArc<u8, u16> = ThinArc::from_header_and_slice(1u8, &[1, 2, 3]);
        arc.with_arc_mut(|arc| Arc::get_mut(arc).unwrap().slice_mut().fill(2));
        arc.with_arc_mut(|arc| assert!(Arc::get_unique(arc).is_some()));
        arc.with_arc(|arc| assert!(Arc::is_unique(arc)));
        // Using clone to that the layout generated in new_uninit_slice is compatible
        // with ArcInner.
        let arcs = [
            arc.clone(),
            arc.clone(),
            arc.clone(),
            arc.clone(),
            arc.clone(),
        ];
        arc.with_arc(|arc| assert_eq!(6, Arc::count(arc)));

        // If the layout is not compatible, then the data might be corrupted.
        assert_eq!(arc.header.header, 1);
        assert_eq!(&arc.slice, [2, 2, 2]);

        // Drop the arcs and check the count and the content to
        // make sure it isn't corrupted.
        drop(arcs);
        arc.with_arc_mut(|arc| assert!(Arc::get_unique(arc).is_some()));
        arc.with_arc(|arc| assert!(Arc::is_unique(arc)));
        assert_eq!(arc.header.header, 1);
        assert_eq!(&arc.slice, [2, 2, 2]);
    }

    #[allow(dead_code)]
    const fn is_partial_ord<T: ?Sized + PartialOrd>() {}

    #[allow(dead_code)]
    const fn is_ord<T: ?Sized + Ord>() {}

    #[test]
    #[cfg(feature = "yoke")]
    fn thin_arc_is_cloneable_cart() {
        crate::assert_yoke_clones_share_cart(
            ThinArc::from_header_and_slice((), b"hello"),
            |header_slice| &header_slice.slice,
        );
    }

    // compile-time check that PartialOrd/Ord is correctly derived
    const _: () = is_partial_ord::<ThinArc<f64, f64>>();
    const _: () = is_partial_ord::<ThinArc<f64, u64>>();
    const _: () = is_partial_ord::<ThinArc<u64, f64>>();
    const _: () = is_ord::<ThinArc<u64, u64>>();

    #[test]
    fn custom_allocator() {
        use crate::test_alloc::{CountingAllocator, Counts};

        let counts = Counts::default();
        let alloc = CountingAllocator(&counts);

        let mut thin = ThinArc::from_header_and_iter_in(1u8, [1u16, 2, 3].into_iter(), alloc);
        let clone = thin.clone();
        assert_eq!(ThinArc::strong_count(&thin), 2);
        assert_eq!(thin, clone);
        drop(clone);

        thin.with_arc_mut(|arc| Arc::get_mut(arc).unwrap().slice_mut().fill(2));
        let arc = Arc::from_thin(thin);
        assert_eq!((arc.header.header, &arc.slice), (1, &[2, 2, 2][..]));
        let thin = Arc::into_thin(arc);
        assert_eq!(&thin.slice, [2, 2, 2]);
        drop(thin);

        let thin = ThinArc::try_from_header_and_iter_in((), [4u64].into_iter(), alloc).unwrap();
        assert_eq!(&thin.slice, [4]);
        drop(thin);

        assert_eq!(counts.get(), (2, 2));
    }
}
