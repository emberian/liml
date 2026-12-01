//! Linked beside CakeML's own `basis_ffi.c` into the read-eval-print image
//! (deep/living/eval): only `fficustom` is defined here.

/// # Safety
/// Called by compiled CakeML code with the buffers of a foreign call.
#[no_mangle]
pub unsafe extern "C" fn fficustom(c: *const u8, clen: usize, a: *mut u8, alen: usize) {
    g3_host::evat_custom(c, clen, a, alen)
}
