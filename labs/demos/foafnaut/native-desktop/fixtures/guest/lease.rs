//! Opaque lease owner for the standalone Lean/C test plugin.

use std::ffi::{CStr, c_char};
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

use foafnaut_native_desktop::guest_files::{GuestFiles, GuestSeeds};
use foafnaut_native_desktop::guest_host::GuestHost;

struct Lease {
    table: GuestHost<'static>,
    files: *mut GuestFiles,
    seeds: Option<GuestSeeds>,
}

#[unsafe(no_mangle)]
unsafe extern "C" fn guest_fixture_acquire(path: *const c_char) -> *mut Lease {
    // SAFETY: the C fixture passes a live Lean string.
    let path = Path::new(std::ffi::OsStr::from_bytes(unsafe {
        CStr::from_ptr(path).to_bytes()
    }));
    let Ok(files) = GuestFiles::open(path) else {
        return std::ptr::null_mut();
    };
    let Ok(seeds) = files.seeds() else {
        return std::ptr::null_mut();
    };
    let files = Box::into_raw(Box::new(files));
    // SAFETY: the allocation stays pinned until the sole owning Lease is
    // destroyed. The table may be borrowed only while this lease is live.
    let table = GuestHost::from_lease(unsafe { &mut *files });
    Box::into_raw(Box::new(Lease {
        table,
        files,
        seeds: Some(seeds),
    }))
}

#[unsafe(no_mangle)]
unsafe extern "C" fn guest_fixture_table(lease: *const Lease) -> *const GuestHost<'static> {
    // SAFETY: only the C fixture's live capability requests the table.
    unsafe { std::ptr::addr_of!((*lease).table) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn guest_fixture_take_seeds(lease: *mut Lease, output: *mut u8) -> bool {
    // SAFETY: the C fixture serialises calls on the live capability.
    let Some(seeds) = (unsafe { &mut *lease }).seeds.take() else {
        return false;
    };
    // SAFETY: the C fixture supplies a writable 160-byte region.
    let output = unsafe { std::slice::from_raw_parts_mut(output, 160) };
    output[..64].copy_from_slice(seeds.identity());
    output[64..96].copy_from_slice(seeds.storage());
    output[96..].copy_from_slice(seeds.issuer());
    true
}

#[unsafe(no_mangle)]
unsafe extern "C" fn guest_fixture_release(lease: *mut Lease) {
    let files = {
        // SAFETY: this is the sole release from the C fixture. Drop the
        // table and unused seeds before reclaiming the underlying allocation.
        let Lease {
            table: _table,
            files,
            seeds: _seeds,
        } = *unsafe { Box::from_raw(lease) };
        files
    };
    // SAFETY: no table or call still borrows the file host.
    drop(unsafe { Box::from_raw(files) });
}
