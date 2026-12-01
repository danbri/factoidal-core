//! The dedicated native Guest callback ABI. The borrowed file lease is the
//! capability and remains private to the browser host.

use std::ffi::c_void;
use std::marker::PhantomData;
use std::ptr::NonNull;

use crate::guest_files::{FileEffect, GuestFiles, LegacyPodSource};

const ABI: u32 = 1;
const OK: i32 = 0;
const ABSENT: i32 = 1;
const IO_ERROR: i32 = 2;
const INVALID: i32 = 3;

const WRITE: u32 = 1;
const APPEND: u32 = 2;
const REMOVE: u32 = 3;
const RENAME: u32 = 4;

#[repr(C)]
#[derive(Clone, Copy)]
struct Span {
    data: *const u8,
    length: usize,
}

#[repr(C)]
struct Effect {
    kind: u32,
    path: Span,
    other: Span,
    offset: usize,
    length: usize,
}

/// Versioned callback table for a synchronous native client. See guest_host.h
/// for the caller's buffer and lifetime contract.
#[repr(C)]
pub struct GuestHost<'lease> {
    abi: u32,
    context: *mut c_void,
    read: Read,
    apply: unsafe extern "C" fn(*mut c_void, *const Effect, usize, Span) -> i32,
    entropy: unsafe extern "C" fn(*mut c_void, *mut u8, usize) -> i32,
    lease: PhantomData<&'lease mut GuestFiles>,
}

impl<'lease> GuestHost<'lease> {
    pub fn from_lease(files: &'lease mut GuestFiles) -> Self {
        Self {
            abi: ABI,
            context: NonNull::from(files).as_ptr().cast(),
            read,
            apply,
            entropy,
            lease: PhantomData,
        }
    }
}

type Read = unsafe extern "C" fn(*mut c_void, Span, *mut u8, usize, *mut usize) -> i32;

/// Read-only capabilities for a single explicit import. Only the marker
/// callback may write to the source, and only through the acquired lease.
#[repr(C)]
pub struct LegacySourceHost<'lease> {
    abi: u32,
    context: *mut c_void,
    take_lease: unsafe extern "C" fn(*mut c_void, Span, Span) -> i32,
    read: Read,
    verify: unsafe extern "C" fn(*mut c_void) -> i32,
    lease: PhantomData<&'lease mut LegacyPodSource>,
}

impl<'lease> LegacySourceHost<'lease> {
    pub fn from_source(source: &'lease mut LegacyPodSource) -> Self {
        Self {
            abi: ABI,
            context: NonNull::from(source).as_ptr().cast(),
            take_lease: take_legacy_lease,
            read: read_legacy,
            verify: verify_legacy,
            lease: PhantomData,
        }
    }
}

impl Effect {
    unsafe fn file_effect(&self) -> Option<FileEffect> {
        // SAFETY: the caller supplies live input spans for the callback.
        let path = unsafe { self.path.text() }?.to_owned();
        let no_bytes = self.offset == 0 && self.length == 0;
        match self.kind {
            WRITE => Some(FileEffect::Write {
                path,
                // SAFETY: same borrowed input contract as path.
                temp: unsafe { self.other.text() }?.to_owned(),
                offset: self.offset,
                length: self.length,
            }),
            APPEND if self.other.length == 0 => Some(FileEffect::Append {
                path,
                offset: self.offset,
                length: self.length,
            }),
            REMOVE if self.other.length == 0 && no_bytes => Some(FileEffect::Remove { path }),
            RENAME if no_bytes => Some(FileEffect::Rename {
                from: path,
                // SAFETY: same borrowed input contract as path.
                to: unsafe { self.other.text() }?.to_owned(),
            }),
            _ => None,
        }
    }
}

impl Span {
    unsafe fn text(&self) -> Option<&str> {
        // SAFETY: the caller supplies a live, immutable span for this call.
        let bytes = unsafe { input(self.data, self.length) }?;
        std::str::from_utf8(bytes).ok()
    }
}

unsafe fn input<'call, T>(data: *const T, length: usize) -> Option<&'call [T]> {
    if length == 0 {
        return Some(&[]);
    }
    if data.is_null() || !data.is_aligned() || length > isize::MAX as usize / size_of::<T>() {
        return None;
    }
    // SAFETY: bounds and alignment were checked. The caller supplies a live
    // immutable region with this extent for the duration of the call.
    Some(unsafe { std::slice::from_raw_parts(data, length) })
}

unsafe fn leased_files<'call>(context: *mut c_void) -> Option<&'call GuestFiles> {
    let context = context.cast::<GuestFiles>();
    if !context.is_aligned() {
        return None;
    }
    // SAFETY: only the live host capability supplies this address.
    unsafe { context.as_ref() }
}

unsafe extern "C" fn read(
    context: *mut c_void,
    path: Span,
    output: *mut u8,
    capacity: usize,
    written: *mut usize,
) -> i32 {
    // SAFETY: context comes from the exclusively borrowed Guest lease.
    let Some(files) = (unsafe { leased_files(context) }) else {
        return INVALID;
    };
    // SAFETY: the bridge supplies live, independent output regions.
    unsafe {
        read_to_output(path, output, capacity, written, |path, cap| {
            files.read(path, cap)
        })
    }
}

unsafe fn read_to_output(
    path: Span,
    output: *mut u8,
    capacity: usize,
    written: *mut usize,
    get: impl FnOnce(&str, usize) -> std::io::Result<Option<Vec<u8>>>,
) -> i32 {
    if written.is_null() || !written.is_aligned() || (capacity != 0 && output.is_null()) {
        return INVALID;
    }
    // SAFETY: the caller supplies a live immutable path span.
    let Some(path) = (unsafe { path.text() }) else {
        return INVALID;
    };
    match get(path, capacity) {
        Ok(None) => ABSENT,
        Err(_) => IO_ERROR,
        Ok(Some(bytes)) if bytes.len() > capacity => INVALID,
        Ok(Some(bytes)) => {
            let length = bytes.len();
            // SAFETY: the caller provides independent writable outputs.
            // GuestFiles reads no more than capacity bytes.
            unsafe {
                if length != 0 {
                    std::ptr::copy_nonoverlapping(bytes.as_ptr(), output, length);
                }
                written.write(length);
            }
            OK
        }
    }
}

unsafe fn legacy_source<'call>(context: *mut c_void) -> Option<&'call mut LegacyPodSource> {
    let context = context.cast::<LegacyPodSource>();
    if !context.is_aligned() {
        return None;
    }
    // SAFETY: the bridge uses the exclusive capability serially during one call.
    unsafe { context.as_mut() }
}

unsafe extern "C" fn take_legacy_lease(context: *mut c_void, name: Span, contents: Span) -> i32 {
    // SAFETY: the source capability and input spans are live through this call.
    let (Some(source), Some(name), Some(contents)) =
        (unsafe { (legacy_source(context), name.text(), contents.text()) })
    else {
        return INVALID;
    };
    if source.take_lease(name, contents).is_ok() {
        OK
    } else {
        IO_ERROR
    }
}

unsafe extern "C" fn read_legacy(
    context: *mut c_void,
    path: Span,
    output: *mut u8,
    capacity: usize,
    written: *mut usize,
) -> i32 {
    // SAFETY: context comes from the exclusively borrowed legacy lease.
    let Some(source) = (unsafe { legacy_source(context) }) else {
        return INVALID;
    };
    // SAFETY: the bridge supplies live, independent output regions.
    unsafe {
        read_to_output(path, output, capacity, written, |path, cap| {
            source.read(path, cap)
        })
    }
}

unsafe extern "C" fn verify_legacy(context: *mut c_void) -> i32 {
    // SAFETY: the source capability remains live throughout this call.
    let Some(source) = (unsafe { legacy_source(context) }) else {
        return INVALID;
    };
    if source.verify().is_ok() {
        OK
    } else {
        IO_ERROR
    }
}

unsafe extern "C" fn apply(
    context: *mut c_void,
    effects: *const Effect,
    count: usize,
    bytes: Span,
) -> i32 {
    // SAFETY: context comes from the exclusively borrowed Guest lease.
    let Some(files) = (unsafe { leased_files(context) }) else {
        return INVALID;
    };
    // SAFETY: the caller supplies immutable and aligned inputs for this call.
    let (Some(effects), Some(bytes)) =
        (unsafe { (input(effects, count), input(bytes.data, bytes.length)) })
    else {
        return INVALID;
    };
    // Validate the entire typed plan before handing it to the file host.
    let Some(plan) = effects
        .iter()
        .map(|effect| {
            // SAFETY: each effect contains live spans from the caller.
            unsafe { effect.file_effect() }
        })
        .collect::<Option<Vec<_>>>()
    else {
        return INVALID;
    };
    if files.apply(&plan, bytes).is_ok() {
        OK
    } else {
        IO_ERROR
    }
}

unsafe extern "C" fn entropy(context: *mut c_void, output: *mut u8, length: usize) -> i32 {
    if context.is_null() || length > isize::MAX as usize || (length != 0 && output.is_null()) {
        return INVALID;
    }
    let output = if length == 0 {
        &mut []
    } else {
        // SAFETY: the caller supplies this independent writable region.
        unsafe { std::slice::from_raw_parts_mut(output, length) }
    };
    if GuestFiles::entropy(output).is_ok() {
        OK
    } else {
        IO_ERROR
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs::{self, DirBuilder};
    use std::io;
    use std::os::unix::fs::DirBuilderExt;
    use std::path::PathBuf;

    struct Fixture(PathBuf);

    impl Fixture {
        fn new() -> io::Result<Self> {
            let mut random = [0; 16];
            GuestFiles::entropy(&mut random)?;
            let path = std::env::temp_dir().join(format!(
                "foafnaut-guest-callback-{:032x}",
                u128::from_le_bytes(random),
            ));
            DirBuilder::new().mode(0o700).create(&path)?;
            Ok(Self(path))
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn span(bytes: &[u8]) -> Span {
        Span {
            data: bytes.as_ptr(),
            length: bytes.len(),
        }
    }

    fn operation(kind: u32, path: &str, other: &str, offset: usize, length: usize) -> Effect {
        Effect {
            kind,
            path: span(path.as_bytes()),
            other: span(other.as_bytes()),
            offset,
            length,
        }
    }

    fn send(host: &GuestHost<'_>, effects: &[Effect], bytes: &[u8]) -> i32 {
        // SAFETY: the borrowed host and its immutable inputs live through the call.
        unsafe { (host.apply)(host.context, effects.as_ptr(), effects.len(), span(bytes)) }
    }

    fn receive(host: &GuestHost<'_>, path: &str, output: &mut [u8], written: &mut usize) -> i32 {
        // SAFETY: the borrowed host, path and independent output buffers are live.
        unsafe {
            (host.read)(
                host.context,
                span(path.as_bytes()),
                output.as_mut_ptr(),
                output.len(),
                written,
            )
        }
    }

    #[test]
    fn callbacks_replay_the_file_plan_in_order_and_keep_the_profile_private() -> io::Result<()> {
        let fixture = Fixture::new()?;
        let legacy_path = fixture.0.join("state.json");
        fs::write(&legacy_path, b"clear fixture")?;
        let mut files = GuestFiles::open(&fixture.0)?;
        let seeds = files.seeds()?;
        let host = GuestHost::from_lease(&mut files);
        assert_eq!(host.abi, 1);

        let mut bytes = [0; 3];
        let mut count = usize::MAX;
        assert_eq!(receive(&host, "missing", &mut bytes, &mut count), ABSENT);
        assert_eq!(count, usize::MAX);
        assert_eq!(
            receive(&host, "guest-keys", &mut bytes, &mut count),
            IO_ERROR
        );
        assert_eq!(
            send(
                &host,
                &[
                    operation(WRITE, "lws-state.json", "lws-state.json.tmp", 0, 2),
                    operation(APPEND, "lws-state.json", "", 2, 1),
                    operation(RENAME, "lws-state.json", "lws-state.json.migrated", 0, 0),
                    operation(REMOVE, "lws-state.json", "", 0, 0),
                ],
                &[0, 255, 7],
            ),
            OK
        );
        assert_eq!(
            receive(&host, "lws-state.json.migrated", &mut bytes, &mut count),
            OK
        );
        assert_eq!(bytes, [0, 255, 7]);
        assert_eq!(count, 3);
        assert_eq!(
            receive(
                &host,
                "lws-state.json.migrated",
                &mut bytes[..2],
                &mut count
            ),
            IO_ERROR,
        );
        assert_eq!(bytes, [0, 255, 7]);
        assert_eq!(count, 3);
        assert_eq!(
            receive(&host, "lws-state.json", &mut bytes, &mut count),
            ABSENT
        );

        let mut first = [0; 32];
        let mut second = [0; 32];
        // SAFETY: both entropy destinations are independent writable arrays,
        // and the callback is called under the borrowed lease.
        unsafe {
            assert_eq!(
                (host.entropy)(host.context, first.as_mut_ptr(), first.len()),
                OK
            );
            assert_eq!(
                (host.entropy)(host.context, second.as_mut_ptr(), second.len()),
                OK
            );
        }
        assert_ne!(first, second);
        assert_ne!(first.as_slice(), seeds.storage());
        assert_eq!(fs::read(legacy_path)?, b"clear fixture");
        Ok(())
    }

    #[test]
    fn invalid_spans_and_effects_do_not_execute_an_earlier_write() -> io::Result<()> {
        let fixture = Fixture::new()?;
        let mut files = GuestFiles::open(&fixture.0)?;
        let host = GuestHost::from_lease(&mut files);
        let planned = || operation(WRITE, "candidate", "candidate.tmp", 0, 1);
        for malformed in [
            operation(9, "unknown", "", 0, 0),
            operation(REMOVE, "unwanted", "", 1, 0),
            Effect {
                path: span(&[255]),
                ..operation(REMOVE, "", "", 0, 0)
            },
            Effect {
                path: Span {
                    data: std::ptr::null(),
                    length: 1,
                },
                ..operation(REMOVE, "", "", 0, 0)
            },
        ] {
            assert_eq!(send(&host, &[planned(), malformed], b"x"), INVALID);
        }
        assert_eq!(
            send(
                &host,
                &[planned(), operation(REMOVE, "guest-keys", "", 0, 0)],
                b"x"
            ),
            IO_ERROR
        );
        assert_eq!(
            send(
                &host,
                &[planned(), operation(APPEND, "journal", "", 2, 1)],
                b"xy"
            ),
            IO_ERROR
        );
        let mut bytes = [0; 3];
        let mut count = usize::MAX;
        assert_eq!(receive(&host, "candidate", &mut bytes, &mut count), ABSENT);
        assert_eq!(count, usize::MAX);
        // SAFETY: null nonempty spans are rejected without dereferencing, and
        // the valid output regions are live throughout each callback.
        unsafe {
            assert_eq!(
                (host.apply)(std::ptr::null_mut(), std::ptr::null(), 0, span(&[])),
                INVALID,
            );
            assert_eq!(
                (host.apply)(host.context, std::ptr::null(), 1, span(&[])),
                INVALID
            );
            assert_eq!(
                (host.read)(
                    host.context,
                    span(b"candidate"),
                    std::ptr::null_mut(),
                    1,
                    &mut count
                ),
                INVALID
            );
            assert_eq!(
                (host.entropy)(host.context, std::ptr::null_mut(), 1),
                INVALID
            );
        }
        Ok(())
    }
}
