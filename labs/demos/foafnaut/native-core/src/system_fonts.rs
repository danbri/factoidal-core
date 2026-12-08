//! The fonts installed on the device (https://github.com/danbri/factoidal/issues/1233).
//!
//! A host lists the installed faces (family, style, weight, an id) and gives the bytes of a face
//! when the engine names it. The engine decides everything else in Lean
//! (`labs/demos/foafnaut/WebSystemFonts.lean`): whether system fonts are used at all
//! (`FontPolicy.Policy.systemFonts`), which family draws which text, which face of a family, and
//! the format check. This module has no font parser and no choice.
//!
//! External code on each path (owner, 2026-11-27: "the exposure to external code needs to be
//! clear and documented"):
//! - Linux: fontconfig's `fc-list` program lists the faces (a child process; no library is
//!   linked). The bytes are the font file, read with `std::fs`.
//! - macOS and iOS: Apple's CoreText and CoreFoundation frameworks list the faces
//!   (`CTFontCollectionCreateFromAvailableFonts`) and give each table of a face
//!   (`CTFontCopyTable`); Lean makes the sfnt from the tables. The calls are declared here; no
//!   crate is added.
//!
//! `FOAFNAUT_SYSTEM_FONTS=0` in the environment gives no inventory (for runs that must use the
//! pinned set only).

use std::path::PathBuf;
use std::sync::OnceLock;

use serde_json::{Value, json};

use crate::Result;

/// Most bytes of one face: the font byte limit of `FontPolicy.Limits`.
pub const MAX_FACE_BYTES: usize = 64 * 1024 * 1024;

/// Where the bytes of a face come from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FaceSource {
    /// A font file and the index of the face in it (a TrueType Collection has more than one).
    File { path: PathBuf, index: u32 },
    /// A CoreText face, by PostScript name: the host gives its tables (`form: tables`).
    CoreText { postscript: String },
}

/// One installed face, as the operating system lists it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SystemFace {
    /// Opaque to the engine: it gives the id back in the token of a choice.
    pub id: String,
    pub family: String,
    pub style: String,
    /// On the scale of `SystemInventory::weight_scale`.
    pub weight: i64,
    pub source: FaceSource,
}

/// The faces of the device and the platform name that the engine's tables use.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SystemInventory {
    /// `linux`, `macos` or `ios`.
    pub platform: String,
    /// `fontconfig` (80 is regular) or `coretext` (1000 times the weight trait; 0 is regular).
    pub weight_scale: String,
    pub faces: Vec<SystemFace>,
}

impl SystemInventory {
    /// Adds `platform`, `weightScale` and `systemFaces` to a `bundledFonts` request.
    pub fn add_to(&self, request: &mut Value) {
        request["platform"] = json!(self.platform);
        request["weightScale"] = json!(self.weight_scale);
        request["systemFaces"] = Value::Array(
            self.faces
                .iter()
                .map(|face| {
                    let (form, index) = match &face.source {
                        FaceSource::File { index, .. } => ("file", *index),
                        FaceSource::CoreText { .. } => ("tables", 0),
                    };
                    json!({"id":face.id,"family":face.family,"style":face.style,
                        "weight":face.weight,"form":form,"face":index})
                })
                .collect(),
        );
    }

    /// The bytes of the face `id`: the file (`form: file`), or the table list of the face
    /// (`form: tables`: records of tag, 32-bit big-endian length and data).
    pub fn bytes(&self, id: &str) -> Result<Vec<u8>> {
        let face = self
            .faces
            .iter()
            .find(|face| face.id == id)
            .ok_or_else(|| format!("system font {id:?} is not in the inventory"))?;
        match &face.source {
            FaceSource::File { path, .. } => {
                let size = std::fs::metadata(path)?.len();
                if size > MAX_FACE_BYTES as u64 {
                    return Err(format!("system font {}: {size} bytes", path.display()).into());
                }
                Ok(std::fs::read(path)?)
            }
            FaceSource::CoreText { postscript } => core_text_tables(postscript),
        }
    }
}

/// The faces of `fc-list --format '%{family[0]}\t%{style[0]}\t%{weight}\t%{file}\t%{index}\n'`.
/// A line with another shape is left out.
pub fn parse_fontconfig(text: &str) -> Vec<SystemFace> {
    text.lines()
        .filter_map(|line| {
            let mut parts = line.split('\t');
            let family = parts.next()?.trim();
            let style = parts.next()?.trim();
            let weight = parts.next()?.trim().parse().ok()?;
            let file = parts.next()?;
            let index: u32 = parts.next()?.trim().parse().ok()?;
            if family.is_empty() || file.is_empty() || parts.next().is_some() {
                return None;
            }
            Some(SystemFace {
                id: format!("{file}#{index}"),
                family: family.to_owned(),
                style: style.to_owned(),
                weight,
                source: FaceSource::File { path: PathBuf::from(file), index },
            })
        })
        .collect()
}

/// The fontconfig inventory (Linux and other Unix systems with fontconfig).
pub fn fontconfig() -> Result<SystemInventory> {
    let output = std::process::Command::new("fc-list")
        .args(["--format", "%{family[0]}\t%{style[0]}\t%{weight}\t%{file}\t%{index}\n"])
        .output()?;
    if !output.status.success() {
        return Err(format!("fc-list: {}", output.status).into());
    }
    let mut faces = parse_fontconfig(&String::from_utf8_lossy(&output.stdout));
    faces.sort_by(|a, b| a.id.cmp(&b.id));
    Ok(SystemInventory { platform: "linux".into(), weight_scale: "fontconfig".into(), faces })
}

/// The inventory of this device, made once for the process; `None` when the platform has none,
/// the listing failed (one line on standard error), or `FOAFNAUT_SYSTEM_FONTS=0`.
pub fn installed() -> Option<&'static SystemInventory> {
    static INVENTORY: OnceLock<Option<SystemInventory>> = OnceLock::new();
    INVENTORY
        .get_or_init(|| {
            if std::env::var("FOAFNAUT_SYSTEM_FONTS").is_ok_and(|value| value == "0") {
                return None;
            }
            match list_installed() {
                Ok(inventory) => inventory,
                Err(error) => {
                    eprintln!("{}", json!({"systemFonts":"listFailed","error":error.to_string()}));
                    None
                }
            }
        })
        .as_ref()
}

#[cfg(target_vendor = "apple")]
fn list_installed() -> Result<Option<SystemInventory>> {
    apple::inventory().map(Some)
}

#[cfg(all(unix, not(target_vendor = "apple"), not(target_os = "android")))]
fn list_installed() -> Result<Option<SystemInventory>> {
    fontconfig().map(Some)
}

/// Android has no fontconfig and no `fc-list` program. Its fonts are in `/system/fonts`, named
/// by `/system/etc/fonts.xml`; no reader of that file is written yet, so the Android host gives
/// no inventory and text uses the bundled fonts. This is no error: until 2026-12-07 the Linux
/// branch ran `fc-list` here and printed `listFailed` (No such file or directory) at each start
/// (moto g06, issue 1495). Expected failure: `tools/android/test_build_android.py`,
/// https://github.com/danbri/factoidal-core/issues/1495.
#[cfg(target_os = "android")]
fn list_installed() -> Result<Option<SystemInventory>> {
    Ok(None)
}

#[cfg(not(unix))]
fn list_installed() -> Result<Option<SystemInventory>> {
    Err("no system font listing on this platform".into())
}

#[cfg(target_vendor = "apple")]
fn core_text_tables(postscript: &str) -> Result<Vec<u8>> {
    apple::tables(postscript)
}

#[cfg(not(target_vendor = "apple"))]
fn core_text_tables(postscript: &str) -> Result<Vec<u8>> {
    Err(format!("system font {postscript:?}: CoreText is not on this platform").into())
}

/// Appends one record of the `tables` form.
pub fn push_table(out: &mut Vec<u8>, tag: u32, data: &[u8]) -> Result<()> {
    out.extend_from_slice(&tag.to_be_bytes());
    out.extend_from_slice(&u32::try_from(data.len())?.to_be_bytes());
    out.extend_from_slice(data);
    if out.len() > MAX_FACE_BYTES {
        return Err("system font tables exceed the font byte limit".into());
    }
    Ok(())
}

/// CoreText and CoreFoundation calls, declared here (Apple's public C API).
#[cfg(target_vendor = "apple")]
mod apple {
    use std::ffi::{c_char, c_void};

    use super::{FaceSource, SystemFace, SystemInventory, push_table};
    use crate::Result;

    type CFTypeRef = *const c_void;
    type CFStringRef = *const c_void;
    type CFArrayRef = *const c_void;
    type CFDataRef = *const c_void;
    type CFDictionaryRef = *const c_void;
    type CFNumberRef = *const c_void;
    type CTFontRef = *const c_void;

    const UTF8: u32 = 0x0800_0100;
    const NUMBER_DOUBLE: isize = 13;

    #[link(name = "CoreFoundation", kind = "framework")]
    unsafe extern "C" {
        fn CFRelease(cf: CFTypeRef);
        fn CFArrayGetCount(array: CFArrayRef) -> isize;
        fn CFArrayGetValueAtIndex(array: CFArrayRef, index: isize) -> *const c_void;
        fn CFStringGetLength(string: CFStringRef) -> isize;
        fn CFStringGetMaximumSizeForEncoding(length: isize, encoding: u32) -> isize;
        fn CFStringGetCString(string: CFStringRef, buffer: *mut c_char, size: isize, encoding: u32) -> u8;
        fn CFStringCreateWithBytes(
            allocator: *const c_void,
            bytes: *const u8,
            length: isize,
            encoding: u32,
            external: u8,
        ) -> CFStringRef;
        fn CFDataGetLength(data: CFDataRef) -> isize;
        fn CFDataGetBytePtr(data: CFDataRef) -> *const u8;
        fn CFDictionaryGetValue(dictionary: CFDictionaryRef, key: *const c_void) -> *const c_void;
        fn CFNumberGetValue(number: CFNumberRef, kind: isize, out: *mut c_void) -> u8;
    }

    #[link(name = "CoreText", kind = "framework")]
    unsafe extern "C" {
        static kCTFontFamilyNameAttribute: CFStringRef;
        static kCTFontStyleNameAttribute: CFStringRef;
        static kCTFontNameAttribute: CFStringRef;
        static kCTFontTraitsAttribute: CFStringRef;
        static kCTFontWeightTrait: CFStringRef;
        fn CTFontCollectionCreateFromAvailableFonts(options: CFDictionaryRef) -> CFTypeRef;
        fn CTFontCollectionCreateMatchingFontDescriptors(collection: CFTypeRef) -> CFArrayRef;
        fn CTFontDescriptorCopyAttribute(descriptor: *const c_void, attribute: CFStringRef) -> CFTypeRef;
        fn CTFontCreateWithName(name: CFStringRef, size: f64, matrix: *const c_void) -> CTFontRef;
        fn CTFontCopyPostScriptName(font: CTFontRef) -> CFStringRef;
        fn CTFontCopyAvailableTables(font: CTFontRef, options: u32) -> CFArrayRef;
        fn CTFontCopyTable(font: CTFontRef, tag: u32, options: u32) -> CFDataRef;
    }

    /// Releases a Core Foundation object at the end of a scope.
    struct Owned(CFTypeRef);
    impl Drop for Owned {
        fn drop(&mut self) {
            if !self.0.is_null() {
                // SAFETY: the object came from a Create or Copy call and is released once.
                unsafe { CFRelease(self.0) }
            }
        }
    }

    fn string(value: CFStringRef) -> Option<String> {
        if value.is_null() {
            return None;
        }
        // SAFETY: `value` is a live CFString; the buffer has the maximum UTF-8 size plus one.
        unsafe {
            let size = CFStringGetMaximumSizeForEncoding(CFStringGetLength(value), UTF8) + 1;
            let mut buffer = vec![0u8; usize::try_from(size).ok()?];
            if CFStringGetCString(value, buffer.as_mut_ptr().cast(), size, UTF8) == 0 {
                return None;
            }
            let end = buffer.iter().position(|&b| b == 0)?;
            buffer.truncate(end);
            String::from_utf8(buffer).ok()
        }
    }

    fn attribute(descriptor: *const c_void, key: CFStringRef) -> Option<String> {
        // SAFETY: a live descriptor and an attribute key of CoreText; the copy is released.
        let value = Owned(unsafe { CTFontDescriptorCopyAttribute(descriptor, key) });
        string(value.0)
    }

    fn weight(descriptor: *const c_void) -> i64 {
        // SAFETY: the traits attribute is a CFDictionary; the weight trait a CFNumber.
        unsafe {
            let traits = Owned(CTFontDescriptorCopyAttribute(descriptor, kCTFontTraitsAttribute));
            if traits.0.is_null() {
                return 0;
            }
            let number = CFDictionaryGetValue(traits.0, kCTFontWeightTrait);
            let mut value = 0f64;
            if number.is_null() || CFNumberGetValue(number, NUMBER_DOUBLE, (&raw mut value).cast()) == 0 {
                return 0;
            }
            (value * 1000.0).round() as i64
        }
    }

    pub(super) fn inventory() -> Result<SystemInventory> {
        let platform = if cfg!(target_os = "ios") { "ios" } else { "macos" };
        let mut faces = Vec::new();
        // SAFETY: the collection and the array are released by `Owned`; the descriptors belong
        // to the array.
        unsafe {
            let collection = Owned(CTFontCollectionCreateFromAvailableFonts(std::ptr::null()));
            if collection.0.is_null() {
                return Err("CoreText gave no font collection".into());
            }
            let descriptors = Owned(CTFontCollectionCreateMatchingFontDescriptors(collection.0));
            if descriptors.0.is_null() {
                return Err("CoreText gave no font descriptors".into());
            }
            for index in 0..CFArrayGetCount(descriptors.0) {
                let descriptor = CFArrayGetValueAtIndex(descriptors.0, index);
                let (Some(family), Some(postscript)) = (
                    attribute(descriptor, kCTFontFamilyNameAttribute),
                    attribute(descriptor, kCTFontNameAttribute),
                ) else {
                    continue;
                };
                faces.push(SystemFace {
                    id: postscript.clone(),
                    family,
                    style: attribute(descriptor, kCTFontStyleNameAttribute).unwrap_or_default(),
                    weight: weight(descriptor),
                    source: FaceSource::CoreText { postscript },
                });
            }
        }
        faces.sort_by(|a, b| a.id.cmp(&b.id));
        faces.dedup_by(|a, b| a.id == b.id);
        Ok(SystemInventory { platform: platform.into(), weight_scale: "coretext".into(), faces })
    }

    /// The tables of the face whose PostScript name is `postscript`, in the `tables` form.
    pub(super) fn tables(postscript: &str) -> Result<Vec<u8>> {
        // SAFETY: every object made here is released by `Owned`; the table tags are unboxed
        // values of the array (CTFontCopyAvailableTables).
        unsafe {
            let name = Owned(CFStringCreateWithBytes(std::ptr::null(), postscript.as_ptr(),
                isize::try_from(postscript.len())?, UTF8, 0));
            if name.0.is_null() {
                return Err("system font name".into());
            }
            let font = Owned(CTFontCreateWithName(name.0, 12.0, std::ptr::null()));
            if font.0.is_null() {
                return Err(format!("CoreText has no font {postscript:?}").into());
            }
            // CTFontCreateWithName answers a fallback font for an unknown name.
            let actual = Owned(CTFontCopyPostScriptName(font.0));
            if string(actual.0).as_deref() != Some(postscript) {
                return Err(format!("CoreText has no font {postscript:?}").into());
            }
            let tags = Owned(CTFontCopyAvailableTables(font.0, 0));
            if tags.0.is_null() {
                return Err(format!("CoreText gave no tables for {postscript:?}").into());
            }
            let mut out = Vec::new();
            for index in 0..CFArrayGetCount(tags.0) {
                let tag = CFArrayGetValueAtIndex(tags.0, index) as usize as u32;
                let data = Owned(CTFontCopyTable(font.0, tag, 0));
                if data.0.is_null() {
                    continue;
                }
                let length = usize::try_from(CFDataGetLength(data.0))?;
                let bytes = if length == 0 {
                    &[][..]
                } else {
                    std::slice::from_raw_parts(CFDataGetBytePtr(data.0), length)
                };
                push_table(&mut out, tag, bytes)?;
            }
            Ok(out)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fontconfig_lines_become_faces() {
        let text = "WenQuanYi Zen Hei\tRegular\t80\t/usr/share/fonts/wqy.ttc\t0\n\
                    WenQuanYi Zen Hei Sharp\tRegular\t80\t/usr/share/fonts/wqy.ttc\t2\n\
                    broken line\n\tRegular\t80\t/x.ttf\t0\n";
        let faces = parse_fontconfig(text);
        assert_eq!(faces.len(), 2);
        assert_eq!(faces[1].id, "/usr/share/fonts/wqy.ttc#2");
        assert_eq!(faces[1].source, FaceSource::File { path: "/usr/share/fonts/wqy.ttc".into(), index: 2 });
        let inventory = SystemInventory { platform: "linux".into(), weight_scale: "fontconfig".into(), faces };
        let mut request = json!({"op":"bundledFonts"});
        inventory.add_to(&mut request);
        assert_eq!(request["platform"], "linux");
        assert_eq!(request["systemFaces"][1]["face"], 2);
        assert_eq!(request["systemFaces"][1]["form"], "file");
        assert_eq!(request["systemFaces"][0]["weight"], 80);
        assert!(inventory.bytes("/nowhere#0").unwrap_err().to_string().contains("not in the inventory"));
    }

    /// On a machine with fontconfig: the listing gives faces, and the bytes of a listed file face
    /// are its file. With no `fc-list` the test says so and passes.
    #[test]
    fn fontconfig_listing_on_this_machine() {
        let Ok(inventory) = fontconfig() else {
            eprintln!("SKIP fontconfig: fc-list is not available");
            return;
        };
        let Some(face) = inventory.faces.iter().find(|face| matches!(face.source, FaceSource::File { .. })) else {
            eprintln!("SKIP fontconfig: no face installed");
            return;
        };
        let FaceSource::File { path, .. } = &face.source else { unreachable!() };
        assert_eq!(inventory.bytes(&face.id).unwrap(), std::fs::read(path).unwrap());
    }

    #[test]
    fn table_records() {
        let mut out = Vec::new();
        push_table(&mut out, u32::from_be_bytes(*b"head"), &[1, 2, 3]).unwrap();
        assert_eq!(out, [b'h', b'e', b'a', b'd', 0, 0, 0, 3, 1, 2, 3]);
    }
}
