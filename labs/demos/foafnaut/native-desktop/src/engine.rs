use std::cell::RefCell;
use std::ffi::{CStr, CString, c_char, c_void};
use std::os::unix::ffi::OsStrExt;
use std::path::{Component, Path, PathBuf};
use std::ptr::NonNull;
use std::time::{SystemTime, UNIX_EPOCH};

use serde::Deserialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use crate::profile::{CookieProfile, ProfileStore};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type NewSession = unsafe extern "C" fn() -> *mut c_void;
type FreeSession = unsafe extern "C" fn(*mut c_void);
type Call =
    unsafe extern "C" fn(*mut c_void, *const c_char, *const c_char, u32, u32) -> *mut c_char;
type FreeAnswer = unsafe extern "C" fn(*mut c_char);
type Decode = unsafe extern "C" fn(
    *const u8,
    u32,
    *const c_char,
    *const c_char,
    *const c_char,
) -> *mut c_char;
type LoadImage =
    unsafe extern "C" fn(*mut c_void, *const u8, u32, *const c_char, *const c_char) -> *mut c_char;
type LoadFont = unsafe extern "C" fn(
    *mut c_void,
    *const u8,
    u32,
    *const c_char,
    *const c_char,
    u32,
) -> *mut c_char;
type RenderPlan = unsafe extern "C" fn(
    *const c_char,
    *const c_char,
    u32,
    u32,
    u32,
    u32,
    u32,
    u32,
    u32,
) -> *mut c_char;

#[derive(Deserialize)]
pub struct TextResource {
    pub encoding: String,
    pub source: String,
}

pub struct DeviceLimits {
    pub uniform_bytes: u32,
    pub texture_dimension: u32,
    pub storage_bytes: u32,
    pub buffer_bytes: u32,
}

pub(crate) struct Library(NonNull<c_void>);

impl Library {
    pub(crate) fn open(path: &Path) -> Result<Self> {
        let path = CString::new(path.as_os_str().as_bytes())?;
        // SAFETY: the path is NUL-terminated and the handle is owned by Library.
        // The Lean task pool lives for the process. Closing our handle must not
        // unmap its code while a pool thread is still running.
        let flags = libc::RTLD_NOW | libc::RTLD_LOCAL | libc::RTLD_NODELETE;
        let handle = unsafe { libc::dlopen(path.as_ptr(), flags) };
        NonNull::new(handle).map(Self).ok_or_else(loader_error)
    }

    pub(crate) fn symbol(&self, name: &CStr) -> Result<NonNull<c_void>> {
        // SAFETY: the open library handle and symbol name remain valid for the call.
        let address = unsafe { libc::dlsym(self.0.as_ptr(), name.as_ptr()) };
        NonNull::new(address).ok_or_else(loader_error)
    }
}

impl Drop for Library {
    fn drop(&mut self) {
        // SAFETY: all sessions borrow the engine and have ended before the handle closes.
        unsafe { libc::dlclose(self.0.as_ptr()) };
    }
}

fn loader_error() -> Box<dyn std::error::Error> {
    // SAFETY: dlerror returns either null or a NUL-terminated message. Copy it immediately.
    let error = unsafe { libc::dlerror() };
    if error.is_null() {
        return "native engine loader returned a null pointer".into();
    }
    unsafe { CStr::from_ptr(error) }
        .to_string_lossy()
        .into_owned()
        .into()
}

pub struct Engine {
    library: Library,
    new_session: NewSession,
    font_directory: PathBuf,
    free_session: FreeSession,
    call: Call,
    free_answer: FreeAnswer,
    // One browser-session jar across tabs. Only Lean reads its format.
    http_cookies: RefCell<Option<String>>,
    cookie_profile: RefCell<Option<CookieProfile>>,
    document_encoding: RefCell<String>,
    script_mode: RefCell<String>,
    system_locale: RefCell<String>,
}

impl Engine {
    pub fn open(library: &Path) -> Result<Self> {
        let source = library.canonicalize()?;
        let directory = source
            .parent()
            .ok_or("native engine has no package directory")?;
        let font_directory = if cfg!(target_os = "macos") && directory.ends_with("Frameworks") {
            directory.join("../Resources/fonts")
        } else {
            directory.join("fonts")
        };
        let library = Library::open(&source)?;
        // SAFETY: these symbols have the signatures declared in web_render_shim.c.
        // The caller supplies the trusted Foafnaut native engine build.
        unsafe {
            Ok(Self {
                new_session: std::mem::transmute::<*mut c_void, NewSession>(
                    library.symbol(c"web_session_new")?.as_ptr(),
                ),
                free_session: std::mem::transmute::<*mut c_void, FreeSession>(
                    library.symbol(c"web_session_free")?.as_ptr(),
                ),
                call: std::mem::transmute::<*mut c_void, Call>(
                    library.symbol(c"web_session_call")?.as_ptr(),
                ),
                free_answer: std::mem::transmute::<*mut c_void, FreeAnswer>(
                    library.symbol(c"web_render_free")?.as_ptr(),
                ),
                library,
                font_directory,
                http_cookies: RefCell::new(None),
                cookie_profile: RefCell::new(None),
                document_encoding: RefCell::new(String::new()),
                script_mode: RefCell::new(String::new()),
                system_locale: RefCell::new(
                    ["LC_ALL", "LC_MESSAGES", "LANG"]
                        .into_iter()
                        .filter_map(|name| std::env::var(name).ok())
                        .find(|locale| !locale.is_empty())
                        .unwrap_or_default(),
                ),
            })
        }
    }

    pub(crate) fn script_mode(&self) -> std::cell::Ref<'_, String> {
        self.script_mode.borrow()
    }

    pub fn decode_document(&self, bytes: &[u8], content_type: &str) -> Result<TextResource> {
        self.decode_text(
            bytes,
            content_type,
            &self.document_encoding.borrow(),
            &self.system_locale.borrow(),
        )
    }

    pub fn decode_local_stylesheet(&self, bytes: &[u8]) -> Result<TextResource> {
        self.decode_text(bytes, "", "", "")
    }

    fn decode_text(
        &self,
        bytes: &[u8],
        content_type: &str,
        fallback: &str,
        locale: &str,
    ) -> Result<TextResource> {
        let content_type = CString::new(content_type)?;
        let fallback = CString::new(fallback)?;
        let locale = CString::new(locale)?;
        let symbol = self.library.symbol(c"web_document_decode2_call_bin")?;
        let length = u32::try_from(bytes.len())?;
        // SAFETY: the engine copies this live byte slice and the three
        // NUL-terminated strings before returning.
        let result = unsafe {
            let decode = std::mem::transmute::<*mut c_void, Decode>(symbol.as_ptr());
            decode(
                bytes.as_ptr(),
                length,
                content_type.as_ptr(),
                fallback.as_ptr(),
                locale.as_ptr(),
            )
        };
        let result = NonNull::new(result).ok_or("the engine returned no decoded document")?;
        // SAFETY: the result is an owned, NUL-terminated string from the engine.
        let html = (|| {
            let text = unsafe { CStr::from_ptr(result.as_ptr()) }.to_str()?;
            let (encoding, html) = text
                .split_once('\n')
                .ok_or("the engine returned no encoding label")?;
            Ok(TextResource {
                encoding: encoding.to_owned(),
                source: html.to_owned(),
            })
        })();
        unsafe { (self.free_answer)(result.as_ptr()) };
        html
    }

    pub fn render_plan(
        &self,
        mode: &CStr,
        format: &CStr,
        size: [u32; 2],
        floats: u32,
        limits: &DeviceLimits,
    ) -> Result<Value> {
        let symbol = self.library.symbol(c"web_render_plan")?;
        // SAFETY: this is the native shim's declared signature. The strings and
        // the engine library remain live for the call.
        let result = unsafe {
            let call = std::mem::transmute::<*mut c_void, RenderPlan>(symbol.as_ptr());
            call(
                mode.as_ptr(),
                format.as_ptr(),
                size[0],
                size[1],
                floats,
                limits.uniform_bytes,
                limits.texture_dimension,
                limits.storage_bytes,
                limits.buffer_bytes,
            )
        };
        self.read_answer(result)
    }

    fn read_answer(&self, result: *mut c_char) -> Result<Value> {
        let result = NonNull::new(result).ok_or("the native engine returned no answer")?;
        // SAFETY: the engine returns an owned, NUL-terminated string. Decode to an
        // owned result, then free the C allocation even when decoding fails.
        let decoded =
            unsafe { serde_json::from_slice::<Value>(CStr::from_ptr(result.as_ptr()).to_bytes()) };
        unsafe { (self.free_answer)(result.as_ptr()) };
        let decoded = decoded?;
        if let Some(message) = decoded["error"].as_str() {
            return Err(message.to_owned().into());
        }
        Ok(decoded)
    }

    pub fn session(&self) -> Result<Session<'_>> {
        // SAFETY: the engine is loaded and the returned pointer is owned by Session.
        let handle = NonNull::new(unsafe { (self.new_session)() })
            .ok_or("the native engine could not create a session")?;
        Ok(Session {
            engine: self,
            handle,
            font_plan: None,
        })
    }
}

pub struct Session<'a> {
    engine: &'a Engine,
    handle: NonNull<c_void>,
    pub(crate) font_plan: Option<(bool, crate::Viewport, Value)>,
}

#[derive(Deserialize)]
pub struct FontRequest {
    path: PathBuf,
    family: String,
    sha256: String,
    mode: u32,
}

impl<'engine> Session<'engine> {
    pub(crate) fn http1_stream(&self) -> Result<crate::http1::stream::Http1Stream<'engine>> {
        crate::http1::stream::Http1Stream::load(&self.engine.library)
    }

    pub(crate) fn http1(&self) -> Result<crate::http1::Http1<'engine>> {
        crate::http1::Http1::load(&self.engine.library)
    }
}

impl Session<'_> {
    pub fn identity(&self) -> NonNull<c_void> {
        self.handle
    }

    pub(crate) fn native_library(&self) -> &Library {
        &self.engine.library
    }

    pub(crate) fn script_mode(&self) -> std::cell::Ref<'_, String> {
        self.engine.script_mode()
    }

    pub(crate) fn set_script_mode(&self, mode: String) {
        self.engine.script_mode.replace(mode);
    }

    pub(crate) fn document_encoding(&self) -> std::cell::Ref<'_, String> {
        self.engine.document_encoding.borrow()
    }

    pub(crate) fn system_locale(&self) -> std::cell::Ref<'_, String> {
        self.engine.system_locale.borrow()
    }

    #[cfg(target_os = "macos")]
    pub(crate) fn supply_system_locale(&self, preferred: impl FnOnce() -> Option<String>) {
        let mut locale = self.engine.system_locale.borrow_mut();
        if locale.is_empty()
            && let Some(preferred) = preferred()
        {
            *locale = preferred;
        }
    }

    pub(crate) fn set_document_encoding(&self, encoding: String) {
        self.engine.document_encoding.replace(encoding);
    }

    pub(crate) fn attach_cookie_profile(&mut self, store: &ProfileStore) -> Result<()> {
        let (profile, saved) = store.cookies()?;
        if !saved.is_empty() {
            let jar = self.persistent_cookies(&saved)?;
            self.engine.http_cookies.replace(Some(jar));
        }
        self.engine.cookie_profile.replace(Some(profile));
        Ok(())
    }

    fn persistent_cookies(&mut self, wire: &str) -> Result<String> {
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)?
            .as_secs()
            .to_string();
        let mut reply = self.call(
            "",
            &json!({"op":"cookies","action":"nativeKeep","jar":wire,"now":now}),
            [1, 1],
        )?;
        let Value::String(snapshot) = reply["jar"].take() else {
            return Err("invalid persistent cookie jar reply".into());
        };
        Ok(snapshot)
    }

    pub(crate) fn call_network(&mut self, mut request: Value) -> Result<Value> {
        let mut cookies = self.engine.http_cookies.borrow_mut();
        // A new browser has no cookie state to send on start or DNS. Only
        // the HTTP reply can introduce a new jar, as decided by Lean.
        if cookies.is_some() || request["answer"]["headers"].is_array() {
            let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs();
            request["cookieNow"] = now.into();
        }
        if let Some(jar) = cookies.as_ref() {
            request["cookieJar"] = Value::String(jar.clone());
        }
        let mut answer = self.call("", &request, [1, 1])?;
        if let Some(jar) = answer
            .as_object_mut()
            .and_then(|fields| fields.remove("cookieJar"))
        {
            let Value::String(jar) = jar else {
                return Err("invalid native cookie jar reply".into());
            };
            if cookies.as_ref() != Some(&jar) {
                let mut profile = self.engine.cookie_profile.borrow_mut();
                if let Some(storage) = profile.as_mut()
                    && let Err(error) = self
                        .persistent_cookies(&jar)
                        .and_then(|snapshot| storage.schedule(snapshot).map_err(Into::into))
                {
                    eprintln!("Foafnaut stopped saving cookies: {error}");
                    *profile = None;
                }
                *cookies = Some(jar);
            }
        }
        Ok(answer)
    }

    pub fn load_font(&mut self, font: FontRequest) -> Result<()> {
        let answer_field = match font.mode {
            0 | 1 => "family",
            3 => "serif",
            4 => "mono",
            _ => return Err("unexpected bundled font load mode".into()),
        };
        if font.path.components().count() != 2
            || !font
                .path
                .components()
                .all(|part| matches!(part, Component::Normal(_)))
        {
            return Err("invalid bundled font path".into());
        }
        let path = self.engine.font_directory.join(font.path);
        let bytes = std::fs::read(&path)?;
        if format!("{:x}", Sha256::digest(&bytes)) != font.sha256 {
            return Err(format!("bundled font checksum mismatch: {}", path.display()).into());
        }
        let family = CString::new(font.family)?;
        let sha256 = CString::new(font.sha256)?;
        let length = u32::try_from(bytes.len())?;
        let symbol = self.engine.library.symbol(c"web_session_font_call_bin")?;
        // SAFETY: the native shim copies the font bytes and both strings during
        // this call. This session stays live and is exclusively borrowed.
        let answer = unsafe {
            let call = std::mem::transmute::<*mut c_void, LoadFont>(symbol.as_ptr());
            call(
                self.handle.as_ptr(),
                bytes.as_ptr(),
                length,
                family.as_ptr(),
                sha256.as_ptr(),
                font.mode,
            )
        };
        let answer = self.engine.read_answer(answer)?;
        if answer[answer_field].as_str() != Some(family.to_str()?)
            || answer["glyphs"].as_u64().unwrap_or(0) == 0
        {
            return Err(format!("the native engine did not load {family:?}: {answer}").into());
        }
        Ok(())
    }

    pub fn decode_resource(
        &self,
        bytes: &[u8],
        content_type: &str,
        environment: &str,
        kind: &str,
    ) -> Result<TextResource> {
        let symbol = self
            .engine
            .library
            .symbol(c"web_resource_decode_call_bin")?;
        let content_type = CString::new(content_type)?;
        let environment = CString::new(environment)?;
        let kind = CString::new(kind)?;
        let length = u32::try_from(bytes.len())?;
        // SAFETY: the engine copies the slice and the three C strings during the call.
        let result = unsafe {
            let decode = std::mem::transmute::<*mut c_void, Decode>(symbol.as_ptr());
            decode(
                bytes.as_ptr(),
                length,
                content_type.as_ptr(),
                environment.as_ptr(),
                kind.as_ptr(),
            )
        };
        Ok(serde_json::from_value(self.engine.read_answer(result)?)?)
    }

    pub fn native_link_hit(&mut self, frame: u64, x: i32, y: i32) -> Result<Value> {
        self.call(
            "",
            &serde_json::json!({"op":"nativeLinkHit","frame":frame,"x":x,"y":y}),
            [1, 1],
        )
    }

    pub fn load_image(&mut self, bytes: &[u8], key: &str, sha256: &str) -> Result<()> {
        let address = self.engine.library.symbol(c"web_session_image_call_bin")?;
        let length = u32::try_from(bytes.len())?;
        let key = CString::new(key)?;
        let sha256 = CString::new(sha256)?;
        // SAFETY: the C shim copies the bytes and strings during this call.
        // The session is still live and exclusively borrowed.
        let result = unsafe {
            let load = std::mem::transmute::<*mut c_void, LoadImage>(address.as_ptr());
            load(
                self.handle.as_ptr(),
                bytes.as_ptr(),
                length,
                key.as_ptr(),
                sha256.as_ptr(),
            )
        };
        self.engine.read_answer(result)?;
        Ok(())
    }

    pub fn call(&mut self, html: &str, request: &Value, size: [u32; 2]) -> Result<Value> {
        let html = CString::new(html)?;
        let request = CString::new(serde_json::to_vec(request)?)?;
        // SAFETY: this session is live and exclusively borrowed. Both strings remain
        // NUL-terminated and live throughout the call.
        let result = unsafe {
            (self.engine.call)(
                self.handle.as_ptr(),
                html.as_ptr(),
                request.as_ptr(),
                size[0],
                size[1],
            )
        };
        self.engine.read_answer(result)
    }

    #[cfg(target_os = "macos")]
    pub fn append_render_pixels(
        &mut self,
        html: &str,
        request: &Value,
        size: [u32; 2],
        output: &mut Vec<u8>,
    ) -> Result<()> {
        type CallBinary = unsafe extern "C" fn(
            *mut c_void,
            *const c_char,
            *const c_char,
            u32,
            u32,
            *mut u32,
        ) -> *mut u8;
        let symbol = self.engine.library.symbol(c"web_session_call_bin")?;
        let html = CString::new(html)?;
        let request = CString::new(serde_json::to_vec(request)?)?;
        let mut length = 0;
        // SAFETY: the trusted engine's session and both strings remain live.
        let answer = unsafe {
            let call = std::mem::transmute::<*mut c_void, CallBinary>(symbol.as_ptr());
            call(
                self.handle.as_ptr(),
                html.as_ptr(),
                request.as_ptr(),
                size[0],
                size[1],
                &mut length,
            )
        };
        let answer = NonNull::new(answer).ok_or("the renderer returned no print data")?;
        let result = (|| {
            // SAFETY: the owned answer remains live while the section is borrowed.
            let bytes = unsafe { std::slice::from_raw_parts(answer.as_ptr(), length as usize) };
            let pixels = render_pixel_section(bytes)?;
            let expected = (size[0] as usize)
                .checked_mul(size[1] as usize)
                .and_then(|area| area.checked_mul(4))
                .ok_or("invalid print raster size")?;
            if pixels.len() != expected {
                return Err("wrong byte length for the Lean print raster".into());
            }
            output.extend_from_slice(pixels);
            Ok(())
        })();
        // SAFETY: web_render_free releases the C shim's owned buffer.
        unsafe { (self.engine.free_answer)(answer.as_ptr().cast()) };
        result
    }
}

#[cfg(target_os = "macos")]
fn render_pixel_section(bytes: &[u8]) -> Result<&[u8]> {
    let word = |location: usize| -> Option<usize> {
        let field = bytes.get(location..location.checked_add(4)?)?;
        Some(u32::from_le_bytes(field.try_into().ok()?) as usize)
    };
    let malformed = "invalid Lean binary render answer";
    if word(0) != Some(bytes.len()) {
        return Err(malformed.into());
    }
    let section_count = word(8).ok_or(malformed)?;
    let head_start = section_count
        .checked_mul(4)
        .and_then(|n| n.checked_add(12))
        .ok_or(malformed)?;
    let head_end = head_start
        .checked_add(word(4).ok_or(malformed)?)
        .ok_or(malformed)?;
    let head: Value = serde_json::from_slice(bytes.get(head_start..head_end).ok_or(malformed)?)?;
    if let Some(error) = head["error"].as_str() {
        return Err(error.to_owned().into());
    }
    let wanted = head["pixelsSection"]
        .as_u64()
        .and_then(|index| usize::try_from(index).ok())
        .ok_or("missing Lean print pixel section")?;
    if wanted >= section_count {
        return Err(malformed.into());
    }
    let mut start = head_end;
    for index in 0..wanted {
        let length = word(12 + index * 4).ok_or(malformed)?;
        let aligned = length.checked_add(3).ok_or(malformed)? & !3;
        start = start.checked_add(aligned).ok_or(malformed)?;
    }
    let length = word(12 + wanted * 4).ok_or(malformed)?;
    let end = start.checked_add(length).ok_or(malformed)?;
    bytes.get(start..end).ok_or_else(|| malformed.into())
}

impl Session<'_> {
    pub fn load_web_font(&mut self, bytes: &[u8], sha256: &str) -> Result<()> {
        type LoadWebFont = unsafe extern "C" fn(
            *mut c_void,
            *const u8,
            u32,
            *const c_char,
            *const c_char,
            u32,
        ) -> *mut c_char;

        let address = self.engine.library.symbol(c"web_session_font_call_bin")?;
        let length = u32::try_from(bytes.len())?;
        let sha256 = CString::new(sha256)?;
        // SAFETY: this session and the buffers stay live until the C shim copies
        // the bytes. The family's URL binding comes from the document layout.
        let result = unsafe {
            let load = std::mem::transmute::<*mut c_void, LoadWebFont>(address.as_ptr());
            load(
                self.handle.as_ptr(),
                bytes.as_ptr(),
                length,
                c"".as_ptr(),
                sha256.as_ptr(),
                2,
            )
        };
        self.engine.read_answer(result)?;
        Ok(())
    }
}

impl Drop for Session<'_> {
    fn drop(&mut self) {
        // SAFETY: this is the only owner of the session and the engine is still loaded.
        unsafe { (self.engine.free_session)(self.handle.as_ptr()) };
    }
}
