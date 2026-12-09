//! The iOS adapter of the shared browser controller (`native-core` `navigation::Browser`).
//!
//! Issue https://github.com/danbri/factoidal-core/issues/1473, steps 1 and 2. The engine
//! draws the chrome and decides every browser action: hit tests, address edits, routes, history
//! and the pending navigation (`shellHit`, `shellText`, `shellKey`, `shellRoute`, `command`,
//! `shellPendingNavigation`, `historyPush`). This module gives the controller UIKit facts (touch
//! positions in device pixels, typed characters, HID key usages) and does the loads: the
//! engine's built-in pages and the page bundled in the app here, other addresses through the
//! network loader that the caller gives (`network.rs`).

use std::cell::RefCell;

use bubblepop_native_core::input::Event;
use bubblepop_native_core::navigation::{
    self as shared, Clipboard, CommandKey, FileGrant, Host, LinkAction, NavigationEnd, PageViewport,
    TabIntent,
};
use bubblepop_native_core::query::EngineQuery;
use serde_json::{Value, json};

use crate::Result;
use crate::offline_page::{OFFLINE_URL, OfflinePage};
use crate::profile::{Profile, SharedProfile};

/// Event kinds of the native event ABI (`native-core` `input::Event`) that UIKit sends.
pub(super) const TOUCH_DOWN: u32 = 2;
pub(super) const TOUCH_UP: u32 = 4;
/// One typed code point in `a` (`shellText`).
pub(super) const TEXT: u32 = 9;
/// A key down: `a` is the USB HID keyboard usage (`UIKeyboardHIDUsage`), `b` the modifiers.
pub(super) const KEY: u32 = 16;

/// UIKit has no file picker in this host: no grant can be made.
#[derive(Clone)]
pub(super) enum NoFile {}

impl FileGrant for NoFile {
    fn url(&self) -> &str {
        match *self {}
    }
}

pub(super) struct IosHost;

impl Host for IosHost {
    const PLATFORM: &'static str = "ios";
    /// Settings has the field for the remote LWS pod (`WebRoute.storageRootForm`).
    const STORAGE_ROOT_FORM: bool = true;
    /// The engine answers settings, bookmark and history commands as profile edits.
    const NATIVE_PROFILE: bool = true;
    /// iOS and Android draw the keyboard on the screen (the start page keeps the focus, `open_start`).
    const SCREEN_KEYBOARD: bool = true;

    fn field_key(event: &Event) -> Option<(i32, i32)> {
        field_key(event)
    }

    fn command_key(event: &Event) -> Option<CommandKey> {
        command_key(event)
    }
}

/// A hardware keyboard's edit keys with Command (an iPad keyboard; UIKit's `paste:`, `copy:`,
/// `cut:` and `selectAll:` come here as the same key facts): the key name of the engine's key
/// table (`WebHistory.keyCommand`, which gives iOS the macOS keys). Other keys: none.
pub(super) fn command_key(event: &Event) -> Option<CommandKey> {
    if event.kind != KEY || event.b & 2 == 0 {
        return None;
    }
    let key = match event.a {
        0x04 => "a",
        0x06 => "c",
        0x19 => "v",
        0x1B => "x",
        0x1D => "z",
        _ => return None,
    };
    let modifier = [(1, "shift"), (8, "control"), (4, "alt"), (2, "command")]
        .into_iter()
        .filter_map(|(mask, token)| (event.b & mask != 0).then_some(token))
        .collect::<Vec<_>>()
        .join("+");
    Some(CommandKey::Named { key, modifier })
}

/// Translates a UIKit key fact (HID usage) to the key code of the existing `shellKey` wire, the
/// codes that the desktop hosts send. The engine decides what each key does.
pub(super) fn field_key(event: &Event) -> Option<(i32, i32)> {
    if event.kind != KEY {
        return None;
    }
    let key = match event.a {
        0x28 | 0x58 => 36, // Return, keypad Enter
        0x2B => 48,        // Tab
        0x29 => 53,        // Escape
        0x2A => 51,        // Backspace (UIKeyInput deleteBackward)
        0x4C => 117,       // Delete forward
        0x50 => 123,       // Left arrow
        0x4F => 124,       // Right arrow
        0x4A => 115,       // Home
        0x4D => 119,       // End
        _ => return None,
    };
    Some((key, event.b))
}

/// What one key of the soft or hardware keyboard is for the page's focused text control (issue
/// https://github.com/danbri/factoidal-core/issues/1473). The page gets it on the path of the
/// desktop host's keys (`WebScripts` action `key`: `text`, or `mac` and `modifiers`); the engine
/// decides the edit, and Enter submits the form (`DOM.FormControls.implicitSubmission`).
#[derive(Debug, PartialEq)]
pub(super) enum PageKey {
    /// The fields of the `key` action.
    Send(Value),
    /// Command-V: the app reads the pasteboard and gives the text back as typed text
    /// (`{"paste":"page"}` host action).
    Paste,
    /// Escape, which the iOS hide-keyboard button sends: hide the keyboard (Safari ends the
    /// editing), and send the key to the page.
    Hide(Value),
    Ignore,
}

/// The page form of a key fact of the iOS and Android hosts (`TEXT` with a code point, or `KEY`
/// with a USB HID usage and the modifiers in `flags`).
pub(super) fn page_key(kind: u32, key: i32, flags: u32) -> PageKey {
    if kind == TEXT {
        return match u32::try_from(key).ok().and_then(char::from_u32) {
            Some(c) => PageKey::Send(json!({"text":c.to_string()})),
            None => PageKey::Ignore,
        };
    }
    let event = Event { kind, a: key, b: i32::try_from(flags & 15).unwrap_or(0), time: 0, flags: 0 };
    if let Some(CommandKey::Named { key: name, .. }) = command_key(&event) {
        // macOS virtual key codes of the letters (the desktop hosts' wire).
        let mac = match name {
            "v" => return PageKey::Paste,
            "a" => 0,
            "c" => 8,
            "x" => 7,
            "z" => 6,
            _ => return PageKey::Ignore,
        };
        return PageKey::Send(json!({"mac":mac,"modifiers":event.b}));
    }
    match field_key(&event) {
        Some((53, modifiers)) => PageKey::Hide(json!({"mac":53,"modifiers":modifiers})),
        Some((mac, modifiers)) => PageKey::Send(json!({"mac":mac,"modifiers":modifiers})),
        None => PageKey::Ignore,
    }
}

pub(super) type Browser = shared::Browser<NoFile, IosHost>;
pub(super) type Destination = shared::Destination<NoFile>;

/// The address field's clipboard is UIKit's general pasteboard, reached through the app (issue
/// 1473). A write is kept here until the input ends, then goes out as the host action
/// `{"copy":TEXT}`. A read is never made here: the engine asks for a paste (`Input::paste`),
/// the app reads `UIPasteboard` then (each read shows the person a paste notice on iOS) and
/// gives the text back with `bpk_view_paste`.
#[derive(Default)]
pub(super) struct Pasteboard(RefCell<Option<String>>);

impl Pasteboard {
    fn take_written(&self) -> Option<String> {
        self.0.borrow_mut().take()
    }
}

impl Clipboard for Pasteboard {
    fn read(&self) -> String {
        String::new()
    }

    fn write(&self, text: &str) {
        *self.0.borrow_mut() = Some(text.to_owned());
    }

    fn defers_read(&self) -> bool {
        true
    }
}

/// What one input did.
#[derive(Default)]
pub(super) struct Input {
    /// The chrome took the input: the page gets no touch.
    pub consumed: bool,
    pub redraw: bool,
    /// A destination that the engine chose (address bar, chrome control, link).
    pub destination: Option<Destination>,
    /// An action of the engine that this host does not carry out yet (console, find...).
    pub unsupported: Option<&'static str>,
    /// A tab change that the engine chose (new tab, select, close), with its destination.
    pub tab: Option<TabIntent<NoFile>>,
    /// The committed document again with a new source (Settings after a change): restart it.
    pub reload: Option<(String, String)>,
    /// Text that an engine menu item copies; the host puts it on the system pasteboard.
    pub copy: Option<String>,
    /// An address that the engine's touch menu shares; the host shows the system share sheet.
    pub share: Option<String>,
    /// The engine asks for a haptic on a press (issue 1609): "press". The app plays it with the
    /// OS (`UIImpactFeedbackGenerator`, `HapticFeedbackConstants.VIRTUAL_KEY`).
    pub haptic: Option<String>,
    /// The engine asks for the pasteboard's text: "paste" or "pasteGo". The app reads
    /// `UIPasteboard` and calls `bpk_view_paste` with the same name.
    pub paste: Option<&'static str>,
    /// A row of the edit menu of the page's focused text control (issue 1518): "paste" (the app
    /// reads `UIPasteboard`, the text goes to the control as typed text) or "selectAll". The
    /// frame loop does it (`frame_loop.rs`, `page_text_edit`).
    pub page_text_edit: Option<&'static str>,
    /// The pod's access token that Settings saved ("" removes it); the app keeps it in the
    /// Keychain. Never logged.
    pub pod_token: Option<String>,
}

/// The end of a navigation.
pub(super) enum Navigated<Q> {
    /// The new document, its URL and its engine session; the browser has committed it.
    Loaded {
        session: Q,
        url: String,
        source: String,
    },
    /// The load failed; the engine's navigation state says so (`loadFailed` of the shell).
    Failed(String),
    /// The load failed and the engine chose the offline page (`navigationFailure`): show it in a
    /// new session with `show_offline`. The navigation state stays failed.
    Offline { destination: Destination, reason: String },
    /// The engine did not apply the end (a later navigation replaced this one).
    Stale,
}

/// The facts of a network load that failed, for the engine's `navigationFailure`: the HTTP
/// status of a response (0 for none) and the host's fact about the wire that failed
/// (`dns`, `refused`, `reset`, `timeout`, `unreachable`, `tls`, `protocol`, `other`; "" when no
/// wire failed). The engine decides what they mean.
/// This host writes and reads bookmarks and history in the remote pod of Settings
/// (https://github.com/danbri/factoidal-core/issues/1500): Lean's sync (`WebPod.lean`), carried by
/// the runner that the view host gives (`set_pod_runner`; `pod.rs` on iOS and Android).
pub(crate) const POD_TRANSPORT: bool = true;

/// The runner of pod syncs (`native-core` `pod::PodRunner`; `pod.rs` on iOS and Android).
pub(crate) use bubblepop_native_core::pod::PodRunner;

/// The runner of the feeds of the new tab page (`native-core` `feeds::FeedRunner`; `pod.rs`).
pub(crate) use bubblepop_native_core::feeds::FeedRunner;

/// The platform of this build for Lean's choice of the token store (`WebPod.tokenStore`).
pub(crate) const HOST_OS: &str = if cfg!(target_os = "android") { "android" } else { "ios" };


#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub(crate) struct LoadFailure {
    pub why: String,
    pub status: u64,
    pub transport: String,
    /// The raw error number of the operating system for the failed wire, 0 for none; the
    /// engine classes a number whose kind the host could not name (`WebShell.errnoTransport`).
    pub errno: i32,
    /// The family of `errno` (`wire_fact::OS_FAMILY`: `darwin`, `linux`), "" for none.
    pub os: String,
}

impl std::fmt::Display for LoadFailure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.why)
    }
}

impl std::error::Error for LoadFailure {}

impl LoadFailure {
    /// The facts of `error`: those of a `LoadFailure`, else no status and no transport fact.
    pub fn of(error: &(dyn std::error::Error + 'static)) -> Self {
        match error.downcast_ref::<Self>() {
            Some(failure) => failure.clone(),
            None => Self { why: error.to_string(), ..Self::default() },
        }
    }
}

/// A navigation that the engine started and that has not ended.
pub(super) struct Pending {
    serial: u64,
    committed: String,
    pub destination: Destination,
}

/// A value that one thread makes and gives to another, and that no two threads use at the same
/// time. The engine sessions in it are safe to move: the engine runs calls on two sessions on
/// two threads, and each session's calls one at a time (`web_render_shim.c`, `lock`).
struct Moved<T>(T);
// SAFETY: see the type's comment: the value is used by one thread at a time.
unsafe impl<T> Send for Moved<T> {}

/// The facts of one load that its thread writes and the main thread reads (issue 1473): the
/// load was cancelled (a newer navigation of the tab, Stop), the document's bytes are done, and
/// the subresources started and done. The engine decides the progress bar from them
/// (`WebShell.loadPermille`); the network code stops at the next wire after a cancel.
#[derive(Default)]
pub(super) struct LoadState {
    cancelled: std::sync::atomic::AtomicBool,
    document: std::sync::atomic::AtomicBool,
    started: std::sync::atomic::AtomicU32,
    done: std::sync::atomic::AtomicU32,
}

thread_local! {
    /// The load of this navigation thread (`Background::spawn`); none on other threads.
    static LOAD: RefCell<Option<std::sync::Arc<LoadState>>> = const { RefCell::new(None) };
}

/// The step of a load that its thread reports (`load_fact`).
#[derive(Clone, Copy)]
pub(super) enum LoadStep {
    Document,
    ResourceStarted,
    ResourceDone,
}

/// True when the load of this thread was cancelled: start no new wire.
pub(super) fn load_cancelled() -> bool {
    LOAD.with(|load| load.borrow().as_ref().is_some_and(|state| state.cancelled.load(std::sync::atomic::Ordering::Relaxed)))
}

/// Notes a step of the load of this thread (no effect on other threads).
pub(super) fn load_fact(step: LoadStep) {
    use std::sync::atomic::Ordering::Relaxed;
    LOAD.with(|load| {
        if let Some(state) = load.borrow().as_ref() {
            match step {
                LoadStep::Document => state.document.store(true, Relaxed),
                LoadStep::ResourceStarted => { state.started.fetch_add(1, Relaxed); }
                LoadStep::ResourceDone => { state.done.fetch_add(1, Relaxed); }
            }
        }
    });
}

/// A load on its own thread (`std::thread`), so that touches and frames go on while the network
/// works. The main thread asks for the result with `poll`. Drop it to supersede the load: the
/// load is cancelled (no new wire starts; `load_cancelled`) and the thread's result is dropped
/// on that thread.
pub(super) struct Background<T> {
    receiver: std::sync::mpsc::Receiver<Moved<T>>,
    state: CancelOnDrop,
    started: std::time::Instant,
    pub pending: Pending,
}

/// The load's facts; dropping the owner cancels the load.
struct CancelOnDrop(std::sync::Arc<LoadState>);

impl Drop for CancelOnDrop {
    fn drop(&mut self) {
        self.0.cancelled.store(true, std::sync::atomic::Ordering::Relaxed);
    }
}

impl<T: 'static> Background<T> {
    pub fn spawn(pending: Pending, job: impl FnOnce() -> T + 'static) -> Result<Self> {
        let (sender, receiver) = std::sync::mpsc::channel();
        let job = Moved(job);
        let state = std::sync::Arc::new(LoadState::default());
        let shared = std::sync::Arc::clone(&state);
        std::thread::Builder::new()
            .name("bubblepop-navigation".into())
            .spawn(move || {
                let job = job;
                LOAD.with(|load| *load.borrow_mut() = Some(shared));
                // A superseded load has no receiver: its result is dropped here.
                let _ = sender.send(Moved((job.0)()));
            })?;
        Ok(Self { receiver, state: CancelOnDrop(state), started: std::time::Instant::now(), pending })
    }

    /// The facts of the load for the engine's progress bar (`loadProgress` of the shell):
    /// `elapsedMs` in steps of 50 ms, so that a poll redraws only when a fact changed.
    pub fn progress(&self) -> Value {
        use std::sync::atomic::Ordering::Relaxed;
        let elapsed = u64::try_from(self.started.elapsed().as_millis()).unwrap_or(u64::MAX) / 50 * 50;
        let state = &self.state.0;
        json!({"elapsedMs":elapsed,"document":state.document.load(Relaxed),
            "started":state.started.load(Relaxed),"done":state.done.load(Relaxed)})
    }

    /// The result when the load has ended; Err when its thread ended with no result.
    pub fn poll(&self) -> Option<std::result::Result<T, String>> {
        match self.receiver.try_recv() {
            Ok(Moved(value)) => Some(Ok(value)),
            Err(std::sync::mpsc::TryRecvError::Empty) => None,
            Err(std::sync::mpsc::TryRecvError::Disconnected) => {
                Some(Err("the navigation thread ended with no result".to_owned()))
            }
        }
    }
}

pub(super) struct BrowserView {
    pub browser: Browser,
    committed: String,
    bundled_url: String,
    bundled_source: String,
    clipboard: Pasteboard,
    page_size: Option<([u32; 2], Value, PageViewport)>,
    /// Content movement of one-finger pans and flings not yet sent (`wheelMotion`: device
    /// pixels, positive when the content moves down, as the desktop trackpad sends it).
    wheel: i64,
    /// The last text zoom that the engine gave for a page (`textSizeFor`, issue 1568): its key
    /// (the committed address, the zoom unit, the generation of the system text facts and of the
    /// saved sizes) and the zoom (`textScalePercent`).
    text_size: Option<((String, u32, u64, u64), u64)>,
    /// Increased when a saved text size can have changed (a Settings change, a pinch).
    text_size_generation: u64,
    /// The rubber band (boring mode, UIScrollView): the pull past an edge that the engine gave
    /// (`overscroll`, rows; positive past the top), whether a finger or a fling moves the page
    /// (`overscrollElastic`), and the time the finger lifted with a pull (`overscrollMs`). The
    /// engine decides the pull, the rows shown and the end of the return.
    pull: i64,
    elastic: bool,
    released: Option<std::time::Instant>,
    /// The fling after a pan (`WebHistory.flingStart`, `flingStep`): the engine's state, passed
    /// back on each display tick, and the travel still to come in device pixels
    /// (`flingRemaining` of the frame request: the engine holds scroll tiles that far ahead).
    fling: Option<Value>,
    fling_rows: u64,
    /// Bookmarks, history and settings (`profile.rs`); one for all tabs.
    profile: SharedProfile,
    /// The source of the committed document, to start it again (tab switch, Settings refresh).
    source: String,
    /// The built-in page kind of the committed document (`settings`, `bookmarks`, ...).
    page: Option<String>,
    /// The page script engine chosen in Settings ("" for the engine's default).
    pub scripts: String,
    /// The offline page that the app bundles (`bpk_view_set_offline_page`); None: a failed load
    /// keeps the old page on the screen.
    offline: Option<std::rc::Rc<OfflinePage>>,
    /// The runner of pod syncs (`set_pod_runner`); None: no sync runs (the copy keeps the changes).
    pod_runner: Option<PodRunner>,
    /// The runner of feed fetches (`set_feed_runner`); None: the new tab page shows the cache.
    feed_runner: Option<FeedRunner>,
    /// The person asked for a pod sync (a token, an address or "Sync now"): Settings is made again
    /// when the next sync ends (`settings_reload`).
    pod_asked: bool,
}

/// The phases of a scroll gesture (`bpk_view_scroll_phase`).
pub const SCROLL_TOUCHING: u32 = 1;
pub const SCROLL_FLINGING: u32 = 2;
pub const SCROLL_ENDED: u32 = 3;

/// Bits of `fling_step` (`bpk_view_fling_step`): the page moved; the fling goes on.
pub const FLING_MOVED: u32 = 1;
pub const FLING_RUNNING: u32 = 2;

impl BrowserView {
    /// Opens the browser on the bundled document (`url`, `source`) with chrome at `scale`
    /// device pixels per CSS pixel.
    pub fn open(page: &mut impl EngineQuery, url: &str, source: &str, scale: u32) -> Result<Self> {
        Self::open_with(page, url, source, scale, Profile::shared())
    }

    /// Opens the browser on the new tab page with its feeds (owner, 2026-12-08: "Also we need a
    /// start page"), keeping the bundled document (`url`, `source`) at its address for the link of
    /// the new tab page (`foafnaut://app/NAME`). The engine decides the focus at app start
    /// (`Browser::open_as`): the keyboard does not cover the start page.
    pub fn open_start(page: &mut impl EngineQuery, url: &str, source: &str, scale: u32) -> Result<Self> {
        let profile = Profile::shared();
        let (start, start_source) = new_tab_page(&mut profile.borrow_mut(), page)?;
        let mut view = Self::open_inner(page, &start, &start_source, scale, profile, true)?;
        view.bundled_url = url.to_owned();
        view.bundled_source = source.to_owned();
        view.page = Some("newtab".to_owned());
        Ok(view)
    }

    /// `open` with the profile `profile` (shared by the tabs of one view).
    pub fn open_with(
        page: &mut impl EngineQuery,
        url: &str,
        source: &str,
        scale: u32,
        profile: SharedProfile,
    ) -> Result<Self> {
        Self::open_inner(page, url, source, scale, profile, false)
    }

    fn open_inner(
        page: &mut impl EngineQuery,
        url: &str,
        source: &str,
        scale: u32,
        profile: SharedProfile,
        app_start: bool,
    ) -> Result<Self> {
        let mut view = Self {
            browser: Browser::open_as(page, url, Some(scale.max(1)), app_start)?,
            committed: url.to_owned(),
            bundled_url: url.to_owned(),
            bundled_source: source.to_owned(),
            clipboard: Pasteboard::default(),
            page_size: None,
            wheel: 0,
            text_size: None,
            text_size_generation: 0,
            pull: 0,
            elastic: false,
            released: None,
            fling: None,
            fling_rows: 0,
            profile,
            source: source.to_owned(),
            page: None,
            scripts: String::new(),
            offline: None,
            pod_runner: None,
            feed_runner: None,
            pod_asked: false,
        };
        view.read_settings(page);
        view.refresh_bookmarked(page);
        Ok(view)
    }

    /// A new tab of the same view: its own engine session `page`, the engine's new tab page
    /// (`nativeNewTabPage`), the same bundled document, profile and chrome scale.
    pub fn new_tab(&self, page: &mut impl EngineQuery) -> Result<Self> {
        let (url, source) = new_tab_page(&mut self.profile.borrow_mut(), page)?;
        let scale = self.browser.shell().and_then(|shell| shell["scale"].as_u64()).unwrap_or(1);
        let mut tab = Self::open_with(page, &url, &source, u32::try_from(scale)?, self.profile.clone())?;
        tab.bundled_url.clone_from(&self.bundled_url);
        tab.bundled_source.clone_from(&self.bundled_source);
        tab.offline.clone_from(&self.offline);
        tab.page = Some("newtab".to_owned());
        Ok(tab)
    }

    /// The committed document, as `bpk_view_document` gives it: its URL and source. The offline
    /// page shown for a failed address has the address of the offline page as its document URL
    /// (its relative URLs resolve there); the address field and the history keep the failed
    /// address (`committed`).
    pub fn document(&self) -> (String, String) {
        (self.document_url().to_owned(), self.source.clone())
    }

    /// The URL of the committed document (see `document`).
    pub fn document_url(&self) -> &str {
        if self.page.as_deref() == Some("offline") { OFFLINE_URL } else { &self.committed }
    }

    /// The built-in page kind of the committed document (`settings`, `offline`, ...).
    pub fn page_kind(&self) -> Option<&str> {
        self.page.as_deref()
    }

    /// Sets the offline page that the app bundles.
    pub fn set_offline_page(&mut self, page: Option<std::rc::Rc<OfflinePage>>) {
        self.offline = page;
    }

    /// The offline page, when the app gave one.
    pub fn offline_page(&self) -> Option<&std::rc::Rc<OfflinePage>> {
        self.offline.as_ref()
    }

    /// The tab list of the shell (`tabs`, `active`): all tabs of the view share it.
    pub fn set_tabs(&mut self, tabs: Value, active: usize) {
        self.browser.set_tabs(tabs, active);
    }

    /// Settings that the host uses: the search engine, the chrome theme, the page script
    /// engine (`desktopSettingsRead`). Written to standard error when the profile is unusable.
    fn read_settings(&mut self, page: &mut impl EngineQuery) {
        let read = self.profile.borrow_mut().transact(page, json!({"action":"desktopSettingsRead"}));
        match read {
            Ok(answer) => self.absorb(page, &answer),
            Err(error) => eprintln!("{}", json!({"bubblepopProfile":"unreadable","error":error.to_string()})),
        }
    }

    fn absorb(&mut self, page: &mut impl EngineQuery, answer: &Value) {
        if let Some(search) = answer["search"].as_str() {
            search.clone_into(&mut self.browser.search_provider);
        }
        if answer["shell"]["theme"].is_string() {
            self.browser.theme = answer["shell"]["theme"].clone();
        }
        if let Some(scripts) = answer["scripts"].as_str() {
            scripts.clone_into(&mut self.scripts);
        }
        if let Some(boring) = answer["boringMode"].as_bool() {
            self.browser.boring_mode = boring;
        }
        // The chrome settings (issue 1609), given to the engine in each `shell`.
        if answer["toolbar"].is_object() {
            self.browser.toolbar = answer["toolbar"].clone();
        }
        if let Some(sound) = answer["sound"].as_bool() {
            give_sound(page, sound);
        }
    }

    /// Sets the runner of feed fetches (the view host's network, `pod.rs`).
    pub fn set_feed_runner(&mut self, runner: FeedRunner) {
        self.feed_runner = Some(runner);
    }

    /// A runner of feed fetches is set.
    pub fn has_feed_runner(&self) -> bool {
        self.feed_runner.is_some()
    }

    /// One step of the feeds of the new tab page (`native-core` `feeds::FeedHost`): Lean says which
    /// feeds are due, a fetch runs on its own thread, and its result goes to the profile's cache.
    /// When a fetch ended and the new tab page is shown, answers that page made again from the
    /// cache (URL and source), for the view to start again.
    pub fn feed_tick(&mut self, page: &mut impl EngineQuery, now_ms: u64) -> Result<Option<(String, String)>> {
        let profile = self.profile.clone();
        let mut feeds = std::mem::take(&mut profile.borrow_mut().feeds);
        let tick = feeds.tick(now_ms, self.feed_runner.as_ref(), |request| profile.borrow_mut().transact(page, request));
        profile.borrow_mut().feeds = feeds;
        if tick? != bubblepop_native_core::feeds::Tick::Settled || self.page.as_deref() != Some("newtab") {
            return Ok(None);
        }
        let (url, source) = new_tab_page(&mut profile.borrow_mut(), page)?;
        self.source.clone_from(&source);
        Ok(Some((url, source)))
    }

    /// A pod sync or a feed fetch runs on its own thread; its result comes with a later
    /// `pod_tick` or `feed_tick` (issue 1553).
    pub fn background_busy(&self) -> bool {
        let profile = self.profile.borrow();
        profile.pod.busy() || profile.feeds.busy()
    }

    /// The earliest time (ms since 1970) at which a pod sync or a feed fetch can be due; None when
    /// neither has a time (issue 1553: an idle loop wakes at this time).
    pub fn background_due_ms(&self) -> Option<u64> {
        let profile = self.profile.borrow();
        match (profile.pod.next_due_ms(), profile.feeds.next_due_ms()) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        }
    }

    /// Sets the runner of pod syncs (the view host's network, `pod.rs`).
    pub fn set_pod_runner(&mut self, runner: PodRunner) {
        self.pod_runner = Some(runner);
    }

    /// A runner of pod syncs is set.
    pub fn has_pod_runner(&self) -> bool {
        self.pod_runner.is_some()
    }

    /// One step of the pod sync on the main thread (issue 1500): the result of a sync that ended
    /// goes to Lean (`podSettle`), then the star is asked again; else, when Lean says a sync is
    /// due (`podDue`), it starts on its own thread. Answers true when the pod copy changed. The
    /// log line has the job, the fact about the pod and the time, never the token.
    pub fn pod_tick(&mut self, page: &mut impl EngineQuery, now_ms: u64) -> Result<bool> {
        let token = || crate::profile::pod_token().unwrap_or_default();
        let tick = self.profile.borrow_mut().pod.tick(page, now_ms, self.pod_runner.as_ref(), token)?;
        if tick != bubblepop_native_core::pod::Tick::Settled {
            return Ok(false);
        }
        self.refresh_bookmarked(page);
        Ok(true)
    }

    /// A read of the pod now (`podSyncNow`): Lean clears the failure wait of the copy; the next
    /// `pod_tick` starts the sync. Settings is made again when it ends.
    fn pod_sync_now(&mut self, page: &mut impl EngineQuery) {
        self.pod_asked = true;
        if let Err(error) = self.profile.borrow_mut().transact(page, json!({"action":"podSyncNow"})) {
            eprintln!("{}", json!({"bubblepopPod":{"syncNow":"refused","error":error.to_string()}}));
        }
    }

    /// Settings made again, when it is shown, after a pod sync that changed the fact about the pod
    /// or that the person asked for (issue 1500): its time and result. Not after every sync, so a
    /// field being typed is not cleared by a sync of the 15-minute read.
    pub fn settings_reload(&mut self, page: &mut impl EngineQuery, reach_before: &str) -> Result<Option<(String, String)>> {
        let asked = std::mem::take(&mut self.pod_asked);
        let changed = self.profile.borrow().pod.reach() != reach_before;
        if self.page.as_deref() != Some("settings") || !(asked || changed) {
            return Ok(None);
        }
        let source = self.settings_source(page)?;
        self.source.clone_from(&source);
        Ok(Some((self.committed.clone(), source)))
    }

    /// The fact about the pod now (`reachable`, the reason, or "").
    pub fn pod_reach(&self) -> String {
        self.profile.borrow().pod.reach()
    }

    /// The engine's answer whether the committed page is bookmarked: the star of the chrome.
    fn refresh_bookmarked(&mut self, page: &mut impl EngineQuery) {
        let request = json!({"action":"bookmarked","url":self.committed});
        match self.profile.borrow_mut().transact(page, request) {
            Ok(answer) => self.browser.bookmarked = Some(answer["bookmarked"] == true),
            Err(error) => {
                self.browser.bookmarked = None;
                eprintln!("{}", json!({"bubblepopProfile":"unreadable","error":error.to_string()}));
            }
        }
    }

    /// After a commit in session `page`: the history entry (the engine keeps only web pages)
    /// and the bookmark star.
    fn after_commit(&mut self, page: &mut impl EngineQuery, from: &str) {
        let visit = json!({"action":"visit","url":self.committed,"title":"","from":from});
        if let Err(error) = self.profile.borrow_mut().transact(page, visit) {
            eprintln!("{}", json!({"bubblepopProfile":"visitNotSaved","error":error.to_string()}));
        }
        self.refresh_bookmarked(page);
    }

    /// A press on the bookmark star: the engine's action (`bookmark` or `unbookmark`) for the
    /// committed page, kept in the profile's pod layout.
    fn toggle_bookmark(&mut self, page: &mut impl EngineQuery, action: &str) -> Result<()> {
        let request = json!({"action":action,"url":self.committed,"title":""});
        self.profile.borrow_mut().transact(page, request)?;
        eprintln!("{}", json!({"bubblepopBookmark":action,"url":self.committed}));
        self.refresh_bookmarked(page);
        Ok(())
    }

    /// A settings change that the engine chose (`preference`): the profile keeps it; Settings
    /// shown now is made again with the new values (`refreshSettings`).
    fn apply_preference(&mut self, page: &mut impl EngineQuery, effect: Value, input: &mut Input) -> Result<()> {
        let refresh = effect["refreshSettings"] == true;
        if effect["action"] == "podToken" {
            // A secret: the app's Keychain keeps it, never the profile (`WebRoute.podTokenForm`).
            let token = effect["argument"].as_str().unwrap_or("").to_owned();
            crate::profile::set_pod_token(&token);
            eprintln!("{}", json!({"bubblepopPod":{"token":if token.is_empty() {"removed"} else {"set"}}}));
            input.pod_token = Some(token);
            // A new token: a read of the pod now, with no failure wait (Lean, `PodCopy.syncNow`).
            // Cost of not doing it (issue 1500, moto g06): the 401 found before the token was
            // saved stayed for the failure backoff, up to 10 minutes.
            self.pod_sync_now(page);
            if refresh && self.page.as_deref() == Some("settings") {
                let source = self.settings_source(page)?;
                self.source.clone_from(&source);
                input.reload = Some((self.committed.clone(), source));
            }
            input.redraw = true;
            return Ok(());
        }
        if effect["action"] == "podSyncNow" || effect["action"] == "storageRoot" {
            // The person asked: Settings is made again when this sync ends (`settings_reload`).
            self.pod_asked = true;
        }
        let answer = self.profile.borrow_mut().transact(page, effect)?;
        self.text_size_generation += 1;
        self.absorb(page, &answer);
        if let Some(roots) = answer["tlsRoots"].as_str() {
            eprintln!("{}", json!({"bubblepopTlsRoots":{"saved":roots,"applies":"next start"}}));
        }
        if refresh && self.page.as_deref() == Some("settings") {
            let source = self.settings_source(page)?;
            self.source.clone_from(&source);
            input.reload = Some((self.committed.clone(), source));
        }
        input.redraw = true;
        Ok(())
    }

    /// The engine's Settings page with the saved values (`desktopSettingsPage`).
    fn settings_source(&mut self, page: &mut impl EngineQuery) -> Result<String> {
        let read = self.profile.borrow_mut().transact(page, json!({"action":"desktopSettingsRead"}))?;
        let mut request = json!({"op":"desktopSettingsPage","nativeRustls":true,"profile":true,
            "theme":read["shell"]["theme"],"search":read["search"],"scripts":read["scripts"],
            "permitAudio":read["permitAudio"],"encoding":read["encoding"],"locale":"",
            "storageRootForm":IosHost::STORAGE_ROOT_FORM,"tlsRoots":read["tlsRoots"],
            "remotePod":read["remotePod"],"podToken":crate::profile::pod_token().is_some(),
            // The saved boring mode: without it Settings showed "Boring mode: on" after a change.
            "boringMode":read["boringMode"],
            // The saved sound setting (issue 1528), shown as "Sound: on" or "Sound: off".
            "sound":read["sound"],
            // The text size of Settings (issue 1568), shown as "Text size: 100%".
            "textSize":read["textSize"],
            // The toolbar size (issue 1609) and the device scale: the item offers the steps of
            // this screen (`WebShell.toolbarSettingsHTML`).
            "toolbarSize":read["toolbar"]["toolbarSize"],
            // "Haptics: on" or "off" (issue 1609); the item is shown on iOS and Android.
            "haptics":read["toolbar"]["haptics"],
            "scale":self.browser.chrome.as_ref().map_or(1, |chrome| chrome.scale()),
            // The last fact about the pod (issue 1500), and where the token is kept (Lean:
            // `WebPod.tokenStore`, from the platform).
            "podState":self.profile.borrow().pod.reach(),"podLastTry":self.profile.borrow().pod.last_try(),
            "podInUse":POD_TRANSPORT,"platform":HOST_OS});
        // The system text size facts (`text_facts.rs`), for the label of the text size item.
        crate::text_facts::fields(&mut request);
        // The build's source commit, a fact from the app (`build_id.rs`); absent when none was given.
        if let Some(commit) = crate::build_id::get() {
            request["buildCommit"] = json!(commit);
        }
        let reply = page.call("", &request, [1, 1])?;
        Ok(reply["source"].as_str().ok_or("missing Settings source")?.to_owned())
    }

    /// A long press at (`x`, `y`) device pixels: the engine opens its touch menu for the link
    /// under it (`Browser::open_link_popup`, `WebShell.openPopup`), drawn over the page. The taps
    /// that follow go to the menu through `input`. Answers `{"href","handled"}`.
    /// `text_entry`: a text control of the page has the focus; with no link under the press the
    /// engine opens that control's edit menu (Select All, Paste; issue 1518).
    pub fn context_menu(&mut self, page: &mut impl EngineQuery, x: i32, y: i32, text_entry: bool) -> Result<Value> {
        let (href, handled) = self.browser.open_popup(page, x, y, text_entry)?;
        Ok(json!({"href":href,"handled":handled}))
    }

    pub fn committed(&self) -> &str {
        &self.committed
    }

    pub fn address_focused(&self) -> bool {
        self.browser.address_focused()
    }

    /// The page viewport in the window of `size`: origin and size, as the engine gives them
    /// (`shellInfo` `pageViewport`; issue 1473).
    pub fn page_viewport(&mut self, page: &mut impl EngineQuery, size: [u32; 2]) -> Result<PageViewport> {
        let shell = self.browser.shell().unwrap_or(Value::Null);
        if let Some((known, known_shell, answer)) = &self.page_size
            && *known == size
            && *known_shell == shell
        {
            return Ok(*answer);
        }
        let answer = self.browser.page_viewport(page, size)?;
        self.page_size = Some((size, shell, answer));
        Ok(answer)
    }

    /// Adds the fields of a frame request that the desktop host sends: `textScalePercent`
    /// (`text_scale`), and with the chrome `shell`, `nativeScroll` and the pending
    /// `wheelMotion`. `scale` is the device scale of this frame; its zoom unit is the request's
    /// `zoomUnit` (else `scale` × 100).
    pub fn frame_fields(&mut self, page: &mut impl EngineQuery, request: &mut Value, scale: f64) -> Result<()> {
        if let Some(chrome) = &mut self.browser.chrome
            && scale.is_finite()
            && scale >= 1.0
        {
            chrome.set_scale(scale.round() as u32);
        }
        let zoom = request["zoomUnit"].as_u64().and_then(|unit| u32::try_from(unit).ok())
            .unwrap_or_else(|| (scale * 100.0).round().clamp(100.0, 1000.0) as u32);
        request["textScalePercent"] = json!(self.text_scale(page, zoom)?);
        // Facts for the engine's layout decisions (the viewport `meta` width in Boring mode:
        // `WebScripts.viewportMetaOn`); the host decides nothing from them.
        crate::document_runtime::layout_facts(request, self.browser.boring_mode);
        if let Some(mut shell) = self.browser.shell() {
            // The same facts for the chrome (the progress bar's colour: `WebShell.progressColor`).
            shell["platform"] = request["platform"].clone();
            shell["boringMode"] = request["boringMode"].clone();
            request["shell"] = shell;
            request["nativeScroll"] = json!(true);
            if self.wheel != 0 {
                request["wheelMotion"] = json!(self.wheel.clamp(i64::from(i32::MIN), i64::from(i32::MAX)));
            }
            if self.pull != 0 {
                request["overscroll"] = json!(self.pull);
            }
            if self.fling.is_some() && self.fling_rows > 0 {
                request["flingRemaining"] = json!(self.fling_rows);
            }
            if let Some(at) = self.released {
                request["overscrollMs"] = json!(u64::try_from(at.elapsed().as_millis()).unwrap_or(u64::MAX));
            } else if self.elastic {
                request["overscrollElastic"] = json!(true);
            }
        }
        Ok(())
    }

    /// The text zoom for a request at zoom unit `zoom`: the engine gives it for the committed
    /// page (`textSizeFor`: the site's saved size or the size of Settings, times the system text
    /// size, issue https://github.com/danbri/factoidal-core/issues/1568). The host keeps the last
    /// answer and asks again when its key changes. An unreadable profile gives the zoom unit (the
    /// default size), with a record.
    pub fn text_scale(&mut self, page: &mut impl EngineQuery, zoom: u32) -> Result<u64> {
        let zoom = zoom.max(1);
        let key = (self.committed.clone(), zoom, crate::text_facts::generation(), self.text_size_generation);
        if let Some((known, answer)) = &self.text_size
            && *known == key
        {
            return Ok(*answer);
        }
        let mut request = json!({"action":"textSizeFor","url":self.committed,"zoomUnit":zoom});
        crate::text_facts::fields(&mut request);
        let answer = match self.profile.borrow_mut().transact(page, request) {
            Ok(answer) => {
                // The limits of a pinch on this page, for the UI thread (`bpk_pinch_limits`).
                if let (Some(min), Some(max)) = (answer["minScale"].as_u64(), answer["maxScale"].as_u64()) {
                    crate::text_facts::set_pinch_limits(min, max);
                }
                answer["textScalePercent"].as_u64().unwrap_or(u64::from(zoom))
            }
            Err(error) => {
                eprintln!("{}", json!({"bubblepopTextSize":"unreadable","error":error.to_string()}));
                u64::from(zoom)
            }
        };
        self.text_size = Some((key, answer));
        Ok(answer)
    }

    /// A one-finger pan or fling step: `motion` device pixels of content movement (positive:
    /// the content moves down, with the finger). The next frame sends the sum (`wheelMotion`);
    /// the engine decides the position and its limits (`WebHistory.wheelScroll`).
    pub fn scroll_by(&mut self, motion: i32) {
        self.wheel = self.wheel.saturating_add(i64::from(motion));
    }

    /// The end of a pinch: `factor` is the pinch scale (fingers apart / at the start). The
    /// engine saves the website's text size, the step of Safari's page zoom nearest to the size
    /// times the factor (`textSizePinch`, issue 1568), and gives the new zoom (`text_scale`).
    /// `focus` is the distance in device pixels from the top of the page area to the fingers: the
    /// scroll keeps that point of the text about where it was. Answers true when the text zoom
    /// changed.
    pub fn pinch(&mut self, page: &mut impl EngineQuery, factor: f64, focus: i64, zoom: u32) -> Result<bool> {
        if !factor.is_finite() || factor <= 0.0 {
            return Ok(false);
        }
        let zoom = zoom.max(1);
        let current = self.text_scale(page, zoom)?;
        let milli = (factor * 1000.0).round().clamp(1.0, 1_000_000.0) as u64;
        self.profile.borrow_mut().transact(page, json!({"action":"textSizePinch","site":self.committed,"factor":milli}))?;
        self.text_size_generation += 1;
        let next = self.text_scale(page, zoom)?;
        eprintln!("{}", json!({"bubblepopTextSize":{"pinch":milli,"zoomFrom":current,"zoomTo":next}}));
        if next == current {
            return Ok(false);
        }
        let scroll = self.browser.shell().and_then(|shell| shell["scroll"].as_i64()).unwrap_or(0);
        let focus = focus.max(0);
        let anchor = (scroll + focus) as f64 * next as f64 / current as f64;
        let target_scroll = (anchor - focus as f64).round().max(0.0) as i64;
        self.wheel = self.wheel.saturating_add(scroll - target_scroll);
        Ok(true)
    }

    /// A phase of the scroll gesture: a finger on the page or a fling (the pull follows the
    /// motion), or the end (a pull returns to the edge from now).
    pub fn scroll_phase(&mut self, phase: u32) {
        // Any value other than the two moving phases ends the gesture, as SCROLL_ENDED does.
        let moving = phase == SCROLL_TOUCHING || phase == SCROLL_FLINGING;
        debug_assert!(moving || phase == SCROLL_ENDED);
        if phase == SCROLL_TOUCHING {
            // A finger on the page ends a fling (UIScrollView).
            self.fling = None;
            self.fling_rows = 0;
        }
        if moving {
            self.elastic = true;
            self.released = None;
        } else {
            self.elastic = false;
            if self.pull != 0 && self.released.is_none() {
                self.released = Some(std::time::Instant::now());
            }
        }
    }

    /// The release of a pan: `velocity` the finger's speed in UIKit points per ms (positive when
    /// the content moves down), `now_us` the time of the last display tick in µs. The engine
    /// decides whether a fling starts (`flingStart`: not below its stop speed, not while the
    /// page is pulled past an edge). Answers true when a fling runs; else the gesture ends.
    pub fn fling_start(&mut self, page: &mut impl EngineQuery, velocity: f64, now_us: u64) -> Result<bool> {
        self.fling = None;
        self.fling_rows = 0;
        // A unit conversion only: millionths of a point per ms, the engine's unit.
        let micro = if velocity.is_finite() { (velocity * 1.0e6).round().clamp(-1.0e12, 1.0e12) as i64 } else { 0 };
        let answer = page.call("", &json!({"op":"flingStart","velocity":micro,"timeUs":now_us,
            "pulled":self.pull != 0}), [1, 1])?;
        match answer.get("fling") {
            Some(fling) if fling.is_object() => {
                self.fling = Some(fling.clone());
                self.scroll_phase(SCROLL_FLINGING);
                Ok(true)
            }
            _ => {
                self.scroll_phase(SCROLL_ENDED);
                Ok(false)
            }
        }
    }

    /// One display tick of a fling: `target_us` the time at which the frame is shown
    /// (`CADisplayLink.targetTimestamp`), `zoom` the zoom unit of the frames. The engine answers
    /// the movement in device pixels up to that time and whether the fling ended
    /// (`flingStep`); the movement goes to the next frame as `wheelMotion`. Answers
    /// `FLING_MOVED` when the page moves and `FLING_RUNNING` while the fling goes on.
    pub fn fling_step(&mut self, page: &mut impl EngineQuery, target_us: u64, zoom: u32) -> Result<u32> {
        let Some(fling) = self.fling.clone() else { return Ok(0) };
        let answer = page.call("", &json!({"op":"flingStep","fling":fling,"targetUs":target_us,
            "pulled":self.pull != 0,"zoomUnit":zoom.max(1)}), [1, 1])?;
        let motion = answer["motion"].as_i64().ok_or("flingStep gave no motion")?;
        let ended = answer["ended"].as_bool().ok_or("flingStep gave no ended")?;
        let mut bits = 0;
        if motion != 0 {
            self.wheel = self.wheel.saturating_add(motion);
            bits |= FLING_MOVED;
        }
        if ended {
            self.fling = None;
            self.fling_rows = 0;
            self.scroll_phase(SCROLL_ENDED);
        } else {
            self.fling = Some(answer["fling"].clone());
            self.fling_rows = answer["remaining"].as_u64().unwrap_or(0);
            bits |= FLING_RUNNING;
        }
        Ok(bits)
    }

    /// A touch on the page during a fling stops it (UIScrollView: the touch is not a tap).
    /// Answers true when a fling was running.
    pub fn fling_stop(&mut self) -> bool {
        if self.fling.take().is_none() {
            return false;
        }
        self.fling_rows = 0;
        self.scroll_phase(SCROLL_ENDED);
        true
    }

    /// True while a fling runs (the display link must tick).
    pub fn flinging(&self) -> bool {
        self.fling.is_some()
    }

    /// True while the page is pulled past an edge (frames must go on until the return ends).
    pub fn pulled(&self) -> bool {
        self.pull != 0
    }

    /// After a frame: the engine's pull (`overscroll` of the frame header). 0 ends a return.
    pub fn overscroll_done(&mut self, pull: Option<i64>) {
        if let Some(pull) = pull {
            self.pull = pull;
            if pull == 0 {
                self.released = None;
            }
        }
    }

    /// The page scroll of the frame on the screen, in device pixels (the shell's `scroll` of the
    /// last frame shown); 0 with no shell.
    pub fn shown_scroll(&self) -> u64 {
        self.browser.displayed_shell().and_then(|shell| shell["scroll"].as_u64()).unwrap_or(0)
    }

    /// After a frame: the engine's scroll position (`scrollPosition` of the frame header), and
    /// the link frame (`nativeLinkFrame`) when the frame was shown.
    pub fn frame_done(
        &mut self,
        link_frame: u64,
        scroll: Option<u64>,
        size: [u32; 2],
        shown: bool,
    ) {
        self.browser.rendered_scroll(scroll);
        if scroll.is_some() {
            // The engine applied the pending pan motion to this position.
            self.wheel = 0;
        }
        if shown {
            self.browser.shown(link_frame, size);
        }
    }

    /// The pasteboard's text for the paste that the engine asked for (`Input::paste`): into the
    /// field ("paste") or Paste and Go ("pasteGo"). The engine cleans the text.
    pub fn paste(&mut self, page: &mut impl EngineQuery, mode: &str, text: &str) -> Result<Input> {
        let url = self.committed.clone();
        let outcome = self.browser.paste(page, &url, &url, mode, text)?;
        let mut input = Input { consumed: true, redraw: outcome.redraw, ..Input::default() };
        input.destination = outcome.destination;
        if let Some(effect) = outcome.preference {
            self.apply_preference(page, effect, &mut input)?;
        }
        Ok(input)
    }

    /// A form that the page submitted (a script turn's `navigate`: `HTML.FormSubmission.plan`):
    /// the engine routes it (`shellRoute` with `form`, the desktop's `form_input`), so that
    /// Settings' `foafnaut://settings?pod=...` saves the pod address and a web form loads its
    /// action (issue https://github.com/danbri/factoidal-core/issues/1473).
    pub fn form(&mut self, page: &mut impl EngineQuery, nav: Value) -> Result<Input> {
        let url = self.committed.clone();
        let mut input = Input { consumed: true, ..Input::default() };
        match self.browser.form_input(page, &url, &url, nav, true)? {
            Some(LinkAction::Navigate(destination)) => input.destination = Some(destination),
            Some(LinkAction::Preference(effect)) => self.apply_preference(page, effect, &mut input)?,
            Some(LinkAction::Tab(intent)) => input.tab = Some(intent),
            Some(LinkAction::PageClick(_)) => input.unsupported = Some("page click"),
            Some(LinkAction::OpenExternal(_)) => input.unsupported = Some("open outside"),
            Some(LinkAction::Console) => input.unsupported = Some("console"),
            None => {}
        }
        Ok(input)
    }

    /// One input: to the chrome (`address_input`) first, then to the page's links (`input`).
    pub fn input(&mut self, page: &mut impl EngineQuery, event: &Event) -> Result<Input> {
        let url = self.committed.clone();
        let mut input = Input::default();
        if let Some(outcome) =
            self.browser
                .address_input(page, &url, &url, event, &self.clipboard)?
        {
            input.redraw = outcome.redraw;
            input.unsupported = chrome_unsupported(&outcome);
            input.destination = outcome.destination;
            input.tab = outcome.tab;
            input.copy = outcome.copy.or_else(|| self.clipboard.take_written());
            input.share = outcome.share;
            input.haptic = outcome.haptic;
            input.paste = outcome.paste;
            input.page_text_edit = outcome.page_text_edit;
            if let Some(action) = &outcome.bookmark {
                self.toggle_bookmark(page, action)?;
                input.redraw = true;
            }
            if let Some(effect) = outcome.preference {
                self.apply_preference(page, effect, &mut input)?;
            }
            if outcome.consumed {
                input.consumed = true;
                return Ok(input);
            }
        }
        // Safari's tap highlight: a frame when a finger comes down on a link or leaves it.
        let was_pressed = self.browser.link_pressed();
        let action = self.browser.input(page, &url, &url, event, false, None)?;
        if was_pressed != self.browser.link_pressed() {
            input.redraw = true;
        }
        match action {
            Some(LinkAction::Navigate(destination)) => input.destination = Some(destination),
            Some(LinkAction::PageClick(_)) => input.unsupported = Some("page click"),
            Some(LinkAction::OpenExternal(_)) => input.unsupported = Some("open outside"),
            Some(LinkAction::Console) => input.unsupported = Some("console"),
            Some(LinkAction::Preference(effect)) => self.apply_preference(page, effect, &mut input)?,
            Some(LinkAction::Tab(intent)) => input.tab = Some(intent),
            None => {}
        }
        Ok(input)
    }

    /// The whole navigation in this call: the pending state in the old session, the load in a
    /// new session, the end in the old session and the commit in the new one (desktop order).
    /// `web` loads an address that is not a built-in page and not the bundled document through
    /// the network, in the new session, and answers the final URL and the HTML source. The iOS
    /// host loads network documents with `begin`, a `Background` load and `finish` instead.
    pub fn navigate<Q: EngineQuery>(
        &mut self,
        old: &mut Q,
        new_session: impl FnOnce() -> Result<Q>,
        destination: Destination,
        web: impl FnOnce(&mut Q, &Destination) -> Result<(String, String)>,
    ) -> Result<Navigated<Q>> {
        let pending = self.begin(old, destination)?;
        let loaded = new_session().and_then(|mut session| {
            let (url, source) = self.load(&mut session, &pending.destination, web)?;
            Ok((session, url, source))
        });
        self.finish(old, pending, loaded)
    }

    /// True when `destination` loads from the network (not a built-in page, not the bundled
    /// document).
    pub fn is_web(&self, destination: &Destination) -> bool {
        destination.page.is_none() && destination.url != self.bundled_url
    }

    /// The start of a navigation: the engine's pending state (`shellPendingNavigation` start;
    /// the chrome shows the loading state). A later `begin` replaces it: the engine then does not
    /// apply the end of this one.
    pub fn begin<Q: EngineQuery>(&mut self, old: &mut Q, destination: Destination) -> Result<Pending> {
        let committed = self.committed.clone();
        let serial = self.browser.begin_navigation(old, &committed, &destination.url)?;
        Ok(Pending { serial, committed, destination })
    }

    /// `begin`, except when the engine answers that the address is loading already in this tab
    /// (a second tap on the same link): None, and the load in flight goes on (issue 1473).
    pub fn begin_once<Q: EngineQuery>(&mut self, old: &mut Q, destination: Destination) -> Result<Option<Pending>> {
        let committed = self.committed.clone();
        let Some(serial) = self.browser.begin_navigation_once(old, &committed, &destination.url)? else {
            return Ok(None);
        };
        Ok(Some(Pending { serial, committed, destination }))
    }

    /// The facts of the load in flight, for the progress bar of the next frame.
    pub fn set_load_progress(&mut self, facts: Value) {
        self.browser.set_load_progress(facts);
    }

    /// The end of a navigation in the old session, then the commit in the new one.
    pub fn finish<Q: EngineQuery>(
        &mut self,
        old: &mut Q,
        pending: Pending,
        loaded: Result<(Q, String, String)>,
    ) -> Result<Navigated<Q>> {
        let Pending { serial, committed, destination } = pending;
        match loaded {
            Ok((mut session, url, source)) => {
                if !self.browser.finish_navigation(
                    old,
                    serial,
                    &committed,
                    NavigationEnd::Loaded(&url),
                )? {
                    return Ok(Navigated::Stale);
                }
                let kind = destination.page.clone();
                self.browser.committed(&mut session, &url, destination)?;
                let from = std::mem::replace(&mut self.committed, url.clone());
                self.source.clone_from(&source);
                self.page = kind;
                self.page_size = None;
                self.after_commit(&mut session, &from);
                Ok(Navigated::Loaded {
                    session,
                    url,
                    source,
                })
            }
            Err(error) => {
                if !self.browser.finish_navigation(old, serial, &committed, NavigationEnd::Failed)? {
                    return Ok(Navigated::Stale);
                }
                let failure = LoadFailure::of(error.as_ref());
                let reason = failure.why.clone();
                if self.offline.is_none() {
                    eprintln!("{}", json!({"bubblepopBrowser":"loadFailure","url":destination.url,
                        "status":failure.status,"transport":failure.transport,"errno":failure.errno,
                        "os":failure.os,"why":failure.why,"offline":"no offline page"}));
                    return Ok(Navigated::Failed(reason));
                }
                // The engine decides whether the failure shows the offline page, from the host's
                // facts: the named fact and the raw error number.
                let answer = old.call("", &json!({"op":"navigationFailure","status":failure.status,
                    "transport":failure.transport,"errno":failure.errno,"os":failure.os,
                    "why":failure.why,"url":destination.url}), [1, 1])?;
                // One console line for each failed navigation: the host's facts and the class
                // that the engine chose (the next phone run shows why a failure was not offline).
                eprintln!("{}", json!({"bubblepopBrowser":"loadFailure","url":destination.url,
                    "status":failure.status,"transport":failure.transport,"errno":failure.errno,
                    "os":failure.os,"why":failure.why,"class":answer["transport"],
                    "offline":answer["offline"]}));
                if answer["offline"] == true {
                    return Ok(Navigated::Offline { destination, reason });
                }
                Ok(Navigated::Failed(reason))
            }
        }
    }

    /// Shows the offline page in the new session `session` for the failed navigation
    /// `destination` (`Navigated::Offline`). The history entry and the address field are the
    /// failed address, and the engine's navigation state stays failed (`loadFailed`): reload
    /// loads the failed address again.
    pub fn show_offline<Q: EngineQuery>(&mut self, mut session: Q, destination: Destination)
    -> Result<Navigated<Q>> {
        let source = self.offline.as_ref().ok_or("no offline page")?.source().to_owned();
        let url = destination.url.clone();
        self.browser.committed(&mut session, &url, destination)?;
        self.committed.clone_from(&url);
        self.source.clone_from(&source);
        self.page = Some("offline".to_owned());
        self.page_size = None;
        // A failed address is not a visit of the profile's history (Chrome keeps no visit of an
        // error page); the bookmark star shows the failed address.
        self.refresh_bookmarked(&mut session);
        Ok(Navigated::Loaded { session, url: OFFLINE_URL.to_owned(), source })
    }

    /// Stop: the engine ends the pending navigation (`shellPendingNavigation` stop).
    pub fn stop<Q: EngineQuery>(&mut self, old: &mut Q, pending: Pending) -> Result<bool> {
        self.browser
            .finish_navigation(old, pending.serial, &pending.committed, NavigationEnd::Stopped)
    }

    /// The document of `destination`, from the new session: a built-in page that an engine op
    /// makes, the bundled document, or else the network (`web`).
    fn load<Q: EngineQuery>(
        &mut self,
        session: &mut Q,
        destination: &Destination,
        web: impl FnOnce(&mut Q, &Destination) -> Result<(String, String)>,
    ) -> Result<(String, String)> {
        let url = destination.url.clone();
        let source = |reply: Value| -> Result<String> {
            Ok(reply["source"]
                .as_str()
                .ok_or("missing built-in page source")?
                .to_owned())
        };
        match destination.page.as_deref() {
            // The new tab page with its feeds, from the profile's cache (`WebFeeds`).
            Some("newtab") => new_tab_page(&mut self.profile.borrow_mut(), session),
            Some("start") => {
                let reply = session.call("", &json!({"op":"nativeStartPage"}), [1, 1])?;
                let url = reply["url"]
                    .as_str()
                    .ok_or("missing built-in page URL")?
                    .to_owned();
                Ok((url, source(reply)?))
            }
            // A built-in page that needs no host data (`builtinPage`): `foafnaut://warp`.
            Some(name @ "warp") => {
                let reply = session.call("", &json!({"op":"builtinPage","name":name}), [1, 1])?;
                Ok((url, source(reply)?))
            }
            Some("search") => {
                let reply = session.call("", &json!({"op":"searchPage","url":url}), [1, 1])?;
                Ok((url, source(reply)?))
            }
            Some("sparql") => {
                let reply =
                    session.call("", &json!({"op":"nativeSparqlPage","url":url}), [1, 1])?;
                Ok((url, source(reply)?))
            }
            Some("about") => {
                let request = json!({"op":"aboutPage","host":{"version":null,"commit":null,
                    "rows":[["iOS host","BubblePopView"]]}});
                let reply = session.call("", &request, [1, 1])?;
                Ok((url, source(reply)?))
            }
            // A page that the app bundles (`appPageURL`): only the one that the app declared.
            Some("app") if url == self.bundled_url => Ok((url, self.bundled_source.clone())),
            Some("settings") => Ok((url, self.settings_source(session)?)),
            Some("offline") => match &self.offline {
                Some(page) => Ok((url, page.source().to_owned())),
                None => Err("the app gives no offline page".into()),
            },
            Some(page @ ("bookmarks" | "history")) => {
                // The engine's profile page; an address-bar `:bookmark` edits the page shown now.
                let mut request = destination.profile_edit.clone().unwrap_or_else(|| json!({"action":"show"}));
                request["page"] = json!(page);
                if destination.profile_edit.is_some() {
                    request["url"] = json!(self.committed);
                    request["title"] = json!("");
                }
                let reply = self.profile.borrow_mut().transact(session, request)?;
                Ok((url, source(reply)?))
            }
            Some(page) => Err(format!(
                "the iOS host does not load the built-in page {page} yet \
                 (https://github.com/danbri/factoidal-core/issues/1473)"
            )
            .into()),
            None if url == self.bundled_url => Ok((url, self.bundled_source.clone())),
            None => web(session, destination),
        }
    }
}

/// The engine's new tab page with the feeds of the profile (`stateProfile` `newTabPage`).
pub(crate) fn new_tab_page(profile: &mut Profile, page: &mut impl EngineQuery) -> Result<(String, String)> {
    let reply = profile.transact(page, json!({"action":"newTabPage"}))?;
    let url = reply["url"].as_str().ok_or("missing new tab page URL")?.to_owned();
    let source = reply["source"].as_str().ok_or("missing new tab page source")?.to_owned();
    Ok((url, source))
}

fn chrome_unsupported(outcome: &shared::ChromeOutcome<NoFile>) -> Option<&'static str> {
    if outcome.console.is_some() {
        Some("console")
    } else if outcome.find.is_some() {
        Some("find")
    } else if outcome.view_source {
        Some("view source")
    } else if outcome.open_file || outcome.save_page {
        Some("file")
    } else if outcome.stop {
        Some("stop")
    } else if outcome.text_scale.is_some() || outcome.scroll_command.is_some() {
        Some("view command")
    } else if outcome.page_edit.is_some() {
        Some("page edit")
    } else {
        None
    }
}

/// Gives the saved sound setting to the engine (op `sound`, issue
/// https://github.com/danbri/factoidal-core/issues/1528). The engine decides what it does
/// (`WebAudioRun.soundNow`: a launch option `FOAFNAUT_SOUND` wins; with "Sound: off" the sink
/// gets silence); the host only passes the saved value and writes the record.
fn give_sound(page: &mut impl EngineQuery, sound: bool) {
    let request = json!({"op":"sound","sound":if sound {"on"} else {"off"}});
    match page.call("", &request, [1, 1]) {
        Ok(answer) => eprintln!("{}", json!({"bubblepopAudio":"setting","saved":request["sound"],
            "applies":answer["sound"],"label":answer["label"],"from":answer["from"]})),
        Err(error) => eprintln!("{}", json!({"bubblepopAudio":"setting","error":error.to_string()})),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::rc::Rc;

    /// A recording engine: each session writes (session number, request) to one shared log, and
    /// answers by op with the minimum fields that the shared controller reads.
    struct Fake {
        id: usize,
        log: Rc<RefCell<Vec<(usize, Value)>>>,
        field: String,
    }

    const CHROME: u64 = 120;

    impl Fake {
        fn new(id: usize, log: &Rc<RefCell<Vec<(usize, Value)>>>) -> Self {
            Self {
                id,
                log: Rc::clone(log),
                field: String::new(),
            }
        }
    }

    impl EngineQuery for Fake {
        fn call(&mut self, _: &str, request: &Value, _: [u32; 2]) -> Result<Value> {
            self.log.borrow_mut().push((self.id, request.clone()));
            let op = request["op"].as_str().unwrap_or("");
            Ok(match op {
                "historyPush" => {
                    let url = request["url"].clone();
                    json!({"history":{"entries":[url],"index":0},"url":url,
                        "canBack":false,"canForward":false})
                }
                "shellCommitFocus" => json!({"focus":"page"}),
                // The pod sync in small (WebPod.lean): a flush is due; the settled copy is reachable.
                "podDue" => json!({"job":"flush","waitMs":0}),
                "podSettle" => json!({"pod":"{\"reach\":\"reachable\"}","reach":"reachable"}),
                // The fling ops: a fixed answer that checks the fields the host sends.
                "flingStart" => if request["velocity"].as_i64().is_some_and(|v| v.abs() >= 20_000)
                    && request["pulled"] == false {
                    json!({"fling":{"speed":request["velocity"],"lastUs":request["timeUs"]}})
                } else {
                    json!({"fling":null})
                },
                "flingStep" => {
                    let ended = request["targetUs"].as_u64().unwrap_or(0) >= 2_000_000;
                    json!({"fling":request["fling"],"motion":-30,"ended":ended,"remaining":900})
                }
                "shellInfo" => {
                    let (width, height) = (request["width"].as_u64().unwrap_or(0), request["height"].as_u64().unwrap_or(0));
                    json!({"full":CHROME,"pageViewport":{"x":0,"y":CHROME,"width":width,
                        "height":height.saturating_sub(CHROME).max(1)}})
                }
                // `Shell.edit` in small: Cut and Copy give the field to the clipboard; Paste and Go
                // answers the text in `go`.
                "shellEdit" => match request["action"].as_str() {
                    Some("cut" | "copy") => json!({"address":"","clipboard":self.field}),
                    Some("pasteGo") => {
                        self.field = request["text"].as_str().unwrap_or("").trim().to_owned();
                        json!({"address":self.field,"go":self.field})
                    }
                    _ => {
                        self.field = request["text"].as_str().unwrap_or("").to_owned();
                        json!({"address":self.field})
                    }
                },
                // Command-V is the paste command (14), on the address while it has the focus.
                "keyCommand" => json!({"command":if request["key"] == "v" && request["modifier"] == "command" {
                    json!(14) } else { Value::Null }}),
                "command" if request["command"] == 14 && request["focused"] == true =>
                    json!({"action":"paste","target":"address"}),
                "shellText" => {
                    self.field.push_str(request["text"].as_str().unwrap_or(""));
                    json!({"address":self.field})
                }
                "shellKey" => json!({"address":self.field,"key":request["key"]}),
                // `Shell.placeClicks` in small: 2 taps select 0..4, 3 taps all, 1 a caret at 2.
                // A touch tap at x 900 or more is on the caret: the edit menu (`Shell.placeTouch`).
                "shellPlace" if request["touch"] == true && request["x"].as_u64().is_some_and(|x| x >= 900) =>
                    json!({"address":self.field,"popup":true,"popupField":"edit"}),
                "shellPlace" => match request["clicks"].as_u64() {
                    Some(2) => json!({"address":self.field,"sel":[0,4]}),
                    Some(n) if n >= 3 => json!({"address":self.field,"sel":[0,self.field.chars().count()]}),
                    _ => json!({"address":self.field,"sel":[2,2]}),
                },
                // The touch menu in small (`WebShell.popupHit`): four rows of 44 pixels from row
                // 1300, else outside; the actions of `shellHit` `popupAction`.
                // The list of tabs in small: row 0 selects tab 0, row 1 opens a tab.
                // The edit menu in small: row 0 Cut, row 1 Paste.
                "shellHit" if request["shell"]["popupField"] == "edit" => {
                    match request["y"].as_u64().unwrap_or(0) {
                        1300..1344 => json!({"control":"fieldCut","popupAction":{"action":"edit","edit":"cut"}}),
                        1344..1388 => json!({"control":"fieldPaste","popupAction":{"action":"paste","edit":"paste"}}),
                        _ => json!({"control":"popupOutside"}),
                    }
                }
                // The page control's edit menu in small (`WebShell.pageEditRows`): row 0 Select
                // All, row 1 Paste.
                "shellHit" if request["shell"]["popupField"] == "page" => {
                    match request["y"].as_u64().unwrap_or(0) {
                        1300..1344 => json!({"control":"pageSelectAll","popupAction":{"action":"pageEdit","edit":"selectAll"}}),
                        1344..1388 => json!({"control":"pagePaste","popupAction":{"action":"pageEdit","edit":"paste"}}),
                        _ => json!({"control":"popupOutside"}),
                    }
                }
                "shellHit" if request["shell"]["popupTabs"] == true => {
                    match request["y"].as_u64().unwrap_or(0) {
                        1300..1344 => json!({"control":"popupTab:0","popupAction":{"action":"tab",
                            "tabChange":{"action":"select","active":0}}}),
                        1344..1388 => json!({"control":"popupNewTab","popupAction":{"action":"tab",
                            "tabChange":{"action":"open","active":1}}}),
                        _ => json!({"control":"popupOutside"}),
                    }
                }
                "shellHit" if request["shell"]["popup"] == true => {
                    let link = request["shell"]["contextLink"].clone();
                    let y = request["y"].as_u64().unwrap_or(0);
                    let row = (1300..1300 + 4 * 44).contains(&y).then(|| (y - 1300) / 44);
                    match row {
                        Some(0) => json!({"control":"popupOpen","popupAction":{"action":"open","text":link,
                            "destination":{"route":"navigate","url":link}}}),
                        Some(1) => json!({"control":"popupOpenTab","popupAction":{"action":"openTab","text":link,
                            "destination":{"route":"navigate","url":link},"tabChange":{"action":"open","active":1}}}),
                        Some(2) => json!({"control":"popupCopy","popupAction":{"action":"copy","text":link}}),
                        Some(_) => json!({"control":"popupShare","popupAction":{"action":"share","text":link}}),
                        None => json!({"control":"popupOutside"}),
                    }
                }
                "shellPopup" if request["action"] == "tabs" =>
                    json!({"address":request["shell"]["address"],"popup":true,"popupTabs":true,"handled":true}),
                "shellPopup" if request["action"] == "close" =>
                    json!({"address":request["shell"]["address"],"popup":false,"context":"","handled":true}),
                "shellPopup" if request["link"].is_string() =>
                    json!({"address":request["shell"]["address"],"popup":true,"context":"link",
                        "contextLink":request["link"],"handled":true}),
                "shellPopup" if request["textEntry"] == true =>
                    json!({"address":request["shell"]["address"],"popup":true,"popupField":"page","handled":true}),
                "shellPopup" => json!({"address":request["shell"]["address"],"handled":false}),
                "shellHit" if request["y"].as_u64().is_some_and(|y| y < CHROME)
                    && request["x"].as_u64().is_some_and(|x| x >= 1100) =>
                    json!({"control":"tabs","tabList":request["platform"] == "ios"}),
                "shellHit" => {
                    if request["y"].as_u64().is_some_and(|y| y < CHROME) {
                        json!({"control":"address"})
                    } else {
                        json!({})
                    }
                }
                // `WebRoute` in small for a submitted form: Settings' pod form is a command.
                "shellRoute" if request["form"].is_object() => {
                    let url = request["form"]["url"].as_str().unwrap_or("");
                    match url.strip_prefix("foafnaut://settings?pod=") {
                        Some(pod) => json!({"route":"command","preference":{"action":"storageRoot",
                            "argument":pod.replace("%3A", ":").replace("%2F", "/"),"refreshSettings":true}}),
                        None => json!({"route":"navigate","url":url}),
                    }
                }
                "shellRoute" => {
                    let address = request["address"].as_str().unwrap_or("");
                    if address.starts_with("http") {
                        json!({"route":"navigate","url":address})
                    } else {
                        json!({"route":"page","name":"start","url":"foafnaut://start"})
                    }
                }
                // `navigationDuplicate` in small: the host's rule, and the address in flight.
                "shellPendingNavigation" if request["action"] == "start" && request["ignoreDuplicate"] == true
                    && request["state"]["loading"] == true && request["state"]["url"] == request["url"] =>
                    json!({"applied":false,"duplicate":true}),
                "shellPendingNavigation" => match request["action"].as_str() {
                    Some("start") => json!({"applied":true,"serial":7,"loading":true,
                        "url":request["url"],"display":request["url"]}),
                    Some("failed") => json!({"applied":true,"failed":true,"resetField":true,
                        "display":request["committed"]}),
                    _ => json!({"applied":true,"display":request["url"]}),
                },
                // `WebShell.navigationOffline` in small: no response and a fact of
                // `offlineTransports`.
                "navigationFailure" => json!({"offline": request["status"] == 0 && ["dns", "refused",
                    "reset", "timeout", "unreachable", "offline"].contains(&request["transport"].as_str().unwrap_or(""))}),
                "nativeStartPage" => json!({"url":"foafnaut://start","source":"<p>Start</p>"}),
                "nativeNewTabPage" => json!({"url":"foafnaut://newtab","source":"<p>New tab</p>"}),
                "nativeLinkHit" => if request["y"].as_i64().is_some_and(|y| y >= 1000) {
                    json!({"href":"https://example.org/linked","sourceNode":4})
                } else {
                    Value::Null
                },
                // The profile in small: a bookmark adds `|URL` to the snapshot, an unbookmark
                // removes it; a settings read gives a search engine and the trust anchors.
                "stateProfile" => {
                    let snapshot = request["snapshot"].as_str().unwrap_or("").to_owned();
                    let url = format!("|{}", request["url"].as_str().unwrap_or(""));
                    match request["action"].as_str().unwrap_or("") {
                        "bookmark" => json!({"snapshot":format!("{snapshot}{url}")}),
                        "unbookmark" => json!({"snapshot":snapshot.replace(&url, "")}),
                        "bookmarked" => json!({"bookmarked":snapshot.contains(&url)}),
                        "desktopSettingsRead" => json!({"search":"mojeek","tlsRoots":"webpki","shell":{"theme":"next"},
                            "scripts":"bubblepop","permitAudio":false,"boringMode":true}),
                        "search" => json!({"snapshot":snapshot,"search":request["argument"]}),
                        "sound" => json!({"snapshot":snapshot,"sound":request["argument"] == "on"}),
                        // The text size in small (WebState.textSizeAnswer, WebSelection.pinchTextSize
                        // without the steps): the snapshot keeps `size=N` of the one site.
                        "textSizePinch" => json!({"snapshot":format!("size={}",
                            request["factor"].as_u64().unwrap_or(1000) / 10)}),
                        "textSizeFor" => {
                            let size = snapshot.strip_prefix("size=").and_then(|n| n.parse::<u64>().ok()).unwrap_or(100);
                            json!({"textSize":size,"textScalePercent":size * request["zoomUnit"].as_u64().unwrap_or(100) / 100})
                        }
                        "show" => json!({"source":format!("<p>{}</p>", request["page"].as_str().unwrap_or(""))}),
                        // The new tab page with the profile's feeds (`WebFeeds`).
                        "newTabPage" => json!({"url":"foafnaut://newtab","page":"newtab","source":"<p>New tab</p>"}),
                        _ => json!({}),
                    }
                }
                // `WebAudioRun.soundAnswer` in small (no launch option).
                "sound" => json!({"sound":request["sound"],"label":format!("Sound: {}", request["sound"].as_str().unwrap_or("")),
                    "from":"saved"}),
                "desktopSettingsPage" => json!({"source":format!("<p>Settings {}</p>", request["tlsRoots"].as_str().unwrap_or(""))}),
                // Lean's arithmetic in small (WebSelection.shownPercent, unitPercent,
                // scaleAtUnit), without the rounding to 5 and the clamps.
                "textZoom" => {
                    let unit = request["zoomUnit"].as_u64().unwrap_or(100);
                    let percent = request["textScalePercent"].as_u64().unwrap_or(100);
                    let next = request["zoom"].as_str().and_then(|n| n.parse::<u64>().ok())
                        .map_or(percent, |shown| shown * unit / 100);
                    json!({"textScalePercent":next,"shown":next * 100 / unit})
                }
                "restoreTextZoom" => json!({"textScalePercent":
                    request["textScalePercent"].as_u64().unwrap_or(0)
                        * request["zoomUnit"].as_u64().unwrap_or(0)
                        / request["textZoomUnit"].as_u64().unwrap_or(1).max(1)}),
                _ => json!({}),
            })
        }
    }

    fn ops(log: &Rc<RefCell<Vec<(usize, Value)>>>) -> Vec<(usize, String)> {
        log.borrow()
            .iter()
            .map(|(id, request)| {
                let op = request["op"].as_str().unwrap_or("").to_owned();
                match request["action"].as_str() {
                    Some(action) => (*id, format!("{op}:{action}")),
                    None => (*id, op),
                }
            })
            .collect()
    }

    fn event(kind: u32, a: i32, b: i32) -> Event {
        Event {
            kind,
            a,
            b,
            time: 0,
            flags: if matches!(kind, TOUCH_DOWN | TOUCH_UP) {
                1 << 8
            } else {
                0
            },
        }
    }

    /// A web loader that a test does not expect to be called.
    fn no_web(_: &mut Fake, to: &Destination) -> Result<(String, String)> {
        Err(format!("unexpected network load of {}", to.url).into())
    }

    trait CloneForTest {
        fn clone_for_test(&self) -> Self;
    }

    impl CloneForTest for Destination {
        fn clone_for_test(&self) -> Self {
            Destination {
                url: self.url.clone(),
                page: self.page.clone(),
                profile_edit: None,
                history: None,
                initiator: self.initiator.clone(),
                post: None,
                local_file: None,
                prepared_page: None,
            }
        }
    }

    fn open(log: &Rc<RefCell<Vec<(usize, Value)>>>) -> Result<(BrowserView, Fake)> {
        let mut page = Fake::new(0, log);
        let view = BrowserView::open(&mut page, "about:blank", "<p>Bundled</p>", 3)?;
        Ok((view, page))
    }

    #[test]
    fn ios_key_facts_map_to_the_desktop_wire_codes() {
        let cases = [
            (0x28, Some(36)),
            (0x58, Some(36)),
            (0x2B, Some(48)),
            (0x29, Some(53)),
            (0x2A, Some(51)),
            (0x4C, Some(117)),
            (0x50, Some(123)),
            (0x4F, Some(124)),
            (0x4A, Some(115)),
            (0x4D, Some(119)),
            (0x04, None),
        ];
        for (usage, code) in cases {
            assert_eq!(
                IosHost::field_key(&event(KEY, usage, 2)).map(|(key, _)| key),
                code,
                "usage {usage:#x}"
            );
        }
        assert_eq!(IosHost::field_key(&event(KEY, 0x28, 2)), Some((36, 2)));
        // A typed character is not a key code; another kind is not a key down.
        assert_eq!(IosHost::field_key(&event(TEXT, 0x28, 0)), None);
        assert_eq!(IosHost::field_key(&event(5, 0x28, 0)), None);
        assert!(IosHost::command_key(&event(KEY, 0x28, 0)).is_none());
        assert_eq!(IosHost::PLATFORM, "ios");
    }

    #[test]
    fn frames_carry_the_shell_and_native_scroll() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        let mut request = json!({"url":"about:blank"});
        view.frame_fields(&mut page, &mut request, 3.0)?;
        assert_eq!(request["nativeScroll"], true);
        assert_eq!(request["shell"]["address"], "about:blank");
        assert_eq!(request["shell"]["scale"], 3);
        // The chrome's progress bar follows the platform with Boring mode on.
        assert_eq!(request["shell"]["platform"], "ios");
        assert_eq!(request["shell"]["boringMode"], true);
        // The desktop host's text zoom: the zoom unit (device pixels of text per CSS pixel).
        assert_eq!(request["textScalePercent"], 300);
        // The facts of the engine's viewport decision; no decision of the host.
        assert_eq!(request["platform"], "ios");
        assert_eq!(request["boringMode"], true);
        assert!(request.get("viewportMeta").is_none());
        assert!(request.get("wheelMotion").is_none());
        // The animation scale rule draws some frames at scale 2: the chrome follows.
        let mut request = json!({"url":"about:blank","zoomUnit":200});
        view.frame_fields(&mut page, &mut request, 2.0)?;
        assert_eq!(request["shell"]["scale"], 2);
        assert_eq!(request["textScalePercent"], 200);
        assert_eq!(view.page_viewport(&mut page, [1206, 2334])?.size, [1206, 2334 - 120]);
        // The second call at the same size and shell uses the known answer.
        let before = log.borrow().len();
        assert_eq!(view.page_viewport(&mut page, [1206, 2334])?.size, [1206, 2214]);
        assert_eq!(view.page_viewport(&mut page, [1206, 2334])?.origin, [0, 120]);
        assert_eq!(log.borrow().len(), before);
        view.frame_done(5, Some(40), [1206, 2334], true);
        assert_eq!(view.browser.link_frame(), 5);
        assert_eq!(view.browser.shell().ok_or("no shell")?["scroll"], 40);
        Ok(())
    }

    #[test]
    fn a_fling_is_the_engines_motion_until_the_engine_ends_it() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        // Below the engine's stop speed: no fling, and no step moves the page.
        assert!(!view.fling_start(&mut page, 0.01, 1_000)?);
        assert_eq!(view.fling_step(&mut page, 17_000, 300)?, 0);
        // A fling: each tick adds the engine's motion; the frame sends it and the distance ahead.
        assert!(view.fling_start(&mut page, -3.0, 1_000)?);
        let start = log.borrow().iter().rev().find(|(_, r)| r["op"] == "flingStart").unwrap().1.clone();
        assert_eq!(start["velocity"], -3_000_000);
        assert_eq!(view.fling_step(&mut page, 17_667, 300)?, FLING_MOVED | FLING_RUNNING);
        assert_eq!(view.fling_step(&mut page, 34_333, 300)?, FLING_MOVED | FLING_RUNNING);
        let step = log.borrow().iter().rev().find(|(_, r)| r["op"] == "flingStep").unwrap().1.clone();
        assert_eq!(step["targetUs"], 34_333);
        assert_eq!(step["zoomUnit"], 300);
        assert_eq!(step["fling"]["speed"], -3_000_000);
        let mut request = json!({"url":"about:blank","zoomUnit":300});
        view.frame_fields(&mut page, &mut request, 3.0)?;
        assert_eq!(request["wheelMotion"], -60);
        assert_eq!(request["flingRemaining"], 900);
        assert_eq!(request["overscrollElastic"], true);
        // The engine ends it: no bits, the gesture ends.
        assert_eq!(view.fling_step(&mut page, 2_000_000, 300)?, FLING_MOVED);
        assert!(!view.flinging());
        // A touch stops a running fling; a finger on the page too.
        assert!(view.fling_start(&mut page, 3.0, 2_100_000)?);
        assert!(view.fling_stop());
        assert!(!view.fling_stop());
        assert!(view.fling_start(&mut page, 3.0, 2_200_000)?);
        view.scroll_phase(SCROLL_TOUCHING);
        assert!(!view.flinging());
        Ok(())
    }

    #[test]
    fn a_pan_reaches_the_frame_as_wheel_motion_until_the_engine_scrolls() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        view.scroll_by(-90);
        view.scroll_by(-30);
        let mut request = json!({"url":"about:blank","zoomUnit":300});
        view.frame_fields(&mut page, &mut request, 3.0)?;
        assert_eq!(request["nativeScroll"], true);
        assert_eq!(request["wheelMotion"], -120);
        // A refused composite frame is drawn again from a plain request: the motion is kept.
        let mut plain = json!({"url":"about:blank","zoomUnit":300});
        view.frame_fields(&mut page, &mut plain, 3.0)?;
        assert_eq!(plain["wheelMotion"], -120);
        // The engine's scroll position of the frame ends the motion.
        view.frame_done(6, Some(120), [1206, 2334], true);
        let mut next = json!({"url":"about:blank","zoomUnit":300});
        view.frame_fields(&mut page, &mut next, 3.0)?;
        assert!(next.get("wheelMotion").is_none());
        assert_eq!(next["shell"]["scroll"], 120);
        Ok(())
    }

    #[test]
    fn a_pull_past_an_edge_follows_the_engine_and_returns_after_the_lift() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        view.scroll_phase(SCROLL_TOUCHING);
        view.scroll_by(90);
        let mut request = json!({"url":"about:blank","zoomUnit":300});
        view.frame_fields(&mut page, &mut request, 3.0)?;
        assert_eq!(request["overscrollElastic"], true);
        assert!(request.get("overscroll").is_none());
        // The engine kept the page at the top and gave a pull of 90 rows.
        view.frame_done(6, Some(0), [1206, 2334], true);
        view.overscroll_done(Some(90));
        assert!(view.pulled());
        let mut next = json!({"url":"about:blank","zoomUnit":300});
        view.frame_fields(&mut page, &mut next, 3.0)?;
        assert_eq!(next["overscroll"], 90);
        // The finger lifts: the return is timed; no elastic motion.
        view.scroll_phase(SCROLL_ENDED);
        let mut back = json!({"url":"about:blank","zoomUnit":300});
        view.frame_fields(&mut page, &mut back, 3.0)?;
        assert!(back["overscrollMs"].is_u64());
        assert!(back.get("overscrollElastic").is_none());
        // The engine ends the return with a pull of 0.
        view.overscroll_done(Some(0));
        assert!(!view.pulled());
        let mut last = json!({"url":"about:blank","zoomUnit":300});
        view.frame_fields(&mut page, &mut last, 3.0)?;
        assert!(last.get("overscroll").is_none() && last.get("overscrollMs").is_none());
        Ok(())
    }

    #[test]
    fn a_pinch_saves_the_sites_text_size_and_the_engine_gives_the_zoom() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        view.frame_done(5, Some(100), [1206, 2334], true);
        log.borrow_mut().clear();
        assert!(view.pinch(&mut page, 1.5, 200, 300)?);
        let asked: Vec<Value> = log.borrow().iter().map(|(_, r)| r.clone()).collect();
        let actions: Vec<&str> = asked.iter().map(|r| r["action"].as_str().unwrap_or("")).collect();
        assert_eq!(actions, vec!["textSizeFor", "textSizePinch", "textSizeFor"]);
        assert_eq!(asked[1]["factor"], 1500);
        assert_eq!(asked[1]["site"], json!(view.committed()));
        assert_eq!(view.text_scale(&mut page, 300)?, 450);
        let mut request = json!({"url":"about:blank","zoomUnit":300});
        view.frame_fields(&mut page, &mut request, 3.0)?;
        assert_eq!(request["textScalePercent"], 450);
        // The point 200 px below the page top stays: (100 + 200) × 1.5 − 200 = 250.
        assert_eq!(request["wheelMotion"], 100 - 250);
        // At another zoom unit the engine gives the zoom, once.
        log.borrow_mut().clear();
        assert_eq!(view.text_scale(&mut page, 200)?, 300);
        assert_eq!(view.text_scale(&mut page, 200)?, 300);
        assert_eq!(log.borrow().len(), 1);
        // A pinch that leaves the size as it was changes nothing.
        assert!(!view.pinch(&mut page, 1.5, 0, 300)?);
        Ok(())
    }

    #[test]
    fn a_double_and_a_triple_tap_in_the_focused_address_select_a_word_and_all() -> Result<()> {
        // iOS Safari: a tap that focuses the field selects all; then a double tap selects a
        // word and a triple tap all. The host gives the tap count; the engine decides.
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        view.frame_done(5, None, [1206, 2334], true);
        view.input(&mut page, &event(TOUCH_DOWN, 300, 60))?;
        view.input(&mut page, &event(TOUCH_UP, 300, 60))?;
        assert!(view.address_focused());
        for (taps, sel) in [(2, json!([0, 4])), (3, json!([0, 11]))] {
            log.borrow_mut().clear();
            let down = Event { flags: taps << 8, ..event(TOUCH_DOWN, 300, 60) };
            assert!(view.input(&mut page, &down)?.consumed);
            let place = log.borrow().iter().rev().find(|(_, r)| r["op"] == "shellPlace").map(|(_, r)| r.clone())
                .ok_or("no shellPlace")?;
            assert_eq!(place["clicks"], taps);
            assert_eq!(view.browser.shell().ok_or("no shell")?["sel"], sel);
            view.input(&mut page, &Event { flags: taps << 8, ..event(TOUCH_UP, 300, 60) })?;
        }
        Ok(())
    }

    /// Paste on iOS (issue 1473; owner, 2026-12-07: "well I can't paste your giant url into the
    /// textarea"): Command-V asks the app for the pasteboard (host action), and only then the
    /// text goes to the engine; the host never reads the pasteboard on its own.
    #[test]
    fn command_v_asks_for_the_pasteboard_and_the_text_goes_to_the_engine() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        view.frame_done(5, None, [1206, 2334], true);
        view.input(&mut page, &event(TOUCH_DOWN, 300, 60))?;
        view.input(&mut page, &event(TOUCH_UP, 300, 60))?;
        assert!(view.address_focused());
        log.borrow_mut().clear();
        let input = view.input(&mut page, &event(KEY, 0x19, 2))?;
        assert_eq!(input.paste, Some("paste"));
        assert!(!log.borrow().iter().any(|(_, r)| r["op"] == "shellEdit"), "no edit before the text");
        // A long address that the pasteboard wraps: the engine gets it whole and cleans it.
        let long = format!("https://example.test/{}\n   {}", "q".repeat(1200), "r".repeat(1200));
        let pasted = view.paste(&mut page, "paste", &long)?;
        assert!(pasted.redraw && pasted.destination.is_none());
        let edit = log.borrow().iter().rev().find(|(_, r)| r["op"] == "shellEdit").map(|(_, r)| r.clone())
            .ok_or("no shellEdit")?;
        assert_eq!((edit["action"].as_str(), edit["text"].as_str()), (Some("paste"), Some(long.as_str())));
        assert!(view.address_focused());
        Ok(())
    }

    #[test]
    fn paste_and_go_navigates_to_the_cleaned_address() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        view.frame_done(5, None, [1206, 2334], true);
        let input = view.paste(&mut page, "pasteGo", "  https://example.test/b\n")?;
        assert_eq!(input.destination.map(|d| d.url).as_deref(), Some("https://example.test/b"));
        Ok(())
    }

    #[test]
    fn a_tap_on_the_caret_opens_the_edit_menu_whose_rows_cut_and_paste() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        view.frame_done(5, None, [1206, 2334], true);
        view.input(&mut page, &event(TOUCH_DOWN, 300, 60))?;
        view.input(&mut page, &event(TOUCH_UP, 300, 60))?;
        let tap = |view: &mut BrowserView, page: &mut Fake, x: i32, y: i32| -> Result<Input> {
            view.input(page, &event(TOUCH_DOWN, x, y))?;
            view.input(page, &event(TOUCH_UP, x, y))
        };
        // The tap on the caret: the engine's edit menu (`shellPlace` with `touch`).
        tap(&mut view, &mut page, 950, 60)?;
        let place = log.borrow().iter().rev().find(|(_, r)| r["op"] == "shellPlace").map(|(_, r)| r.clone())
            .ok_or("no shellPlace")?;
        assert_eq!((place["touch"].clone(), place["boringMode"].clone()), (json!(true), json!(true)));
        assert_eq!(view.browser.shell().ok_or("no shell")?["popupField"], "edit");
        // Cut: the engine's clipboard text goes to the pasteboard (host action copy).
        let cut = tap(&mut view, &mut page, 300, 1310)?;
        assert!(cut.copy.is_some() && cut.paste.is_none());
        // Paste: the host is asked for the pasteboard.
        tap(&mut view, &mut page, 950, 60)?;
        let paste = tap(&mut view, &mut page, 300, 1350)?;
        assert_eq!(paste.paste, Some("paste"));
        Ok(())
    }

    /// Issue https://github.com/danbri/factoidal-core/issues/1500 (was the expected failure
    /// `xfail_1500_bookmarks_are_not_kept_in_the_remote_pod_yet`): a bookmark with a pod set goes
    /// to the copy of the pod, a sync that Lean says is due runs on another thread with the token,
    /// and its result goes back to Lean (`podSettle`). The engine here is the fake of this file;
    /// the sync against `factoidal lws-serve` with the real engine is
    /// `tools/ios/test_pod_sync.py`.
    #[test]
    fn a_due_pod_sync_runs_on_its_own_thread_and_settles() -> Result<()> {
        let _lock = crate::profile::TOKEN_TEST_LOCK.lock();
        assert!(POD_TRANSPORT);
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        // A change of the copy, as Lean's answer to a bookmark gives it in pod mode.
        view.profile.borrow_mut().pod.absorb(&mut json!({"pod":"{\"pod\":\"https://pod.example/\"}"}))?;
        crate::profile::set_pod_token("t0k");
        let (seen, ran) = std::sync::mpsc::channel();
        let caller = std::thread::current().id();
        view.set_pod_runner(std::sync::Arc::new(move |copy: String, job: String, token: String| {
            let _ = seen.send((std::thread::current().id(), copy, job, token));
            Ok(json!({"reach":"reachable","got":[]}))
        }));
        assert!(!view.pod_tick(&mut page, 1000)?, "a started sync changes nothing yet");
        let (thread, copy, job, token) = ran.recv_timeout(std::time::Duration::from_secs(5))?;
        assert_ne!(thread, caller);
        assert_eq!((copy.as_str(), job.as_str(), token.as_str()), ("{\"pod\":\"https://pod.example/\"}", "flush", "t0k"));
        let mut settled = false;
        for _ in 0..500 {
            if view.pod_tick(&mut page, 1001)? { settled = true; break; }
            std::thread::sleep(std::time::Duration::from_millis(2));
        }
        assert!(settled);
        assert!(log.borrow().iter().any(|(_, r)| r["op"] == "podSettle"));
        assert!(log.borrow().iter().all(|(_, r)| !r.to_string().contains("t0k")), "the token reached the engine log");
        assert_eq!(view.profile.borrow().pod.reach(), "reachable");
        crate::profile::set_pod_token("");
        Ok(())
    }

    #[test]
    fn a_pod_token_from_settings_goes_to_the_app_and_not_to_the_profile() -> Result<()> {
        let _lock = crate::profile::TOKEN_TEST_LOCK.lock();
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        let mut input = Input::default();
        log.borrow_mut().clear();
        view.apply_preference(&mut page, json!({"action":"podToken","argument":"s3cret"}), &mut input)?;
        assert_eq!(input.pod_token.as_deref(), Some("s3cret"));
        assert!(log.borrow().iter().all(|(_, r)| r["op"] != "stateProfile"), "the token reached the profile");
        assert_eq!(crate::profile::pod_token().as_deref(), Some("s3cret"));
        crate::profile::set_pod_token("");
        Ok(())
    }

    #[test]
    fn a_sound_change_in_settings_goes_to_the_engine() -> Result<()> {
        // Issue 1528: the host gives the saved value to the engine (op `sound`); it decides nothing.
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        let mut input = Input::default();
        log.borrow_mut().clear();
        view.apply_preference(&mut page, json!({"action":"sound","argument":"off"}), &mut input)?;
        let sent: Vec<Value> = log.borrow().iter().filter(|(_, r)| r["op"] == "sound").map(|(_, r)| r.clone()).collect();
        assert_eq!(sent, vec![json!({"op":"sound","sound":"off"})]);
        log.borrow_mut().clear();
        view.apply_preference(&mut page, json!({"action":"sound","argument":"on"}), &mut input)?;
        let sent: Vec<Value> = log.borrow().iter().filter(|(_, r)| r["op"] == "sound").map(|(_, r)| r.clone()).collect();
        assert_eq!(sent, vec![json!({"op":"sound","sound":"on"})]);
        // A settings read with no `sound` field (an engine before issue 1528) sends nothing.
        log.borrow_mut().clear();
        view.read_settings(&mut page);
        assert!(log.borrow().iter().all(|(_, r)| r["op"] != "sound"));
        Ok(())
    }

    #[test]
    fn the_chrome_takes_input_before_the_page() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        view.frame_done(5, None, [1206, 2334], true);
        log.borrow_mut().clear();
        let down = view.input(&mut page, &event(TOUCH_DOWN, 300, 60))?;
        let up = view.input(&mut page, &event(TOUCH_UP, 300, 60))?;
        assert!(down.consumed && up.consumed);
        assert!(view.address_focused());
        let seen = ops(&log);
        assert!(seen.iter().all(|(_, op)| op != "nativeLinkHit"), "{seen:?}");
        assert_eq!(seen[0].1, "shellHit");
        // Typing: one code point per event, through shellText.
        log.borrow_mut().clear();
        let typed = view.input(&mut page, &event(TEXT, i32::from(b'x'), 0))?;
        assert!(typed.consumed && typed.redraw);
        assert_eq!(ops(&log), vec![(0, "shellText".to_owned())]);
        log.borrow_mut().clear();
        let back = view.input(&mut page, &event(KEY, 0x2A, 0))?;
        assert!(back.consumed);
        assert_eq!(log.borrow()[0].1["op"], "shellKey");
        assert_eq!(log.borrow()[0].1["key"], 51);
        // Return routes the field; the engine chose the start page.
        let enter = view.input(&mut page, &event(KEY, 0x28, 0))?;
        let destination = enter.destination.ok_or("no destination")?;
        assert_eq!(destination.page.as_deref(), Some("start"));
        // A touch on the page goes to the page's links, not to the chrome.
        log.borrow_mut().clear();
        view.browser
            .committed(&mut page, "about:blank", destination)?;
        view.frame_done(6, None, [1206, 2334], true);
        log.borrow_mut().clear();
        let page_touch = view.input(&mut page, &event(TOUCH_DOWN, 300, 900))?;
        assert!(!page_touch.consumed);
        let seen = ops(&log);
        assert_eq!(
            seen.iter().map(|(_, op)| op.as_str()).collect::<Vec<_>>(),
            ["shellHit", "nativeLinkHit"]
        );
        Ok(())
    }

    #[test]
    fn navigation_begins_loads_in_a_new_session_finishes_and_commits() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        log.borrow_mut().clear();
        let destination = Destination {
            url: "foafnaut://start".to_owned(),
            page: Some("start".to_owned()),
            profile_edit: None,
            history: None,
            initiator: String::new(),
            post: None,
            local_file: None,
            prepared_page: None,
        };
        let done = view.navigate(&mut page, || Ok(Fake::new(1, &log)), destination, no_web)?;
        let Navigated::Loaded { url, source, .. } = done else {
            return Err("the start page did not load".into());
        };
        assert_eq!(
            (url.as_str(), source.as_str()),
            ("foafnaut://start", "<p>Start</p>")
        );
        assert_eq!(view.committed(), "foafnaut://start");
        assert_eq!(
            ops(&log),
            vec![
                (0, "shellPendingNavigation:start".to_owned()),
                (1, "nativeStartPage".to_owned()),
                (0, "shellPendingNavigation:done".to_owned()),
                (1, "historyPush".to_owned()),
                (1, "shellCommitFocus".to_owned()),
                (1, "stateProfile:visit".to_owned()),
                (1, "stateProfile:bookmarked".to_owned()),
            ]
        );
        Ok(())
    }

    #[test]
    fn a_web_address_goes_to_the_network_loader_and_the_bundled_page_does_not() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        let web = Destination {
            url: "https://example.org/".to_owned(),
            page: None,
            profile_edit: None,
            history: None,
            initiator: String::new(),
            post: None,
            local_file: None,
            prepared_page: None,
        };
        // A failed network load: the engine's navigation state says so; nothing is committed.
        log.borrow_mut().clear();
        let failing = web.clone_for_test();
        let done = view.navigate(&mut page, || Ok(Fake::new(1, &log)), failing, |_, _| {
            Err("connection refused".into())
        })?;
        assert!(matches!(done, Navigated::Failed(ref reason) if reason == "connection refused"));
        assert_eq!(view.committed(), "about:blank");
        assert_eq!(
            ops(&log),
            vec![
                (0, "shellPendingNavigation:start".to_owned()),
                (0, "shellPendingNavigation:failed".to_owned()),
            ]
        );
        assert_eq!(view.browser.shell().ok_or("no shell")?["loadFailed"], true);
        // A network load in the new session: the final URL (after a redirect) is committed.
        log.borrow_mut().clear();
        let mut asked = None;
        let done = view.navigate(&mut page, || Ok(Fake::new(3, &log)), web, |session, to| {
            asked = Some((session.id, to.url.clone()));
            Ok(("https://example.org/home".to_owned(), "<p>Web</p>".to_owned()))
        })?;
        assert_eq!(asked, Some((3, "https://example.org/".to_owned())));
        let Navigated::Loaded { url, source, .. } = done else {
            return Err("the web page did not load".into());
        };
        assert_eq!((url.as_str(), source.as_str()), ("https://example.org/home", "<p>Web</p>"));
        assert_eq!(view.committed(), "https://example.org/home");
        assert_eq!(
            ops(&log),
            vec![
                (0, "shellPendingNavigation:start".to_owned()),
                (0, "shellPendingNavigation:done".to_owned()),
                (3, "historyPush".to_owned()),
                (3, "shellCommitFocus".to_owned()),
                (3, "stateProfile:visit".to_owned()),
                (3, "stateProfile:bookmarked".to_owned()),
            ]
        );
        let bundled = Destination {
            url: "about:blank".to_owned(),
            page: None,
            profile_edit: None,
            history: None,
            initiator: String::new(),
            post: None,
            local_file: None,
            prepared_page: None,
        };
        let done = view.navigate(&mut page, || Ok(Fake::new(2, &log)), bundled, no_web)?;
        assert!(matches!(done, Navigated::Loaded { ref source, .. } if source == "<p>Bundled</p>"));
        Ok(())
    }

    #[test]
    fn a_server_that_cannot_be_reached_shows_the_offline_page_under_the_failed_address() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        view.set_offline_page(Some(Rc::new(OfflinePage::from_source("<p>Rex</p>"))));
        let failed = "https://unreachable.example/";
        // A connection error before any response: the engine chooses the offline page.
        log.borrow_mut().clear();
        let refused = |_: &mut Fake, _: &Destination| -> Result<(String, String)> {
            Err(Box::new(LoadFailure { why: "network error".into(), status: 0, transport: "refused".into(), ..LoadFailure::default() }))
        };
        let done = view.navigate(&mut page, || Ok(Fake::new(1, &log)), web_destination(failed), refused)?;
        let Navigated::Offline { destination, reason } = done else {
            return Err("a refused connection did not show the offline page".into());
        };
        assert_eq!(reason, "network error");
        let asked = log.borrow().iter().find(|(_, request)| request["op"] == "navigationFailure")
            .map(|(id, request)| (*id, request["status"].clone(), request["transport"].clone()));
        assert_eq!(asked, Some((0, json!(0), json!("refused"))));
        let shown = view.show_offline(Fake::new(2, &log), destination)?;
        let Navigated::Loaded { url, source, .. } = shown else {
            return Err("the offline page was not committed".into());
        };
        // The document is the offline page at its own address; the address field, the history
        // entry and a reload keep the failed address; the navigation state stays failed.
        assert_eq!((url.as_str(), source.as_str()), (OFFLINE_URL, "<p>Rex</p>"));
        assert_eq!(view.document(), (OFFLINE_URL.to_owned(), "<p>Rex</p>".to_owned()));
        assert_eq!(view.committed(), failed);
        assert_eq!(view.page_kind(), Some("offline"));
        assert_eq!(view.browser.shell().ok_or("no shell")?["loadFailed"], true);
        assert_eq!(view.browser.history.url.as_deref(), Some(failed));
        assert!(log.borrow().iter().any(|(id, request)| *id == 2 && request["op"] == "historyPush"
            && request["url"] == failed));
        assert!(!ops(&log).contains(&(2, "stateProfile:visit".to_owned())), "no history visit for an error page");
        // An HTTP 404 is not offline: the failure stays a failure with the old page.
        let not_found = |_: &mut Fake, _: &Destination| -> Result<(String, String)> {
            Err(Box::new(LoadFailure { why: "not found".into(), status: 404, transport: String::new(), ..LoadFailure::default() }))
        };
        let done = view.navigate(&mut page, || Ok(Fake::new(3, &log)), web_destination("https://example.org/missing"), not_found)?;
        assert!(matches!(done, Navigated::Failed(ref reason) if reason == "not found"));
        // A TLS refusal is not offline either.
        let tls = |_: &mut Fake, _: &Destination| -> Result<(String, String)> {
            Err(Box::new(LoadFailure { why: "network error".into(), status: 0, transport: "tls".into(), ..LoadFailure::default() }))
        };
        let done = view.navigate(&mut page, || Ok(Fake::new(4, &log)), web_destination("https://bad-cert.example/"), tls)?;
        assert!(matches!(done, Navigated::Failed(_)));
        assert_eq!(view.committed(), failed);
        // The address typed: foafnaut://offline loads the page with no network.
        let typed = Destination { page: Some("offline".to_owned()), ..web_destination(OFFLINE_URL) };
        let done = view.navigate(&mut page, || Ok(Fake::new(5, &log)), typed, no_web)?;
        assert!(matches!(done, Navigated::Loaded { ref source, .. } if source == "<p>Rex</p>"));
        assert_eq!(view.committed(), OFFLINE_URL);
        Ok(())
    }

    #[test]
    fn with_no_offline_page_a_failed_load_keeps_the_old_page() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        let refused = |_: &mut Fake, _: &Destination| -> Result<(String, String)> {
            Err(Box::new(LoadFailure { why: "network error".into(), status: 0, transport: "refused".into(), ..LoadFailure::default() }))
        };
        let done = view.navigate(&mut page, || Ok(Fake::new(1, &log)), web_destination("https://x.example/"), refused)?;
        assert!(matches!(done, Navigated::Failed(_)));
        let typed = Destination { page: Some("offline".to_owned()), ..web_destination(OFFLINE_URL) };
        let done = view.navigate(&mut page, || Ok(Fake::new(2, &log)), typed, no_web)?;
        assert!(matches!(done, Navigated::Failed(_)));
        assert_eq!(view.committed(), "about:blank");
        Ok(())
    }

    #[test]
    fn a_bundled_app_page_loads_only_under_its_declared_address() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let mut page = Fake::new(0, &log);
        let mut view = BrowserView::open(&mut page, "foafnaut://app/first", "<p>Bundled</p>", 3)?;
        let app = |url: &str| Destination { page: Some("app".to_owned()), ..web_destination(url) };
        let never = |_: &mut Fake, _: &Destination| -> Result<(String, String)> { Err("no network".into()) };
        let done = view.navigate(&mut page, || Ok(Fake::new(1, &log)), app("foafnaut://app/first"), never)?;
        assert!(matches!(done, Navigated::Loaded { ref url, ref source, .. }
            if url == "foafnaut://app/first" && source == "<p>Bundled</p>"));
        let other = view.navigate(&mut page, || Ok(Fake::new(2, &log)), app("foafnaut://app/other"), never)?;
        assert!(matches!(other, Navigated::Failed(_)));
        assert_eq!(view.committed(), "foafnaut://app/first");
        Ok(())
    }

    fn web_destination(url: &str) -> Destination {
        Destination {
            url: url.to_owned(),
            page: None,
            profile_edit: None,
            history: None,
            initiator: String::new(),
            post: None,
            local_file: None,
            prepared_page: None,
        }
    }

    fn wait<T: 'static>(load: &Background<T>) -> std::result::Result<T, String> {
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
        loop {
            if let Some(result) = load.poll() {
                return result;
            }
            assert!(std::time::Instant::now() < deadline, "the load did not end");
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
    }

    #[test]
    fn a_network_load_runs_off_the_calling_thread_and_commits_on_it() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        let to = web_destination("https://example.org/");
        assert!(view.is_web(&to));
        let pending = view.begin(&mut page, to)?;
        let caller = std::thread::current().id();
        let (release, gate) = std::sync::mpsc::channel::<()>();
        let load = Background::spawn(pending, move || {
            gate.recv().ok();
            (std::thread::current().id(), "<p>Web</p>".to_owned())
        })?;
        // While the load waits, the calling thread is free: no result yet.
        assert!(load.poll().is_none());
        release.send(()).ok();
        let (worker, source) = wait(&load)?;
        assert_ne!(worker, caller);
        let Background { pending, .. } = load;
        let done = view.finish(
            &mut page,
            pending,
            Ok((Fake::new(4, &log), "https://example.org/".to_owned(), source)),
        )?;
        assert!(matches!(done, Navigated::Loaded { ref source, .. } if source == "<p>Web</p>"));
        assert_eq!(view.committed(), "https://example.org/");
        Ok(())
    }

    #[test]
    fn a_superseded_load_is_dropped() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        let first = view.begin(&mut page, web_destination("https://a.example/"))?;
        let (release, gate) = std::sync::mpsc::channel::<()>();
        let (ended, done) = std::sync::mpsc::channel::<()>();
        let slow = Background::spawn(first, move || {
            gate.recv().ok();
            "<p>A</p>".to_owned()
        })?;
        let second = view.begin(&mut page, web_destination("https://b.example/"))?;
        let fast = Background::spawn(second, move || {
            let _ended = ended;
            "<p>B</p>".to_owned()
        })?;
        // The host keeps only the newest load: the first is dropped before it ends.
        drop(slow);
        release.send(()).ok();
        assert_eq!(wait(&fast)?, "<p>B</p>");
        assert!(done.recv().is_err(), "the second job ended");
        let Background { pending, .. } = fast;
        assert_eq!(pending.destination.url, "https://b.example/");
        let result = view.finish(
            &mut page,
            pending,
            Ok((Fake::new(5, &log), "https://b.example/".to_owned(), "<p>B</p>".to_owned())),
        )?;
        assert!(matches!(result, Navigated::Loaded { .. }));
        assert_eq!(view.committed(), "https://b.example/");
        Ok(())
    }

    /// Owner's console, 2026-12-07: two loads of https://en.wikipedia.org/wiki/Map 1 s apart both
    /// fetched everything (2 x 3.9 MB). The engine ignores the second activation of the address in
    /// flight; a newer address cancels the old load, whose fetches stop (issue 1473).
    #[test]
    fn a_second_tap_is_ignored_and_a_new_address_cancels_the_fetches_of_the_old_load() -> Result<()> {
        use std::sync::atomic::{AtomicU32, Ordering};
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        let fetches = std::sync::Arc::new(AtomicU32::new(0));
        let job = |fetches: std::sync::Arc<AtomicU32>, ended: std::sync::mpsc::Sender<()>| move || {
            let _ended = ended;
            // A page with 200 subresources, one fetch each 2 ms, as network.rs makes them.
            for _ in 0..200 {
                if load_cancelled() {
                    break;
                }
                load_fact(LoadStep::ResourceStarted);
                fetches.fetch_add(1, Ordering::Relaxed);
                std::thread::sleep(std::time::Duration::from_millis(2));
                load_fact(LoadStep::ResourceDone);
            }
            "<p>Map</p>".to_owned()
        };
        let map = "https://en.wikipedia.org/wiki/Map";
        let first = view.begin_once(&mut page, web_destination(map))?.ok_or("the first tap started nothing")?;
        let (ended, first_end) = std::sync::mpsc::channel::<()>();
        let load = Background::spawn(first, job(std::sync::Arc::clone(&fetches), ended))?;
        while fetches.load(Ordering::Relaxed) < 3 {
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        // The progress facts of the load: subresources started.
        assert!(load.progress()["started"].as_u64().is_some_and(|n| n >= 3));
        // The second tap on the same link: no new navigation, the load goes on.
        assert!(view.begin_once(&mut page, web_destination(map))?.is_none());
        assert!(load.poll().is_none());
        // Another address: a new navigation; dropping the old load cancels it.
        let second = view.begin_once(&mut page, web_destination("https://example.test/b"))?;
        assert!(second.is_some());
        drop(load);
        assert!(matches!(first_end.recv_timeout(std::time::Duration::from_secs(5)),
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected)), "the old load did not end");
        let counted = fetches.load(Ordering::Relaxed);
        assert!(counted < 200, "the old load made all {counted} fetches");
        std::thread::sleep(std::time::Duration::from_millis(20));
        assert_eq!(fetches.load(Ordering::Relaxed), counted, "fetches went on after the cancel");
        Ok(())
    }

    #[test]
    fn the_bookmark_star_writes_the_profile_and_shows_its_state() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let mut page = Fake::new(0, &log);
        let mut view = BrowserView::open_with(&mut page, "https://example.org/", "<p>B</p>", 3, Profile::memory())?;
        assert_eq!(view.browser.shell().ok_or("no shell")?["bookmarks"], true);
        assert_eq!(view.browser.shell().ok_or("no shell")?["bookmarked"], false);
        view.toggle_bookmark(&mut page, "bookmark")?;
        assert_eq!(view.browser.shell().ok_or("no shell")?["bookmarked"], true);
        view.toggle_bookmark(&mut page, "unbookmark")?;
        assert_eq!(view.browser.bookmarked, Some(false));
        // The saved settings reach the controller: the search engine for the address bar.
        assert_eq!(view.browser.search_provider, "mojeek");
        assert_eq!(view.scripts, "bubblepop");
        Ok(())
    }

    #[test]
    fn settings_load_from_the_engine_and_a_change_reloads_them() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        let destination = Destination {
            url: "foafnaut://settings".to_owned(),
            page: Some("settings".to_owned()),
            profile_edit: None,
            history: None,
            initiator: String::new(),
            post: None,
            local_file: None,
            prepared_page: None,
        };
        log.borrow_mut().clear();
        let done = view.navigate(&mut page, || Ok(Fake::new(1, &log)), destination, no_web)?;
        let Navigated::Loaded { source, mut session, .. } = done else {
            return Err("Settings did not load".into());
        };
        assert_eq!(source, "<p>Settings webpki</p>");
        let asked: Vec<Value> = log.borrow().iter().filter(|(_, r)| r["op"] == "desktopSettingsPage")
            .map(|(_, r)| r.clone()).collect();
        assert_eq!(asked[0]["storageRootForm"], true);
        assert_eq!(asked[0]["tlsRoots"], "webpki");
        // The saved boring mode goes to the page (the fake profile answers true).
        assert_eq!(asked[0]["boringMode"], true);
        // The pod facts: whether a token is set, the transport is on, the platform (issue 1500).
        assert!(asked[0]["podToken"].is_boolean());
        assert_eq!(asked[0]["podInUse"], true);
        assert_eq!(asked[0]["platform"], HOST_OS);
        // The build commit is a fact from the app: absent until it is set, then passed as given.
        let _guard = crate::build_id::TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        crate::build_id::set("");
        let none = view.settings_source(&mut session)?;
        assert_eq!(none, "<p>Settings webpki</p>");
        crate::build_id::set("0123456789abcdef-dirty");
        view.settings_source(&mut session)?;
        let asked_now: Vec<Value> = log.borrow().iter().filter(|(_, r)| r["op"] == "desktopSettingsPage")
            .map(|(_, r)| r.clone()).collect();
        assert!(asked_now[1].get("buildCommit").is_none());
        assert_eq!(asked_now[2]["buildCommit"], "0123456789abcdef-dirty");
        crate::build_id::set("");
        let mut input = Input::default();
        view.apply_preference(&mut session, json!({"action":"search","argument":"duckduckgo","refreshSettings":true}), &mut input)?;
        assert_eq!(input.reload.map(|(url, _)| url).as_deref(), Some("foafnaut://settings"));
        assert_eq!(view.browser.search_provider, "duckduckgo");
        Ok(())
    }

    #[test]
    fn a_submitted_settings_form_saves_the_pod_address_and_reloads_settings() -> Result<()> {
        // Issue 1473 (owner, 2026-12-08): the pod field of Settings could not be saved. The page's
        // form submission (a turn's `navigate`) goes to the engine's route, as on the desktop.
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        let destination = Destination { page: Some("settings".to_owned()), ..web_destination("foafnaut://settings") };
        let done = view.navigate(&mut page, || Ok(Fake::new(1, &log)), destination, no_web)?;
        let Navigated::Loaded { mut session, .. } = done else {
            return Err("Settings did not load".into());
        };
        log.borrow_mut().clear();
        let nav = json!({"url":"foafnaut://settings?pod=https%3A%2F%2Ffoafos-xmpp.fly.dev%3A8443%2F","method":"get"});
        let input = view.form(&mut session, nav)?;
        let routed: Vec<Value> = log.borrow().iter().filter(|(_, r)| r["op"] == "shellRoute")
            .map(|(_, r)| r.clone()).collect();
        assert_eq!(routed.len(), 1);
        assert_eq!(routed[0]["activated"], true);
        assert_eq!(routed[0]["storageRootForm"], true);
        let saved: Vec<Value> = log.borrow().iter().filter(|(_, r)| r["op"] == "stateProfile")
            .map(|(_, r)| r.clone()).collect();
        assert!(saved.iter().any(|r| r["action"] == "storageRoot" && r["argument"] == "https://foafos-xmpp.fly.dev:8443/"),
            "the pod address did not reach the profile: {saved:?}");
        assert_eq!(input.reload.map(|(url, _)| url).as_deref(), Some("foafnaut://settings"));
        // Another form loads its action.
        let web = view.form(&mut session, json!({"url":"https://example.org/q?a=1","method":"get"}))?;
        assert_eq!(web.destination.map(|d| d.url).as_deref(), Some("https://example.org/q?a=1"));
        Ok(())
    }

    #[test]
    fn keys_for_a_page_text_control_take_the_desktop_key_wire() {
        // Typed text, Return (submits the form in the engine), Backspace, Escape (hides the
        // keyboard), Command-V (the app gives the pasteboard as text).
        assert_eq!(page_key(TEXT, 'é' as i32, 0), PageKey::Send(json!({"text":"é"})));
        assert_eq!(page_key(KEY, 0x28, 0), PageKey::Send(json!({"mac":36,"modifiers":0})));
        assert_eq!(page_key(KEY, 0x2A, 0), PageKey::Send(json!({"mac":51,"modifiers":0})));
        assert_eq!(page_key(KEY, 0x29, 0), PageKey::Hide(json!({"mac":53,"modifiers":0})));
        assert_eq!(page_key(KEY, 0x19, 2), PageKey::Paste);
        assert_eq!(page_key(KEY, 0x04, 2), PageKey::Send(json!({"mac":0,"modifiers":2})));
        assert_eq!(page_key(KEY, 0x77, 0), PageKey::Ignore);
        assert_eq!(page_key(TEXT, -1, 0), PageKey::Ignore);
    }

    #[test]
    fn a_long_press_opens_the_engines_touch_menu_and_its_rows_act() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        view.frame_done(5, None, [1206, 2334], true);
        let link = "https://example.org/linked";
        let menu = view.context_menu(&mut page, 300, 1200, false)?;
        assert_eq!(menu, json!({"href":link,"handled":true}));
        let asked = log.borrow().iter().rev().find(|(_, r)| r["op"] == "shellPopup").map(|(_, r)| r.clone())
            .ok_or("no menu request")?;
        assert_eq!((asked["width"].clone(), asked["height"].clone()), (json!(1206), json!(2334)));
        assert_eq!((asked["x"].clone(), asked["y"].clone(), asked["boringMode"].clone()), (json!(300), json!(1200), json!(true)));
        // A tap on a row: down and up on it. The engine closes the menu (`shellPopup` close).
        let tap = |view: &mut BrowserView, page: &mut Fake, y: i32| -> Result<Input> {
            assert!(view.input(page, &event(TOUCH_DOWN, 300, y))?.consumed);
            log.borrow_mut().clear();
            let up = view.input(page, &event(TOUCH_UP, 300, y))?;
            assert!(up.consumed && up.redraw);
            assert!(ops(&log).iter().any(|(_, op)| op == "shellPopup:close"));
            Ok(up)
        };
        let copied = tap(&mut view, &mut page, 1300 + 2 * 44 + 5)?;
        assert_eq!(copied.copy.as_deref(), Some(link));
        assert!(view.browser.shell().is_some_and(|shell| shell["popup"] == false));
        view.context_menu(&mut page, 300, 1200, false)?;
        let shared = tap(&mut view, &mut page, 1300 + 3 * 44 + 5)?;
        assert_eq!(shared.share.as_deref(), Some(link));
        view.context_menu(&mut page, 300, 1200, false)?;
        let open = tap(&mut view, &mut page, 1305)?;
        assert_eq!(open.destination.map(|to| to.url).as_deref(), Some(link));
        view.context_menu(&mut page, 300, 1200, false)?;
        let tab = tap(&mut view, &mut page, 1300 + 44 + 5)?.tab.ok_or("no tab")?;
        assert!(matches!(tab.change, shared::TabChange::Open { active: 1, .. }));
        // A tap outside the menu closes it and does nothing else; the page does not get it.
        view.context_menu(&mut page, 300, 1200, false)?;
        let outside = tap(&mut view, &mut page, 300)?;
        assert!(outside.copy.is_none() && outside.share.is_none() && outside.destination.is_none());
        // Escape closes it.
        view.context_menu(&mut page, 300, 1200, false)?;
        log.borrow_mut().clear();
        let escape = view.input(&mut page, &event(KEY, 0x29, 0))?;
        assert!(escape.consumed && escape.redraw);
        assert_eq!(ops(&log), [(0, "shellPopup:close".to_owned())]);
        // A press with no link: no href and no menu.
        assert_eq!(view.context_menu(&mut page, 300, 300, false)?, json!({"href":null,"handled":false}));
        Ok(())
    }

    /// Issue 1518 (owner, iPhone, 2026-12-08: "Although I can type in there, I cannot paste or
    /// select"): while a text control of the page has the focus, a long press gives the engine's
    /// edit menu for it (the fact `textEntry` goes with the press), and its rows ask the frame
    /// loop for a page edit: Paste (the app reads the pasteboard) and Select All.
    #[test]
    fn a_long_press_with_a_focused_page_control_opens_its_edit_menu_and_its_rows_ask_for_page_edits() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        view.frame_done(5, None, [1206, 2334], true);
        // No text control has the focus: no menu where there is no link.
        assert_eq!(view.context_menu(&mut page, 300, 300, false)?, json!({"href":null,"handled":false}));
        let asked = log.borrow().iter().rev().find(|(_, r)| r["op"] == "shellPopup").map(|(_, r)| r.clone())
            .ok_or("no menu request")?;
        assert_eq!(asked["textEntry"], json!(false));
        assert_eq!(view.context_menu(&mut page, 300, 300, true)?, json!({"href":null,"handled":true}));
        let row = |view: &mut BrowserView, page: &mut Fake, y: i32| -> Result<Input> {
            assert!(view.input(page, &event(TOUCH_DOWN, 300, y))?.consumed);
            view.input(page, &event(TOUCH_UP, 300, y))
        };
        let paste = row(&mut view, &mut page, 1344 + 5)?;
        assert!(paste.consumed && paste.redraw);
        assert_eq!((paste.page_text_edit, paste.paste, paste.copy.as_deref()), (Some("paste"), None, None));
        view.context_menu(&mut page, 300, 300, true)?;
        let all = row(&mut view, &mut page, 1305)?;
        assert_eq!(all.page_text_edit, Some("selectAll"));
        // A tap outside the menu closes it and asks for nothing.
        view.context_menu(&mut page, 300, 300, true)?;
        assert_eq!(row(&mut view, &mut page, 300)?.page_text_edit, None);
        Ok(())
    }

    #[test]
    fn the_tabs_control_opens_the_engines_list_of_tabs_and_its_rows_change_tabs() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (mut view, mut page) = open(&log)?;
        view.frame_done(5, None, [1206, 2334], true);
        let tap = |view: &mut BrowserView, page: &mut Fake, x: i32, y: i32| -> Result<Input> {
            assert!(view.input(page, &event(TOUCH_DOWN, x, y))?.consumed);
            let up = view.input(page, &event(TOUCH_UP, x, y))?;
            assert!(up.consumed);
            Ok(up)
        };
        log.borrow_mut().clear();
        let opened = tap(&mut view, &mut page, 1150, 20)?;
        assert!(opened.redraw && opened.tab.is_none());
        let asked = log.borrow().iter().find(|(_, r)| r["op"] == "shellPopup").map(|(_, r)| r.clone())
            .ok_or("no list request")?;
        assert_eq!((asked["action"].clone(), asked["width"].clone(), asked["height"].clone()),
            (json!("tabs"), json!(1206), json!(2334)));
        let select = tap(&mut view, &mut page, 300, 1305)?.tab.ok_or("no tab change")?;
        assert!(matches!(select.change, shared::TabChange::Select { active: 0 }));
        tap(&mut view, &mut page, 1150, 20)?;
        let new = tap(&mut view, &mut page, 300, 1350)?.tab.ok_or("no tab change")?;
        assert!(matches!(new.change, shared::TabChange::Open { active: 1, .. }));
        // A tap outside closes the list and changes nothing.
        tap(&mut view, &mut page, 1150, 20)?;
        assert!(tap(&mut view, &mut page, 300, 300)?.tab.is_none());
        assert_eq!(view.browser.shell().ok_or("no shell")?["popup"], false);
        Ok(())
    }

    #[test]
    fn a_new_tab_has_its_own_session_and_the_new_tab_page() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let (view, _) = open(&log)?;
        let mut second = Fake::new(9, &log);
        let tab = view.new_tab(&mut second)?;
        assert_eq!(tab.document(), ("foafnaut://newtab".to_owned(), "<p>New tab</p>".to_owned()));
        assert_eq!(tab.bundled_url, "about:blank");
        Ok(())
    }

    /// The app starts on the new tab page (owner, 2026-12-08: "Also we need a start page"); the
    /// bundled ident page stays at its address for the link of that page, and the focus stays on
    /// the page (no keyboard at start: `appStart`, `screenKeyboard`).
    #[test]
    fn the_app_starts_on_the_new_tab_page_and_keeps_the_bundled_page() -> Result<()> {
        let log = Rc::new(RefCell::new(Vec::new()));
        let mut page = Fake::new(1, &log);
        let view = BrowserView::open_start(&mut page, "foafnaut://app/first", "<p>Bundled</p>", 3)?;
        assert_eq!(view.document(), ("foafnaut://newtab".to_owned(), "<p>New tab</p>".to_owned()));
        assert_eq!(view.page_kind(), Some("newtab"));
        assert_eq!(view.bundled_url, "foafnaut://app/first");
        assert_eq!(view.bundled_source, "<p>Bundled</p>");
        let focus: Vec<Value> = log.borrow().iter().filter(|(_, r)| r["op"] == "shellCommitFocus")
            .map(|(_, r)| r.clone()).collect();
        assert!(focus.iter().any(|r| r["appStart"] == true && r["screenKeyboard"] == true), "{focus:?}");
        Ok(())
    }
}
