//! Browser shell, history and navigation transport shared by native hosts.
//!
//! The engine answers the existing operations. Hosts supply key-code facts and
//! opaque grants from their file picker; this module neither opens files nor
//! manufactures a grant from a URL.

use std::collections::HashMap;
use std::marker::PhantomData;

use serde::Deserialize;
use serde_json::{Value, json};

use crate::context_menu::Menu;
use crate::input::Event;
use crate::query::EngineQuery;
use crate::selection;

use crate::Result;

/// A grant created by a host's file picker. Cloning retains that same grant.
/// There is deliberately no constructor from a path or URL in the shared core.
pub trait FileGrant: Clone {
    fn url(&self) -> &str;
}

/// OS input facts and host capability facts supplied explicitly by an adapter.
/// Implementations translate platform key codes; the engine assigns commands.
/// Optional services stay disabled until the adapter can handle their effects.
pub trait Host {
    const PLATFORM: &'static str;
    const STORAGE_ROOT_FORM: bool;
    const NATIVE_CONSOLE: bool = false;
    const NATIVE_PROFILE: bool = false;
    const NATIVE_OUTSIDE: bool = false;
    /// The keyboard is drawn on the screen (a phone): a fact for the engine's focus at app start.
    const SCREEN_KEYBOARD: bool = false;

    fn field_key(event: &Event) -> Option<(i32, i32)>;
    fn command_key(event: &Event) -> Option<CommandKey>;
}

/// The two key wire formats already consumed by the engine. This carries facts
/// from the OS adapter, not a host decision about what a key does.
pub enum CommandKey {
    Native { key: i32, modifiers: i32 },
    Named { key: &'static str, modifier: String },
}

/// A form body already encoded by the engine. No form encoding is done here.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct FormPost {
    body_base64: String,
    body_type: String,
}

impl FormPost {
    pub fn body_base64(&self) -> &str {
        &self.body_base64
    }

    pub fn body_type(&self) -> &str {
        &self.body_type
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct History {
    history: Value,
    pub url: Option<String>,
    pub can_back: bool,
    pub can_forward: bool,
}

pub enum PreparedPage {
    Search(Value),
    Source(String),
}

/// The page's viewport in the window, in backing pixels (`shellInfo` `pageViewport`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PageViewport {
    pub origin: [u32; 2],
    pub size: [u32; 2],
}

impl PageViewport {
    pub fn of_answer(value: &Value) -> Option<Self> {
        let field = |name: &str| value[name].as_u64().and_then(|n| u32::try_from(n).ok());
        Some(Self {
            origin: [field("x")?, field("y")?],
            size: [field("width")?, field("height")?],
        })
    }
}

pub struct Destination<G> {
    pub url: String,
    pub page: Option<String>,
    pub profile_edit: Option<Value>,
    pub history: Option<History>,
    pub initiator: String,
    pub post: Option<Box<FormPost>>,
    pub local_file: Option<G>,
    pub prepared_page: Option<Box<PreparedPage>>,
}

#[derive(Deserialize)]
#[serde(tag = "action", rename_all = "camelCase")]
pub enum TabChange {
    Open {
        active: usize,
        #[serde(default)]
        bundled: bool,
    },
    Reopen {
        index: usize,
        active: usize,
    },
    Select {
        active: usize,
    },
    Close {
        index: usize,
        active: usize,
        #[serde(default)]
        retain: usize,
    },
    CloseWindow,
}

pub struct TabIntent<G> {
    pub change: TabChange,
    pub destination: Option<Destination<G>>,
}

fn tab_change(answer: &Value) -> Result<Option<TabChange>> {
    Ok(serde_json::from_value(answer["tabChange"].clone())?)
}

enum Route<G> {
    Console,
    Preference(Value),
    Navigate(Destination<G>),
}

pub struct PageClick {
    pub source_node: u64,
    change: Option<TabChange>,
}

pub enum LinkAction<G> {
    PageClick(PageClick),
    OpenExternal(String),
    Console,
    Preference(Value),
    Navigate(Destination<G>),
    Tab(TabIntent<G>),
}

pub enum NavigationEnd<'a> {
    Loaded(&'a str),
    Failed,
    Stopped,
}

pub struct Browser<G, H> {
    pub history: History,
    pub chrome: Option<Chrome>,
    link_frame: u64,
    viewport: [u32; 2],
    scroll: u64,
    displayed_scroll: u64,
    pub text_scale: Option<u64>,
    find_shell: Value,
    pub theme: Value,
    pub search_provider: String,
    /// Engine-provided marker for the committed document, independent of the
    /// global preference that a later document may choose.
    pub script_marker: String,
    /// The host's profile answer for the committed page: Some(bookmarked) shows the bookmark
    /// star (`WebShell.Shell.bookmarks`); None (no store) shows no star.
    pub bookmarked: Option<bool>,
    /// The saved boring mode (`WebState.Settings.boringMode`, on by default): the engine's
    /// menus follow the platform's common conventions while it is on.
    pub boring_mode: bool,
    /// The chrome settings of the profile (`desktopSettingsRead` `toolbar`, issue 1609): put in
    /// each `shell`. The engine decides what they do (`WebShell.toolbarUnit`). Null: none.
    pub toolbar: Value,
    /// A text control of the page has the focus: the `textEntry` of the last script turn, which
    /// the host sets after each turn. The engine then sends Paste and Select All to the control
    /// (target "control", `WebShell.editTarget`; issue 1578).
    pub page_text_entry: bool,
    press: Option<(i32, i32, u32, u32, Value, bool)>,
    /// The host's facts about the load in flight (`WebShell.Shell.loadProgress`): elapsed time,
    /// the document's bytes done, the subresources started and done. Null: none.
    load_progress: Value,
    pub selection: selection::State,
    tabs: Value,
    active: usize,
    pub closed_tabs: usize,
    navigation: Value,
    pub home: String,
    local_files: HashMap<String, G>,
    source_preview: Option<String>,
    host: PhantomData<H>,
}

impl<G: FileGrant, H: Host> Browser<G, H> {
    pub fn open(page: &mut impl EngineQuery, url: &str, scale: Option<u32>) -> Result<Self> {
        Self::open_as(page, url, scale, false)
    }

    /// `open` for the first page at the start of an app (`app_start`): the engine decides the
    /// focus with the facts `appStart` and `screenKeyboard` (a host whose keyboard is on the
    /// screen; `Host::SCREEN_KEYBOARD`), so the start page of a phone does not raise the keyboard.
    pub fn open_as(page: &mut impl EngineQuery, url: &str, scale: Option<u32>, app_start: bool) -> Result<Self> {
        let empty = json!({"entries":[],"index":0});
        let history = push(page, &empty, url)?;
        let mut browser = Self {
            history,
            chrome: scale.map(|scale| Chrome::new(url, scale)),
            link_frame: 0,
            viewport: [0, 0],
            scroll: 0,
            displayed_scroll: 0,
            text_scale: None,
            find_shell: Value::Null,
            theme: Value::Null,
            search_provider: String::new(),
            script_marker: String::new(),
            bookmarked: None,
            boring_mode: true,
            toolbar: Value::Null,
            page_text_entry: false,
            press: None,
            load_progress: Value::Null,
            selection: selection::State::default(),
            tabs: json!([{}]),
            active: 0,
            closed_tabs: 0,
            navigation: Value::Null,
            home: url.to_owned(),
            local_files: HashMap::new(),
            source_preview: None,
            host: PhantomData,
        };
        if let Some(shell) = browser.shell() {
            let answer = if app_start {
                let mut answer = page.call("", &json!({"op":"shellCommitFocus","url":url,"focused":false,
                    "typed":false,"appStart":true,"screenKeyboard":H::SCREEN_KEYBOARD}), [1, 1])?;
                answer["focus"].take()
            } else {
                commit_focus(page, url, false, false)?
            };
            if answer == "address"
                && let Some(chrome) = &mut browser.chrome
            {
                chrome.focus(page, &shell, url)?;
            }
        }
        Ok(browser)
    }

    pub fn set_tabs(&mut self, tabs: Value, active: usize) {
        self.tabs = tabs;
        self.active = active;
    }

    fn tab_count(&self) -> usize {
        self.tabs.as_array().map_or(0, Vec::len)
    }

    pub fn switch_away(&mut self) {
        self.press = None;
        self.selection.cancel();
        if let Some(chrome) = &mut self.chrome {
            chrome.pressed = None;
        }
    }

    pub fn shell(&self) -> Option<Value> {
        let chrome = self.chrome.as_ref()?;
        let mut data = chrome.field.clone();
        data["focused"] = json!(chrome.focused);
        data["canBack"] = json!(self.history.can_back);
        data["canForward"] = json!(self.history.can_forward);
        data["scale"] = json!(chrome.scale);
        // The control under a finger or button that is down (`:active`, `WebShell.Shell.pressed`):
        // the engine draws it pressed on the next frame (issue 1609).
        if let Some(pressed) = &chrome.pressed {
            data["pressed"] = json!(pressed);
        }
        if !self.theme.is_null() {
            data["theme"] = self.theme.clone();
        }
        data["scroll"] = json!(self.scroll);
        data["tabs"] = self.tabs.clone();
        data["active"] = json!(self.active);
        data["loading"] = self.navigation["loading"].clone();
        data["loadFailed"] = self.navigation["failed"].clone();
        data["nativeConsole"] = json!(H::NATIVE_CONSOLE);
        data["script"] = json!(self.script_marker);
        if let Some(bookmarked) = self.bookmarked {
            data["bookmarks"] = json!(true);
            data["bookmarked"] = json!(bookmarked);
        }
        if self.navigation["loading"] == true && !self.load_progress.is_null() {
            data["loadProgress"] = self.load_progress.clone();
        }
        // The link under a finger that is down (Safari's tap highlight): its box in window pixels.
        if let Some((_, _, _, _, target, _)) = &self.press
            && target.get("box").is_some()
        {
            data["linkPress"] = target["box"].clone();
        }
        if let Some(fields) = self.toolbar.as_object() {
            data.as_object_mut()
                .expect("shell fields")
                .extend(fields.clone());
        }
        if let Some(fields) = self.find_shell.as_object() {
            data.as_object_mut()
                .expect("shell fields")
                .extend(fields.clone());
        }
        Some(data)
    }

    /// The host's facts about the load in flight, for the engine's progress bar.
    pub fn set_load_progress(&mut self, facts: Value) {
        self.load_progress = facts;
    }

    /// A finger or button is down on a link (`linkPress` of the shell).
    pub fn link_pressed(&self) -> bool {
        self.press.as_ref().is_some_and(|press| press.4.get("box").is_some())
    }

    pub fn set_find_shell(&mut self, fields: &Value) {
        self.find_shell = fields.clone();
    }

    pub fn focus_find(&mut self, url: &str) {
        let display = self.navigation["display"].as_str().unwrap_or(url);
        if let Some(chrome) = &mut self.chrome {
            chrome.reset(display);
        }
    }

    pub fn begin_navigation(
        &mut self,
        page: &mut impl EngineQuery,
        committed: &str,
        target: &str,
    ) -> Result<u64> {
        self.begin_navigation_with(page, committed, target, false)?
            .ok_or_else(|| "the engine could not start the navigation".into())
    }

    /// `begin_navigation`, but the engine may answer that `target` is the address that is
    /// loading already in this tab (`WebShell.pendingNavigationAnswer`, `duplicate`): then None,
    /// and the load in flight goes on (issue 1473).
    pub fn begin_navigation_once(
        &mut self,
        page: &mut impl EngineQuery,
        committed: &str,
        target: &str,
    ) -> Result<Option<u64>> {
        self.begin_navigation_with(page, committed, target, true)
    }

    fn begin_navigation_with(
        &mut self,
        page: &mut impl EngineQuery,
        committed: &str,
        target: &str,
        once: bool,
    ) -> Result<Option<u64>> {
        let mut reply = self.navigation_reply(page, "start", 0, committed, target, once)?;
        if once && reply["duplicate"] == true {
            return Ok(None);
        }
        if let Some(fields) = reply.as_object_mut() {
            fields.remove("duplicate");
        }
        if reply["applied"] != true {
            return Err("the engine could not start the navigation".into());
        }
        let serial = reply["serial"]
            .as_u64()
            .ok_or("missing navigation generation")?;
        if let Some(chrome) = &mut self.chrome {
            chrome.reset(reply["display"].as_str().ok_or("missing pending address")?);
        }
        self.navigation = reply;
        self.load_progress = Value::Null;
        Ok(Some(serial))
    }

    pub fn finish_navigation(
        &mut self,
        page: &mut impl EngineQuery,
        serial: u64,
        committed: &str,
        end: NavigationEnd<'_>,
    ) -> Result<bool> {
        let (action, target) = match end {
            NavigationEnd::Loaded(url) => ("done", url),
            NavigationEnd::Failed => ("failed", ""),
            NavigationEnd::Stopped => ("stop", ""),
        };
        let reply = self.navigation_reply(page, action, serial, committed, target, false)?;
        if reply["applied"] != true {
            return Ok(false);
        }
        if action != "done"
            && reply["resetField"] == true
            && let Some(chrome) = &mut self.chrome
        {
            chrome.reset(
                reply["display"]
                    .as_str()
                    .ok_or("missing committed address")?,
            );
        }
        self.navigation = reply;
        Ok(true)
    }

    fn navigation_reply(
        &self,
        page: &mut impl EngineQuery,
        action: &str,
        serial: u64,
        committed: &str,
        target: &str,
        once: bool,
    ) -> Result<Value> {
        page.call(
            "",
            &json!({
                "op":"shellPendingNavigation", "action":action, "serial":serial,
                "url":target, "state":self.navigation, "committed":committed, "ignoreDuplicate":once,
                "typed":self.chrome.as_ref().is_some_and(|chrome| chrome.typed)
            }),
            [1, 1],
        )
    }

    pub fn page_size(&self, page: &mut impl EngineQuery, size: [u32; 2]) -> Result<[u32; 2]> {
        Ok(self.page_viewport(page, size)?.size)
    }

    /// Where the page's viewport is in a window of `size` (`shellInfo` `pageViewport`: the
    /// engine decides it, below the chrome). With no chrome, the whole window.
    pub fn page_viewport(&self, page: &mut impl EngineQuery, size: [u32; 2]) -> Result<PageViewport> {
        let Some(shell) = self.shell() else {
            return Ok(PageViewport { origin: [0, 0], size });
        };
        let answer = page.call(
            "",
            &json!({"op":"shellInfo","shell":shell,"width":size[0],"height":size[1]}),
            [1, 1],
        )?;
        PageViewport::of_answer(&answer["pageViewport"]).ok_or_else(|| "missing pageViewport".into())
    }

    pub fn link_frame(&self) -> u64 {
        self.link_frame
    }

    pub fn shown(&mut self, link_frame: u64, size: [u32; 2]) {
        self.link_frame = link_frame;
        self.viewport = size;
        self.displayed_scroll = self.scroll;
    }

    /// Tab or Shift-Tab went past the page's last or first focusable area (the turn's
    /// `keyDefault` of a Tab, from `PageEvents.sequentialFocusFrom`; issue 1578): the address
    /// bar takes the focus, with its text selected, as in Firefox. Answers whether it did.
    pub fn focus_address(&mut self, page: &mut impl EngineQuery, url: &str) -> Result<bool> {
        let Some(shell) = self.shell() else {
            return Ok(false);
        };
        let display = self.navigation["display"].as_str().unwrap_or(url).to_owned();
        let Some(chrome) = self.chrome.as_mut() else {
            return Ok(false);
        };
        chrome.focus(page, &shell, &display)?;
        Ok(true)
    }

    pub fn address_focused(&self) -> bool {
        self.chrome.as_ref().is_some_and(|chrome| chrome.focused)
    }

    /// The edit state of the address field (`address`, `cursor`, `anchor`, ... of
    /// `Shell.editJson`, with `focused`), for a host whose text input system keeps a copy of the
    /// field (UIKit UITextInput, issue 1473). None with no chrome.
    pub fn address_field(&self) -> Option<Value> {
        let chrome = self.chrome.as_ref()?;
        let mut field = chrome.field.clone();
        field["focused"] = json!(chrome.focused);
        Some(field)
    }

    /// The host's text input system sets the selection of the focused field (`anchor`,
    /// `cursor`, in Unicode scalar values), or with `text` replaces that range. The engine
    /// decides the new state (`shellSelect`). Answers false, with no engine call, when the
    /// field does not have the focus.
    pub fn address_select(
        &mut self,
        page: &mut impl EngineQuery,
        anchor: u64,
        cursor: u64,
        text: Option<&str>,
    ) -> Result<bool> {
        let Some(shell) = self.shell() else {
            return Ok(false);
        };
        let Some(chrome) = self.chrome.as_mut().filter(|chrome| chrome.focused) else {
            return Ok(false);
        };
        let mut request =
            json!({"op":"shellSelect","shell":shell,"anchor":anchor,"cursor":cursor});
        if let Some(text) = text {
            request["text"] = json!(text);
            chrome.typed = true;
        }
        chrome.field = page.call("", &request, [1, 1])?;
        Ok(true)
    }

    pub fn rendered_scroll(&mut self, position: Option<u64>) {
        if let Some(position) = position {
            self.scroll = position;
        }
    }

    pub fn displayed_shell(&self) -> Option<Value> {
        let mut shell = self.shell()?;
        shell["scroll"] = json!(self.displayed_scroll);
        Some(shell)
    }

    pub fn pointer_at(&self, page: &mut impl EngineQuery, point: [i32; 2]) -> Result<i32> {
        let mut request = json!({"op":"nativeCursor","frame":self.link_frame,"width":self.viewport[0],
                "x":point[0],"y":point[1]});
        if let Some(shell) = self.displayed_shell() {
            request["shell"] = shell;
        }
        let reply = page.call("", &request, [1, 1])?;
        Ok(i32::try_from(
            reply["cursor"].as_i64().ok_or("missing native cursor")?,
        )?)
    }

    pub fn prepare_archive(&mut self, url: &str) -> u64 {
        let scroll = self.displayed_scroll;
        self.navigation = Value::Null;
        self.tabs = Value::Null;
        self.find_shell = Value::Null;
        self.reset_page_view();
        if let Some(chrome) = &mut self.chrome {
            chrome.reset(url);
        }
        scroll
    }

    fn reset_page_view(&mut self) {
        self.link_frame = 0;
        self.scroll = 0;
        self.displayed_scroll = 0;
        self.press = None;
        self.selection = selection::State::default();
    }

    pub fn selected_file(
        &self,
        page: &mut impl EngineQuery,
        from: &str,
        selection: G,
    ) -> Result<Destination<G>> {
        // Only the OS picker passes files:true. Page routes and address
        // edits leave it false; even an exact previously opened URL needs
        // a new pick or the browser's own history command.
        let answer = page.call(
            "",
            &json!({"op":"shellRoute","files":true,"address":selection.url(),
                "base":selection.url(),"document":from}),
            [1, 1],
        )?;
        let mut destination = route_destination(&answer)
            .filter(|destination| destination.url == selection.url() && destination.page.is_none())
            .ok_or("Lean did not admit the selected file")?;
        destination.local_file = Some(selection);
        Ok(destination)
    }

    pub fn history_file(&self, destination: &Destination<G>) -> Option<G> {
        destination.history.as_ref()?;
        self.local_files.get(&destination.url).cloned()
    }

    pub fn view_source(
        &self,
        page: &mut impl EngineQuery,
        url: &str,
        html: &str,
    ) -> Result<Option<TabIntent<G>>> {
        let mut answer = page.call(
            html,
            &json!({"op":"nativeSourceView","url":url,"active":self.active,"tabs":self.tab_count()}),
            [1, 1],
        )?;
        let Some(change) = tab_change(&answer)? else {
            return Ok(None);
        };
        let Value::String(source) = answer["source"].take() else {
            return Err("missing Lean source document".into());
        };
        let destination = Destination {
            url: answer["url"]
                .as_str()
                .ok_or("missing Lean source view URL")?
                .to_owned(),
            page: Some(
                answer["page"]
                    .as_str()
                    .ok_or("missing Lean source page kind")?
                    .to_owned(),
            ),
            profile_edit: None,
            history: None,
            initiator: String::new(),
            post: None,
            local_file: None,
            prepared_page: Some(Box::new(PreparedPage::Source(source))),
        };
        Ok(Some(TabIntent {
            change,
            destination: Some(destination),
        }))
    }

    pub fn source_history(&self, destination: &Destination<G>) -> Option<String> {
        if destination.history.is_some() && destination.page.as_deref() == Some("source") {
            self.source_preview.clone()
        } else {
            None
        }
    }

    pub fn committed(
        &mut self,
        page: &mut impl EngineQuery,
        url: &str,
        destination: Destination<G>,
    ) -> Result<()> {
        self.history = match destination.history {
            Some(history) => history,
            None => push(page, &self.history.history, url)?,
        };
        if let Some(file) = destination.local_file {
            self.local_files.insert(url.to_owned(), file);
        }
        if !self.local_files.is_empty() {
            let entries = self.history.history["entries"].as_array();
            self.local_files.retain(|url, _| {
                entries.is_some_and(|list| list.iter().any(|entry| entry.as_str() == Some(url)))
            });
        }
        if let Some(prepared) = destination.prepared_page
            && let PreparedPage::Source(source) = *prepared
        {
            self.source_preview = Some(source);
        }
        if let Some(chrome) = &mut self.chrome {
            let focus = commit_focus(page, url, chrome.focused, chrome.typed)?;
            if focus == "page" {
                chrome.reset(url);
            } else if !chrome.focused || !chrome.typed {
                chrome.reset(url);
                chrome.focus(page, &chrome.field.clone(), url)?;
            }
        }
        self.reset_page_view();
        Ok(())
    }

    pub fn popup_menu(
        &self,
        page: &mut impl EngineQuery,
        document: &str,
        base: &str,
        event: &Event,
    ) -> Result<Menu> {
        let Some(shell) = self.displayed_shell().filter(|_| self.link_frame != 0) else {
            return Ok(Menu::default());
        };
        if event.a < 0 || event.b < 0 {
            return Ok(Menu::default());
        }
        let target = page.native_link_hit(self.link_frame, event.a, event.b)?;
        let platform = H::PLATFORM;
        // Type 13 is the bridge's secondary-button event, including on AppKit.
        let button = if event.kind == 13 {
            1
        } else {
            (event.flags >> 16) & 3
        };
        let reply = page.call(
            "",
            &json!({"op":"shellNativeMenu","shell":shell,"platform":platform,"button":button,
                "modifiers":event.flags & 15,"width":self.viewport[0],"height":self.viewport[1],
                "x":event.a,"y":event.b,"document":document,"base":base,"link":target["href"],
                "selection":self.selection.selected.is_some(),"tabs":self.tab_count(),"active":self.active,
                "boringMode":self.boring_mode,"textEntry":self.page_text_entry}),
            [1, 1],
        )?;
        Ok(Menu::from_reply(reply)?)
    }

    pub fn popup_tab(change: TabChange, answer: &Value, from: &str) -> Result<TabIntent<G>> {
        popup_tab(change, answer, from)
    }

    /// A long press at (`x`, `y`) window pixels on a touch screen: Lean opens its touch menu for
    /// the link under the press (`shellPopup`, `WebShell.openPopup`), drawn over the page; the
    /// taps that follow go to it through `address_input`. Answers the link under the press (null:
    /// none) and whether the menu opened.
    pub fn open_link_popup(&mut self, page: &mut impl EngineQuery, x: i32, y: i32) -> Result<(Value, bool)> {
        self.open_popup(page, x, y, false)
    }

    /// `open_link_popup` with the fact that a text control of the page has the focus
    /// (`text_entry`: the last script turn had `textEntry`): with no link under the press the
    /// engine may open that control's edit menu, Select All and Paste (issue 1518).
    pub fn open_popup(&mut self, page: &mut impl EngineQuery, x: i32, y: i32, text_entry: bool) -> Result<(Value, bool)> {
        let Some(shell) = self.shell().filter(|_| self.link_frame != 0 && x >= 0 && y >= 0) else {
            return Ok((Value::Null, false));
        };
        let href = page.native_link_hit(self.link_frame, x, y)?["href"].clone();
        let mut reply = page.call(
            "",
            &json!({"op":"shellPopup","action":"open","shell":shell,"width":self.viewport[0],
                "height":self.viewport[1],"x":x,"y":y,"link":href,"boringMode":self.boring_mode,
                "textEntry":text_entry}),
            [1, 1],
        )?;
        let opened = reply["handled"] == true;
        if opened && let Some(chrome) = &mut self.chrome {
            if let Some(fields) = reply.as_object_mut() {
                fields.remove("handled");
            }
            chrome.field = reply;
            chrome.pressed = None;
        }
        Ok((href, opened))
    }

    pub fn selection_input(&mut self, page: &mut impl EngineQuery, event: &Event) -> Result<bool> {
        if self.link_frame == 0 || (event.kind != 2 && !self.selection.dragging()) {
            return Ok(false);
        }
        let Some(chrome) = &self.chrome else {
            return Ok(false);
        };
        self.selection.pointer(
            page,
            event,
            self.displayed_scroll,
            self.viewport[0],
            chrome.scale,
        )
    }

    pub fn input(
        &mut self,
        page: &mut impl EngineQuery,
        url: &str,
        base_url: &str,
        event: &Event,
        scripted: bool,
        outside_confirmation: Option<(&str, bool)>,
    ) -> Result<Option<LinkAction<G>>> {
        if let Some(code) = command_for::<H>(page, event)? {
            return Ok(history_destination(self.command(page, code)?)?.map(LinkAction::Navigate));
        }
        if event.kind == 14 {
            self.press = None;
        }
        if self.link_frame == 0 {
            return Ok(None);
        }
        let button = (event.flags >> 16) & 3;
        if event.kind == 2 {
            let target = page.native_link_hit(self.link_frame, event.a, event.b)?;
            self.press = target["href"].is_string().then_some((
                event.a,
                event.b,
                button,
                (event.flags >> 8) & 255,
                target,
                scripted,
            ));
            return Ok(None);
        }
        if event.kind != 4 {
            return Ok(None);
        }
        let Some((x, y, pressed_button, clicks, pressed, pressed_scripted)) = self.press.take()
        else {
            return Ok(None);
        };
        let click = page.call(
            "",
            &json!({
                "op":"pointerUp","selection":[x,y,event.a,event.b],"clicks":clicks.max((event.flags >> 8) & 255)
            }),
            [1, 1],
        )?;
        if pressed_button != button || click["action"] != "click" {
            return Ok(None);
        }
        // Only a session that owned the press can supply its activation target.
        // A key may have started a lazy session between a native link down/up;
        // that new session never received the down, so retain the native route.
        let scripted_primary = pressed_scripted && scripted && button == 0;
        if !scripted_primary
            && pressed != page.native_link_hit(self.link_frame, event.a, event.b)?
        {
            return Ok(None);
        }
        let platform = H::PLATFORM;
        let gesture = page.call(
            "",
            &json!({
                "op":"linkGesture","tabChanges":true,"platform":platform,"button":button,"modifiers":event.flags & 15,
                "active":self.active,"tabs":if self.chrome.is_some() { self.tab_count() } else { 0 }
            }),
            [1, 1],
        )?;
        let tab = tab_change(&gesture)?;
        if gesture["gesture"] != "follow" && tab.is_none() {
            return Ok(None);
        }
        if scripted_primary {
            return Ok(pressed["sourceNode"].as_u64().map(|source_node| {
                LinkAction::PageClick(PageClick {
                    source_node,
                    change: tab,
                })
            }));
        }
        if let Some((committed, ready)) = outside_confirmation
            && !pressed_scripted
            && button == 0
            && tab.is_none()
            && gesture["gesture"] == "follow"
        {
            let answer = page.call(
                "",
                &json!({"op":"desktopOutsideOpen", "committed":committed,
                    "href":pressed["href"], "activated":ready}),
                [1, 1],
            )?;
            return Ok(answer["open"]
                .as_str()
                .map(|url| LinkAction::OpenExternal(url.to_owned())));
        }
        self.follow_link(page, url, base_url, &pressed["href"], tab)
    }

    pub fn follow_page_click(
        &self,
        page: &mut impl EngineQuery,
        url: &str,
        base_url: &str,
        click: PageClick,
        href: &str,
    ) -> Result<Option<LinkAction<G>>> {
        self.follow_link(page, url, base_url, &json!(href), click.change)
    }

    fn follow_link(
        &self,
        page: &mut impl EngineQuery,
        url: &str,
        base_url: &str,
        href: &Value,
        tab: Option<TabChange>,
    ) -> Result<Option<LinkAction<G>>> {
        let mut destination =
            match route::<G, H>(page, url, base_url, "href", href, &self.home, "")? {
                Some(Route::Navigate(destination)) => destination,
                Some(Route::Preference(effect)) if tab.is_none() => {
                    return Ok(Some(LinkAction::Preference(effect)));
                }
                Some(Route::Console) if tab.is_none() => return Ok(Some(LinkAction::Console)),
                _ => return Ok(None),
            };
        destination.initiator = url.to_owned();
        Ok(Some(match tab {
            Some(change) => LinkAction::Tab(TabIntent {
                change,
                destination: Some(destination),
            }),
            None => LinkAction::Navigate(destination),
        }))
    }

    pub fn form_input(
        &self,
        page: &mut impl EngineQuery,
        url: &str,
        base: &str,
        nav: Value,
        activated: bool,
    ) -> Result<Option<LinkAction<G>>> {
        let mut answer = page.call(
            "",
            &json!({"op":"shellRoute","document":url,"base":base,"form":nav,
                "activated":activated,"active":self.active,"storageRootForm":H::STORAGE_ROOT_FORM,
                "tabs":if self.chrome.is_some() {self.tab_count()} else {0}}),
            [1, 1],
        )?;
        if answer["route"] == "command" && answer["preference"].is_object() {
            return Ok(Some(LinkAction::Preference(answer["preference"].take())));
        }
        let Some(mut destination) = route_destination(&answer) else {
            return Ok(None);
        };
        destination.initiator = url.to_owned();
        destination.post = answer
            .get_mut("post")
            .map(|post| serde_json::from_value(post.take()))
            .transpose()?;
        Ok(Some(match tab_change(&answer)? {
            Some(change) => LinkAction::Tab(TabIntent {
                change,
                destination: Some(destination),
            }),
            None => LinkAction::Navigate(destination),
        }))
    }

    pub fn command(&self, page: &mut impl EngineQuery, code: u64) -> Result<Value> {
        let scale = self.chrome.as_ref().map_or(1, |chrome| chrome.scale);
        let zoom_unit = u64::from(scale) * 100;
        page.call(
            "",
            &json!({
                "op":"command","tabChanges":true,"command":code,"history":self.history.history,
                "textScalePercent":self.text_scale.unwrap_or(zoom_unit),"zoomUnit":zoom_unit,
                "focused":self.address_focused(),"pageTextEntry":self.page_text_entry,"active":self.active,"tabs":self.tab_count(),
                "closedTabs":self.closed_tabs
            }),
            [1, 1],
        )
    }

    /// The clipboard's text for a paste that the engine asked for (`ChromeOutcome::paste`):
    /// `mode` "paste" puts it in the focused field, cleaned by the engine; "pasteGo" puts it in
    /// the field and goes to it, as Return does (`WebShell.Shell.edit`).
    pub fn paste(
        &mut self,
        page: &mut impl EngineQuery,
        url: &str,
        base: &str,
        mode: &str,
        text: &str,
    ) -> Result<ChromeOutcome<G>> {
        let display = self.navigation["display"].as_str().unwrap_or(url).to_owned();
        let mut outcome = ChromeOutcome {
            consumed: true,
            ..ChromeOutcome::default()
        };
        let Some(shell) = self.shell() else {
            return Ok(outcome);
        };
        let chrome = self.chrome.as_mut().expect("a shell has chrome");
        if mode == "paste" && !chrome.focused {
            chrome.focus(page, &shell, &display)?;
        }
        paste_into::<G, H>(
            page, chrome, url, base, mode, text, &self.home, &self.search_provider, &display, &mut outcome,
        )?;
        Ok(outcome)
    }

    pub fn address_input(
        &mut self,
        page: &mut impl EngineQuery,
        url: &str,
        base: &str,
        event: &Event,
        clipboard: &impl Clipboard,
    ) -> Result<Option<ChromeOutcome<G>>> {
        if !matches!(event.kind, 2 | 4 | 5 | 9 | 10 | 14 | 16) {
            return Ok(None);
        }
        let Some(shell) = self.shell() else {
            return Ok(None);
        };
        let display = self.navigation["display"].as_str().unwrap_or(url);
        let command = command_for::<H>(page, event)?
            .map(|code| self.command(page, code).map(|answer| (code, answer)))
            .transpose()?;
        let chrome = self.chrome.as_mut().expect("a shell has chrome");
        let mut outcome = ChromeOutcome {
            consumed: true,
            ..ChromeOutcome::default()
        };
        if let Some((code, command)) = command
            && !(chrome.focused && command.get("scrollTo").is_some())
        {
            if let Some(change) = tab_change(&command)? {
                outcome.tab = Some(TabIntent {
                    change,
                    destination: None,
                });
                return Ok(Some(outcome));
            }
            match command["action"].as_str() {
                Some("focusAddress") => {
                    chrome.focus(page, &shell, display)?;
                    outcome.address_focused = true;
                    outcome.redraw = true;
                }
                Some("console") => outcome.console = Some("toggle"),
                Some("openFile") => outcome.open_file = true,
                Some("savePage") => outcome.save_page = true,
                Some("viewSource") => outcome.view_source = true,
                Some("settings") => {
                    if let Some(Route::Navigate(destination)) = route::<G, H>(
                        page,
                        url,
                        base,
                        "address",
                        &json!(":settings"),
                        &self.home,
                        "",
                    )? {
                        outcome.destination = Some(destination);
                    }
                }
                Some("stop") if self.navigation["loading"] == true => {
                    outcome.stop = true;
                }
                Some("zoomIn" | "zoomOut" | "zoomReset") => {
                    outcome.text_scale = command["textScalePercent"].as_u64();
                }
                _ if command.get("scrollTo").is_some() => outcome.scroll_command = Some(code),
                Some("find") => outcome.find = Some("open"),
                Some("findNext") => outcome.find = Some("next"),
                Some("findPrevious") => outcome.find = Some("previous"),
                Some("back" | "forward" | "reload") => {
                    outcome.destination = history_destination(command)?;
                }
                Some("selectAll") if command["target"] == "page" => {
                    outcome.page_edit = Some(selection::Edit::SelectAll);
                }
                Some("copy") if command["target"] == "page" => {
                    outcome.page_edit = Some(selection::Edit::Copy);
                }
                // Paste and Select All for the page's focused text control (issue 1578): the
                // host types the clipboard's text into it, or sends Select All to it.
                Some("paste") if command["target"] == "control" => {
                    outcome.page_text_edit = Some("paste");
                }
                Some("selectAll") if command["target"] == "control" => {
                    outcome.page_text_edit = Some("selectAll");
                }
                Some(action) if command["target"] == "address" => {
                    if !chrome.focused {
                        chrome.focus(page, &shell, display)?;
                    }
                    outcome.address_focused = true;
                    if action == "paste" && clipboard.defers_read() {
                        outcome.paste = Some("paste");
                        return Ok(Some(outcome));
                    }
                    let text = if action == "paste" {
                        clipboard.read()
                    } else {
                        String::new()
                    };
                    let reply = edit(page, &chrome.field, action, &text)?;
                    if let Some(text) = reply["clipboard"].as_str() {
                        clipboard.write(text);
                    }
                    chrome.field = reply;
                    chrome.typed = true;
                    outcome.redraw = true;
                }
                _ => return Ok(None),
            }
            return Ok(Some(outcome));
        }
        if event.kind == 14 && chrome.pressed.take().is_some() {
            // A cancelled touch: the pressed control is drawn up again.
            outcome.redraw = true;
            return Ok(Some(outcome));
        }
        if matches!(event.kind, 2 | 4) && event.a >= 0 && event.b >= 0 {
            let hit = page.call(
                "",
                &json!({"op":"shellHit","tabChanges":true,"shell":shell,"width":self.viewport[0],"home":self.home,
                    "platform":H::PLATFORM,"x":event.a,"y":event.b,"document":url,"base":base}),
                [1, 1],
            )?;
            let control = hit["control"].as_str();
            if event.kind == 2 && control == Some("address") && chrome.focused {
                // A press in the focused field places the caret (issue 1473); the first
                // press (not focused) still focuses and selects all, on release. The click
                // count (bits 8 to 15: UIKit's tap count, a mouse's click count) goes to the
                // engine: 2 selects a word, 3 selects all (`WebShell.Shell.placeClicks`).
                let clicks = ((event.flags >> 8) & 255).max(1);
                chrome.field = page.call(
                    "",
                    &json!({"op":"shellPlace","shell":shell,"width":self.viewport[0],"x":event.a,
                        "extend":false,"clicks":clicks,"touch":H::PLATFORM == "ios",
                        "boringMode":self.boring_mode}),
                    [1, 1],
                )?;
                chrome.pressed = None;
                chrome.typed = true;
                outcome.address_focused = true;
                outcome.redraw = true;
                return Ok(Some(outcome));
            }
            if event.kind == 2 {
                chrome.pressed = control
                    .filter(|_| (event.flags >> 16) & 3 == 0)
                    .map(str::to_owned);
                // Press feedback on the next frame (issue 1609): the shell now carries `pressed`.
                outcome.redraw |= chrome.pressed.is_some();
                if chrome.pressed.is_some() {
                    outcome.haptic = hit["haptic"].as_str().map(str::to_owned);
                }
            } else {
                let pressed = chrome.pressed.take();
                outcome.redraw |= pressed.is_some();
                if pressed.is_some() && pressed.as_deref() == control {
                    match control {
                        // The touch menu (issue 1473): a row does its item for the menu's link;
                        // a tap outside the menu closes it. Lean decides both (`shellHit`).
                        Some(name) if name == "popupOutside" || hit.get("popupAction").is_some() => {
                            chrome.field = popup_close(page, &chrome.field)?;
                            outcome.redraw = true;
                            let action = &hit["popupAction"];
                            match (action["action"].as_str(), action["edit"].as_str()) {
                                // The address field's edit menu (issue 1473): Cut, Copy, Select All.
                                (Some("edit"), Some(name)) => {
                                    let reply = edit(page, &chrome.field, name, "")?;
                                    if let Some(text) = reply["clipboard"].as_str() {
                                        clipboard.write(text);
                                    }
                                    chrome.field = reply;
                                    chrome.typed = true;
                                }
                                // A row of the page control's edit menu (issue 1518): the host
                                // does it on the page's focused control.
                                (Some("pageEdit"), Some(name)) => {
                                    outcome.page_text_edit = match name {
                                        "paste" => Some("paste"),
                                        "selectAll" => Some("selectAll"),
                                        _ => None,
                                    };
                                }
                                // Paste, Paste and Go: the clipboard's text, now or from the host.
                                (Some("paste"), Some(name)) => {
                                    let name = if name == "pasteGo" { "pasteGo" } else { "paste" };
                                    if clipboard.defers_read() {
                                        outcome.paste = Some(name);
                                    } else {
                                        let text = clipboard.read();
                                        paste_into::<G, H>(
                                            page, chrome, url, base, name, &text, &self.home,
                                            &self.search_provider, display, &mut outcome,
                                        )?;
                                    }
                                }
                                _ => popup_item(action, url, &mut outcome)?,
                            }
                        }
                        Some("reload") if hit["navigationAction"] == "stop" => {
                            outcome.stop = true;
                        }
                        Some("address") => {
                            chrome.focus(page, &shell, display)?;
                            outcome.address_focused = true;
                            outcome.redraw = true;
                        }
                        Some("find") => outcome.find = Some("open"),
                        Some("bookmark") => {
                            outcome.bookmark = hit["bookmarkAction"].as_str().map(str::to_owned);
                        }
                        // On a touch screen the tabs control opens the engine's list of tabs, a
                        // touch menu drawn over the page (`shellPopup` `tabs`; issue 1473).
                        Some("tabs") if hit["tabList"] == true => {
                            let mut reply = page.call(
                                "",
                                &json!({"op":"shellPopup","action":"tabs","shell":shell,
                                    "width":self.viewport[0],"height":self.viewport[1],
                                    "boringMode":self.boring_mode}),
                                [1, 1],
                            )?;
                            if let Some(fields) = reply.as_object_mut() {
                                fields.remove("handled");
                            }
                            chrome.field = reply;
                            outcome.redraw = true;
                        }
                        _ if console_route(&hit["destination"]) => {
                            outcome.console = Some("toggle");
                        }
                        Some("source") => outcome.view_source = true,
                        _ if hit.get("destination").is_some() => {
                            outcome.destination = route_destination(&hit["destination"]);
                        }
                        Some(name @ ("back" | "forward" | "reload")) => {
                            // Names are from shellHit. The existing native command ABI assigns
                            // these three history commands the corresponding menu event codes.
                            let code = match name {
                                "back" => 6,
                                "forward" => 7,
                                _ => 8,
                            };
                            outcome.destination = history_destination(self.command(page, code)?)?;
                            return Ok(Some(outcome));
                        }
                        _ => {
                            if let Some(change) = tab_change(&hit)? {
                                outcome.tab = Some(TabIntent {
                                    change,
                                    destination: None,
                                });
                            }
                        }
                    }
                }
                if pressed.is_some() {
                    return Ok(Some(outcome));
                }
            }
            if control.is_some() {
                return Ok(Some(outcome));
            }
            if chrome.focused && event.kind == 2 {
                chrome.reset(display);
                outcome.consumed = false;
                outcome.redraw = true;
                return Ok(Some(outcome));
            }
            return Ok(None);
        }
        // Escape closes the touch menu (`shellPopup`), as a tap outside it does.
        if chrome.field["popup"] == true && H::field_key(event).is_some_and(|(key, _)| key == 53) {
            chrome.field = popup_close(page, &chrome.field)?;
            outcome.redraw = true;
            return Ok(Some(outcome));
        }
        if !chrome.focused {
            return Ok(None);
        }
        if event.kind == 9 {
            if let Some(text) = u32::try_from(event.a).ok().and_then(char::from_u32) {
                chrome.typed = true;
                chrome.field = page.call(
                    "",
                    &json!({"op":"shellText","shell":shell,"text":text}),
                    [1, 1],
                )?;
            }
        } else if let Some((key, modifiers)) = H::field_key(event) {
            match key {
                36 => match route::<G, H>(
                    page,
                    url,
                    base,
                    "address",
                    &chrome.field["address"],
                    &self.home,
                    &self.search_provider,
                )? {
                    Some(Route::Navigate(destination)) => outcome.destination = Some(destination),
                    Some(Route::Preference(effect)) => {
                        chrome.reset(display);
                        outcome.preference = Some(effect);
                    }
                    Some(Route::Console) => {
                        chrome.reset(display);
                        outcome.console = Some("open");
                    }
                    None => {}
                },
                53 => chrome.reset(display),
                _ => {
                    let reply = page.call(
                        "",
                        &json!({"op":"shellKey","shell":shell,"key":key,"modifiers":modifiers}),
                        [1, 1],
                    )?;
                    // Tab leaves the bar for the page (`WebShell.tabFromAddress`, issue 1578).
                    if let Some(direction) = reply["focusPage"].as_str() {
                        chrome.reset(display);
                        outcome.focus_page = Some(direction == "backward");
                    } else {
                        chrome.typed = true;
                        chrome.field = reply;
                    }
                }
            }
        } else {
            return Ok(None);
        }
        outcome.redraw = true;
        Ok(Some(outcome))
    }
}

pub struct ChromeOutcome<G> {
    pub preference: Option<Value>,
    pub scroll_command: Option<u64>,
    pub text_scale: Option<u64>,
    pub open_file: bool,
    pub save_page: bool,
    pub view_source: bool,
    pub page_edit: Option<selection::Edit>,
    pub find: Option<&'static str>,
    pub address_focused: bool,
    pub console: Option<&'static str>,
    pub tab: Option<TabIntent<G>>,
    pub destination: Option<Destination<G>>,
    pub consumed: bool,
    pub stop: bool,
    pub redraw: bool,
    /// A press on the bookmark star: the engine's profile action, "bookmark" or "unbookmark"
    /// (`shellHit` `bookmarkAction`; issue 1473).
    pub bookmark: Option<String>,
    /// Text that a row of the touch menu copies: the host puts it on its pasteboard.
    pub copy: Option<String>,
    /// An address that a row of the touch menu shares: the host shows its share sheet.
    pub share: Option<String>,
    /// The engine asks for the clipboard's text (a deferred clipboard, `Clipboard::defers_read`):
    /// "paste" (into the focused field) or "pasteGo" (Paste and Go). The host reads it and calls
    /// `Browser::paste` with the same name.
    pub paste: Option<&'static str>,
    /// A row of the edit menu of the page's focused text control (issue 1518): "paste" (the host
    /// reads its pasteboard and types the text into the control) or "selectAll".
    pub page_text_edit: Option<&'static str>,
    /// Tab left the address bar (issue 1578): the host asks the page to focus its first
    /// focusable area (`false`) or its last (`true`, Shift-Tab): script action `sequentialFocus`.
    pub focus_page: Option<bool>,
    /// The engine asks for a haptic on this press (`shellHit` `haptic`, issue 1609): the host
    /// plays it with the OS (UIImpactFeedbackGenerator, HapticFeedbackConstants). The engine
    /// asks only when the setting "Haptics: on" is in the shell.
    pub haptic: Option<String>,
}

impl<G> Default for ChromeOutcome<G> {
    fn default() -> Self {
        Self {
            preference: None,
            scroll_command: None,
            text_scale: None,
            open_file: false,
            save_page: false,
            view_source: false,
            page_edit: None,
            find: None,
            address_focused: false,
            console: None,
            tab: None,
            destination: None,
            consumed: false,
            stop: false,
            redraw: false,
            bookmark: None,
            copy: None,
            share: None,
            paste: None,
            page_text_edit: None,
            focus_page: None,
            haptic: None,
        }
    }
}

pub trait Clipboard {
    fn read(&self) -> String;
    fn write(&self, text: &str);
    /// The host reads its clipboard only after the engine asks for a paste, and gives the text
    /// back with `Browser::paste` (iOS: each read of `UIPasteboard` shows a paste notice).
    /// Then `read` is not called, and the outcome carries `paste`.
    fn defers_read(&self) -> bool {
        false
    }
}

pub struct Chrome {
    field: Value,
    focused: bool,
    typed: bool,
    scale: u32,
    pressed: Option<String>,
}

impl Chrome {
    fn new(url: &str, scale: u32) -> Self {
        Self {
            field: json!({"address":url}),
            focused: false,
            typed: false,
            scale,
            pressed: None,
        }
    }

    fn reset(&mut self, url: &str) {
        self.field = json!({"address":url});
        self.focused = false;
        self.typed = false;
        self.pressed = None;
    }

    pub fn set_scale(&mut self, scale: u32) {
        self.scale = scale;
    }

    /// The device scale of the chrome (backing pixels for one logical pixel).
    pub fn scale(&self) -> u32 {
        self.scale
    }

    fn focus(&mut self, page: &mut impl EngineQuery, shell: &Value, url: &str) -> Result<()> {
        self.field = edit(page, shell, "focus", url)?;
        self.focused = true;
        Ok(())
    }
}

fn commit_focus(
    page: &mut impl EngineQuery,
    url: &str,
    focused: bool,
    typed: bool,
) -> Result<Value> {
    let mut answer = page.call(
        "",
        &json!({"op":"shellCommitFocus","url":url,"focused":focused,"typed":typed}),
        [1, 1],
    )?;
    Ok(answer["focus"].take())
}

/// The edit state with the touch menu closed (`shellPopup` `close`).
fn popup_close(page: &mut impl EngineQuery, field: &Value) -> Result<Value> {
    let mut reply = page.call("", &json!({"op":"shellPopup","action":"close","shell":field}), [1, 1])?;
    if let Some(fields) = reply.as_object_mut() {
        fields.remove("handled");
    }
    Ok(reply)
}

/// The effect of a row of the touch menu (`shellHit` `popupAction`): open the link here or in a
/// new tab (the engine's destination and tab change), a row of the list of tabs (its tab change),
/// or text for the host to copy or share.
fn popup_item<G>(action: &Value, from: &str, outcome: &mut ChromeOutcome<G>) -> Result<()> {
    let text = action["text"].as_str().map(str::to_owned);
    match action["action"].as_str() {
        Some("open") if action.get("destination").is_some() => {
            outcome.destination = Some(popup_open(&action["destination"], from)?);
        }
        Some("openTab") if action.get("tabChange").is_some() => {
            let change: TabChange = serde_json::from_value(action["tabChange"].clone())?;
            outcome.tab = Some(popup_tab(change, &action["destination"], from)?);
        }
        Some("tab") => {
            if let Some(change) = tab_change(action)? {
                outcome.tab = Some(TabIntent { change, destination: None });
            }
        }
        Some("copy") => outcome.copy = text,
        Some("share") => outcome.share = text,
        _ => {}
    }
    Ok(())
}

/// A paste of `text` into the field (`mode` "paste"), or Paste and Go ("pasteGo": the engine's
/// `go` answer is routed as the field's address is on Return).
#[allow(clippy::too_many_arguments)]
fn paste_into<G, H: Host>(
    page: &mut impl EngineQuery,
    chrome: &mut Chrome,
    url: &str,
    base: &str,
    mode: &str,
    text: &str,
    home: &str,
    search: &str,
    display: &str,
    outcome: &mut ChromeOutcome<G>,
) -> Result<()> {
    let mode = if mode == "pasteGo" { "pasteGo" } else { "paste" };
    let reply = edit(page, &chrome.field, mode, text)?;
    let go = reply["go"].as_str().map(str::to_owned);
    chrome.field = reply;
    chrome.typed = true;
    outcome.redraw = true;
    if mode == "paste" {
        outcome.address_focused = chrome.focused;
        return Ok(());
    }
    let Some(go) = go else {
        return Ok(());
    };
    match route::<G, H>(page, url, base, "address", &json!(go), home, search)? {
        Some(Route::Navigate(destination)) => outcome.destination = Some(destination),
        Some(Route::Preference(effect)) => {
            chrome.reset(display);
            outcome.preference = Some(effect);
        }
        Some(Route::Console) => {
            chrome.reset(display);
            outcome.console = Some("open");
        }
        None => {}
    }
    Ok(())
}

fn edit(page: &mut impl EngineQuery, shell: &Value, action: &str, text: &str) -> Result<Value> {
    page.call(
        "",
        &json!({"op":"shellEdit","shell":shell,"action":action,"text":text}),
        [1, 1],
    )
}

pub fn history_destination<G>(answer: Value) -> Result<Option<Destination<G>>> {
    if !matches!(
        answer["action"].as_str(),
        Some("back" | "forward" | "reload")
    ) {
        return Ok(None);
    }
    let page = answer["page"].as_str().map(str::to_owned);
    let history: History = serde_json::from_value(answer)?;
    Ok(history.url.clone().map(|url| Destination {
        url,
        page,
        profile_edit: None,
        history: Some(history),
        initiator: String::new(),
        post: None,
        local_file: None,
        prepared_page: None,
    }))
}

pub fn startup_web_address<H: Host>(page: &mut impl EngineQuery, input: &str) -> Result<String> {
    let Some(Route::Navigate(destination)) = route::<(), H>(
        page,
        "about:blank",
        "about:blank",
        "address",
        &json!(input),
        "",
        "",
    )?
    else {
        return Err("the browser launch needs a web address".into());
    };
    if destination.page.is_some() {
        return Err("the browser launch needs a web address".into());
    }
    Ok(destination.url)
}

fn route<G, H: Host>(
    page: &mut impl EngineQuery,
    document: &str,
    base: &str,
    kind: &str,
    input: &Value,
    home: &str,
    search: &str,
) -> Result<Option<Route<G>>> {
    let mut request = json!({"op":"shellRoute","origin":"","document":document,"base":base,"files":false,"home":home,"nativeProfile":H::NATIVE_PROFILE,"nativeOutside":H::NATIVE_OUTSIDE});
    request[kind] = input.clone();
    if !search.is_empty() {
        request["search"] = json!(search);
    }
    let mut answer = page.call("", &request, [1, 1])?;
    if answer["route"] == "command" && answer["preference"].is_object() {
        return Ok(Some(Route::Preference(answer["preference"].take())));
    }
    if console_route(&answer) {
        return Ok(Some(Route::Console));
    }
    Ok(route_destination(&answer).map(Route::Navigate))
}

fn console_route(answer: &Value) -> bool {
    answer["route"] == "page" && answer["name"] == "console" && answer["url"] == "foafnaut://console"
}

fn route_destination<G>(answer: &Value) -> Option<Destination<G>> {
    let page = match answer["route"].as_str()? {
        "navigate" => None,
        "outside" => Some("outside".to_owned()),
        // Every built-in page that the engine routes gives a destination; the host loads it or
        // fails the navigation with a reason that the chrome shows. Until 2026-12-07 this was a
        // list of nine names: `foafnaut://offline` and `foafnaut://app/NAME` were dropped here
        // with no error, and a typed `foafnaut://offline` did nothing on the iPhone
        // (https://github.com/danbri/factoidal-core/issues/1473).
        "page" => Some(answer["name"].as_str()?.to_owned()),
        _ => return None,
    };
    Some(Destination {
        url: answer["url"].as_str()?.to_owned(),
        page,
        profile_edit: answer.get("profileEdit").cloned(),
        history: None,
        initiator: String::new(),
        post: None,
        local_file: None,
        prepared_page: None,
    })
}

fn push(page: &mut impl EngineQuery, history: &Value, url: &str) -> Result<History> {
    let result = page.call(
        "",
        &json!({"op":"historyPush","history":history,"url":url}),
        [1, 1],
    )?;
    Ok(serde_json::from_value(result)?)
}

/// The destination of the touch menu's "Open link" (`context_menu::Action::Open`).
pub fn popup_open<G>(answer: &Value, from: &str) -> Result<Destination<G>> {
    let mut destination = route_destination(answer).ok_or("missing Lean popup destination")?;
    destination.initiator = from.to_owned();
    Ok(destination)
}

pub fn popup_tab<G>(change: TabChange, answer: &Value, from: &str) -> Result<TabIntent<G>> {
    let mut destination = route_destination(answer).ok_or("missing Lean popup destination")?;
    destination.initiator = from.to_owned();
    Ok(TabIntent {
        change,
        destination: Some(destination),
    })
}

fn command_for<H: Host>(page: &mut impl EngineQuery, event: &Event) -> Result<Option<u64>> {
    if event.kind == 10 {
        return Ok(u64::try_from(event.a).ok());
    }
    let request = match H::command_key(event) {
        Some(CommandKey::Native { key, modifiers }) => {
            json!({"op":"pageKey","key":key,"modifiers":modifiers})
        }
        Some(CommandKey::Named { key, modifier }) => {
            json!({"op":"keyCommand","platform":H::PLATFORM,"modifier":modifier,"key":key})
        }
        None => return Ok(None),
    };
    let answer = page.call("", &request, [1, 1])?;
    Ok(answer["command"].as_u64())
}

#[cfg(test)]
mod tests;
