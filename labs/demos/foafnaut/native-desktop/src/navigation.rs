use std::collections::HashMap;
use std::sync::Arc;

use serde::Deserialize;
use serde_json::{Value, json};

use crate::context_menu::Menu;
use crate::document::LocalFile;
use crate::engine::Session;
use crate::selection;
use crate::window::Event;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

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
    Snapshot(Arc<str>),
}

pub struct Destination {
    pub url: String,
    pub page: Option<String>,
    pub profile_edit: Option<Value>,
    pub history: Option<History>,
    pub initiator: String,
    pub post: Option<Box<crate::network::FormPost>>,
    pub local_file: Option<LocalFile>,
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

pub struct TabIntent {
    pub change: TabChange,
    pub destination: Option<Destination>,
}

fn tab_change(answer: &Value) -> Result<Option<TabChange>> {
    Ok(serde_json::from_value(answer["tabChange"].clone())?)
}

enum Route {
    Console,
    Preference(Value),
    Navigate(Destination),
}

pub struct PageClick {
    pub source_node: u64,
    change: Option<TabChange>,
}

pub enum LinkAction {
    PageClick(PageClick),
    OpenExternal(String),
    Console,
    Preference(Value),
    Navigate(Destination),
    Tab(TabIntent),
}

pub enum NavigationEnd<'a> {
    Loaded(&'a str),
    Failed,
    Stopped,
}

pub struct Browser {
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
    press: Option<(i32, i32, u32, u32, Value)>,
    pub selection: selection::State,
    tabs: Value,
    active: usize,
    pub closed_tabs: usize,
    navigation: Value,
    pub home: String,
    local_files: HashMap<String, LocalFile>,
    snapshots: HashMap<String, Arc<str>>,
}

impl Browser {
    pub fn open(page: &mut Session<'_>, url: &str, scale: Option<u32>) -> Result<Self> {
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
            press: None,
            selection: selection::State::default(),
            tabs: json!([{}]),
            active: 0,
            closed_tabs: 0,
            navigation: Value::Null,
            home: url.to_owned(),
            local_files: HashMap::new(),
            snapshots: HashMap::new(),
        };
        if let Some(shell) = browser.shell() {
            let answer = commit_focus(page, url, false, false)?;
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
        if !self.theme.is_null() {
            data["theme"] = self.theme.clone();
        }
        data["scroll"] = json!(self.scroll);
        data["tabs"] = self.tabs.clone();
        data["active"] = json!(self.active);
        data["loading"] = self.navigation["loading"].clone();
        data["loadFailed"] = self.navigation["failed"].clone();
        data["nativeConsole"] = json!(true);
        if let Some(fields) = self.find_shell.as_object() {
            data.as_object_mut()
                .expect("shell fields")
                .extend(fields.clone());
        }
        Some(data)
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
        page: &mut Session<'_>,
        committed: &str,
        target: &str,
    ) -> Result<u64> {
        let reply = self.navigation_reply(page, "start", 0, committed, target)?;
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
        Ok(serial)
    }

    pub fn finish_navigation(
        &mut self,
        page: &mut Session<'_>,
        serial: u64,
        committed: &str,
        end: NavigationEnd<'_>,
    ) -> Result<bool> {
        let (action, target) = match end {
            NavigationEnd::Loaded(url) => ("done", url),
            NavigationEnd::Failed => ("failed", ""),
            NavigationEnd::Stopped => ("stop", ""),
        };
        let reply = self.navigation_reply(page, action, serial, committed, target)?;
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
        page: &mut Session<'_>,
        action: &str,
        serial: u64,
        committed: &str,
        target: &str,
    ) -> Result<Value> {
        page.call(
            "",
            &json!({
                "op":"shellPendingNavigation", "action":action, "serial":serial,
                "url":target, "state":self.navigation, "committed":committed,
                "typed":self.chrome.as_ref().is_some_and(|chrome| chrome.typed)
            }),
            [1, 1],
        )
    }

    pub fn page_size(&self, page: &mut Session<'_>, size: [u32; 2]) -> Result<[u32; 2]> {
        let Some(shell) = self.shell() else {
            return Ok(size);
        };
        let answer = page.call(
            "",
            &json!({"op":"shellInfo","shell":shell,"width":size[0]}),
            [1, 1],
        )?;
        let top = answer["full"].as_u64().ok_or("missing chrome height")?;
        Ok([size[0], size[1].saturating_sub(u32::try_from(top)?).max(1)])
    }

    pub fn link_frame(&self) -> u64 {
        self.link_frame
    }

    pub fn shown(&mut self, link_frame: u64, size: [u32; 2]) {
        self.link_frame = link_frame;
        self.viewport = size;
        self.displayed_scroll = self.scroll;
    }

    pub fn address_focused(&self) -> bool {
        self.chrome.as_ref().is_some_and(|chrome| chrome.focused)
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

    pub fn pointer_at(&self, page: &mut Session<'_>, point: [i32; 2]) -> Result<i32> {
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
        page: &mut Session<'_>,
        from: &str,
        selection: LocalFile,
    ) -> Result<Destination> {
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

    pub fn history_file(&self, destination: &Destination) -> Option<LocalFile> {
        destination.history.as_ref()?;
        self.local_files.get(&destination.url).cloned()
    }

    pub fn view_source(
        &self,
        page: &mut Session<'_>,
        url: &str,
        html: &str,
    ) -> Result<Option<TabIntent>> {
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
            prepared_page: Some(Box::new(PreparedPage::Snapshot(source.into()))),
        };
        Ok(Some(TabIntent {
            change,
            destination: Some(destination),
        }))
    }

    pub fn history_wire(&self) -> &Value {
        &self.history.history
    }

    pub fn snapshot_history(&self, destination: &Destination) -> Option<Arc<str>> {
        destination.history.as_ref()?;
        self.snapshots.get(&destination.url).cloned()
    }

    pub fn committed(
        &mut self,
        page: &mut Session<'_>,
        url: &str,
        destination: Destination,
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
            && let PreparedPage::Snapshot(source) = *prepared
        {
            self.snapshots.insert(url.to_owned(), source);
        }
        if !self.snapshots.is_empty() {
            let entries = self.history.history["entries"].as_array();
            self.snapshots.retain(|url, _| {
                entries.is_some_and(|list| list.iter().any(|entry| entry.as_str() == Some(url)))
            });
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
        page: &mut Session<'_>,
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
        let platform = if cfg!(target_os = "macos") {
            "mac"
        } else {
            "other"
        };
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
                "selection":self.selection.selected.is_some(),"tabs":self.tab_count(),"active":self.active}),
            [1, 1],
        )?;
        Ok(Menu::from_reply(reply)?)
    }

    pub fn popup_tab(change: TabChange, answer: &Value, from: &str) -> Result<TabIntent> {
        let mut destination = route_destination(answer).ok_or("missing Lean popup destination")?;
        destination.initiator = from.to_owned();
        Ok(TabIntent {
            change,
            destination: Some(destination),
        })
    }

    pub fn selection_input(&mut self, page: &mut Session<'_>, event: &Event) -> Result<bool> {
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
        page: &mut Session<'_>,
        url: &str,
        base_url: &str,
        event: &Event,
        scripted: bool,
        outside_confirmation: Option<(&str, bool)>,
    ) -> Result<Option<LinkAction>> {
        if let Some(code) = command_for(page, event)? {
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
            ));
            return Ok(None);
        }
        if event.kind != 4 {
            return Ok(None);
        }
        let Some((x, y, pressed_button, clicks, pressed)) = self.press.take() else {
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
        // A scripted primary release instead uses Lean's live activation target.
        let scripted_primary = scripted && button == 0;
        if !scripted_primary
            && pressed != page.native_link_hit(self.link_frame, event.a, event.b)?
        {
            return Ok(None);
        }
        let platform = if cfg!(target_os = "macos") {
            "mac"
        } else {
            "other"
        };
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
            && !scripted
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
        page: &mut Session<'_>,
        url: &str,
        base_url: &str,
        click: PageClick,
        href: &str,
    ) -> Result<Option<LinkAction>> {
        self.follow_link(page, url, base_url, &json!(href), click.change)
    }

    fn follow_link(
        &self,
        page: &mut Session<'_>,
        url: &str,
        base_url: &str,
        href: &Value,
        tab: Option<TabChange>,
    ) -> Result<Option<LinkAction>> {
        let mut destination = match route(page, url, base_url, "href", href, &self.home, "")? {
            Some(Route::Navigate(destination)) => destination,
            Some(Route::Preference(effect)) if tab.is_none() => {
                return Ok(Some(LinkAction::Preference(effect)));
            }
            Some(Route::Console) if tab.is_none() => return Ok(Some(LinkAction::Console)),
            _ => {
                let Some(file) = self.local_files.get(url) else {
                    return Ok(None);
                };
                let answer = page.call(
                    "",
                    &json!({"op":"nativeEpubLink","archive":file.url(),"document":url,"href":href}),
                    [1, 1],
                )?;
                let Some(mut destination) = route_destination(&answer) else {
                    return Ok(None);
                };
                destination.local_file = Some(file.clone());
                destination
            }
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
        page: &mut Session<'_>,
        url: &str,
        base: &str,
        nav: Value,
        activated: bool,
    ) -> Result<Option<LinkAction>> {
        let mut answer = page.call(
            "",
            &json!({"op":"shellRoute","document":url,"base":base,"form":nav,
                "activated":activated,"active":self.active,"storageRootForm":crate::settings::STORAGE_ROOT_FORM,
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

    pub fn command(&self, page: &mut Session<'_>, code: u64) -> Result<Value> {
        let scale = self.chrome.as_ref().map_or(1, |chrome| chrome.scale);
        let zoom_unit = u64::from(scale) * 100;
        page.call(
            "",
            &json!({
                "op":"command","tabChanges":true,"command":code,"history":self.history.history,
                "textScalePercent":self.text_scale.unwrap_or(zoom_unit),"zoomUnit":zoom_unit,
                "focused":self.address_focused(),"active":self.active,"tabs":self.tab_count(),
                "closedTabs":self.closed_tabs
            }),
            [1, 1],
        )
    }

    pub fn address_input(
        &mut self,
        page: &mut Session<'_>,
        url: &str,
        base: &str,
        event: &Event,
        clipboard: &impl Clipboard,
    ) -> Result<Option<ChromeOutcome>> {
        if !matches!(event.kind, 2 | 4 | 5 | 9 | 10 | 14 | 16) {
            return Ok(None);
        }
        let Some(shell) = self.shell() else {
            return Ok(None);
        };
        let display = self.navigation["display"].as_str().unwrap_or(url);
        let command = command_for(page, event)?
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
                #[cfg(target_os = "macos")]
                Some("print") => outcome.print_page = true,
                Some("viewSource") => outcome.view_source = true,
                Some("settings") => {
                    if let Some(Route::Navigate(destination)) = route(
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
                Some(action) if command["target"] == "address" => {
                    if !chrome.focused {
                        chrome.focus(page, &shell, display)?;
                    }
                    outcome.address_focused = true;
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
        if event.kind == 14 {
            chrome.pressed = None;
        }
        if matches!(event.kind, 2 | 4) && event.a >= 0 && event.b >= 0 {
            let hit = page.call(
                "",
                &json!({"op":"shellHit","tabChanges":true,"shell":shell,"width":self.viewport[0],"home":self.home,"x":event.a,"y":event.b}),
                [1, 1],
            )?;
            let control = hit["control"].as_str();
            if event.kind == 2 {
                chrome.pressed = control
                    .filter(|_| (event.flags >> 16) & 3 == 0)
                    .map(str::to_owned);
            } else {
                let pressed = chrome.pressed.take();
                if pressed.is_some() && pressed.as_deref() == control {
                    match control {
                        Some("reload") if hit["navigationAction"] == "stop" => {
                            outcome.stop = true;
                        }
                        Some("address") => {
                            chrome.focus(page, &shell, display)?;
                            outcome.address_focused = true;
                            outcome.redraw = true;
                        }
                        Some("find") => outcome.find = Some("open"),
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
        } else if let Some((key, modifiers)) = field_key(event) {
            match key {
                36 => match route(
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
                    chrome.typed = true;
                    chrome.field = page.call(
                        "",
                        &json!({"op":"shellKey","shell":shell,"key":key,"modifiers":modifiers}),
                        [1, 1],
                    )?
                }
            }
        } else {
            return Ok(None);
        }
        outcome.redraw = true;
        Ok(Some(outcome))
    }
}

#[derive(Default)]
pub struct ChromeOutcome {
    pub preference: Option<Value>,
    pub scroll_command: Option<u64>,
    pub text_scale: Option<u64>,
    pub open_file: bool,
    pub save_page: bool,
    #[cfg(target_os = "macos")]
    pub print_page: bool,
    pub view_source: bool,
    pub page_edit: Option<selection::Edit>,
    pub find: Option<&'static str>,
    pub address_focused: bool,
    pub console: Option<&'static str>,
    pub tab: Option<TabIntent>,
    pub destination: Option<Destination>,
    pub consumed: bool,
    pub stop: bool,
    pub redraw: bool,
}

pub trait Clipboard {
    fn read(&self) -> String;
    fn write(&self, text: &str);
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

    fn focus(&mut self, page: &mut Session<'_>, shell: &Value, url: &str) -> Result<()> {
        self.field = edit(page, shell, "focus", url)?;
        self.focused = true;
        Ok(())
    }
}

fn commit_focus(page: &mut Session<'_>, url: &str, focused: bool, typed: bool) -> Result<Value> {
    let mut answer = page.call(
        "",
        &json!({"op":"shellCommitFocus","url":url,"focused":focused,"typed":typed}),
        [1, 1],
    )?;
    Ok(answer["focus"].take())
}

fn edit(page: &mut Session<'_>, shell: &Value, action: &str, text: &str) -> Result<Value> {
    page.call(
        "",
        &json!({"op":"shellEdit","shell":shell,"action":action,"text":text}),
        [1, 1],
    )
}

pub(super) fn history_destination(answer: Value) -> Result<Option<Destination>> {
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

pub(super) fn startup_web_address(page: &mut Session<'_>, input: &str) -> Result<String> {
    let Some(Route::Navigate(destination)) = route(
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

fn route(
    page: &mut Session<'_>,
    document: &str,
    base: &str,
    kind: &str,
    input: &Value,
    home: &str,
    search: &str,
) -> Result<Option<Route>> {
    let mut request = json!({"op":"shellRoute","origin":"","document":document,"base":base,"files":false,"home":home,"nativeProfile":true,"nativeOutside":true});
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
    answer["route"] == "page" && answer["name"] == "console" && answer["url"] == "foafnaut:console"
}

fn route_destination(answer: &Value) -> Option<Destination> {
    let page = match answer["route"].as_str()? {
        "navigate" => None,
        "outside" => Some("outside".to_owned()),
        "page" => {
            let name = answer["name"].as_str()?;
            if !matches!(
                name,
                "settings"
                    | "bookmarks"
                    | "history"
                    | "about"
                    | "search"
                    | "start"
                    | "newtab"
                    | "demos"
                    | "stress"
                    | "sparql"
                    | "wasm"
                    | "accessibility"
            ) {
                return None;
            }
            Some(name.to_owned())
        }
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

pub fn field_key(event: &Event) -> Option<(i32, i32)> {
    if cfg!(target_os = "macos") && event.kind == 5 {
        return Some((event.a, event.b));
    }
    if !cfg!(target_os = "linux") || event.kind != 16 {
        return None;
    }
    // Translate SDL key symbols to the codes the existing shellKey wire takes.
    let key = match event.a {
        13 | 1_073_741_912 => 36, // Return, keypad Enter
        9 => 48,                  // Tab
        27 => 53,                 // Escape
        8 => 51,                  // Backspace
        127 => 117,               // Delete
        1_073_741_904 => 123,     // Left
        1_073_741_903 => 124,     // Right
        1_073_741_898 => 115,     // Home
        1_073_741_901 => 119,     // End
        _ => return None,
    };
    Some((key, event.b))
}

fn linux_viewport_key(code: i32) -> Option<&'static str> {
    match code {
        32 => Some("Space"),
        1_073_741_898 => Some("Home"),
        1_073_741_899 => Some("PageUp"),
        1_073_741_901 => Some("End"),
        1_073_741_902 => Some("PageDown"),
        1_073_741_905 => Some("ArrowDown"),
        1_073_741_906 => Some("ArrowUp"),
        _ => None,
    }
}

fn push(page: &mut Session<'_>, history: &Value, url: &str) -> Result<History> {
    let result = page.call(
        "",
        &json!({"op":"historyPush","history":history,"url":url}),
        [1, 1],
    )?;
    Ok(serde_json::from_value(result)?)
}

fn command_for(page: &mut Session<'_>, event: &Event) -> Result<Option<u64>> {
    if event.kind == 10 {
        return Ok(u64::try_from(event.a).ok());
    }
    if cfg!(target_os = "macos") && event.kind == 5 {
        let answer = page.call(
            "",
            &json!({
                "op":"pageKey","key":event.a,"modifiers":event.b
            }),
            [1, 1],
        )?;
        return Ok(answer["command"].as_u64());
    }
    if !cfg!(target_os = "linux") || event.kind != 16 {
        return Ok(None);
    }
    // SDL supplies a platform key code. Lean's key table assigns its command.
    let key = match event.a {
        code if let Some(key) = linux_viewport_key(code) => key,
        1_073_741_904 => "ArrowLeft",
        1_073_741_903 => "ArrowRight",
        43 => "+",
        45 if event.b & 1 != 0 => "_",
        45 => "-",
        48 => "0",
        61 if event.b & 1 != 0 => "+",
        61 => "=",
        1_073_741_910 => "-",
        1_073_741_911 => "+",
        9 if event.b & 8 != 0 => "Tab",
        49..=57 if event.b & 8 != 0 => {
            const DIGITS: [&str; 9] = ["1", "2", "3", "4", "5", "6", "7", "8", "9"];
            DIGITS[usize::try_from(event.a - 49)?]
        }
        97 if event.b & 8 != 0 => "a",
        99 if event.b & 8 != 0 => "c",
        102 if event.b & 8 != 0 => "f",
        103 if event.b & 8 != 0 => "g",
        106 if event.b & 8 != 0 => "j",
        108 if event.b & 8 != 0 => "l",
        116 if event.b & 8 != 0 => "t",
        117 if event.b & 8 != 0 => "u",
        118 if event.b & 8 != 0 => "v",
        119 if event.b & 8 != 0 => "w",
        120 if event.b & 8 != 0 => "x",
        121 if event.b & 8 != 0 => "y",
        122 if event.b & 8 != 0 => "z",
        _ => return Ok(None),
    };
    let modifier = [(1, "shift"), (8, "control"), (4, "alt"), (2, "command")]
        .into_iter()
        .filter_map(|(mask, token)| (event.b & mask != 0).then_some(token))
        .collect::<Vec<_>>()
        .join("+");
    let answer = page.call(
        "",
        &json!({
            "op":"keyCommand","platform":"other","modifier":modifier,"key":key
        }),
        [1, 1],
    )?;
    Ok(answer["command"].as_u64())
}
