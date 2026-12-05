//! Desktop key-code facts and concrete file-grant types for the shared controller.
use bubblepop_native_core::navigation::{self as shared, CommandKey, Host};
use bubblepop_native_core::query::EngineQuery;
use serde_json::Value;

use crate::document::LocalFile;
use crate::window::Event;

pub use shared::{Clipboard, NavigationEnd, PreparedPage, TabChange};
pub type Browser = shared::Browser<LocalFile, DesktopHost>;
pub type Destination = shared::Destination<LocalFile>;
pub type LinkAction = shared::LinkAction<LocalFile>;
pub type TabIntent = shared::TabIntent<LocalFile>;

pub struct DesktopHost;

impl Host for DesktopHost {
    const PLATFORM: &'static str = if cfg!(target_os = "macos") {
        "mac"
    } else {
        "other"
    };
    const STORAGE_ROOT_FORM: bool = crate::settings::STORAGE_ROOT_FORM;
    const NATIVE_CONSOLE: bool = true;
    const NATIVE_PROFILE: bool = true;
    const NATIVE_OUTSIDE: bool = true;

    fn field_key(event: &Event) -> Option<(i32, i32)> {
        field_key(event)
    }

    fn command_key(event: &Event) -> Option<CommandKey> {
        command_key(event)
    }
}

pub(super) fn history_destination(
    answer: Value,
) -> bubblepop_native_core::Result<Option<Destination>> {
    shared::history_destination(answer)
}

pub(super) fn startup_web_address(
    page: &mut impl EngineQuery,
    input: &str,
) -> bubblepop_native_core::Result<String> {
    shared::startup_web_address::<DesktopHost>(page, input)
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

fn command_key(event: &Event) -> Option<CommandKey> {
    if cfg!(target_os = "macos") && event.kind == 5 {
        return Some(CommandKey::Native {
            key: event.a,
            modifiers: event.b,
        });
    }
    if !cfg!(target_os = "linux") || event.kind != 16 {
        return None;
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
            DIGITS[usize::try_from(event.a - 49).ok()?]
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
        _ => return None,
    };
    let modifier = [(1, "shift"), (8, "control"), (4, "alt"), (2, "command")]
        .into_iter()
        .filter_map(|(mask, token)| (event.b & mask != 0).then_some(token))
        .collect::<Vec<_>>()
        .join("+");
    Some(CommandKey::Named { key, modifier })
}
