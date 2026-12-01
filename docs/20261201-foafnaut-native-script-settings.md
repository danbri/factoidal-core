# Native page-script setting

The native Settings page offers the built-in script engine and a disabled
mode. Lean authorises the Settings link or a typed command, persists the
choice in the existing profile resource, and uses it for the next
document's parser, external-script fetch decision and startup plan. Old
saved disabled settings remain disabled. An obsolete engine name follows
the current native default.

Rust in `settings.rs` copies the selected value into the current profile
session. `engine.rs` keeps the value across sessions and `document.rs`
copies it into each new document. `main.rs` supplies it to the existing
Lean script startup plan. The host makes network calls only for script
resources permitted by Lean's inspection result.

`desktopScriptCommand_untrusted` states that an ordinary page link cannot
change this setting. The installed fixture exercises committed Settings
identity, persistence, the parser and fetch modes, and disabled startup.
The existing JS-driven input dispatcher also stays disabled with page
scripts off. Scriptless native form submission in that mode remains due.
