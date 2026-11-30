# Open Settings from the native Mac menu

AppKit sends command 12 for File > Settings and Command-comma. Lean
already identifies the command as Settings. BubbleWrap now submits the
existing `:settings` request to Lean's address route and uses the returned
destination. This keeps the shortcut on the same navigation path as the
Settings gear and typed command, including committing the page to history.

The packaged engine probe checks that the menu command is consumed and
yields the gear's URL and built-in page identity with page focus and with
address focus. The existing Lean
`desktopSettingsRoute_local` theorem covers the gear route and trusted
Settings page identity. The shortcut convergence is tested at the host
boundary. This change uses the existing engine ABI.

For a window check on Apple Silicon, launch the signed candidate,
press Command-comma, verify the Settings page and window title, then use
Back to return. From the same page, repeat through File > Settings and
the gear. The packaged probe sends the AppKit command record directly.
