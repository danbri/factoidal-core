# Console access in the BubbleWrap toolbar

The native browser advertises the Console capability to the Lean shell.
Lean positions the button, names it for accessibility, and resolves its
click to `foafnaut:console`. BubbleWrap applies that route to the active
tab using the same Console action as the existing shortcut.

`WebShell.desktopConsoleRoute_local` establishes that the toolbar action
resolves to the local Console page for every configured home address.
The hit-test guard checks that the button appears in the native layout.
The installed-renderer test opens the Console with its shortcut and
clicks the toolbar control to restore the originating page.
