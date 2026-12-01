# Reopen a closed native tab

Lean authorises Reopen Closed Tab and names the newest retained tab. It uses
the normal open-tab limit and retains up to 25 closed tabs within the window.
The reuse of `openTab` proves that the chosen closed entry and the next active
tab are in range. The last tab still closes the window.

BubbleWrap keeps the closed tab's browser history, last presented scroll,
title and existing local capabilities in memory. A new renderer session
loads the restored entry through the same Lean history route as Reload.
The closed renderer session and its pending transfers are dropped. The
closed collection never enters the disk profile. This change covers the
window's Reopen command. Restoring tabs after an app restart is separate.

The scoped Lean checks exercised the menu command, full ribbon, empty
archive and the exact response serializer. The Rust replay against the
signed `ce808489` preview exercised retention, a new session loading the
same Settings page, preserved Back and scroll, and an unchanged sibling
tab. The replay supplies the new Lean response shape to the older renderer,
so the installed matching package and a visible shortcut replay remain due.
