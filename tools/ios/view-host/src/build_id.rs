//! The source commit of the installed build, a fact that the app gives to the host (issue
//! https://github.com/danbri/factoidal-core/issues/1473). The build writes the full commit id
//! (with "-dirty" for a changed tree) into the Info.plist key `FoafnautSourceCommit`;
//! `BubblePopView.m` reads it and calls `bpk_view_set_build_commit`. The host only passes it on:
//! Settings asks the engine for the page (`desktopSettingsPage`, field `buildCommit`), and the
//! engine decides how the "Build:" line reads (`WebShell.buildLabel`).

use std::sync::Mutex;

static COMMIT: Mutex<Option<String>> = Mutex::new(None);

/// Keeps the value (at most 128 bytes; a longer value is cut). An empty value clears it.
pub(crate) fn set(value: &str) {
    let kept: String = value.chars().take(128).collect();
    if let Ok(mut slot) = COMMIT.lock() {
        *slot = if kept.is_empty() { None } else { Some(kept) };
    }
}

/// The value of the last `set`, or None when the app gave none.
pub(crate) fn get() -> Option<String> {
    COMMIT.lock().ok().and_then(|slot| slot.clone())
}

/// Tests that set the shared value take this lock, because tests run in parallel threads.
#[cfg(test)]
pub(crate) static TEST_LOCK: Mutex<()> = Mutex::new(());

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_build_commit_is_kept_cut_and_cleared() {
        let _guard = TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        set("0123456789abcdef0123456789abcdef01234567-dirty");
        assert_eq!(get().as_deref(), Some("0123456789abcdef0123456789abcdef01234567-dirty"));
        set(&"a".repeat(300));
        assert_eq!(get().map(|v| v.len()), Some(128));
        set("");
        assert_eq!(get(), None);
    }
}
