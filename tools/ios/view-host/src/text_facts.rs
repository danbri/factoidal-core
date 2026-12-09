//! The system text size, a fact that the app gives to the host (issue
//! https://github.com/danbri/factoidal-core/issues/1568): on iOS the Dynamic Type category
//! (`UIApplication.preferredContentSizeCategory`, its raw string value), on Android the font scale
//! (`Configuration.fontScale`, in thousandths). `BubblePopView.m` and `FoafnautActivity.java` call
//! `bpk_set_os_text_category` and `bpk_set_os_font_scale` at start and when the person changes the
//! size. The host only passes the facts on (`fields`); the engine decides the text size
//! (`WebSelection.osTextPercent`) and the label of Settings (`WebSelection.osTextLabel`).

use serde_json::{Value, json};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Clone, Default, PartialEq, Debug)]
struct Facts {
    category: String,
    font_scale_milli: Option<u64>,
    /// Increased by each change: the host's text size cache keys on it.
    generation: u64,
}

static FACTS: Mutex<Facts> = Mutex::new(Facts { category: String::new(), font_scale_milli: None, generation: 0 });

/// Keeps the Dynamic Type category (at most 64 bytes of ASCII; other text clears it).
pub(crate) fn set_category(value: &str) {
    let kept = if value.len() <= 64 && value.is_ascii() { value.to_owned() } else { String::new() };
    if let Ok(mut facts) = FACTS.lock()
        && facts.category != kept
    {
        facts.category = kept;
        facts.generation += 1;
    }
}

/// Keeps the font scale (a finite value from 0.1 to 10; other values clear it).
pub(crate) fn set_font_scale(scale: f64) {
    let kept = (scale.is_finite() && (0.1..=10.0).contains(&scale)).then(|| (scale * 1000.0).round() as u64);
    if let Ok(mut facts) = FACTS.lock()
        && facts.font_scale_milli != kept
    {
        facts.font_scale_milli = kept;
        facts.generation += 1;
    }
}

/// The generation of the facts: it changes when a fact changes.
pub(crate) fn generation() -> u64 {
    FACTS.lock().map(|facts| facts.generation).unwrap_or(0)
}

/// Adds the facts to an engine request (`osTextCategory`, `osFontScaleMilli`); a fact the app
/// did not give is absent.
pub(crate) fn fields(request: &mut Value) {
    let Ok(facts) = FACTS.lock() else { return };
    if !facts.category.is_empty() {
        request["osTextCategory"] = json!(facts.category);
    }
    if let Some(milli) = facts.font_scale_milli {
        request["osFontScaleMilli"] = json!(milli);
    }
}

/// iOS: the Dynamic Type category's raw value (`UICTContentSizeCategoryL`, ...).
///
/// # Safety
/// `value` is null or a NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bpk_set_os_text_category(value: *const std::ffi::c_char) {
    let text = if value.is_null() {
        String::new()
    } else {
        unsafe { std::ffi::CStr::from_ptr(value) }.to_string_lossy().into_owned()
    };
    set_category(&text);
    eprintln!("{}", json!({"bubblepopTextSize":{"osTextCategory":text}}));
}

/// Android: `Configuration.fontScale` (1.0 is the default).
#[unsafe(no_mangle)]
pub extern "C" fn bpk_set_os_font_scale(scale: f64) {
    set_font_scale(scale);
    eprintln!("{}", json!({"bubblepopTextSize":{"osFontScale":scale}}));
}

/// The limits of a pinch's scale in thousandths, (smallest, largest), from the engine's last
/// answer for the committed page (`textSizeFor` `minScale`, `maxScale`:
/// `WebSelection.pinchScaleLimits`). Packed in one word so that the UI thread reads both at once.
static PINCH_LIMITS: AtomicU64 = AtomicU64::new((500 << 32) | 3000);

/// The result of the last pinch end that the host has taken (`bpk_view_pinch`): its sequence
/// number (from 1) in the high bits, 1 when the text size changed (a new frame follows) or 0.
static PINCH_DONE: AtomicU64 = AtomicU64::new(0);

/// Keeps the limits that the engine gave (each from 1 to 1,000,000, the smallest not above the
/// largest; other values are not kept).
pub(crate) fn set_pinch_limits(min: u64, max: u64) {
    if (1..=1_000_000).contains(&min) && (1..=1_000_000).contains(&max) && min <= max {
        PINCH_LIMITS.store((min << 32) | max, Ordering::Relaxed);
    }
}

/// Notes the end of a pinch: `changed` 1, 0, or -1 for an error (as 0: no new frame follows).
pub(crate) fn pinch_done(changed: i32) {
    let next = (PINCH_DONE.load(Ordering::Relaxed) >> 1) + 1;
    PINCH_DONE.store((next << 1) | u64::from(changed > 0), Ordering::Relaxed);
}

/// The limits of the pinch scale in thousandths (`min`, `max`), for the host's transform while
/// the fingers move. The UI thread may call it at any time.
///
/// # Safety
/// `min` and `max` are null or point to writable `u32`s.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bpk_pinch_limits(min: *mut u32, max: *mut u32) {
    let packed = PINCH_LIMITS.load(Ordering::Relaxed);
    if let Some(min) = unsafe { min.as_mut() } {
        *min = (packed >> 32) as u32;
    }
    if let Some(max) = unsafe { max.as_mut() } {
        *max = (packed & 0xffff_ffff) as u32;
    }
}

/// The last pinch end that the host has taken: (sequence number << 1) | changed. The UI thread
/// counts the pinches it posts and compares; 0 before the first.
#[unsafe(no_mangle)]
pub extern "C" fn bpk_pinch_done() -> u64 {
    PINCH_DONE.load(Ordering::Relaxed)
}

/// Tests that set the shared value take this lock, because tests run in parallel threads.
#[cfg(test)]
pub(crate) static TEST_LOCK: Mutex<()> = Mutex::new(());

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_facts_go_into_a_request_and_change_the_generation() {
        let _guard = TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        set_category("");
        set_font_scale(f64::NAN);
        let start = generation();
        let mut request = json!({});
        fields(&mut request);
        assert_eq!(request, json!({}));
        set_category("UICTContentSizeCategoryXL");
        set_font_scale(1.3);
        assert_eq!(generation(), start + 2);
        fields(&mut request);
        assert_eq!(request, json!({"osTextCategory":"UICTContentSizeCategoryXL","osFontScaleMilli":1300}));
        set_font_scale(1.3);
        assert_eq!(generation(), start + 2);
        set_category(&"x".repeat(65));
        set_font_scale(f64::NAN);
        let mut cleared = json!({});
        fields(&mut cleared);
        assert_eq!(cleared, json!({}));
    }

    #[test]
    fn the_pinch_limits_and_results_are_kept_for_the_ui_thread() {
        let _guard = TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        set_pinch_limits(167, 1000);
        let (mut min, mut max) = (0u32, 0u32);
        unsafe { bpk_pinch_limits(&mut min, &mut max) };
        assert_eq!((min, max), (167, 1000));
        set_pinch_limits(2000, 1000);
        unsafe { bpk_pinch_limits(&mut min, &mut max) };
        assert_eq!((min, max), (167, 1000));
        let before = bpk_pinch_done() >> 1;
        pinch_done(1);
        assert_eq!(bpk_pinch_done(), ((before + 1) << 1) | 1);
        pinch_done(-1);
        assert_eq!(bpk_pinch_done(), (before + 2) << 1);
    }
}
