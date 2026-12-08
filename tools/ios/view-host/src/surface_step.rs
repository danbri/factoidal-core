//! The decision on the wgpu surface before a frame (moto g06, 2026-12-08: a second wgpu surface
//! for the same `ANativeWindow` after the soft keyboard or a rotation changed the surface size). No wgpu here, so
//! that the runtime test crate of `tools/ios/test_start_request.py --runtime` tests it on Linux.

/// What the view host does with its wgpu surface before a frame. A pure decision, so that it is
/// tested with no GPU (`tests` below).
///
/// Vulkan allows one `VkSurfaceKHR` for one `ANativeWindow` (`VK_ERROR_NATIVE_WINDOW_IN_USE_KHR`).
/// The wgpu surface holds a reference to its window, so while it exists no other window can have
/// the same pointer: the same pointer is the same window.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SurfaceStep {
    /// No GPU yet: make the device and its surface from the window.
    MakeDevice,
    /// The wgpu surface is of this window: keep it; `Gpu::configure` gives it the frame's size
    /// when the size changed (Android `surfaceChanged` with the same `Surface`: the soft keyboard
    /// opens or closes, or the phone turns).
    Reconfigure,
    /// A new window (Android: a new `Surface` after the app comes back from the background): make
    /// a wgpu surface from it on the kept device and replace the old one
    /// (`gpu::Gpu::replace_surface`).
    Replace,
    /// A create failed after the last surface event: no frame and no new attempt until the next
    /// surface event.
    Wait,
}

/// The state behind `SurfaceStep`.
#[derive(Debug, Default)]
pub(crate) struct SurfaceState {
    /// The window pointer that the current wgpu surface was made from; 0 when there is none.
    window: usize,
    /// A create failed after the last surface event.
    failed: bool,
    /// A surface event came and no frame has used the surface since.
    event: bool,
    /// The frame size in pixels that the last frame gave to the engine and to the surface
    /// configuration; [0, 0] before the first frame.
    size: [u32; 2],
}

impl SurfaceState {
    /// The step for a frame on `window` (not 0). `has_gpu`: the device exists.
    pub(crate) fn step(&self, has_gpu: bool, window: usize) -> SurfaceStep {
        if self.failed {
            SurfaceStep::Wait
        } else if !has_gpu {
            SurfaceStep::MakeDevice
        } else if window == self.window {
            SurfaceStep::Reconfigure
        } else {
            SurfaceStep::Replace
        }
    }

    /// The platform surface was made, changed or destroyed: the next frame tries again.
    pub(crate) fn surface_event(&mut self) {
        self.failed = false;
        self.event = true;
    }

    /// A wgpu surface was made from `window`.
    pub(crate) fn made(&mut self, window: usize) {
        self.window = window;
        self.failed = false;
    }

    /// A create failed. Returns true when this is the first failure since the last surface event
    /// (the caller writes one record).
    pub(crate) fn create_failed(&mut self) -> bool {
        let first = !self.failed;
        self.failed = true;
        first
    }

    /// True once after each surface event (for the `reconfigured` record).
    pub(crate) fn take_event(&mut self) -> bool {
        std::mem::take(&mut self.event)
    }

    /// The frame size of this frame. The same size goes to the engine (the viewport of the
    /// render request: the page is laid out again at the new width) and to the surface
    /// configuration (`Gpu::configure`, from the plan of that request). Returns the size of the
    /// last frame when it was another size. A rotation with a swap chain left at the portrait
    /// size showed wide, stretched letters (moto g06, 2026-12-08).
    pub(crate) fn frame_size(&mut self, size: [u32; 2]) -> Option<[u32; 2]> {
        let before = std::mem::replace(&mut self.size, size);
        (before != size).then_some(before)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const WINDOW: usize = 0x7000_1000;
    const OTHER: usize = 0x7000_2000;

    #[test]
    fn first_frame_makes_the_device() {
        assert_eq!(SurfaceState::default().step(false, WINDOW), SurfaceStep::MakeDevice);
    }

    #[test]
    fn same_window_new_size_reconfigures() {
        // Moto g06, 2026-12-08: the soft keyboard gave surfaceChanged 720x1517 to 720x905 on
        // the same Surface; a second wgpu surface for that window failed every frame.
        let mut state = SurfaceState::default();
        state.made(WINDOW);
        state.frame_size([720, 1517]);
        state.surface_event();
        assert_eq!(state.step(true, WINDOW), SurfaceStep::Reconfigure);
        assert_eq!(state.frame_size([720, 905]), Some([720, 1517]));
        assert!(state.take_event());
        assert!(!state.take_event());
    }

    #[test]
    fn rotation_on_the_same_window_reconfigures_with_the_new_frame_size() {
        // Moto g06, 2026-12-08: a turn to landscape gave surfaceChanged 1570x597, same Surface;
        // the swap chain stayed at 720x1517 and the letters were stretched.
        let mut state = SurfaceState::default();
        assert_eq!(state.frame_size([720, 1517]), Some([0, 0]));
        state.made(WINDOW);
        assert_eq!(state.frame_size([720, 1517]), None);
        state.surface_event();
        assert_eq!(state.step(true, WINDOW), SurfaceStep::Reconfigure);
        assert_eq!(state.frame_size([1570, 597]), Some([720, 1517]));
        assert_eq!(state.frame_size([1570, 597]), None);
        state.surface_event();
        assert_eq!(state.step(true, WINDOW), SurfaceStep::Reconfigure);
        assert_eq!(state.frame_size([720, 1517]), Some([1570, 597]));
    }

    #[test]
    fn new_window_replaces() {
        let mut state = SurfaceState::default();
        state.made(WINDOW);
        state.surface_event();
        assert_eq!(state.step(true, OTHER), SurfaceStep::Replace);
        state.made(OTHER);
        assert_eq!(state.step(true, OTHER), SurfaceStep::Reconfigure);
    }

    #[test]
    fn failed_create_writes_one_record_and_waits_for_the_next_event() {
        let mut state = SurfaceState::default();
        state.made(WINDOW);
        assert_eq!(state.step(true, OTHER), SurfaceStep::Replace);
        assert!(state.create_failed());
        for _ in 0..60 {
            assert_eq!(state.step(true, OTHER), SurfaceStep::Wait);
        }
        assert!(!state.create_failed());
        state.surface_event();
        assert_eq!(state.step(true, OTHER), SurfaceStep::Replace);
    }

    #[test]
    fn failed_device_waits_for_the_next_event() {
        let mut state = SurfaceState::default();
        assert!(state.create_failed());
        assert_eq!(state.step(false, WINDOW), SurfaceStep::Wait);
        state.surface_event();
        assert_eq!(state.step(false, WINDOW), SurfaceStep::MakeDevice);
    }
}
