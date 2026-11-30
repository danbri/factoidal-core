# Native Mac HTTPS replay at the actual window size

The HTTPS fixture expected the first presented frame to be 480 by 240 points. That was the compact prototype. A normal BubbleWrap browser window now sizes itself to the available screen.

The replay reads the window's point width from Quartz and derives its backing scale from the width actually presented by the browser. Its RGBA capture buffer grows to fit the frame and native title bar within a fixed limit. Fixture pixels still establish the click and Back coordinates, and the source, manifest and signature checks run before any window interaction.

Four offline fixture tests passed. They cover legacy and normal widths at 1× and 2×, an incompatible scale, and a 2800 by 1800 backing frame with a title bar beyond the initial buffer allowance. The Quartz probe compiled with warnings treated as errors. An actual Mac window replay still requires a desktop session with Screen Recording and Accessibility permissions.
