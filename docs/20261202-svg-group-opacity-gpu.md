# SVG group opacity in the WebGPU scene

Issue #1363. Lean adds group stacks to the tile buffer before the paint table.
A row lookup maps each primitive to its stack. Group IDs follow contiguous
runs in painter order, so culling a primitive from a tile cannot merge
distinct groups. The fragment shader accumulates premultiplied colours
in a transparent group and applies group opacity when that group closes.
The regular shader and tile payload remain available for scenes without
scoped opacity. Both full scenes and retained layers emit the group data.

Verification pending: Lean source build, GPU readback against the CPU
compositor, and the original cut-paper animation on the physical iPhone.
