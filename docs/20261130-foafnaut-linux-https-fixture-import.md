# Linux HTTPS fixture import

The [exact Linux package check](https://github.com/danbri/factoidal-builds/actions/runs/46440825769/job/141925060395)
built the package and verified its displayed window. Its controlled fixture
rejected the untrusted issuer and the wrong hostname and loaded the trusted
page, stylesheet and image. The displayed HTTPS check then stopped before
launching the browser. Its unprivileged Python process could open the test
script by path but could not read the directory to find the sibling
`https_acceptance` module.

Give the fixture guest read and search access to the scratch directory in
the disposable container. The package archive, its source commit and the
certificate checks stay the same. A focused Python control reproduced the
import error with search permission alone and imported the same module
after adding read permission. The displayed HTTPS replay uses the exact
existing package.

## Presenting the HTTPS fixture on Xvfb

After the import fix, the
[sealed replay](https://github.com/danbri/factoidal-builds/actions/runs/46442574104/job/141931272914)
loaded the HTTPS resources and submitted the first frame. It timed out
inside Vulkan presentation. The native typography runner and the sealed
fixture used the same Mesa 25.2.8, Vulkan loader 1.3.275 and Xvfb 21.1.12
packages. The native window check already used immediate presentation.

The [controlled follow-up](https://github.com/danbri/factoidal-builds/actions/runs/46443378861/job/141934144361)
kept Ubuntu 24.04 and the same package archive. It set
`MESA_VK_WSI_PRESENT_MODE=immediate` in the disposable replay container.
The certificate rejection checks passed. The native window showed the
stylesheet and image, followed the link and returned with toolbar Back at
frames 2, 3 and 4. The archive SHA-256 stayed
`5d24c6666b2f0931749194d1a4880ed89eb2e29b60a6fc379fb3d171b6111559`.
The test still checks the actual X11 pixels and frame IDs.
