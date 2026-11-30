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
