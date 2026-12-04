# iPhone build delivery when the phone and the Mac are on different networks

Date: 2026-12-04. Status: route prepared, not run. Tracking:
https://github.com/danbri/factoidal-core/issues/1337 (Build Foafnaut for iOS and define
BubblePopView) and https://github.com/danbri/factoidal-core/issues/1406 (release 0.42.0: the ident
demo).

## 1. The request

Owner, 2026-12-04, verbatim: "both devices now in Tailscale, hopefully it keeps connected across
LANs for build testing". Later the same day, verbatim: "Make a release over wifi/3G/Tailscale,
devices are not on same LAN much of today".

Coordinator's reading, not the owner's words: a phone build must reach the phone when the phone is
on a different network from the Mac (another Wi-Fi network or mobile data), with Tailscale as the
only link between the two.

## 2. What Apple's device connection needs

The build chain installs and starts the app with `xcrun devicectl` (CoreDevice). CoreDevice finds
the phone with Bonjour on the local network, or through the cable. A Tailscale link carries no
Bonjour.

Measured on 2026-12-04, with Tailscale on in both devices and the devices on different networks:
`devicectl` gave `CoreDeviceError 1011` at 12:46, from 13:03 to 13:10 and at 13:27 UTC. The lock
state read, the install and the measured runs all failed in the same way. With both devices on one
network, the same commands work (phone builds 4 to 13).

So the Tailscale link alone does not give the Mac a device connection.

## 3. The route: an install page inside the tailnet

iOS can install an app from a web page with a link of the form
`itms-services://?action=download-manifest&url=https://HOST/manifest.plist`. The manifest names the
URL of the `.ipa` file, the bundle id and the version. iOS accepts the link only over HTTPS with a
certificate that it trusts.

`tailscale serve` gives that: HTTPS on the Mac's tailnet name, with a certificate for that name,
reachable only from devices of the same tailnet. It is not Tailscale Funnel: nothing is reachable
from the public internet.

Steps (script `ota.sh`, today a file under `/private/tmp/next-build` on the Mac):

1. `make`: check the code signature of the built app; zip `Payload/BubblePopView.app` to
   `BubblePopView.ipa`; write `manifest.plist` and `index.html` (with the experimental code notice
   and the install link).
2. `serve`: serve that one folder over HTTPS inside the tailnet. The script refuses a port that
   already has a serve setting: the Mac has serve settings of the owner on port 443 and on two TCP
   ports, and the script must not change them.
3. `check`: read the three files back over HTTPS.
4. On the phone, in Safari: open the page and tap "Install on this iPhone".
5. `stop`: remove the serve setting.

The script prints no device name, tailnet name or address: it masks them in its output. No such
value is in the repository.

## 4. What the route gives, and what it does not give

It gives: the new build on the phone. The install replaces the app in place (same bundle id, same
development signature), so the developer trust on the phone stays.

It does not give:

- A start with launch arguments. `-BubblePopLayers`, `-BubblePopDisplayHz`, `-BubblePopThreadCpu`
  and the other options are passed by `devicectl device process launch`. An app started from the
  home screen runs with its defaults (layers on, 60 ticks).
- The console of the app. The one-second records and the start line are read through `devicectl`.
- A file copy from the phone (the window picture).

So the route shows the owner the picture and the sound of a build. It gives no frame record. The
measured runs of a build still need one network or the cable.

- A phone other than the owner's. The profile of the personal team lists the owner's devices. A
  channel to other iPhones (TestFlight) needs the paid Apple Developer Program; that decision is
  the owner's (issue 1406, stage R5).

## 5. Not tested

- That iOS installs a development-signed `.ipa` from an `itms-services` link when the profile is
  one of a personal team. The documented cases are ad hoc and enterprise distribution.
- That `tailscale serve` can serve a folder path with the variant of Tailscale on the Mac (the
  App Store variant runs in a sandbox). If it refuses, the folder is served by a file server on a
  loopback port, and `tailscale serve` proxies to that port.
- The profile of build 14 ends on 2026-12-09. After that date the app does not start until a new
  build is signed.

## 6. Records without `devicectl` (not designed)

To measure a build across networks, the app must give its records by another route. Two parts are
needed, and neither exists:

1. Options without launch arguments: a settings value that the app reads at start, or a URL scheme.
2. Records over the network: the WebDriver endpoint of
   https://github.com/danbri/factoidal-core/issues/1386 (BubblePopView: remote debugging and
   automation) could give them, but `WebDriver.Gate` accepts only RFC 1918 addresses. A Tailscale
   address (100.64.0.0/10) is refused. A mode for it needs its own risk token and is the owner's
   decision.

## 7. State on 2026-12-04

- Phone build 14 is built on the Mac from commit `6530627242461ae82ce21cd9d10f9ad1716726c8`. The
  `.ipa` is 25,266,715 bytes.
- The package is made. Nothing has been served: the Mac's permission check refused the serve step,
  and the step waits for the owner's answer (a new port, the owner's existing setting on port 443,
  or no serve and an install with the cable).
- The script moves to `tools/ios/` after its first complete run on the Mac.
