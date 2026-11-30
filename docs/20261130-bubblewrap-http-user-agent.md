# BubbleWrap HTTP User-Agent

On the signed Apple Silicon preview, Wikipedia displayed a page requesting a User-Agent. On 30 November 2026 a public HTTP/1.1 request to `https://en.wikipedia.org/` without that header received status 403. The same request with `Foafnaut (https://github.com/danbri/factoidal)` followed one redirect to `/wiki/Main_Page` and received status 200. [Wikimedia User-Agent policy](https://foundation.wikimedia.org/wiki/Policy%3AWikimedia_Foundation_User-Agent_Policy/en)

The native Lean HTTP wire now supplies this stable identification string where the request has no User-Agent. It contains no platform, device or per-install data. Lean proves that the defaulting operation leaves a request with an explicit User-Agent unchanged. Both buffered and streaming native ABI transcripts passed in a focused Apple Silicon link. They verify bytes with the explicit header and without it, respectively. The next matching desktop package still needs a live Wikipedia replay.
