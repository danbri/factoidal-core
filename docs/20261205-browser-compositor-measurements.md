# Browser call timing pairs

5 December 2026. Verified engine baseline `7843b009` versus browser-compositor
candidate `249f90d0`, on this Linux host at 400 × 300 CSS points and backing
scales 1×/2×. See the [validation worknote](20261205-browser-compositor-validation.md)
for source/build/runtime/picture evidence, resource failures and remaining work.
[The complete measurement bundle](20261205-browser-compositor-measurements.json)
retains all raw requests and observations, worker receipts/logs, full statistics
and the complete calculation/packing scripts. Shared tables remove duplicate
JSON values; the packer reconstructed all 112 original JSON receipts byte for
byte against their original hashes before producing this bundle.

Verified 10 alternating engine runs, five per engine: 660 calls each, 3,300 per engine. Native pool: two workers; no CPU pixel requests.

Each cell is empirical p50 / p95 / maximum in milliseconds. Positive deltas mean a larger measured cost. Initial and mutation p95 values are maxima of only five samples. Steady rows advance animation time without another shell mutation.

The baseline column requested compositing; its two browser SVG cases use the documented legacy plain fallback. The candidate column uses actual composites for those cases. HTML controls remain fallback; phone control remains composite.

## Initial frames and individual mutations

| Case | Scale | Phase | n per column | Baseline requested composite | Candidate composite request | Candidate plain | Δ p50 ms | Δ p95 ms | Δ max ms |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| html-transform | 1 | initial | 5 | 8.384 / 9.921 / 9.921 | 8.607 / 9.052 / 9.052 | 8.321 / 8.700 / 8.700 | +0.223 | -0.869 | -0.869 |
| html-transform | 1 | mutation-loading-b | 5 | 3.785 / 4.479 / 4.479 | 4.071 / 4.298 / 4.298 | 3.846 / 4.532 / 4.532 | +0.286 | -0.182 | -0.182 |
| html-transform | 1 | mutation-loading-a | 5 | 3.713 / 3.991 / 3.991 | 3.987 / 6.101 / 6.101 | 4.019 / 4.800 / 4.800 | +0.273 | +2.110 | +2.110 |
| html-transform | 1 | mutation-scroll-b | 5 | 3.946 / 4.096 / 4.096 | 3.642 / 4.361 / 4.361 | 3.931 / 4.325 / 4.325 | -0.304 | +0.265 | +0.265 |
| html-transform | 2 | initial | 5 | 10.490 / 11.699 / 11.699 | 10.275 / 11.212 / 11.212 | 11.153 / 11.639 / 11.639 | -0.215 | -0.487 | -0.487 |
| html-transform | 2 | mutation-loading-b | 5 | 5.271 / 5.778 / 5.778 | 5.162 / 9.717 / 9.717 | 5.067 / 6.103 / 6.103 | -0.109 | +3.939 | +3.939 |
| html-transform | 2 | mutation-loading-a | 5 | 5.265 / 6.863 / 6.863 | 5.826 / 10.638 / 10.638 | 5.359 / 6.811 / 6.811 | +0.561 | +3.775 | +3.775 |
| html-transform | 2 | mutation-scroll-b | 5 | 5.716 / 8.028 / 8.028 | 5.249 / 6.487 / 6.487 | 5.233 / 6.267 / 6.267 | -0.467 | -1.541 | -1.541 |
| mixed-html-svg | 1 | initial | 5 | 9.662 / 11.106 / 11.106 | 10.992 / 12.102 / 12.102 | 9.728 / 10.949 / 10.949 | +1.330 | +0.997 | +0.997 |
| mixed-html-svg | 1 | mutation-loading-b | 5 | 3.836 / 4.447 / 4.447 | 8.224 / 8.385 / 8.385 | 4.130 / 4.346 / 4.346 | +4.388 | +3.938 | +3.938 |
| mixed-html-svg | 1 | mutation-loading-a | 5 | 3.758 / 4.191 / 4.191 | 7.673 / 9.426 / 9.426 | 4.128 / 4.519 / 4.519 | +3.915 | +5.234 | +5.234 |
| mixed-html-svg | 1 | mutation-scroll-b | 5 | 2.777 / 2.945 / 2.945 | 6.356 / 6.665 / 6.665 | 2.727 / 3.141 / 3.141 | +3.579 | +3.720 | +3.720 |
| mixed-html-svg | 2 | initial | 5 | 12.706 / 13.170 / 13.170 | 13.448 / 13.935 / 13.935 | 11.702 / 12.896 / 12.896 | +0.742 | +0.765 | +0.765 |
| mixed-html-svg | 2 | mutation-loading-b | 5 | 5.522 / 6.248 / 6.248 | 12.007 / 14.837 / 14.837 | 5.749 / 6.048 / 6.048 | +6.485 | +8.589 | +8.589 |
| mixed-html-svg | 2 | mutation-loading-a | 5 | 5.954 / 6.072 / 6.072 | 10.754 / 12.060 / 12.060 | 5.641 / 6.092 / 6.092 | +4.800 | +5.988 | +5.988 |
| mixed-html-svg | 2 | mutation-scroll-b | 5 | 4.143 / 5.345 / 5.345 | 9.752 / 10.814 / 10.814 | 4.231 / 4.765 / 4.765 | +5.608 | +5.470 | +5.470 |
| standalone-svg | 1 | initial | 5 | 7.964 / 8.064 / 8.064 | 8.625 / 9.172 / 9.172 | 7.760 / 8.662 / 8.662 | +0.661 | +1.109 | +1.109 |
| standalone-svg | 1 | mutation-loading-b | 5 | 2.982 / 3.106 / 3.106 | 4.531 / 4.863 / 4.863 | 2.981 / 3.204 / 3.204 | +1.549 | +1.757 | +1.757 |
| standalone-svg | 1 | mutation-loading-a | 5 | 3.095 / 3.164 / 3.164 | 4.720 / 5.019 / 5.019 | 2.999 / 3.298 / 3.298 | +1.624 | +1.855 | +1.855 |
| standalone-svg | 1 | mutation-scroll-b | 5 | 2.650 / 4.415 / 4.415 | 3.126 / 3.284 / 3.284 | 2.411 / 3.260 / 3.260 | +0.477 | -1.131 | -1.131 |
| standalone-svg | 2 | initial | 5 | 10.146 / 10.478 / 10.478 | 11.577 / 26.027 / 26.027 | 9.772 / 10.516 / 10.516 | +1.432 | +15.550 | +15.550 |
| standalone-svg | 2 | mutation-loading-b | 5 | 4.937 / 5.554 / 5.554 | 8.850 / 9.864 / 9.864 | 5.003 / 5.272 / 5.272 | +3.913 | +4.310 | +4.310 |
| standalone-svg | 2 | mutation-loading-a | 5 | 4.703 / 5.498 / 5.498 | 8.772 / 9.164 / 9.164 | 4.836 / 5.454 / 5.454 | +4.069 | +3.666 | +3.666 |
| standalone-svg | 2 | mutation-scroll-b | 5 | 4.187 / 5.088 / 5.088 | 5.280 / 7.700 / 7.700 | 4.031 / 4.430 / 4.430 | +1.094 | +2.612 | +2.612 |
| phone-no-shell | 1 | initial | 5 | 3.339 / 3.585 / 3.585 | 3.361 / 4.322 / 4.322 | 3.098 / 3.230 / 3.230 | +0.022 | +0.736 | +0.736 |
| phone-no-shell | 2 | initial | 5 | 3.617 / 4.085 / 4.085 | 3.642 / 3.986 / 3.986 | 3.258 / 3.400 / 3.400 | +0.024 | -0.099 | -0.099 |
| static-html | 1 | initial | 5 | 8.377 / 8.842 / 8.842 | 9.018 / 9.065 / 9.065 | 8.663 / 9.126 / 9.126 | +0.641 | +0.223 | +0.223 |
| static-html | 1 | mutation-loading-b | 5 | 2.828 / 3.861 / 3.861 | 3.047 / 3.277 / 3.277 | 2.897 / 3.629 / 3.629 | +0.219 | -0.584 | -0.584 |
| static-html | 1 | mutation-loading-a | 5 | 2.859 / 3.621 / 3.621 | 2.963 / 3.350 / 3.350 | 2.929 / 3.121 / 3.121 | +0.104 | -0.271 | -0.271 |
| static-html | 1 | mutation-scroll-b | 5 | 2.454 / 3.003 / 3.003 | 2.686 / 3.216 / 3.216 | 2.650 / 2.799 / 2.799 | +0.232 | +0.213 | +0.213 |
| static-html | 2 | initial | 5 | 10.018 / 11.196 / 11.196 | 10.936 / 11.410 / 11.410 | 10.530 / 10.919 / 10.919 | +0.919 | +0.213 | +0.213 |
| static-html | 2 | mutation-loading-b | 5 | 4.485 / 5.037 / 5.037 | 4.989 / 6.718 / 6.718 | 4.823 / 5.847 / 5.847 | +0.504 | +1.681 | +1.681 |
| static-html | 2 | mutation-loading-a | 5 | 4.451 / 5.023 / 5.023 | 5.001 / 5.172 / 5.172 | 4.832 / 5.121 / 5.121 | +0.550 | +0.149 | +0.149 |
| static-html | 2 | mutation-scroll-b | 5 | 3.893 / 4.190 / 4.190 | 4.657 / 5.201 / 5.201 | 4.443 / 4.479 / 4.479 | +0.764 | +1.011 | +1.011 |

## Sequences without a new shell mutation

| Case | Scale | Phase | n per column | Baseline requested composite | Candidate composite request | Candidate plain | Δ p50 ms | Δ p95 ms | Δ max ms |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| html-transform | 1 | steady-top-a | 35 | 3.714 / 4.575 / 4.990 | 3.858 / 4.578 / 5.053 | 3.809 / 4.458 / 5.463 | +0.144 | +0.003 | +0.064 |
| html-transform | 1 | steady-loading-b | 35 | 3.801 / 4.135 / 4.477 | 4.030 / 6.624 / 7.001 | 4.123 / 4.619 / 4.680 | +0.229 | +2.488 | +2.524 |
| html-transform | 1 | steady-top-a-return | 35 | 3.667 / 3.994 / 3.997 | 3.949 / 4.393 / 4.446 | 4.018 / 4.482 / 4.534 | +0.283 | +0.399 | +0.449 |
| html-transform | 1 | steady-scroll-b | 40 | 3.579 / 4.093 / 4.320 | 3.710 / 4.396 / 4.450 | 3.785 / 4.862 / 5.113 | +0.131 | +0.303 | +0.130 |
| html-transform | 2 | steady-top-a | 35 | 5.260 / 6.186 / 6.411 | 5.540 / 6.801 / 7.058 | 5.485 / 8.233 / 8.234 | +0.279 | +0.615 | +0.646 |
| html-transform | 2 | steady-loading-b | 35 | 5.169 / 6.062 / 6.226 | 5.568 / 7.642 / 8.214 | 5.318 / 6.090 / 6.209 | +0.399 | +1.580 | +1.989 |
| html-transform | 2 | steady-top-a-return | 35 | 5.212 / 7.790 / 8.590 | 5.542 / 10.869 / 10.975 | 5.279 / 6.137 / 6.208 | +0.329 | +3.079 | +2.385 |
| html-transform | 2 | steady-scroll-b | 40 | 4.973 / 5.957 / 8.051 | 5.291 / 6.427 / 10.129 | 5.193 / 6.382 / 6.502 | +0.318 | +0.470 | +2.078 |
| mixed-html-svg | 1 | steady-top-a | 35 | 3.808 / 4.685 / 4.713 | 0.981 / 1.256 / 1.975 | 4.092 / 7.744 / 9.472 | -2.828 | -3.429 | -2.738 |
| mixed-html-svg | 1 | steady-loading-b | 35 | 3.879 / 4.421 / 4.727 | 1.005 / 1.158 / 1.234 | 4.232 / 4.711 / 4.785 | -2.874 | -3.262 | -3.493 |
| mixed-html-svg | 1 | steady-top-a-return | 35 | 3.751 / 4.168 / 4.464 | 1.000 / 1.274 / 1.968 | 4.091 / 9.141 / 27.350 | -2.751 | -2.894 | -2.496 |
| mixed-html-svg | 1 | steady-scroll-b | 40 | 2.700 / 3.209 / 4.055 | 1.056 / 1.238 / 1.449 | 2.718 / 3.121 / 3.200 | -1.644 | -1.971 | -2.606 |
| mixed-html-svg | 2 | steady-top-a | 35 | 5.783 / 6.870 / 7.004 | 1.280 / 1.516 / 1.656 | 5.595 / 6.539 / 7.345 | -4.504 | -5.353 | -5.348 |
| mixed-html-svg | 2 | steady-loading-b | 35 | 5.874 / 6.553 / 6.811 | 1.328 / 1.411 / 1.498 | 5.561 / 6.067 / 6.099 | -4.546 | -5.142 | -5.313 |
| mixed-html-svg | 2 | steady-top-a-return | 35 | 5.734 / 6.132 / 6.258 | 1.320 / 1.448 / 1.456 | 5.514 / 6.306 / 7.192 | -4.413 | -4.684 | -4.802 |
| mixed-html-svg | 2 | steady-scroll-b | 40 | 4.265 / 5.401 / 6.232 | 1.335 / 1.863 / 2.390 | 4.086 / 4.860 / 4.956 | -2.930 | -3.538 | -3.842 |
| standalone-svg | 1 | steady-top-a | 35 | 3.055 / 6.533 / 6.980 | 0.736 / 0.933 / 1.034 | 3.113 / 4.550 / 4.844 | -2.319 | -5.600 | -5.946 |
| standalone-svg | 1 | steady-loading-b | 35 | 2.853 / 3.222 / 3.281 | 0.728 / 0.818 / 0.877 | 2.968 / 3.424 / 3.531 | -2.126 | -2.405 | -2.404 |
| standalone-svg | 1 | steady-top-a-return | 35 | 3.026 / 4.902 / 5.900 | 0.740 / 0.834 / 0.845 | 3.034 / 3.522 / 3.568 | -2.286 | -4.068 | -5.055 |
| standalone-svg | 1 | steady-scroll-b | 40 | 2.385 / 3.355 / 10.673 | 0.763 / 0.897 / 1.020 | 2.384 / 2.823 / 7.197 | -1.622 | -2.457 | -9.654 |
| standalone-svg | 2 | steady-top-a | 35 | 4.875 / 5.615 / 5.869 | 1.010 / 1.327 / 1.537 | 5.026 / 6.160 / 6.169 | -3.866 | -4.289 | -4.332 |
| standalone-svg | 2 | steady-loading-b | 35 | 5.398 / 8.959 / 9.774 | 1.063 / 1.246 / 1.273 | 4.985 / 5.679 / 5.787 | -4.335 | -7.713 | -8.501 |
| standalone-svg | 2 | steady-top-a-return | 35 | 4.870 / 5.954 / 6.148 | 1.050 / 3.033 / 4.131 | 4.856 / 6.149 / 8.199 | -3.820 | -2.920 | -2.018 |
| standalone-svg | 2 | steady-scroll-b | 40 | 4.048 / 6.880 / 9.945 | 1.039 / 1.267 / 1.525 | 4.128 / 4.526 / 4.618 | -3.010 | -5.613 | -8.420 |
| phone-no-shell | 1 | steady-no-shell | 160 | 0.274 / 0.484 / 8.303 | 0.266 / 0.354 / 2.455 | 0.731 / 0.857 / 1.027 | -0.008 | -0.129 | -5.848 |
| phone-no-shell | 2 | steady-no-shell | 160 | 0.291 / 0.375 / 1.751 | 0.285 / 0.354 / 1.432 | 0.920 / 1.015 / 1.204 | -0.006 | -0.021 | -0.318 |
| static-html | 1 | steady-top-a | 35 | 0.076 / 0.135 / 0.157 | 0.075 / 0.144 / 0.148 | 0.066 / 0.107 / 0.113 | -0.001 | +0.009 | -0.010 |
| static-html | 1 | steady-loading-b | 35 | 0.075 / 0.133 / 0.203 | 0.072 / 0.110 / 0.138 | 0.062 / 0.093 / 0.102 | -0.003 | -0.023 | -0.065 |
| static-html | 1 | steady-top-a-return | 35 | 0.076 / 0.139 / 0.140 | 0.073 / 0.101 / 0.148 | 0.062 / 0.117 / 0.352 | -0.003 | -0.038 | +0.008 |
| static-html | 1 | steady-scroll-b | 40 | 0.078 / 0.128 / 0.137 | 0.075 / 0.100 / 0.123 | 0.066 / 0.108 / 0.275 | -0.003 | -0.028 | -0.014 |
| static-html | 2 | steady-top-a | 35 | 0.090 / 0.181 / 0.188 | 0.082 / 0.149 / 0.204 | 0.072 / 0.104 / 0.133 | -0.008 | -0.032 | +0.015 |
| static-html | 2 | steady-loading-b | 35 | 0.081 / 0.151 / 0.180 | 0.081 / 0.107 / 0.117 | 0.068 / 0.193 / 0.339 | +0.000 | -0.044 | -0.063 |
| static-html | 2 | steady-top-a-return | 35 | 0.090 / 0.144 / 0.192 | 0.081 / 0.113 / 0.147 | 0.068 / 0.109 / 0.167 | -0.008 | -0.031 | -0.045 |
| static-html | 2 | steady-scroll-b | 40 | 0.090 / 0.127 / 0.165 | 0.087 / 0.111 / 0.272 | 0.074 / 0.104 / 0.158 | -0.003 | -0.017 | +0.107 |

## Reading the full output

The complete measurement bundle retains section-byte distributions, raster
creation/release totals, held-resource peaks, actual payload/verdict counts and
the five largest sample references in every group. It retains all five per-run
medians and the requested-composite before/after, plain before/after and
candidate plain/composite differences, including all paired median changes.
No tail or regression is dropped. The embedded scripts specify the empirical
quantiles and permit reconstruction of the original receipts and CSV tables.

These are native call costs, not GPU or installed-device frame times. CPU picture correctness is separate evidence.
