# 2026-12-08 G1 affine coordinate reconstruction

Statement first: issue #1436 comment 7501435582. Parent #1507 at 17a591aac4735746048f6e9f5499d56ea041ea88, 19/19 workflows successful, 92 actual certificate reports in job 147084493493 (both new inverse theorems propext, Quot.sound). Three candidate development-only theorems establish uniqueness of the inverse, coordinate bounds/reconstruction and guard linkage. Full affine curve equation, group-law refinement and unconditional field primality are still open.

Local Python brute inverse enumeration/direct modular powers and Node extended Euclid/nested modular scaling agree: 711 unit pairs, 45,924 coordinate reconstruction checks, 22,251 wrong-inverse controls, 464 nonunit pairs over moduli 2..48. These are bounded model checks, not native Lean tests. Hosted kernel gate must pass all 95 actual reports. No runtime/protocol source, dependency or toolchain changes; no local Lean or shared build access. No merge or release.
