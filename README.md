# Residue Deficits of 3-Permutable Sets — Lean companion

Proof sources for the frozen [manuscript](https://github.com/crabsatellite/erdos-197-residue-deficits/releases/tag/v1.0.0). The companion covers the residue-deficit theorem, its consequences and sharpness, including the López affine-window argument. The original Erdős #197 two-set partition question remains open.

The checked Linux x86_64 cache contains 13 project modules. Use Lean 4.30.0 and the pinned dependency revisions in `bootstrap/lake-manifest.json`. Verify archive members against `SHA256SUMS`. The object archive records the matching source ZIP digest and the verification scope.

See `THEOREM_MAP.md` for the correspondence. For a clean build, run `python3 check-clean.py --toolchain-root <Lean distribution> --packages <pinned Lake packages directory> --jobs 1`. To replay the cache, use `leanchecker --verbose` on each module with the extracted `objects/` directory and the pinned dependency objects on `LEAN_PATH`.

The original companion software is distributed under the MIT License in `LICENSE`. The López source remains under Apache-2.0. See the license and source pins in `third-party/lopez/`.
Preserve the module sidecars next to their corresponding .olean files when extracting the Linux object archive.
