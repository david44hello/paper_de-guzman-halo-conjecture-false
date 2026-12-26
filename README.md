# De Guzmán's (1975) Halo Conjecture Is False

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/JJOUY.AMDOA  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25639955  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25142367  
**Hexagon Math:** https://hexagonmath.org/2612.01576

## Abstract

We disprove Miguel de Guzmán's (1975) Halo Conjecture, which asks whether testing a homothecy-invariant (translation- and dilation-invariant) Busemann-Feller density basis on indicator functions determines which integrable functions it differentiates. For every finite exponent p > 1, we construct such a basis of bounded open sets—real-analytic Jordan domains in the plane, and finite unions of open intervals on the line—whose indicator halo grows like u^p for u ≥ 1. Yet this basis fails to differentiate a nonnegative compactly supported L^p function whose shrinking averages have infinite upper limit almost everywhere on the unit cube (0,1)^d (d ∈ {1, 2}). Among rearrangement-invariant classes on (0,1)^d, the largest class differentiated is exactly the Lorentz space L^{p,1}, while the shrinking averages of a single witness in every L^{p,r} (1 < r ≤ ∞) diverge almost everywhere. In particular, restricted weak type (p,p) does not imply weak type (p,p) for homothecy-invariant Busemann-Feller bases.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_de-guzman-halo-conjecture-false/tree/main/lean (both parts of Main Theorem 1.1 are checked with lake comparator and nanoda 0.4.32). Theorem 1.1 for d = 1 (HaloDisproof.thm_1_1_main_d1) and d = 2 (HaloDisproof.thm_1_1_main_d2) are compared in RegistryChallenge.lean and comparator.json, and all 22 numbered Theorems, Propositions, and Lemmas of the paper (24 mapped declarations in HaloDisproof/Paper/Statements.lean) are proved using Lean's three standard axioms (no custom axioms, no native_decide, and no own steps of this paper assumed; in part (3) of Theorem 1.1, f is real-valued Borel measurable): 17 of the 24 declarations use no external textbook inputs, and 7 declarations (including both parts of Theorem 1.1) take one or both of two cited textbook theorems passed as theorem inputs (not formalized in Lean): HardyLittlewoodCubeBounds (weak-type (1,1) and strong L^n bounds for the uncentered cube Hardy–Littlewood maximal operator, Grafakos Exercise 2.1.3 / Stein–Weiss 1971; used in Lemma 7.2, Theorem 7.3, Proposition 8.2, and Theorem 1.1 for d = 1 and d = 2) and JordanCurveHomotopyInput (planar Jordan curve separation and straight-line winding-number homotopy invariance for regular C^1 simple closed curves, Conway II §13.1 / Yang §19; used in Proposition 8.1 and Theorem 1.1 for d = 2 only). Proposition 8.1's spanning-tree square-and-bridge exhaustion, circular-arc smoothing, collar bound, trigonometric-kernel C^1 approximation, rational rounding, and off-collar interior-preservation deduction are proved directly in Lean. Not formalized: Open Questions 11.1 and 11.2 and Conjecture 11.3 (open problems in Section 11).

Theorem numbers as in version 4 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_de-guzman-halo-conjecture-false/

## Contents

- `paper/halo_disproof_v4.pdf`: the paper (v4, 32 pages).
- `paper/halo_disproof_v4.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_de-guzman-halo-conjecture-false/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_de-guzman-halo-conjecture-false/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:10:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_de-guzman-halo-conjecture-false/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_de-guzman-halo-conjecture-false/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 00:55:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981623** (`2026-12-26 01:07:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
