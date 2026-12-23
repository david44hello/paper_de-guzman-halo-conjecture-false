# De Guzmán's (1975) Halo Conjecture Is False

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/JJOUY.AMDOA  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25567862  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25142367  
**Hexagon Math:** https://hexagonmath.org/2612.01576

## Abstract

We disprove Miguel de Guzmán's (1975) Halo Conjecture, which asks whether testing a homothecy-invariant (translation- and dilation-invariant) Busemann-Feller density basis on indicator functions determines which integrable functions it differentiates. For every finite exponent p > 1, we construct such a basis of bounded open sets—real-analytic Jordan domains in the plane, and finite unions of open intervals on the line—whose indicator halo grows like u^p for u ≥ 1. Yet this basis fails to differentiate a nonnegative compactly supported L^p function whose shrinking averages have infinite upper limit almost everywhere on the unit cube (0,1)^d (d ∈ {1, 2}). Among rearrangement-invariant classes on (0,1)^d, the largest class differentiated is exactly the Lorentz space L^{p,1}, while the shrinking averages of a single witness in every L^{p,r} (1 < r ≤ ∞) diverge almost everywhere. In particular, restricted weak type (p,p) does not imply weak type (p,p) for homothecy-invariant Busemann-Feller bases.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_de-guzman-halo-conjecture-false/tree/v2/lean (checked with lake comparator using nanoda 0.4.32). 3 of 5 checked statements are proved unconditionally (Proposition 1.2, Theorem 3.2, and Lemma 3.3 for Σ > 0), and 2 (Theorem 1.1 for d = 1 and for d = 2) are proved from bounds for the maximal operator over cubes and, for d = 2, facts on planar Jordan curves and the smooth approximation, collar, and winding-number steps in the proof of Proposition 8.1, which this paper proves by hand, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The open problems in Section 11 are not formalized as stated.

## Contents

- `paper/halo_disproof_v3.pdf`: the paper (v3, 32 pages).
- `paper/halo_disproof_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- To check the Lean files: install Lean with [`elan`](https://github.com/leanprover/elan), then `cd lean && bash scripts/check.sh`.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:10:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
