# De Guzmán's (1975) Halo Conjecture Is False

**Author:** Dave Goel (ORCID: 0009-0008-7568-1943)  
**Version:** `v2` (First version: December 12, 2026; This version: December 17, 2026)  
**Zenodo (latest version):** https://doi.org/10.5281/zenodo.25142367  
**Hexagon:** https://hexagonmath.org/2612.01576  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_de-guzman-halo-conjecture-false/tree/v2/lean

## Abstract

We disprove Miguel de Guzmán's (1975) Halo Conjecture, which asks whether testing a homothecy-invariant (translation- and dilation-invariant) Busemann–Feller density basis on indicator functions determines which integrable functions it differentiates. For every finite exponent $p > 1$, we construct such a basis of bounded open sets—real-analytic Jordan domains in the plane, and finite unions of open intervals on the line—whose indicator halo grows like $u^p$ for $u \ge 1$. Yet this basis fails to differentiate a nonnegative compactly supported $L^p$ function whose shrinking averages have infinite upper limit almost everywhere on the unit cube $(0,1)^d$ ($d \in \{1, 2\}$). Among rearrangement-invariant classes on $(0,1)^d$, the largest class differentiated is exactly the Lorentz space $L^{p,1}$, while the shrinking averages of a single witness in every $L^{p,r}$ ($1 < r \le \infty$) diverge almost everywhere. In particular, restricted weak type $(p,p)$ does not imply weak type $(p,p)$ for homothecy-invariant Busemann–Feller bases. These results are verified in Lean from explicitly stated inputs.

## Contents (`v2`)

- `halo_disproof_v2_b06c37a8.pdf` — Complete manuscript (`v2`, 32 pages, 3 figures).
- `halo_disproof_v2.tex` — Standalone public LaTeX source (single file; compiles cleanly with standard `pdflatex`).
- `lean/` — Lean 4 formalization (`HaloDisproof`): all 22 numbered results of Sections 1–10 as 24 declarations, with zero custom axioms. Inputs are stated explicitly as theorem hypotheses: the weak-type (1,1) and L^n bounds for the cube maximal operator, planar Jordan-curve facts, and one smooth planar approximation step. The `lake comparator` challenge for the five compared statements is `lean/RegistryChallenge.lean` with `lean/comparator.json` (checked with `nanoda 0.4.32`). See `lean/WHAT_TO_READ.md`, `lean/CLAIM_MAP.tsv`, and `lean/AUDIT_NOTES.md`.

The initial `v1.01` release remains preserved at tag [`v1.01`](https://github.com/david44hello/paper_de-guzman-halo-conjecture-false/tree/v1.01).

## License

- **Manuscript and LaTeX source** (`halo_disproof_v2_b06c37a8.pdf`, `halo_disproof_v2.tex`, and the `v1.01` files): All rights reserved. © 2026 Dave Goel.
- **Lean 4 formalization** (`lean/`): Licensed under the Apache License, Version 2.0 (see `LICENSE`, `LICENSE-APACHE`, and `NOTICE`).
