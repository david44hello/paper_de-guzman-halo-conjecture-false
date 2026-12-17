# What to Read: Trust Surface and Verification Guide

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

To audit this formalization independently without reading the proof bodies, inspect only the
following trust-surface files:

1. **`HaloDisproof/Defs/Core.lean`** — Euclidean space `Euc d = Fin d → ℝ` with product Lebesgue
   measure and `ℓ_∞` metric, open unit cube `Q = (0,1)^d`, homotheties `Homothety d`,
   Busemann--Feller homothecy-invariant bases `IsHomothecyInvariantBFBasis`, maximal operator
   `maxOp` (over all copies containing `z`), differentiation `Differentiates`, density bases
   `IsDensityBasis`, `LimsupAvgInfOn`, indicator halo `halo`, restricted/full weak type `(p,p)`,
   Lorentz functional `lorentzL`, prototype regularity (`IsDisconnectedFiniteUnionOpenIntervals`
   for `d = 1`, `IsAnalyticJordanDomain` for `d = 2`), Hagelstein's two-interval basis
   `hagelsteinBasis`, and the explicit external/named inputs `HardyLittlewoodCubeBounds`,
   `JordanCurveHomotopyInput`, and `SmoothJordanApproxProp`.
2. **`HaloDisproof/Defs/Construction.lean`** — Dyadic bands `bandSet`, profile `profileW`,
   tiles `Tile`, odd-parity four-bit words `OddWord`, nested mesh scales `meshRho`, finite
   permutation probability space `StageSampleSpace`, martingale densities `densityF`, retained
   set `retainedR`, closed planar grid skeleton `planarSkeleton`, connected envelope
   `envelopeOmega`, zero-assumption `StageRealization`, parameter blocks `Block`, `2 · 4^d`
   colors, closeness `IsCloseAt`, parameter-cell tree capacity `familyCap`, and predicates
   `SatisfiesU` and `SatisfiesP`.
3. **`HaloDisproof/Defs/Analysis.lean`** — Finite expectation/probability (`finExpect`, `finProb`),
   finite rooted tree model (`FiniteRootedTree`), shortened-tree depth `stopDepth`, removed
   strips, relaxed branch test, discretization counts (`countNU`, `countNP`, `discError`),
   normalized configurations (`NormConfig`, `configIntegral`, `condExpectAtDepth`), and weighted
   sums (`truncatedZ`, `profileA`).
4. **`HaloDisproof/Paper/Statements.lean`** — Exact signatures of all 24 mapped declarations
   covering Theorems 1.1 (`d = 1` and `d = 2`), 3.1, 3.2, 7.3; Propositions 1.2, 5.3, 8.1
   (Step 3 and full), 8.2, 9.1, 10.1, 10.2; and Lemmas 2.1, 3.3, 4.1, 4.2, 4.3, 5.1, 5.2, 6.1,
   7.1, 7.2, 7.4.
5. **`RegistryChallenge.lean` and `comparator.json`** — Minimal-import statement-only Comparator
   challenge for the five headline targets (`prop_1_2_bf_blowup`, `lem_3_3_perm_conc`,
   `thm_3_2_product_estimate`, `thm_1_1_main_d1`, `thm_1_1_main_d2`) with permitted axioms
   strictly `[propext, Classical.choice, Quot.sound]`.
6. **`CLAIM_MAP.tsv` and `AUDIT_NOTES.md`** — Full paper-to-Lean map and scoping notes.
