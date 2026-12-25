# Audit Notes

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

## Explicit External and Named Inputs

Zero custom `axiom` declarations exist anywhere in this repository. All external results enter
transparently as explicit theorem parameters:

1. **`HardyLittlewoodCubeBounds d` (`HaloDisproof/Defs/Core.lean`)** — Weak-type `(1,1)` and
   strong `L^n` (`n ≥ 2`) bounds for the uncentered axis-parallel cube Hardy--Littlewood maximal
   operator `cubeMaxOp d` on `ℝ^d`.
   - Published sources: L. Grafakos, *Classical Fourier Analysis*, 3rd ed., §2.1, Exercise 2.1.3,
     p. 99; E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
     Princeton Univ. Press, 1971.
   - Used in: `lem_7_2_profile_bound`, `thm_7_3_moment_estimate`, `prop_8_2_upper_halo`,
     `thm_1_1_main_d1`, `thm_1_1_main_d2`.

2. **`JordanCurveHomotopyInput` (`HaloDisproof/Defs/Core.lean`)** — Classical planar Jordan
   Curve Theorem (`interior γ`: existence, uniqueness, and simple connectivity of the bounded
   complementary component of a regular `C^1` simple closed curve `γ`) and straight-line
   winding-number homotopy invariance (`∀ t, dist (γt t) (γ t) < dist z (γ t) → (z ∈ interior γ ↔ z ∈ interior γt)`).
   - Published sources: J. B. Conway, *Functions of One Complex Variable II*, §13.1, Theorem 1.3
     and Corollary 1.4, p. 3; Heesung Yang, *Analytic Function Theory* (Dalhousie MATH 5020),
     Theorem 19.2 and Proposition 19.5, pp. 43--44.
   - Used in: `prop_8_1_jordan_trig_step3`, `prop_8_1_jordan`, `thm_1_1_main_d2` (not used in `d = 1`).

No steps of this paper's own proof are assumed. In particular, all of Proposition 8.1 — Steps 1--2
(`SmoothJordanApproxProp`: spanning-tree square-and-bridge polygonal exhaustion, `C^1` circular-arc
corner rounding, and collar area bound, proved in `SmoothJordanGridTree.lean`,
`SmoothJordanCurve.lean`, `SmoothJordanTour.lean`, and `SmoothJordanApprox.lean`) and Step 3
(trigonometric-kernel `C^1` approximation, rational rounding, `C^1` embedding stability, and the
off-collar interior-preservation deduction `x_0 ∈ G`, `closure G ⊆ Ω`, `V \ N ⊆ G`, proved in
`JordanStep3.lean`) — is proved directly in Lean.

## Precise Statement Scoping Notes

- **`lem_3_3_perm_conc`:** States the non-degenerate case `Σ = ∑_j N_j b_j^2 > 0` (matching the
  paper's optimization `s = 4u / Σ`; the degenerate `Σ = 0` case is immediate).
- **`lem_4_1_tree_survival`:** Formalizes the finite uniform depth-space setting `(Ω_k)` used in
  the proof of Theorem 3.1 `(U)`.
- **`StageRealization.hP0`:** Requires `2 ≤ P0`, which automatically guarantees the step ratio
  `1024 * ρ_k ≤ ρ_{k-1}` (`2^{16} ≥ 1024`) at every depth `k ≥ 1`.
- **Proposition 10.2 Step 1 (null-set qualifier):** In `LowerAndThreshold.lean`, the adverse
  superposition `v` is defined via `ENNReal` supremum with `toReal` (setting `v = 0` on the
  common null set where the supremum is infinite); the lower comparison `v ≥ v_i ≥ h(2^i t_a)`
  holds almost everywhere on each band image, leaving all integral averages identical.
- **Open problems (Section 11):** Open Questions 11.1 and 11.2 and Conjecture 11.3 are listed as
  `open` in `CLAIM_MAP.tsv` and carry no Lean proof claims.
