# Lean 4 Formalization: *De Guzmán's (1975) Halo Conjecture Is False*

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

This repository contains the Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of
*De Guzmán's (1975) Halo Conjecture Is False* (v1.01, DOI `10.5281/zenodo.25142368`,
Hexagon `2612.01576`).

## Scope & Summary

All 22 numbered Theorems, Propositions, and Lemmas (24 mapped Lean declarations in
`HaloDisproof/Paper/Statements.lean`) are proved with standard Lean axioms only
(`propext`, `Classical.choice`, `Quot.sound`), zero `sorry` or `admit` in the solution
(`HaloDisproof.lean`, `HaloDisproof/`, `RegistrySolution.lean`, `PrintAxioms.lean`,
`Audit.lean`; `RegistryChallenge.lean` contains the 5 intentional Comparator target
placeholders), and zero custom `axiom` declarations:

- **17 results without extra named inputs (pure Mathlib):**
  - Proposition 1.2 (`prop_1_2_bf_blowup`),
  - Lemma 2.1 (`lem_2_1_word_coupling`),
  - Theorem 3.1 (`thm_3_1_union_estimate`) and Theorem 3.2 (`thm_3_2_product_estimate`:
    simultaneous deterministic realizations satisfying `(U)`, `(P)`, and cross-stage mesh refinement),
  - Lemma 3.3 (`lem_3_3_perm_conc`, non-degenerate `Σ > 0`),
  - Lemmas 4.1, 4.2, 4.3 (`lem_4_1_tree_survival`, `lem_4_2_lifting`, `lem_4_3_containment`),
  - Lemmas 5.1, 5.2 and Proposition 5.3 (`lem_5_1_sep_mean`, `lem_5_2_discretize`, `prop_5_3_mesh_admissible`),
  - Lemma 6.1 (`lem_6_1_local`), Lemma 7.1 (`lem_7_1_weights`), Lemma 7.4 (`lem_7_4_forest`),
  - Proposition 9.1 (`prop_9_1_lower_halo`), Proposition 10.1 (`prop_10_1_pos_diff`), Proposition 10.2 (`prop_10_2_neg_diff`).
- **7 results using explicit named inputs (zero custom `axiom`s):**
  - `HardyLittlewoodCubeBounds d` (L. Grafakos, *Classical Fourier Analysis*, 3rd ed., §2.1, Exercise 2.1.3, p. 99; E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton Univ. Press, 1971): weak-type `(1,1)` and strong `L^n` (`n ≥ 2`) bounds for the uncentered axis-parallel cube Hardy--Littlewood maximal operator. Used in Lemma 7.2, Theorem 7.3, Proposition 8.2, and Theorem 1.1 (`d = 1` and `d = 2`).
  - `JordanCurveHomotopyInput` (J. B. Conway, *Functions of One Complex Variable II*, §13.1, Theorem 1.3 and Corollary 1.4, p. 3; Heesung Yang, *Analytic Function Theory*, Dalhousie MATH 5020, Theorem 19.2 and Proposition 19.5, pp. 43--44): planar Jordan curve separation, simple connectivity of the bounded complementary component, and straight-line winding-number homotopy invariance with off-collar interior preservation. Used in Proposition 8.1 (`prop_8_1_jordan_trig_step3`, `prop_8_1_jordan`) and Theorem 1.1 (`d = 2` only).
  - `SmoothJordanApproxProp` (internal geometric premise for `d = 2`): smooth `C^1` Jordan domain approximation and collar construction for a bounded connected open planar set (Steps 1--2 of Proposition 8.1 remain an internal premise, kept separate from `JordanCurveHomotopyInput`, while Step 3 trigonometric-kernel `C^1` approximation, rational coefficient rounding, and `C^1` embedding stability are proved directly in Lean). Used in `prop_8_1_jordan` and `thm_1_1_main_d2` only; `thm_1_1_main_d1` does not depend on it or on `JordanCurveHomotopyInput`.

Open Questions 11.1, 11.2 and Conjecture 11.3 are open problems in Section 11 and are listed
as `open` in `CLAIM_MAP.tsv`.

## Verification

Run the main verification command from the `lean/` directory:

```bash
bash scripts/check.sh
```

This checks `FROZEN_STATEMENTS_SHA256SUMS`, scans for forbidden constructs, verifies the 5
intentional placeholders in `RegistryChallenge.lean`, builds the entire library plus
`RegistryChallenge` and `RegistrySolution`, and runs `scripts/audit.py` on `PrintAxioms.lean`
and `Audit.lean` against `CLAIM_MAP.tsv` and `comparator.json`. On success it ends with:

```text
Verified 24 mapped declarations, including all 5 comparison targets.
```

For independent kernel replay and multi-checker export verification (from `lean/`):

```bash
bash scripts/kernel_replay.sh
```

For independent Comparator verification of the 5 headline targets (from `lean/`, standard and
paranoid modes):

```bash
lake comparator
lake comparator --paranoid
```

## Layout

- `HaloDisproof/Defs/Core.lean`, `Construction.lean`, `Analysis.lean` — trust-surface definitions.
- `HaloDisproof/Paper/Statements.lean` — single catalog of all 24 mapped paper statements.
- `HaloDisproof/Proofs/*.lean` — modular proof files (never importing `Statements`).
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json` — Comparator inputs for the 5 headline theorems.
- `CLAIM_MAP.tsv`, `Audit.lean`, `PrintAxioms.lean`, `scripts/` — automated axiom audit and check scripts.
