<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; no custom Lean axioms, no steps of this paper's own proof assumed).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked every proof in this package | passed |
| nanoda | an independent proof checker verified the exported proofs | passed |
| Comparator | the two compared parts of Theorem 1.1 that are proved are exactly the ones stated in `RegistryChallenge.lean` (the other 22 declarations are not compared) | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_de-guzman-halo-conjecture-false/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: *De Guzmán's (1975) Halo Conjecture Is False*

Theorem numbers as in version 3 of the paper.

This repository contains the Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of
*De Guzmán's (1975) Halo Conjecture Is False* (Hexagon `2612.01576`). The 22 numbered
Theorems, Propositions, and Lemmas (24 mapped declarations in `HaloDisproof/Paper/Statements.lean`,
tracked in `CLAIM_MAP.tsv`) are proved using Lean's three standard axioms with no custom axioms.
Theorem 1.1 assumes no step of this paper's own proof: 17 of 24 statements use neither external
textbook input (some intermediate statements take conclusions of earlier results as hypotheses,
as in the paper), and 7 of 24 statements also take one or both of two cited textbook theorems
passed as explicit theorem inputs (not formalized in Lean): Hardy--Littlewood cube maximal bounds
(`HardyLittlewoodCubeBounds`, Grafakos Exercise 2.1.3 / Stein--Weiss 1971) and the planar Jordan
Curve Theorem with straight-line winding-number homotopy invariance (`JordanCurveHomotopyInput`,
Conway II §13.1 / Yang §19). Both parts of Theorem 1.1 (`thm_1_1_main_d1` for `d = 1` and
`thm_1_1_main_d2` for `d = 2`) are compared directly via `RegistryChallenge.lean` and
`comparator.json` (in part (3), `f` is real-valued Borel measurable). Open Questions 11.1, 11.2
and Conjecture 11.3 are open problems in Section 11 and are listed as `open` in `CLAIM_MAP.tsv`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

## Statement Roster & Assumed Textbook Inputs

Zero `sorry` or `admit` appear in the solution (`HaloDisproof.lean`, `HaloDisproof/`,
`RegistrySolution.lean`, `PrintAxioms.lean`, `Audit.lean`; `RegistryChallenge.lean` contains
the 2 intentional Comparator target placeholders):

- **17 results that use neither external textbook input:**
  - Proposition 1.2 (`prop_1_2_bf_blowup`),
  - Lemma 2.1 (`lem_2_1_word_coupling`),
  - Theorem 3.1 (`thm_3_1_union_estimate`) and Theorem 3.2 (`thm_3_2_product_estimate`:
    simultaneous deterministic realizations satisfying `(U)`, `(P)`, and cross-stage mesh refinement),
  - Lemma 3.3 (`lem_3_3_perm_conc`, non-degenerate `Σ > 0`),
  - Lemma 4.1 (`lem_4_1_tree_survival`, finite uniform depth-space formulation used for `(U)`),
    Lemma 4.2 (`lem_4_2_lifting`), Lemma 4.3 (`lem_4_3_containment`),
  - Lemma 5.1 (`lem_5_1_sep_mean`, first inequality; the second inequality is proved in Proposition 5.3),
    Lemma 5.2 (`lem_5_2_discretize`), Proposition 5.3 (`prop_5_3_mesh_admissible`),
  - Lemma 6.1 (`lem_6_1_local`), Lemma 7.1 (`lem_7_1_weights`, given `(U)`; existentially constructs both weights and disjoint block pieces),
    Lemma 7.4 (`lem_7_4_forest`, given close-pair weights `(W)`),
  - Proposition 9.1 (`prop_9_1_lower_halo`, given open `G_m ⊆ Ω_m` with `|Ω_m \ G_m| < τ^q / 16`),
    Proposition 10.1 (`prop_10_1_pos_diff`, given a restricted-weak-type `(p,p)` density basis),
    Proposition 10.2 (`prop_10_2_neg_diff`, given open `G_m ⊆ Ω_m` with `|Ω_m \ G_m| < τ^q / 16`).
- **7 results conditional on explicit cited textbook theorem inputs (0 custom axioms; external inputs not formalized in Lean):**
  - `HardyLittlewoodCubeBounds d` (L. Grafakos, *Classical Fourier Analysis*, 3rd ed., §2.1, Exercise 2.1.3, p. 99; E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton Univ. Press, 1971): weak-type `(1,1)` and strong `L^n` (`n ≥ 2`) bounds for the uncentered axis-parallel cube Hardy--Littlewood maximal operator. Passed as an explicit theorem input in Lemma 7.2 (`lem_7_2_profile_bound`), Theorem 7.3 (`thm_7_3_moment_estimate`, which also assumes `(P)` and weights satisfying `(W)` with disjoint block pieces), Proposition 8.2 (`prop_8_2_upper_halo`, which also assumes `(U)`, `(P)`, and open `G_m ⊆ Ω_m` with `|Ω_m \ G_m| < τ^q / 16`), and Theorem 1.1 (`thm_1_1_main_d1` and `thm_1_1_main_d2`).
  - `JordanCurveHomotopyInput` (J. B. Conway, *Functions of One Complex Variable II*, §13.1, Theorem 1.3 and Corollary 1.4, p. 3; Heesung Yang, *Analytic Function Theory*, Dalhousie MATH 5020, Theorem 19.2 and Proposition 19.5, pp. 43--44): planar Jordan curve separation (existence, uniqueness, and simple connectivity of the bounded complementary component `interior γ` of a regular `C^1` simple closed `2π`-periodic curve `γ`) and straight-line winding-number homotopy invariance (for two regular `C^1` simple closed `2π`-periodic curves `γ` and `γt`, if `∀ t, dist (γt t) (γ t) < dist z (γ t)`, then `z ∈ interior γ ↔ z ∈ interior γt`). Passed as an explicit theorem input in Proposition 8.1 (`prop_8_1_jordan_trig_step3`, `prop_8_1_jordan`) and Theorem 1.1 (`thm_1_1_main_d2`, `d = 2` only; `thm_1_1_main_d1` does not depend on it). Proposition 8.1 is proved directly in Lean using a triadic-grid, `C^1` circular-arc variant of Steps 1--2 (spanning-tree square-and-bridge exhaustion, circular-arc corner rounding, and collar measure bound) followed by Step 3 (trigonometric-kernel `C^1` approximation, rational rounding, `C^1` embedding stability, and the off-collar interior-preservation deduction `x_0 ∈ G`, `closure G ⊆ Ω`, `V \ N ⊆ G`).

## Running the Checks

Run the main verification command from the `lean/` directory:

```bash
bash scripts/check.sh
```

This checks `FROZEN_STATEMENTS_SHA256SUMS`, scans for forbidden constructs, verifies the 2
intentional placeholders in `RegistryChallenge.lean`, builds the entire library plus
`RegistryChallenge` and `RegistrySolution`, and runs `scripts/audit.py` on `PrintAxioms.lean`
and `Audit.lean` against `CLAIM_MAP.tsv` and `comparator.json`. On success it ends with:

```text
Verified 24 mapped declarations, including all 2 comparison targets.
```

For independent kernel replay and multi-checker export verification (from `lean/`):

```bash
bash scripts/kernel_replay.sh
```

For independent Comparator verification of the 2 headline targets (from `lean/`, standard and
paranoid modes):

```bash
lake comparator
lake comparator --paranoid
```

## Layout

What is proved is the Lean statement; comments in the Lean files are short summaries.

- `HaloDisproof/Defs/Core.lean`, `Construction.lean`, `Analysis.lean` — trust-surface definitions.
- `HaloDisproof/Paper/Statements.lean` — single catalog of all 24 mapped paper statements.
- `HaloDisproof/Proofs/*.lean` — modular proof files (never importing `Statements`).
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json` — Comparator inputs for the 2 headline main theorems.
- `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, `Audit.lean`, `PrintAxioms.lean`, `scripts/` — automated axiom audit, trust-surface guide, and check scripts.
