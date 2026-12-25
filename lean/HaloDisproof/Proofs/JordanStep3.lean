/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import HaloDisproof.Defs.Construction
public import HaloDisproof.Defs.Analysis
import HaloDisproof.Proofs.SmoothJordanApprox
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Connected.PathConnected

/-! # Proofs of Proposition 8.1 (Real-Analytic Jordan Approximation) and Prototype Regularity

Proves:
- `prop_8_1_jordan_trig_step3_proved`: Rational trigonometric polynomial `C^1` Jordan
  approximation via convolution with `K_N(t) = c_N (1 + cos t)^N` and rational coefficient
  rounding (Proposition 8.1, Step 3).
- `prop_8_1_jordan_proved`: Full Proposition 8.1 combining `smooth_jordan_approx_proved`
  (Steps 1--2, in `SmoothJordanApprox.lean`) with Step 3.
- Basic regularity lemmas for concrete prototypes `retainedR` and `envelopeOmega`:
  `retainedR_subset_unitCube`, `retainedR_isOpen`, `retainedR_d1_disconnected_intervals`,
  and `envelopeOmega_d2_regular`. -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset Filter Topology
open scoped ENNReal NNReal Classical

/-! ### Part 1: Basic Band, Mesh, Grid-Cube, and Density Lemmas -/

private lemma conjExp_gt_one {p : ℝ} (hp : 1 < p) : 1 < conjExp p := by
  unfold conjExp
  rw [one_lt_div (by linarith)]
  linarith

private lemma bandExp_zero (p : ℝ) : bandExp p 0 = 0 := by
  simp [bandExp]

private lemma bandPt_zero (p : ℝ) : bandPt p 0 = 1 := by
  simp [bandPt, bandExp_zero]

private lemma bandExp_strictMono {p : ℝ} (hp : 1 < p) : StrictMono (bandExp p) := by
  intro a b hab
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have h0a : (0 : ℝ) ≤ (a : ℝ) * conjExp p := by positivity
  have h0b : (0 : ℝ) ≤ (b : ℝ) * conjExp p := by positivity
  have hab1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  have hlt : (a : ℝ) * conjExp p + 1 < (b : ℝ) * conjExp p := by nlinarith
  have hceil_lt : ⌈(a : ℝ) * conjExp p⌉ < ⌈(b : ℝ) * conjExp p⌉ := by
    have h1 : ⌈(a : ℝ) * conjExp p⌉ + 1 = ⌈(a : ℝ) * conjExp p + 1⌉ := by
      rw [Int.ceil_add_one]
    have h2 : ⌈(a : ℝ) * conjExp p + 1⌉ ≤ ⌈(b : ℝ) * conjExp p⌉ :=
      Int.ceil_mono (le_of_lt hlt)
    omega
  have hnonneg_a : 0 ≤ ⌈(a : ℝ) * conjExp p⌉ := Int.ceil_nonneg h0a
  have hnonneg_b : 0 ≤ ⌈(b : ℝ) * conjExp p⌉ := Int.ceil_nonneg h0b
  unfold bandExp
  omega

private lemma bandExp_one_ge_two {p : ℝ} (hp : 1 < p) : 2 ≤ bandExp p 1 := by
  have hq : 1 < conjExp p := conjExp_gt_one hp
  unfold bandExp
  have h1 : (1 : ℤ) < ⌈((1 : ℕ) : ℝ) * conjExp p⌉ := by
    rw [Nat.cast_one, one_mul]
    exact Int.lt_ceil.mpr (by simpa using hq)
  omega

private lemma bandPt_pos (p : ℝ) (a : ℕ) : 0 < bandPt p a := by
  unfold bandPt; positivity

private lemma bandPt_le_one (p : ℝ) (a : ℕ) : bandPt p a ≤ 1 := by
  unfold bandPt
  have h : -(bandExp p a : ℤ) ≤ 0 := by omega
  exact zpow_le_one_of_nonpos₀ (by norm_num) h

private lemma bandPt_strictAnti {p : ℝ} (hp : 1 < p) : StrictAnti (bandPt p) := by
  intro a b hab
  unfold bandPt
  have hlt : bandExp p a < bandExp p b := bandExp_strictMono hp hab
  have hltz : -(bandExp p b : ℤ) < -(bandExp p a : ℤ) := by omega
  exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hltz

private lemma bandPt_one_le_quarter {p : ℝ} (hp : 1 < p) : bandPt p 1 ≤ 1 / 4 := by
  have h2 : 2 ≤ bandExp p 1 := bandExp_one_ge_two hp
  have hz : -(bandExp p 1 : ℤ) ≤ -2 := by omega
  calc bandPt p 1 = (2 : ℝ) ^ (-(bandExp p 1 : ℤ)) := rfl
    _ ≤ (2 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hz
    _ = 1 / 4 := by norm_num

private lemma meshRho_pos (p : ℝ) (m P0 k : ℕ) : 0 < meshRho p m P0 k := by
  unfold meshRho; positivity

private lemma rhoExp_mono {p : ℝ} {m P0 : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    rhoExp p m P0 k₁ ≤ rhoExp p m P0 k₂ := by
  unfold rhoExp
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · omega
  · have hpow : 8 ^ k₁ ≤ 8 ^ k₂ := Nat.pow_le_pow_right (by norm_num) h
    have := Nat.mul_le_mul_left P0 hpow
    omega

private lemma bandExp_le_rhoExp {p : ℝ} (hp : 1 < p) {m P0 a k : ℕ} (ha : a ≤ m) :
    bandExp p a ≤ rhoExp p m P0 k := by
  have h1 : bandExp p a ≤ bandExp p m := (bandExp_strictMono hp).monotone ha
  have h2 : bandExp p m ≤ rhoExp p m P0 k := by
    unfold rhoExp
    split_ifs <;> omega
  exact le_trans h1 h2

private lemma two_pow_mul_meshRho (p : ℝ) (m P0 k : ℕ) :
    ((2 ^ rhoExp p m P0 k : ℕ) : ℝ) * meshRho p m P0 k = 1 := by
  unfold meshRho
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp

private lemma meshRho_eq_mul_meshRho {p : ℝ} {m P0 k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    meshRho p m P0 k₁ =
      ((2 ^ (rhoExp p m P0 k₂ - rhoExp p m P0 k₁) : ℕ) : ℝ) * meshRho p m P0 k₂ := by
  have he : rhoExp p m P0 k₁ ≤ rhoExp p m P0 k₂ := rhoExp_mono hk
  unfold meshRho
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

private lemma bandPt_eq_mul_meshRho {p : ℝ} (hp : 1 < p) {m P0 a k : ℕ} (ha : a ≤ m) :
    bandPt p a =
      ((2 ^ (rhoExp p m P0 k - bandExp p a) : ℕ) : ℝ) * meshRho p m P0 k := by
  have he : bandExp p a ≤ rhoExp p m P0 k := bandExp_le_rhoExp hp ha
  unfold bandPt meshRho
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

private lemma offGridLines_mono {d : ℕ} {p : ℝ} {m P0 k₁ k₂ : ℕ} {x : Euc d}
    (hk : k₁ ≤ k₂) (hx : OffGridLines d p m P0 k₂ x) :
    OffGridLines d p m P0 k₁ x := by
  intro j r hEq
  rw [meshRho_eq_mul_meshRho hk] at hEq
  have hEq' : x j = ((r * (2 ^ (rhoExp p m P0 k₂ - rhoExp p m P0 k₁) : ℕ) : ℤ) : ℝ) *
      meshRho p m P0 k₂ := by
    rw [hEq]
    push_cast
    ring
  exact hx j (r * (2 ^ (rhoExp p m P0 k₂ - rhoExp p m P0 k₁) : ℕ)) hEq'

private lemma gridCoord_lt (e : ℕ) (t : ℝ) : gridCoord e t < 2 ^ e := by
  have hpos : 0 < 2 ^ e := by positivity
  unfold gridCoord
  omega

private lemma gridCoord_eq_floor {e : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    (gridCoord e t : ℝ) = (⌊t * (2 : ℝ) ^ e⌋ : ℝ) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hmul0 : 0 ≤ t * (2 : ℝ) ^ e := mul_nonneg h0 (le_of_lt hpow)
  have hmul1 : t * (2 : ℝ) ^ e < (2 : ℝ) ^ e := by
    calc t * (2 : ℝ) ^ e < 1 * (2 : ℝ) ^ e := mul_lt_mul_of_pos_right h1 hpow
      _ = (2 : ℝ) ^ e := one_mul _
  have hfl_nn : 0 ≤ ⌊t * (2 : ℝ) ^ e⌋ := Int.floor_nonneg.mpr hmul0
  have hfl_lt : ⌊t * (2 : ℝ) ^ e⌋ < (2 ^ e : ℕ) := by
    rw [Int.floor_lt]
    simpa using hmul1
  have htoNat_lt : Int.toNat ⌊t * (2 : ℝ) ^ e⌋ ≤ 2 ^ e - 1 := by omega
  unfold gridCoord
  rw [min_eq_left htoNat_lt]
  have hcast : (Int.toNat ⌊t * (2 : ℝ) ^ e⌋ : ℤ) = ⌊t * (2 : ℝ) ^ e⌋ :=
    Int.toNat_of_nonneg hfl_nn
  exact_mod_cast hcast

private lemma gridCoord_bounds {p : ℝ} {m P0 k : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    (gridCoord (rhoExp p m P0 k) t : ℝ) * meshRho p m P0 k ≤ t ∧
    t < ((gridCoord (rhoExp p m P0 k) t : ℝ) + 1) * meshRho p m P0 k := by
  set e := rhoExp p m P0 k
  have hρ : 0 < meshRho p m P0 k := meshRho_pos p m P0 k
  have hpow : ((2 : ℝ) ^ e) * meshRho p m P0 k = 1 := by
    simpa [Nat.cast_pow, Nat.cast_ofNat] using two_pow_mul_meshRho p m P0 k
  rw [gridCoord_eq_floor h0 h1]
  have hle : (⌊t * (2 : ℝ) ^ e⌋ : ℝ) ≤ t * (2 : ℝ) ^ e := Int.floor_le _
  have hlt : t * (2 : ℝ) ^ e < (⌊t * (2 : ℝ) ^ e⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · calc (⌊t * (2 : ℝ) ^ e⌋ : ℝ) * meshRho p m P0 k
        ≤ (t * (2 : ℝ) ^ e) * meshRho p m P0 k := mul_le_mul_of_nonneg_right hle (le_of_lt hρ)
      _ = t * ((2 : ℝ) ^ e * meshRho p m P0 k) := by ring
      _ = t := by rw [hpow, mul_one]
  · calc t = t * ((2 : ℝ) ^ e * meshRho p m P0 k) := by rw [hpow, mul_one]
      _ = (t * (2 : ℝ) ^ e) * meshRho p m P0 k := by ring
      _ < ((⌊t * (2 : ℝ) ^ e⌋ : ℝ) + 1) * meshRho p m P0 k :=
          mul_lt_mul_of_pos_right hlt hρ

private lemma gridCoord_of_mem_cube {p : ℝ} {m P0 k : ℕ} {c : ℕ} (hc : c < 2 ^ rhoExp p m P0 k)
    {t : ℝ} (hlo : (c : ℝ) * meshRho p m P0 k ≤ t)
    (hhi : t < ((c : ℝ) + 1) * meshRho p m P0 k) :
    gridCoord (rhoExp p m P0 k) t = c := by
  set e := rhoExp p m P0 k
  have hρ : 0 < meshRho p m P0 k := meshRho_pos p m P0 k
  have hpow : ((2 : ℝ) ^ e) * meshRho p m P0 k = 1 := by
    simpa [Nat.cast_pow, Nat.cast_ofNat] using two_pow_mul_meshRho p m P0 k
  have h0 : 0 ≤ t := le_trans (mul_nonneg (Nat.cast_nonneg c) (le_of_lt hρ)) hlo
  have hc1 : ((c : ℝ) + 1) ≤ (2 : ℝ) ^ e := by
    have : c + 1 ≤ 2 ^ e := hc
    exact_mod_cast this
  have h1 : t < 1 := by
    calc t < ((c : ℝ) + 1) * meshRho p m P0 k := hhi
      _ ≤ (2 : ℝ) ^ e * meshRho p m P0 k := mul_le_mul_of_nonneg_right hc1 (le_of_lt hρ)
      _ = 1 := hpow
  have hfl : ⌊t * (2 : ℝ) ^ e⌋ = (c : ℤ) := by
    rw [Int.floor_eq_iff]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    constructor
    · calc ((c : ℤ) : ℝ) = (c : ℝ) * ((2 : ℝ) ^ e * meshRho p m P0 k) := by rw [hpow, mul_one]; simp
        _ = ((c : ℝ) * meshRho p m P0 k) * (2 : ℝ) ^ e := by ring
        _ ≤ t * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right hlo (le_of_lt hpos)
    · calc t * (2 : ℝ) ^ e < (((c : ℝ) + 1) * meshRho p m P0 k) * (2 : ℝ) ^ e :=
            mul_lt_mul_of_pos_right hhi hpos
        _ = ((c : ℝ) + 1) * ((2 : ℝ) ^ e * meshRho p m P0 k) := by ring
        _ = ((c : ℤ) : ℝ) + 1 := by rw [hpow, mul_one]; simp
  have heq : (gridCoord e t : ℝ) = (c : ℝ) := by
    rw [gridCoord_eq_floor h0 h1, hfl]
    simp
  exact_mod_cast heq

private lemma gridCoord_refine {p : ℝ} {m P0 k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {c : ℕ} (hc : c < 2 ^ rhoExp p m P0 k₂)
    {t : ℝ} (hlo : (c : ℝ) * meshRho p m P0 k₂ ≤ t)
    (hhi : t < ((c : ℝ) + 1) * meshRho p m P0 k₂) :
    gridCoord (rhoExp p m P0 k₁) t = c / 2 ^ (rhoExp p m P0 k₂ - rhoExp p m P0 k₁) := by
  set e₁ := rhoExp p m P0 k₁
  set e₂ := rhoExp p m P0 k₂
  have he : e₁ ≤ e₂ := rhoExp_mono hk
  set s := e₂ - e₁
  have h2s_pos : 0 < 2 ^ s := by positivity
  have hmul_pow : 2 ^ e₂ = 2 ^ s * 2 ^ e₁ := by
    rw [← pow_add]
    congr 1
    omega
  have hq_lt : c / 2 ^ s < 2 ^ e₁ := by
    rw [Nat.div_lt_iff_lt_mul h2s_pos]
    rw [mul_comm]
    omega
  have hq_lo : (c / 2 ^ s) * 2 ^ s ≤ c := Nat.div_mul_le_self c (2 ^ s)
  have hq_hi : c + 1 ≤ (c / 2 ^ s + 1) * 2 ^ s := by
    have := Nat.lt_div_mul_add h2s_pos (a := c)
    nlinarith
  have hρ : 0 < meshRho p m P0 k₂ := meshRho_pos p m P0 k₂
  have hρ_rel : meshRho p m P0 k₁ = ((2 ^ s : ℕ) : ℝ) * meshRho p m P0 k₂ :=
    meshRho_eq_mul_meshRho hk
  apply gridCoord_of_mem_cube hq_lt
  · rw [hρ_rel]
    have hq_lo' : ((c / 2 ^ s : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hq_lo
    calc ((c / 2 ^ s : ℕ) : ℝ) * (((2 ^ s : ℕ) : ℝ) * meshRho p m P0 k₂)
        = (((c / 2 ^ s : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) * meshRho p m P0 k₂ := by ring
      _ ≤ (c : ℝ) * meshRho p m P0 k₂ := mul_le_mul_of_nonneg_right hq_lo' (le_of_lt hρ)
      _ ≤ t := hlo
  · rw [hρ_rel]
    have hq_hi' : (c : ℝ) + 1 ≤ (((c / 2 ^ s : ℕ) : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ) := by
      exact_mod_cast hq_hi
    calc t < ((c : ℝ) + 1) * meshRho p m P0 k₂ := hhi
      _ ≤ ((((c / 2 ^ s : ℕ) : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ)) * meshRho p m P0 k₂ :=
          mul_le_mul_of_nonneg_right hq_hi' (le_of_lt hρ)
      _ = (((c / 2 ^ s : ℕ) : ℝ) + 1) * (((2 ^ s : ℕ) : ℝ) * meshRho p m P0 k₂) := by ring

private lemma mem_cube_subset_unitCube {d : ℕ} {p : ℝ} {m P0 k : ℕ}
    (c : Fin d → ℕ) (hc : ∀ j, c j < 2 ^ rhoExp p m P0 k)
    {x : Euc d}
    (hx : ∀ j : Fin d, (c j : ℝ) * meshRho p m P0 k < x j ∧
      x j < ((c j : ℝ) + 1) * meshRho p m P0 k) :
    x ∈ unitCube d := by
  intro j _
  have hρ : 0 < meshRho p m P0 k := meshRho_pos p m P0 k
  have hpow : ((2 ^ rhoExp p m P0 k : ℕ) : ℝ) * meshRho p m P0 k = 1 :=
    two_pow_mul_meshRho p m P0 k
  have h1 : ((c j : ℝ) + 1) ≤ ((2 ^ rhoExp p m P0 k : ℕ) : ℝ) := by
    have : c j + 1 ≤ 2 ^ rhoExp p m P0 k := hc j
    exact_mod_cast this
  constructor
  · exact lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hρ)) (hx j).1
  · calc x j < ((c j : ℝ) + 1) * meshRho p m P0 k := (hx j).2
      _ ≤ ((2 ^ rhoExp p m P0 k : ℕ) : ℝ) * meshRho p m P0 k :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hρ)
      _ = 1 := hpow

private lemma mem_cube_offGridLines {d : ℕ} {p : ℝ} {m P0 k : ℕ}
    (c : Fin d → ℕ) {x : Euc d}
    (hx : ∀ j : Fin d, (c j : ℝ) * meshRho p m P0 k < x j ∧
      x j < ((c j : ℝ) + 1) * meshRho p m P0 k) :
    OffGridLines d p m P0 k x := by
  intro j r hEq
  have hρ : 0 < meshRho p m P0 k := meshRho_pos p m P0 k
  have h1 : (c j : ℝ) < (r : ℝ) := by
    have := (hx j).1; rw [hEq] at this
    exact lt_of_mul_lt_mul_right this (le_of_lt hρ)
  have h2 : (r : ℝ) < (c j : ℝ) + 1 := by
    have := (hx j).2; rw [hEq] at this
    exact lt_of_mul_lt_mul_right this (le_of_lt hρ)
  have h1z : (c j : ℤ) < r := by exact_mod_cast h1
  have h2z : r < (c j : ℤ) + 1 := by exact_mod_cast h2
  omega

private lemma densityF_nonneg {d : ℕ} [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) (k : ℕ) (x : Euc d) :
    0 ≤ densityF d p m P0 ω k x := by
  induction k with
  | zero =>
    unfold densityF profileW
    split_ifs
    · positivity
    · exact le_rfl
  | succ k ih =>
    unfold densityF
    split_ifs <;> linarith

private lemma densityF_pos_prev {d : ℕ} [NeZero d] {p : ℝ} {m P0 k : ℕ}
    {ω : StageSampleSpace d p m P0} {x : Euc d}
    (h : 0 < densityF d p m P0 ω (k + 1) x) :
    0 < densityF d p m P0 ω k x := by
  unfold densityF at h
  split_ifs at h <;> linarith

private lemma bandSet_iff_of_same_cube {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m P0 : ℕ}
    (c : Fin d → ℕ) (hc : ∀ j, c j < 2 ^ rhoExp p m P0 m)
    {x y : Euc d}
    (hx : ∀ j : Fin d, (c j : ℝ) * meshRho p m P0 m < x j ∧
      x j < ((c j : ℝ) + 1) * meshRho p m P0 m)
    (hy : ∀ j : Fin d, (c j : ℝ) * meshRho p m P0 m < y j ∧
      y j < ((c j : ℝ) + 1) * meshRho p m P0 m)
    {a : ℕ} (ha : a ≤ m) :
    x ∈ bandSet d p m a ↔ y ∈ bandSet d p m a := by
  have hxQ : x ∈ unitCube d := mem_cube_subset_unitCube c hc hx
  have hyQ : y ∈ unitCube d := mem_cube_subset_unitCube c hc hy
  have hρ : 0 < meshRho p m P0 m := meshRho_pos p m P0 m
  have cmp_pt : ∀ (b : ℕ), b ≤ m →
      (bandPt p b < x 0 ↔ bandPt p b < y 0) ∧ (x 0 < bandPt p b ↔ y 0 < bandPt p b) := by
    intro b hb
    set B := 2 ^ (rhoExp p m P0 m - bandExp p b)
    have hB : bandPt p b = (B : ℝ) * meshRho p m P0 m := bandPt_eq_mul_meshRho hp hb
    have hlt_x : bandPt p b < x 0 ↔ B ≤ c 0 := by
      rw [hB]
      constructor
      · intro h
        have hlt : (B : ℝ) * meshRho p m P0 m < ((c 0 : ℝ) + 1) * meshRho p m P0 m :=
          lt_trans h (hx 0).2
        have hlt' : (B : ℝ) < (c 0 : ℝ) + 1 := lt_of_mul_lt_mul_right hlt (le_of_lt hρ)
        have hlt_nat : B < c 0 + 1 := by exact_mod_cast hlt'
        omega
      · intro h
        have hle : (B : ℝ) ≤ (c 0 : ℝ) := by exact_mod_cast h
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (le_of_lt hρ)) (hx 0).1
    have hlt_y : bandPt p b < y 0 ↔ B ≤ c 0 := by
      rw [hB]
      constructor
      · intro h
        have hlt : (B : ℝ) * meshRho p m P0 m < ((c 0 : ℝ) + 1) * meshRho p m P0 m :=
          lt_trans h (hy 0).2
        have hlt' : (B : ℝ) < (c 0 : ℝ) + 1 := lt_of_mul_lt_mul_right hlt (le_of_lt hρ)
        have hlt_nat : B < c 0 + 1 := by exact_mod_cast hlt'
        omega
      · intro h
        have hle : (B : ℝ) ≤ (c 0 : ℝ) := by exact_mod_cast h
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (le_of_lt hρ)) (hy 0).1
    have hgt_x : x 0 < bandPt p b ↔ c 0 < B := by
      rw [hB]
      constructor
      · intro h
        have hlt : (c 0 : ℝ) * meshRho p m P0 m < (B : ℝ) * meshRho p m P0 m :=
          lt_trans (hx 0).1 h
        have hlt' : (c 0 : ℝ) < (B : ℝ) := lt_of_mul_lt_mul_right hlt (le_of_lt hρ)
        exact_mod_cast hlt'
      · intro h
        have hle : (c 0 : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast h
        exact lt_of_lt_of_le (hx 0).2 (mul_le_mul_of_nonneg_right hle (le_of_lt hρ))
    have hgt_y : y 0 < bandPt p b ↔ c 0 < B := by
      rw [hB]
      constructor
      · intro h
        have hlt : (c 0 : ℝ) * meshRho p m P0 m < (B : ℝ) * meshRho p m P0 m :=
          lt_trans (hy 0).1 h
        have hlt' : (c 0 : ℝ) < (B : ℝ) := lt_of_mul_lt_mul_right hlt (le_of_lt hρ)
        exact_mod_cast hlt'
      · intro h
        have hle : (c 0 : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast h
        exact lt_of_lt_of_le (hy 0).2 (mul_le_mul_of_nonneg_right hle (le_of_lt hρ))
    exact ⟨hlt_x.trans hlt_y.symm, hgt_x.trans hgt_y.symm⟩
  unfold bandSet bandInterval
  simp only [Set.mem_ofPred_eq, hxQ, hyQ, true_and]
  split_ifs with hlt
  · simp only [Set.mem_Ioo]
    exact and_congr (cmp_pt (a + 1) (by omega)).1 (cmp_pt a ha).2
  · simp only [Set.mem_Ioo]
    have hx0 : 0 < x 0 := (hxQ 0 (Set.mem_univ _)).1
    have hy0 : 0 < y 0 := (hyQ 0 (Set.mem_univ _)).1
    exact and_congr (iff_of_true hx0 hy0) (cmp_pt m le_rfl).2

private lemma densityF_eq_on_cube {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m P0 : ℕ}
    (ω : StageSampleSpace d p m P0)
    (c : Fin d → ℕ) (hc : ∀ j, c j < 2 ^ rhoExp p m P0 m)
    {x y : Euc d}
    (hx : ∀ j : Fin d, (c j : ℝ) * meshRho p m P0 m < x j ∧
      x j < ((c j : ℝ) + 1) * meshRho p m P0 m)
    (hy : ∀ j : Fin d, (c j : ℝ) * meshRho p m P0 m < y j ∧
      y j < ((c j : ℝ) + 1) * meshRho p m P0 m)
    {k : ℕ} (hk : k ≤ m) :
    densityF d p m P0 ω k x = densityF d p m P0 ω k y := by
  have hgrid : ∀ r ≤ m, ∀ j : Fin d,
      gridCoord (rhoExp p m P0 r) (x j) = gridCoord (rhoExp p m P0 r) (y j) := by
    intro r hr j
    rw [gridCoord_refine hr (hc j) (le_of_lt (hx j).1) (hx j).2,
        gridCoord_refine hr (hc j) (le_of_lt (hy j).1) (hy j).2]
  have hband : ∀ a ≤ m, x ∈ bandSet d p m a ↔ y ∈ bandSet d p m a :=
    fun a ha => bandSet_iff_of_same_cube hp c hc hx hy ha
  have hbit : ∀ r : Fin m, bitAt d p m P0 ω r x = bitAt d p m P0 ω r y := by
    intro r
    have hpid : parentIdx d p m P0 (r.1 + 1) x = parentIdx d p m P0 (r.1 + 1) y := by
      unfold parentIdx
      dsimp only
      simp only [Nat.add_sub_cancel]
      have h0 := hgrid r.1 (by omega) 0
      split_ifs with hd h1d
      · ext; exact h0
      · apply Fin.ext; dsimp only; rw [h0, hgrid r.1 (by omega) ⟨1, h1d⟩]
      · apply Fin.ext; dsimp only; rw [h0]
    have hwp : localWordAndPos d p m P0 (r.1 + 1) x = localWordAndPos d p m P0 (r.1 + 1) y := by
      unfold localWordAndPos
      dsimp only
      have h0 := hgrid (r.1 + 1) (by omega) 0
      have h1 : (if h : 1 < d then gridCoord (rhoExp p m P0 (r.1 + 1)) (x ⟨1, h⟩) %
          2 ^ subdivExp p m P0 (r.1 + 1) else 0) =
          (if h : 1 < d then gridCoord (rhoExp p m P0 (r.1 + 1)) (y ⟨1, h⟩) %
          2 ^ subdivExp p m P0 (r.1 + 1) else 0) := by
        by_cases h1d : 1 < d
        · simp only [h1d, ↓reduceDIte]
          rw [hgrid (r.1 + 1) (by omega) ⟨1, h1d⟩]
        · simp only [h1d, ↓reduceDIte]
      simp only [h0, h1]
    unfold bitAt
    simp only [hpid, hwp]
  induction k with
  | zero =>
    unfold densityF profileW
    have hex : (∃ a ≤ m, x ∈ bandSet d p m a) ↔ (∃ a ≤ m, y ∈ bandSet d p m a) :=
      exists_congr (fun a => and_congr_right (fun ha => hband a ha))
    by_cases h : ∃ a ≤ m, x ∈ bandSet d p m a
    · have hy' : ∃ a ≤ m, y ∈ bandSet d p m a := hex.mp h
      simp only [h, hy', ↓reduceDIte]
      congr 1
      exact Nat.find_congr' (fun {a} => and_congr_right (fun ha => hband a ha))
    · have hy' : ¬ ∃ a ≤ m, y ∈ bandSet d p m a := fun h' => h (hex.mpr h')
      simp only [h, hy', ↓reduceDIte]
  | succ k ih =>
    have hlt : k < m := by omega
    have ih' := ih (by omega)
    unfold densityF
    simp only [hlt, ↓reduceDIte]
    have hex : (∃ a ≤ m, x ∈ bandSet d p m a) ↔ (∃ a ≤ m, y ∈ bandSet d p m a) :=
      exists_congr (fun a => and_congr_right (fun ha => hband a ha))
    by_cases h : ∃ a ≤ m, x ∈ bandSet d p m a
    · have hy' : ∃ a ≤ m, y ∈ bandSet d p m a := hex.mp h
      simp only [h, hy', ↓reduceDIte]
      have hfind : Nat.find h = Nat.find hy' :=
        Nat.find_congr' (fun {a} => and_congr_right (fun ha => hband a ha))
      rw [hfind, ih', hbit ⟨k, hlt⟩]
    · have hy' : ¬ ∃ a ≤ m, y ∈ bandSet d p m a := fun h' => h (hex.mpr h')
      simp only [h, hy', ↓reduceDIte]

/-! ### Part 2: Regularity Lemmas for `retainedR` and `envelopeOmega` -/

theorem retainedR_subset_unitCube
    (d : ℕ) [NeZero d] (p : ℝ) (m P0 : ℕ) (ω : StageSampleSpace d p m P0) :
    retainedR d p m P0 ω ⊆ unitCube d := by
  intro x hx
  rcases hx with ⟨hxQ, _⟩ | ⟨hxQ, _⟩ <;> exact hxQ

theorem retainedR_isOpen
    (d : ℕ) [NeZero d] (_hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (m : ℕ) (_hm : 1 ≤ m) (P0 : ℕ) (_hP0 : 2 ≤ P0) (ω : StageSampleSpace d p m P0) :
    IsOpen (retainedR d p m P0 ω) := by
  unfold retainedR
  apply IsOpen.union
  · rw [isOpen_iff_mem_nhds]
    intro x ⟨hxQ, hxOff, hxPos⟩
    set c : Fin d → ℕ := fun j => gridCoord (rhoExp p m P0 m) (x j)
    have hc : ∀ j, c j < 2 ^ rhoExp p m P0 m := fun j => gridCoord_lt _ _
    set U : Set (Euc d) := Set.pi Set.univ (fun j : Fin d =>
      Set.Ioo ((c j : ℝ) * meshRho p m P0 m) (((c j : ℝ) + 1) * meshRho p m P0 m))
    have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
    have hxU : x ∈ U := by
      intro j _
      have hmem := hxQ j (Set.mem_univ j)
      have hb := gridCoord_bounds (p := p) (m := m) (P0 := P0) (k := m)
        (le_of_lt hmem.1) hmem.2
      refine ⟨lt_of_le_of_ne hb.1 ?_, hb.2⟩
      intro hEq
      exact hxOff j (c j : ℤ) (by simpa [c] using hEq.symm)
    have hU_sub : U ⊆ {y ∈ unitCube d | OffGridLines d p m P0 m y ∧ 0 < densityF d p m P0 ω m y} := by
      intro y hy
      have hy' : ∀ j : Fin d, (c j : ℝ) * meshRho p m P0 m < y j ∧
          y j < ((c j : ℝ) + 1) * meshRho p m P0 m := fun j => hy j (Set.mem_univ j)
      have hx' : ∀ j : Fin d, (c j : ℝ) * meshRho p m P0 m < x j ∧
          x j < ((c j : ℝ) + 1) * meshRho p m P0 m := fun j => hxU j (Set.mem_univ j)
      refine ⟨mem_cube_subset_unitCube c hc hy', mem_cube_offGridLines c hy', ?_⟩
      rwa [← densityF_eq_on_cube hp ω c hc hx' hy' le_rfl]
    exact Filter.mem_of_superset (hU_open.mem_nhds hxU) hU_sub
  · have hQ_open : IsOpen (unitCube d) :=
      isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
    have hband_open : IsOpen {x : Euc d | x 0 ∈ bandInterval p m m} := by
      have : IsOpen (bandInterval p m m) := by
        unfold bandInterval; simp [isOpen_Ioo]
      exact this.preimage (continuous_apply 0)
    exact hQ_open.inter hband_open

private lemma exists_retained_right_d1 {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    {P0 : ℕ} (hP0 : 2 ≤ P0) (ω : StageSampleSpace 1 p m P0) :
    ∃ x ∈ retainedR 1 p m P0 ω, bandPt p m < x 0 := by
  have hsub : ∀ k : ℕ, 1 ≤ k → 2 ≤ subdivExp p m P0 k := by
    intro k hk
    unfold subdivExp rhoExp
    cases k with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, add_tsub_cancel_left]
        omega
      | succ r' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have hpow : 8 ^ (r' + 1) + 1 ≤ 8 ^ (r' + 2) := by
          have h1 : 1 ≤ 8 ^ (r' + 1) := Nat.one_le_pow _ _ (by norm_num)
          have h2 : 8 ^ (r' + 2) = 8 ^ (r' + 1) * 8 := pow_succ _ _
          omega
        have hmul : P0 * 8 ^ (r' + 1) + 2 ≤ P0 * 8 ^ (r' + 1 + 1) := by nlinarith
        omega
  have hclaim : ∀ k ≤ m, ∃ c : ℕ, c < 2 ^ rhoExp p m P0 k ∧
      bandPt p 1 ≤ (c : ℝ) * meshRho p m P0 k ∧
      ∀ x : Euc 1,
        (c : ℝ) * meshRho p m P0 k < x 0 →
        x 0 < ((c : ℝ) + 1) * meshRho p m P0 k →
        0 < densityF 1 p m P0 ω k x := by
    intro k hk
    induction k with
    | zero =>
      set M := 2 ^ rhoExp p m P0 0
      have hM_ge : 4 ≤ M := by
        have he0 : 2 ≤ rhoExp p m P0 0 := by
          unfold rhoExp
          simp only [↓reduceIte]
          exact le_trans (bandExp_one_ge_two hp) ((bandExp_strictMono hp).monotone hm)
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ rhoExp p m P0 0 := Nat.pow_le_pow_right (by norm_num) he0
      refine ⟨M - 1, by omega, ?_, ?_⟩
      · have hρ0 : meshRho p m P0 0 ≤ 1 / 4 := by
          change bandPt p m ≤ 1 / 4
          exact le_trans ((bandPt_strictAnti hp).antitone hm) (bandPt_one_le_quarter hp)
        have hMρ : (M : ℝ) * meshRho p m P0 0 = 1 := two_pow_mul_meshRho p m P0 0
        have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          have : 1 ≤ M := by omega
          simpa using Nat.cast_sub (R := ℝ) this
        rw [hcast, sub_mul, hMρ, one_mul]
        linarith [bandPt_one_le_quarter hp]
      · intro x hlo hhi
        have hMρ : (M : ℝ) * meshRho p m P0 0 = 1 := two_pow_mul_meshRho p m P0 0
        have hρ0 : 0 < meshRho p m P0 0 := meshRho_pos p m P0 0
        have hlt1 : x 0 < 1 := by
          have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
            have : 1 ≤ M := by omega
            rw [Nat.cast_sub this]; simp
          rw [hcast, hMρ] at hhi
          exact hhi
        have hgt_b1 : bandPt p 1 < x 0 := by
          have hρ0' : meshRho p m P0 0 ≤ 1 / 4 := by
            change bandPt p m ≤ 1 / 4
            exact le_trans ((bandPt_strictAnti hp).antitone hm) (bandPt_one_le_quarter hp)
          have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            have : 1 ≤ M := by omega
            simpa using Nat.cast_sub (R := ℝ) this
          rw [hcast, sub_mul, hMρ, one_mul] at hlo
          linarith [bandPt_one_le_quarter hp]
        have hxQ : x ∈ unitCube 1 := by
          intro j _; fin_cases j
          exact ⟨lt_trans (bandPt_pos p 1) hgt_b1, hlt1⟩
        have hxB0 : x ∈ bandSet 1 p m 0 := by
          refine ⟨hxQ, ?_⟩
          unfold bandInterval
          have h0m : 0 < m := by omega
          simp only [h0m, ↓reduceIte, bandPt_zero]
          exact ⟨hgt_b1, hlt1⟩
        unfold densityF profileW
        have hex : ∃ a ≤ m, x ∈ bandSet 1 p m a := ⟨0, Nat.zero_le m, hxB0⟩
        simp only [hex, ↓reduceDIte]
        positivity
    | succ k ih =>
      rcases ih (by omega) with ⟨c, hc_lt, hc_ge, hc_pos⟩
      set s := subdivExp p m P0 (k + 1)
      have hs2 : 2 ≤ s := hsub (k + 1) (by omega)
      have h4_le : 4 ≤ 2 ^ s := calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs2
      have hpid_lt : c < numParents 1 p m P0 (k + 1) := by
        simpa [numParents] using hc_lt
      set pid : Fin (numParents 1 p m P0 (k + 1)) := ⟨c, hpid_lt⟩
      have hW_pos : 0 < wordsPerParent 1 p m P0 (k + 1) := by
        unfold wordsPerParent; positivity
      set wid : Fin (wordsPerParent 1 p m P0 (k + 1)) := ⟨0, hW_pos⟩
      set slot : Fin 8 := ⟨(ω ⟨k, by omega⟩ pid wid).val % 8, Nat.mod_lt _ (by decide)⟩
      have hodd := (oddWordOfFin8 slot).2
      have hcard_pos : 0 < (Finset.univ.filter (fun i : Fin 4 => (oddWordOfFin8 slot).1 i = true)).card := by
        omega
      rcases Finset.card_pos.mp hcard_pos with ⟨pos, hpos_mem⟩
      have hpos_true : (oddWordOfFin8 slot).1 pos = true := (Finset.mem_filter.mp hpos_mem).2
      set c' := c * 2 ^ s + pos.1
      have he_le : rhoExp p m P0 k ≤ rhoExp p m P0 (k + 1) := rhoExp_mono (by omega)
      have hpow_eq : 2 ^ rhoExp p m P0 (k + 1) = 2 ^ rhoExp p m P0 k * 2 ^ s := by
        rw [← pow_add]
        congr 1
        unfold s subdivExp
        simp only [Nat.add_sub_cancel]
        omega
      have hc'_lt : c' < 2 ^ rhoExp p m P0 (k + 1) := by
        rw [hpow_eq]
        have hpos4 : pos.1 < 2 ^ s := lt_of_lt_of_le pos.2 h4_le
        have : (c + 1) * 2 ^ s ≤ 2 ^ rhoExp p m P0 k * 2 ^ s :=
          Nat.mul_le_mul_right _ hc_lt
        dsimp only [c']
        nlinarith
      have hρ_rel : meshRho p m P0 k = ((2 ^ s : ℕ) : ℝ) * meshRho p m P0 (k + 1) := by
        simpa [s, subdivExp] using meshRho_eq_mul_meshRho (p := p) (m := m) (P0 := P0)
          (k₁ := k) (k₂ := k + 1) (by omega)
      have hρ_pos : 0 < meshRho p m P0 (k + 1) := meshRho_pos p m P0 (k + 1)
      have hc'_ge : (c : ℝ) * meshRho p m P0 k ≤ (c' : ℝ) * meshRho p m P0 (k + 1) := by
        rw [hρ_rel]
        have h1 : (c * 2 ^ s : ℕ) ≤ c' := Nat.le_add_right _ _
        have h1' : (c : ℝ) * ((2 ^ s : ℕ) : ℝ) ≤ (c' : ℝ) := by exact_mod_cast h1
        calc (c : ℝ) * (((2 ^ s : ℕ) : ℝ) * meshRho p m P0 (k + 1))
            = ((c : ℝ) * ((2 ^ s : ℕ) : ℝ)) * meshRho p m P0 (k + 1) := by ring
          _ ≤ (c' : ℝ) * meshRho p m P0 (k + 1) := mul_le_mul_of_nonneg_right h1' (le_of_lt hρ_pos)
      have hc'_hi : ((c' : ℝ) + 1) * meshRho p m P0 (k + 1) ≤ ((c : ℝ) + 1) * meshRho p m P0 k := by
        rw [hρ_rel]
        have hpos4 : pos.1 + 1 ≤ 2 ^ s := lt_of_lt_of_le pos.2 h4_le
        have h1 : c' + 1 ≤ (c + 1) * 2 ^ s := by dsimp only [c']; nlinarith
        have h1' : (c' : ℝ) + 1 ≤ ((c : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast h1
        calc ((c' : ℝ) + 1) * meshRho p m P0 (k + 1)
            ≤ (((c : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ)) * meshRho p m P0 (k + 1) :=
              mul_le_mul_of_nonneg_right h1' (le_of_lt hρ_pos)
          _ = ((c : ℝ) + 1) * (((2 ^ s : ℕ) : ℝ) * meshRho p m P0 (k + 1)) := by ring
      refine ⟨c', hc'_lt, le_trans hc_ge hc'_ge, ?_⟩
      intro x hlo hhi
      have hx_in_parent_lo : (c : ℝ) * meshRho p m P0 k < x 0 := lt_of_le_of_lt hc'_ge hlo
      have hx_in_parent_hi : x 0 < ((c : ℝ) + 1) * meshRho p m P0 k := lt_of_lt_of_le hhi hc'_hi
      have hFk_pos : 0 < densityF 1 p m P0 ω k x := hc_pos x hx_in_parent_lo hx_in_parent_hi
      have hxQ : x ∈ unitCube 1 :=
        mem_cube_subset_unitCube (fun _ => c') (fun _ => hc'_lt) (fun j => by fin_cases j; exact ⟨hlo, hhi⟩)
      have hxB0 : x ∈ bandSet 1 p m 0 := by
        refine ⟨hxQ, ?_⟩
        unfold bandInterval
        have h0m : 0 < m := by omega
        simp only [h0m, ↓reduceIte, bandPt_zero]
        exact ⟨lt_of_le_of_lt (le_trans hc_ge hc'_ge) hlo, (hxQ 0 (Set.mem_univ _)).2⟩
      have hex : ∃ a ≤ m, x ∈ bandSet 1 p m a := ⟨0, Nat.zero_le m, hxB0⟩
      have hfind0 : Nat.find hex = 0 := by
        have hle : Nat.find hex ≤ 0 := Nat.find_min' hex ⟨Nat.zero_le m, hxB0⟩
        omega
      have hgc_k : gridCoord (rhoExp p m P0 k) (x 0) = c :=
        gridCoord_of_mem_cube hc_lt (le_of_lt hx_in_parent_lo) hx_in_parent_hi
      have hgc_k1 : gridCoord (rhoExp p m P0 (k + 1)) (x 0) = c' :=
        gridCoord_of_mem_cube hc'_lt (le_of_lt hlo) hhi
      have hpid_eq : parentIdx 1 p m P0 (k + 1) x = pid := by
        unfold parentIdx
        simp only [Nat.add_sub_cancel, ↓reduceDIte]
        ext; exact hgc_k
      have hmod : c' % 2 ^ s = pos.1 := by
        have hpos4 : pos.1 < 2 ^ s := lt_of_lt_of_le pos.2 h4_le
        dsimp only [c']
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hpos4]
      have hwp_eq : localWordAndPos 1 p m P0 (k + 1) x = (wid, pos) := by
        unfold localWordAndPos
        dsimp only
        simp only [↓reduceIte]
        have hmod' : c' % 2 ^ subdivExp p m P0 (k + 1) = pos.1 := hmod
        have hdiv0 : pos.1 / 4 = 0 := Nat.div_eq_of_lt pos.2
        have hmod4 : pos.1 % 4 = pos.1 := Nat.mod_eq_of_lt pos.2
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only [wid]
          rw [hgc_k1, hmod', hdiv0, Nat.zero_mod]
        · dsimp only
          rw [hgc_k1, hmod', hmod4]
      have hbit_eq : bitAt 1 p m P0 ω ⟨k, by omega⟩ x = true := by
        unfold bitAt
        simp only [hpid_eq, hwp_eq]
        exact hpos_true
      unfold densityF
      have hkm' : k < m := by omega
      have hnot : ¬ k + 1 ≤ 0 := by omega
      simp only [hkm', hex, ↓reduceDIte, hfind0, hnot, ↓reduceIte, hbit_eq]
      linarith
  rcases hclaim m le_rfl with ⟨c, hc_lt, hc_ge, hc_pos⟩
  set x : Euc 1 := fun _ => ((c : ℝ) + 1 / 2) * meshRho p m P0 m
  have hρ : 0 < meshRho p m P0 m := meshRho_pos p m P0 m
  have hx_lo : (c : ℝ) * meshRho p m P0 m < x 0 := by dsimp [x]; nlinarith
  have hx_hi : x 0 < ((c : ℝ) + 1) * meshRho p m P0 m := by dsimp [x]; nlinarith
  have hx_cube : ∀ j : Fin 1, (c : ℝ) * meshRho p m P0 m < x j ∧
      x j < ((c : ℝ) + 1) * meshRho p m P0 m := fun j => by fin_cases j; exact ⟨hx_lo, hx_hi⟩
  refine ⟨x, Or.inl ⟨mem_cube_subset_unitCube (fun _ => c) (fun _ => hc_lt) hx_cube,
    mem_cube_offGridLines (fun _ => c) hx_cube, hc_pos x hx_lo hx_hi⟩, ?_⟩
  have hbm_le_b1 : bandPt p m ≤ bandPt p 1 := (bandPt_strictAnti hp).antitone hm
  linarith

theorem retainedR_d1_disconnected_intervals
    (p : ℝ) (hp : 1 < p) (m : ℕ) (hm : 1 ≤ m) (P0 : ℕ) (hP0 : 2 ≤ P0)
    (ω : StageSampleSpace 1 p m P0) :
    IsDisconnectedFiniteUnionOpenIntervals (retainedR 1 p m P0 ω) ∧
      (retainedR 1 p m P0 ω).Nonempty := by
  have hx_left : (fun _ : Fin 1 => bandPt p m / 2) ∈ retainedR 1 p m P0 ω := by
    apply Or.inr
    refine ⟨?_, ?_⟩
    · intro j _; fin_cases j
      have hpos := bandPt_pos p m
      have hle := bandPt_le_one p m
      exact ⟨by linarith, by linarith⟩
    · unfold bandInterval
      simp only [lt_self_iff_false, ↓reduceIte, Set.mem_Ioo]
      have hpos := bandPt_pos p m
      exact ⟨by linarith, by linarith⟩
  refine ⟨⟨?_, ?_⟩, ⟨_, hx_left⟩⟩
  · set M := 2 ^ rhoExp p m P0 m
    set ρ := meshRho p m P0 m
    have hρ : 0 < ρ := meshRho_pos p m P0 m
    set mid : Fin M → Euc 1 := fun c _ => ((c.1 : ℝ) + 1 / 2) * ρ
    set activeCubes : Finset (Fin M) :=
      Finset.univ.filter (fun c : Fin M => 0 < densityF 1 p m P0 ω m (mid c))
    set I : Finset (ℝ × ℝ) :=
      insert ((0 : ℝ), bandPt p m)
        (activeCubes.image (fun c : Fin M => ((c.1 : ℝ) * ρ, ((c.1 : ℝ) + 1) * ρ)))
    refine ⟨I, ?_, ?_⟩
    · intro ab hab
      rcases Finset.mem_insert.mp hab with rfl | hmem
      · exact bandPt_pos p m
      · rcases Finset.mem_image.mp hmem with ⟨c, _, rfl⟩
        nlinarith
    · ext x
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro hx
        rcases hx with ⟨hxQ, hxOff, hxPos⟩ | ⟨hxQ, hxBand⟩
        · set c : Fin M := ⟨gridCoord (rhoExp p m P0 m) (x 0), gridCoord_lt _ _⟩
          have hmem0 := hxQ 0 (Set.mem_univ 0)
          have hb := gridCoord_bounds (p := p) (m := m) (P0 := P0) (k := m)
            (le_of_lt hmem0.1) hmem0.2
          have hx_lo : (c.1 : ℝ) * ρ < x 0 := by
            refine lt_of_le_of_ne hb.1 ?_
            intro hEq
            exact hxOff 0 (c.1 : ℤ) (by simpa [c, ρ] using hEq.symm)
          have hx_hi : x 0 < ((c.1 : ℝ) + 1) * ρ := hb.2
          have hx_cube : ∀ j : Fin 1, (c.1 : ℝ) * ρ < x j ∧ x j < ((c.1 : ℝ) + 1) * ρ :=
            fun j => by fin_cases j; exact ⟨hx_lo, hx_hi⟩
          have hmid_cube : ∀ j : Fin 1, (c.1 : ℝ) * ρ < mid c j ∧ mid c j < ((c.1 : ℝ) + 1) * ρ :=
            fun j => by fin_cases j; dsimp [mid]; constructor <;> nlinarith
          have hmid_pos : 0 < densityF 1 p m P0 ω m (mid c) := by
            rwa [← densityF_eq_on_cube hp ω (fun _ => c.1) (fun _ => c.2) hx_cube hmid_cube le_rfl]
          refine ⟨((c.1 : ℝ) * ρ, ((c.1 : ℝ) + 1) * ρ), ?_, hx_lo, hx_hi⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hmid_pos⟩, rfl⟩)
        · refine ⟨(0, bandPt p m), Finset.mem_insert_self _ _, ?_⟩
          unfold bandInterval at hxBand
          simpa using hxBand
      · rintro ⟨ab, hab, hlo, hhi⟩
        rcases Finset.mem_insert.mp hab with rfl | hmem
        · apply Or.inr
          refine ⟨?_, ?_⟩
          · intro j _; fin_cases j
            exact ⟨hlo, lt_of_lt_of_le hhi (bandPt_le_one p m)⟩
          · unfold bandInterval; simpa using And.intro hlo hhi
        · rcases Finset.mem_image.mp hmem with ⟨c, hc_mem, rfl⟩
          have hmid_pos : 0 < densityF 1 p m P0 ω m (mid c) := (Finset.mem_filter.mp hc_mem).2
          have hx_cube : ∀ j : Fin 1, (c.1 : ℝ) * ρ < x j ∧ x j < ((c.1 : ℝ) + 1) * ρ :=
            fun j => by fin_cases j; exact ⟨hlo, hhi⟩
          have hmid_cube : ∀ j : Fin 1, (c.1 : ℝ) * ρ < mid c j ∧ mid c j < ((c.1 : ℝ) + 1) * ρ :=
            fun j => by fin_cases j; dsimp [mid]; constructor <;> nlinarith
          apply Or.inl
          refine ⟨mem_cube_subset_unitCube (fun _ => c.1) (fun _ => c.2) hx_cube,
            mem_cube_offGridLines (fun _ => c.1) hx_cube, ?_⟩
          rwa [densityF_eq_on_cube hp ω (fun _ => c.1) (fun _ => c.2) hx_cube hmid_cube le_rfl]
  · intro hconn
    rcases exists_retained_right_d1 hp hm hP0 ω with ⟨x_right, hx_right, hx_right_gt⟩
    have hpre := hconn.isPreconnected
    set U := {x : Euc 1 | x 0 < bandPt p m}
    set V := {x : Euc 1 | bandPt p m < x 0}
    have hU_open : IsOpen U := isOpen_Iio.preimage (continuous_apply 0)
    have hV_open : IsOpen V := isOpen_Ioi.preimage (continuous_apply 0)
    have hcover : retainedR 1 p m P0 ω ⊆ U ∪ V := by
      intro x hx
      by_cases hlt : x 0 < bandPt p m
      · exact Or.inl hlt
      · by_cases hgt : bandPt p m < x 0
        · exact Or.inr hgt
        · have heq : x 0 = bandPt p m := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          exfalso
          rcases hx with ⟨_, hxOff, _⟩ | ⟨_, hxBand⟩
          · rw [bandPt_eq_mul_meshRho hp (k := m) le_rfl] at heq
            exact hxOff 0 (2 ^ (rhoExp p m P0 m - bandExp p m) : ℕ) (by simpa using heq)
          · unfold bandInterval at hxBand
            simp only [lt_self_iff_false, ↓reduceIte, Set.mem_Ioo] at hxBand
            linarith [hxBand.2]
    have hU_ne : (retainedR 1 p m P0 ω ∩ U).Nonempty :=
      ⟨fun _ => bandPt p m / 2, hx_left, by dsimp [U]; linarith [bandPt_pos p m]⟩
    have hV_ne : (retainedR 1 p m P0 ω ∩ V).Nonempty := ⟨x_right, hx_right, hx_right_gt⟩
    rcases hpre U V hU_open hV_open hcover hU_ne hV_ne with ⟨z, _, hzU, hzV⟩
    dsimp only [U, V, Set.mem_ofPred_eq] at hzU hzV
    linarith

private lemma joinedIn_of_convex {s : Set (Euc 2)} (hs : Convex ℝ s) {x y : Euc 2}
    (hx : x ∈ s) (hy : y ∈ s) : JoinedIn s x y :=
  (hs.isPathConnected ⟨x, hx⟩).joinedIn x hx y hy

private lemma joinedIn_segment {s : Set (Euc 2)} {x y : Euc 2}
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (fun j => (1 - t) * x j + t * y j) ∈ s) :
    JoinedIn s x y := by
  refine ⟨{
    toFun := fun t => fun j => (1 - (t : ℝ)) * x j + (t : ℝ) * y j
    continuous_toFun := by
      refine continuous_pi (fun j => ?_)
      exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    source' := by ext j; simp
    target' := by ext j; simp
  }, ?_⟩
  intro t
  exact hseg t.1 t.2.1 t.2.2

private lemma planarSkeleton_isPathConnected {p : ℝ} {m P0 : ℕ}
    (ω : StageSampleSpace 2 p m P0) :
    IsPathConnected (planarSkeleton p m P0 ω) := by
  set Γ := planarSkeleton p m P0 ω
  have h0_mem : (0 : Euc 2) ∈ Γ := by
    refine ⟨fun _ => ⟨le_rfl, zero_le_one⟩, Or.inl ⟨0, 0, by simp⟩⟩
  have hcoord0_joined : ∀ x : Euc 2, (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
      (∃ j : Fin 2, ∃ r : ℤ, x j = (r : ℝ) * meshRho p m P0 0) →
      JoinedIn Γ x 0 := by
    intro x hx01 ⟨j, r, hjr⟩
    have hx_mem : x ∈ Γ := ⟨hx01, Or.inl ⟨j, r, hjr⟩⟩
    fin_cases j
    · set x1 : Euc 2 := fun i => if i = 0 then x 0 else 0
      have hseg1 : JoinedIn Γ x x1 := by
        apply joinedIn_segment
        intro t ht0 ht1
        refine ⟨fun i => ?_, Or.inl ⟨0, r, ?_⟩⟩
        · fin_cases i
          · simp [x1]; constructor <;> nlinarith [(hx01 0).1, (hx01 0).2]
          · simp [x1]; constructor <;> nlinarith [(hx01 1).1, (hx01 1).2]
        · simp only [x1, ↓reduceIte]
          calc (1 - t) * x 0 + t * x 0 = x 0 := by ring
            _ = (r : ℝ) * meshRho p m P0 0 := hjr
      have hseg2 : JoinedIn Γ x1 0 := by
        apply joinedIn_segment
        intro t ht0 ht1
        refine ⟨fun i => ?_, Or.inl ⟨1, 0, ?_⟩⟩
        · fin_cases i
          · simp [x1]; constructor <;> nlinarith [(hx01 0).1, (hx01 0).2]
          · simp [x1]
        · simp [x1]
      exact hseg1.trans hseg2
    · set x1 : Euc 2 := fun i => if i = 1 then x 1 else 0
      have hseg1 : JoinedIn Γ x x1 := by
        apply joinedIn_segment
        intro t ht0 ht1
        refine ⟨fun i => ?_, Or.inl ⟨1, r, ?_⟩⟩
        · fin_cases i
          · simp [x1]; constructor <;> nlinarith [(hx01 0).1, (hx01 0).2]
          · simp [x1]; constructor <;> nlinarith [(hx01 1).1, (hx01 1).2]
        · simp only [x1, ↓reduceIte]
          calc (1 - t) * x 1 + t * x 1 = x 1 := by ring
            _ = (r : ℝ) * meshRho p m P0 0 := hjr
      have hseg2 : JoinedIn Γ x1 0 := by
        apply joinedIn_segment
        intro t ht0 ht1
        refine ⟨fun i => ?_, Or.inl ⟨0, 0, ?_⟩⟩
        · fin_cases i
          · simp [x1]
          · simp [x1]; constructor <;> nlinarith [(hx01 1).1, (hx01 1).2]
        · simp [x1]
      exact hseg1.trans hseg2
  have hdepth_joined : ∀ k : ℕ, k ≤ m → ∀ x : Euc 2,
      (∀ j : Fin 2, 0 ≤ x j ∧ x j ≤ 1) →
      (1 ≤ k ∧ (∃ j : Fin 2, ∃ r : ℤ, x j = (r : ℝ) * meshRho p m P0 k) ∧
        ∃ y ∈ unitCube 2, OffGridLines 2 p m P0 (k - 1) y ∧
          0 < densityF 2 p m P0 ω (k - 1) y ∧
          ∀ j : Fin 2,
            (gridCoord (rhoExp p m P0 (k - 1)) (y j) : ℝ) * meshRho p m P0 (k - 1) ≤ x j ∧
            x j ≤ ((gridCoord (rhoExp p m P0 (k - 1)) (y j) : ℝ) + 1) * meshRho p m P0 (k - 1)) →
      JoinedIn Γ x 0 := by
    intro k
    induction k with
    | zero => intro _ _ _ h; omega
    | succ k' ih =>
      intro hk x hx01 ⟨_, ⟨j, r, hjr⟩, y, hyQ, hyOff, hyPos, hyBox⟩
      simp only [Nat.add_sub_cancel] at hyOff hyPos hyBox
      set c : Fin 2 → ℕ := fun i => gridCoord (rhoExp p m P0 k') (y i)
      set j' : Fin 2 := if j = 0 then 1 else 0
      have hj'_ne : j' ≠ j := by fin_cases j <;> decide
      set x' : Euc 2 := fun i => if i = j then x j else (c i : ℝ) * meshRho p m P0 k'
      have hx'_01 : ∀ i : Fin 2, 0 ≤ x' i ∧ x' i ≤ 1 := by
        intro i
        by_cases hij : i = j
        · simp only [x', hij, ↓reduceIte]; exact hx01 j
        · simp only [x', hij, ↓reduceIte]
          have hρ : 0 < meshRho p m P0 k' := meshRho_pos p m P0 k'
          have hci : c i < 2 ^ rhoExp p m P0 k' := gridCoord_lt _ _
          have hle1 : (c i : ℝ) ≤ ((2 ^ rhoExp p m P0 k' : ℕ) : ℝ) := by exact_mod_cast le_of_lt hci
          refine ⟨mul_nonneg (Nat.cast_nonneg _) (le_of_lt hρ), ?_⟩
          calc (c i : ℝ) * meshRho p m P0 k'
              ≤ ((2 ^ rhoExp p m P0 k' : ℕ) : ℝ) * meshRho p m P0 k' :=
                mul_le_mul_of_nonneg_right hle1 (le_of_lt hρ)
            _ = 1 := two_pow_mul_meshRho p m P0 k'
      have hseg : JoinedIn Γ x x' := by
        apply joinedIn_segment
        intro t ht0 ht1
        refine ⟨fun i => ⟨by nlinarith [(hx01 i).1, (hx'_01 i).1],
          by nlinarith [(hx01 i).2, (hx'_01 i).2]⟩, ?_⟩
        refine Or.inr ⟨k' + 1, by omega, hk, ⟨j, r, ?_⟩, y, hyQ, ?_, ?_, ?_⟩
        · simp only [x', ↓reduceIte]
          calc (1 - t) * x j + t * x j = x j := by ring
            _ = (r : ℝ) * meshRho p m P0 (k' + 1) := hjr
        · simpa using hyOff
        · simpa using hyPos
        · intro i
          simp only [Nat.add_sub_cancel]
          have hlo_x := (hyBox i).1
          have hhi_x := (hyBox i).2
          have hlo_x' : (c i : ℝ) * meshRho p m P0 k' ≤ x' i := by
            rcases eq_or_ne i j with rfl | hij
            · simp only [x', ↓reduceIte]; exact hlo_x
            · simp only [x', hij, ↓reduceIte]; exact le_rfl
          have hhi_x' : x' i ≤ ((c i : ℝ) + 1) * meshRho p m P0 k' := by
            rcases eq_or_ne i j with rfl | hij
            · simp only [x', ↓reduceIte]; exact hhi_x
            · simp only [x', hij, ↓reduceIte]
              have hρ := meshRho_pos p m P0 k'
              nlinarith
          exact ⟨by nlinarith, by nlinarith⟩
      have hx'_grid : x' j' = ((c j' : ℤ) : ℝ) * meshRho p m P0 k' := by
        simp [x', hj'_ne]
      cases k' with
      | zero =>
        exact hseg.trans (hcoord0_joined x' hx'_01 ⟨j', (c j' : ℤ), hx'_grid⟩)
      | succ k'' =>
        have hyBox_prev : ∀ i : Fin 2,
            (gridCoord (rhoExp p m P0 k'') (y i) : ℝ) * meshRho p m P0 k'' ≤ x' i ∧
            x' i ≤ ((gridCoord (rhoExp p m P0 k'') (y i) : ℝ) + 1) * meshRho p m P0 k'' := by
          intro i
          have hyi := hyQ i (Set.mem_univ i)
          have hbi := gridCoord_bounds (p := p) (m := m) (P0 := P0) (k := k'' + 1)
            (le_of_lt hyi.1) hyi.2
          have hci_lt : c i < 2 ^ rhoExp p m P0 (k'' + 1) := gridCoord_lt _ _
          have href := gridCoord_refine (p := p) (m := m) (P0 := P0)
            (k₁ := k'') (k₂ := k'' + 1) (by omega) hci_lt hbi.1 hbi.2
          set s := rhoExp p m P0 (k'' + 1) - rhoExp p m P0 k''
          have h2s : 0 < 2 ^ s := by positivity
          have hρ_rel := meshRho_eq_mul_meshRho (p := p) (m := m) (P0 := P0)
            (k₁ := k'') (k₂ := k'' + 1) (by omega)
          have hρ_pos : 0 < meshRho p m P0 (k'' + 1) := meshRho_pos p m P0 (k'' + 1)
          have hlo_x' : (c i : ℝ) * meshRho p m P0 (k'' + 1) ≤ x' i := by
            rcases eq_or_ne i j with rfl | hij
            · simp only [x', ↓reduceIte]; exact (hyBox i).1
            · simp only [x', hij, ↓reduceIte]; exact le_rfl
          have hhi_x' : x' i ≤ ((c i : ℝ) + 1) * meshRho p m P0 (k'' + 1) := by
            rcases eq_or_ne i j with rfl | hij
            · simp only [x', ↓reduceIte]; exact (hyBox i).2
            · simp only [x', hij, ↓reduceIte]; nlinarith
          rw [href, hρ_rel]
          have hdiv_lo : ((c i / 2 ^ s : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) ≤ (c i : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self (c i) (2 ^ s)
          have hdiv_hi : (c i : ℝ) + 1 ≤ (((c i / 2 ^ s : ℕ) : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ) := by
            have := Nat.lt_div_mul_add h2s (a := c i)
            have : c i + 1 ≤ (c i / 2 ^ s + 1) * 2 ^ s := by nlinarith
            exact_mod_cast this
          constructor
          · calc ((c i / 2 ^ s : ℕ) : ℝ) * (((2 ^ s : ℕ) : ℝ) * meshRho p m P0 (k'' + 1))
                = (((c i / 2 ^ s : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) * meshRho p m P0 (k'' + 1) := by ring
              _ ≤ (c i : ℝ) * meshRho p m P0 (k'' + 1) :=
                  mul_le_mul_of_nonneg_right hdiv_lo (le_of_lt hρ_pos)
              _ ≤ x' i := hlo_x'
          · calc x' i ≤ ((c i : ℝ) + 1) * meshRho p m P0 (k'' + 1) := hhi_x'
              _ ≤ ((((c i / 2 ^ s : ℕ) : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ)) * meshRho p m P0 (k'' + 1) :=
                  mul_le_mul_of_nonneg_right hdiv_hi (le_of_lt hρ_pos)
              _ = (((c i / 2 ^ s : ℕ) : ℝ) + 1) * (((2 ^ s : ℕ) : ℝ) * meshRho p m P0 (k'' + 1)) := by ring
        have hprev : JoinedIn Γ x' 0 := ih (by omega) x' hx'_01
          ⟨by omega, ⟨j', (c j' : ℤ), hx'_grid⟩, y, hyQ,
            offGridLines_mono (by omega) hyOff, densityF_pos_prev hyPos,
            by simpa using hyBox_prev⟩
        exact hseg.trans hprev
  refine ⟨0, h0_mem, fun x hx => ?_⟩
  rcases hx with ⟨hx01, h0 | ⟨k, hk1, hkm, hgrid, hrest⟩⟩
  · exact (hcoord0_joined x hx01 h0).symm
  · exact (hdepth_joined k hkm x hx01 ⟨hk1, hgrid, hrest⟩).symm

theorem envelopeOmega_d2_regular
    (p : ℝ) (hp : 1 < p) (m : ℕ) (hm : 1 ≤ m) (R : StageRealization 2 p m) :
    R.Omega ⊆ unitCube 2 ∧ IsOpen R.Omega ∧ Bornology.IsBounded R.Omega ∧
      IsConnected R.Omega ∧ R.Omega.Nonempty := by
  have hOm_eq : R.Omega = retainedR 2 p m R.P0 R.ω ∪
      {z ∈ unitCube 2 | ∃ y ∈ planarSkeleton p m R.P0 R.ω, dist z y < R.zeta} := by
    unfold StageRealization.Omega envelopeOmega
    simp
  set Γ := planarSkeleton p m R.P0 R.ω
  set UΓ := {z ∈ unitCube 2 | ∃ y ∈ Γ, dist z y < R.zeta}
  have hsubQ : R.Omega ⊆ unitCube 2 := by
    rw [hOm_eq]
    refine Set.union_subset (retainedR_subset_unitCube 2 p m R.P0 R.ω) (fun z hz => hz.1)
  have hopen : IsOpen R.Omega := by
    rw [hOm_eq]
    refine (retainedR_isOpen 2 (Or.inr rfl) p hp m hm R.P0 R.hP0 R.ω).union ?_
    have hQ_open : IsOpen (unitCube 2) :=
      isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
    have hball_open : IsOpen (⋃ y ∈ Γ, Metric.ball y R.zeta) :=
      isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
    have hUΓ_eq : UΓ = unitCube 2 ∩ ⋃ y ∈ Γ, Metric.ball y R.zeta := by
      ext z; simp [UΓ, Metric.mem_ball]
    rw [hUΓ_eq]
    exact hQ_open.inter hball_open
  have hbdd : Bornology.IsBounded R.Omega := by
    refine (Metric.isBounded_closedBall (x := (0 : Euc 2)) (r := 1)).subset ?_
    intro z hz
    have hzQ := hsubQ hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hj := hzQ j (Set.mem_univ j)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hj.1], le_of_lt hj.2⟩
  have hne : R.Omega.Nonempty := by
    refine ⟨fun _ => bandPt p m / 2, ?_⟩
    rw [hOm_eq]
    apply Or.inl; apply Or.inr
    refine ⟨fun j _ => ⟨by linarith [bandPt_pos p m], by linarith [bandPt_pos p m, bandPt_le_one p m]⟩, ?_⟩
    unfold bandInterval
    simp only [lt_self_iff_false, ↓reduceIte, Set.mem_Ioo]
    exact ⟨by linarith [bandPt_pos p m], by linarith [bandPt_pos p m]⟩
  have hconn : IsConnected R.Omega := by
    -- Shrink map sending `[0,1]^2` into `unitCube 2` within `< R.zeta`.
    set ε := min R.zeta (1 / 2 : ℝ)
    have hε_pos : 0 < ε := lt_min R.hzeta_pos (by norm_num)
    have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
    have hε_le_zeta : ε ≤ R.zeta := min_le_left _ _
    set shrink : Euc 2 → Euc 2 := fun y j => (1 - ε) * y j + ε * (1 / 2)
    have hshrink_cont : Continuous shrink :=
      continuous_pi (fun j => ((continuous_const.mul (continuous_apply j)).add continuous_const))
    have hshrink_mem_Q : ∀ y : Euc 2, (∀ j, 0 ≤ y j ∧ y j ≤ 1) → shrink y ∈ unitCube 2 := by
      intro y hy j _
      dsimp only [shrink]
      exact ⟨by nlinarith [(hy j).1], by nlinarith [(hy j).2]⟩
    have hshrink_dist : ∀ y : Euc 2, (∀ j, 0 ≤ y j ∧ y j ≤ 1) → dist (shrink y) y < R.zeta := by
      intro y hy
      rw [dist_pi_lt_iff R.hzeta_pos]
      intro j
      rw [Real.dist_eq]
      have hEq : shrink y j - y j = ε * (1 / 2 - y j) := by dsimp [shrink]; ring
      rw [hEq, abs_mul, abs_of_pos hε_pos]
      have habs : |1 / 2 - y j| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith [(hy j).1, (hy j).2]
      nlinarith
    have hshrink_UΓ : ∀ y ∈ Γ, shrink y ∈ UΓ := fun y hy =>
      ⟨hshrink_mem_Q y hy.1, y, hy, hshrink_dist y hy.1⟩
    have h0_Γ : (0 : Euc 2) ∈ Γ := ⟨fun _ => ⟨le_rfl, zero_le_one⟩, Or.inl ⟨0, 0, by simp⟩⟩
    set base := shrink 0
    have hbase_mem : base ∈ R.Omega := by
      rw [hOm_eq]; exact Or.inr (hshrink_UΓ 0 h0_Γ)
    have hUΓ_joined : ∀ z ∈ UΓ, JoinedIn R.Omega z base := by
      rintro z ⟨hzQ, y, hyΓ, hzy⟩
      have hBy_conv : Convex ℝ (unitCube 2 ∩ Metric.ball y R.zeta) := by
        have hQ_conv : Convex ℝ (unitCube 2) :=
          convex_pi (fun _ _ => convex_Ioo 0 1)
        exact hQ_conv.inter (convex_ball y R.zeta)
      have hBy_sub : unitCube 2 ∩ Metric.ball y R.zeta ⊆ R.Omega := by
        intro w ⟨hwQ, hwy⟩
        rw [hOm_eq]
        exact Or.inr ⟨hwQ, y, hyΓ, hwy⟩
      have h1 : JoinedIn R.Omega z (shrink y) :=
        (joinedIn_of_convex hBy_conv ⟨hzQ, hzy⟩
          ⟨hshrink_mem_Q y hyΓ.1, hshrink_dist y hyΓ.1⟩).mono hBy_sub
      have hΓ_path : JoinedIn Γ y 0 :=
        (planarSkeleton_isPathConnected R.ω).joinedIn y hyΓ 0 h0_Γ
      have h2 : JoinedIn R.Omega (shrink y) base := by
        rcases hΓ_path with ⟨γ, hγ⟩
        refine ⟨γ.map hshrink_cont, fun t => ?_⟩
        rw [hOm_eq]
        exact Or.inr (hshrink_UΓ (γ t) (hγ t))
      exact h1.trans h2
    have hpath : IsPathConnected R.Omega := by
      refine ⟨base, hbase_mem, fun z hz => ?_⟩
      rw [hOm_eq] at hz
      rcases hz with hzR | hzUΓ
      · rcases hzR with ⟨hzQ, hzOff, hzPos⟩ | hzBand
        · -- `z` lies in a retained depth-`m` open cube `U_z ⊆ retainedR ⊆ R.Omega`.
          set c : Fin 2 → ℕ := fun j => gridCoord (rhoExp p m R.P0 m) (z j)
          have hc : ∀ j, c j < 2 ^ rhoExp p m R.P0 m := fun j => gridCoord_lt _ _
          set ρ := meshRho p m R.P0 m
          have hρ : 0 < ρ := meshRho_pos p m R.P0 m
          set Uz : Set (Euc 2) := Set.pi Set.univ (fun j : Fin 2 =>
            Set.Ioo ((c j : ℝ) * ρ) (((c j : ℝ) + 1) * ρ))
          have hzUz : z ∈ Uz := by
            intro j _
            have hmem := hzQ j (Set.mem_univ j)
            have hb := gridCoord_bounds (p := p) (m := m) (P0 := R.P0) (k := m)
              (le_of_lt hmem.1) hmem.2
            refine ⟨lt_of_le_of_ne hb.1 ?_, hb.2⟩
            intro hEq
            exact hzOff j (c j : ℤ) (by simpa [c, ρ] using hEq.symm)
          have hUz_sub : Uz ⊆ R.Omega := by
            intro w hw
            rw [hOm_eq]; apply Or.inl; apply Or.inl
            have hw' : ∀ j : Fin 2, (c j : ℝ) * ρ < w j ∧ w j < ((c j : ℝ) + 1) * ρ :=
              fun j => hw j (Set.mem_univ j)
            have hz' : ∀ j : Fin 2, (c j : ℝ) * ρ < z j ∧ z j < ((c j : ℝ) + 1) * ρ :=
              fun j => hzUz j (Set.mem_univ j)
            refine ⟨mem_cube_subset_unitCube c hc hw', mem_cube_offGridLines c hw', ?_⟩
            rwa [← densityF_eq_on_cube hp R.ω c hc hz' hw' le_rfl]
          set ybd : Euc 2 := fun j => if j = 0 then (c 0 : ℝ) * ρ else z 1
          have hybd_Γ : ybd ∈ Γ := by
            have hc0_le : (c 0 : ℝ) * ρ ≤ 1 := by
              have hle : (c 0 : ℝ) ≤ ((2 ^ rhoExp p m R.P0 m : ℕ) : ℝ) := by exact_mod_cast le_of_lt (hc 0)
              calc (c 0 : ℝ) * ρ ≤ ((2 ^ rhoExp p m R.P0 m : ℕ) : ℝ) * ρ :=
                    mul_le_mul_of_nonneg_right hle (le_of_lt hρ)
                _ = 1 := two_pow_mul_meshRho p m R.P0 m
            refine ⟨fun j => ?_, Or.inr ⟨m, hm, le_rfl, ⟨0, (c 0 : ℤ), by simp [ybd, ρ]⟩,
              z, hzQ, offGridLines_mono (by omega) hzOff, ?_, ?_⟩⟩
            · fin_cases j
              · simp [ybd]
                exact ⟨mul_nonneg (Nat.cast_nonneg _) (le_of_lt hρ), hc0_le⟩
              · simp [ybd]
                have h1 := hzQ 1 (Set.mem_univ 1)
                exact ⟨le_of_lt h1.1, le_of_lt h1.2⟩
            · have hzPos' : 0 < densityF 2 p m R.P0 R.ω ((m - 1) + 1) z := by
                rwa [Nat.sub_add_cancel hm]
              exact densityF_pos_prev hzPos'
            · intro j
              have hz_j := hzQ j (Set.mem_univ j)
              have hbz := gridCoord_bounds (p := p) (m := m) (P0 := R.P0) (k := m)
                (le_of_lt hz_j.1) hz_j.2
              have href := gridCoord_refine (p := p) (m := m) (P0 := R.P0)
                (k₁ := m - 1) (k₂ := m) (by omega) (hc j) hbz.1 hbz.2
              set s := rhoExp p m R.P0 m - rhoExp p m R.P0 (m - 1)
              have h2s : 0 < 2 ^ s := by positivity
              have hρ_rel := meshRho_eq_mul_meshRho (p := p) (m := m) (P0 := R.P0)
                (k₁ := m - 1) (k₂ := m) (by omega)
              have hlo_y : (c j : ℝ) * ρ ≤ ybd j := by
                fin_cases j
                · simp [ybd]
                · simp only [ybd]; exact le_of_lt (hzUz 1 (Set.mem_univ 1)).1
              have hhi_y : ybd j ≤ ((c j : ℝ) + 1) * ρ := by
                fin_cases j
                · simp [ybd]; nlinarith
                · simp only [ybd]; exact le_of_lt (hzUz 1 (Set.mem_univ 1)).2
              rw [href, hρ_rel]
              have hdiv_lo : ((c j / 2 ^ s : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) ≤ (c j : ℝ) := by
                exact_mod_cast Nat.div_mul_le_self (c j) (2 ^ s)
              have hdiv_hi : (c j : ℝ) + 1 ≤ (((c j / 2 ^ s : ℕ) : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ) := by
                have := Nat.lt_div_mul_add h2s (a := c j)
                have : c j + 1 ≤ (c j / 2 ^ s + 1) * 2 ^ s := by nlinarith
                exact_mod_cast this
              constructor
              · calc ((c j / 2 ^ s : ℕ) : ℝ) * (((2 ^ s : ℕ) : ℝ) * ρ)
                    = (((c j / 2 ^ s : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) * ρ := by ring
                  _ ≤ (c j : ℝ) * ρ := mul_le_mul_of_nonneg_right hdiv_lo (le_of_lt hρ)
                  _ ≤ ybd j := hlo_y
              · calc ybd j ≤ ((c j : ℝ) + 1) * ρ := hhi_y
                  _ ≤ ((((c j / 2 ^ s : ℕ) : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ)) * ρ :=
                      mul_le_mul_of_nonneg_right hdiv_hi (le_of_lt hρ)
                  _ = (((c j / 2 ^ s : ℕ) : ℝ) + 1) * (((2 ^ s : ℕ) : ℝ) * ρ) := by ring
          set δw := min (R.zeta / 2) (ρ / 2)
          have hδw_pos : 0 < δw := lt_min (half_pos R.hzeta_pos) (half_pos hρ)
          set w : Euc 2 := fun j => if j = 0 then (c 0 : ℝ) * ρ + δw else z 1
          have hwUz : w ∈ Uz := by
            intro j _
            fin_cases j
            · simp [w]
              exact ⟨by linarith, by linarith [min_le_right (R.zeta / 2) (ρ / 2)]⟩
            · simp [w]
              exact hzUz 1 (Set.mem_univ 1)
          have hwUΓ : w ∈ UΓ := by
            refine ⟨hsubQ (hUz_sub hwUz), ybd, hybd_Γ, ?_⟩
            rw [dist_pi_lt_iff R.hzeta_pos]
            intro j
            fin_cases j
            · simp [w, ybd, abs_of_pos hδw_pos]
              linarith [min_le_left (R.zeta / 2) (ρ / 2), R.hzeta_pos]
            · simp [w, ybd, R.hzeta_pos]
          have hUz_conv : Convex ℝ Uz := convex_pi (fun _ _ => convex_Ioo _ _)
          have hzw : JoinedIn R.Omega z w :=
            (joinedIn_of_convex hUz_conv hzUz hwUz).mono hUz_sub
          exact (hzw.trans (hUΓ_joined w hwUΓ)).symm
        · -- `z ∈ bandSet 2 p m m`, which is convex and meets `UΓ`.
          have hB_conv : Convex ℝ (bandSet 2 p m m) := by
            have hEq : bandSet 2 p m m = Set.pi Set.univ (fun j : Fin 2 =>
                if j = 0 then Set.Ioo 0 (bandPt p m) else Set.Ioo 0 1) := by
              ext w
              simp only [bandSet, bandInterval, lt_self_iff_false, ↓reduceIte, Set.mem_ofPred_eq,
                unitCube, Set.mem_univ_pi, Set.mem_Ioo]
              constructor
              · rintro ⟨hwQ, hw0⟩ j
                fin_cases j
                · simpa using hw0
                · simpa using hwQ 1
              · intro hw
                refine ⟨fun j => ?_, by simpa using hw 0⟩
                fin_cases j
                · have h0 := hw 0; simp only [↓reduceIte] at h0
                  exact ⟨h0.1, lt_of_lt_of_le h0.2 (bandPt_le_one p m)⟩
                · simpa using hw 1
            rw [hEq]
            exact convex_pi (fun j _ => by split_ifs <;> exact convex_Ioo _ _)
          have hB_sub : bandSet 2 p m m ⊆ R.Omega := by
            intro w hw; rw [hOm_eq]; exact Or.inl (Or.inr hw)
          set δw := min (R.zeta / 2) (bandPt p m / 2)
          have hδw_pos : 0 < δw := lt_min (half_pos R.hzeta_pos) (half_pos (bandPt_pos p m))
          set w : Euc 2 := fun j => if j = 0 then δw else 1 / 2
          have hwB : w ∈ bandSet 2 p m m := by
            refine ⟨fun j _ => ?_, ?_⟩
            · fin_cases j
              · simp [w]
                exact ⟨hδw_pos, by linarith [min_le_right (R.zeta / 2) (bandPt p m / 2), bandPt_pos p m, bandPt_le_one p m]⟩
              · simp [w]; norm_num
            · unfold bandInterval
              simp only [w, lt_self_iff_false, ↓reduceIte, Set.mem_Ioo]
              exact ⟨hδw_pos, by linarith [min_le_right (R.zeta / 2) (bandPt p m / 2), bandPt_pos p m]⟩
          set y0 : Euc 2 := fun j => if j = 0 then 0 else 1 / 2
          have hy0_Γ : y0 ∈ Γ := by
            refine ⟨fun j => ?_, Or.inl ⟨0, 0, by simp [y0]⟩⟩
            fin_cases j
            · simp [y0]
            · simp [y0]; norm_num
          have hwUΓ : w ∈ UΓ := by
            refine ⟨hwB.1, y0, hy0_Γ, ?_⟩
            rw [dist_pi_lt_iff R.hzeta_pos]
            intro j
            fin_cases j
            · simp [w, y0, abs_of_pos hδw_pos]
              linarith [min_le_left (R.zeta / 2) (bandPt p m / 2), R.hzeta_pos]
            · simp [w, y0, R.hzeta_pos]
          have hzw : JoinedIn R.Omega z w :=
            (joinedIn_of_convex hB_conv hzBand hwB).mono hB_sub
          exact (hzw.trans (hUΓ_joined w hwUΓ)).symm
      · exact (hUΓ_joined z hzUΓ).symm
    exact hpath.isConnected
  exact ⟨hsubQ, hopen, hbdd, hconn, hne⟩

/-! ### Part 3: Periodic Uniform Continuity, Trigonometric Kernel Convolution, and Rational Rounding -/

private lemma periodic_bounded {E : Type*} [NormedAddCommGroup E] {h : ℝ → E}
    (hc : Continuous h) (hper : ∀ t, h (t + 2 * Real.pi) = h t) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, ‖h t‖ ≤ M := by
  have hper' : Function.Periodic h (2 * Real.pi) := hper
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, le_of_lt hpi⟩
  rcases isCompact_Icc.exists_isMaxOn hne hc.norm.continuousOn with ⟨t₀, _, ht₀⟩
  refine ⟨‖h t₀‖ + 1, by linarith [norm_nonneg (h t₀)], fun t => ?_⟩
  set k : ℤ := ⌊t / (2 * Real.pi)⌋
  set t' : ℝ := t - (k : ℝ) * (2 * Real.pi)
  have ht'_mem : t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have hfl : (k : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
    have hfl' : t / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ t := (le_div_iff₀ hpi).mp hfl
    have h2 : t < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hpi).mp hfl'
    exact ⟨by linarith, by linarith⟩
  have hEq : h t = h t' := by
    have ht_eq : t = t' + (k : ℝ) * (2 * Real.pi) := by dsimp [t']; ring
    rw [ht_eq]
    exact hper'.int_mul k t'
  rw [hEq]
  have hle : ‖h t'‖ ≤ ‖h t₀‖ := ht₀ ht'_mem
  linarith

private lemma periodic_uniformContinuous {E : Type*} [NormedAddCommGroup E] {h : ℝ → E}
    (hc : Continuous h) (hper : ∀ t, h (t + 2 * Real.pi) = h t) :
    UniformContinuous h := by
  have hper' : Function.Periodic h (2 * Real.pi) := hper
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have huc : UniformContinuousOn h (Set.Icc (0 : ℝ) (4 * Real.pi)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc ε hε with ⟨δ, hδ, hδ_prop⟩
  refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, fun x y hxy => ?_⟩
  have hxy_lt_δ : |x - y| < δ := by
    rw [Real.dist_eq] at hxy
    exact lt_of_lt_of_le hxy (min_le_left _ _)
  have hxy_lt_pi : |x - y| < Real.pi := by
    rw [Real.dist_eq] at hxy
    exact lt_of_lt_of_le hxy (min_le_right _ _)
  set m := min x y
  set k : ℤ := ⌊m / (2 * Real.pi)⌋
  set x' : ℝ := x - (k : ℝ) * (2 * Real.pi)
  set y' : ℝ := y - (k : ℝ) * (2 * Real.pi)
  have hm_lo : (k : ℝ) * (2 * Real.pi) ≤ m := (le_div_iff₀ hpi).mp (Int.floor_le _)
  have hm_hi : m < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one _)
  have hx'_mem : x' ∈ Set.Icc (0 : ℝ) (4 * Real.pi) := by
    have hmx : m ≤ x := min_le_left x y
    have hxm : x - m ≤ |x - y| := by
      dsimp only [m]
      rcases le_total x y with hle | hle
      · rw [min_eq_left hle]; simp [abs_nonneg]
      · rw [min_eq_right hle, abs_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩
  have hy'_mem : y' ∈ Set.Icc (0 : ℝ) (4 * Real.pi) := by
    have hmy : m ≤ y := min_le_right x y
    have hym : y - m ≤ |x - y| := by
      dsimp only [m]
      rcases le_total x y with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right hle]; simp [abs_nonneg]
    exact ⟨by linarith, by linarith⟩
  have hx_eq : h x = h x' := by
    have : x = x' + (k : ℝ) * (2 * Real.pi) := by dsimp [x']; ring
    rw [this]; exact hper'.int_mul k x'
  have hy_eq : h y = h y' := by
    have : y = y' + (k : ℝ) * (2 * Real.pi) := by dsimp [y']; ring
    rw [this]; exact hper'.int_mul k y'
  rw [hx_eq, hy_eq]
  apply hδ_prop x' hx'_mem y' hy'_mem
  rw [Real.dist_eq]
  have hsub : x' - y' = x - y := by dsimp [x', y']; ring
  rw [hsub]
  exact hxy_lt_δ

private lemma deriv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E}
    (hper : ∀ t, γ (t + 2 * Real.pi) = γ t) :
    ∀ t, deriv γ (t + 2 * Real.pi) = deriv γ t := by
  intro t
  have hEq : (fun s => γ (s + 2 * Real.pi)) = γ := funext hper
  have h1 : deriv (fun s => γ (s + 2 * Real.pi)) t = deriv γ (t + 2 * Real.pi) :=
    deriv_comp_add_const γ (2 * Real.pi) t
  rw [hEq] at h1
  exact h1.symm

/-! #### Parametric trigonometric polynomials for `(1 + cos (t - s))^N` -/

private def IsContTrigPoly (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (α β : Fin (N + 1) → ℝ → ℝ),
    (∀ k, Continuous (α k) ∧ Continuous (β k)) ∧
    ∀ t s, F t s = ∑ k : Fin (N + 1),
      (α k s * Real.cos ((k : ℝ) * t) + β k s * Real.sin ((k : ℝ) * t))

private lemma isContTrigPoly_one : IsContTrigPoly (fun _ _ => 1) := by
  refine ⟨0, fun _ _ => 1, fun _ _ => 0, fun _ => ⟨continuous_const, continuous_const⟩, ?_⟩
  intro t s
  simp

private lemma isContTrigPoly_add {F G : ℝ → ℝ → ℝ}
    (hF : IsContTrigPoly F) (hG : IsContTrigPoly G) :
    IsContTrigPoly (fun t s => F t s + G t s) := by
  rcases hF with ⟨N₁, α₁, β₁, hc₁, hF⟩
  rcases hG with ⟨N₂, α₂, β₂, hc₂, hG⟩
  set N := max N₁ N₂
  set α : Fin (N + 1) → ℝ → ℝ := fun k s =>
    (if h : k.1 < N₁ + 1 then α₁ ⟨k.1, h⟩ s else 0) +
    (if h : k.1 < N₂ + 1 then α₂ ⟨k.1, h⟩ s else 0)
  set β : Fin (N + 1) → ℝ → ℝ := fun k s =>
    (if h : k.1 < N₁ + 1 then β₁ ⟨k.1, h⟩ s else 0) +
    (if h : k.1 < N₂ + 1 then β₂ ⟨k.1, h⟩ s else 0)
  refine ⟨N, α, β, fun k => ⟨?_, ?_⟩, fun t s => ?_⟩
  · apply Continuous.add
    · split_ifs with h; exact (hc₁ _).1; exact continuous_const
    · split_ifs with h; exact (hc₂ _).1; exact continuous_const
  · apply Continuous.add
    · split_ifs with h; exact (hc₁ _).2; exact continuous_const
    · split_ifs with h; exact (hc₂ _).2; exact continuous_const
  · have hpad : ∀ (M : ℕ) (hMN : M ≤ N) (a b : Fin (M + 1) → ℝ → ℝ),
        ∑ k : Fin (N + 1),
          ((if h : k.1 < M + 1 then a ⟨k.1, h⟩ s else 0) * Real.cos ((k : ℝ) * t) +
           (if h : k.1 < M + 1 then b ⟨k.1, h⟩ s else 0) * Real.sin ((k : ℝ) * t)) =
        ∑ k : Fin (M + 1),
          (a k s * Real.cos ((k : ℝ) * t) + b k s * Real.sin ((k : ℝ) * t)) := by
      intro M hMN a b
      refine (Finset.sum_subset (s₁ := Finset.univ.filter (fun k : Fin (N + 1) => k.1 < M + 1))
        (Finset.subset_univ _) ?_).symm.trans ?_
      · intro k _ hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [hk, ↓reduceDIte, zero_mul, add_zero]
      · refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
          (fun k hk => ?_)
        have hlt : k.1 < M + 1 := (Finset.mem_filter.mp hk).2
        simp only [hlt, ↓reduceDIte]
    dsimp only
    rw [hF, hG, ← hpad N₁ (le_max_left _ _) α₁ β₁, ← hpad N₂ (le_max_right _ _) α₂ β₂,
        ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [α, β]
    ring

private lemma isContTrigPoly_mul_s {F : ℝ → ℝ → ℝ} {c : ℝ → ℝ}
    (hc : Continuous c) (hF : IsContTrigPoly F) :
    IsContTrigPoly (fun t s => c s * F t s) := by
  rcases hF with ⟨N, α, β, hαβ, hF⟩
  refine ⟨N, fun k s => c s * α k s, fun k s => c s * β k s,
    fun k => ⟨hc.mul (hαβ k).1, hc.mul (hαβ k).2⟩, fun t s => ?_⟩
  dsimp only
  rw [hF, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma isContTrigPoly_term_cos (k : ℕ) :
    IsContTrigPoly (fun t _ => Real.cos ((k : ℝ) * t)) := by
  refine ⟨k, fun j _ => if j.1 = k then 1 else 0, fun _ _ => 0,
    fun j => ⟨continuous_const, continuous_const⟩, fun t _ => ?_⟩
  simp only [zero_mul, add_zero]
  rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩]
  · simp
  · intro j _ hne
    have hne' : j.1 ≠ k := fun h => hne (Fin.ext h)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma isContTrigPoly_term_sin (k : ℕ) :
    IsContTrigPoly (fun t _ => Real.sin ((k : ℝ) * t)) := by
  refine ⟨k, fun _ _ => 0, fun j _ => if j.1 = k then 1 else 0,
    fun j => ⟨continuous_const, continuous_const⟩, fun t _ => ?_⟩
  simp only [zero_mul, zero_add]
  rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩]
  · simp
  · intro j _ hne
    have hne' : j.1 ≠ k := fun h => hne (Fin.ext h)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma isContTrigPoly_zero : IsContTrigPoly (fun _ _ => 0) :=
  ⟨0, fun _ _ => 0, fun _ _ => 0, fun _ => ⟨continuous_const, continuous_const⟩, fun _ _ => by simp⟩

private lemma isContTrigPoly_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ → ℝ)
    (hf : ∀ i ∈ s, IsContTrigPoly (f i)) :
    IsContTrigPoly (fun t u => ∑ i ∈ s, f i t u) := by
  induction s using Finset.induction_on with
  | empty => simpa using isContTrigPoly_zero
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hEq : (fun t u => ∑ i ∈ insert a s, f i t u) = (fun t u => f a t u + ∑ i ∈ s, f i t u) := by
      ext t u; exact Finset.sum_insert ha
    rw [hEq]
    exact isContTrigPoly_add h1 h2

private lemma isContTrigPoly_mul_cos {F : ℝ → ℝ → ℝ} (hF : IsContTrigPoly F) :
    IsContTrigPoly (fun t s => F t s * Real.cos t) := by
  rcases hF with ⟨N, α, β, hαβ, hF⟩
  have hEq : (fun t s => F t s * Real.cos t) =
      (fun t s => ∑ k : Fin (N + 1),
        (α k s * (Real.cos ((k : ℝ) * t) * Real.cos t) +
         β k s * (Real.sin ((k : ℝ) * t) * Real.cos t))) := by
    ext t s; rw [hF, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hEq]
  apply isContTrigPoly_finset_sum
  intro k _
  apply isContTrigPoly_add
  · apply isContTrigPoly_mul_s (hαβ k).1
    cases hk : k.1 with
    | zero =>
      have : (fun t (_ : ℝ) => Real.cos (((0 : ℕ) : ℝ) * t) * Real.cos t) =
          (fun t _ => Real.cos (((1 : ℕ) : ℝ) * t)) := by
        ext t _; simp
      rw [this]
      exact isContTrigPoly_term_cos 1
    | succ m =>
      have : (fun t (_ : ℝ) => Real.cos (((m + 1 : ℕ) : ℝ) * t) * Real.cos t) =
          (fun t s => (1 / 2 : ℝ) * (Real.cos (((m + 2 : ℕ) : ℝ) * t) +
            Real.cos (((m : ℕ) : ℝ) * t))) := by
        ext t _
        have h1 : (((m + 2 : ℕ) : ℝ) * t) = ((m + 1 : ℕ) : ℝ) * t + t := by push_cast; ring
        have h2 : (((m : ℕ) : ℝ) * t) = ((m + 1 : ℕ) : ℝ) * t - t := by push_cast; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        ring
      rw [this]
      exact isContTrigPoly_mul_s continuous_const
        (isContTrigPoly_add (isContTrigPoly_term_cos (m + 2)) (isContTrigPoly_term_cos m))
  · apply isContTrigPoly_mul_s (hαβ k).2
    cases hk : k.1 with
    | zero =>
      have : (fun t (_ : ℝ) => Real.sin (((0 : ℕ) : ℝ) * t) * Real.cos t) =
          (fun _ _ => 0) := by ext t _; simp
      rw [this]
      exact isContTrigPoly_zero
    | succ m =>
      have : (fun t (_ : ℝ) => Real.sin (((m + 1 : ℕ) : ℝ) * t) * Real.cos t) =
          (fun t s => (1 / 2 : ℝ) * (Real.sin (((m + 2 : ℕ) : ℝ) * t) +
            Real.sin (((m : ℕ) : ℝ) * t))) := by
        ext t _
        have h1 : (((m + 2 : ℕ) : ℝ) * t) = ((m + 1 : ℕ) : ℝ) * t + t := by push_cast; ring
        have h2 : (((m : ℕ) : ℝ) * t) = ((m + 1 : ℕ) : ℝ) * t - t := by push_cast; ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      rw [this]
      exact isContTrigPoly_mul_s continuous_const
        (isContTrigPoly_add (isContTrigPoly_term_sin (m + 2)) (isContTrigPoly_term_sin m))

private lemma isContTrigPoly_mul_sin {F : ℝ → ℝ → ℝ} (hF : IsContTrigPoly F) :
    IsContTrigPoly (fun t s => F t s * Real.sin t) := by
  rcases hF with ⟨N, α, β, hαβ, hF⟩
  have hEq : (fun t s => F t s * Real.sin t) =
      (fun t s => ∑ k : Fin (N + 1),
        (α k s * (Real.cos ((k : ℝ) * t) * Real.sin t) +
         β k s * (Real.sin ((k : ℝ) * t) * Real.sin t))) := by
    ext t s; rw [hF, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hEq]
  apply isContTrigPoly_finset_sum
  intro k _
  apply isContTrigPoly_add
  · apply isContTrigPoly_mul_s (hαβ k).1
    cases hk : k.1 with
    | zero =>
      have : (fun t (_ : ℝ) => Real.cos (((0 : ℕ) : ℝ) * t) * Real.sin t) =
          (fun t _ => Real.sin (((1 : ℕ) : ℝ) * t)) := by
        ext t _; simp
      rw [this]
      exact isContTrigPoly_term_sin 1
    | succ m =>
      have : (fun t (_ : ℝ) => Real.cos (((m + 1 : ℕ) : ℝ) * t) * Real.sin t) =
          (fun t s => (1 / 2 : ℝ) * (Real.sin (((m + 2 : ℕ) : ℝ) * t) +
            (-1 : ℝ) * Real.sin (((m : ℕ) : ℝ) * t))) := by
        ext t _
        have h1 : (((m + 2 : ℕ) : ℝ) * t) = ((m + 1 : ℕ) : ℝ) * t + t := by push_cast; ring
        have h2 : (((m : ℕ) : ℝ) * t) = ((m + 1 : ℕ) : ℝ) * t - t := by push_cast; ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      rw [this]
      exact isContTrigPoly_mul_s continuous_const
        (isContTrigPoly_add (isContTrigPoly_term_sin (m + 2))
          (isContTrigPoly_mul_s continuous_const (isContTrigPoly_term_sin m)))
  · apply isContTrigPoly_mul_s (hαβ k).2
    cases hk : k.1 with
    | zero =>
      have : (fun t (_ : ℝ) => Real.sin (((0 : ℕ) : ℝ) * t) * Real.sin t) =
          (fun _ _ => 0) := by ext t _; simp
      rw [this]
      exact isContTrigPoly_zero
    | succ m =>
      have : (fun t (_ : ℝ) => Real.sin (((m + 1 : ℕ) : ℝ) * t) * Real.sin t) =
          (fun t s => (1 / 2 : ℝ) * (Real.cos (((m : ℕ) : ℝ) * t) +
            (-1 : ℝ) * Real.cos (((m + 2 : ℕ) : ℝ) * t))) := by
        ext t _
        have h1 : (((m + 2 : ℕ) : ℝ) * t) = ((m + 1 : ℕ) : ℝ) * t + t := by push_cast; ring
        have h2 : (((m : ℕ) : ℝ) * t) = ((m + 1 : ℕ) : ℝ) * t - t := by push_cast; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        ring
      rw [this]
      exact isContTrigPoly_mul_s continuous_const
        (isContTrigPoly_add (isContTrigPoly_term_cos m)
          (isContTrigPoly_mul_s continuous_const (isContTrigPoly_term_cos (m + 2))))

private lemma isContTrigPoly_pow_one_add_cos (N : ℕ) :
    IsContTrigPoly (fun t s => (1 + Real.cos (t - s)) ^ N) := by
  induction N with
  | zero =>
    simpa using isContTrigPoly_one
  | succ N ih =>
    have hEq : (fun t s => (1 + Real.cos (t - s)) ^ (N + 1)) =
        (fun t s => (1 + Real.cos (t - s)) ^ N +
          (Real.cos s * ((1 + Real.cos (t - s)) ^ N * Real.cos t) +
           Real.sin s * ((1 + Real.cos (t - s)) ^ N * Real.sin t))) := by
      ext t s
      rw [pow_succ, Real.cos_sub]
      ring
    rw [hEq]
    exact isContTrigPoly_add ih
      (isContTrigPoly_add
        (isContTrigPoly_mul_s Real.continuous_cos (isContTrigPoly_mul_cos ih))
        (isContTrigPoly_mul_s Real.continuous_sin (isContTrigPoly_mul_sin ih)))

/-! #### Normalized cosine-power kernel `K_N` and uniform convergence -/

private def kernelW (N : ℕ) (u : ℝ) : ℝ := (1 + Real.cos u) ^ N

private def kernelNorm (N : ℕ) : ℝ := ∫ u in (-Real.pi)..Real.pi, kernelW N u

private def kernelK (N : ℕ) (u : ℝ) : ℝ := (kernelNorm N)⁻¹ * kernelW N u

private lemma kernelW_nonneg (N : ℕ) (u : ℝ) : 0 ≤ kernelW N u := by
  unfold kernelW
  have : -1 ≤ Real.cos u := Real.neg_one_le_cos u
  exact pow_nonneg (by linarith) N

private lemma kernelW_continuous (N : ℕ) : Continuous (kernelW N) :=
  (continuous_const.add Real.continuous_cos).pow N

private lemma kernelNorm_ge_of_angle (N : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    θ * (1 + Real.cos (θ / 2)) ^ N ≤ kernelNorm N := by
  unfold kernelNorm
  have hcont : Continuous (kernelW N) := kernelW_continuous N
  have h1 : ∫ u in (-Real.pi)..Real.pi, kernelW N u =
      (∫ u in (-Real.pi)..(-θ / 2), kernelW N u) +
      (∫ u in (-θ / 2)..(θ / 2), kernelW N u) +
      (∫ u in (θ / 2)..Real.pi, kernelW N u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hnn1 : 0 ≤ ∫ u in (-Real.pi)..(-θ / 2), kernelW N u :=
    intervalIntegral.integral_nonneg (by linarith) (fun u _ => kernelW_nonneg N u)
  have hnn3 : 0 ≤ ∫ u in (θ / 2)..Real.pi, kernelW N u :=
    intervalIntegral.integral_nonneg (by linarith) (fun u _ => kernelW_nonneg N u)
  have hmid : θ * (1 + Real.cos (θ / 2)) ^ N ≤ ∫ u in (-θ / 2)..(θ / 2), kernelW N u := by
    have hconst : ∫ u in (-θ / 2)..(θ / 2), (1 + Real.cos (θ / 2)) ^ N =
        θ * (1 + Real.cos (θ / 2)) ^ N := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    apply intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    intro u hu
    have habs : |u| ≤ θ / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    have hcos_le : Real.cos (θ / 2) ≤ Real.cos |u| :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg u, le_trans habs (by linarith)⟩
        ⟨by linarith, by linarith⟩
        habs
    rw [Real.cos_abs] at hcos_le
    have hnn : 0 ≤ 1 + Real.cos (θ / 2) := by linarith [Real.neg_one_le_cos (θ / 2)]
    exact pow_le_pow_left₀ hnn (by linarith) N
  linarith

private lemma kernelNorm_pos (N : ℕ) : 0 < kernelNorm N := by
  have hθ0 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hθpi : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hge := kernelNorm_ge_of_angle N hθ0 hθpi
  have hcos_pos : 0 < 1 + Real.cos (Real.pi / 2 / 2) := by
    have : Real.cos (Real.pi / 2) < Real.cos (Real.pi / 2 / 2) :=
      Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_two] at this
    linarith
  have hpos : 0 < (Real.pi / 2) * (1 + Real.cos (Real.pi / 2 / 2)) ^ N := by positivity
  linarith

private lemma kernelK_nonneg (N : ℕ) (u : ℝ) : 0 ≤ kernelK N u :=
  mul_nonneg (inv_nonneg.mpr (le_of_lt (kernelNorm_pos N))) (kernelW_nonneg N u)

private lemma kernelK_continuous (N : ℕ) : Continuous (kernelK N) :=
  continuous_const.mul (kernelW_continuous N)

private lemma kernelK_integral_eq_one (N : ℕ) :
    ∫ u in (-Real.pi)..Real.pi, kernelK N u = 1 := by
  unfold kernelK
  rw [intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ (ne_of_gt (kernelNorm_pos N))

private lemma kernelK_tail_tendsto_zero {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    Tendsto (fun N : ℕ =>
      (∫ u in (-Real.pi)..(-θ), kernelK N u) + (∫ u in θ..Real.pi, kernelK N u))
      atTop (nhds 0) := by
  set r : ℝ := (1 + Real.cos θ) / (1 + Real.cos (θ / 2))
  have hcos_gt : -1 < Real.cos θ := by
    have hlt : Real.cos Real.pi < Real.cos θ :=
      Real.strictAntiOn_cos ⟨le_of_lt hθ0, le_of_lt hθpi⟩
        ⟨le_of_lt Real.pi_pos, le_rfl⟩ hθpi
    rwa [Real.cos_pi] at hlt
  have hcos_lt : Real.cos θ < Real.cos (θ / 2) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨le_of_lt hθ0, le_of_lt hθpi⟩ (by linarith)
  have hdenom_pos : 0 < 1 + Real.cos (θ / 2) := by linarith
  have hr0 : 0 ≤ r := div_nonneg (by linarith) (le_of_lt hdenom_pos)
  have hr1 : r < 1 := (div_lt_one hdenom_pos).mpr (by linarith)
  have hpow_zero : Tendsto (fun N : ℕ => (2 * Real.pi / θ) * r ^ N) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (2 * Real.pi / θ)
  refine squeeze_zero (fun N => ?_) (fun N => ?_) hpow_zero
  · exact add_nonneg
      (intervalIntegral.integral_nonneg (by linarith) (fun u _ => kernelK_nonneg N u))
      (intervalIntegral.integral_nonneg (by linarith) (fun u _ => kernelK_nonneg N u))
  · have hcont := kernelW_continuous N
    have hL : ∫ u in (-Real.pi)..(-θ), kernelW N u ≤ (Real.pi - θ) * (1 + Real.cos θ) ^ N := by
      have hconst : ∫ _ in (-Real.pi)..(-θ), (1 + Real.cos θ) ^ N =
          (Real.pi - θ) * (1 + Real.cos θ) ^ N := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      apply intervalIntegral.integral_mono_on (by linarith)
        (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      intro u hu
      have hneg_mem : -u ∈ Set.Icc θ Real.pi := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hcos_le : Real.cos (-u) ≤ Real.cos θ :=
        Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hθ0, le_of_lt hθpi⟩
          ⟨le_trans (le_of_lt hθ0) hneg_mem.1, hneg_mem.2⟩ hneg_mem.1
      rw [Real.cos_neg] at hcos_le
      exact pow_le_pow_left₀ (by linarith [Real.neg_one_le_cos u]) (by linarith) N
    have hR : ∫ u in θ..Real.pi, kernelW N u ≤ (Real.pi - θ) * (1 + Real.cos θ) ^ N := by
      have hconst : ∫ _ in θ..Real.pi, (1 + Real.cos θ) ^ N =
          (Real.pi - θ) * (1 + Real.cos θ) ^ N := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hconst]
      apply intervalIntegral.integral_mono_on (by linarith)
        (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      intro u hu
      have hcos_le : Real.cos u ≤ Real.cos θ :=
        Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hθ0, le_of_lt hθpi⟩
          ⟨le_trans (le_of_lt hθ0) hu.1, hu.2⟩ hu.1
      exact pow_le_pow_left₀ (by linarith [Real.neg_one_le_cos u]) (by linarith) N
    have hnorm_ge := kernelNorm_ge_of_angle N hθ0 hθpi
    have hnorm_pos := kernelNorm_pos N
    have hinv_le : (kernelNorm N)⁻¹ ≤ (θ * (1 + Real.cos (θ / 2)) ^ N)⁻¹ :=
      inv_anti₀ (by positivity) hnorm_ge
    unfold kernelK
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add]
    have hsum_le : (∫ u in (-Real.pi)..(-θ), kernelW N u) + (∫ u in θ..Real.pi, kernelW N u) ≤
        2 * Real.pi * (1 + Real.cos θ) ^ N := by
      have hnn : 0 ≤ (1 + Real.cos θ) ^ N := pow_nonneg (by linarith) N
      nlinarith
    have hsum_nn : 0 ≤ (∫ u in (-Real.pi)..(-θ), kernelW N u) + (∫ u in θ..Real.pi, kernelW N u) :=
      add_nonneg
        (intervalIntegral.integral_nonneg (by linarith) (fun u _ => kernelW_nonneg N u))
        (intervalIntegral.integral_nonneg (by linarith) (fun u _ => kernelW_nonneg N u))
    calc (kernelNorm N)⁻¹ * ((∫ u in (-Real.pi)..(-θ), kernelW N u) + (∫ u in θ..Real.pi, kernelW N u))
        ≤ (θ * (1 + Real.cos (θ / 2)) ^ N)⁻¹ * (2 * Real.pi * (1 + Real.cos θ) ^ N) :=
          mul_le_mul hinv_le hsum_le hsum_nn (inv_nonneg.mpr (by positivity))
      _ = (2 * Real.pi / θ) * r ^ N := by
          dsimp [r]; rw [div_pow]; field_simp [ne_of_gt hθ0, ne_of_gt hdenom_pos]

private lemma kernelConv_uniform_approx {h : ℝ → ℝ}
    (hc : Continuous h) (hper : ∀ t, h (t + 2 * Real.pi) = h t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t : ℝ,
      |(∫ u in (-Real.pi)..Real.pi, h (t - u) * kernelK N u) - h t| < ε := by
  rcases periodic_bounded hc hper with ⟨M, hM, hMbnd⟩
  have huc := periodic_uniformContinuous hc hper
  rw [Metric.uniformContinuous_iff] at huc
  rcases huc (ε / 2) (half_pos hε) with ⟨δ, hδ, hδ_prop⟩
  set θ := min (δ / 2) (Real.pi / 2)
  have hθ0 : 0 < θ := lt_min (half_pos hδ) (half_pos Real.pi_pos)
  have hθpi : θ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hθδ : θ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htail := kernelK_tail_tendsto_zero hθ0 hθpi
  rw [Metric.tendsto_atTop] at htail
  rcases htail (ε / (4 * M)) (by positivity) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN t => ?_⟩
  have hK_cont := kernelK_continuous N
  have hf_cont : Continuous (fun u => (h (t - u) - h t) * kernelK N u) :=
    ((hc.comp (continuous_const.sub continuous_id)).sub continuous_const).mul hK_cont
  have hsub_eq : (∫ u in (-Real.pi)..Real.pi, h (t - u) * kernelK N u) - h t =
      ∫ u in (-Real.pi)..Real.pi, (h (t - u) - h t) * kernelK N u := by
    have h1 : ∫ u in (-Real.pi)..Real.pi, (h (t - u) - h t) * kernelK N u =
        (∫ u in (-Real.pi)..Real.pi, h (t - u) * kernelK N u) -
        (∫ u in (-Real.pi)..Real.pi, h t * kernelK N u) := by
      have : (fun u => (h (t - u) - h t) * kernelK N u) =
          (fun u => h (t - u) * kernelK N u - h t * kernelK N u) := by ext u; ring
      rw [this]
      exact intervalIntegral.integral_sub
        (f := fun u => h (t - u) * kernelK N u) (g := fun u => h t * kernelK N u)
        (((hc.comp (continuous_const.sub continuous_id)).mul hK_cont).intervalIntegrable _ _)
        ((continuous_const.mul hK_cont).intervalIntegrable _ _)
    rw [h1, intervalIntegral.integral_const_mul, kernelK_integral_eq_one, mul_one]
  rw [hsub_eq]
  have hsplit : ∫ u in (-Real.pi)..Real.pi, (h (t - u) - h t) * kernelK N u =
      (∫ u in (-Real.pi)..(-θ), (h (t - u) - h t) * kernelK N u) +
      (∫ u in (-θ)..θ, (h (t - u) - h t) * kernelK N u) +
      (∫ u in θ..Real.pi, (h (t - u) - h t) * kernelK N u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
  rw [hsplit]
  have h2M : ∀ u, |h (t - u) - h t| ≤ 2 * M := fun u => by
    have h1 := hMbnd (t - u)
    have h2 := hMbnd t
    rw [Real.norm_eq_abs] at h1 h2
    calc |h (t - u) - h t| ≤ |h (t - u)| + |h t| := abs_sub _ _
      _ ≤ M + M := add_le_add h1 h2
      _ = 2 * M := by ring
  have hmid : |∫ u in (-θ)..θ, (h (t - u) - h t) * kernelK N u| ≤ ε / 2 := by
    calc |∫ u in (-θ)..θ, (h (t - u) - h t) * kernelK N u|
        ≤ ∫ u in (-θ)..θ, |(h (t - u) - h t) * kernelK N u| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ u in (-θ)..θ, (ε / 2) * kernelK N u := by
          apply intervalIntegral.integral_mono_on (by linarith)
            (hf_cont.abs.intervalIntegrable _ _)
            ((continuous_const.mul hK_cont).intervalIntegrable _ _)
          intro u hu
          rw [abs_mul, abs_of_nonneg (kernelK_nonneg N u)]
          have hdist : dist (t - u) t < δ := by
            rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]
            exact lt_of_le_of_lt (abs_le.mpr ⟨hu.1, hu.2⟩) hθδ
          have hle : |h (t - u) - h t| ≤ ε / 2 := le_of_lt (by simpa [Real.dist_eq] using hδ_prop hdist)
          exact mul_le_mul_of_nonneg_right hle (kernelK_nonneg N u)
      _ = (ε / 2) * ∫ u in (-θ)..θ, kernelK N u := intervalIntegral.integral_const_mul _ _
      _ ≤ (ε / 2) * ∫ u in (-Real.pi)..Real.pi, kernelK N u := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (half_pos hε))
          have hsp : ∫ u in (-Real.pi)..Real.pi, kernelK N u =
              (∫ u in (-Real.pi)..(-θ), kernelK N u) +
              (∫ u in (-θ)..θ, kernelK N u) +
              (∫ u in θ..Real.pi, kernelK N u) := by
            rw [intervalIntegral.integral_add_adjacent_intervals
              (hK_cont.intervalIntegrable _ _) (hK_cont.intervalIntegrable _ _)]
            rw [intervalIntegral.integral_add_adjacent_intervals
              (hK_cont.intervalIntegrable _ _) (hK_cont.intervalIntegrable _ _)]
          have hnn1 : 0 ≤ ∫ u in (-Real.pi)..(-θ), kernelK N u :=
            intervalIntegral.integral_nonneg (by linarith) (fun u _ => kernelK_nonneg N u)
          have hnn3 : 0 ≤ ∫ u in θ..Real.pi, kernelK N u :=
            intervalIntegral.integral_nonneg (by linarith) (fun u _ => kernelK_nonneg N u)
          linarith
      _ = ε / 2 := by rw [kernelK_integral_eq_one, mul_one]
  have hL : |∫ u in (-Real.pi)..(-θ), (h (t - u) - h t) * kernelK N u| ≤
      2 * M * ∫ u in (-Real.pi)..(-θ), kernelK N u := by
    calc |∫ u in (-Real.pi)..(-θ), (h (t - u) - h t) * kernelK N u|
        ≤ ∫ u in (-Real.pi)..(-θ), |(h (t - u) - h t) * kernelK N u| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ u in (-Real.pi)..(-θ), (2 * M) * kernelK N u := by
          apply intervalIntegral.integral_mono_on (by linarith)
            (hf_cont.abs.intervalIntegrable _ _)
            ((continuous_const.mul hK_cont).intervalIntegrable _ _)
          intro u _
          rw [abs_mul, abs_of_nonneg (kernelK_nonneg N u)]
          exact mul_le_mul_of_nonneg_right (h2M u) (kernelK_nonneg N u)
      _ = 2 * M * ∫ u in (-Real.pi)..(-θ), kernelK N u := intervalIntegral.integral_const_mul _ _
  have hR : |∫ u in θ..Real.pi, (h (t - u) - h t) * kernelK N u| ≤
      2 * M * ∫ u in θ..Real.pi, kernelK N u := by
    calc |∫ u in θ..Real.pi, (h (t - u) - h t) * kernelK N u|
        ≤ ∫ u in θ..Real.pi, |(h (t - u) - h t) * kernelK N u| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ u in θ..Real.pi, (2 * M) * kernelK N u := by
          apply intervalIntegral.integral_mono_on (by linarith)
            (hf_cont.abs.intervalIntegrable _ _)
            ((continuous_const.mul hK_cont).intervalIntegrable _ _)
          intro u _
          rw [abs_mul, abs_of_nonneg (kernelK_nonneg N u)]
          exact mul_le_mul_of_nonneg_right (h2M u) (kernelK_nonneg N u)
      _ = 2 * M * ∫ u in θ..Real.pi, kernelK N u := intervalIntegral.integral_const_mul _ _
  have htailN := hN₀ N hN
  rw [Real.dist_eq, sub_zero] at htailN
  have htail_nn : 0 ≤ (∫ u in (-Real.pi)..(-θ), kernelK N u) + (∫ u in θ..Real.pi, kernelK N u) :=
    add_nonneg
      (intervalIntegral.integral_nonneg (by linarith) (fun u _ => kernelK_nonneg N u))
      (intervalIntegral.integral_nonneg (by linarith) (fun u _ => kernelK_nonneg N u))
  rw [abs_of_nonneg htail_nn] at htailN
  have htail_lt : 2 * M * ((∫ u in (-Real.pi)..(-θ), kernelK N u) + (∫ u in θ..Real.pi, kernelK N u)) < ε / 2 := by
    have hmul := mul_lt_mul_of_pos_left htailN (by positivity : (0 : ℝ) < 2 * M)
    have hEq : 2 * M * (ε / (4 * M)) = ε / 2 := by field_simp [ne_of_gt hM]; ring
    linarith
  have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c => by
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  linarith [htri (∫ u in (-Real.pi)..(-θ), (h (t - u) - h t) * kernelK N u)
    (∫ u in (-θ)..θ, (h (t - u) - h t) * kernelK N u)
    (∫ u in θ..Real.pi, (h (t - u) - h t) * kernelK N u)]

private lemma hasDerivAt_kernelConv {f : ℝ → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf_per : ∀ t, f (t + 2 * Real.pi) = f t) (N : ℕ) (t : ℝ) :
    HasDerivAt (fun x => ∫ u in (-Real.pi)..Real.pi, f (x - u) * kernelK N u)
      (∫ u in (-Real.pi)..Real.pi, deriv f (t - u) * kernelK N u) t := by
  have hf_diff : Differentiable ℝ f := hf_c1.differentiable one_ne_zero
  have hf_cont : Continuous f := hf_c1.continuous
  have hdf_cont : Continuous (deriv f) := hf_c1.continuous_deriv le_rfl
  have hdf_per : ∀ x, deriv f (x + 2 * Real.pi) = deriv f x := deriv_periodic hf_per
  have hdf_uc := periodic_uniformContinuous hdf_cont hdf_per
  have hK_cont := kernelK_continuous N
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rw [Metric.uniformContinuous_iff] at hdf_uc
  rcases hdf_uc (ε / 2) (half_pos hε) with ⟨δ, hδ, hδ_prop⟩
  refine ⟨δ, hδ, fun h hh_ne hh_dist => ?_⟩
  have hh_abs : |h| < δ := by simpa [Real.dist_eq] using hh_dist
  rw [Real.dist_eq]
  have hEq : h⁻¹ • ((∫ u in (-Real.pi)..Real.pi, f (t + h - u) * kernelK N u) -
      (∫ u in (-Real.pi)..Real.pi, f (t - u) * kernelK N u)) -
      (∫ u in (-Real.pi)..Real.pi, deriv f (t - u) * kernelK N u) =
      ∫ u in (-Real.pi)..Real.pi,
        (((f (t + h - u) - f (t - u)) / h) - deriv f (t - u)) * kernelK N u := by
    have hsub1 := (intervalIntegral.integral_sub (μ := volume) (a := -Real.pi) (b := Real.pi)
      (f := fun u => f (t + h - u) * kernelK N u)
      (g := fun u => f (t - u) * kernelK N u)
      (((hf_cont.comp (continuous_const.sub continuous_id)).mul hK_cont).intervalIntegrable _ _)
      (((hf_cont.comp (continuous_const.sub continuous_id)).mul hK_cont).intervalIntegrable _ _)).symm
    have hmul := (intervalIntegral.integral_const_mul (μ := volume) (a := -Real.pi) (b := Real.pi) h⁻¹
      (fun u => f (t + h - u) * kernelK N u - f (t - u) * kernelK N u)).symm
    have hsub2 := (intervalIntegral.integral_sub (μ := volume) (a := -Real.pi) (b := Real.pi)
      (f := fun u => h⁻¹ * (f (t + h - u) * kernelK N u - f (t - u) * kernelK N u))
      (g := fun u => deriv f (t - u) * kernelK N u)
      ((continuous_const.mul (((hf_cont.comp (continuous_const.sub continuous_id)).mul hK_cont).sub
        ((hf_cont.comp (continuous_const.sub continuous_id)).mul hK_cont))).intervalIntegrable _ _)
      (((hdf_cont.comp (continuous_const.sub continuous_id)).mul hK_cont).intervalIntegrable _ _)).symm
    rw [smul_eq_mul, hsub1, hmul, hsub2]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  rw [hEq]
  have hcont_integrand : Continuous (fun u =>
      (((f (t + h - u) - f (t - u)) / h) - deriv f (t - u)) * kernelK N u) := by
    exact ((((hf_cont.comp (continuous_const.sub continuous_id)).sub
      (hf_cont.comp (continuous_const.sub continuous_id))).div_const h).sub
      (hdf_cont.comp (continuous_const.sub continuous_id))).mul hK_cont
  have hle : |∫ u in (-Real.pi)..Real.pi,
      (((f (t + h - u) - f (t - u)) / h) - deriv f (t - u)) * kernelK N u| ≤ ε / 2 := by
    calc |∫ u in (-Real.pi)..Real.pi,
            (((f (t + h - u) - f (t - u)) / h) - deriv f (t - u)) * kernelK N u|
        ≤ ∫ u in (-Real.pi)..Real.pi,
            |(((f (t + h - u) - f (t - u)) / h) - deriv f (t - u)) * kernelK N u| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
      _ ≤ ∫ u in (-Real.pi)..Real.pi, (ε / 2) * kernelK N u := by
          apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
            (hcont_integrand.abs.intervalIntegrable _ _)
            ((continuous_const.mul hK_cont).intervalIntegrable _ _)
          intro u _
          rw [abs_mul, abs_of_nonneg (kernelK_nonneg N u)]
          have hmvt : |(f (t + h - u) - f (t - u)) / h - deriv f (t - u)| ≤ ε / 2 := by
            rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hh_ne) with hh_neg | hh_pos
            · have hlt : t + h - u < t - u := by linarith
              rcases exists_deriv_eq_slope f hlt hf_cont.continuousOn
                (fun x _ => hf_diff.differentiableAt.differentiableWithinAt) with ⟨c, hc, hslope⟩
              have hdiv_eq : (f (t + h - u) - f (t - u)) / h = deriv f c := by
                have hden : (t - u) - (t + h - u) = -h := by ring
                rw [hden] at hslope
                have hne' : h ≠ 0 := Set.mem_compl_singleton_iff.mp hh_ne
                rw [hslope]; field_simp [hne']; ring
              rw [hdiv_eq]
              have hdist_c : dist c (t - u) < δ := by
                rw [Real.dist_eq, abs_of_neg (by linarith [hc.2])]
                have : -(c - (t - u)) < -h := by linarith [hc.1]
                have : -h = |h| := (abs_of_neg hh_neg).symm
                linarith
              exact le_of_lt (by simpa [Real.dist_eq] using hδ_prop hdist_c)
            · have hlt : t - u < t + h - u := by linarith
              rcases exists_deriv_eq_slope f hlt hf_cont.continuousOn
                (fun x _ => hf_diff.differentiableAt.differentiableWithinAt) with ⟨c, hc, hslope⟩
              have hdiv_eq : (f (t + h - u) - f (t - u)) / h = deriv f c := by
                have hden : (t + h - u) - (t - u) = h := by ring
                rw [hden] at hslope
                exact hslope.symm
              rw [hdiv_eq]
              have hdist_c : dist c (t - u) < δ := by
                rw [Real.dist_eq, abs_of_pos (by linarith [hc.1])]
                have : c - (t - u) < h := by linarith [hc.2]
                have : h = |h| := (abs_of_pos hh_pos).symm
                linarith
              exact le_of_lt (by simpa [Real.dist_eq] using hδ_prop hdist_c)
          exact mul_le_mul_of_nonneg_right hmvt (kernelK_nonneg N u)
      _ = ε / 2 := by rw [intervalIntegral.integral_const_mul, kernelK_integral_eq_one, mul_one]
  linarith

private lemma kernelConv_isRealTrigPoly {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : ∀ t, f (t + 2 * Real.pi) = f t) (N : ℕ) :
    ∃ (M : ℕ) (a b : Fin (M + 1) → ℝ), ∀ t : ℝ,
      (∫ u in (-Real.pi)..Real.pi, f (t - u) * kernelK N u) =
      ∑ k : Fin (M + 1), (a k * Real.cos ((k : ℝ) * t) + b k * Real.sin ((k : ℝ) * t)) := by
  rcases isContTrigPoly_pow_one_add_cos N with ⟨M, α, β, hαβ, hpoly⟩
  set cN := (kernelNorm N)⁻¹
  refine ⟨M,
    fun k => ∫ s in (-Real.pi)..Real.pi, cN * f s * α k s,
    fun k => ∫ s in (-Real.pi)..Real.pi, cN * f s * β k s, fun t => ?_⟩
  have hsubst : ∫ u in (-Real.pi)..Real.pi, f (t - u) * kernelK N u =
      ∫ s in (t - Real.pi)..(t + Real.pi), f s * kernelK N (t - s) := by
    have h1 := intervalIntegral.integral_comp_sub_left (fun s => f s * kernelK N (t - s)) t
      (a := -Real.pi) (b := Real.pi)
    simp only [sub_sub_cancel, sub_neg_eq_add] at h1
    exact h1
  have hper_s : Function.Periodic (fun s => f s * kernelK N (t - s)) (2 * Real.pi) := by
    intro s
    dsimp only
    rw [hf_per s]
    congr 1
    unfold kernelK kernelW
    have : t - (s + 2 * Real.pi) = (t - s) - 2 * Real.pi := by ring
    rw [this, Real.cos_sub_two_pi]
  have hshift : ∫ s in (t - Real.pi)..(t + Real.pi), f s * kernelK N (t - s) =
      ∫ s in (-Real.pi)..Real.pi, f s * kernelK N (t - s) := by
    calc ∫ s in (t - Real.pi)..(t + Real.pi), f s * kernelK N (t - s)
        = ∫ s in (t - Real.pi)..((t - Real.pi) + 2 * Real.pi), f s * kernelK N (t - s) := by
          congr 1; ring
      _ = ∫ s in (-Real.pi)..((-Real.pi) + 2 * Real.pi), f s * kernelK N (t - s) :=
          hper_s.intervalIntegral_add_eq (t - Real.pi) (-Real.pi)
      _ = ∫ s in (-Real.pi)..Real.pi, f s * kernelK N (t - s) := by
          congr 1; ring
  rw [hsubst, hshift]
  have hexpand : ∀ s, f s * kernelK N (t - s) =
      ∑ k : Fin (M + 1),
        ((cN * f s * α k s) * Real.cos ((k : ℝ) * t) +
         (cN * f s * β k s) * Real.sin ((k : ℝ) * t)) := by
    intro s
    unfold kernelK kernelW
    have hpoly' := hpoly t s
    dsimp only at hpoly'
    rw [hpoly', Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    have hadd := intervalIntegral.integral_add (μ := volume) (a := -Real.pi) (b := Real.pi)
      (f := fun s => cN * f s * α k s * Real.cos ((k : ℝ) * t))
      (g := fun s => cN * f s * β k s * Real.sin ((k : ℝ) * t))
      ((((continuous_const.mul hf_cont).mul (hαβ k).1).mul continuous_const).intervalIntegrable _ _)
      ((((continuous_const.mul hf_cont).mul (hαβ k).2).mul continuous_const).intervalIntegrable _ _)
    rw [hadd, intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  · intro k _
    exact ((((continuous_const.mul hf_cont).mul (hαβ k).1).mul continuous_const).add
      (((continuous_const.mul hf_cont).mul (hαβ k).2).mul continuous_const)).intervalIntegrable _ _

private lemma hasDerivAt_trigPoly {M : ℕ} (a b : Fin (M + 1) → ℝ) (t : ℝ) :
    HasDerivAt
      (fun x => ∑ k : Fin (M + 1), (a k * Real.cos ((k : ℝ) * x) + b k * Real.sin ((k : ℝ) * x)))
      (∑ k : Fin (M + 1),
        (-(a k * (k : ℝ)) * Real.sin ((k : ℝ) * t) + (b k * (k : ℝ)) * Real.cos ((k : ℝ) * t))) t := by
  have hterm : ∀ k : Fin (M + 1),
      HasDerivAt (fun x => a k * Real.cos ((k : ℝ) * x) + b k * Real.sin ((k : ℝ) * x))
        (-(a k * (k : ℝ)) * Real.sin ((k : ℝ) * t) + (b k * (k : ℝ)) * Real.cos ((k : ℝ) * t)) t := by
    intro k
    have hlin : HasDerivAt (fun x => (k : ℝ) * x) (k : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (k : ℝ)
    have hcos : HasDerivAt (fun x => Real.cos ((k : ℝ) * x)) (-Real.sin ((k : ℝ) * t) * (k : ℝ)) t :=
      (Real.hasDerivAt_cos _).comp t hlin
    have hsin : HasDerivAt (fun x => Real.sin ((k : ℝ) * x)) (Real.cos ((k : ℝ) * t) * (k : ℝ)) t :=
      (Real.hasDerivAt_sin _).comp t hlin
    have h1 := hcos.const_mul (a k)
    have h2 := hsin.const_mul (b k)
    convert h1.add h2 using 1
    ring
  simpa using HasDerivAt.fun_sum (fun k _ => hterm k)

private lemma exists_ratTrigPoly_c1_approx_1d {f : ℝ → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf_per : ∀ t, f (t + 2 * Real.pi) = f t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (a b : Fin (M + 1) → ℚ),
      let P : ℝ → ℝ := fun t => ∑ k : Fin (M + 1),
        ((a k : ℝ) * Real.cos ((k : ℝ) * t) + (b k : ℝ) * Real.sin ((k : ℝ) * t))
      (∀ t, |P t - f t| < δ) ∧ (∀ t, |deriv P t - deriv f t| < δ) := by
  have hf_cont : Continuous f := hf_c1.continuous
  have hdf_cont : Continuous (deriv f) := hf_c1.continuous_deriv le_rfl
  have hdf_per : ∀ t, deriv f (t + 2 * Real.pi) = deriv f t := deriv_periodic hf_per
  rcases kernelConv_uniform_approx hf_cont hf_per (half_pos hδ) with ⟨N₁, hN₁⟩
  rcases kernelConv_uniform_approx hdf_cont hdf_per (half_pos hδ) with ⟨N₂, hN₂⟩
  set N := max N₁ N₂
  rcases kernelConv_isRealTrigPoly hf_cont hf_per N with ⟨M, a, b, hg_eq⟩
  set η : ℝ := δ / (4 * ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ))
  have hη : 0 < η := by positivity
  have hqa : ∀ k : Fin (M + 1), ∃ q : ℚ, |(q : ℝ) - a k| < η := fun k => by
    rcases exists_rat_btwn (show a k - η < a k + η by linarith) with ⟨q, hq1, hq2⟩
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hqb : ∀ k : Fin (M + 1), ∃ q : ℚ, |(q : ℝ) - b k| < η := fun k => by
    rcases exists_rat_btwn (show b k - η < b k + η by linarith) with ⟨q, hq1, hq2⟩
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose qa hqa_lt using hqa
  choose qb hqb_lt using hqb
  set P : ℝ → ℝ := fun t => ∑ k : Fin (M + 1),
    ((qa k : ℝ) * Real.cos ((k : ℝ) * t) + (qb k : ℝ) * Real.sin ((k : ℝ) * t))
  set g : ℝ → ℝ := fun t => ∑ k : Fin (M + 1),
    (a k * Real.cos ((k : ℝ) * t) + b k * Real.sin ((k : ℝ) * t))
  refine ⟨M, qa, qb, fun t => ?_, fun t => ?_⟩
  · have hgf : |g t - f t| < δ / 2 := by
      have := hN₁ N (le_max_left _ _) t
      rwa [hg_eq t] at this
    have hPg : |P t - g t| < δ / 2 := by
      have hsub : P t - g t = ∑ k : Fin (M + 1),
          (((qa k : ℝ) - a k) * Real.cos ((k : ℝ) * t) +
           ((qb k : ℝ) - b k) * Real.sin ((k : ℝ) * t)) := by
        dsimp [P, g]; rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hsub]
      calc |∑ k : Fin (M + 1), (((qa k : ℝ) - a k) * Real.cos ((k : ℝ) * t) +
              ((qb k : ℝ) - b k) * Real.sin ((k : ℝ) * t))|
          ≤ ∑ k : Fin (M + 1), |((qa k : ℝ) - a k) * Real.cos ((k : ℝ) * t) +
              ((qb k : ℝ) - b k) * Real.sin ((k : ℝ) * t)| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _k : Fin (M + 1), (2 * η) := by
            apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            intro k _
            calc |((qa k : ℝ) - a k) * Real.cos ((k : ℝ) * t) +
                  ((qb k : ℝ) - b k) * Real.sin ((k : ℝ) * t)|
                ≤ |((qa k : ℝ) - a k) * Real.cos ((k : ℝ) * t)| +
                  |((qb k : ℝ) - b k) * Real.sin ((k : ℝ) * t)| := abs_add_le _ _
              _ = |(qa k : ℝ) - a k| * |Real.cos ((k : ℝ) * t)| +
                  |(qb k : ℝ) - b k| * |Real.sin ((k : ℝ) * t)| := by rw [abs_mul, abs_mul]
              _ ≤ |(qa k : ℝ) - a k| * 1 + |(qb k : ℝ) - b k| * 1 :=
                  add_le_add
                    (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
                    (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
              _ < η + η := by linarith [hqa_lt k, hqb_lt k]
              _ = 2 * η := by ring
        _ = ((M + 1 : ℕ) : ℝ) * (2 * η) := by simp
        _ ≤ δ / 2 := by
            have hM1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
            dsimp [η]
            have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
            rw [show ((M + 1 : ℕ) : ℝ) * (2 * (δ / (4 * ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)))) =
              δ / (2 * ((M + 1 : ℕ) : ℝ)) by field_simp [ne_of_gt hpos]; ring]
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    calc |P t - f t| = |(P t - g t) + (g t - f t)| := by ring_nf
      _ ≤ |P t - g t| + |g t - f t| := abs_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hPg hgf
      _ = δ := by ring
  · have hdg_eq : deriv g t = ∫ u in (-Real.pi)..Real.pi, deriv f (t - u) * kernelK N u := by
      have hg_fun : g = fun x => ∫ u in (-Real.pi)..Real.pi, f (x - u) * kernelK N u :=
        funext (fun x => (hg_eq x).symm)
      rw [hg_fun]
      exact (hasDerivAt_kernelConv hf_c1 hf_per N t).deriv
    have hdgf : |deriv g t - deriv f t| < δ / 2 := by
      rw [hdg_eq]
      exact hN₂ N (le_max_right _ _) t
    have hdP_eq : deriv P t = ∑ k : Fin (M + 1),
        (-((qa k : ℝ) * (k : ℝ)) * Real.sin ((k : ℝ) * t) +
          ((qb k : ℝ) * (k : ℝ)) * Real.cos ((k : ℝ) * t)) :=
      (hasDerivAt_trigPoly (fun k => (qa k : ℝ)) (fun k => (qb k : ℝ)) t).deriv
    have hdg_poly : deriv g t = ∑ k : Fin (M + 1),
        (-(a k * (k : ℝ)) * Real.sin ((k : ℝ) * t) +
          (b k * (k : ℝ)) * Real.cos ((k : ℝ) * t)) :=
      (hasDerivAt_trigPoly a b t).deriv
    have hdPg : |deriv P t - deriv g t| < δ / 2 := by
      rw [hdP_eq, hdg_poly, ← Finset.sum_sub_distrib]
      calc |∑ k : Fin (M + 1),
              ((-((qa k : ℝ) * (k : ℝ)) * Real.sin ((k : ℝ) * t) +
                ((qb k : ℝ) * (k : ℝ)) * Real.cos ((k : ℝ) * t)) -
               (-(a k * (k : ℝ)) * Real.sin ((k : ℝ) * t) +
                (b k * (k : ℝ)) * Real.cos ((k : ℝ) * t)))|
          ≤ ∑ k : Fin (M + 1),
              |((-((qa k : ℝ) * (k : ℝ)) * Real.sin ((k : ℝ) * t) +
                ((qb k : ℝ) * (k : ℝ)) * Real.cos ((k : ℝ) * t)) -
               (-(a k * (k : ℝ)) * Real.sin ((k : ℝ) * t) +
                (b k * (k : ℝ)) * Real.cos ((k : ℝ) * t)))| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _k : Fin (M + 1), (2 * ((M + 1 : ℕ) : ℝ) * η) := by
            apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            intro k _
            have hk_le : (k : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast le_of_lt k.2
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k.1
            have hrew : (-((qa k : ℝ) * (k : ℝ)) * Real.sin ((k : ℝ) * t) +
                ((qb k : ℝ) * (k : ℝ)) * Real.cos ((k : ℝ) * t)) -
               (-(a k * (k : ℝ)) * Real.sin ((k : ℝ) * t) +
                (b k * (k : ℝ)) * Real.cos ((k : ℝ) * t)) =
                -(((qa k : ℝ) - a k) * (k : ℝ) * Real.sin ((k : ℝ) * t)) +
                ((qb k : ℝ) - b k) * (k : ℝ) * Real.cos ((k : ℝ) * t) := by ring
            rw [hrew]
            calc |-(((qa k : ℝ) - a k) * (k : ℝ) * Real.sin ((k : ℝ) * t)) +
                  ((qb k : ℝ) - b k) * (k : ℝ) * Real.cos ((k : ℝ) * t)|
                ≤ |-(((qa k : ℝ) - a k) * (k : ℝ) * Real.sin ((k : ℝ) * t))| +
                  |((qb k : ℝ) - b k) * (k : ℝ) * Real.cos ((k : ℝ) * t)| := abs_add_le _ _
              _ = |(qa k : ℝ) - a k| * (k : ℝ) * |Real.sin ((k : ℝ) * t)| +
                  |(qb k : ℝ) - b k| * (k : ℝ) * |Real.cos ((k : ℝ) * t)| := by
                    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hk_nn]
              _ ≤ |(qa k : ℝ) - a k| * (k : ℝ) * 1 + |(qb k : ℝ) - b k| * (k : ℝ) * 1 :=
                  add_le_add
                    (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity))
                    (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
              _ ≤ |(qa k : ℝ) - a k| * ((M + 1 : ℕ) : ℝ) + |(qb k : ℝ) - b k| * ((M + 1 : ℕ) : ℝ) := by
                  simp only [mul_one]
                  exact add_le_add
                    (mul_le_mul_of_nonneg_left hk_le (abs_nonneg _))
                    (mul_le_mul_of_nonneg_left hk_le (abs_nonneg _))
              _ < η * ((M + 1 : ℕ) : ℝ) + η * ((M + 1 : ℕ) : ℝ) := by
                  have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
                  exact add_lt_add
                    (mul_lt_mul_of_pos_right (hqa_lt k) hMpos)
                    (mul_lt_mul_of_pos_right (hqb_lt k) hMpos)
              _ = 2 * ((M + 1 : ℕ) : ℝ) * η := by ring
        _ = ((M + 1 : ℕ) : ℝ) * (2 * ((M + 1 : ℕ) : ℝ) * η) := by simp
        _ = δ / 2 := by
            have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
            dsimp [η]; field_simp [ne_of_gt hpos]; ring
    calc |deriv P t - deriv f t| = |(deriv P t - deriv g t) + (deriv g t - deriv f t)| := by ring_nf
      _ ≤ |deriv P t - deriv g t| + |deriv g t - deriv f t| := abs_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hdPg hdgf
      _ = δ := by ring

private lemma isRatTrigPoly_contDiff_one {γt : ℝ → Euc 2} (h : IsRatTrigPoly γt) :
    ContDiff ℝ 1 γt := by
  rcases h with ⟨N, a, b, hEq⟩
  rw [contDiff_pi]
  intro j
  have hfun : (fun t => γt t j) = fun t => ∑ k : Fin (N + 1),
      ((a j k : ℝ) * Real.cos ((k : ℝ) * t) + (b j k : ℝ) * Real.sin ((k : ℝ) * t)) :=
    funext (hEq j)
  rw [hfun]
  refine ContDiff.sum (fun k _ => ?_)
  exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private lemma isRatTrigPoly_periodic {γt : ℝ → Euc 2} (h : IsRatTrigPoly γt) :
    ∀ t, γt (t + 2 * Real.pi) = γt t := by
  rcases h with ⟨N, a, b, hEq⟩
  intro t
  ext j
  rw [hEq j, hEq j]
  apply Finset.sum_congr rfl
  intro k _
  have harg : (k : ℝ) * (t + 2 * Real.pi) = (k : ℝ) * t + (k.1 : ℕ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_periodic.nat_mul k.1, Real.sin_periodic.nat_mul k.1]

private lemma exists_ratTrigPoly_c1_approx_2d {γ : ℝ → Euc 2}
    (hγ_c1 : ContDiff ℝ 1 γ) (hγ_per : ∀ t, γ (t + 2 * Real.pi) = γ t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ γt : ℝ → Euc 2,
      IsRatTrigPoly γt ∧
      (∀ t, ‖γt t - γ t‖ < δ) ∧
      (∀ t, ‖deriv γt t - deriv γ t‖ < δ) := by
  have hcoord_c1 : ∀ j : Fin 2, ContDiff ℝ 1 (fun t => γ t j) :=
    contDiff_pi.mp hγ_c1
  have hcoord_per : ∀ j : Fin 2, ∀ t, γ (t + 2 * Real.pi) j = γ t j :=
    fun j t => congrFun (hγ_per t) j
  rcases exists_ratTrigPoly_c1_approx_1d (hcoord_c1 0) (hcoord_per 0) hδ with
    ⟨N₀, a₀, b₀, hP₀_val, hP₀_der⟩
  rcases exists_ratTrigPoly_c1_approx_1d (hcoord_c1 1) (hcoord_per 1) hδ with
    ⟨N₁, a₁, b₁, hP₁_val, hP₁_der⟩
  set N := max N₀ N₁
  set a : Fin 2 → Fin (N + 1) → ℚ := fun j k =>
    if j = 0 then (if h : k.1 < N₀ + 1 then a₀ ⟨k.1, h⟩ else 0)
    else (if h : k.1 < N₁ + 1 then a₁ ⟨k.1, h⟩ else 0)
  set b : Fin 2 → Fin (N + 1) → ℚ := fun j k =>
    if j = 0 then (if h : k.1 < N₀ + 1 then b₀ ⟨k.1, h⟩ else 0)
    else (if h : k.1 < N₁ + 1 then b₁ ⟨k.1, h⟩ else 0)
  set γt : ℝ → Euc 2 := fun t j => ∑ k : Fin (N + 1),
    ((a j k : ℝ) * Real.cos ((k : ℝ) * t) + (b j k : ℝ) * Real.sin ((k : ℝ) * t))
  have hpad : ∀ (M : ℕ) (hMN : M ≤ N) (a' b' : Fin (M + 1) → ℚ) (t : ℝ),
      ∑ k : Fin (N + 1),
        (((if h : k.1 < M + 1 then a' ⟨k.1, h⟩ else 0 : ℚ) : ℝ) * Real.cos ((k : ℝ) * t) +
         ((if h : k.1 < M + 1 then b' ⟨k.1, h⟩ else 0 : ℚ) : ℝ) * Real.sin ((k : ℝ) * t)) =
      ∑ k : Fin (M + 1),
        ((a' k : ℝ) * Real.cos ((k : ℝ) * t) + (b' k : ℝ) * Real.sin ((k : ℝ) * t)) := by
    intro M hMN a' b' t
    refine (Finset.sum_subset (s₁ := Finset.univ.filter (fun k : Fin (N + 1) => k.1 < M + 1))
      (Finset.subset_univ _) ?_).symm.trans ?_
    · intro k _ hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [hk, ↓reduceDIte, Rat.cast_zero, zero_mul, add_zero]
    · refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
        (fun k hk => ?_)
      have hlt : k.1 < M + 1 := (Finset.mem_filter.mp hk).2
      simp only [hlt, ↓reduceDIte]
  have hγt0 : (fun t => γt t 0) = fun t => ∑ k : Fin (N₀ + 1),
      ((a₀ k : ℝ) * Real.cos ((k : ℝ) * t) + (b₀ k : ℝ) * Real.sin ((k : ℝ) * t)) := by
    ext t; exact hpad N₀ (le_max_left _ _) a₀ b₀ t
  have hγt1 : (fun t => γt t 1) = fun t => ∑ k : Fin (N₁ + 1),
      ((a₁ k : ℝ) * Real.cos ((k : ℝ) * t) + (b₁ k : ℝ) * Real.sin ((k : ℝ) * t)) := by
    ext t; exact hpad N₁ (le_max_right _ _) a₁ b₁ t
  have hγt_poly : IsRatTrigPoly γt := ⟨N, a, b, fun _ _ => rfl⟩
  have hγt_diff : Differentiable ℝ γt := (isRatTrigPoly_contDiff_one hγt_poly).differentiable one_ne_zero
  have hγ_diff : Differentiable ℝ γ := hγ_c1.differentiable one_ne_zero
  refine ⟨γt, hγt_poly, fun t => ?_, fun t => ?_⟩
  · rw [pi_norm_lt_iff hδ]
    intro j
    rw [Pi.sub_apply, Real.norm_eq_abs]
    fin_cases j
    · simpa [congrFun hγt0 t] using hP₀_val t
    · simpa [congrFun hγt1 t] using hP₁_val t
  · rw [pi_norm_lt_iff hδ]
    intro j
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hdγt : deriv γt t j = deriv (fun s => γt s j) t :=
      ((hasDerivAt_pi.mp (hγt_diff t).hasDerivAt) j).deriv.symm
    have hdγ : deriv γ t j = deriv (fun s => γ s j) t :=
      ((hasDerivAt_pi.mp (hγ_diff t).hasDerivAt) j).deriv.symm
    rw [hdγt, hdγ]
    fin_cases j
    · simpa [hγt0] using hP₀_der t
    · simpa [hγt1] using hP₁_der t

/-! ### Part 4: Proposition 8.1 (Step 3 and Full Statement) -/

theorem prop_8_1_jordan_trig_step3_proved
    (JC : JordanCurveHomotopyInput)
    (Ω V : Set (Euc 2)) (x₀ : Euc 2) (γ : ℝ → Euc 2) (η₀ ε : ℝ)
    (_hΩ_open : IsOpen Ω) (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hx₀ : x₀ ∈ V) (hV_sub : closure V ⊆ Ω)
    (hV_vol : volume (Ω \ V) < ENNReal.ofReal (ε / 2))
    (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ_per : ∀ t, γ (t + 2 * Real.pi) = γ t)
    (hγ_reg : ∀ t, deriv γ t ≠ 0)
    (hγ_inj : Function.Injective (fun t : Set.Ico (0 : ℝ) (2 * Real.pi) => γ t))
    (hγ_fr : frontier V = Set.range γ)
    (hη₀ : 0 < η₀) (hε : 0 < ε)
    (hN_sub : ∀ z, (∃ t, dist z (γ t) ≤ η₀) → z ∈ Ω ∧ z ≠ x₀)
    (hN_vol : volume {z | ∃ t, dist z (γ t) ≤ η₀} < ENNReal.ofReal (ε / 2)) :
    ∃ G : Set (Euc 2),
      IsAnalyticJordanDomain G ∧ x₀ ∈ G ∧ closure G ⊆ Ω ∧
      volume (Ω \ G) < ENNReal.ofReal ε := by
  have hγ_cont : Continuous γ := hγ_c1.continuous
  have hdγ_cont : Continuous (deriv γ) := hγ_c1.continuous_deriv le_rfl
  have hdγ_per : ∀ t, deriv γ (t + 2 * Real.pi) = deriv γ t := deriv_periodic hγ_per
  -- Step A: Positive lower bound `v_min` on `‖deriv γ t‖`.
  have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have hIcc_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, le_of_lt hpi2⟩
  rcases isCompact_Icc.exists_isMinOn hIcc_ne hdγ_cont.norm.continuousOn with ⟨t_min, _, ht_min⟩
  set v_min : ℝ := ‖deriv γ t_min‖
  have hv_min_pos : 0 < v_min := norm_pos_iff.mpr (hγ_reg t_min)
  have hv_min_le : ∀ t : ℝ, v_min ≤ ‖deriv γ t‖ := by
    intro t
    have hper' : Function.Periodic (deriv γ) (2 * Real.pi) := hdγ_per
    set k : ℤ := ⌊t / (2 * Real.pi)⌋
    set t' : ℝ := t - (k : ℝ) * (2 * Real.pi)
    have ht'_mem : t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 : (k : ℝ) * (2 * Real.pi) ≤ t := (le_div_iff₀ hpi2).mp (Int.floor_le _)
      have h2 : t < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one _)
      exact ⟨by linarith, by linarith⟩
    have hEq : deriv γ t = deriv γ t' := by
      have : t = t' + (k : ℝ) * (2 * Real.pi) := by dsimp [t']; ring
      rw [this]; exact hper'.int_mul k t'
    rw [hEq]
    exact ht_min ht'_mem
  -- Step B: Uniform continuity radius `θ₁ ∈ (0, π / 2)` for `deriv γ`.
  have hdγ_uc := periodic_uniformContinuous hdγ_cont hdγ_per
  rw [Metric.uniformContinuous_iff] at hdγ_uc
  rcases hdγ_uc (v_min / 4) (by positivity) with ⟨δ_uc, hδ_uc, hδ_uc_prop⟩
  set θ₁ : ℝ := min (δ_uc / 2) (Real.pi / 2)
  have hθ₁_pos : 0 < θ₁ := lt_min (half_pos hδ_uc) (half_pos Real.pi_pos)
  have hθ₁_lt_uc : θ₁ < δ_uc := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hθ₁_le_pi2 : θ₁ ≤ Real.pi / 2 := min_le_right _ _
  have hdγ_close : ∀ s t : ℝ, |s - t| ≤ θ₁ → ‖deriv γ s - deriv γ t‖ < v_min / 4 := by
    intro s t hst
    have hdist : dist s t < δ_uc := by rw [Real.dist_eq]; exact lt_of_le_of_lt hst hθ₁_lt_uc
    simpa [dist_eq_norm] using hδ_uc_prop hdist
  -- Step C: Positive separation `d₁ > 0` for distant pairs `(s, t)` with `θ₁ ≤ t - s ≤ 2π - θ₁`.
  set K : Set (ℝ × ℝ) :=
    (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ∩
    {p : ℝ × ℝ | θ₁ ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 2 * Real.pi - θ₁}
  have hK_compact : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    have h1 : IsClosed {p : ℝ × ℝ | θ₁ ≤ p.2 - p.1} :=
      isClosed_le continuous_const (continuous_snd.sub continuous_fst)
    have h2 : IsClosed {p : ℝ × ℝ | p.2 - p.1 ≤ 2 * Real.pi - θ₁} :=
      isClosed_le (continuous_snd.sub continuous_fst) continuous_const
    exact h1.inter h2
  have hK_ne : K.Nonempty := by
    refine ⟨(0, Real.pi), ⟨⟨le_rfl, le_of_lt hpi2⟩, ⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩⟩,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  have hdist_cont : Continuous (fun p : ℝ × ℝ => dist (γ p.1) (γ p.2)) :=
    (hγ_cont.comp continuous_fst).dist (hγ_cont.comp continuous_snd)
  rcases hK_compact.exists_isMinOn hK_ne hdist_cont.continuousOn with ⟨p_min, hp_min, hp_min_le⟩
  set d₁ : ℝ := dist (γ p_min.1) (γ p_min.2)
  have hd₁_pos : 0 < d₁ := by
    rw [dist_pos]
    intro hEq
    rcases hp_min with ⟨⟨⟨hs0, _⟩, ⟨_, ht2⟩⟩, hlo, hhi⟩
    by_cases ht_lt : p_min.2 < 2 * Real.pi
    · have hs_lt : p_min.1 < 2 * Real.pi := by linarith
      have hsub_eq : (⟨p_min.1, ⟨hs0, hs_lt⟩⟩ : Set.Ico (0 : ℝ) (2 * Real.pi)) =
          ⟨p_min.2, ⟨by linarith, ht_lt⟩⟩ := hγ_inj hEq
      have : p_min.1 = p_min.2 := congrArg Subtype.val hsub_eq
      linarith
    · have ht_eq : p_min.2 = 2 * Real.pi := le_antisymm ht2 (not_lt.mp ht_lt)
      have hs_pos : 0 < p_min.1 := by linarith
      have hs_lt : p_min.1 < 2 * Real.pi := by linarith
      have hγ_end : γ p_min.2 = γ 0 := by rw [ht_eq]; simpa using hγ_per 0
      rw [hγ_end] at hEq
      have hsub_eq : (⟨p_min.1, ⟨hs0, hs_lt⟩⟩ : Set.Ico (0 : ℝ) (2 * Real.pi)) =
          ⟨0, ⟨le_rfl, hpi2⟩⟩ := hγ_inj hEq
      have : p_min.1 = 0 := congrArg Subtype.val hsub_eq
      linarith
  -- Step D: Obtain rational trigonometric polynomial `γt` within `δ` in `C^1`.
  set δ : ℝ := min η₀ (min (v_min / 4) (d₁ / 2))
  have hδ_pos : 0 < δ := lt_min hη₀ (lt_min (by positivity) (half_pos hd₁_pos))
  rcases exists_ratTrigPoly_c1_approx_2d hγ_c1 hγ_per hδ_pos with ⟨γt, hγt_poly, hγt_val, hγt_der⟩
  have hγt_c1 : ContDiff ℝ 1 γt := isRatTrigPoly_contDiff_one hγt_poly
  have hγt_diff : Differentiable ℝ γt := hγt_c1.differentiable one_ne_zero
  have hγt_per : ∀ t, γt (t + 2 * Real.pi) = γt t := isRatTrigPoly_periodic hγt_poly
  have hγt_dist : ∀ t, dist (γt t) (γ t) < η₀ := fun t => by
    rw [dist_eq_norm]
    exact lt_of_lt_of_le (hγt_val t) (min_le_left _ _)
  have hγt_reg : ∀ t, deriv γt t ≠ 0 := by
    intro t hzero
    have h1 := hv_min_le t
    have h2 : ‖deriv γt t - deriv γ t‖ < v_min / 4 :=
      lt_of_lt_of_le (hγt_der t) (le_trans (min_le_right _ _) (min_le_left _ _))
    rw [hzero, zero_sub, norm_neg] at h2
    linarith
  -- Local injectivity for `0 < s - t ≤ θ₁` via 1D MVT on the dominant coordinate of `deriv γ t`.
  have hlocal_ne : ∀ t s : ℝ, t < s → s - t ≤ θ₁ → γt s ≠ γt t := by
    intro t s hts hst_le hEq
    have hv : v_min ≤ ‖deriv γ t‖ := hv_min_le t
    have hex_j : ∃ j : Fin 2, v_min ≤ |deriv γ t j| := by
      by_contra hno
      push Not at hno
      have hlt : ‖deriv γ t‖ < v_min := by
        rw [pi_norm_lt_iff hv_min_pos]
        intro j; simpa [Real.norm_eq_abs] using hno j
      linarith
    rcases hex_j with ⟨j, hj⟩
    have hf_cont : Continuous (fun u => γt u j) := (continuous_apply j).comp hγt_c1.continuous
    have hf_diff : Differentiable ℝ (fun u => γt u j) :=
      fun u => ((hasDerivAt_pi.mp (hγt_diff u).hasDerivAt) j).differentiableAt
    rcases exists_deriv_eq_slope (fun u => γt u j) hts hf_cont.continuousOn
      (fun u _ => (hf_diff u).differentiableWithinAt) with ⟨u, hu, hslope⟩
    have hzero_slope : deriv (fun x => γt x j) u = 0 := by
      rw [hslope, congrFun hEq j, sub_self, zero_div]
    have hderiv_j : deriv (fun x => γt x j) u = deriv γt u j :=
      ((hasDerivAt_pi.mp (hγt_diff u).hasDerivAt) j).deriv
    rw [hderiv_j] at hzero_slope
    have hu_close : |u - t| ≤ θ₁ := by
      rw [abs_of_pos (by linarith [hu.1])]
      linarith [hu.2]
    have h1 : ‖deriv γt u - deriv γ u‖ < v_min / 4 :=
      lt_of_lt_of_le (hγt_der u) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : ‖deriv γ u - deriv γ t‖ < v_min / 4 := hdγ_close u t hu_close
    have h3 : ‖deriv γt u - deriv γ t‖ < v_min / 2 := by
      have : deriv γt u - deriv γ t = (deriv γt u - deriv γ u) + (deriv γ u - deriv γ t) := by abel
      rw [this]
      linarith [norm_add_le (deriv γt u - deriv γ u) (deriv γ u - deriv γ t)]
    have h4 : |deriv γt u j - deriv γ t j| ≤ ‖deriv γt u - deriv γ t‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (deriv γt u - deriv γ t) j
    rw [hzero_slope, zero_sub, abs_neg] at h4
    linarith
  have hγt_inj : Function.Injective (fun t : Set.Ico (0 : ℝ) (2 * Real.pi) => γt t) := by
    intro a b hab
    by_contra hne
    have hval_ne : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    suffices hlt_ne : ∀ x y : Set.Ico (0 : ℝ) (2 * Real.pi), x.1 < y.1 → γt x.1 ≠ γt y.1 by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact hlt_ne a b hlt hab
      · exact hlt_ne b a hgt hab.symm
    intro x y hxy hEq
    by_cases h1 : y.1 - x.1 ≤ θ₁
    · exact hlocal_ne x.1 y.1 hxy h1 hEq.symm
    · by_cases h2 : 2 * Real.pi - (y.1 - x.1) ≤ θ₁
      · have hlt : y.1 < x.1 + 2 * Real.pi := by linarith [x.2.1, y.2.2]
        have hle : (x.1 + 2 * Real.pi) - y.1 ≤ θ₁ := by linarith
        have hEq' : γt (x.1 + 2 * Real.pi) = γt y.1 := by rw [hγt_per]; exact hEq
        exact hlocal_ne y.1 (x.1 + 2 * Real.pi) hlt hle hEq'
      · have hmemK : (x.1, y.1) ∈ K :=
          ⟨⟨⟨x.2.1, le_of_lt x.2.2⟩, ⟨y.2.1, le_of_lt y.2.2⟩⟩,
           ⟨le_of_not_ge h1, by linarith [not_le.mp h2]⟩⟩
        have hd_le : d₁ ≤ dist (γ x.1) (γ y.1) := hp_min_le hmemK
        have hx_d : dist (γt x.1) (γ x.1) < d₁ / 2 := by
          rw [dist_eq_norm]
          exact lt_of_lt_of_le (hγt_val x.1) (le_trans (min_le_right _ _) (min_le_right _ _))
        have hy_d : dist (γt y.1) (γ y.1) < d₁ / 2 := by
          rw [dist_eq_norm]
          exact lt_of_lt_of_le (hγt_val y.1) (le_trans (min_le_right _ _) (min_le_right _ _))
        have htri : dist (γ x.1) (γ y.1) ≤ dist (γt x.1) (γ x.1) + dist (γt y.1) (γ y.1) := by
          calc dist (γ x.1) (γ y.1)
              ≤ dist (γ x.1) (γt y.1) + dist (γt y.1) (γ y.1) := dist_triangle _ _ _
            _ = dist (γt x.1) (γ x.1) + dist (γt y.1) (γ y.1) := by rw [← hEq, dist_comm]
        linarith
  -- Step E: Apply the classical Jordan curve & straight-line homotopy input `JC`,
  -- and prove the collar interior-preservation deduction (`x₀ ∈ G`, `closure G ⊆ Ω`, `V \ N ⊆ G`).
  obtain ⟨_, _, _, _, _, hV_eq⟩ := JC.jordan_domain γ hγ_c1 hγ_per hγ_reg hγ_inj
  have hV_int : V = JC.interior γ := hV_eq V hV_open hV_bdd hγ_fr
  obtain ⟨hG_open, hG_bdd, hG_conn, hG_sc, hG_fr, _⟩ :=
    JC.jordan_domain γt hγt_c1 hγt_per hγt_reg hγt_inj
  set G : Set (Euc 2) := JC.interior γt
  have hoff_collar : ∀ z, z ∉ {z | ∃ t, dist z (γ t) ≤ η₀} → (z ∈ V ↔ z ∈ G) := by
    intro z hzN
    have hfar : ∀ t, dist (γt t) (γ t) < dist z (γ t) := by
      intro t
      have hlt : η₀ < dist z (γ t) := by
        by_contra hle
        exact hzN ⟨t, not_lt.mp hle⟩
      exact lt_trans (hγt_dist t) hlt
    rw [hV_int]
    exact JC.straight_line_homotopy γ γt z
      hγ_c1 hγ_per hγ_reg hγ_inj hγt_c1 hγt_per hγt_reg hγt_inj hfar
  have hVG_sub : (V \ {z | ∃ t, dist z (γ t) ≤ η₀}) ⊆ G :=
    fun z ⟨hzV, hzN⟩ => (hoff_collar z hzN).mp hzV
  have hx₀_notN : x₀ ∉ {z | ∃ t, dist z (γ t) ≤ η₀} :=
    fun h => (hN_sub x₀ h).2 rfl
  have hx₀_G : x₀ ∈ G := (hoff_collar x₀ hx₀_notN).mp hx₀
  have hG_sub : closure G ⊆ Ω := by
    intro z hz
    by_cases hzN : z ∈ {z | ∃ t, dist z (γ t) ≤ η₀}
    · exact (hN_sub z hzN).1
    · by_cases hzG : z ∈ G
      · exact hV_sub (subset_closure ((hoff_collar z hzN).mpr hzG))
      · have hz_fr : z ∈ frontier G := ⟨hz, by rwa [hG_open.interior_eq]⟩
        rw [hG_fr] at hz_fr
        rcases hz_fr with ⟨t, rfl⟩
        exact (hN_sub (γt t) ⟨t, le_of_lt (hγt_dist t)⟩).1
  refine ⟨G, ⟨hG_open, hG_bdd, hG_conn, hG_sc, γt,
    ⟨hγt_poly, hγt_per, hγt_reg, hγt_inj⟩, hG_fr⟩, hx₀_G, hG_sub, ?_⟩
  have hdiff_sub : Ω \ G ⊆ (Ω \ V) ∪ {z | ∃ t, dist z (γ t) ≤ η₀} := by
    intro z ⟨hzΩ, hzG⟩
    by_cases hzV : z ∈ V
    · right
      by_contra hzN
      exact hzG (hVG_sub ⟨hzV, hzN⟩)
    · exact Or.inl ⟨hzΩ, hzV⟩
  calc volume (Ω \ G)
      ≤ volume ((Ω \ V) ∪ {z | ∃ t, dist z (γ t) ≤ η₀}) := measure_mono hdiff_sub
    _ ≤ volume (Ω \ V) + volume {z | ∃ t, dist z (γ t) ≤ η₀} := measure_union_le _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hV_vol hN_vol
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (le_of_lt (half_pos hε)) (le_of_lt (half_pos hε))]
        ring_nf

theorem prop_8_1_jordan_proved
    (JC : JordanCurveHomotopyInput)
    (Ω : Set (Euc 2)) (x₀ : Euc 2) (ε : ℝ)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    (hx₀ : x₀ ∈ Ω) (hε : 0 < ε) :
    ∃ G : Set (Euc 2),
      IsAnalyticJordanDomain G ∧ x₀ ∈ G ∧ closure G ⊆ Ω ∧
      volume (Ω \ G) < ENNReal.ofReal ε := by
  rcases smooth_jordan_approx_proved Ω x₀ ε hΩ_open hΩ_bdd hΩ_conn hx₀ hε with
    ⟨V, γ, η₀, hV_open, hV_bdd, hx₀V, hV_sub, hV_vol,
     hγ_c1, hγ_per, hγ_reg, hγ_inj, hγ_fr, hη₀, hN_sub, hN_vol⟩
  exact prop_8_1_jordan_trig_step3_proved JC Ω V x₀ γ η₀ ε
    hΩ_open hV_open hV_bdd hx₀V hV_sub hV_vol
    hγ_c1 hγ_per hγ_reg hγ_inj hγ_fr hη₀ hε hN_sub hN_vol

end HaloDisproof
