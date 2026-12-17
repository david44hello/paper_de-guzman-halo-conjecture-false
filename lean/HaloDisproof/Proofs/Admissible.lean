/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import HaloDisproof.Defs.Construction
public import HaloDisproof.Defs.Analysis
public import HaloDisproof.Proofs.Lifting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Proof of Proposition 5.3 (Simultaneous Parameter Admissibility of `P_0`)

Pure Mathlib proof that for every sufficiently large integer `P_0 ≥ 2`, all four admissibility
inequalities of Section 5.4 hold simultaneously for `k = 1, ..., m`. -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open Finset
open scoped Classical

private lemma two_pow_ge_sq : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | n + 1, h => by
      by_cases h4 : 4 ≤ n
      · have ih := two_pow_ge_sq n h4
        have hstep : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
        calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := hstep
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (n + 1) := by ring
      · have : n = 3 := by omega
        subst this; norm_num

private lemma exists_exp_beat_poly (A B c ε : ℝ) (hA : 0 < A) (hB : 1 ≤ B)
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ P_min : ℕ, ∀ P0 ≥ P_min, A * B ^ P0 * Real.exp (-c * (2 : ℝ) ^ P0) < ε := by
  set L1 : ℝ := max 0 (Real.log (A / ε)) + 1
  set L2 : ℝ := Real.log B + 1
  have hL1_pos : 0 < L1 := by positivity
  have hL2_pos : 0 < L2 := by linarith [Real.log_nonneg hB]
  obtain ⟨P_min, hP_min⟩ := exists_nat_gt (max 4 ((L1 + L2) / c + 1))
  refine ⟨P_min, fun P0 hP0 => ?_⟩
  have hP0_r : max 4 ((L1 + L2) / c + 1) < (P0 : ℝ) := lt_of_lt_of_le hP_min (by exact_mod_cast hP0)
  have hP0_4 : 4 ≤ P0 := by
    have : (4 : ℝ) < (P0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hP0_r
    exact_mod_cast le_of_lt this
  have hP0_c : (L1 + L2) / c + 1 < (P0 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hP0_r
  have hP0_ge1 : (1 : ℝ) ≤ (P0 : ℝ) := by
    have : (4 : ℝ) < (P0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hP0_r; linarith
  have h2pow : (P0 : ℝ) ^ 2 ≤ (2 : ℝ) ^ P0 := by exact_mod_cast two_pow_ge_sq P0 hP0_4
  have hquad : L1 + (P0 : ℝ) * L2 < c * (2 : ℝ) ^ P0 := by
    have hlt_c : (L1 + L2) / c < (P0 : ℝ) := by linarith
    have hmul : L1 + L2 < c * (P0 : ℝ) := by
      have := (div_lt_iff₀ hc).mp hlt_c; linarith
    have h1 : L1 + (P0 : ℝ) * L2 ≤ (P0 : ℝ) * (L1 + L2) := by nlinarith
    have h2 : (P0 : ℝ) * (L1 + L2) < (P0 : ℝ) * (c * (P0 : ℝ)) :=
      mul_lt_mul_of_pos_left hmul (by linarith)
    have h3 : c * (P0 : ℝ) ^ 2 ≤ c * (2 : ℝ) ^ P0 := mul_le_mul_of_nonneg_left h2pow hc.le
    nlinarith
  have hpos_prod : 0 < A * B ^ P0 := mul_pos hA (pow_pos (by linarith) P0)
  have hlog : Real.log (A * B ^ P0 * Real.exp (-c * (2 : ℝ) ^ P0)) < Real.log ε := by
    rw [Real.log_mul hpos_prod.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hA.ne' (pow_pos (by linarith) P0).ne', Real.log_pow]
    have hAε : Real.log A - Real.log ε = Real.log (A / ε) := (Real.log_div hA.ne' hε.ne').symm
    have hL1_ge : Real.log (A / ε) < L1 := by
      dsimp only [L1]; linarith [le_max_right (0 : ℝ) (Real.log (A / ε))]
    have hBP : (P0 : ℝ) * Real.log B ≤ (P0 : ℝ) * L2 :=
      mul_le_mul_of_nonneg_left (by dsimp only [L2]; linarith) (by linarith)
    linarith
  exact (Real.log_lt_log_iff (by positivity) hε).mp hlog

private lemma exists_two_neg_pow_le (C B : ℝ) (a : ℕ) (ha : 1 ≤ a) (hB : 0 < B) :
    ∃ P_min : ℕ, ∀ P0 ≥ P_min, C * (2 : ℝ) ^ (-((a * P0 : ℕ) : ℤ)) ≤ B := by
  obtain ⟨P_min, hP_min⟩ := exists_nat_gt (max 0 (C / B))
  refine ⟨P_min, fun P0 hP0 => ?_⟩
  have hC_lt : C / B < (P0 : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hP_min (by exact_mod_cast hP0))
  have h2_ge : (P0 : ℝ) ≤ (2 : ℝ) ^ (a * P0) := by
    have h1 : P0 ≤ a * P0 := Nat.le_mul_of_pos_left P0 (by omega)
    have h2 : a * P0 ≤ 2 ^ (a * P0) := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast le_trans h1 h2
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have hCB : C < B * (P0 : ℝ) := by have := (div_lt_iff₀ hB).mp hC_lt; linarith
  have hBP : B * (P0 : ℝ) ≤ B * (2 : ℝ) ^ (a * P0) := mul_le_mul_of_nonneg_left h2_ge hB.le
  linarith

private lemma meshRho_eq_mul (p : ℝ) (m P0 k : ℕ) (hk : 1 ≤ k) :
    meshRho p m P0 k = rho0 p m * (2 : ℝ) ^ (-((P0 * 8 ^ k : ℕ) : ℤ)) := by
  unfold meshRho rhoExp rho0 bandPt
  rw [ite_eq_right (fun h => absurd h (by omega : k ≠ 0)),
    Nat.cast_add, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma meshRho_zero_eq (p : ℝ) (m P0 : ℕ) :
    meshRho p m P0 0 = rho0 p m := by
  unfold meshRho rhoExp rho0 bandPt; simp

private lemma subdivExp_ge_seven (p : ℝ) (m P0 k : ℕ) (hk : 1 ≤ k) :
    7 * P0 ≤ subdivExp p m P0 k := by
  unfold subdivExp rhoExp
  rw [ite_eq_right (fun h => absurd h (by omega : k ≠ 0))]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp; omega
  · rw [ite_eq_right (fun h => absurd h (by omega : k - 1 ≠ 0))]
    have h8 : 8 ^ k = 8 * 8 ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have h1 : 1 ≤ 8 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    have hmul : 7 * P0 ≤ 7 * P0 * 8 ^ (k - 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [h8]
    have hsub : bandExp p m + P0 * (8 * 8 ^ (k - 1)) - (bandExp p m + P0 * 8 ^ (k - 1)) =
        7 * P0 * 8 ^ (k - 1) := by
      have : P0 * (8 * 8 ^ (k - 1)) = P0 * 8 ^ (k - 1) + 7 * P0 * 8 ^ (k - 1) := by ring
      omega
    rw [hsub]; exact hmul

private lemma rho_div_sigma_cube (p : ℝ) (m P0 k : ℕ) (hk : 1 ≤ k) :
    meshRho p m P0 k / (meshRho p m P0 (k - 1)) ^ 3 ≤
      (rho0 p m) ^ (-2 : ℤ) * (2 : ℝ) ^ (-((5 * P0 : ℕ) : ℤ)) := by
  have hr0_pos : 0 < rho0 p m := by unfold rho0 bandPt; positivity
  rw [meshRho_eq_mul p m P0 k hk]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.sub_self, meshRho_zero_eq]
    have h8 : P0 * 8 ^ 1 = 8 * P0 := by ring
    rw [h8]
    have hle : (2 : ℝ) ^ (-((8 * P0 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((5 * P0 : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hEq : rho0 p m * (2 : ℝ) ^ (-((8 * P0 : ℕ) : ℤ)) / (rho0 p m) ^ 3 =
        (rho0 p m) ^ (-2 : ℤ) * (2 : ℝ) ^ (-((8 * P0 : ℕ) : ℤ)) := by
      rw [show (rho0 p m) ^ (-2 : ℤ) = ((rho0 p m) ^ 2)⁻¹ by rw [zpow_neg, zpow_ofNat]]
      field_simp [hr0_pos.ne']
    rw [hEq]; exact mul_le_mul_of_nonneg_left hle (by positivity)
  · rw [meshRho_eq_mul p m P0 (k - 1) (by omega)]
    have h8 : 8 ^ k = 8 * 8 ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have hdiv_pow : (2 : ℝ) ^ (-((P0 * 8 ^ k : ℕ) : ℤ)) /
        ((2 : ℝ) ^ (-((P0 * 8 ^ (k - 1) : ℕ) : ℤ))) ^ 3 =
        (2 : ℝ) ^ (-((5 * P0 * 8 ^ (k - 1) : ℕ) : ℤ)) := by
      rw [← zpow_natCast ((2 : ℝ) ^ _), ← zpow_mul, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast [h8]; ring
    have hEq : rho0 p m * (2 : ℝ) ^ (-((P0 * 8 ^ k : ℕ) : ℤ)) /
        (rho0 p m * (2 : ℝ) ^ (-((P0 * 8 ^ (k - 1) : ℕ) : ℤ))) ^ 3 =
        (rho0 p m) ^ (-2 : ℤ) * (2 : ℝ) ^ (-((5 * P0 * 8 ^ (k - 1) : ℕ) : ℤ)) := by
      rw [mul_pow, mul_div_mul_comm, hdiv_pow,
        show (rho0 p m) ^ (-2 : ℤ) = ((rho0 p m) ^ 2)⁻¹ by rw [zpow_neg, zpow_ofNat]]
      field_simp [hr0_pos.ne']
    rw [hEq]
    have h1 : 1 ≤ 8 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    have h5le : 5 * P0 ≤ 5 * P0 * 8 ^ (k - 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hle : (2 : ℝ) ^ (-((5 * P0 * 8 ^ (k - 1) : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((5 * P0 : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    exact mul_le_mul_of_nonneg_left hle (by positivity)

private lemma sigma_sq_div_rho_ge (p : ℝ) (m P0 k : ℕ) (hk : 1 ≤ k) :
    rho0 p m * (2 : ℝ) ^ (6 * P0) ≤ (meshRho p m P0 (k - 1)) ^ 2 / meshRho p m P0 k := by
  have hr0_pos : 0 < rho0 p m := by unfold rho0 bandPt; positivity
  rw [meshRho_eq_mul p m P0 k hk]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.sub_self, meshRho_zero_eq]
    have h8 : P0 * 8 ^ 1 = 8 * P0 := by ring
    rw [h8, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv, inv_inv]
    have hEq : (rho0 p m) ^ 2 * ((rho0 p m)⁻¹ * (2 : ℝ) ^ (8 * P0)) =
        rho0 p m * (2 : ℝ) ^ (8 * P0) := by field_simp [hr0_pos.ne']
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) hr0_pos.le
  · rw [meshRho_eq_mul p m P0 (k - 1) (by omega)]
    have h8 : 8 ^ k = 8 * 8 ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have hEq : (rho0 p m * (2 : ℝ) ^ (-((P0 * 8 ^ (k - 1) : ℕ) : ℤ))) ^ 2 /
        (rho0 p m * (2 : ℝ) ^ (-((P0 * 8 ^ k : ℕ) : ℤ))) =
        rho0 p m * (2 : ℝ) ^ (6 * P0 * 8 ^ (k - 1)) := by
      rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ _), ← zpow_mul, mul_div_mul_comm,
        ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : (-((P0 * 8 ^ (k - 1) : ℕ) : ℤ)) * (2 : ℕ) - -((P0 * 8 ^ k : ℕ) : ℤ) =
          ((6 * P0 * 8 ^ (k - 1) : ℕ) : ℤ) := by push_cast [h8]; ring
      rw [hexp, zpow_natCast]; field_simp [hr0_pos.ne']
    rw [hEq]
    have h1 : 1 ≤ 8 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_mul_of_pos_right _ (by omega))) hr0_pos.le

private lemma admissible_NU (d : ℕ) (hd : d = 1 ∨ d = 2) (p : ℝ) (m deltaExp : ℕ) (hm : 1 ≤ m) :
    ∃ P_min : ℕ, ∀ P0 ≥ P_min,
      2 * countNU d p m P0 deltaExp *
        Real.exp (-(tau m) ^ 2 /
          (128 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d)) < 1 / 4 := by
  set r0 := rho0 p m
  set δ := (2 : ℝ) ^ (-(deltaExp : ℤ))
  have hr0_pos : 0 < r0 := by unfold r0 rho0 bandPt; positivity
  have hδ_pos : 0 < δ := by positivity
  have hd_pos : 1 ≤ d := by rcases hd with rfl | rfl <;> omega
  set A_U : ℝ := 2 * (2 + (m : ℝ) * (δ * r0) ^ (-((d + 1 : ℕ) : ℤ))) ^ (stageLambda m)
  set B_U : ℝ := ((2 : ℝ) ^ (8 ^ m * (d + 1))) ^ (stageLambda m)
  set c_U : ℝ := (tau m) ^ 2 / (128 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * r0 ^ d)
  have hAU_pos : 0 < A_U := by positivity
  have hBU_ge1 : 1 ≤ B_U := one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hcU_pos : 0 < c_U := by unfold c_U tau stageLambda; positivity
  obtain ⟨P6, hP6⟩ := exists_exp_beat_poly A_U B_U c_U (1 / 4) hAU_pos hBU_ge1 hcU_pos (by norm_num)
  refine ⟨P6, fun P0 hP0 => ?_⟩
  have hNU_le : 2 * countNU d p m P0 deltaExp ≤ A_U * B_U ^ P0 := by
    unfold countNU
    have hterm : ∀ k ∈ Finset.Icc 1 m,
        (δ * meshRho p m P0 k) ^ (-((d + 1 : ℕ) : ℤ)) ≤
        (δ * r0) ^ (-((d + 1 : ℕ) : ℤ)) * ((2 : ℝ) ^ (8 ^ m * (d + 1))) ^ P0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [meshRho_eq_mul p m P0 k hk.1, ← mul_assoc, mul_zpow]
      have hz : ((2 : ℝ) ^ (-((P0 * 8 ^ k : ℕ) : ℤ))) ^ (-((d + 1 : ℕ) : ℤ)) =
          ((2 : ℝ) ^ (P0 * 8 ^ k)) ^ (d + 1) := by
        rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, inv_pow, inv_inv]
      rw [hz]
      have hpow_le : ((2 : ℝ) ^ (P0 * 8 ^ k)) ^ (d + 1) ≤ ((2 : ℝ) ^ (8 ^ m * (d + 1))) ^ P0 := by
        rw [← pow_mul, ← pow_mul]
        refine pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
        have h8 : 8 ^ k ≤ 8 ^ m := Nat.pow_le_pow_right (by decide) hk.2
        calc P0 * 8 ^ k * (d + 1) ≤ P0 * 8 ^ m * (d + 1) := by gcongr
          _ = 8 ^ m * (d + 1) * P0 := by ring
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hsum_le : 2 + ∑ k ∈ Finset.Icc 1 m, (δ * meshRho p m P0 k) ^ (-((d + 1 : ℕ) : ℤ)) ≤
        (2 + (m : ℝ) * (δ * r0) ^ (-((d + 1 : ℕ) : ℤ))) * ((2 : ℝ) ^ (8 ^ m * (d + 1))) ^ P0 := by
      have hB1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (8 ^ m * (d + 1))) ^ P0 :=
        one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have hS : ∑ k ∈ Finset.Icc 1 m, (δ * meshRho p m P0 k) ^ (-((d + 1 : ℕ) : ℤ)) ≤
          (m : ℝ) * ((δ * r0) ^ (-((d + 1 : ℕ) : ℤ)) * ((2 : ℝ) ^ (8 ^ m * (d + 1))) ^ P0) := by
        calc _ ≤ ∑ _k ∈ Finset.Icc 1 m,
              ((δ * r0) ^ (-((d + 1 : ℕ) : ℤ)) * ((2 : ℝ) ^ (8 ^ m * (d + 1))) ^ P0) :=
              Finset.sum_le_sum hterm
          _ = (m : ℝ) * _ := by simp [Nat.card_Icc]
      nlinarith
    have hpow := pow_le_pow_left₀ (by
      have : 0 ≤ ∑ k ∈ Finset.Icc 1 m, (δ * meshRho p m P0 k) ^ (-((d + 1 : ℕ) : ℤ)) :=
        Finset.sum_nonneg (fun k _ => by have := meshRho_pos p m P0 k; positivity)
      linarith) hsum_le (stageLambda m)
    rw [mul_pow, pow_right_comm ((2 : ℝ) ^ (8 ^ m * (d + 1))) P0 (stageLambda m)] at hpow
    have h2 : 2 * (2 + ∑ k ∈ Finset.Icc 1 m, (δ * meshRho p m P0 k) ^ (-((d + 1 : ℕ) : ℤ))) ^ (stageLambda m) ≤
        A_U * B_U ^ P0 := by dsimp only [A_U, B_U]; nlinarith
    exact h2
  have hexp_le : Real.exp (-(tau m) ^ 2 /
      (128 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d)) ≤
      Real.exp (-c_U * (2 : ℝ) ^ P0) := by
    apply Real.exp_le_exp.mpr
    rw [meshRho_eq_mul p m P0 1 le_rfl, mul_pow]
    have h8 : P0 * 8 ^ 1 = 8 * P0 := by ring
    rw [h8, zpow_neg, zpow_natCast, inv_pow]
    have hEq : -(tau m) ^ 2 / (128 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (r0 ^ d * (((2 : ℝ) ^ (8 * P0)) ^ d)⁻¹)) =
        -c_U * ((2 : ℝ) ^ (8 * P0)) ^ d := by
      dsimp only [c_U]; field_simp
    rw [hEq]
    have h2le : (2 : ℝ) ^ P0 ≤ ((2 : ℝ) ^ (8 * P0)) ^ d := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith)
    nlinarith
  calc 2 * countNU d p m P0 deltaExp *
        Real.exp (-(tau m) ^ 2 / (128 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d))
      ≤ (A_U * B_U ^ P0) * Real.exp (-c_U * (2 : ℝ) ^ P0) :=
        mul_le_mul hNU_le hexp_le (Real.exp_pos _).le (by positivity)
    _ < 1 / 4 := hP6 P0 hP0

private lemma admissible_NP (d : ℕ) (hd : d = 1 ∨ d = 2) (p : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ P_min : ℕ, ∀ P0 ≥ P_min,
      ∑ k ∈ Finset.Icc 1 m,
        2 * countNP d p m P0 k *
          Real.exp (-(epsLevel m k) ^ 2 * (betaLevel p m P0 k) ^ (2 * d) /
            (128 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
              (meshRho p m P0 k) ^ d)) < 1 / 4 := by
  set r0 := rho0 p m
  set n := momentExp p
  set ε_min := epsLevel m m
  have hr0_pos : 0 < r0 := by unfold r0 rho0 bandPt; positivity
  have hε_min_pos : 0 < ε_min := by unfold ε_min epsLevel; positivity
  have hn_pos : 0 < (n : ℝ) := by unfold n momentExp; positivity
  have hd_pos : 1 ≤ d := by rcases hd with rfl | rfl <;> omega
  set M_m : ℝ := max 1 (totalTileCount d p m : ℝ)
  have hMm_ge1 : 1 ≤ M_m := le_max_left _ _
  set A_P : ℝ := 2 * (n : ℝ) ^ 2 *
    (M_m * (4 * (5 * r0 ^ (-4 : ℤ)) ^ 2) ^ d) ^ n * (3 * r0 ^ (-3 : ℤ)) ^ (2 * d)
  set B_P : ℝ := (((2 : ℝ) ^ (8 * 8 ^ m)) ^ d) ^ n * ((2 : ℝ) ^ (3 * 8 ^ m)) ^ (2 * d)
  set c_P : ℝ := ε_min ^ 2 * (64 : ℝ) ^ (-(2 * d : ℤ)) * r0 ^ d /
    (128 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * n))
  have hAP_pos : 0 < A_P := by positivity
  have hBP_ge1 : 1 ≤ B_P := by
    have h1 : (1 : ℝ) ≤ (((2 : ℝ) ^ (8 * 8 ^ m)) ^ d) ^ n :=
      one_le_pow₀ (one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
    have h2 : (1 : ℝ) ≤ ((2 : ℝ) ^ (3 * 8 ^ m)) ^ (2 * d) :=
      one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    nlinarith
  have hcP_pos : 0 < c_P := by positivity
  obtain ⟨P7, hP7⟩ := exists_exp_beat_poly A_P B_P c_P (1 / (4 * (m : ℝ)))
    hAP_pos hBP_ge1 hcP_pos (by positivity)
  refine ⟨P7, fun P0 hP0 => ?_⟩
  have hterm_lt : ∀ k ∈ Finset.Icc 1 m,
      2 * countNP d p m P0 k *
        Real.exp (-(epsLevel m k) ^ 2 * (betaLevel p m P0 k) ^ (2 * d) /
          (128 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * n) * (meshRho p m P0 k) ^ d)) <
        1 / (4 * (m : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    set ρ := meshRho p m P0 k
    set σ := meshRho p m P0 (k - 1)
    have hρ_le1 : ρ ≤ 1 := by
      unfold ρ meshRho; exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hρ_pos : 0 < ρ := meshRho_pos p m P0 k
    have hρ_inv_le : ρ⁻¹ ≤ r0⁻¹ * (2 : ℝ) ^ (P0 * 8 ^ m) := by
      rw [show ρ = r0 * (2 : ℝ) ^ (-((P0 * 8 ^ k : ℕ) : ℤ)) from meshRho_eq_mul p m P0 k hk.1]
      rw [mul_inv, zpow_neg, zpow_natCast, inv_inv]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (Nat.mul_le_mul_left P0 (Nat.pow_le_pow_right (by decide) hk.2))) (by positivity)
    have hNP_le : 2 * countNP d p m P0 k ≤ A_P * B_P ^ P0 := by
      unfold countNP
      have h1_le_ρ4 : (1 : ℝ) ≤ ρ ^ (-4 : ℤ) := by
        rw [zpow_neg, zpow_ofNat]; exact (one_le_inv₀ (pow_pos hρ_pos 4)).mpr (pow_le_one₀ hρ_pos.le hρ_le1)
      have hρ4 : ρ ^ (-4 : ℤ) ≤ r0 ^ (-4 : ℤ) * ((2 : ℝ) ^ (4 * 8 ^ m)) ^ P0 := by
        rw [zpow_neg, zpow_ofNat, ← inv_pow]
        have h4 := pow_le_pow_left₀ (by positivity) hρ_inv_le 4
        rw [mul_pow, ← pow_mul] at h4
        have hr4 : (r0⁻¹) ^ 4 = r0 ^ (-4 : ℤ) := by rw [zpow_neg, zpow_ofNat, inv_pow]
        rw [hr4] at h4
        have hpow_eq : (2 : ℝ) ^ (P0 * 8 ^ m * 4) = ((2 : ℝ) ^ (4 * 8 ^ m)) ^ P0 := by
          rw [← pow_mul]; congr 1; ring
        rwa [hpow_eq] at h4
      have hsq : 4 * (1 + 4 * ρ ^ (-4 : ℤ)) ^ 2 ≤
          4 * (5 * r0 ^ (-4 : ℤ)) ^ 2 * ((2 : ℝ) ^ (8 * 8 ^ m)) ^ P0 := by
        have h1 : (1 + 4 * ρ ^ (-4 : ℤ)) ^ 2 ≤ (5 * ρ ^ (-4 : ℤ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h2 : (5 * ρ ^ (-4 : ℤ)) ^ 2 ≤ (5 * (r0 ^ (-4 : ℤ) * ((2 : ℝ) ^ (4 * 8 ^ m)) ^ P0)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hρ4 (by norm_num)) 2
        have h3 : (5 * (r0 ^ (-4 : ℤ) * ((2 : ℝ) ^ (4 * 8 ^ m)) ^ P0)) ^ 2 =
            (5 * r0 ^ (-4 : ℤ)) ^ 2 * ((2 : ℝ) ^ (8 * 8 ^ m)) ^ P0 := by
          have hsq2 : (((2 : ℝ) ^ (4 * 8 ^ m)) ^ P0) ^ 2 = ((2 : ℝ) ^ (8 * 8 ^ m)) ^ P0 := by
            rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
          calc (5 * (r0 ^ (-4 : ℤ) * ((2 : ℝ) ^ (4 * 8 ^ m)) ^ P0)) ^ 2
              = (5 * r0 ^ (-4 : ℤ)) ^ 2 * (((2 : ℝ) ^ (4 * 8 ^ m)) ^ P0) ^ 2 := by ring
            _ = (5 * r0 ^ (-4 : ℤ)) ^ 2 * ((2 : ℝ) ^ (8 * 8 ^ m)) ^ P0 := by rw [hsq2]
        linarith
      have hpow_d : (4 * (1 + 4 * ρ ^ (-4 : ℤ)) ^ 2) ^ d ≤
          (4 * (5 * r0 ^ (-4 : ℤ)) ^ 2) ^ d * (((2 : ℝ) ^ (8 * 8 ^ m)) ^ d) ^ P0 := by
        calc (4 * (1 + 4 * ρ ^ (-4 : ℤ)) ^ 2) ^ d
            ≤ (4 * (5 * r0 ^ (-4 : ℤ)) ^ 2 * ((2 : ℝ) ^ (8 * 8 ^ m)) ^ P0) ^ d :=
              pow_le_pow_left₀ (by positivity) hsq d
          _ = (4 * (5 * r0 ^ (-4 : ℤ)) ^ 2) ^ d * (((2 : ℝ) ^ (8 * 8 ^ m)) ^ P0) ^ d := mul_pow _ _ _
          _ = (4 * (5 * r0 ^ (-4 : ℤ)) ^ 2) ^ d * (((2 : ℝ) ^ (8 * 8 ^ m)) ^ d) ^ P0 := by
              rw [pow_right_comm]
      have hmid : ((totalTileCount d p m : ℝ) * (4 * (1 + 4 * ρ ^ (-4 : ℤ)) ^ 2) ^ d) ^ n ≤
          (M_m * (4 * (5 * r0 ^ (-4 : ℤ)) ^ 2) ^ d) ^ n * ((((2 : ℝ) ^ (8 * 8 ^ m)) ^ d) ^ n) ^ P0 := by
        have hmul : (totalTileCount d p m : ℝ) * (4 * (1 + 4 * ρ ^ (-4 : ℤ)) ^ 2) ^ d ≤
            (M_m * (4 * (5 * r0 ^ (-4 : ℤ)) ^ 2) ^ d) * (((2 : ℝ) ^ (8 * 8 ^ m)) ^ d) ^ P0 := by
          calc _ ≤ M_m * ((4 * (5 * r0 ^ (-4 : ℤ)) ^ 2) ^ d * (((2 : ℝ) ^ (8 * 8 ^ m)) ^ d) ^ P0) :=
                mul_le_mul (le_max_right _ _) hpow_d (by positivity) (by positivity)
            _ = _ := by ring
        calc ((totalTileCount d p m : ℝ) * (4 * (1 + 4 * ρ ^ (-4 : ℤ)) ^ 2) ^ d) ^ n
            ≤ ((M_m * (4 * (5 * r0 ^ (-4 : ℤ)) ^ 2) ^ d) * (((2 : ℝ) ^ (8 * 8 ^ m)) ^ d) ^ P0) ^ n :=
              pow_le_pow_left₀ (by positivity) hmul n
          _ = (M_m * (4 * (5 * r0 ^ (-4 : ℤ)) ^ 2) ^ d) ^ n * ((((2 : ℝ) ^ (8 * 8 ^ m)) ^ d) ^ P0) ^ n :=
              mul_pow _ _ _
          _ = (M_m * (4 * (5 * r0 ^ (-4 : ℤ)) ^ 2) ^ d) ^ n * ((((2 : ℝ) ^ (8 * 8 ^ m)) ^ d) ^ n) ^ P0 := by
              rw [pow_right_comm]
      have hρ3 : 3 * ρ ^ (-3 : ℤ) ≤ (3 * r0 ^ (-3 : ℤ)) * ((2 : ℝ) ^ (3 * 8 ^ m)) ^ P0 := by
        rw [zpow_neg, zpow_ofNat, ← inv_pow]
        have h3 := pow_le_pow_left₀ (by positivity) hρ_inv_le 3
        rw [mul_pow, ← pow_mul] at h3
        have hr3 : (r0⁻¹) ^ 3 = r0 ^ (-3 : ℤ) := by rw [zpow_neg, zpow_ofNat, inv_pow]
        rw [hr3] at h3
        have hEq : (3 : ℝ) * (r0 ^ (-3 : ℤ) * (2 : ℝ) ^ (P0 * 8 ^ m * 3)) =
            (3 * r0 ^ (-3 : ℤ)) * ((2 : ℝ) ^ (3 * 8 ^ m)) ^ P0 := by
          have hp : (2 : ℝ) ^ (P0 * 8 ^ m * 3) = ((2 : ℝ) ^ (3 * 8 ^ m)) ^ P0 := by
            rw [← pow_mul]; congr 1; ring
          rw [hp]; ring
        linarith [mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 3)]
      have htail : (3 * ρ ^ (-3 : ℤ)) ^ (2 * d) ≤
          (3 * r0 ^ (-3 : ℤ)) ^ (2 * d) * (((2 : ℝ) ^ (3 * 8 ^ m)) ^ (2 * d)) ^ P0 := by
        calc (3 * ρ ^ (-3 : ℤ)) ^ (2 * d)
            ≤ ((3 * r0 ^ (-3 : ℤ)) * ((2 : ℝ) ^ (3 * 8 ^ m)) ^ P0) ^ (2 * d) :=
              pow_le_pow_left₀ (by positivity) hρ3 (2 * d)
          _ = (3 * r0 ^ (-3 : ℤ)) ^ (2 * d) * (((2 : ℝ) ^ (3 * 8 ^ m)) ^ P0) ^ (2 * d) := mul_pow _ _ _
          _ = (3 * r0 ^ (-3 : ℤ)) ^ (2 * d) * (((2 : ℝ) ^ (3 * 8 ^ m)) ^ (2 * d)) ^ P0 := by
              rw [pow_right_comm]
      have hprod := mul_le_mul hmid htail (by positivity) (by positivity)
      have h2n := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 by positivity)
      have hre : 2 * (n : ℝ) ^ 2 *
          ((M_m * (4 * (5 * r0 ^ (-4 : ℤ)) ^ 2) ^ d) ^ n * ((((2 : ℝ) ^ (8 * 8 ^ m)) ^ d) ^ n) ^ P0 *
           ((3 * r0 ^ (-3 : ℤ)) ^ (2 * d) * (((2 : ℝ) ^ (3 * 8 ^ m)) ^ (2 * d)) ^ P0)) =
          A_P * B_P ^ P0 := by
        dsimp only [A_P, B_P]; rw [mul_pow]; ring
      linarith
    have hexp_le : Real.exp (-(epsLevel m k) ^ 2 * (betaLevel p m P0 k) ^ (2 * d) /
        (128 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * n) * ρ ^ d)) ≤
        Real.exp (-c_P * (2 : ℝ) ^ P0) := by
      apply Real.exp_le_exp.mpr
      have hε_le : ε_min ≤ epsLevel m k := by
        unfold ε_min epsLevel; exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have hpow_d : (r0 * (2 : ℝ) ^ (6 * P0)) ^ d ≤ (σ ^ 2 / ρ) ^ d :=
        pow_le_pow_left₀ (by positivity) (sigma_sq_div_rho_ge p m P0 k hk.1) d
      have h2pow_ge : (2 : ℝ) ^ P0 ≤ ((2 : ℝ) ^ (6 * P0)) ^ d := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith)
      have hβ2d : (betaLevel p m P0 k) ^ (2 * d) / ρ ^ d =
          (64 : ℝ) ^ (-(2 * d : ℤ)) * (σ ^ 2 / ρ) ^ d := by
        unfold betaLevel σ
        rw [div_pow, zpow_neg, show ((2 * d : ℤ) : ℤ) = ((2 * d : ℕ) : ℤ) by push_cast; rfl,
          zpow_natCast, div_pow, ← pow_mul, mul_comm 2 d]
        field_simp
      have hnum_ge : c_P * (2 : ℝ) ^ P0 ≤
          (epsLevel m k) ^ 2 * (betaLevel p m P0 k) ^ (2 * d) /
            (128 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * n) * ρ ^ d) := by
        have hEq : (epsLevel m k) ^ 2 * (betaLevel p m P0 k) ^ (2 * d) /
            (128 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * n) * ρ ^ d) =
            (epsLevel m k) ^ 2 * (64 : ℝ) ^ (-(2 * d : ℤ)) * (σ ^ 2 / ρ) ^ d /
              (128 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * n)) := by
          have h1 : (epsLevel m k) ^ 2 * (betaLevel p m P0 k) ^ (2 * d) /
              (128 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * n) * ρ ^ d) =
              (epsLevel m k) ^ 2 * ((betaLevel p m P0 k) ^ (2 * d) / ρ ^ d) /
                (128 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * n)) := by ring
          rw [h1, hβ2d]; ring
        rw [hEq]
        have hcP_mul : c_P * (2 : ℝ) ^ P0 =
            (ε_min ^ 2 * (64 : ℝ) ^ (-(2 * d : ℤ)) * (r0 ^ d * (2 : ℝ) ^ P0)) /
              (128 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * n)) := by dsimp only [c_P]; ring
        rw [hcP_mul]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hε2 : ε_min ^ 2 ≤ (epsLevel m k) ^ 2 := pow_le_pow_left₀ hε_min_pos.le hε_le 2
        have hr_ge : r0 ^ d * (2 : ℝ) ^ P0 ≤ (σ ^ 2 / ρ) ^ d := by
          calc r0 ^ d * (2 : ℝ) ^ P0 ≤ r0 ^ d * ((2 : ℝ) ^ (6 * P0)) ^ d :=
                mul_le_mul_of_nonneg_left h2pow_ge (by positivity)
            _ = (r0 * (2 : ℝ) ^ (6 * P0)) ^ d := (mul_pow _ _ _).symm
            _ ≤ (σ ^ 2 / ρ) ^ d := hpow_d
        exact mul_le_mul (mul_le_mul_of_nonneg_right hε2 (by positivity)) hr_ge
          (by positivity) (by positivity)
      have hneg : -(epsLevel m k) ^ 2 * (betaLevel p m P0 k) ^ (2 * d) /
          (128 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * n) * ρ ^ d) =
          -((epsLevel m k) ^ 2 * (betaLevel p m P0 k) ^ (2 * d) /
            (128 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * n) * ρ ^ d)) := by ring
      linarith
    calc 2 * countNP d p m P0 k *
          Real.exp (-(epsLevel m k) ^ 2 * (betaLevel p m P0 k) ^ (2 * d) /
            (128 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * n) * ρ ^ d))
        ≤ A_P * B_P ^ P0 * Real.exp (-c_P * (2 : ℝ) ^ P0) :=
          mul_le_mul hNP_le hexp_le (Real.exp_pos _).le (by positivity)
      _ < 1 / (4 * (m : ℝ)) := hP7 P0 hP0
  have hIcc_ne : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  calc ∑ k ∈ Finset.Icc 1 m,
        2 * countNP d p m P0 k *
          Real.exp (-(epsLevel m k) ^ 2 * (betaLevel p m P0 k) ^ (2 * d) /
            (128 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
              (meshRho p m P0 k) ^ d))
      < ∑ _k ∈ Finset.Icc 1 m, (1 / (4 * (m : ℝ))) := Finset.sum_lt_sum_of_nonempty hIcc_ne hterm_lt
    _ = 1 / 4 := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hm_ne : (m : ℝ) ≠ 0 := by positivity
        have hcard : m + 1 - 1 = m := by omega
        rw [hcard]; field_simp [hm_ne]

private lemma admissible_per_k (d : ℕ) (hd : d = 1 ∨ d = 2) (p : ℝ) (m deltaExp : ℕ) :
    ∃ P_min : ℕ, ∀ P0 ≥ P_min, ∀ k ∈ Finset.Icc 1 m,
      let ρ := meshRho p m P0 k
      let σ := meshRho p m P0 (k - 1)
      let δ := (2 : ℝ) ^ (-(deltaExp : ℤ))
      let ξ := δ * σ
      let β := betaLevel p m P0 k
      let Hk := wordsPerParent d p m P0 k
      let n := momentExp p
      1024 * ρ ≤ σ ∧
      4 * ρ < 3 * ξ / 2 ∧
      (m : ℝ) * (stageLambda m : ℝ) ^ 2 / (2 * (Hk : ℝ)) ≤ tau m ∧
      (n : ℝ) ^ 2 * (2 : ℝ) ^ (m * n) * (16 * ρ / ξ + 1 / (2 * (Hk : ℝ))) ≤
        epsLevel m k * β ^ d / 4 ∧
      discError d p m P0 k ≤ epsLevel m k * β ^ d / 8 := by
  set r0 := rho0 p m
  set δ := (2 : ℝ) ^ (-(deltaExp : ℤ))
  set ε_min := epsLevel m m
  set n := momentExp p
  have hr0_pos : 0 < r0 := by unfold r0 rho0 bandPt; positivity
  have hδ_pos : 0 < δ := by positivity
  have hε_min_pos : 0 < ε_min := by unfold ε_min epsLevel; positivity
  have hd_pos : 1 ≤ d := by rcases hd with rfl | rfl <;> omega
  have hd_le2 : d ≤ 2 := by rcases hd with rfl | rfl <;> omega
  obtain ⟨P3, hP3⟩ := exists_two_neg_pow_le 1 (3 * δ / 16) 7 (by decide) (by positivity)
  obtain ⟨P4, hP4⟩ := exists_two_neg_pow_le
    (2 * (m : ℝ) * (stageLambda m : ℝ) ^ 2) (tau m) 7 (by decide) (by unfold tau; positivity)
  set C3a : ℝ := (n : ℝ) ^ 2 * (2 : ℝ) ^ (m * n) * (16 * (64 : ℝ) ^ d / δ + 2 * (64 : ℝ) ^ d)
  set C3b : ℝ := (2 : ℝ) ^ (m * n) * (2 * (d : ℝ) * ((n : ℝ) + 1)) * (64 : ℝ) ^ d
  set η_small : ℝ := min 1 (min (ε_min / (4 * (C3a + 1))) (ε_min / (8 * (C3b + 1))))
  have hη_pos : 0 < η_small := lt_min (by norm_num)
    (lt_min (div_pos hε_min_pos (by positivity)) (div_pos hε_min_pos (by positivity)))
  obtain ⟨P5, hP5⟩ := exists_two_neg_pow_le (r0 ^ (-2 : ℤ)) η_small 5 (by decide) hη_pos
  refine ⟨max 2 (max P3 (max P4 P5)), fun P0 hP0 k hk => ?_⟩
  have h2 : 2 ≤ P0 := le_trans (le_max_left _ _) hP0
  have hge3 : P3 ≤ P0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP0
  have hge4 : P4 ≤ P0 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hP0
  have hge5 : P5 ≤ P0 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hP0
  rw [Finset.mem_Icc] at hk
  set ρ := meshRho p m P0 k
  set σ := meshRho p m P0 (k - 1)
  set ξ := δ * σ
  set β := betaLevel p m P0 k
  set Hk := wordsPerParent d p m P0 k
  have hρ_pos : 0 < ρ := meshRho_pos p m P0 k
  have hσ_pos : 0 < σ := meshRho_pos p m P0 (k - 1)
  have hσ_le1 : σ ≤ 1 := by
    unfold σ meshRho; exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hρ_div_σ : ρ / σ = (2 : ℝ) ^ (-(subdivExp p m P0 k : ℤ)) := by
    unfold ρ σ meshRho subdivExp
    rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; have := rhoExp_mono p m P0 (show k - 1 ≤ k by omega); omega
  have hρ_div_σ_le : ρ / σ ≤ (2 : ℝ) ^ (-((7 * P0 : ℕ) : ℤ)) := by
    rw [hρ_div_σ]
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by have := subdivExp_ge_seven p m P0 k hk.1; omega)
  have hratio_η : ρ / σ ^ 3 ≤ η_small := le_trans (rho_div_sigma_cube p m P0 k hk.1) (hP5 P0 hge5)
  have hratio_le1 : ρ / σ ^ 3 ≤ 1 := le_trans hratio_η (min_le_left _ _)
  have hHk_eq : (Hk : ℝ) = (1 / 4 : ℝ) * (σ / ρ) ^ d := by
    have hsub2 : 2 ≤ d * subdivExp p m P0 k := by have := subdivExp_ge_seven p m P0 k hk.1; nlinarith
    have hσρ : σ / ρ = (2 : ℝ) ^ (subdivExp p m P0 k) := by
      have hinv := congrArg Inv.inv hρ_div_σ
      rw [inv_div, ← zpow_neg, neg_neg, zpow_natCast] at hinv
      exact hinv
    rw [hσρ, ← pow_mul, mul_comm (subdivExp p m P0 k) d]
    have hadd : (d * subdivExp p m P0 k - 2) + 2 = d * subdivExp p m P0 k := by omega
    have hpow : (2 : ℝ) ^ (d * subdivExp p m P0 k) = (2 : ℝ) ^ (d * subdivExp p m P0 k - 2) * 4 := by
      conv_lhs => rw [← hadd, pow_add]; norm_num
    unfold Hk wordsPerParent
    push_cast; linarith
  have hε_le : ε_min ≤ epsLevel m k := by
    unfold ε_min epsLevel; exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hβ_pos : 0 < β ^ d := by unfold β betaLevel; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hpow : (2 : ℝ) ^ (-((7 * P0 : ℕ) : ℤ)) ≤ (1024 : ℝ)⁻¹ := by
      calc (2 : ℝ) ^ (-((7 * P0 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(10 : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        _ = (1024 : ℝ)⁻¹ := by norm_num
    have hle := (div_le_iff₀ hσ_pos).mp (le_trans hρ_div_σ_le hpow)
    linarith
  · have hle := (div_le_iff₀ hσ_pos).mp (le_trans hρ_div_σ_le (by simpa using hP3 P0 hge3))
    linarith [mul_pos hδ_pos hσ_pos]
  · have hHk_inv : 1 / (Hk : ℝ) ≤ 4 * (2 : ℝ) ^ (-((7 * P0 : ℕ) : ℤ)) := by
      have hsub : 7 * P0 ≤ d * subdivExp p m P0 k :=
        le_trans (subdivExp_ge_seven p m P0 k hk.1) (Nat.le_mul_of_pos_left _ (by omega))
      have hge : (2 : ℝ) ^ (7 * P0 - 2) ≤ (Hk : ℝ) := by
        unfold Hk wordsPerParent
        exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : 7 * P0 - 2 ≤ d * subdivExp p m P0 k - 2)
      refine le_trans (one_div_le_one_div_of_le (by positivity) hge) ?_
      have h72 : (7 * P0 - 2) + 2 = 7 * P0 := by omega
      have hpow : (2 : ℝ) ^ (7 * P0) = (2 : ℝ) ^ (7 * P0 - 2) * 4 := by
        conv_lhs => rw [← h72, pow_add]; norm_num
      rw [zpow_neg, zpow_natCast, hpow]
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (7 * P0 - 2) := by positivity
      field_simp [hpos1.ne']; rfl
    have hEq : (m : ℝ) * (stageLambda m : ℝ) ^ 2 / (2 * (Hk : ℝ)) =
        ((m : ℝ) * (stageLambda m : ℝ) ^ 2 / 2) * (1 / (Hk : ℝ)) := by ring
    rw [hEq]
    calc _ ≤ ((m : ℝ) * (stageLambda m : ℝ) ^ 2 / 2) * (4 * (2 : ℝ) ^ (-((7 * P0 : ℕ) : ℤ))) :=
          mul_le_mul_of_nonneg_left hHk_inv (by positivity)
      _ = (2 * (m : ℝ) * (stageLambda m : ℝ) ^ 2) * (2 : ℝ) ^ (-((7 * P0 : ℕ) : ℤ)) := by ring
      _ ≤ tau m := hP4 P0 hge4
  · have hterm1 : 16 * ρ / (ξ * σ ^ d) ≤ (16 / δ) * (ρ / σ ^ 3) := by
      have hσ_pow : σ ^ 3 ≤ σ ^ (d + 1) := pow_le_pow_of_le_one hσ_pos.le hσ_le1 (by omega)
      have hEq : 16 * ρ / (ξ * σ ^ d) = (16 / δ) * (ρ / σ ^ (d + 1)) := by
        dsimp only [ξ]; rw [pow_succ]; field_simp [hδ_pos.ne', hσ_pos.ne']
      rw [hEq]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hρ_pos.le (pow_pos hσ_pos 3) hσ_pow) (by positivity)
    have hterm2 : 1 / (2 * (Hk : ℝ) * σ ^ d) ≤ 2 * (ρ / σ ^ 3) := by
      rw [hHk_eq]
      have hsimp : 1 / (2 * ((1 / 4 : ℝ) * (σ / ρ) ^ d) * σ ^ d) = 2 * (ρ / σ ^ 2) ^ d := by
        rw [div_pow, div_pow, ← pow_mul]; field_simp [hρ_pos.ne', hσ_pos.ne']; ring
      rw [hsimp]
      have hbase : ρ / σ ^ 2 ≤ ρ / σ ^ 3 :=
        div_le_div_of_nonneg_left hρ_pos.le (pow_pos hσ_pos 3)
          (pow_le_pow_of_le_one hσ_pos.le hσ_le1 (by omega))
      have hpow_le : (ρ / σ ^ 2) ^ d ≤ ρ / σ ^ 2 := by
        rcases hd with rfl | rfl
        · simp
        · nlinarith [div_nonneg hρ_pos.le (sq_nonneg σ), le_trans hbase hratio_le1]
      linarith
    have hdiv_le : ((n : ℝ) ^ 2 * (2 : ℝ) ^ (m * n) * (16 * ρ / ξ + 1 / (2 * (Hk : ℝ)))) / β ^ d ≤
        C3a * (ρ / σ ^ 3) := by
      unfold β betaLevel
      rw [div_pow]
      have hEq : (n : ℝ) ^ 2 * (2 : ℝ) ^ (m * n) * (16 * ρ / ξ + 1 / (2 * (Hk : ℝ))) / (σ ^ d / 64 ^ d) =
          (n : ℝ) ^ 2 * (2 : ℝ) ^ (m * n) * (64 : ℝ) ^ d *
            (16 * ρ / (ξ * σ ^ d) + 1 / (2 * (Hk : ℝ) * σ ^ d)) := by
        field_simp [hσ_pos.ne', hδ_pos.ne']
      rw [hEq]
      calc _ ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ (m * n) * (64 : ℝ) ^ d *
            ((16 / δ) * (ρ / σ ^ 3) + 2 * (ρ / σ ^ 3)) := by gcongr
        _ = C3a * (ρ / σ ^ 3) := by dsimp only [C3a]; ring
    have hη1 : η_small ≤ ε_min / (4 * (C3a + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hC3a_le : C3a * (ρ / σ ^ 3) ≤ ε_min / 4 := by
      have h1 : C3a * (ρ / σ ^ 3) ≤ (C3a + 1) * (ε_min / (4 * (C3a + 1))) := by
        calc C3a * (ρ / σ ^ 3) ≤ (C3a + 1) * (ρ / σ ^ 3) := by nlinarith [show 0 ≤ ρ / σ ^ 3 by positivity]
          _ ≤ (C3a + 1) * η_small := mul_le_mul_of_nonneg_left hratio_η (by positivity)
          _ ≤ (C3a + 1) * (ε_min / (4 * (C3a + 1))) := mul_le_mul_of_nonneg_left hη1 (by positivity)
      have h2 : (C3a + 1) * (ε_min / (4 * (C3a + 1))) = ε_min / 4 := by field_simp [show (C3a + 1 : ℝ) ≠ 0 by positivity]
      linarith
    have hmul := (div_le_iff₀ hβ_pos).mp (le_trans hdiv_le (le_trans hC3a_le (by linarith : ε_min / 4 ≤ epsLevel m k / 4)))
    have hEqR : epsLevel m k / 4 * β ^ d = epsLevel m k * β ^ d / 4 := by ring
    linarith
  · have hρ2_le : ρ ^ 2 / σ ^ d ≤ ρ / σ ^ 3 := by
      have hρ_le1 : ρ ≤ 1 := by
        unfold ρ meshRho; exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      calc ρ ^ 2 / σ ^ d ≤ ρ / σ ^ d := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        _ ≤ ρ / σ ^ 3 := div_le_div_of_nonneg_left hρ_pos.le (pow_pos hσ_pos 3)
            (pow_le_pow_of_le_one hσ_pos.le hσ_le1 (by omega))
    have hdiv_le : discError d p m P0 k / β ^ d ≤ C3b * (ρ / σ ^ 3) := by
      unfold discError β betaLevel; rw [div_pow]
      have hEq : (2 : ℝ) ^ (m * n) * (2 * (d : ℝ) * ((n : ℝ) + 1)) * ρ ^ 2 / (σ ^ d / 64 ^ d) =
          C3b * (ρ ^ 2 / σ ^ d) := by dsimp only [C3b]; field_simp [hσ_pos.ne']
      rw [hEq]; exact mul_le_mul_of_nonneg_left hρ2_le (by positivity)
    have hη2 : η_small ≤ ε_min / (8 * (C3b + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hC3b_le : C3b * (ρ / σ ^ 3) ≤ ε_min / 8 := by
      have h1 : C3b * (ρ / σ ^ 3) ≤ (C3b + 1) * (ε_min / (8 * (C3b + 1))) := by
        calc C3b * (ρ / σ ^ 3) ≤ (C3b + 1) * (ρ / σ ^ 3) := by nlinarith [show 0 ≤ ρ / σ ^ 3 by positivity]
          _ ≤ (C3b + 1) * η_small := mul_le_mul_of_nonneg_left hratio_η (by positivity)
          _ ≤ (C3b + 1) * (ε_min / (8 * (C3b + 1))) := mul_le_mul_of_nonneg_left hη2 (by positivity)
      have h2 : (C3b + 1) * (ε_min / (8 * (C3b + 1))) = ε_min / 8 := by field_simp [show (C3b + 1 : ℝ) ≠ 0 by positivity]
      linarith
    have hmul := (div_le_iff₀ hβ_pos).mp (le_trans hdiv_le (le_trans hC3b_le (by linarith : ε_min / 8 ≤ epsLevel m k / 8)))
    have hEqR : epsLevel m k / 8 * β ^ d = epsLevel m k * β ^ d / 8 := by ring
    linarith

theorem prop_5_3_mesh_admissible_proved
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (_hp : 1 < p)
    (m deltaExp : ℕ) (hm : 1 ≤ m) (ρ_prev : ℝ) (hρ_prev : 0 < ρ_prev) :
    ∃ P_min : ℕ, ∀ P0 ≥ P_min,
      2 ≤ P0 ∧
      meshRho p m P0 1 ≤ ρ_prev ∧
      (72 * (2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 1 *
        ∑ a ∈ Finset.range (m + 1), (2 : ℝ) ^ a ≤ 1) ∧
      (2 * countNU d p m P0 deltaExp *
        Real.exp (-(tau m) ^ 2 /
          (128 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d)) < 1 / 4) ∧
      (∀ k ∈ Finset.Icc 1 m,
        let ρ := meshRho p m P0 k
        let σ := meshRho p m P0 (k - 1)
        let δ := (2 : ℝ) ^ (-(deltaExp : ℤ))
        let ξ := δ * σ
        let β := betaLevel p m P0 k
        let Hk := wordsPerParent d p m P0 k
        let n := momentExp p
        1024 * ρ ≤ σ ∧
        4 * ρ < 3 * ξ / 2 ∧
        (m : ℝ) * (stageLambda m : ℝ) ^ 2 / (2 * (Hk : ℝ)) ≤ tau m ∧
        (n : ℝ) ^ 2 * (2 : ℝ) ^ (m * n) * (16 * ρ / ξ + 1 / (2 * (Hk : ℝ))) ≤
          epsLevel m k * β ^ d / 4 ∧
        discError d p m P0 k ≤ epsLevel m k * β ^ d / 8) ∧
      (∑ k ∈ Finset.Icc 1 m,
        2 * countNP d p m P0 k *
          Real.exp (-(epsLevel m k) ^ 2 * (betaLevel p m P0 k) ^ (2 * d) /
            (128 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
              (meshRho p m P0 k) ^ d)) < 1 / 4) := by
  obtain ⟨P1, hP1⟩ := exists_two_neg_pow_le (rho0 p m) ρ_prev 8 (by decide) hρ_prev
  obtain ⟨P2, hP2⟩ := exists_two_neg_pow_le
    (72 * (2 : ℝ) ^ (-(deltaExp : ℤ)) * rho0 p m * ∑ a ∈ Finset.range (m + 1), (2 : ℝ) ^ a) 1 8
    (by decide) (by norm_num)
  obtain ⟨P_U, hPU⟩ := admissible_NU d hd p m deltaExp hm
  obtain ⟨P_k, hPk⟩ := admissible_per_k d hd p m deltaExp
  obtain ⟨P_P, hPP⟩ := admissible_NP d hd p m hm
  refine ⟨max 2 (max P1 (max P2 (max P_U (max P_k P_P)))), fun P0 hP0 => ?_⟩
  have h2 : 2 ≤ P0 := le_trans (le_max_left _ _) hP0
  have h1 : P1 ≤ P0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP0
  have h2' : P2 ≤ P0 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hP0
  have hU : P_U ≤ P0 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hP0
  have hk : P_k ≤ P0 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hP0
  have hP : P_P ≤ P0 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hP0
  refine ⟨h2, ?_, ?_, hPU P0 hU, hPk P0 hk, hPP P0 hP⟩
  · rw [meshRho_eq_mul p m P0 1 le_rfl]
    have h8 : P0 * 8 ^ 1 = 8 * P0 := by ring
    rw [h8]; exact hP1 P0 h1
  · rw [meshRho_eq_mul p m P0 1 le_rfl]
    have h8 : P0 * 8 ^ 1 = 8 * P0 := by ring
    rw [h8]
    have hEq : 72 * (2 : ℝ) ^ (-(deltaExp : ℤ)) * (rho0 p m * (2 : ℝ) ^ (-((8 * P0 : ℕ) : ℤ))) *
        ∑ a ∈ Finset.range (m + 1), (2 : ℝ) ^ a =
        (72 * (2 : ℝ) ^ (-(deltaExp : ℤ)) * rho0 p m * ∑ a ∈ Finset.range (m + 1), (2 : ℝ) ^ a) *
          (2 : ℝ) ^ (-((8 * P0 : ℕ) : ℤ)) := by ring
    rw [hEq]; exact hP2 P0 h2'

end HaloDisproof
