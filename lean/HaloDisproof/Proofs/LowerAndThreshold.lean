/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import HaloDisproof.Defs.Construction
public import HaloDisproof.Defs.Analysis
public import HaloDisproof.Proofs.Containment
public import HaloDisproof.Proofs.JordanStep3
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.Order.IntermediateValue

/-! # Proofs of Sections 9--10 and Theorem 1.1 Assembly

Proves:
- `prop_9_1_lower_halo_proved`: Lower halo bound `φ_B(u) ≥ c_p u^p` (Proposition 9.1).
- `prop_10_1_pos_diff_proved`: Differentiation of `L^{p,1}` (Proposition 10.1).
- `prop_10_2_neg_diff_proved`: Adverse rearrangement when `ℒ(h) = ∞` (Proposition 10.2).
- `thm_1_1_main_d1_of`, `thm_1_1_main_d2_of`: Main Theorem 1.1 assembly for `d = 1` and `d = 2`
  parameterized by `thm_3_2_product_estimate` and `prop_8_2_upper_halo`. -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset Filter Topology
open scoped ENNReal NNReal Classical Pointwise

/-! ### Part 1: Homothecy Measure/Integral Helpers and Dyadic Band Geometry -/

private lemma volume_pi_univ {d : ℕ} (s : Fin d → Set ℝ) :
    volume (Set.pi Set.univ s) = ∏ i : Fin d, volume (s i) := by
  change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) (Set.pi Set.univ s) = _
  rw [Measure.pi_pi]

private lemma bandExp_zero' (p : ℝ) : bandExp p 0 = 0 := by
  simp [bandExp]

private lemma bandPt_zero' (p : ℝ) : bandPt p 0 = 1 := by
  simp [bandPt, bandExp_zero']

private lemma bandPt_pos' (p : ℝ) (a : ℕ) : 0 < bandPt p a := by
  unfold bandPt; positivity

private lemma bandPt_le_one' (p : ℝ) (a : ℕ) : bandPt p a ≤ 1 := by
  unfold bandPt
  exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

private lemma bandPt_strictAnti' {p : ℝ} (hp : 1 < p) : StrictAnti (bandPt p) := by
  intro a b hab
  unfold bandPt
  have hlt := bandExp_strictMono hp hab
  exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)

private lemma bandExp_one_ge_two' {p : ℝ} (hp : 1 < p) : 2 ≤ bandExp p 1 := by
  have hq := conjExp_gt_one hp
  unfold bandExp
  have h1 : (1 : ℤ) < ⌈((1 : ℕ) : ℝ) * conjExp p⌉ := by
    rw [Nat.cast_one, one_mul]
    exact Int.lt_ceil.mpr (by simpa using hq)
  omega

private lemma bandPt_one_le_quarter' {p : ℝ} (hp : 1 < p) : bandPt p 1 ≤ 1 / 4 := by
  have h2 := bandExp_one_ge_two' hp
  calc bandPt p 1 = (2 : ℝ) ^ (-(bandExp p 1 : ℤ)) := rfl
    _ ≤ (2 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    _ = 1 / 4 := by norm_num

private lemma bandExp_bounds {p : ℝ} (hp : 1 < p) (a : ℕ) :
    (a : ℝ) * conjExp p ≤ (bandExp p a : ℝ) ∧
    (bandExp p a : ℝ) < (a : ℝ) * conjExp p + 1 := by
  have hq : 0 ≤ conjExp p := le_trans zero_le_one (conjExp_gt_one hp).le
  have hnn : 0 ≤ ⌈(a : ℝ) * conjExp p⌉ := Int.ceil_nonneg (mul_nonneg (Nat.cast_nonneg _) hq)
  have hcast : (bandExp p a : ℝ) = (⌈(a : ℝ) * conjExp p⌉ : ℝ) := by
    unfold bandExp
    have h1 : ((Int.toNat ⌈(a : ℝ) * conjExp p⌉ : ℤ) : ℝ) = (⌈(a : ℝ) * conjExp p⌉ : ℝ) := by
      rw [Int.toNat_of_nonneg hnn]
    exact_mod_cast h1
  rw [hcast]
  exact ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩

private lemma bandExp_succ_le {p : ℝ} (hp : 1 < p) (a : ℕ) :
    bandExp p (a + 1) ≤ bandExp p a + bandExp p 1 := by
  have hq : 0 ≤ conjExp p := le_trans zero_le_one (conjExp_gt_one hp).le
  have h1 := (bandExp_bounds hp a).1
  have h2 := (bandExp_bounds hp 1).1
  simp only [Nat.cast_one, one_mul] at h2
  have hnn : 0 ≤ ⌈((a + 1 : ℕ) : ℝ) * conjExp p⌉ := Int.ceil_nonneg (mul_nonneg (Nat.cast_nonneg _) hq)
  have hceil : ⌈((a + 1 : ℕ) : ℝ) * conjExp p⌉ ≤ ((bandExp p a + bandExp p 1 : ℕ) : ℤ) := by
    rw [Int.ceil_le]
    push_cast
    linarith
  unfold bandExp at hceil ⊢
  omega

private lemma bandPt_ratio_bounds {p : ℝ} (hp : 1 < p) (a : ℕ) :
    bandPt p (a + 1) ≤ bandPt p a / 2 ∧
    bandPt p a ≤ (2 : ℝ) ^ (bandExp p 1) * bandPt p (a + 1) := by
  have h1 : bandExp p a + 1 ≤ bandExp p (a + 1) := bandExp_strictMono hp (Nat.lt_succ_self a)
  have h2 : bandExp p (a + 1) ≤ bandExp p a + bandExp p 1 := bandExp_succ_le hp a
  constructor
  · unfold bandPt
    calc (2 : ℝ) ^ (-(bandExp p (a + 1) : ℤ))
        ≤ (2 : ℝ) ^ (-(bandExp p a : ℤ) + (-1 : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = (2 : ℝ) ^ (-(bandExp p a : ℤ)) * (2 : ℝ) ^ (-1 : ℤ) := zpow_add₀ (by norm_num) _ _
      _ = (2 : ℝ) ^ (-(bandExp p a : ℤ)) / 2 := by norm_num; ring
  · unfold bandPt
    rw [← zpow_natCast (2 : ℝ) (bandExp p 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

private lemma bandPt_rpow_bounds {p : ℝ} (hp : 1 < p) (a : ℕ) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-(a : ℝ) * conjExp p) < bandPt p a ∧
    bandPt p a ≤ (2 : ℝ) ^ (-(a : ℝ) * conjExp p) := by
  have hb := bandExp_bounds hp a
  unfold bandPt
  rw [← Real.rpow_intCast (2 : ℝ)]
  constructor
  · have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(a : ℝ) * conjExp p) =
        (2 : ℝ) ^ (-(a : ℝ) * conjExp p - 1) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]
      ring
    rw [hhalf]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    push_cast
    linarith
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    linarith

private lemma tau_pos (m : ℕ) : 0 < tau m := by
  unfold tau; positivity

private lemma tau_le_half {m : ℕ} (hm : 1 ≤ m) : tau m ≤ 1 / 2 := by
  unfold tau
  calc (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    _ = 1 / 2 := by norm_num

private lemma tau_rpow_conjExp (p : ℝ) (m : ℕ) :
    tau m ^ conjExp p = (2 : ℝ) ^ (-(m : ℝ) * conjExp p) := by
  unfold tau
  rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; push_cast; ring

private lemma bandPt_m_bounds {p : ℝ} (hp : 1 < p) (m : ℕ) :
    tau m ^ conjExp p / 2 < bandPt p m ∧ bandPt p m ≤ tau m ^ conjExp p := by
  rw [tau_rpow_conjExp]
  have h := bandPt_rpow_bounds hp m
  exact ⟨by linarith, h.2⟩

private lemma conjExp_identities {p : ℝ} (hp : 1 < p) :
    1 / p + 1 / conjExp p = 1 ∧
    p * (conjExp p - 1) = conjExp p ∧
    1 - 1 / conjExp p = 1 / p ∧
    1 - 1 / p = 1 / conjExp p := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hq : conjExp p = p / (p - 1) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hq]; field_simp; ring
  · rw [hq]; field_simp; ring
  · rw [hq]; field_simp; ring
  · rw [hq]; field_simp

private lemma volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  unfold unitCube
  rw [volume_pi_univ]
  simp [Real.volume_Ioo]

private lemma volume_homothety_image {d : ℕ} (T : Homothety d) (S : Set (Euc d)) :
    volume (T.apply '' S) = ENNReal.ofReal (T.L ^ d) * volume S := by
  have hEq : T.apply '' S = (fun z => -T.b + z) ⁻¹' (T.L • S) := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_smul_set]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, Homothety.apply]
      ring
    · rintro ⟨x, hx, hzx⟩
      refine ⟨x, hx, ?_⟩
      ext i
      have hi := congrFun hzx i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply] at hi
      simp only [Homothety.apply]
      linarith
  rw [hEq, measure_preimage_add volume (-T.b) (T.L • S),
    Measure.addHaar_smul volume T.L S, Module.finrank_fin_fun ℝ, abs_of_pos (pow_pos T.hL d)]

private lemma homothety_inv_apply {d : ℕ} (T : Homothety d) (x : Euc d) :
    T.inv (T.apply x) = x := by
  ext j
  unfold Homothety.inv Homothety.apply
  have hL : T.L ≠ 0 := T.hL.ne'
  field_simp [hL]
  ring

private lemma homothety_apply_inv {d : ℕ} (T : Homothety d) (z : Euc d) :
    T.apply (T.inv z) = z := by
  ext j
  unfold Homothety.inv Homothety.apply
  have hL : T.L ≠ 0 := T.hL.ne'
  field_simp [hL]
  ring

private lemma homothety_apply_injective {d : ℕ} (T : Homothety d) :
    Function.Injective T.apply := by
  intro x y h
  have := congrArg T.inv h
  simpa [homothety_inv_apply] using this

private def homothety_apply_homeomorph {d : ℕ} (T : Homothety d) :
    Homeomorph (Euc d) (Euc d) where
  toFun := T.apply
  invFun := T.inv
  left_inv := homothety_inv_apply T
  right_inv := homothety_apply_inv T
  continuous_toFun := continuous_pi fun j =>
    continuous_const.add (continuous_const.mul (continuous_apply j))
  continuous_invFun := continuous_pi fun j => by
    change Continuous (fun z : Euc d => (z j - T.b j) / T.L)
    exact ((continuous_apply j : Continuous fun z : Euc d => z j).sub continuous_const).div_const T.L

private lemma homothety_apply_isOpen {d : ℕ} (T : Homothety d) {S : Set (Euc d)} (hS : IsOpen S) :
    IsOpen (T.apply '' S) :=
  (homothety_apply_homeomorph T).isOpenMap S hS

private lemma volume_bandSet {d : ℕ} [NeZero d] (p : ℝ) (m a : ℕ) (_hp : 1 < p) :
    volume (bandSet d p m a) =
      ENNReal.ofReal (if a < m then bandPt p a - bandPt p (a + 1) else bandPt p m) := by
  have heq : bandSet d p m a =
      Set.pi Set.univ (fun j : Fin d => if j = 0 then bandInterval p m a else Set.Ioo (0 : ℝ) 1) := by
    ext x
    simp only [bandSet, unitCube, Set.mem_univ_pi]
    constructor
    · rintro ⟨hxQ, hxa⟩ j
      split_ifs with hj
      · subst hj; exact hxa
      · exact hxQ j
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = 0
        · subst hj
          have h0 := h 0; simp only [↓reduceIte] at h0
          unfold bandInterval at h0
          split_ifs at h0 with hlt
          · exact ⟨lt_trans (bandPt_pos' p (a + 1)) h0.1, lt_of_lt_of_le h0.2 (bandPt_le_one' p a)⟩
          · exact ⟨h0.1, lt_of_lt_of_le h0.2 (bandPt_le_one' p m)⟩
        · simpa [hj] using h j
      · simpa using h 0
  rw [heq, volume_pi_univ]
  rw [Finset.prod_eq_single (0 : Fin d)]
  · simp only [↓reduceIte, bandInterval]
    split_ifs with hlt
    · rw [Real.volume_Ioo]
    · rw [Real.volume_Ioo, sub_zero]
  · intro j _ hj; simp [hj, Real.volume_Ioo]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-! ### Part 2: Exact Balance of `retainedR` and Volume Estimates for `R_m`, `Ω_m`, `G_m` -/

private def gridCube (d : ℕ) (p : ℝ) (m P0 k : ℕ) (c : Fin d → ℕ) : Set (Euc d) :=
  Set.pi Set.univ (fun j : Fin d =>
    Set.Ioo ((c j : ℝ) * meshRho p m P0 k) (((c j : ℝ) + 1) * meshRho p m P0 k))

private def cubeMid (d : ℕ) (p : ℝ) (m P0 k : ℕ) (c : Fin d → ℕ) : Euc d :=
  fun j => ((c j : ℝ) + 1 / 2) * meshRho p m P0 k

private lemma meshRho_pos' (p : ℝ) (m P0 k : ℕ) : 0 < meshRho p m P0 k := by
  unfold meshRho; positivity

private lemma two_pow_mul_meshRho' (p : ℝ) (m P0 k : ℕ) :
    ((2 ^ rhoExp p m P0 k : ℕ) : ℝ) * meshRho p m P0 k = 1 := by
  unfold meshRho
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp

private lemma rhoExp_mono' (p : ℝ) (m P0 : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    rhoExp p m P0 k₁ ≤ rhoExp p m P0 k₂ := by
  unfold rhoExp
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · omega
  · have hpow : 8 ^ k₁ ≤ 8 ^ k₂ := Nat.pow_le_pow_right (by norm_num) h
    have := Nat.mul_le_mul_left P0 hpow
    omega

private lemma meshRho_eq_mul' (p : ℝ) (m P0 : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    meshRho p m P0 k₁ =
      ((2 ^ (rhoExp p m P0 k₂ - rhoExp p m P0 k₁) : ℕ) : ℝ) * meshRho p m P0 k₂ := by
  have he := rhoExp_mono' p m P0 h
  unfold meshRho
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; omega

private lemma subdivExp_ge_sixteen (p : ℝ) (m P0 : ℕ) (hP0 : 2 ≤ P0) (k : ℕ) (hk : 1 ≤ k) :
    16 ≤ subdivExp p m P0 k := by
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
      have h1 : 8 ≤ 8 ^ (r' + 1) := by
        calc 8 = 8 ^ 1 := by norm_num
          _ ≤ 8 ^ (r' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 8 ^ (r' + 1 + 1) = 8 ^ (r' + 1) * 8 := pow_succ _ _
      have h3 : P0 * 8 ^ (r' + 1) + 16 ≤ P0 * 8 ^ (r' + 1 + 1) := by nlinarith
      omega

private lemma volume_gridCube (d : ℕ) (p : ℝ) (m P0 k : ℕ) (c : Fin d → ℕ) :
    volume (gridCube d p m P0 k c) = ENNReal.ofReal ((meshRho p m P0 k) ^ d) := by
  unfold gridCube
  rw [volume_pi_univ]
  have hρ : 0 < meshRho p m P0 k := meshRho_pos' p m P0 k
  have hterm : ∀ j : Fin d,
      volume (Set.Ioo ((c j : ℝ) * meshRho p m P0 k) (((c j : ℝ) + 1) * meshRho p m P0 k)) =
        ENNReal.ofReal (meshRho p m P0 k) := by
    intro j
    rw [Real.volume_Ioo]
    congr 1; ring
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hρ.le]

private lemma gridCube_disjoint {d : ℕ} {p : ℝ} {m P0 k : ℕ} {c₁ c₂ : Fin d → ℕ} (hne : c₁ ≠ c₂) :
    Disjoint (gridCube d p m P0 k c₁) (gridCube d p m P0 k c₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hex : ∃ j : Fin d, c₁ j ≠ c₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨j, hj⟩
  have h1 : (c₁ j : ℝ) * meshRho p m P0 k < x j ∧ x j < ((c₁ j : ℝ) + 1) * meshRho p m P0 k :=
    hx1 j (Set.mem_univ j)
  have h2 : (c₂ j : ℝ) * meshRho p m P0 k < x j ∧ x j < ((c₂ j : ℝ) + 1) * meshRho p m P0 k :=
    hx2 j (Set.mem_univ j)
  have hρ := meshRho_pos' p m P0 k
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have hle : (c₁ j : ℝ) + 1 ≤ (c₂ j : ℝ) := by exact_mod_cast hlt
    nlinarith
  · have hle : (c₂ j : ℝ) + 1 ≤ (c₁ j : ℝ) := by exact_mod_cast hgt
    nlinarith

private lemma cubeMid_mem_gridCube (d : ℕ) (p : ℝ) (m P0 k : ℕ) (c : Fin d → ℕ) :
    cubeMid d p m P0 k c ∈ gridCube d p m P0 k c := by
  intro j _
  have hρ := meshRho_pos' p m P0 k
  dsimp only [cubeMid]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma gridCube_subset_unitCube {d : ℕ} {p : ℝ} {m P0 k : ℕ}
    {c : Fin d → ℕ} (hc : ∀ j, c j < 2 ^ rhoExp p m P0 k) :
    gridCube d p m P0 k c ⊆ unitCube d := by
  intro x hx j _
  have hρ := meshRho_pos' p m P0 k
  have h1 : (c j : ℝ) + 1 ≤ ((2 ^ rhoExp p m P0 k : ℕ) : ℝ) := by exact_mod_cast hc j
  have hmul := two_pow_mul_meshRho' p m P0 k
  have hxj := hx j (Set.mem_univ j)
  exact ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hρ.le) hxj.1,
    lt_of_lt_of_le hxj.2 (by calc ((c j : ℝ) + 1) * meshRho p m P0 k
        ≤ ((2 ^ rhoExp p m P0 k : ℕ) : ℝ) * meshRho p m P0 k := mul_le_mul_of_nonneg_right h1 hρ.le
      _ = 1 := hmul)⟩

private lemma gridCube_offGridLines {d : ℕ} {p : ℝ} {m P0 k : ℕ}
    (c : Fin d → ℕ) {x : Euc d} (hx : x ∈ gridCube d p m P0 k c) :
    OffGridLines d p m P0 k x := by
  intro j r hEq
  have hρ := meshRho_pos' p m P0 k
  have hxj := hx j (Set.mem_univ j)
  rw [hEq] at hxj
  have h1 : (c j : ℝ) < (r : ℝ) := lt_of_mul_lt_mul_right hxj.1 hρ.le
  have h2 : (r : ℝ) < (c j : ℝ) + 1 := lt_of_mul_lt_mul_right hxj.2 hρ.le
  have h1z : (c j : ℤ) < r := by exact_mod_cast h1
  have h2z : r < (c j : ℤ) + 1 := by exact_mod_cast h2
  omega

private lemma gridCoord_of_mem_gridCube {d : ℕ} {p : ℝ} {m P0 k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {c : Fin d → ℕ} (hc : ∀ j, c j < 2 ^ rhoExp p m P0 k₂)
    {x : Euc d} (hx : x ∈ gridCube d p m P0 k₂ c) (j : Fin d) :
    gridCoord (rhoExp p m P0 k₁) (x j) = c j / 2 ^ (rhoExp p m P0 k₂ - rhoExp p m P0 k₁) := by
  set e₁ := rhoExp p m P0 k₁
  set e₂ := rhoExp p m P0 k₂
  have he : e₁ ≤ e₂ := rhoExp_mono' p m P0 hk
  set s := e₂ - e₁
  have h2s_pos : 0 < 2 ^ s := by positivity
  have hmul_pow : 2 ^ e₂ = 2 ^ s * 2 ^ e₁ := by rw [← pow_add]; congr 1; omega
  have hq_lt : c j / 2 ^ s < 2 ^ e₁ := by
    rw [Nat.div_lt_iff_lt_mul h2s_pos, mul_comm]; exact lt_of_lt_of_le (hc j) (le_of_eq hmul_pow)
  have hρ2 := meshRho_pos' p m P0 k₂
  have hρ1 := meshRho_pos' p m P0 k₁
  have hρ_rel := meshRho_eq_mul' p m P0 hk
  have hxj := hx j (Set.mem_univ j)
  have hlo : ((c j / 2 ^ s : ℕ) : ℝ) * meshRho p m P0 k₁ ≤ x j := by
    rw [hρ_rel]
    have h1 : ((c j / 2 ^ s : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ) ≤ (c j : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (c j) (2 ^ s)
    calc _ = (((c j / 2 ^ s : ℕ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) * meshRho p m P0 k₂ := by ring
      _ ≤ (c j : ℝ) * meshRho p m P0 k₂ := mul_le_mul_of_nonneg_right h1 hρ2.le
      _ ≤ x j := hxj.1.le
  have hhi : x j < (((c j / 2 ^ s : ℕ) : ℝ) + 1) * meshRho p m P0 k₁ := by
    rw [hρ_rel]
    have h1 : (c j : ℝ) + 1 ≤ (((c j / 2 ^ s : ℕ) : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add h2s_pos (a := c j)
      have : c j + 1 ≤ (c j / 2 ^ s + 1) * 2 ^ s := by nlinarith
      exact_mod_cast this
    calc x j < ((c j : ℝ) + 1) * meshRho p m P0 k₂ := hxj.2
      _ ≤ ((((c j / 2 ^ s : ℕ) : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ)) * meshRho p m P0 k₂ :=
        mul_le_mul_of_nonneg_right h1 hρ2.le
      _ = _ := by ring
  have hpow1 : (2 : ℝ) ^ e₁ * meshRho p m P0 k₁ = 1 := by
    simpa [Nat.cast_pow, Nat.cast_ofNat] using two_pow_mul_meshRho' p m P0 k₁
  have hfl : ⌊x j * (2 : ℝ) ^ e₁⌋ = ((c j / 2 ^ s : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ e₁ := by positivity
    constructor
    · calc (((c j / 2 ^ s : ℕ) : ℤ) : ℝ)
          = ((c j / 2 ^ s : ℕ) : ℝ) * ((2 : ℝ) ^ e₁ * meshRho p m P0 k₁) := by rw [hpow1, mul_one]; norm_cast
        _ = (((c j / 2 ^ s : ℕ) : ℝ) * meshRho p m P0 k₁) * (2 : ℝ) ^ e₁ := by ring
        _ ≤ x j * (2 : ℝ) ^ e₁ := mul_le_mul_of_nonneg_right hlo hpos.le
    · calc x j * (2 : ℝ) ^ e₁
          < ((((c j / 2 ^ s : ℕ) : ℝ) + 1) * meshRho p m P0 k₁) * (2 : ℝ) ^ e₁ :=
            mul_lt_mul_of_pos_right hhi hpos
        _ = (((c j / 2 ^ s : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ e₁ * meshRho p m P0 k₁) := by ring
        _ = (((c j / 2 ^ s : ℕ) : ℤ) : ℝ) + 1 := by rw [hpow1, mul_one]; norm_cast
  unfold gridCoord
  rw [hfl, Int.toNat_natCast]
  exact Nat.min_eq_left (by omega)

/-- Every depth-`0` grid cube lies inside a unique band `a ≤ m`. -/
private lemma gridCube0_band {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m P0 : ℕ}
    {c : Fin d → ℕ} (hc : ∀ j, c j < 2 ^ rhoExp p m P0 0) :
    ∃ a ≤ m, gridCube d p m P0 0 c ⊆ bandSet d p m a := by
  have hsubQ := gridCube_subset_unitCube hc
  set ρ0 := meshRho p m P0 0
  have hρ0_pos : 0 < ρ0 := meshRho_pos' p m P0 0
  have hρ0_eq : ρ0 = bandPt p m := by unfold ρ0 meshRho rhoExp bandPt; simp
  have hpt_mul : ∀ b ≤ m, ∃ B : ℕ, bandPt p b = (B : ℝ) * ρ0 := by
    intro b hb
    refine ⟨2 ^ (bandExp p m - bandExp p b), ?_⟩
    have hle := bandExp_mono hp hb
    rw [hρ0_eq]; unfold bandPt
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  have hmem_pt : ∀ b ≤ m, ∀ x ∈ gridCube d p m P0 0 c, x 0 ≠ bandPt p b := by
    intro b hb x hx heq
    obtain ⟨B, hB⟩ := hpt_mul b hb
    exact gridCube_offGridLines c hx 0 (B : ℤ) (by rw [heq, hB]; simp [ρ0])
  -- Pick the band of `cubeMid`
  set xm := cubeMid d p m P0 0 c
  have hxm_mem : xm ∈ gridCube d p m P0 0 c := cubeMid_mem_gridCube d p m P0 0 c
  have hxm_Q : xm ∈ unitCube d := hsubQ hxm_mem
  have hex : ∃ a ≤ m, xm ∈ bandSet d p m a := by
    by_cases hm_lt : xm 0 < bandPt p m
    · exact ⟨m, le_rfl, hxm_Q, by unfold bandInterval; simp [hm_lt, (hxm_Q 0 (Set.mem_univ 0)).1]⟩
    · -- Take maximal a ≤ m with xm 0 < bandPt p a
      let S := (Finset.range (m + 1)).filter (fun a => xm 0 < bandPt p a)
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by rw [bandPt_zero']; exact (hxm_Q 0 (Set.mem_univ 0)).2⟩⟩
      set a := S.max' hSne
      have ha_mem : a ∈ Finset.range (m + 1) ∧ xm 0 < bandPt p a :=
        Finset.mem_filter.mp (Finset.max'_mem S hSne)
      have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_mem.1)
      have ha_lt_m : a < m := by
        rcases eq_or_lt_of_le ha_le with ha_eq | hlt
        · have hmem2 := ha_mem.2
          rw [ha_eq] at hmem2
          exact absurd hmem2 hm_lt
        · exact hlt
      have ha1_not : ¬ (xm 0 < bandPt p (a + 1)) := by
        intro hlt
        have hmem1 : a + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩
        have := Finset.le_max' S (a + 1) hmem1
        omega
      have ha1_lt : bandPt p (a + 1) < xm 0 :=
        lt_of_le_of_ne (not_lt.mp ha1_not) (hmem_pt (a + 1) (by omega) xm hxm_mem).symm
      refine ⟨a, ha_le, hxm_Q, ?_⟩
      unfold bandInterval
      simp only [ha_lt_m, ↓reduceIte, Set.mem_Ioo]
      exact ⟨ha1_lt, ha_mem.2⟩
  rcases hex with ⟨a, ham, hxa⟩
  refine ⟨a, ham, fun x hx => ⟨hsubQ hx, ?_⟩⟩
  have hsame : ∀ b ≤ m, (bandPt p b < x 0 ↔ bandPt p b < xm 0) ∧ (x 0 < bandPt p b ↔ xm 0 < bandPt p b) := by
    intro b hb
    obtain ⟨B, hB⟩ := hpt_mul b hb
    have hcmp : ∀ y ∈ gridCube d p m P0 0 c,
        (bandPt p b < y 0 ↔ B ≤ c 0) ∧ (y 0 < bandPt p b ↔ c 0 < B) := by
      intro y hy
      have hy0 := hy 0 (Set.mem_univ 0)
      rw [hB]
      constructor
      · constructor
        · intro h
          have h1 : (B : ℝ) < (c 0 : ℝ) + 1 := lt_of_mul_lt_mul_right (lt_trans h hy0.2) hρ0_pos.le
          have h2 : B < c 0 + 1 := by exact_mod_cast h1
          omega
        · intro h
          have h1 : (B : ℝ) ≤ (c 0 : ℝ) := by exact_mod_cast h
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hρ0_pos.le) hy0.1
      · constructor
        · intro h
          have h1 : (c 0 : ℝ) < (B : ℝ) := lt_of_mul_lt_mul_right (lt_trans hy0.1 h) hρ0_pos.le
          exact_mod_cast h1
        · intro h
          have h1 : (c 0 : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast h
          exact lt_of_lt_of_le hy0.2 (mul_le_mul_of_nonneg_right h1 hρ0_pos.le)
    exact ⟨(hcmp x hx).1.trans (hcmp xm hxm_mem).1.symm,
           (hcmp x hx).2.trans (hcmp xm hxm_mem).2.symm⟩
  have hxa' : xm 0 ∈ bandInterval p m a := hxa.2
  unfold bandInterval at hxa' ⊢
  by_cases hlt : a < m
  · simp only [hlt, ↓reduceIte, Set.mem_Ioo] at hxa' ⊢
    exact ⟨(hsame (a + 1) (by omega)).1.mpr hxa'.1, (hsame a ham).2.mpr hxa'.2⟩
  · simp only [hlt, ↓reduceIte, Set.mem_Ioo] at hxa' ⊢
    exact ⟨(hsubQ hx 0 (Set.mem_univ 0)).1, (hsame m le_rfl).2.mpr hxa'.2⟩

/-- `densityF` at depth `k ≤ m` is constant on every depth-`k` grid cube. -/
private lemma densityF_const_on_gridCube {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m P0 : ℕ}
    (ω : StageSampleSpace d p m P0) {k : ℕ} (hk : k ≤ m)
    {c : Fin d → ℕ} (hc : ∀ j, c j < 2 ^ rhoExp p m P0 k)
    {x y : Euc d} (hx : x ∈ gridCube d p m P0 k c) (hy : y ∈ gridCube d p m P0 k c) :
    densityF d p m P0 ω k x = densityF d p m P0 ω k y := by
  have hgrid : ∀ r ≤ k, ∀ j : Fin d,
      gridCoord (rhoExp p m P0 r) (x j) = gridCoord (rhoExp p m P0 r) (y j) := by
    intro r hr j
    rw [gridCoord_of_mem_gridCube hr hc hx j, gridCoord_of_mem_gridCube hr hc hy j]
  -- Both x and y belong to the same depth-0 cube, hence the same band
  set c0 : Fin d → ℕ := fun j => c j / 2 ^ (rhoExp p m P0 k - rhoExp p m P0 0)
  have hc0 : ∀ j, c0 j < 2 ^ rhoExp p m P0 0 := by
    intro j
    have he := rhoExp_mono' p m P0 (Nat.zero_le k)
    have hpow : 2 ^ rhoExp p m P0 k = 2 ^ (rhoExp p m P0 k - rhoExp p m P0 0) * 2 ^ rhoExp p m P0 0 := by
      rw [← pow_add]; congr 1; omega
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm]
    exact lt_of_lt_of_le (hc j) (le_of_eq hpow)
  have hsub0 : gridCube d p m P0 k c ⊆ gridCube d p m P0 0 c0 := by
    intro u hu j _
    have hu' := hu j (Set.mem_univ j)
    have hρk := meshRho_pos' p m P0 k
    have hrel := meshRho_eq_mul' p m P0 (Nat.zero_le k)
    set s := rhoExp p m P0 k - rhoExp p m P0 0
    have h2s : 0 < 2 ^ s := by positivity
    rw [hrel]
    constructor
    · have h1 : (c0 j : ℝ) * ((2 ^ s : ℕ) : ℝ) ≤ (c j : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (c j) (2 ^ s)
      calc (c0 j : ℝ) * (((2 ^ s : ℕ) : ℝ) * meshRho p m P0 k)
          = ((c0 j : ℝ) * ((2 ^ s : ℕ) : ℝ)) * meshRho p m P0 k := by ring
        _ ≤ (c j : ℝ) * meshRho p m P0 k := mul_le_mul_of_nonneg_right h1 hρk.le
        _ < u j := hu'.1
    · have h1 : (c j : ℝ) + 1 ≤ ((c0 j : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ) := by
        have := Nat.lt_div_mul_add h2s (a := c j)
        have : c j + 1 ≤ (c j / 2 ^ s + 1) * 2 ^ s := by nlinarith
        exact_mod_cast this
      calc u j < ((c j : ℝ) + 1) * meshRho p m P0 k := hu'.2
        _ ≤ (((c0 j : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ)) * meshRho p m P0 k :=
          mul_le_mul_of_nonneg_right h1 hρk.le
        _ = ((c0 j : ℝ) + 1) * (((2 ^ s : ℕ) : ℝ) * meshRho p m P0 k) := by ring
  obtain ⟨a₀, ha₀m, ha₀sub⟩ := gridCube0_band hp hc0
  have hband : ∀ a ≤ m, x ∈ bandSet d p m a ↔ y ∈ bandSet d p m a := by
    intro a ham
    have hx0 : x ∈ bandSet d p m a₀ := ha₀sub (hsub0 hx)
    have hy0 : y ∈ bandSet d p m a₀ := ha₀sub (hsub0 hy)
    by_cases haeq : a = a₀
    · subst haeq; exact iff_of_true hx0 hy0
    · have hdisj := bandInterval_disjoint hp m ham ha₀m haeq
      exact iff_of_false (fun h => Set.disjoint_left.mp hdisj h.2 hx0.2)
                         (fun h => Set.disjoint_left.mp hdisj h.2 hy0.2)
  have hbit : ∀ r : Fin m, r.1 + 1 ≤ k → bitAt d p m P0 ω r x = bitAt d p m P0 ω r y := by
    intro r hr
    have hpid : parentIdx d p m P0 (r.1 + 1) x = parentIdx d p m P0 (r.1 + 1) y := by
      unfold parentIdx; dsimp only; simp only [Nat.add_sub_cancel]
      have h0 := hgrid r.1 (by omega) 0
      split_ifs with hd h1d
      · ext; exact h0
      · apply Fin.ext; dsimp only; rw [h0, hgrid r.1 (by omega) ⟨1, h1d⟩]
      · apply Fin.ext; dsimp only; rw [h0]
    have hwp : localWordAndPos d p m P0 (r.1 + 1) x = localWordAndPos d p m P0 (r.1 + 1) y := by
      unfold localWordAndPos; dsimp only
      have h0 := hgrid (r.1 + 1) hr 0
      have h1 : (if h : 1 < d then gridCoord (rhoExp p m P0 (r.1 + 1)) (x ⟨1, h⟩) %
          2 ^ subdivExp p m P0 (r.1 + 1) else 0) =
          (if h : 1 < d then gridCoord (rhoExp p m P0 (r.1 + 1)) (y ⟨1, h⟩) %
          2 ^ subdivExp p m P0 (r.1 + 1) else 0) := by
        by_cases h1d : 1 < d
        · simp only [h1d, ↓reduceDIte, hgrid (r.1 + 1) hr ⟨1, h1d⟩]
        · simp only [h1d, ↓reduceDIte]
      simp only [h0, h1]
    unfold bitAt; simp only [hpid, hwp]
  suffices ∀ r ≤ k, densityF d p m P0 ω r x = densityF d p m P0 ω r y from this k le_rfl
  intro r hrk
  induction r with
  | zero =>
    unfold densityF profileW
    have hex : (∃ a ≤ m, x ∈ bandSet d p m a) ↔ (∃ a ≤ m, y ∈ bandSet d p m a) :=
      exists_congr (fun a => and_congr_right (fun ha => hband a ha))
    by_cases h : ∃ a ≤ m, x ∈ bandSet d p m a
    · have hy' := hex.mp h
      simp only [h, hy', ↓reduceDIte]
      congr 1; exact Nat.find_congr' (fun {a} => and_congr_right (fun ha => hband a ha))
    · have hy' : ¬ ∃ a ≤ m, y ∈ bandSet d p m a := fun h' => h (hex.mpr h')
      simp only [h, hy', ↓reduceDIte]
  | succ r ih =>
    have hlt : r < m := by omega
    unfold densityF; simp only [hlt, ↓reduceDIte]
    have hex : (∃ a ≤ m, x ∈ bandSet d p m a) ↔ (∃ a ≤ m, y ∈ bandSet d p m a) :=
      exists_congr (fun a => and_congr_right (fun ha => hband a ha))
    by_cases h : ∃ a ≤ m, x ∈ bandSet d p m a
    · have hy' := hex.mp h
      simp only [h, hy', ↓reduceDIte]
      have hfind : Nat.find h = Nat.find hy' :=
        Nat.find_congr' (fun {a} => and_congr_right (fun ha => hband a ha))
      rw [hfind, ih (by omega), hbit ⟨r, hlt⟩ hrk]
    · have hy' : ¬ ∃ a ≤ m, y ∈ bandSet d p m a := fun h' => h (hex.mpr h')
      simp only [h, hy', ↓reduceDIte]

/-- Complementary involution on `oddWordOfFin8`: adding 4 mod 8 flips every bit. -/
private lemma oddWordOfFin8_comp (slot : Fin 8) (pos : Fin 4) :
    (oddWordOfFin8 ⟨(slot.1 + 4) % 8, Nat.mod_lt _ (by decide)⟩).1 pos =
      !((oddWordOfFin8 slot).1 pos) := by
  fin_cases slot <;> fin_cases pos <;> decide

/-- Exact half-balance inside every depth-`k` parent cube at depth `k + 1`. -/
private lemma exact_half_children {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} {m P0 : ℕ} (hP0 : 2 ≤ P0) (ω : StageSampleSpace d p m P0)
    (k : Fin m) (c : Fin d → ℕ) (hc : ∀ j, c j < 2 ^ rhoExp p m P0 k.1) :
    let s := subdivExp p m P0 (k.1 + 1)
    2 * (Finset.univ.filter (fun r : Fin d → Fin (2 ^ s) =>
        bitAt d p m P0 ω k (cubeMid d p m P0 (k.1 + 1) (fun j => c j * 2 ^ s + (r j).1)) = true)).card =
      (2 ^ s) ^ d := by
  intro s
  have hs16 : 16 ≤ s := subdivExp_ge_sixteen p m P0 hP0 (k.1 + 1) (by omega)
  have hrho_eq : rhoExp p m P0 (k.1 + 1) = rhoExp p m P0 k.1 + s := by
    have hle := rhoExp_mono' p m P0 (show k.1 ≤ k.1 + 1 by omega)
    unfold s subdivExp; simp only [Nat.add_sub_cancel]; omega
  set Hk := wordsPerParent d p m P0 (k.1 + 1)
  have hHk_eq : 4 * Hk = (2 ^ s) ^ d := by
    unfold Hk wordsPerParent
    change 4 * 2 ^ (d * s - 2) = (2 ^ s) ^ d
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_mul]
    have hds : 2 ≤ d * s := by rcases hd with rfl | rfl <;> omega
    congr 1; rw [mul_comm s d]; omega
  have h8_div : 8 ∣ Hk := by
    unfold Hk wordsPerParent
    change 8 ∣ 2 ^ (d * s - 2)
    have hge : 3 ≤ d * s - 2 := by rcases hd with rfl | rfl <;> omega
    refine ⟨2 ^ (d * s - 2 - 3), ?_⟩
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  -- Helper: child index is in range
  have hchild_lt : ∀ r : Fin d → Fin (2 ^ s), ∀ j,
      c j * 2 ^ s + (r j).1 < 2 ^ rhoExp p m P0 (k.1 + 1) := by
    intro r j
    rw [hrho_eq, pow_add]
    have h1 : (c j + 1) * 2 ^ s ≤ 2 ^ rhoExp p m P0 k.1 * 2 ^ s := Nat.mul_le_mul_right _ (hc j)
    have h2 := (r j).2
    nlinarith
  -- Compute gridCoords of child cubeMid
  have hgc_k1 : ∀ r : Fin d → Fin (2 ^ s), ∀ j,
      gridCoord (rhoExp p m P0 (k.1 + 1))
        (cubeMid d p m P0 (k.1 + 1) (fun j => c j * 2 ^ s + (r j).1) j) = c j * 2 ^ s + (r j).1 := by
    intro r j
    have := gridCoord_of_mem_gridCube (p := p) (m := m) (P0 := P0) (k₁ := k.1 + 1) (k₂ := k.1 + 1)
      le_rfl (hchild_lt r) (cubeMid_mem_gridCube d p m P0 (k.1 + 1) _) j
    simpa using this
  have hgc_k : ∀ r : Fin d → Fin (2 ^ s), ∀ j,
      gridCoord (rhoExp p m P0 k.1)
        (cubeMid d p m P0 (k.1 + 1) (fun j => c j * 2 ^ s + (r j).1) j) = c j := by
    intro r j
    have h := gridCoord_of_mem_gridCube (p := p) (m := m) (P0 := P0) (k₁ := k.1) (k₂ := k.1 + 1)
      (by omega) (hchild_lt r) (cubeMid_mem_gridCube d p m P0 (k.1 + 1) _) j
    have hsub : rhoExp p m P0 (k.1 + 1) - rhoExp p m P0 k.1 = s := by omega
    rw [hsub] at h
    rw [h, mul_comm (c j), Nat.mul_add_div (by positivity : 0 < 2 ^ s), Nat.div_eq_of_lt (r j).2, add_zero]
  -- Parent index is constant across all r
  set r0 : Fin d → Fin (2 ^ s) := fun _ => ⟨0, by positivity⟩
  set pid := parentIdx d p m P0 (k.1 + 1) (cubeMid d p m P0 (k.1 + 1) (fun j => c j * 2 ^ s + (r0 j).1))
  have hpid_const : ∀ r : Fin d → Fin (2 ^ s),
      parentIdx d p m P0 (k.1 + 1) (cubeMid d p m P0 (k.1 + 1) (fun j => c j * 2 ^ s + (r j).1)) = pid := by
    intro r
    unfold pid parentIdx; dsimp only; simp only [Nat.add_sub_cancel]
    split_ifs with hd1 h1d
    · apply Fin.ext; dsimp only; rw [hgc_k r 0, hgc_k r0 0]
    · apply Fin.ext; dsimp only; rw [hgc_k r 0, hgc_k r0 0, hgc_k r ⟨1, h1d⟩, hgc_k r0 ⟨1, h1d⟩]
    · apply Fin.ext; dsimp only; rw [hgc_k r 0, hgc_k r0 0]
  -- Build bijection (Fin d → Fin (2^s)) ≃ Fin Hk × Fin 4 matching localWordAndPos
  have hbij : ∃ e : (Fin d → Fin (2 ^ s)) ≃ Fin Hk × Fin 4,
      ∀ r, localWordAndPos d p m P0 (k.1 + 1)
        (cubeMid d p m P0 (k.1 + 1) (fun j => c j * 2 ^ s + (r j).1)) = e r := by
    rcases hd with rfl | rfl
    · have hHk1 : 4 * Hk = 2 ^ s := by simpa using hHk_eq
      refine ⟨{
        toFun := fun r => (⟨(r 0).1 / 4, by have := (r 0).2; omega⟩, ⟨(r 0).1 % 4, Nat.mod_lt _ (by decide)⟩)
        invFun := fun wp _ => ⟨wp.1.1 * 4 + wp.2.1, by have := wp.1.2; have := wp.2.2; omega⟩
        left_inv := fun r => by
          ext j; fin_cases j; dsimp only; change ((r 0).1 / 4) * 4 + (r 0).1 % 4 = (r 0).1; omega
        right_inv := fun ⟨wid, pos⟩ => by
          refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only <;> have := pos.2 <;> omega
      }, fun r => ?_⟩
      unfold localWordAndPos; dsimp only; simp only [↓reduceIte]
      have h0 := hgc_k1 r 0
      have hmod : (c 0 * 2 ^ s + (r 0).1) % 2 ^ s = (r 0).1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (r 0).2]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · dsimp only
        change ((gridCoord (rhoExp p m P0 (k.1 + 1)) _ % 2 ^ s) / 4) % Hk = (r 0).1 / 4
        have hlt : (r 0).1 / 4 < Hk := by have := (r 0).2; omega
        rw [h0, hmod, Nat.mod_eq_of_lt hlt]
      · dsimp only
        change (gridCoord (rhoExp p m P0 (k.1 + 1)) _ % 2 ^ s) % 4 = (r 0).1 % 4
        rw [h0, hmod]
    · have hhalf_eq : 2 ^ (s - 1) * 2 = 2 ^ s := by
        rw [← pow_succ]; congr 1; omega
      have hHk2 : Hk = 2 ^ (s - 1) * 2 ^ (s - 1) := by
        unfold Hk wordsPerParent
        change 2 ^ (2 * s - 2) = 2 ^ (s - 1) * 2 ^ (s - 1)
        rw [← pow_add]; congr 1; omega
      have hhalf_pos : 0 < 2 ^ (s - 1) := by positivity
      let e2d : (Fin 2 → Fin (2 ^ s)) ≃ Fin Hk × Fin 4 :=
        { toFun := fun r =>
            (⟨((r 0).1 / 2) * 2 ^ (s - 1) + (r 1).1 / 2, by
              rw [hHk2]
              have h0 : (r 0).1 / 2 < 2 ^ (s - 1) := by have := (r 0).2; omega
              have h1 : (r 1).1 / 2 < 2 ^ (s - 1) := by have := (r 1).2; omega
              nlinarith⟩,
             ⟨2 * ((r 0).1 % 2) + (r 1).1 % 2, by omega⟩)
          invFun := fun wp j =>
            if j = 0 then ⟨(wp.1.1 / 2 ^ (s - 1)) * 2 + wp.2.1 / 2, by
              have hlt : wp.1.1 / 2 ^ (s - 1) < 2 ^ (s - 1) := by
                rw [Nat.div_lt_iff_lt_mul hhalf_pos, ← hHk2]; exact wp.1.2
              have hp := wp.2.2; omega⟩
            else ⟨(wp.1.1 % 2 ^ (s - 1)) * 2 + wp.2.1 % 2, by
              have hlt : wp.1.1 % 2 ^ (s - 1) < 2 ^ (s - 1) := Nat.mod_lt _ hhalf_pos
              have hp := wp.2.2; omega⟩
          left_inv := fun r => by
            ext j
            have h1lt : (r 1).1 / 2 < 2 ^ (s - 1) := by have := (r 1).2; omega
            fin_cases j
            · change ((((r 0).1 / 2) * 2 ^ (s - 1) + (r 1).1 / 2) / 2 ^ (s - 1)) * 2 +
                  (2 * ((r 0).1 % 2) + (r 1).1 % 2) / 2 = (r 0).1
              rw [mul_comm ((r 0).1 / 2), Nat.mul_add_div hhalf_pos, Nat.div_eq_of_lt h1lt, add_zero]
              omega
            · change ((((r 0).1 / 2) * 2 ^ (s - 1) + (r 1).1 / 2) % 2 ^ (s - 1)) * 2 +
                  (2 * ((r 0).1 % 2) + (r 1).1 % 2) % 2 = (r 1).1
              rw [mul_comm ((r 0).1 / 2), Nat.mul_add_mod, Nat.mod_eq_of_lt h1lt]
              omega
          right_inv := fun ⟨wid, pos⟩ => by
            have hq := Nat.div_add_mod wid.1 (2 ^ (s - 1))
            have hr := Nat.mod_lt wid.1 hhalf_pos
            have hp := pos.2
            refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
            · change (((wid.1 / 2 ^ (s - 1)) * 2 + pos.1 / 2) / 2) * 2 ^ (s - 1) +
                  (((wid.1 % 2 ^ (s - 1)) * 2 + pos.1 % 2) / 2) = wid.1
              have h0 : ((wid.1 / 2 ^ (s - 1)) * 2 + pos.1 / 2) / 2 = wid.1 / 2 ^ (s - 1) := by omega
              have h1 : ((wid.1 % 2 ^ (s - 1)) * 2 + pos.1 % 2) / 2 = wid.1 % 2 ^ (s - 1) := by omega
              rw [h0, h1, mul_comm, hq]
            · change 2 * (((wid.1 / 2 ^ (s - 1)) * 2 + pos.1 / 2) % 2) +
                  (((wid.1 % 2 ^ (s - 1)) * 2 + pos.1 % 2) % 2) = pos.1
              omega }
      refine ⟨e2d, fun r => ?_⟩
      unfold localWordAndPos; dsimp only
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, show (1 : ℕ) < 2 by decide, ↓reduceDIte]
      have h0 := hgc_k1 r 0
      have h1 : gridCoord (rhoExp p m P0 (k.1 + 1))
          (cubeMid 2 p m P0 (k.1 + 1) (fun j => c j * 2 ^ s + (r j).1) ⟨1, by decide⟩) =
          c 1 * 2 ^ s + (r 1).1 := hgc_k1 r 1
      have hmod0 : (c 0 * 2 ^ s + (r 0).1) % 2 ^ s = (r 0).1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (r 0).2]
      have hmod1 : (c 1 * 2 ^ s + (r 1).1) % 2 ^ s = (r 1).1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (r 1).2]
      have hlt_w : ((r 0).1 / 2) * 2 ^ (s - 1) + (r 1).1 / 2 < Hk := by
        rw [hHk2]
        have ha : (r 0).1 / 2 < 2 ^ (s - 1) := by have := (r 0).2; omega
        have hb : (r 1).1 / 2 < 2 ^ (s - 1) := by have := (r 1).2; omega
        nlinarith
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · change (((gridCoord (rhoExp p m P0 (k.1 + 1)) _ % 2 ^ s) / 2) * 2 ^ (s - 1) +
          (gridCoord (rhoExp p m P0 (k.1 + 1)) _ % 2 ^ s) / 2) % Hk =
          ((r 0).1 / 2) * 2 ^ (s - 1) + (r 1).1 / 2
        rw [h0, h1, hmod0, hmod1, Nat.mod_eq_of_lt hlt_w]
      · change 2 * ((gridCoord (rhoExp p m P0 (k.1 + 1)) _ % 2 ^ s) % 2) +
          (gridCoord (rhoExp p m P0 (k.1 + 1)) _ % 2 ^ s) % 2 =
          2 * ((r 0).1 % 2) + (r 1).1 % 2
        rw [h0, h1, hmod0, hmod1]
  rcases hbij with ⟨e, he⟩
  -- Rewrite card via e and permutation ω k pid
  set π : Equiv.Perm (Fin Hk) := ω k pid
  let e2 : (Fin d → Fin (2 ^ s)) ≃ Fin Hk × Fin 4 :=
    e.trans (Equiv.prodCongr π (Equiv.refl (Fin 4)))
  have hcard_eq :
      (Finset.univ.filter (fun r : Fin d → Fin (2 ^ s) =>
        bitAt d p m P0 ω k (cubeMid d p m P0 (k.1 + 1) (fun j => c j * 2 ^ s + (r j).1)) = true)).card =
      (Finset.univ.filter (fun wp : Fin Hk × Fin 4 =>
        (oddWordOfFin8 ⟨wp.1.1 % 8, Nat.mod_lt _ (by decide)⟩).1 wp.2 = true)).card := by
    apply Finset.card_bij (fun r _ => e2 r)
    · intro r hr
      have hbit := (Finset.mem_filter.mp hr).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold bitAt at hbit
      simp only [hpid_const r, he r] at hbit
      simpa [e2, π] using hbit
    · intro r₁ _ r₂ _ h; exact e2.injective h
    · intro wp hwp
      refine ⟨e2.symm wp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e2.apply_symm_apply wp⟩
      have htrue := (Finset.mem_filter.mp hwp).2
      unfold bitAt
      simp only [hpid_const (e2.symm wp), he (e2.symm wp)]
      have hrel : (π (e (e2.symm wp)).1, (e (e2.symm wp)).2) = wp := e2.apply_symm_apply wp
      have h1 : π (e (e2.symm wp)).1 = wp.1 := congrArg Prod.fst hrel
      have h2 : (e (e2.symm wp)).2 = wp.2 := by simpa using congrArg Prod.snd hrel
      dsimp only [π] at h1
      simpa [h1, h2] using htrue
  rw [hcard_eq]
  -- Fixed-point-free bit-complementing involution on Fin Hk × Fin 4
  rcases h8_div with ⟨q8, hq8⟩
  let flip : Fin Hk → Fin Hk := fun n =>
    if h : n.1 % 8 < 4 then ⟨n.1 + 4, by omega⟩ else ⟨n.1 - 4, by omega⟩
  have hflip_slot : ∀ n : Fin Hk, (flip n).1 % 8 = (n.1 % 8 + 4) % 8 := by
    intro n; dsimp only [flip]
    by_cases h : n.1 % 8 < 4
    · simp only [h, ↓reduceDIte]; omega
    · simp only [h, ↓reduceDIte]; omega
  have hflip_inv : ∀ n : Fin Hk, flip (flip n) = n := by
    intro n; apply Fin.ext; dsimp only [flip]
    by_cases h : n.1 % 8 < 4
    · simp only [h, ↓reduceDIte]
      have hnot : ¬ (n.1 + 4) % 8 < 4 := by omega
      simp only [hnot, ↓reduceDIte]; omega
    · simp only [h, ↓reduceDIte]
      have hlt : (n.1 - 4) % 8 < 4 := by omega
      simp only [hlt, ↓reduceDIte]; omega
  set T := Finset.univ.filter (fun wp : Fin Hk × Fin 4 =>
    (oddWordOfFin8 ⟨wp.1.1 % 8, Nat.mod_lt _ (by decide)⟩).1 wp.2 = true)
  set F := Finset.univ.filter (fun wp : Fin Hk × Fin 4 =>
    (oddWordOfFin8 ⟨wp.1.1 % 8, Nat.mod_lt _ (by decide)⟩).1 wp.2 = false)
  have hTF_card : T.card = F.card := by
    apply Finset.card_bij (fun wp _ => (flip wp.1, wp.2))
    · intro wp hwp
      have htrue := (Finset.mem_filter.mp hwp).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcomp := oddWordOfFin8_comp ⟨wp.1.1 % 8, Nat.mod_lt _ (by decide)⟩ wp.2
      simp only [hflip_slot wp.1, hcomp, htrue, Bool.not_true]
    · intro wp₁ _ wp₂ _ h
      have h1 := congrArg (fun p => flip p.1) h
      have h2 := congrArg Prod.snd h
      simp only [hflip_inv] at h1
      exact Prod.ext h1 h2
    · intro wp hwp
      have hfalse := (Finset.mem_filter.mp hwp).2
      refine ⟨(flip wp.1, wp.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Prod.ext (hflip_inv wp.1) rfl⟩
      have hcomp := oddWordOfFin8_comp ⟨wp.1.1 % 8, Nat.mod_lt _ (by decide)⟩ wp.2
      simp only [hflip_slot wp.1, hcomp, hfalse, Bool.not_false]
  have hsum : T.card + F.card = 4 * Hk := by
    have hdisj : Disjoint T F := by
      rw [Finset.disjoint_left]; intro wp h1 h2
      have ht := (Finset.mem_filter.mp h1).2
      have hf := (Finset.mem_filter.mp h2).2
      rw [ht] at hf; exact Bool.noConfusion hf
    have hunion : T ∪ F = Finset.univ := by
      ext wp; simp only [T, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases (oddWordOfFin8 ⟨wp.1.1 % 8, Nat.mod_lt _ (by decide)⟩).1 wp.2 <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  omega

/-- Exact volume of `retainedR` inside any depth-`0` grid cube lying in band `a ≤ m`. -/
private lemma volume_retainedR_inter_gridCube0 {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m P0 : ℕ} (hP0 : 2 ≤ P0) (ω : StageSampleSpace d p m P0)
    {c0 : Fin d → ℕ} (hc0 : ∀ j, c0 j < 2 ^ rhoExp p m P0 0)
    {a : ℕ} (ha : a ≤ m) (hband : gridCube d p m P0 0 c0 ⊆ bandSet d p m a) :
    volume (retainedR d p m P0 ω ∩ gridCube d p m P0 0 c0) =
      ENNReal.ofReal (tau m * (2 : ℝ) ^ a * (meshRho p m P0 0) ^ d) := by
  rcases eq_or_lt_of_le ha with ha_eq | ham
  · -- Last band a = m: retainedR contains the whole bandSet m
    rw [ha_eq] at hband ⊢
    have hsub : gridCube d p m P0 0 c0 ⊆ retainedR d p m P0 ω :=
      fun x hx => Or.inr (hband hx)
    rw [Set.inter_eq_right.mpr hsub, volume_gridCube]
    congr 1
    unfold tau
    rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  · -- Intermediate band a < m: count surviving depth-k subcubes of c0
    let subAt (k : ℕ) : Finset (Fin d → ℕ) :=
      (Fintype.piFinset (fun j : Fin d =>
        Finset.Ico (c0 j * 2 ^ (rhoExp p m P0 k - rhoExp p m P0 0))
                   ((c0 j + 1) * 2 ^ (rhoExp p m P0 k - rhoExp p m P0 0)))).filter
        (fun c => 0 < densityF d p m P0 ω k (cubeMid d p m P0 k c))
    have hsub_lt : ∀ k ≤ m, ∀ c ∈ subAt k, ∀ j, c j < 2 ^ rhoExp p m P0 k := by
      intro k _ c hc j
      have hmem := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc).1) j
      have hlt := (Finset.mem_Ico.mp hmem).2
      have he := rhoExp_mono' p m P0 (Nat.zero_le k)
      have hpow : 2 ^ rhoExp p m P0 k = 2 ^ rhoExp p m P0 0 * 2 ^ (rhoExp p m P0 k - rhoExp p m P0 0) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ (hc0 j))
    have hsub_in0 : ∀ k ≤ m, ∀ c ∈ Fintype.piFinset (fun j : Fin d =>
        Finset.Ico (c0 j * 2 ^ (rhoExp p m P0 k - rhoExp p m P0 0))
                   ((c0 j + 1) * 2 ^ (rhoExp p m P0 k - rhoExp p m P0 0))),
        gridCube d p m P0 k c ⊆ gridCube d p m P0 0 c0 := by
      intro k _ c hc x hx j _
      have hmem := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hc j)
      have hxj := hx j (Set.mem_univ j)
      have hρk := meshRho_pos' p m P0 k
      have hrel := meshRho_eq_mul' p m P0 (Nat.zero_le k)
      set s := rhoExp p m P0 k - rhoExp p m P0 0
      rw [hrel]
      constructor
      · have h1 : (c0 j : ℝ) * ((2 ^ s : ℕ) : ℝ) ≤ (c j : ℝ) := by exact_mod_cast hmem.1
        calc (c0 j : ℝ) * (((2 ^ s : ℕ) : ℝ) * meshRho p m P0 k)
            = ((c0 j : ℝ) * ((2 ^ s : ℕ) : ℝ)) * meshRho p m P0 k := by ring
          _ ≤ (c j : ℝ) * meshRho p m P0 k := mul_le_mul_of_nonneg_right h1 hρk.le
          _ < x j := hxj.1
      · have h1 : (c j : ℝ) + 1 ≤ ((c0 j : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast hmem.2
        calc x j < ((c j : ℝ) + 1) * meshRho p m P0 k := hxj.2
          _ ≤ (((c0 j : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ)) * meshRho p m P0 k :=
            mul_le_mul_of_nonneg_right h1 hρk.le
          _ = ((c0 j : ℝ) + 1) * (((2 ^ s : ℕ) : ℝ) * meshRho p m P0 k) := by ring
    -- Exact cardinality formula by induction on k ≤ m
    have hcard : ∀ k ≤ m,
        (subAt k).card * 2 ^ (k - a) = (2 ^ (rhoExp p m P0 k - rhoExp p m P0 0)) ^ d := by
      intro k hk
      induction k with
      | zero =>
        simp only [Nat.zero_sub, pow_zero, mul_one, Nat.sub_self, one_pow]
        have heq : subAt 0 = {c0} := by
          ext c
          simp only [subAt, Nat.sub_self, pow_zero, mul_one, Finset.mem_filter,
            Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_singleton]
          constructor
          · intro h; ext j; have := h.1 j; omega
          · intro hc_eq
            subst hc_eq
            refine ⟨fun j => ⟨le_rfl, Nat.lt_succ_self _⟩, ?_⟩
            unfold densityF profileW
            have hxm : cubeMid d p m P0 0 c ∈ bandSet d p m a :=
              hband (cubeMid_mem_gridCube d p m P0 0 c)
            have hex : ∃ b ≤ m, cubeMid d p m P0 0 c ∈ bandSet d p m b := ⟨a, ham.le, hxm⟩
            simp only [hex, ↓reduceDIte]; positivity
        rw [heq, Finset.card_singleton]
      | succ k ih =>
        have hkm : k < m := by omega
        set s := subdivExp p m P0 (k + 1)
        have hdiff_eq : rhoExp p m P0 (k + 1) - rhoExp p m P0 0 =
            (rhoExp p m P0 k - rhoExp p m P0 0) + s := by
          have h1 := rhoExp_mono' p m P0 (Nat.zero_le k)
          have h2 := rhoExp_mono' p m P0 (show k ≤ k + 1 by omega)
          unfold s subdivExp; simp only [Nat.add_sub_cancel]; omega
        -- Every c' ∈ subAt (k+1) has parent c = c' / 2^s ∈ subAt k
        have hdecomp : ∀ c' : Fin d → ℕ, c' ∈ subAt (k + 1) ↔
            ∃ c ∈ subAt k, ∃ r : Fin d → Fin (2 ^ s),
              c' = (fun j => c j * 2 ^ s + (r j).1) ∧
              (k + 1 ≤ a ∨ bitAt d p m P0 ω ⟨k, hkm⟩ (cubeMid d p m P0 (k + 1) c') = true) := by
          intro c'
          constructor
          · intro hc'
            have hmem' := (Finset.mem_filter.mp hc').1
            have hpos' := (Finset.mem_filter.mp hc').2
            set c : Fin d → ℕ := fun j => c' j / 2 ^ s
            set r : Fin d → Fin (2 ^ s) := fun j => ⟨c' j % 2 ^ s, Nat.mod_lt _ (by positivity)⟩
            have hc'_eq : c' = fun j => c j * 2 ^ s + (r j).1 := by
              ext j; dsimp only [c, r]; rw [mul_comm, Nat.div_add_mod]
            have hc_in_box : c ∈ Fintype.piFinset (fun j : Fin d =>
                Finset.Ico (c0 j * 2 ^ (rhoExp p m P0 k - rhoExp p m P0 0))
                           ((c0 j + 1) * 2 ^ (rhoExp p m P0 k - rhoExp p m P0 0))) := by
              rw [Fintype.mem_piFinset]
              intro j
              have hj := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hmem' j)
              rw [hdiff_eq, pow_add, ← mul_assoc, ← mul_assoc] at hj
              rw [Finset.mem_Ico]
              exact ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr hj.1,
                     (Nat.div_lt_iff_lt_mul (by positivity)).mpr hj.2⟩
            have hxm'_in_c : cubeMid d p m P0 (k + 1) c' ∈ gridCube d p m P0 k c := by
              intro j _
              have hxm' : (c' j : ℝ) * meshRho p m P0 (k + 1) < cubeMid d p m P0 (k + 1) c' j ∧
                  cubeMid d p m P0 (k + 1) c' j < ((c' j : ℝ) + 1) * meshRho p m P0 (k + 1) :=
                cubeMid_mem_gridCube d p m P0 (k + 1) c' j (Set.mem_univ j)
              have hρ := meshRho_pos' p m P0 (k + 1)
              have hrel := meshRho_eq_mul' p m P0 (show k ≤ k + 1 by omega)
              have hsub_s : rhoExp p m P0 (k + 1) - rhoExp p m P0 k = s := by
                unfold s subdivExp; simp
              rw [hsub_s] at hrel; rw [hrel]
              have hlo : (c j : ℝ) * ((2 ^ s : ℕ) : ℝ) ≤ (c' j : ℝ) := by
                have : c j * 2 ^ s ≤ c' j := by rw [hc'_eq]; exact Nat.le_add_right _ _
                exact_mod_cast this
              have hhi : (c' j : ℝ) + 1 ≤ ((c j : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ) := by
                have : c' j + 1 ≤ (c j + 1) * 2 ^ s := by
                  rw [hc'_eq]; dsimp only; have := (r j).2; nlinarith
                exact_mod_cast this
              exact ⟨by nlinarith, by nlinarith⟩
            have hc_lt : ∀ j, c j < 2 ^ rhoExp p m P0 k := by
              intro j
              have hj := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hc_in_box j)
              have he := rhoExp_mono' p m P0 (Nat.zero_le k)
              have hpow : 2 ^ rhoExp p m P0 k = 2 ^ rhoExp p m P0 0 * 2 ^ (rhoExp p m P0 k - rhoExp p m P0 0) := by
                rw [← pow_add]; congr 1; omega
              rw [hpow]; exact lt_of_lt_of_le hj.2 (Nat.mul_le_mul_right _ (hc0 j))
            -- Unfold densityF at k+1 on cubeMid c'
            have hxm'_band : cubeMid d p m P0 (k + 1) c' ∈ bandSet d p m a :=
              hband (hsub_in0 (k + 1) hk c' hmem' (cubeMid_mem_gridCube d p m P0 (k + 1) c'))
            have hex : ∃ b ≤ m, cubeMid d p m P0 (k + 1) c' ∈ bandSet d p m b := ⟨a, ham.le, hxm'_band⟩
            have hfind : Nat.find hex = a := by
              by_contra hne
              have hspec := Nat.find_spec hex
              exact Set.disjoint_left.mp (bandInterval_disjoint hp m hspec.1 ham.le hne) hspec.2.2 hxm'_band.2
            unfold densityF at hpos'
            simp only [hkm, hex, ↓reduceDIte, hfind] at hpos'
            have hFk_pos : 0 < densityF d p m P0 ω k (cubeMid d p m P0 (k + 1) c') := by
              split_ifs at hpos' <;> linarith
            have hc_pos : 0 < densityF d p m P0 ω k (cubeMid d p m P0 k c) := by
              rwa [← densityF_const_on_gridCube hp ω (by omega) hc_lt hxm'_in_c (cubeMid_mem_gridCube d p m P0 k c)]
            refine ⟨c, Finset.mem_filter.mpr ⟨hc_in_box, hc_pos⟩, r, hc'_eq, ?_⟩
            by_cases hle : k + 1 ≤ a
            · exact Or.inl hle
            · simp only [hle, ↓reduceIte] at hpos'
              right
              by_contra hbf
              have hf : bitAt d p m P0 ω ⟨k, hkm⟩ (cubeMid d p m P0 (k + 1) c') = false :=
                Bool.eq_false_iff.mpr hbf
              simp [hf] at hpos'
          · rintro ⟨c, hc, r, rfl, hcond⟩
            have hc_box := (Finset.mem_filter.mp hc).1
            have hc_pos := (Finset.mem_filter.mp hc).2
            have hc'_box : (fun j => c j * 2 ^ s + (r j).1) ∈ Fintype.piFinset (fun j : Fin d =>
                Finset.Ico (c0 j * 2 ^ (rhoExp p m P0 (k + 1) - rhoExp p m P0 0))
                           ((c0 j + 1) * 2 ^ (rhoExp p m P0 (k + 1) - rhoExp p m P0 0))) := by
              rw [Fintype.mem_piFinset]; intro j
              have hj := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hc_box j)
              rw [Finset.mem_Ico, hdiff_eq, pow_add, ← mul_assoc, ← mul_assoc]
              have hrj := (r j).2
              exact ⟨le_trans (Nat.mul_le_mul_right _ hj.1) (Nat.le_add_right _ _),
                     by have : (c j + 1) * 2 ^ s ≤ (c0 j + 1) * 2 ^ (rhoExp p m P0 k - rhoExp p m P0 0) * 2 ^ s :=
                          Nat.mul_le_mul_right _ hj.2
                        nlinarith⟩
            rw [Finset.mem_filter]
            refine ⟨hc'_box, ?_⟩
            have hxm'_in_c : cubeMid d p m P0 (k + 1) (fun j => c j * 2 ^ s + (r j).1) ∈ gridCube d p m P0 k c := by
              intro j _
              have hxm' : ((c j * 2 ^ s + (r j).1 : ℕ) : ℝ) * meshRho p m P0 (k + 1) <
                    cubeMid d p m P0 (k + 1) (fun j => c j * 2 ^ s + (r j).1) j ∧
                  cubeMid d p m P0 (k + 1) (fun j => c j * 2 ^ s + (r j).1) j <
                    (((c j * 2 ^ s + (r j).1 : ℕ) : ℝ) + 1) * meshRho p m P0 (k + 1) :=
                cubeMid_mem_gridCube d p m P0 (k + 1) (fun j => c j * 2 ^ s + (r j).1) j (Set.mem_univ j)
              have hρ := meshRho_pos' p m P0 (k + 1)
              have hrel := meshRho_eq_mul' p m P0 (show k ≤ k + 1 by omega)
              have hsub_s : rhoExp p m P0 (k + 1) - rhoExp p m P0 k = s := by
                unfold s subdivExp; simp
              rw [hsub_s] at hrel; rw [hrel]
              have hlo : (c j : ℝ) * ((2 ^ s : ℕ) : ℝ) ≤ ((c j * 2 ^ s + (r j).1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_add_right (c j * 2 ^ s) (r j).1
              have hhi : ((c j * 2 ^ s + (r j).1 : ℕ) : ℝ) + 1 ≤ ((c j : ℝ) + 1) * ((2 ^ s : ℕ) : ℝ) := by
                have : c j * 2 ^ s + (r j).1 + 1 ≤ (c j + 1) * 2 ^ s := by have := (r j).2; nlinarith
                exact_mod_cast this
              exact ⟨by nlinarith, by nlinarith⟩
            have hFk_pos : 0 < densityF d p m P0 ω k (cubeMid d p m P0 (k + 1) (fun j => c j * 2 ^ s + (r j).1)) := by
              rw [densityF_const_on_gridCube hp ω (by omega) (hsub_lt k (by omega) c hc)
                hxm'_in_c (cubeMid_mem_gridCube d p m P0 k c)]
              exact hc_pos
            have hxm'_band : cubeMid d p m P0 (k + 1) (fun j => c j * 2 ^ s + (r j).1) ∈ bandSet d p m a :=
              hband (hsub_in0 (k + 1) hk _ hc'_box (cubeMid_mem_gridCube d p m P0 (k + 1) _))
            have hex : ∃ b ≤ m, cubeMid d p m P0 (k + 1) (fun j => c j * 2 ^ s + (r j).1) ∈ bandSet d p m b :=
              ⟨a, ham.le, hxm'_band⟩
            have hfind : Nat.find hex = a := by
              by_contra hne
              have hspec := Nat.find_spec hex
              exact Set.disjoint_left.mp (bandInterval_disjoint hp m hspec.1 ham.le hne) hspec.2.2 hxm'_band.2
            unfold densityF
            simp only [hkm, hex, ↓reduceDIte, hfind]
            rcases hcond with hle | hbt
            · simp only [hle, ↓reduceIte]; exact hFk_pos
            · by_cases hle : k + 1 ≤ a
              · simp only [hle, ↓reduceIte]; exact hFk_pos
              · simp only [hle, ↓reduceIte, hbt]; linarith
        -- Count using Finset.card_biUnion over c ∈ subAt k
        have hstep_card : (subAt (k + 1)).card =
            ∑ c ∈ subAt k,
              (Finset.univ.filter (fun r : Fin d → Fin (2 ^ s) =>
                k + 1 ≤ a ∨ bitAt d p m P0 ω ⟨k, hkm⟩
                  (cubeMid d p m P0 (k + 1) (fun j => c j * 2 ^ s + (r j).1)) = true)).card := by
          have hunion : subAt (k + 1) =
              (subAt k).biUnion (fun c =>
                (Finset.univ.filter (fun r : Fin d → Fin (2 ^ s) =>
                  k + 1 ≤ a ∨ bitAt d p m P0 ω ⟨k, hkm⟩
                    (cubeMid d p m P0 (k + 1) (fun j => c j * 2 ^ s + (r j).1)) = true)).image
                  (fun r j => c j * 2 ^ s + (r j).1)) := by
            ext c'
            simp only [hdecomp, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨c, hc, r, rfl, hcond⟩; exact ⟨c, hc, r, hcond, rfl⟩
            · rintro ⟨c, hc, r, hcond, rfl⟩; exact ⟨c, hc, r, rfl, hcond⟩
          rw [hunion, Finset.card_biUnion]
          · apply Finset.sum_congr rfl
            intro c _
            apply Finset.card_image_of_injective
            intro r₁ r₂ h
            ext j
            have hj : c j * 2 ^ s + (r₁ j).1 = c j * 2 ^ s + (r₂ j).1 := congrFun h j
            exact Nat.add_left_cancel hj
          · intro c₁ _ c₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro c' h1 h2
            rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨r₂, _, heq⟩
            apply hne
            ext j
            have hj := congrFun heq j
            have hdiv1 : (c₁ j * 2 ^ s + (r₁ j).1) / 2 ^ s = c₁ j := by
              rw [mul_comm, Nat.mul_add_div (by positivity : 0 < 2 ^ s), Nat.div_eq_of_lt (r₁ j).2, add_zero]
            have hdiv2 : (c₂ j * 2 ^ s + (r₂ j).1) / 2 ^ s = c₂ j := by
              rw [mul_comm, Nat.mul_add_div (by positivity : 0 < 2 ^ s), Nat.div_eq_of_lt (r₂ j).2, add_zero]
            have hdiv_eq := congrArg (· / 2 ^ s) hj
            linarith
        by_cases hle : k + 1 ≤ a
        · have hsub0 : k + 1 - a = 0 := by omega
          have hsubk : k - a = 0 := by omega
          have ih' := ih (by omega)
          rw [hsubk, pow_zero, mul_one] at ih'
          rw [hsub0, pow_zero, mul_one, hstep_card]
          have hterm : ∀ c ∈ subAt k,
              (Finset.univ.filter (fun r : Fin d → Fin (2 ^ s) =>
                k + 1 ≤ a ∨ bitAt d p m P0 ω ⟨k, hkm⟩
                  (cubeMid d p m P0 (k + 1) (fun j => c j * 2 ^ s + (r j).1)) = true)).card =
                (2 ^ s) ^ d := by
            intro c _
            simp [hle, Fintype.card_fin]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ih', hdiff_eq, pow_add, mul_pow]
        · have hka : a ≤ k := by omega
          have hsub_succ : k + 1 - a = (k - a) + 1 := by omega
          have h2card : 2 * (subAt (k + 1)).card = (subAt k).card * (2 ^ s) ^ d := by
            rw [hstep_card, Finset.mul_sum]
            have hterm : ∀ c ∈ subAt k,
                2 * (Finset.univ.filter (fun r : Fin d → Fin (2 ^ s) =>
                  k + 1 ≤ a ∨ bitAt d p m P0 ω ⟨k, hkm⟩
                    (cubeMid d p m P0 (k + 1) (fun j => c j * 2 ^ s + (r j).1)) = true)).card =
                  (2 ^ s) ^ d := by
              intro c hc
              have hfilt : Finset.univ.filter (fun r : Fin d → Fin (2 ^ s) =>
                  k + 1 ≤ a ∨ bitAt d p m P0 ω ⟨k, hkm⟩
                    (cubeMid d p m P0 (k + 1) (fun j => c j * 2 ^ s + (r j).1)) = true) =
                  Finset.univ.filter (fun r : Fin d → Fin (2 ^ s) =>
                    bitAt d p m P0 ω ⟨k, hkm⟩
                      (cubeMid d p m P0 (k + 1) (fun j => c j * 2 ^ s + (r j).1)) = true) := by
                ext r; simp [hle]
              rw [hfilt]
              exact exact_half_children hd hP0 ω ⟨k, hkm⟩ c (hsub_lt k (by omega) c hc)
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
          calc (subAt (k + 1)).card * 2 ^ (k + 1 - a)
              = (2 * (subAt (k + 1)).card) * 2 ^ (k - a) := by rw [hsub_succ, pow_succ]; ring
            _ = ((subAt k).card * (2 ^ s) ^ d) * 2 ^ (k - a) := by rw [h2card]
            _ = ((subAt k).card * 2 ^ (k - a)) * (2 ^ s) ^ d := by ring
            _ = (2 ^ (rhoExp p m P0 k - rhoExp p m P0 0)) ^ d * (2 ^ s) ^ d := by rw [ih (by omega)]
            _ = (2 ^ (rhoExp p m P0 (k + 1) - rhoExp p m P0 0)) ^ d := by rw [hdiff_eq, pow_add, mul_pow]
    -- Identify retainedR ∩ gridCube 0 c0 with the disjoint union of surviving depth-m cubes
    have hset_eq : retainedR d p m P0 ω ∩ gridCube d p m P0 0 c0 =
        ⋃ c ∈ subAt m, gridCube d p m P0 m c := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hxR, hx0⟩
        have hx_not_m : x ∉ bandSet d p m m := by
          intro hxm
          exact Set.disjoint_left.mp (bandInterval_disjoint hp m ham.le le_rfl (by omega))
            (hband hx0).2 hxm.2
        have hx_main : x ∈ unitCube d ∧ OffGridLines d p m P0 m x ∧ 0 < densityF d p m P0 ω m x := by
          rcases hxR with h | h
          · exact h
          · exact absurd h hx_not_m
        set c : Fin d → ℕ := fun j => gridCoord (rhoExp p m P0 m) (x j)
        have hc_lt : ∀ j, c j < 2 ^ rhoExp p m P0 m := fun j => by
          unfold c gridCoord
          have hpos : 0 < 2 ^ rhoExp p m P0 m := by positivity
          omega
        have hx_in_c : x ∈ gridCube d p m P0 m c := by
          intro j _
          have hxj := hx_main.1 j (Set.mem_univ j)
          have hρ := meshRho_pos' p m P0 m
          have hpow : (2 : ℝ) ^ rhoExp p m P0 m * meshRho p m P0 m = 1 := by
            simpa [Nat.cast_pow, Nat.cast_ofNat] using two_pow_mul_meshRho' p m P0 m
          have hfl_nn : 0 ≤ ⌊x j * (2 : ℝ) ^ rhoExp p m P0 m⌋ :=
            Int.floor_nonneg.mpr (mul_nonneg hxj.1.le (by positivity))
          have hfl_lt : ⌊x j * (2 : ℝ) ^ rhoExp p m P0 m⌋ < (2 ^ rhoExp p m P0 m : ℕ) := by
            rw [Int.floor_lt]; push_cast
            have hpos : (0 : ℝ) < (2 : ℝ) ^ rhoExp p m P0 m := by positivity
            have hx1 : x j < 1 := hxj.2
            nlinarith
          have hc_eq : (c j : ℝ) = (⌊x j * (2 : ℝ) ^ rhoExp p m P0 m⌋ : ℝ) := by
            unfold c gridCoord
            have hle : Int.toNat ⌊x j * (2 : ℝ) ^ rhoExp p m P0 m⌋ ≤ 2 ^ rhoExp p m P0 m - 1 := by omega
            rw [min_eq_left hle]
            exact_mod_cast Int.toNat_of_nonneg hfl_nn
          have hlo : (c j : ℝ) * meshRho p m P0 m ≤ x j := by
            rw [hc_eq]
            have := Int.floor_le (x j * (2 : ℝ) ^ rhoExp p m P0 m)
            calc (⌊x j * (2 : ℝ) ^ rhoExp p m P0 m⌋ : ℝ) * meshRho p m P0 m
                ≤ (x j * (2 : ℝ) ^ rhoExp p m P0 m) * meshRho p m P0 m := mul_le_mul_of_nonneg_right this hρ.le
              _ = x j * ((2 : ℝ) ^ rhoExp p m P0 m * meshRho p m P0 m) := by ring
              _ = x j := by rw [hpow, mul_one]
          have hhi : x j < ((c j : ℝ) + 1) * meshRho p m P0 m := by
            rw [hc_eq]
            have := Int.lt_floor_add_one (x j * (2 : ℝ) ^ rhoExp p m P0 m)
            calc x j = x j * ((2 : ℝ) ^ rhoExp p m P0 m * meshRho p m P0 m) := by rw [hpow, mul_one]
              _ = (x j * (2 : ℝ) ^ rhoExp p m P0 m) * meshRho p m P0 m := by ring
              _ < ((⌊x j * (2 : ℝ) ^ rhoExp p m P0 m⌋ : ℝ) + 1) * meshRho p m P0 m :=
                mul_lt_mul_of_pos_right this hρ
          exact ⟨lt_of_le_of_ne hlo (fun hEq => hx_main.2.1 j (c j : ℤ) (by simpa using hEq.symm)), hhi⟩
        have hc_in_box : c ∈ Fintype.piFinset (fun j : Fin d =>
            Finset.Ico (c0 j * 2 ^ (rhoExp p m P0 m - rhoExp p m P0 0))
                       ((c0 j + 1) * 2 ^ (rhoExp p m P0 m - rhoExp p m P0 0))) := by
          rw [Fintype.mem_piFinset]; intro j
          have hdiv := gridCoord_of_mem_gridCube (p := p) (m := m) (P0 := P0)
            (k₁ := 0) (k₂ := m) (Nat.zero_le m) hc_lt hx_in_c j
          have h0 := gridCoord_of_mem_gridCube (p := p) (m := m) (P0 := P0)
            (k₁ := 0) (k₂ := 0) le_rfl hc0 hx0 j
          simp only [Nat.sub_self, pow_zero, Nat.div_one] at h0
          have heq_div : c j / 2 ^ (rhoExp p m P0 m - rhoExp p m P0 0) = c0 j := by rw [← hdiv, h0]
          rw [Finset.mem_Ico]
          have h2s : 0 < 2 ^ (rhoExp p m P0 m - rhoExp p m P0 0) := by positivity
          exact ⟨by rw [← heq_div]; exact Nat.div_mul_le_self _ _,
                 by have := Nat.lt_div_mul_add h2s (a := c j); rw [heq_div] at this; linarith⟩
        have hmid_pos : 0 < densityF d p m P0 ω m (cubeMid d p m P0 m c) := by
          rw [densityF_const_on_gridCube hp ω le_rfl hc_lt (cubeMid_mem_gridCube d p m P0 m c) hx_in_c]
          exact hx_main.2.2
        exact ⟨c, Finset.mem_filter.mpr ⟨hc_in_box, hmid_pos⟩, hx_in_c⟩
      · rintro ⟨c, hc, hx⟩
        have hc_lt := hsub_lt m le_rfl c hc
        have hc_box := (Finset.mem_filter.mp hc).1
        have hc_pos := (Finset.mem_filter.mp hc).2
        refine ⟨Or.inl ⟨gridCube_subset_unitCube hc_lt hx, gridCube_offGridLines c hx, ?_⟩,
                hsub_in0 m le_rfl c hc_box hx⟩
        rw [densityF_const_on_gridCube hp ω le_rfl hc_lt hx (cubeMid_mem_gridCube d p m P0 m c)]
        exact hc_pos
    rw [hset_eq, measure_biUnion_finset]
    · simp_rw [volume_gridCube]
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have hcard_m := hcard m le_rfl
      have hcard_r : ((subAt m).card : ℝ) * (2 : ℝ) ^ (m - a) =
          (((2 ^ (rhoExp p m P0 m - rhoExp p m P0 0) : ℕ) : ℝ)) ^ d := by
        exact_mod_cast hcard_m
      have hrel := meshRho_eq_mul' p m P0 (Nat.zero_le m)
      have h2ma_pos : (0 : ℝ) < (2 : ℝ) ^ (m - a) := by positivity
      have htau_eq : tau m * (2 : ℝ) ^ a = ((2 : ℝ) ^ (m - a))⁻¹ := by
        unfold tau
        rw [← zpow_natCast (2 : ℝ) a, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          ← zpow_natCast (2 : ℝ) (m - a), ← zpow_neg]
        congr 1; omega
      rw [htau_eq, hrel, mul_pow, ← hcard_r]
      field_simp [h2ma_pos.ne']
    · intro c₁ _ c₂ _ hne; exact gridCube_disjoint hne
    · intro c _; exact (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).measurableSet

/-- Volume of `retainedR` intersected with any strip `{x ∈ unitCube d | lo < x 0 < hi}`
whose endpoints are multiples of `ρ_0` and which lies inside a single band `a ≤ m`. -/
private lemma volume_retainedR_inter_strip {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) {P0 : ℕ} (hP0 : 2 ≤ P0)
    (ω : StageSampleSpace d p m P0)
    {k₁ k₂ a : ℕ} (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ 2 ^ rhoExp p m P0 0) (ha : a ≤ m)
    (hstrip_sub : ∀ c : Fin d → ℕ, (k₁ ≤ c 0 ∧ c 0 < k₂) → (∀ j, c j < 2 ^ rhoExp p m P0 0) →
      gridCube d p m P0 0 c ⊆ bandSet d p m a) :
    let ρ0 := meshRho p m P0 0
    volume (retainedR d p m P0 ω ∩ {x ∈ unitCube d | (k₁ : ℝ) * ρ0 < x 0 ∧ x 0 < (k₂ : ℝ) * ρ0}) =
      ENNReal.ofReal (tau m * (2 : ℝ) ^ a * (((k₂ - k₁ : ℕ) : ℝ) * ρ0)) := by
  intro ρ0
  set M := 2 ^ rhoExp p m P0 0
  have hM_mul : (M : ℝ) * ρ0 = 1 := two_pow_mul_meshRho' p m P0 0
  have hρ0_pos : 0 < ρ0 := meshRho_pos' p m P0 0
  let C : Finset (Fin d → ℕ) :=
    Fintype.piFinset (fun j : Fin d => if j = 0 then Finset.Ico k₁ k₂ else Finset.range M)
  have hC_sub : ∀ c ∈ C, ∀ j, c j < M := by
    intro c hc j
    have hj := Fintype.mem_piFinset.mp hc j
    split_ifs at hj with h0
    · exact lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hk2
    · exact Finset.mem_range.mp hj
  have hC_strip : ∀ c ∈ C,
      gridCube d p m P0 0 c ⊆ {x ∈ unitCube d | (k₁ : ℝ) * ρ0 < x 0 ∧ x 0 < (k₂ : ℝ) * ρ0} := by
    intro c hc x hx
    have h0 := Fintype.mem_piFinset.mp hc 0
    simp only [↓reduceIte, Finset.mem_Ico] at h0
    have hx0 := hx 0 (Set.mem_univ 0)
    refine ⟨gridCube_subset_unitCube (hC_sub c hc) hx, ?_, ?_⟩
    · have h1 : (k₁ : ℝ) ≤ (c 0 : ℝ) := by exact_mod_cast h0.1
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hρ0_pos.le) hx0.1
    · have h1 : (c 0 : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h0.2
      exact lt_of_lt_of_le hx0.2 (mul_le_mul_of_nonneg_right h1 hρ0_pos.le)
  -- The union of gridCube 0 c over c ∈ C equals the strip up to null depth-0 grid hyperplanes
  let Grid : Set (Euc d) := ⋃ j : Fin d, ⋃ r ∈ Finset.range (M + 1), {x : Euc d | x j = (r : ℝ) * ρ0}
  have hGrid_zero : volume Grid = 0 := by
    apply measure_iUnion_null; intro j
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr ?_
    intro r _
    have heq : {x : Euc d | x j = (r : ℝ) * ρ0} =
        Set.pi Set.univ (fun i : Fin d => if i = j then {(r : ℝ) * ρ0} else Set.univ) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro h i; split_ifs with hi
        · subst hi; exact Set.mem_singleton_iff.mpr h
        · exact Set.mem_univ _
      · intro h; simpa using h j
    rw [heq, volume_pi_univ]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hdiff_sub :
      (retainedR d p m P0 ω ∩ {x ∈ unitCube d | (k₁ : ℝ) * ρ0 < x 0 ∧ x 0 < (k₂ : ℝ) * ρ0}) \
        (⋃ c ∈ C, retainedR d p m P0 ω ∩ gridCube d p m P0 0 c) ⊆ Grid := by
    intro x ⟨⟨hxR, hxQ, hlo, hhi⟩, hnot⟩
    by_contra hxG
    have hx_off : ∀ j : Fin d, ∀ r : ℕ, r ≤ M → x j ≠ (r : ℝ) * ρ0 := by
      intro j r hr hEq
      exact hxG (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr (by omega), hEq⟩⟩)
    set c : Fin d → ℕ := fun j => gridCoord (rhoExp p m P0 0) (x j)
    have hc_lt : ∀ j, c j < M := fun j => by
      unfold c gridCoord
      have hpos : 0 < M := by positivity
      change min _ (M - 1) < M
      omega
    have hx_in_c : x ∈ gridCube d p m P0 0 c := by
      intro j _
      have hxj := hxQ j (Set.mem_univ j)
      have hfl_nn : 0 ≤ ⌊x j * (2 : ℝ) ^ rhoExp p m P0 0⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hxj.1.le (by positivity))
      have hfl_lt : ⌊x j * (2 : ℝ) ^ rhoExp p m P0 0⌋ < (M : ℕ) := by
        rw [Int.floor_lt]; push_cast
        have hpos : (0 : ℝ) < (M : ℝ) := by positivity
        have hx1 : x j < 1 := hxj.2
        have hM_eq : (2 : ℝ) ^ rhoExp p m P0 0 = (M : ℝ) := by dsimp [M]; push_cast; rfl
        rw [hM_eq]; nlinarith
      have hc_eq : (c j : ℝ) = (⌊x j * (2 : ℝ) ^ rhoExp p m P0 0⌋ : ℝ) := by
        unfold c gridCoord
        have hle : Int.toNat ⌊x j * (2 : ℝ) ^ rhoExp p m P0 0⌋ ≤ 2 ^ rhoExp p m P0 0 - 1 := by
          change _ ≤ M - 1; omega
        rw [min_eq_left hle]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
      have hlo_j : (c j : ℝ) * ρ0 ≤ x j := by
        rw [hc_eq]
        have := Int.floor_le (x j * (2 : ℝ) ^ rhoExp p m P0 0)
        calc (⌊x j * (2 : ℝ) ^ rhoExp p m P0 0⌋ : ℝ) * ρ0
            ≤ (x j * (2 : ℝ) ^ rhoExp p m P0 0) * ρ0 := mul_le_mul_of_nonneg_right this hρ0_pos.le
          _ = x j * ((M : ℝ) * ρ0) := by push_cast [M]; ring
          _ = x j := by rw [hM_mul, mul_one]
      have hhi_j : x j < ((c j : ℝ) + 1) * ρ0 := by
        rw [hc_eq]
        have := Int.lt_floor_add_one (x j * (2 : ℝ) ^ rhoExp p m P0 0)
        calc x j = x j * ((M : ℝ) * ρ0) := by rw [hM_mul, mul_one]
          _ = (x j * (2 : ℝ) ^ rhoExp p m P0 0) * ρ0 := by push_cast [M]; ring
          _ < ((⌊x j * (2 : ℝ) ^ rhoExp p m P0 0⌋ : ℝ) + 1) * ρ0 := mul_lt_mul_of_pos_right this hρ0_pos
      exact ⟨lt_of_le_of_ne hlo_j (fun hEq => hx_off j (c j) (hc_lt j).le hEq.symm), hhi_j⟩
    have hc_mem : c ∈ C := by
      rw [Fintype.mem_piFinset]; intro j
      split_ifs with h0
      · subst h0; rw [Finset.mem_Ico]
        have hx0 := hx_in_c 0 (Set.mem_univ 0)
        have h1 : (k₁ : ℝ) < (c 0 : ℝ) + 1 := lt_of_mul_lt_mul_right (lt_trans hlo hx0.2) hρ0_pos.le
        have h2 : (c 0 : ℝ) < (k₂ : ℝ) := lt_of_mul_lt_mul_right (lt_trans hx0.1 hhi) hρ0_pos.le
        have h1n : k₁ < c 0 + 1 := by exact_mod_cast h1
        have h2n : c 0 < k₂ := by exact_mod_cast h2
        omega
      · exact Finset.mem_range.mpr (hc_lt j)
    exact hnot (Set.mem_biUnion hc_mem ⟨hxR, hx_in_c⟩)
  have hsub_rev : (⋃ c ∈ C, retainedR d p m P0 ω ∩ gridCube d p m P0 0 c) ⊆
      retainedR d p m P0 ω ∩ {x ∈ unitCube d | (k₁ : ℝ) * ρ0 < x 0 ∧ x 0 < (k₂ : ℝ) * ρ0} := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨c, hc, hxR, hxc⟩
    exact ⟨hxR, hC_strip c hc hxc⟩
  have hvol_eq :
      volume (retainedR d p m P0 ω ∩ {x ∈ unitCube d | (k₁ : ℝ) * ρ0 < x 0 ∧ x 0 < (k₂ : ℝ) * ρ0}) =
      volume (⋃ c ∈ C, retainedR d p m P0 ω ∩ gridCube d p m P0 0 c) := by
    apply le_antisymm
    · calc volume _ ≤ volume ((⋃ c ∈ C, retainedR d p m P0 ω ∩ gridCube d p m P0 0 c) ∪ Grid) :=
            measure_mono (fun x hx => by
              by_cases hm : x ∈ ⋃ c ∈ C, retainedR d p m P0 ω ∩ gridCube d p m P0 0 c
              · exact Or.inl hm
              · exact Or.inr (hdiff_sub ⟨hx, hm⟩))
        _ ≤ volume (⋃ c ∈ C, retainedR d p m P0 ω ∩ gridCube d p m P0 0 c) + volume Grid :=
            measure_union_le _ _
        _ = volume (⋃ c ∈ C, retainedR d p m P0 ω ∩ gridCube d p m P0 0 c) := by rw [hGrid_zero, add_zero]
    · exact measure_mono hsub_rev
  rw [hvol_eq, measure_biUnion_finset]
  · have hterm : ∀ c ∈ C,
        volume (retainedR d p m P0 ω ∩ gridCube d p m P0 0 c) =
          ENNReal.ofReal (tau m * (2 : ℝ) ^ a * ρ0 ^ d) := by
      intro c hc
      have h0 := Fintype.mem_piFinset.mp hc 0
      simp only [↓reduceIte, Finset.mem_Ico] at h0
      exact volume_retainedR_inter_gridCube0 hd hp hP0 ω (hC_sub c hc) ha (hstrip_sub c h0 (hC_sub c hc))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have hcard_C : C.card = (k₂ - k₁) * M ^ (d - 1) := by
      unfold C
      rw [Fintype.card_piFinset]
      rcases hd with rfl | rfl
      · simp
      · simp [Fin.prod_univ_two]
    rw [hcard_C, Nat.cast_mul, Nat.cast_pow]
    rcases hd with rfl | rfl
    · simp; ring
    · change (((k₂ - k₁ : ℕ) : ℝ) * (M : ℝ) ^ (2 - 1)) * (tau m * (2 : ℝ) ^ a * ρ0 ^ 2) = _
      rw [show (2 : ℕ) - 1 = 1 by decide, pow_one, pow_two]
      calc (((k₂ - k₁ : ℕ) : ℝ) * (M : ℝ)) * (tau m * (2 : ℝ) ^ a * (ρ0 * ρ0))
          = tau m * (2 : ℝ) ^ a * (((k₂ - k₁ : ℕ) : ℝ) * ρ0) * ((M : ℝ) * ρ0) := by ring
        _ = tau m * (2 : ℝ) ^ a * (((k₂ - k₁ : ℕ) : ℝ) * ρ0) := by rw [hM_mul, mul_one]
  · intro c₁ _ c₂ _ hne
    exact (gridCube_disjoint hne).mono Set.inter_subset_right Set.inter_subset_right
  · intro c _
    exact (retainedR_isOpen d hd p hp m hm P0 hP0 ω).measurableSet.inter
      (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).measurableSet

/-- Exact volume of `retainedR ∩ bandSet a` for every band `a ≤ m`. -/
private lemma volume_retainedR_inter_band {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) {P0 : ℕ} (hP0 : 2 ≤ P0)
    (ω : StageSampleSpace d p m P0) {a : ℕ} (ha : a ≤ m) :
    volume (retainedR d p m P0 ω ∩ bandSet d p m a) =
      ENNReal.ofReal (if a < m then tau m * (2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1))
                      else bandPt p m) := by
  set ρ0 := meshRho p m P0 0
  have hρ0_eq : ρ0 = bandPt p m := by unfold ρ0 meshRho rhoExp bandPt; simp
  have hρ0_pos : 0 < ρ0 := meshRho_pos' p m P0 0
  have hpt_mul : ∀ b ≤ m, bandPt p b = ((2 ^ (bandExp p m - bandExp p b) : ℕ) : ℝ) * ρ0 := by
    intro b hb
    have hle := bandExp_mono hp hb
    rw [hρ0_eq]; unfold bandPt
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  by_cases ham : a < m
  · simp only [ham, ↓reduceIte]
    set k₁ := 2 ^ (bandExp p m - bandExp p (a + 1))
    set k₂ := 2 ^ (bandExp p m - bandExp p a)
    have hk12 : k₁ ≤ k₂ := Nat.pow_le_pow_right (by norm_num) (by
      have := bandExp_mono hp (show a ≤ a + 1 by omega); omega)
    have hk2 : k₂ ≤ 2 ^ rhoExp p m P0 0 := by
      unfold rhoExp; simp only [↓reduceIte]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have hstrip_eq : {x ∈ unitCube d | (k₁ : ℝ) * ρ0 < x 0 ∧ x 0 < (k₂ : ℝ) * ρ0} =
        bandSet d p m a := by
      ext x; simp only [bandSet, bandInterval, ham, ↓reduceIte, Set.mem_sep_iff, Set.mem_Ioo]
      rw [← hpt_mul (a + 1) (by omega), ← hpt_mul a ha]
    rw [← hstrip_eq]
    have hsub : ∀ c : Fin d → ℕ, (k₁ ≤ c 0 ∧ c 0 < k₂) → (∀ j, c j < 2 ^ rhoExp p m P0 0) →
        gridCube d p m P0 0 c ⊆ bandSet d p m a := by
      intro c ⟨hc1, hc2⟩ hc x hx
      rw [← hstrip_eq]
      have hx0 := hx 0 (Set.mem_univ 0)
      refine ⟨gridCube_subset_unitCube hc hx, ?_, ?_⟩
      · have h1 : (k₁ : ℝ) ≤ (c 0 : ℝ) := by exact_mod_cast hc1
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hρ0_pos.le) hx0.1
      · have h1 : (c 0 : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hc2
        exact lt_of_lt_of_le hx0.2 (mul_le_mul_of_nonneg_right h1 hρ0_pos.le)
    rw [volume_retainedR_inter_strip hd hp hm hP0 ω hk12 hk2 ha hsub]
    congr 1
    rw [Nat.cast_sub hk12, sub_mul, ← hpt_mul a ha, ← hpt_mul (a + 1) (by omega)]
  · simp only [ham, ↓reduceIte]
    have ha_eq : a = m := by omega
    subst ha_eq
    have hsub : bandSet d p a a ⊆ retainedR d p a P0 ω := fun x hx => Or.inr hx
    rw [Set.inter_eq_right.mpr hsub, volume_bandSet p a a hp]
    simp

/-- Exact volume of `retainedR` on `{1/2 < x 0 < 3/4}` and `{3/4 < x 0 < 1}` is `τ / 4`. -/
private lemma volume_retainedR_inter_quarters {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) {P0 : ℕ} (hP0 : 2 ≤ P0)
    (ω : StageSampleSpace d p m P0) :
    volume (retainedR d p m P0 ω ∩ {x ∈ unitCube d | (1 / 2 : ℝ) < x 0 ∧ x 0 < 3 / 4}) =
      ENNReal.ofReal (tau m / 4) ∧
    volume (retainedR d p m P0 ω ∩ {x ∈ unitCube d | (3 / 4 : ℝ) < x 0 ∧ x 0 < 1}) =
      ENNReal.ofReal (tau m / 4) := by
  set e0 := rhoExp p m P0 0
  have he0_ge : 2 ≤ e0 := by
    unfold e0 rhoExp; simp only [↓reduceIte]
    exact le_trans (bandExp_one_ge_two' hp) (bandExp_mono hp hm)
  set q := 2 ^ (e0 - 2)
  set ρ0 := meshRho p m P0 0
  have hρ0_pos : 0 < ρ0 := meshRho_pos' p m P0 0
  have h4q : 4 * q = 2 ^ e0 := by
    dsimp only [q]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have hq_mul : (q : ℝ) * ρ0 = 1 / 4 := by
    have hM := two_pow_mul_meshRho' p m P0 0
    have h4q' : (4 : ℝ) * (q : ℝ) = ((2 ^ e0 : ℕ) : ℝ) := by exact_mod_cast h4q
    change ((2 ^ e0 : ℕ) : ℝ) * ρ0 = 1 at hM
    rw [← h4q'] at hM
    linarith
  have hq_2 : ((2 * q : ℕ) : ℝ) * ρ0 = 1 / 2 := by push_cast; linarith
  have hq_3 : ((3 * q : ℕ) : ℝ) * ρ0 = 3 / 4 := by push_cast; linarith
  have hq_4 : ((4 * q : ℕ) : ℝ) * ρ0 = 1 := by push_cast; linarith
  have hb1_le : bandPt p 1 ≤ 1 / 4 := bandPt_one_le_quarter' hp
  have hsub_b0 : ∀ (k₁ k₂ : ℕ), q ≤ k₁ → k₂ ≤ 4 * q →
      ∀ c : Fin d → ℕ, (k₁ ≤ c 0 ∧ c 0 < k₂) → (∀ j, c j < 2 ^ e0) →
        gridCube d p m P0 0 c ⊆ bandSet d p m 0 := by
    intro k₁ k₂ hk1 _ c ⟨hc1, _⟩ hc x hx
    have hxQ := gridCube_subset_unitCube hc hx
    have hx0 := hx 0 (Set.mem_univ 0)
    refine ⟨hxQ, ?_⟩
    unfold bandInterval; simp only [show 0 < m by omega, ↓reduceIte, bandPt_zero', Set.mem_Ioo]
    have hq_le : (q : ℝ) ≤ (c 0 : ℝ) := by exact_mod_cast le_trans hk1 hc1
    have hlo : 1 / 4 < x 0 := by
      calc (1 / 4 : ℝ) = (q : ℝ) * ρ0 := hq_mul.symm
        _ ≤ (c 0 : ℝ) * ρ0 := mul_le_mul_of_nonneg_right hq_le hρ0_pos.le
        _ < x 0 := hx0.1
    exact ⟨lt_of_le_of_lt hb1_le hlo, (hxQ 0 (Set.mem_univ 0)).2⟩
  have h3q_le : 3 * q ≤ 2 ^ rhoExp p m P0 0 := by change 3 * q ≤ 2 ^ e0; omega
  have h4q_le : 4 * q ≤ 2 ^ rhoExp p m P0 0 := by change 4 * q ≤ 2 ^ e0; omega
  constructor
  · have heq : {x ∈ unitCube d | (1 / 2 : ℝ) < x 0 ∧ x 0 < 3 / 4} =
        {x ∈ unitCube d | ((2 * q : ℕ) : ℝ) * ρ0 < x 0 ∧ x 0 < ((3 * q : ℕ) : ℝ) * ρ0} := by
      rw [hq_2, hq_3]
    rw [heq, volume_retainedR_inter_strip hd hp hm hP0 ω (by omega) h3q_le (Nat.zero_le m)
      (hsub_b0 (2 * q) (3 * q) (by omega) (by omega))]
    congr 1
    have hdiff : 3 * q - 2 * q = q := by omega
    rw [hdiff, pow_zero, mul_one, hq_mul]; ring
  · have heq : {x ∈ unitCube d | (3 / 4 : ℝ) < x 0 ∧ x 0 < 1} =
        {x ∈ unitCube d | ((3 * q : ℕ) : ℝ) * ρ0 < x 0 ∧ x 0 < ((4 * q : ℕ) : ℝ) * ρ0} := by
      rw [hq_3, hq_4]
    rw [heq, volume_retainedR_inter_strip hd hp hm hP0 ω (by omega) h4q_le (Nat.zero_le m)
      (hsub_b0 (3 * q) (4 * q) (by omega) le_rfl)]
    congr 1
    have hdiff : 4 * q - 3 * q = q := by omega
    rw [hdiff, pow_zero, mul_one, hq_mul]; ring

/-- Elementary MVT inequality: `a^(-1/q) * (a - b) ≤ p * (a^(1/p) - b^(1/p))` for `0 < b < a`. -/
private lemma rpow_sub_ge_mul {p : ℝ} (hp : 1 < p) {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    a ^ (-(1 / conjExp p)) * (a - b) ≤ p * (a ^ (1 / p) - b ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < conjExp p := lt_trans zero_lt_one (conjExp_gt_one hp)
  have hid := conjExp_identities hp
  let g : ℝ → ℝ := fun x => p * x ^ (1 / p)
  have hderiv : ∀ x ∈ Set.Ioo b a, HasDerivAt g (x ^ (-(1 / conjExp p))) x := by
    intro x hx
    have hxpos : 0 < x := lt_trans hb hx.1
    have h1 := Real.hasDerivAt_rpow_const (p := 1 / p) (Or.inl hxpos.ne')
    have h2 := h1.const_mul p
    convert h2 using 1
    have hexp : 1 / p - 1 = -(1 / conjExp p) := by linarith [hid.1]
    rw [hexp]; field_simp [hp0.ne']
  have hcont : ContinuousOn g (Set.Icc b a) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hb hx.1
    exact ((continuousAt_id.rpow_const (Or.inl hxpos.ne')).const_mul p).continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x => x ^ (-(1 / conjExp p))) hba hcont hderiv
  have hc_pos : 0 < c := lt_trans hb hc.1
  have hc_le : a ^ (-(1 / conjExp p)) ≤ c ^ (-(1 / conjExp p)) := by
    rw [Real.rpow_neg (lt_trans hb hba).le, Real.rpow_neg hc_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _)
      (Real.rpow_le_rpow hc_pos.le hc.2.le (by positivity))
  have hdiff_pos : 0 < a - b := sub_pos.mpr hba
  have hga : g a - g b = p * (a ^ (1 / p) - b ^ (1 / p)) := by dsimp [g]; ring
  rw [← hga]
  have hEq : g a - g b = c ^ (-(1 / conjExp p)) * (a - b) := by
    rw [eq_div_iff hdiff_pos.ne'] at hslope; linarith
  rw [hEq]
  exact mul_le_mul_of_nonneg_right hc_le hdiff_pos.le

/-- Deterministic upper bound `|R_m| ≤ p τ`. -/
private lemma volume_retainedR_le {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) {P0 : ℕ} (hP0 : 2 ≤ P0)
    (ω : StageSampleSpace d p m P0) :
    volume (retainedR d p m P0 ω) ≤ ENNReal.ofReal (p * tau m) := by
  -- Every point of retainedR lies in some bandSet a (a ≤ m), except finitely many band boundaries
  let Bdy : Set (Euc d) := ⋃ a ∈ Finset.range (m + 1), {x : Euc d | x 0 = bandPt p a}
  have hBdy_zero : volume Bdy = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr ?_
    intro a _
    have heq : {x : Euc d | x 0 = bandPt p a} =
        Set.pi Set.univ (fun j : Fin d => if j = 0 then {bandPt p a} else Set.univ) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro h j; split_ifs with hj
        · subst hj; exact Set.mem_singleton_iff.mpr h
        · exact Set.mem_univ _
      · intro h; simpa using h 0
    rw [heq, volume_pi_univ]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
  have hcover : retainedR d p m P0 ω ⊆ (⋃ a ∈ Finset.range (m + 1), retainedR d p m P0 ω ∩ bandSet d p m a) ∪ Bdy := by
    intro x hxR
    by_cases hxB : x ∈ Bdy
    · exact Or.inr hxB
    · left
      have hxQ : x ∈ unitCube d := retainedR_subset_unitCube d p m P0 ω hxR
      have hx_ne : ∀ a ≤ m, x 0 ≠ bandPt p a := fun a ha hEq =>
        hxB (Set.mem_iUnion₂.mpr ⟨a, Finset.mem_range.mpr (by omega), hEq⟩)
      by_cases hlt_m : x 0 < bandPt p m
      · refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (by omega), hxR, hxQ, ?_⟩
        unfold bandInterval; simp [hlt_m, (hxQ 0 (Set.mem_univ 0)).1]
      · let S := (Finset.range (m + 1)).filter (fun a => x 0 < bandPt p a)
        have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by rw [bandPt_zero']; exact (hxQ 0 (Set.mem_univ 0)).2⟩⟩
        set a := S.max' hSne
        have ha_mem : a ∈ Finset.range (m + 1) ∧ x 0 < bandPt p a :=
          Finset.mem_filter.mp (Finset.max'_mem S hSne)
        have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_mem.1)
        have ha_lt_m : a < m := by
          rcases eq_or_lt_of_le ha_le with ha_eq | hlt
          · have hmem2 := ha_mem.2; rw [ha_eq] at hmem2; exact absurd hmem2 hlt_m
          · exact hlt
        have ha1_gt : bandPt p (a + 1) < x 0 := by
          have hnot : ¬ (x 0 < bandPt p (a + 1)) := by
            intro hlt
            have := Finset.le_max' S (a + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩)
            omega
          exact lt_of_le_of_ne (not_lt.mp hnot) (hx_ne (a + 1) (by omega)).symm
        refine Set.mem_iUnion₂.mpr ⟨a, Finset.mem_range.mpr (by omega), hxR, hxQ, ?_⟩
        unfold bandInterval; simp [ha_lt_m, ha1_gt, ha_mem.2]
  have hsum_le :
      volume (retainedR d p m P0 ω) ≤
        ∑ a ∈ Finset.range (m + 1), volume (retainedR d p m P0 ω ∩ bandSet d p m a) := by
    calc volume (retainedR d p m P0 ω)
        ≤ volume ((⋃ a ∈ Finset.range (m + 1), retainedR d p m P0 ω ∩ bandSet d p m a) ∪ Bdy) :=
          measure_mono hcover
      _ ≤ volume (⋃ a ∈ Finset.range (m + 1), retainedR d p m P0 ω ∩ bandSet d p m a) + volume Bdy :=
          measure_union_le _ _
      _ = volume (⋃ a ∈ Finset.range (m + 1), retainedR d p m P0 ω ∩ bandSet d p m a) := by
          rw [hBdy_zero, add_zero]
      _ ≤ ∑ a ∈ Finset.range (m + 1), volume (retainedR d p m P0 ω ∩ bandSet d p m a) :=
          measure_biUnion_finset_le _ _
  -- Evaluate the sum via volume_retainedR_inter_band and telescope with p * t_a^(1/p)
  have h2a_le : ∀ a : ℕ, (2 : ℝ) ^ a ≤ (bandPt p a) ^ (-(1 / conjExp p)) := by
    intro a
    have hq_pos : 0 < conjExp p := lt_trans zero_lt_one (conjExp_gt_one hp)
    have hta_le : bandPt p a ≤ (2 : ℝ) ^ (-(a : ℝ) * conjExp p) := (bandPt_rpow_bounds hp a).2
    have hta_pos : 0 < bandPt p a := bandPt_pos' p a
    have hpow_eq : ((2 : ℝ) ^ (-(a : ℝ) * conjExp p)) ^ (-(1 / conjExp p)) = (2 : ℝ) ^ a := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : -(a : ℝ) * conjExp p * -(1 / conjExp p) = (a : ℝ) := by field_simp [hq_pos.ne']
      rw [hexp, Real.rpow_natCast]
    rw [← hpow_eq, Real.rpow_neg hta_pos.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hta_pos _)
      (Real.rpow_le_rpow hta_pos.le hta_le (by positivity))
  have hsum_real :
      (∑ a ∈ Finset.range m, (2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1))) +
        (2 : ℝ) ^ m * bandPt p m ≤ p := by
    have hterm : ∀ a ∈ Finset.range m,
        (2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1)) ≤
          p * ((bandPt p a) ^ (1 / p) - (bandPt p (a + 1)) ^ (1 / p)) := by
      intro a _
      have hlt : bandPt p (a + 1) < bandPt p a := bandPt_strictAnti' hp (Nat.lt_succ_self a)
      calc (2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1))
          ≤ (bandPt p a) ^ (-(1 / conjExp p)) * (bandPt p a - bandPt p (a + 1)) :=
            mul_le_mul_of_nonneg_right (h2a_le a) (sub_nonneg.mpr hlt.le)
        _ ≤ p * ((bandPt p a) ^ (1 / p) - (bandPt p (a + 1)) ^ (1 / p)) :=
            rpow_sub_ge_mul hp (bandPt_pos' p (a + 1)) hlt
    have hlast : (2 : ℝ) ^ m * bandPt p m ≤ p * (bandPt p m) ^ (1 / p) := by
      have hid := conjExp_identities hp
      have htm_pos : 0 < bandPt p m := bandPt_pos' p m
      calc (2 : ℝ) ^ m * bandPt p m
          ≤ (bandPt p m) ^ (-(1 / conjExp p)) * bandPt p m :=
            mul_le_mul_of_nonneg_right (h2a_le m) htm_pos.le
        _ = (bandPt p m) ^ (-(1 / conjExp p) + 1) := by
            rw [Real.rpow_add htm_pos, Real.rpow_one]
        _ = (bandPt p m) ^ (1 / p) := by congr 1; linarith [hid.1]
        _ ≤ p * (bandPt p m) ^ (1 / p) := by
            have hnn : 0 ≤ (bandPt p m) ^ (1 / p) := by positivity
            nlinarith
    have htele :
        ∑ a ∈ Finset.range m, p * ((bandPt p a) ^ (1 / p) - (bandPt p (a + 1)) ^ (1 / p)) =
          p * ((bandPt p 0) ^ (1 / p) - (bandPt p m) ^ (1 / p)) := by
      rw [← Finset.mul_sum]
      congr 1
      have h := Finset.sum_range_sub' (fun a => (bandPt p a) ^ (1 / p)) m
      exact h
    calc (∑ a ∈ Finset.range m, (2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1))) + (2 : ℝ) ^ m * bandPt p m
        ≤ (∑ a ∈ Finset.range m, p * ((bandPt p a) ^ (1 / p) - (bandPt p (a + 1)) ^ (1 / p))) +
            p * (bandPt p m) ^ (1 / p) := add_le_add (Finset.sum_le_sum hterm) hlast
      _ = p * (bandPt p 0) ^ (1 / p) := by rw [htele]; ring
      _ = p := by rw [bandPt_zero', Real.one_rpow, mul_one]
  refine le_trans hsum_le ?_
  rw [Finset.sum_range_succ]
  have hrange_eq :
      ∑ a ∈ Finset.range m, volume (retainedR d p m P0 ω ∩ bandSet d p m a) =
        ENNReal.ofReal (tau m * ∑ a ∈ Finset.range m, (2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1))) := by
    have hterm_eq : ∀ a ∈ Finset.range m,
        volume (retainedR d p m P0 ω ∩ bandSet d p m a) =
          ENNReal.ofReal (tau m * ((2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1)))) := by
      intro a ha
      have ham : a < m := Finset.mem_range.mp ha
      rw [volume_retainedR_inter_band hd hp hm hP0 ω ham.le]
      simp only [ham, ↓reduceIte]; congr 1; ring
    rw [Finset.sum_congr rfl hterm_eq, ← ENNReal.ofReal_sum_of_nonneg]
    · rw [← Finset.mul_sum]
    · intro a ha
      have hlt := bandPt_strictAnti' hp (Nat.lt_succ_self a)
      exact mul_nonneg (tau_pos m).le (mul_nonneg (by positivity) (sub_nonneg.mpr hlt.le))
  rw [hrange_eq, volume_retainedR_inter_band hd hp hm hP0 ω le_rfl]
  simp only [lt_self_iff_false, ↓reduceIte]
  rw [← ENNReal.ofReal_add]
  · apply ENNReal.ofReal_le_ofReal
    have hbm : bandPt p m = tau m * ((2 : ℝ) ^ m * bandPt p m) := by
      unfold tau; rw [← zpow_natCast (2 : ℝ) m, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp
    rw [hbm, ← mul_add, mul_comm p (tau m)]
    exact mul_le_mul_of_nonneg_left hsum_real (tau_pos m).le
  · apply mul_nonneg (tau_pos m).le
    apply Finset.sum_nonneg; intro a _
    have hlt := bandPt_strictAnti' hp (Nat.lt_succ_self a)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hlt.le)
  · exact (bandPt_pos' p m).le

/-- Deterministic collar bound `|Ω_m \ R_m| ≤ τ^q`. -/
private lemma volume_omega_diff_retainedR_le {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (_hp : 1 < p) {m : ℕ} (_hm : 1 ≤ m) (R : StageRealization d p m) :
    volume (R.Omega \ R.Rset) ≤ ENNReal.ofReal (tau m ^ conjExp p) := by
  rcases hd with rfl | rfl
  · unfold StageRealization.Omega StageRealization.Rset envelopeOmega
    simp
  · have hsub : R.Omega \ R.Rset ⊆
        ⋃ j : Fin 2, ⋃ r ∈ Finset.range (2 ^ rhoExp p m R.P0 m + 1),
          {z ∈ unitCube 2 | |z j - (r : ℝ) * meshRho p m R.P0 m| < R.zeta} := by
      intro z ⟨hzΩ, hzR⟩
      unfold StageRealization.Omega envelopeOmega at hzΩ
      simp only [↓reduceDIte, Set.mem_union, Set.mem_sep_iff] at hzΩ
      rcases hzΩ with hR | ⟨hzQ, y, hyΓ, hzy⟩
      · exact absurd hR hzR
      · -- Every y ∈ planarSkeleton lies on a depth-m grid line with integer r ∈ [0, 2^(rhoExp m)]
        have hy_grid : ∃ j : Fin 2, ∃ r : ℤ, y j = (r : ℝ) * meshRho p m R.P0 m := by
          rcases hyΓ.2 with ⟨j, r, hjr⟩ | ⟨k, _, hkm, ⟨j, r, hjr⟩, _⟩
          · obtain ⟨r', hr'⟩ := meshRho_divides p m R.P0 (Nat.zero_le m) r
            exact ⟨j, r', hjr.trans hr'⟩
          · obtain ⟨r', hr'⟩ := meshRho_divides p m R.P0 hkm r
            exact ⟨j, r', hjr.trans hr'⟩
        rcases hy_grid with ⟨j, r, hjr⟩
        have hρ_pos := meshRho_pos' p m R.P0 m
        have hy01 := hyΓ.1 j
        have hr_nn : 0 ≤ r := by
          have : (0 : ℝ) ≤ (r : ℝ) * meshRho p m R.P0 m := by rw [← hjr]; exact hy01.1
          have : (0 : ℝ) ≤ (r : ℝ) := nonneg_of_mul_nonneg_left this hρ_pos
          exact_mod_cast this
        have hr_le : r ≤ (2 ^ rhoExp p m R.P0 m : ℕ) := by
          have h1 : (r : ℝ) * meshRho p m R.P0 m ≤ ((2 ^ rhoExp p m R.P0 m : ℕ) : ℝ) * meshRho p m R.P0 m := by
            rw [← hjr, two_pow_mul_meshRho' p m R.P0 m]; exact hy01.2
          have h2 : (r : ℝ) ≤ ((2 ^ rhoExp p m R.P0 m : ℕ) : ℝ) := le_of_mul_le_mul_right h1 hρ_pos
          exact_mod_cast h2
        refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨r.toNat, Finset.mem_range.mpr (by omega), hzQ, ?_⟩⟩
        have hdist : |z j - y j| < R.zeta := by
          have := dist_le_pi_dist z y j
          rw [Real.dist_eq] at this
          exact lt_of_le_of_lt this hzy
        have hr_cast : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by
          have : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
          exact_mod_cast this
        rw [hr_cast, ← hjr]; exact hdist
    have hstrip_vol : ∀ (j : Fin 2) (r : ℕ),
        volume {z ∈ unitCube 2 | |z j - (r : ℝ) * meshRho p m R.P0 m| < R.zeta} ≤
          ENNReal.ofReal (2 * R.zeta) := by
      intro j r
      have hsub_pi : {z ∈ unitCube 2 | |z j - (r : ℝ) * meshRho p m R.P0 m| < R.zeta} ⊆
          Set.pi Set.univ (fun i : Fin 2 =>
            if i = j then Set.Ioo ((r : ℝ) * meshRho p m R.P0 m - R.zeta)
                                  ((r : ℝ) * meshRho p m R.P0 m + R.zeta)
            else Set.Ioo (0 : ℝ) 1) := by
        intro z ⟨hzQ, hlt⟩ i _
        dsimp only
        split_ifs with hi
        · subst hi; rw [abs_lt] at hlt; exact ⟨by linarith, by linarith⟩
        · exact hzQ i (Set.mem_univ i)
      calc volume _ ≤ volume (Set.pi Set.univ (fun i : Fin 2 =>
              if i = j then Set.Ioo ((r : ℝ) * meshRho p m R.P0 m - R.zeta)
                                    ((r : ℝ) * meshRho p m R.P0 m + R.zeta)
              else Set.Ioo (0 : ℝ) 1)) := measure_mono hsub_pi
        _ = ENNReal.ofReal (2 * R.zeta) := by
            rw [volume_pi_univ, Finset.prod_eq_single j]
            · simp only [↓reduceIte, Real.volume_Ioo]; congr 1; ring
            · intro i _ hi; simp [hi, Real.volume_Ioo]
            · intro h; exact absurd (Finset.mem_univ j) h
    calc volume (R.Omega \ R.Rset)
        ≤ volume (⋃ j : Fin 2, ⋃ r ∈ Finset.range (2 ^ rhoExp p m R.P0 m + 1),
            {z ∈ unitCube 2 | |z j - (r : ℝ) * meshRho p m R.P0 m| < R.zeta}) := measure_mono hsub
      _ ≤ ∑ j : Fin 2, volume (⋃ r ∈ Finset.range (2 ^ rhoExp p m R.P0 m + 1),
            {z ∈ unitCube 2 | |z j - (r : ℝ) * meshRho p m R.P0 m| < R.zeta}) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin 2, ∑ r ∈ Finset.range (2 ^ rhoExp p m R.P0 m + 1), ENNReal.ofReal (2 * R.zeta) :=
          Finset.sum_le_sum fun j _ => le_trans (measure_biUnion_finset_le _ _)
            (Finset.sum_le_sum fun r _ => hstrip_vol j r)
      _ = ENNReal.ofReal (4 * R.zeta * (1 + ((2 ^ rhoExp p m R.P0 m : ℕ) : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; ring
      _ ≤ ENNReal.ofReal (tau m ^ conjExp p) := by
          apply ENNReal.ofReal_le_ofReal
          have hζ := le_trans R.hzeta_le (min_le_right _ _)
          have hρ := meshRho_pos' p m R.P0 m
          have hM := two_pow_mul_meshRho' p m R.P0 m
          have hM_ge1 : (1 : ℝ) ≤ ((2 ^ rhoExp p m R.P0 m : ℕ) : ℝ) := by
            have : 1 ≤ 2 ^ rhoExp p m R.P0 m := Nat.one_le_pow _ _ (by norm_num)
            exact_mod_cast this
          have h1 : 4 * R.zeta * (1 + ((2 ^ rhoExp p m R.P0 m : ℕ) : ℝ)) ≤
              8 * R.zeta * ((2 ^ rhoExp p m R.P0 m : ℕ) : ℝ) := by nlinarith [R.hzeta_pos]
          have h2 : 8 * R.zeta * ((2 ^ rhoExp p m R.P0 m : ℕ) : ℝ) ≤
              tau m ^ conjExp p * (meshRho p m R.P0 m * ((2 ^ rhoExp p m R.P0 m : ℕ) : ℝ)) := by
            have hmul : 8 * R.zeta ≤ tau m ^ conjExp p * meshRho p m R.P0 m := by linarith
            calc 8 * R.zeta * ((2 ^ rhoExp p m R.P0 m : ℕ) : ℝ)
                ≤ (tau m ^ conjExp p * meshRho p m R.P0 m) * ((2 ^ rhoExp p m R.P0 m : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right hmul (by positivity)
              _ = tau m ^ conjExp p * (meshRho p m R.P0 m * ((2 ^ rhoExp p m R.P0 m : ℕ) : ℝ)) := by ring
          rw [mul_comm (meshRho p m R.P0 m), hM, mul_one] at h2
          linarith

/-- Volume upper bound `|G_m| ≤ (p + 1) τ` for any `G_m ⊆ Ω_m`. -/
private lemma volume_G_le {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) (R : StageRealization d p m)
    {Gm : Set (Euc d)} (hG_sub : Gm ⊆ R.Omega) :
    volume Gm ≤ ENNReal.ofReal ((p + 1) * tau m) := by
  have hτ_le1 : tau m ≤ 1 := le_trans (tau_le_half hm) (by norm_num)
  have hτq_le : tau m ^ conjExp p ≤ tau m := by
    calc tau m ^ conjExp p ≤ tau m ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (tau_pos m) hτ_le1 (conjExp_gt_one hp).le
      _ = tau m := Real.rpow_one _
  calc volume Gm ≤ volume R.Omega := measure_mono hG_sub
    _ ≤ volume (R.Rset ∪ (R.Omega \ R.Rset)) := measure_mono (fun x hx => by
        by_cases hR : x ∈ R.Rset
        · exact Or.inl hR
        · exact Or.inr ⟨hx, hR⟩)
    _ ≤ volume R.Rset + volume (R.Omega \ R.Rset) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (p * tau m) + ENNReal.ofReal (tau m ^ conjExp p) :=
        add_le_add (volume_retainedR_le hd hp hm R.hP0 R.ω) (volume_omega_diff_retainedR_le hd hp hm R)
    _ = ENNReal.ofReal (p * tau m + tau m ^ conjExp p) :=
        (ENNReal.ofReal_add (mul_nonneg (by linarith) (tau_pos m).le)
          (Real.rpow_nonneg (tau_pos m).le _)).symm
    _ ≤ ENNReal.ofReal ((p + 1) * tau m) := ENNReal.ofReal_le_ofReal (by linarith)

/-- `G_m` retains at least half of `R_m`'s volume in every band `a ≤ m`. -/
private lemma volume_G_inter_band_ge {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) (R : StageRealization d p m)
    {Gm : Set (Euc d)} (hG_loss : volume (R.Omega \ Gm) < ENNReal.ofReal (tau m ^ conjExp p / 16))
    {a : ℕ} (ha : a ≤ m) :
    ENNReal.ofReal (if a < m then (1 / 2 : ℝ) * tau m * (2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1))
                    else (1 / 2 : ℝ) * bandPt p m) ≤
      volume (Gm ∩ bandSet d p m a) := by
  have hR_sub_Ω : R.Rset ⊆ R.Omega := by
    unfold StageRealization.Rset StageRealization.Omega envelopeOmega
    split_ifs with h2
    · subst h2; exact Set.subset_union_left
    · exact subset_rfl
  have hsplit : R.Rset ∩ bandSet d p m a ⊆ (Gm ∩ bandSet d p m a) ∪ (R.Omega \ Gm) := by
    intro x ⟨hxR, hxb⟩
    by_cases hxG : x ∈ Gm
    · exact Or.inl ⟨hxG, hxb⟩
    · exact Or.inr ⟨hR_sub_Ω hxR, hxG⟩
  have hvol_R := volume_retainedR_inter_band hd hp hm R.hP0 R.ω ha
  have hle : volume (R.Rset ∩ bandSet d p m a) ≤ volume (Gm ∩ bandSet d p m a) + volume (R.Omega \ Gm) :=
    le_trans (measure_mono hsplit) (measure_union_le _ _)
  have hq := conjExp_gt_one hp
  -- Show tau^q / 16 ≤ half of R_m ∩ band a volume
  have hhalf_ge : tau m ^ conjExp p / 16 ≤
      (if a < m then (1 / 2 : ℝ) * tau m * (2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1))
       else (1 / 2 : ℝ) * bandPt p m) := by
    by_cases ham : a < m
    · simp only [ham, ↓reduceIte]
      have hratio := (bandPt_ratio_bounds hp a).1
      have hta_lo := (bandPt_rpow_bounds hp a).1
      have h2a_ta : (1 / 2 : ℝ) * tau m ^ (conjExp p - 1) ≤ (2 : ℝ) ^ a * bandPt p a := by
        have h1 : (2 : ℝ) ^ a * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(a : ℝ) * conjExp p)) =
            (1 / 2 : ℝ) * (2 : ℝ) ^ (-(a : ℝ) * (conjExp p - 1)) := by
          rw [← Real.rpow_natCast (2 : ℝ) a]
          have : (2 : ℝ) ^ (a : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(a : ℝ) * conjExp p)) =
              (1 / 2 : ℝ) * ((2 : ℝ) ^ (a : ℝ) * (2 : ℝ) ^ (-(a : ℝ) * conjExp p)) := by ring
          rw [this, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2; ring
        have h2 : tau m ^ (conjExp p - 1) = (2 : ℝ) ^ (-(m : ℝ) * (conjExp p - 1)) := by
          unfold tau
          rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; push_cast; ring
        have h3 : (2 : ℝ) ^ (-(m : ℝ) * (conjExp p - 1)) ≤ (2 : ℝ) ^ (-(a : ℝ) * (conjExp p - 1)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          have hamr : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ha
          nlinarith
        have h4 : (2 : ℝ) ^ a * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(a : ℝ) * conjExp p)) ≤ (2 : ℝ) ^ a * bandPt p a :=
          mul_le_mul_of_nonneg_left hta_lo.le (by positivity)
        linarith
      have htau_prod : tau m * tau m ^ (conjExp p - 1) = tau m ^ conjExp p := by
        rw [← Real.rpow_one_add' (tau_pos m).le (by linarith : (1 : ℝ) + (conjExp p - 1) ≠ 0)]
        congr 1; ring
      have hdiff : bandPt p a / 2 ≤ bandPt p a - bandPt p (a + 1) := by linarith
      have hprod : (1 / 4 : ℝ) * tau m ^ conjExp p ≤
          tau m * (2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1)) := by
        calc (1 / 4 : ℝ) * tau m ^ conjExp p
            = tau m * ((1 / 2 : ℝ) * tau m ^ (conjExp p - 1)) * (1 / 2) := by rw [← htau_prod]; ring
          _ ≤ tau m * ((2 : ℝ) ^ a * bandPt p a) * (1 / 2) := by
              nlinarith [tau_pos m]
          _ = tau m * (2 : ℝ) ^ a * (bandPt p a / 2) := by ring
          _ ≤ tau m * (2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1)) := by
              have hnn : 0 ≤ tau m * (2 : ℝ) ^ a := mul_nonneg (tau_pos m).le (by positivity)
              exact mul_le_mul_of_nonneg_left hdiff hnn
      have hτq_pos : 0 < tau m ^ conjExp p := Real.rpow_pos_of_pos (tau_pos m) _
      linarith
    · simp only [ham, ↓reduceIte]
      have htm := (bandPt_m_bounds hp m).1
      have hτq_pos : 0 < tau m ^ conjExp p := Real.rpow_pos_of_pos (tau_pos m) _
      linarith
  set halfR := if a < m then (1 / 2 : ℝ) * tau m * (2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1))
               else (1 / 2 : ℝ) * bandPt p m
  have hR_eq_2half : volume (R.Rset ∩ bandSet d p m a) = ENNReal.ofReal halfR + ENNReal.ofReal halfR := by
    change volume (retainedR d p m R.P0 R.ω ∩ bandSet d p m a) = _
    rw [hvol_R, ← ENNReal.ofReal_add]
    · congr 1; dsimp only [halfR]; split_ifs <;> ring
    · dsimp only [halfR]; split_ifs
      · have hlt := bandPt_strictAnti' hp (Nat.lt_succ_self a)
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (tau_pos m).le) (by positivity))
          (sub_nonneg.mpr hlt.le)
      · exact mul_nonneg (by norm_num) (bandPt_pos' p m).le
    · dsimp only [halfR]; split_ifs
      · have hlt := bandPt_strictAnti' hp (Nat.lt_succ_self a)
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (tau_pos m).le) (by positivity))
          (sub_nonneg.mpr hlt.le)
      · exact mul_nonneg (by norm_num) (bandPt_pos' p m).le
  have hloss_le : volume (R.Omega \ Gm) ≤ ENNReal.ofReal halfR :=
    le_trans hG_loss.le (ENNReal.ofReal_le_ofReal hhalf_ge)
  have hfin : ENNReal.ofReal halfR ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsum_le : ENNReal.ofReal halfR + ENNReal.ofReal halfR ≤
      volume (Gm ∩ bandSet d p m a) + ENNReal.ofReal halfR := by
    rw [← hR_eq_2half]
    exact le_trans hle (add_le_add_right hloss_le _)
  exact (ENNReal.add_le_add_iff_right hfin).mp hsum_le

/-! ### Part 3: Observation Regions, Anchor Copies, and Proposition 9.1 -/

/-- Observation region `O ⊆ Q`: `(1/4, 3/8)` for `d = 1`, `(1/8, 1/4) × (3/8, 1/2)` for `d = 2`. -/
private def obsRegion (d : ℕ) [NeZero d] : Set (Euc d) :=
  if d = 1 then
    {z : Euc d | (1 / 4 : ℝ) < z 0 ∧ z 0 < 3 / 8}
  else
    {z : Euc d | (1 / 8 : ℝ) < z 0 ∧ z 0 < 1 / 4 ∧
      ∀ j : Fin d, j.1 ≠ 0 → (3 / 8 : ℝ) < z j ∧ z j < 1 / 2}

private lemma obsRegion_subset_unitCube {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) :
    obsRegion d ⊆ unitCube d := by
  intro z hz j _
  rcases hd with rfl | rfl
  · unfold obsRegion at hz; simp only [↓reduceIte, Set.mem_ofPred_eq] at hz
    fin_cases j
    change (0 : ℝ) < z 0 ∧ z 0 < 1
    exact ⟨by linarith, by linarith⟩
  · unfold obsRegion at hz; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Set.mem_ofPred_eq] at hz
    fin_cases j
    · change (0 : ℝ) < z 0 ∧ z 0 < 1
      exact ⟨by linarith, by linarith⟩
    · change (0 : ℝ) < z 1 ∧ z 1 < 1
      have h1 := hz.2.2 1 (by norm_num)
      exact ⟨by linarith, by linarith⟩

private lemma volume_obsRegion {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) :
    volume (obsRegion d) = ENNReal.ofReal (if d = 1 then 1 / 8 else 1 / 64) := by
  rcases hd with rfl | rfl
  · have heq : obsRegion 1 = Set.pi Set.univ (fun _ : Fin 1 => Set.Ioo (1 / 4 : ℝ) (3 / 8)) := by
      ext z; unfold obsRegion; simp
    rw [heq, volume_pi_univ]
    simp only [Fin.prod_univ_one, Real.volume_Ioo, ↓reduceIte]
    congr 1; norm_num
  · have heq : obsRegion 2 = Set.pi Set.univ (fun j : Fin 2 =>
        if j = 0 then Set.Ioo (1 / 8 : ℝ) (1 / 4) else Set.Ioo (3 / 8 : ℝ) (1 / 2)) := by
      ext z; unfold obsRegion
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · rintro ⟨h1, h2, h3⟩ j; fin_cases j
        · exact ⟨h1, h2⟩
        · exact h3 1 (by norm_num)
      · intro h
        have h0 := h 0; simp only [↓reduceIte, Set.mem_Ioo] at h0
        have h1 := h 1; simp only [Fin.reduceEq, ↓reduceIte, Set.mem_Ioo] at h1
        refine ⟨h0.1, h0.2, fun j hj => ?_⟩
        fin_cases j
        · exact absurd rfl hj
        · exact h1
    rw [heq, volume_pi_univ]
    simp only [Fin.prod_univ_two, ↓reduceIte, Fin.reduceEq, Real.volume_Ioo,
      show (2 : ℕ) ≠ 1 by decide]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num

/-- Anchor point in `G_m`: in `(1/2, 3/4)` for `d = 1`, and with `x_0 > 3/4` for `d = 2`. -/
private lemma exists_anchor_point {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) (R : StageRealization d p m)
    {Gm : Set (Euc d)} (hG_sub : Gm ⊆ R.Omega)
    (hG_loss : volume (R.Omega \ Gm) < ENNReal.ofReal (tau m ^ conjExp p / 16)) :
    ∃ a ∈ Gm,
      a ∈ unitCube d ∧
      (if d = 1 then (1 / 2 : ℝ) < a 0 ∧ a 0 < 3 / 4 else (3 / 4 : ℝ) < a 0 ∧ a 0 < 1) := by
  have hR_sub_Ω : R.Rset ⊆ R.Omega := by
    unfold StageRealization.Rset StageRealization.Omega envelopeOmega
    split_ifs with h2
    · subst h2; exact Set.subset_union_left
    · exact subset_rfl
  have hΩ_sub_Q : R.Omega ⊆ unitCube d := by
    rcases hd with rfl | rfl
    · unfold StageRealization.Omega envelopeOmega; simp [retainedR_subset_unitCube]
    · exact (envelopeOmega_d2_regular p hp m hm R).1
  have hq := conjExp_gt_one hp
  have hτq_le : tau m ^ conjExp p ≤ tau m := by
    calc tau m ^ conjExp p ≤ tau m ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (tau_pos m) (le_trans (tau_le_half hm) (by norm_num)) hq.le
      _ = tau m := Real.rpow_one _
  have hloss_lt : volume (R.Omega \ Gm) < ENNReal.ofReal (tau m / 4) :=
    lt_of_lt_of_le hG_loss (ENNReal.ofReal_le_ofReal (by linarith [tau_pos m]))
  have hquarters := volume_retainedR_inter_quarters hd hp hm R.hP0 R.ω
  set S : Set (Euc d) :=
    if d = 1 then {x ∈ unitCube d | (1 / 2 : ℝ) < x 0 ∧ x 0 < 3 / 4}
    else {x ∈ unitCube d | (3 / 4 : ℝ) < x 0 ∧ x 0 < 1}
  have hvol_RS : volume (R.Rset ∩ S) = ENNReal.ofReal (tau m / 4) := by
    dsimp only [S]
    change volume (retainedR d p m R.P0 R.ω ∩ _) = _
    rcases hd with rfl | rfl
    · simpa using hquarters.1
    · simpa using hquarters.2
  have hpos : 0 < volume (Gm ∩ S) := by
    by_contra hzero
    have hz : volume (Gm ∩ S) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hzero)
    have hsplit : R.Rset ∩ S ⊆ (Gm ∩ S) ∪ (R.Omega \ Gm) := by
      intro x ⟨hxR, hxS⟩
      by_cases hxG : x ∈ Gm
      · exact Or.inl ⟨hxG, hxS⟩
      · exact Or.inr ⟨hR_sub_Ω hxR, hxG⟩
    have hle : ENNReal.ofReal (tau m / 4) ≤ volume (R.Omega \ Gm) := by
      rw [← hvol_RS]
      calc volume (R.Rset ∩ S) ≤ volume ((Gm ∩ S) ∪ (R.Omega \ Gm)) := measure_mono hsplit
        _ ≤ volume (Gm ∩ S) + volume (R.Omega \ Gm) := measure_union_le _ _
        _ = volume (R.Omega \ Gm) := by rw [hz, zero_add]
    exact not_lt_of_ge hle hloss_lt
  have hne : (Gm ∩ S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  rcases hne with ⟨a, haG, haS⟩
  refine ⟨a, haG, hΩ_sub_Q (hG_sub haG), ?_⟩
  dsimp only [S] at haS
  split_ifs at haS ⊢
  · exact haS.2
  · exact haS.2

/-- Prefix-preserving anchor homothety `T_{m, z}` mapping anchor `a` to `z ∈ obsRegion d`. -/
private def anchorHom {d : ℕ} [NeZero d] (a z : Euc d) (ha0 : 0 < a 0) (hz0 : 0 < z 0) :
    Homothety d where
  b := fun j => if j = 0 then 0 else z j - (z 0 / a 0) * a j
  L := z 0 / a 0
  hL := div_pos hz0 ha0

private lemma anchorHom_props {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {a z : Euc d} (haQ : a ∈ unitCube d)
    (ha_pos : if d = 1 then (1 / 2 : ℝ) < a 0 ∧ a 0 < 3 / 4 else (3 / 4 : ℝ) < a 0 ∧ a 0 < 1)
    (hz : z ∈ obsRegion d) :
    let ha0 : 0 < a 0 := (haQ 0 (Set.mem_univ 0)).1
    let hz0 : 0 < z 0 := (obsRegion_subset_unitCube hd hz 0 (Set.mem_univ 0)).1
    let T := anchorHom a z ha0 hz0
    T.L < 1 ∧
    T.apply a = z ∧
    T.apply '' unitCube d ⊆ unitCube d ∧
    (∀ w ∈ unitCube d, T.apply w 0 = T.L * w 0 ∧ T.apply w 0 < w 0) := by
  intro ha0 hz0 T
  have hTL_lt1 : T.L < 1 := by
    dsimp only [T, anchorHom]
    rw [div_lt_one ha0]
    rcases hd with rfl | rfl
    · unfold obsRegion at hz; simp only [↓reduceIte, Set.mem_ofPred_eq] at hz
      simp only [↓reduceIte] at ha_pos; linarith
    · unfold obsRegion at hz; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Set.mem_ofPred_eq] at hz
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at ha_pos; linarith
  have happly_a : T.apply a = z := by
    ext j; unfold T anchorHom Homothety.apply; dsimp only
    split_ifs with hj
    · subst hj; rw [zero_add, div_mul_cancel₀ _ ha0.ne']
    · ring
  have hQ_sub : T.apply '' unitCube d ⊆ unitCube d := by
    rintro _ ⟨w, hwQ, rfl⟩ j _
    have hs_lt1 : z 0 / a 0 < 1 := hTL_lt1
    rcases hd with rfl | rfl
    · fin_cases j
      change (0 : ℝ) < T.apply w 0 ∧ T.apply w 0 < 1
      have hw0 : 0 < w 0 ∧ w 0 < 1 := hwQ 0 (Set.mem_univ 0)
      have h0 : T.apply w 0 = (z 0 / a 0) * w 0 := by unfold T anchorHom Homothety.apply; simp
      rw [h0]
      exact ⟨mul_pos (div_pos hz0 ha0) hw0.1, by nlinarith [hs_lt1, hw0.1, hw0.2]⟩
    · fin_cases j
      · change (0 : ℝ) < T.apply w 0 ∧ T.apply w 0 < 1
        have hw0 : 0 < w 0 ∧ w 0 < 1 := hwQ 0 (Set.mem_univ 0)
        have h0 : T.apply w 0 = (z 0 / a 0) * w 0 := by unfold T anchorHom Homothety.apply; simp
        rw [h0]
        exact ⟨mul_pos (div_pos hz0 ha0) hw0.1, by nlinarith [hs_lt1, hw0.1, hw0.2]⟩
      · change (0 : ℝ) < T.apply w 1 ∧ T.apply w 1 < 1
        have h1 : T.apply w 1 = z 1 - z 0 / a 0 * a 1 + z 0 / a 0 * w 1 := by
          unfold T anchorHom Homothety.apply; simp
        rw [h1]
        unfold obsRegion at hz
        simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Set.mem_ofPred_eq] at hz ha_pos
        have hz1 := hz.2.2 1 (by norm_num)
        have hw1 : 0 < w 1 ∧ w 1 < 1 := hwQ 1 (Set.mem_univ 1)
        have ha1 : 0 < a 1 ∧ a 1 < 1 := haQ 1 (Set.mem_univ 1)
        have hs_lt : z 0 / a 0 < 1 / 3 := by
          rw [div_lt_iff₀ ha0]; linarith [hz.2.1, ha_pos.1]
        have hs_pos : 0 < z 0 / a 0 := div_pos hz0 ha0
        have hEq : z 1 - z 0 / a 0 * a 1 + z 0 / a 0 * w 1 = z 1 + (z 0 / a 0) * (w 1 - a 1) := by ring
        rw [hEq]
        exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨hTL_lt1, happly_a, hQ_sub, fun w hwQ => ?_⟩
  have h0 : T.apply w 0 = T.L * w 0 := by unfold T anchorHom Homothety.apply; simp
  exact ⟨h0, by rw [h0]; nlinarith [(hwQ 0 (Set.mem_univ 0)).1, hTL_lt1]⟩

/-- Monotonicity of `halo d B` on `(1, ∞)`. -/
private lemma halo_mono_on_Ioi {d : ℕ} (B : Set (Set (Euc d))) {u₁ u₂ : ℝ}
    (hu₁ : 1 < u₁) (h12 : u₁ ≤ u₂) :
    halo d B u₁ ≤ halo d B u₂ := by
  have hu₂ : 1 < u₂ := lt_of_lt_of_le hu₁ h12
  unfold halo
  simp only [hu₁, hu₂, ↓reduceIte]
  refine iSup_mono fun E => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ => ?_
  apply ENNReal.div_le_div_right
  apply measure_mono
  intro z hz
  have hinv : 1 / u₂ ≤ 1 / u₁ := one_div_le_one_div_of_le (by linarith) h12
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hinv) hz

/-- For any basis `homothecyBasis d G` where `G 1 ⊆ unitCube d` is open and nonempty,
`1 ≤ halo d (homothecyBasis d G) u` for every `1 < u`. -/
private lemma one_le_halo_of_open_nonempty {d : ℕ} {G : ℕ → Set (Euc d)}
    (hG1_open : IsOpen (G 1)) (hG1_sub : G 1 ⊆ unitCube d) (hG1_ne : (G 1).Nonempty)
    {u : ℝ} (hu : 1 < u) :
    (1 : ℝ≥0∞) ≤ halo d (homothecyBasis d G) u := by
  unfold halo
  simp only [hu, ↓reduceIte]
  have hQ_meas : MeasurableSet (unitCube d) :=
    (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).measurableSet
  have hQ_vol : volume (unitCube d) = 1 := volume_unitCube d
  refine le_trans ?_ (le_iSup_of_le (unitCube d) (le_iSup_of_le hQ_meas
    (le_iSup_of_le (by rw [hQ_vol]; exact zero_lt_one)
    (le_iSup_of_le (by rw [hQ_vol]; exact ENNReal.one_lt_top) le_rfl))))
  rw [hQ_vol, div_one]
  -- Every z ∈ unitCube d admits a small copy T '' G 1 ⊆ unitCube d containing z
  have hsub : unitCube d ⊆
      {z | ENNReal.ofReal (1 / u) < maxOp d (homothecyBasis d G) ((unitCube d).indicator 1) z} := by
    intro z hzQ
    rcases hG1_ne with ⟨a, haG1⟩
    have haQ : a ∈ unitCube d := hG1_sub haG1
    have hQ_open : IsOpen (unitCube d) := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hQ_open z hzQ
    let T : Homothety d :=
      { b := fun j => z j - (ε / 2) * a j
        L := ε / 2
        hL := half_pos hε_pos }
    have hR_mem : T.apply '' G 1 ∈ homothecyBasis d G := ⟨1, T, le_rfl, rfl⟩
    have hz_in_R : z ∈ T.apply '' G 1 := ⟨a, haG1, by ext j; unfold T Homothety.apply; dsimp only; ring⟩
    have hR_sub_Q : T.apply '' G 1 ⊆ unitCube d := by
      rintro _ ⟨w, hwG1, rfl⟩
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
      intro j
      rw [Real.dist_eq]
      have hEq : T.apply w j - z j = (ε / 2) * (w j - a j) := by unfold T Homothety.apply; dsimp only; ring
      rw [hEq, abs_mul, abs_of_pos (half_pos hε_pos)]
      have hwj : 0 < w j ∧ w j < 1 := hG1_sub hwG1 j (Set.mem_univ j)
      have haj : 0 < a j ∧ a j < 1 := haQ j (Set.mem_univ j)
      have habs : |w j - a j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      nlinarith
    have hvol_G1_pos : 0 < volume (G 1) := hG1_open.measure_pos volume ⟨a, haG1⟩
    have hvol_G1_lt : volume (G 1) < ⊤ :=
      lt_of_le_of_lt (measure_mono hG1_sub) (by rw [hQ_vol]; exact ENNReal.one_lt_top)
    have hvol_R_pos : 0 < volume (T.apply '' G 1) := by
      rw [volume_homothety_image]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos T.hL d)).ne' hvol_G1_pos.ne'
    have hvol_R_lt : volume (T.apply '' G 1) < ⊤ :=
      lt_of_le_of_lt (measure_mono hR_sub_Q) (by rw [hQ_vol]; exact ENNReal.one_lt_top)
    have hlavg_eq : lavg d (T.apply '' G 1)
        (fun x => ENNReal.ofReal |((unitCube d).indicator (fun _ => (1 : ℝ))) x|) = 1 := by
      unfold lavg
      have hint : ∫⁻ x in T.apply '' G 1, ENNReal.ofReal |((unitCube d).indicator (fun _ => (1 : ℝ))) x| =
          volume (T.apply '' G 1) := by
        have hcongr : Set.EqOn
            (fun x => ENNReal.ofReal |((unitCube d).indicator (fun _ => (1 : ℝ))) x|)
            (fun _ => (1 : ℝ≥0∞)) (T.apply '' G 1) := by
          intro x hx; simp [Set.indicator_of_mem (hR_sub_Q hx)]
        rw [setLIntegral_congr_fun (homothety_apply_isOpen T hG1_open).measurableSet hcongr,
          setLIntegral_const, one_mul]
      rw [hint, ENNReal.div_self hvol_R_pos.ne' hvol_R_lt.ne]
    have h1u_lt : ENNReal.ofReal (1 / u) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by rw [div_lt_one (by linarith)]; exact hu)
    refine lt_of_lt_of_le h1u_lt ?_
    rw [← hlavg_eq]
    exact le_iSup_of_le (T.apply '' G 1) (le_iSup_of_le hR_mem (le_iSup_of_le hz_in_R le_rfl))
  rw [← hQ_vol]
  exact measure_mono hsub

/-- **Proposition 9.1 (Lower halo bound, proved).** -/
theorem prop_9_1_lower_halo_proved
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (G : ℕ → Set (Euc d))
    (hG_open : ∀ m, 1 ≤ m → IsOpen (G m))
    (hG_sub : ∀ m (hm : 1 ≤ m), G m ⊆ (seq m hm).Omega)
    (hG_loss : ∀ m (hm : 1 ≤ m),
      volume ((seq m hm).Omega \ G m) < ENNReal.ofReal (tau m ^ conjExp p / 16)) :
    ∃ c_p : ℝ, 0 < c_p ∧
      ∀ u : ℝ, 1 ≤ u → ENNReal.ofReal (c_p * u ^ p) ≤ halo d (homothecyBasis d G) u := by
  set B := homothecyBasis d G
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hid := conjExp_identities hp
  -- Define test thresholds u_m = 4 * (p + 1) * tau m / bandPt p m
  let uSeq : ℕ → ℝ := fun m => 4 * (p + 1) * tau m / bandPt p m
  have huSeq_gt1 : ∀ m, 1 ≤ m → 1 < uSeq m := by
    intro m hm
    dsimp only [uSeq]
    rw [one_lt_div (bandPt_pos' p m)]
    have htm_le : bandPt p m ≤ tau m ^ conjExp p := (bandPt_m_bounds hp m).2
    have hτq_le : tau m ^ conjExp p ≤ tau m := by
      calc tau m ^ conjExp p ≤ tau m ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (tau_pos m) (le_trans (tau_le_half hm) (by norm_num)) hq.le
        _ = tau m := Real.rpow_one _
    nlinarith [tau_pos m]
  -- Lower bound at uSeq m for every m ≥ 1
  set c₀ : ℝ := (1 / 64 : ℝ) * (8 * (p + 1)) ^ (-p)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hhalo_at_um : ∀ m, 1 ≤ m →
      ENNReal.ofReal (c₀ * (uSeq m) ^ p) ≤ halo d B (uSeq m) := by
    intro m hm
    have hu_gt1 := huSeq_gt1 m hm
    unfold halo; simp only [hu_gt1, ↓reduceIte]
    set Em := bandSet d p m m
    have hEm_open : IsOpen Em := by
      have hQ_open : IsOpen (unitCube d) := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
      have hI_open : IsOpen (bandInterval p m m) := by unfold bandInterval; simp [isOpen_Ioo]
      exact hQ_open.inter (hI_open.preimage (continuous_apply 0))
    have hEm_vol : volume Em = ENNReal.ofReal (bandPt p m) := by
      rw [volume_bandSet p m m hp]; simp
    have hEm_pos : 0 < volume Em := by rw [hEm_vol]; exact ENNReal.ofReal_pos.mpr (bandPt_pos' p m)
    have hEm_lt : volume Em < ⊤ := by rw [hEm_vol]; exact ENNReal.ofReal_lt_top
    -- Pick anchor point a_m ∈ G m
    obtain ⟨am, hamG, hamQ, ham_pos⟩ :=
      exists_anchor_point hd hp hm (seq m hm) (hG_sub m hm) (hG_loss m hm)
    -- Show obsRegion d ⊆ {z | ofReal (1 / uSeq m) < maxOp d B (Em.indicator 1) z}
    have hobs_sub : obsRegion d ⊆
        {z | ENNReal.ofReal (1 / uSeq m) < maxOp d B (Em.indicator (fun _ => (1 : ℝ))) z} := by
      intro z hzO
      have ha0 : 0 < am 0 := (hamQ 0 (Set.mem_univ 0)).1
      have hz0 : 0 < z 0 := (obsRegion_subset_unitCube hd hzO 0 (Set.mem_univ 0)).1
      set T := anchorHom am z ha0 hz0
      obtain ⟨hTL_lt1, hTa, hTQ, hTx0⟩ := anchorHom_props hd hamQ ham_pos hzO
      have hR_mem : T.apply '' G m ∈ B := ⟨m, T, hm, rfl⟩
      have hz_mem : z ∈ T.apply '' G m := ⟨am, hamG, hTa⟩
      have hG_Em_ge : ENNReal.ofReal ((1 / 2 : ℝ) * bandPt p m) ≤ volume (G m ∩ Em) := by
        simpa [Em] using volume_G_inter_band_ge hd hp hm (seq m hm) (hG_loss m hm) (a := m) le_rfl
      have hG_vol_le : volume (G m) ≤ ENNReal.ofReal ((p + 1) * tau m) :=
        volume_G_le hd hp hm (seq m hm) (hG_sub m hm)
      have hG_vol_pos : 0 < volume (G m) := (hG_open m hm).measure_pos volume ⟨am, hamG⟩
      have hT_Em_sub : T.apply '' (G m ∩ Em) ⊆ (T.apply '' G m) ∩ Em := by
        rintro _ ⟨w, ⟨hwG, hwEm⟩, rfl⟩
        refine ⟨⟨w, hwG, rfl⟩, hTQ ⟨w, hwEm.1, rfl⟩, ?_⟩
        have hwEm2 : w 0 ∈ bandInterval p m m := hwEm.2
        unfold bandInterval at hwEm2 ⊢
        simp only [lt_self_iff_false, ↓reduceIte, Set.mem_Ioo] at hwEm2 ⊢
        have hw0 := hTx0 w hwEm.1
        exact ⟨by rw [hw0.1]; exact mul_pos T.hL hwEm2.1, lt_trans hw0.2 hwEm2.2⟩
      have hlavg_ge : ENNReal.ofReal (bandPt p m / (2 * (p + 1) * tau m)) ≤
          lavg d (T.apply '' G m) (fun x => ENNReal.ofReal |(Em.indicator (fun _ => (1 : ℝ))) x|) := by
        unfold lavg
        have hnum_eq : ∫⁻ x in T.apply '' G m, ENNReal.ofReal |(Em.indicator (fun _ => (1 : ℝ))) x| =
            volume ((T.apply '' G m) ∩ Em) := by
          have hfn : (fun x => ENNReal.ofReal |(Em.indicator (fun _ => (1 : ℝ))) x|) =
              Em.indicator (fun _ => (1 : ℝ≥0∞)) := by
            ext x; by_cases hx : x ∈ Em <;> simp [hx]
          rw [hfn, lintegral_indicator hEm_open.measurableSet, setLIntegral_const, one_mul,
            Measure.restrict_apply hEm_open.measurableSet, Set.inter_comm]
        rw [hnum_eq]
        have hnum_ge : ENNReal.ofReal (T.L ^ d * ((1 / 2 : ℝ) * bandPt p m)) ≤
            volume ((T.apply '' G m) ∩ Em) := by
          rw [ENNReal.ofReal_mul (pow_nonneg T.hL.le d)]
          calc ENNReal.ofReal (T.L ^ d) * ENNReal.ofReal ((1 / 2 : ℝ) * bandPt p m)
              ≤ ENNReal.ofReal (T.L ^ d) * volume (G m ∩ Em) := by gcongr
            _ = volume (T.apply '' (G m ∩ Em)) := (volume_homothety_image T _).symm
            _ ≤ volume ((T.apply '' G m) ∩ Em) := measure_mono hT_Em_sub
        have hden_le : volume (T.apply '' G m) ≤ ENNReal.ofReal (T.L ^ d * ((p + 1) * tau m)) := by
          rw [volume_homothety_image, ENNReal.ofReal_mul (pow_nonneg T.hL.le d)]
          gcongr
        have hden_pos : (0 : ℝ) < T.L ^ d * ((p + 1) * tau m) := by
          have := T.hL; have := tau_pos m; positivity
        calc ENNReal.ofReal (bandPt p m / (2 * (p + 1) * tau m))
            = ENNReal.ofReal (T.L ^ d * ((1 / 2 : ℝ) * bandPt p m)) /
                ENNReal.ofReal (T.L ^ d * ((p + 1) * tau m)) := by
              rw [← ENNReal.ofReal_div_of_pos hden_pos]
              congr 1; field_simp [(pow_pos T.hL d).ne', (tau_pos m).ne', (show p + 1 ≠ 0 by linarith)]
          _ ≤ volume ((T.apply '' G m) ∩ Em) / volume (T.apply '' G m) :=
              ENNReal.div_le_div hnum_ge hden_le
      have hstrict : ENNReal.ofReal (1 / uSeq m) <
          ENNReal.ofReal (bandPt p m / (2 * (p + 1) * tau m)) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by have := bandPt_pos' p m; have := tau_pos m; positivity)).mpr
        dsimp only [uSeq]
        have htm := bandPt_pos' p m
        have hτ := tau_pos m
        have hp1 : 0 < p + 1 := by linarith
        rw [one_div_div]
        have hEq : bandPt p m / (4 * (p + 1) * tau m) = (1 / 2) * (bandPt p m / (2 * (p + 1) * tau m)) := by
          field_simp; ring
        rw [hEq]
        have hpos : 0 < bandPt p m / (2 * (p + 1) * tau m) := by positivity
        linarith
      exact lt_of_lt_of_le (lt_of_lt_of_le hstrict hlavg_ge)
        (le_iSup_of_le (T.apply '' G m) (le_iSup_of_le hR_mem (le_iSup_of_le hz_mem le_rfl)))
    have hle_sup : volume (obsRegion d) / volume Em ≤
        ⨆ (E : Set (Euc d)) (_ : MeasurableSet E) (_ : 0 < volume E) (_ : volume E < ⊤),
          volume {z | ENNReal.ofReal (1 / uSeq m) < maxOp d B (E.indicator (fun _ => (1 : ℝ))) z} / volume E :=
      le_trans (ENNReal.div_le_div_right (measure_mono hobs_sub) _)
        (le_iSup_of_le Em (le_iSup_of_le hEm_open.measurableSet
          (le_iSup_of_le hEm_pos (le_iSup_of_le hEm_lt le_rfl))))
    refine le_trans ?_ hle_sup
    rw [volume_obsRegion hd, hEm_vol, ← ENNReal.ofReal_div_of_pos (bandPt_pos' p m)]
    apply ENNReal.ofReal_le_ofReal
    have hO_ge : (1 / 64 : ℝ) ≤ if d = 1 then 1 / 8 else 1 / 64 := by split_ifs <;> norm_num
    -- Compare c₀ * (uSeq m)^p with (1/64) / bandPt p m
    have htm_lo := (bandPt_m_bounds hp m).1
    have htm_hi := (bandPt_m_bounds hp m).2
    have htm_pos := bandPt_pos' p m
    have hτ_pos := tau_pos m
    have hum_le : uSeq m ≤ 8 * (p + 1) * tau m ^ (1 - conjExp p) := by
      dsimp only [uSeq]
      rw [div_le_iff₀ htm_pos]
      have h1 : 4 * (p + 1) * tau m = 8 * (p + 1) * tau m ^ (1 - conjExp p) * (tau m ^ conjExp p / 2) := by
        have hmul : tau m ^ (1 - conjExp p) * tau m ^ conjExp p = tau m := by
          rw [← Real.rpow_add hτ_pos]; simp
        calc 4 * (p + 1) * tau m = 4 * (p + 1) * (tau m ^ (1 - conjExp p) * tau m ^ conjExp p) := by rw [hmul]
          _ = 8 * (p + 1) * tau m ^ (1 - conjExp p) * (tau m ^ conjExp p / 2) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left htm_lo.le (by positivity)
    have hum_p_le : (uSeq m) ^ p ≤ (8 * (p + 1)) ^ p * (bandPt p m)⁻¹ := by
      have h1 : (uSeq m) ^ p ≤ (8 * (p + 1) * tau m ^ (1 - conjExp p)) ^ p :=
        Real.rpow_le_rpow (by positivity) hum_le (by linarith)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hτ_pos.le] at h1
      have hexp : (1 - conjExp p) * p = -conjExp p := by linarith [hid.2]
      rw [hexp, Real.rpow_neg hτ_pos.le] at h1
      have hinv : (tau m ^ conjExp p)⁻¹ ≤ (bandPt p m)⁻¹ :=
        inv_anti₀ htm_pos htm_hi
      exact le_trans h1 (mul_le_mul_of_nonneg_left hinv (by positivity))
    calc c₀ * (uSeq m) ^ p
        ≤ (1 / 64 : ℝ) * (8 * (p + 1)) ^ (-p) * ((8 * (p + 1)) ^ p * (bandPt p m)⁻¹) :=
          mul_le_mul_of_nonneg_left hum_p_le hc₀_pos.le
      _ = (1 / 64 : ℝ) * (((8 * (p + 1)) ^ (-p) * (8 * (p + 1)) ^ p) * (bandPt p m)⁻¹) := by ring
      _ = (1 / 64 : ℝ) / bandPt p m := by
          rw [← Real.rpow_add (by linarith : (0 : ℝ) < 8 * (p + 1)), neg_add_cancel, Real.rpow_zero,
            one_mul, ← div_eq_mul_inv]
      _ ≤ (if d = 1 then 1 / 8 else 1 / 64) / bandPt p m :=
          div_le_div_of_nonneg_right hO_ge htm_pos.le
  -- Successive ratio and growth of uSeq m
  set r_step : ℝ := (2 : ℝ) ^ (bandExp p 1)
  have hr_step_ge1 : 1 ≤ r_step := one_le_pow₀ (by norm_num)
  have huSeq_mono : ∀ m, uSeq m ≤ uSeq (m + 1) := by
    intro m
    dsimp only [uSeq]
    have hτ_succ : tau (m + 1) = tau m / 2 := by
      unfold tau; push_cast
      rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; ring
    have htm_ratio := (bandPt_ratio_bounds hp m).1
    rw [hτ_succ, div_le_div_iff₀ (bandPt_pos' p m) (bandPt_pos' p (m + 1))]
    have hnn : 0 ≤ 4 * (p + 1) * tau m := by have := tau_pos m; positivity
    nlinarith
  have huSeq_step : ∀ m, uSeq (m + 1) ≤ r_step * uSeq m := by
    intro m
    dsimp only [uSeq, r_step]
    have hτ_succ : tau (m + 1) = tau m / 2 := by
      unfold tau; push_cast
      rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; ring
    have htm_ratio := (bandPt_ratio_bounds hp m).2
    have htm_pos := bandPt_pos' p m
    have htm1_pos := bandPt_pos' p (m + 1)
    rw [hτ_succ, div_le_iff₀ htm1_pos]
    have hEq : (2 : ℝ) ^ bandExp p 1 * (4 * (p + 1) * tau m / bandPt p m) * bandPt p (m + 1) =
        (4 * (p + 1) * tau m) * ((2 : ℝ) ^ bandExp p 1 * bandPt p (m + 1) / bandPt p m) := by ring
    rw [hEq]
    have hratio_ge1 : 1 ≤ (2 : ℝ) ^ bandExp p 1 * bandPt p (m + 1) / bandPt p m :=
      (one_le_div htm_pos).mpr htm_ratio
    have hnn : 0 ≤ 4 * (p + 1) * tau m := by have := tau_pos m; positivity
    nlinarith
  have huSeq_unbdd : ∀ u : ℝ, ∃ m ≥ 1, u < uSeq m := by
    intro u
    have hbase : 1 < (2 : ℝ) ^ (conjExp p - 1) :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    obtain ⟨m, hm_lt⟩ := pow_unbounded_of_one_lt (max u 1) hbase
    refine ⟨max m 1, le_max_right _ _, ?_⟩
    have hm1 : u < ((2 : ℝ) ^ (conjExp p - 1)) ^ (max m 1) :=
      lt_of_le_of_lt (le_max_left u 1) (lt_of_lt_of_le hm_lt (pow_le_pow_right₀ hbase.le (le_max_left _ _)))
    have hpow_le : ((2 : ℝ) ^ (conjExp p - 1)) ^ (max m 1) ≤ uSeq (max m 1) := by
      dsimp only [uSeq]
      rw [le_div_iff₀ (bandPt_pos' p (max m 1))]
      have htm_hi := (bandPt_m_bounds hp (max m 1)).2
      have hpow_eq : ((2 : ℝ) ^ (conjExp p - 1)) ^ (max m 1) * tau (max m 1) ^ conjExp p = tau (max m 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), tau_rpow_conjExp,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        unfold tau; rw [← Real.rpow_intCast (2 : ℝ)]
        congr 1; push_cast; ring
      calc ((2 : ℝ) ^ (conjExp p - 1)) ^ (max m 1) * bandPt p (max m 1)
          ≤ ((2 : ℝ) ^ (conjExp p - 1)) ^ (max m 1) * tau (max m 1) ^ conjExp p :=
            mul_le_mul_of_nonneg_left htm_hi (by positivity)
        _ = tau (max m 1) := hpow_eq
        _ ≤ 4 * (p + 1) * tau (max m 1) := by nlinarith [tau_pos (max m 1)]
    exact lt_of_lt_of_le hm1 hpow_le
  -- Combine all regimes into a single constant c_p > 0
  set c_p : ℝ := min 1 (min ((uSeq 1) ^ (-p)) (c₀ * r_step ^ (-p)))
  have hc_p_pos : 0 < c_p := by
    have hu1_pos : 0 < uSeq 1 := lt_trans zero_lt_one (huSeq_gt1 1 le_rfl)
    have hr_pos : 0 < r_step := lt_of_lt_of_le zero_lt_one hr_step_ge1
    exact lt_min zero_lt_one (lt_min (Real.rpow_pos_of_pos hu1_pos _) (mul_pos hc₀_pos (Real.rpow_pos_of_pos hr_pos _)))
  refine ⟨c_p, hc_p_pos, fun u hu1 => ?_⟩
  rcases eq_or_lt_of_le hu1 with rfl | hu_gt1
  · unfold halo; simp only [lt_self_iff_false, ↓reduceIte, Real.one_rpow, mul_one]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · by_cases hlt1 : u < uSeq 1
    · -- 1 < u < u_1: use 1 ≤ halo d B u
      obtain ⟨a1, ha1G, _, _⟩ := exists_anchor_point hd hp le_rfl (seq 1 le_rfl) (hG_sub 1 le_rfl) (hG_loss 1 le_rfl)
      have hG1_sub_Q : G 1 ⊆ unitCube d := by
        refine Set.Subset.trans (hG_sub 1 le_rfl) ?_
        rcases hd with rfl | rfl
        · unfold StageRealization.Omega envelopeOmega; simp [retainedR_subset_unitCube]
        · exact (envelopeOmega_d2_regular p hp 1 le_rfl (seq 1 le_rfl)).1
      have h1_le := one_le_halo_of_open_nonempty (hG_open 1 le_rfl) hG1_sub_Q ⟨a1, ha1G⟩ hu_gt1
      refine le_trans ?_ h1_le
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hu1_pos : 0 < uSeq 1 := lt_trans zero_lt_one (huSeq_gt1 1 le_rfl)
      have hup_le : u ^ p ≤ (uSeq 1) ^ p := Real.rpow_le_rpow (by linarith) hlt1.le (by linarith)
      calc c_p * u ^ p ≤ (uSeq 1) ^ (-p) * (uSeq 1) ^ p :=
            mul_le_mul (le_trans (min_le_right _ _) (min_le_left _ _)) hup_le (by positivity) (by positivity)
        _ = 1 := by rw [← Real.rpow_add hu1_pos, neg_add_cancel, Real.rpow_zero]
    · -- u ≥ u_1: find m ≥ 1 with u_m ≤ u < u_{m+1}
      have hge1 : uSeq 1 ≤ u := not_lt.mp hlt1
      have hex : ∃ k : ℕ, u < uSeq (k + 1) := by
        obtain ⟨m, hm, hlt⟩ := huSeq_unbdd u
        exact ⟨m - 1, by simpa [Nat.sub_add_cancel hm] using hlt⟩
      set k := Nat.find hex
      have hk_spec : u < uSeq (k + 1) := Nat.find_spec hex
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, zero_add] at hk_spec
        linarith
      have hk_le : uSeq k ≤ u := by
        have hnot := Nat.find_min hex (show k - 1 < k by omega)
        have hkm : k - 1 + 1 = k := by omega
        rw [hkm] at hnot
        exact not_lt.mp hnot
      have hu_le_step : u ≤ r_step * uSeq k := le_trans hk_spec.le (huSeq_step k)
      have hup_le : u ^ p ≤ r_step ^ p * (uSeq k) ^ p := by
        calc u ^ p ≤ (r_step * uSeq k) ^ p :=
              Real.rpow_le_rpow (by linarith) hu_le_step (by linarith)
          _ = r_step ^ p * (uSeq k) ^ p :=
              Real.mul_rpow (by linarith) (lt_trans zero_lt_one (huSeq_gt1 k hk_pos)).le
      calc ENNReal.ofReal (c_p * u ^ p)
          ≤ ENNReal.ofReal (c₀ * (uSeq k) ^ p) := by
            apply ENNReal.ofReal_le_ofReal
            have hr_pos : 0 < r_step := lt_of_lt_of_le zero_lt_one hr_step_ge1
            calc c_p * u ^ p
                ≤ (c₀ * r_step ^ (-p)) * (r_step ^ p * (uSeq k) ^ p) :=
                  mul_le_mul (le_trans (min_le_right _ _) (min_le_right _ _)) hup_le (by positivity) (by positivity)
              _ = c₀ * ((r_step ^ (-p) * r_step ^ p) * (uSeq k) ^ p) := by ring
              _ = c₀ * (uSeq k) ^ p := by rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ halo d B (uSeq k) := hhalo_at_um k hk_pos
        _ ≤ halo d B u := halo_mono_on_Ioi B (huSeq_gt1 k hk_pos) hk_le

/-! ### Part 4: Proposition 10.1 (Differentiation of `L^{p,1}`) -/

/-- The zero-extended version of a valid profile `h` on `(0, 1)` is Borel measurable. -/
private lemma measurable_profile_zeroExt {h : ℝ → ℝ} (hh : IsValidProfile h) :
    Measurable (fun t : ℝ => if 0 < t ∧ t < 1 then h t else 0) := by
  let h0 : ℝ → ℝ := fun t => if 0 < t ∧ t < 1 then h t else 0
  change Measurable h0
  apply measurable_of_Ioi
  intro a
  by_cases ha : a < 0
  · have huniv : h0 ⁻¹' Set.Ioi a = Set.univ := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      dsimp only [h0]
      split_ifs with ht
      · exact lt_of_lt_of_le ha (hh.1 t ht)
      · exact ha
    rw [huniv]; exact MeasurableSet.univ
  · have ha0 : 0 ≤ a := not_lt.mp ha
    set S : Set ℝ := h0 ⁻¹' Set.Ioi a
    have hS_sub : S ⊆ Set.Ioo (0 : ℝ) 1 := by
      intro t ht
      simp only [S, Set.mem_preimage, Set.mem_Ioi, h0] at ht
      by_contra hnot
      have hnot' : ¬ (0 < t ∧ t < 1) := fun h => hnot h
      simp only [hnot', ↓reduceIte] at ht
      linarith
    by_cases hemp : S = ∅
    · rw [hemp]; exact MeasurableSet.empty
    · have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
      have hSbdd : BddAbove S := ⟨1, fun x hx => (hS_sub hx).2.le⟩
      set c := sSup S
      have hIoo_sub : Set.Ioo (0 : ℝ) c ⊆ S := by
        intro x ⟨hx0, hxc⟩
        obtain ⟨y, hyS, hxy⟩ := exists_lt_of_lt_csSup hSne hxc
        have hyIoo := hS_sub hyS
        have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, lt_trans hxy hyIoo.2⟩
        have hy_gt : a < h y := by
          simp only [S, Set.mem_preimage, Set.mem_Ioi, h0, hyIoo.1, hyIoo.2, and_self, ↓reduceIte] at hyS
          exact hyS
        have hle : h y ≤ h x := hh.2.1 hxIoo hyIoo hxy.le
        simp only [S, Set.mem_preimage, Set.mem_Ioi, h0, hxIoo.1, hxIoo.2, and_self, ↓reduceIte]
        exact lt_of_lt_of_le hy_gt hle
      have hS_sub_Ioc : S ⊆ Set.Ioc (0 : ℝ) c := fun x hx => ⟨(hS_sub hx).1, le_csSup hSbdd hx⟩
      by_cases hcS : c ∈ S
      · have hEq : S = Set.Ioc (0 : ℝ) c := by
          apply Set.Subset.antisymm hS_sub_Ioc
          intro x ⟨hx0, hxc⟩
          rcases eq_or_lt_of_le hxc with rfl | hlt
          · exact hcS
          · exact hIoo_sub ⟨hx0, hlt⟩
        rw [hEq]; exact measurableSet_Ioc
      · have hEq : S = Set.Ioo (0 : ℝ) c := by
          apply Set.Subset.antisymm _ hIoo_sub
          intro x hx
          have hIoc := hS_sub_Ioc hx
          refine ⟨hIoc.1, lt_of_le_of_ne hIoc.2 ?_⟩
          intro hEq; rw [hEq] at hx; exact hcS hx
        rw [hEq]; exact measurableSet_Ioo

/-- Any antitone function `ℝ → ℝ≥0∞` is Borel measurable. -/
private lemma measurable_of_antitone_ennreal {φ : ℝ → ℝ≥0∞} (hφ : Antitone φ) :
    Measurable φ := by
  apply measurable_of_Ioi
  intro a
  set S : Set ℝ := φ ⁻¹' Set.Ioi a
  by_cases hemp : S = ∅
  · rw [hemp]; exact MeasurableSet.empty
  · by_cases hbdd : BddAbove S
    · have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
      set c := sSup S
      have hIio_sub : Set.Iio c ⊆ S := by
        intro x hxc
        obtain ⟨y, hyS, hxy⟩ := exists_lt_of_lt_csSup hSne hxc
        exact lt_of_lt_of_le hyS (hφ hxy.le)
      have hS_sub : S ⊆ Set.Iic c := fun x hx => le_csSup hbdd hx
      by_cases hcS : c ∈ S
      · have hEq : S = Set.Iic c := Set.Subset.antisymm hS_sub fun x hx =>
          (eq_or_lt_of_le hx).elim (fun h => h ▸ hcS) (fun h => hIio_sub h)
        rw [hEq]; exact measurableSet_Iic
      · have hEq : S = Set.Iio c := Set.Subset.antisymm
          (fun x hx => lt_of_le_of_ne (hS_sub hx) fun h => hcS (h ▸ hx)) hIio_sub
        rw [hEq]; exact measurableSet_Iio
    · have huniv : S = Set.univ := by
        ext x; simp only [Set.mem_univ, iff_true]
        rw [bddAbove_def] at hbdd; push Not at hbdd
        obtain ⟨y, hyS, hxy⟩ := hbdd x
        exact lt_of_lt_of_le hyS (hφ hxy.le)
      rw [huniv]; exact MeasurableSet.univ

/-- Exact Lebesgue integral `∫⁻ s in Ioo 0 a, ofReal (s ^ (-1/q)) = ofReal (p * a ^ (1/p))`. -/
private lemma lintegral_Ioo_rpow_neg_inv_conjExp {p : ℝ} (hp : 1 < p) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ s in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (s ^ (-(1 / conjExp p))) =
      ENNReal.ofReal (p * a ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have hid := conjExp_identities hp
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Set.Ioo_self, Measure.restrict_empty, lintegral_zero_measure,
      Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0), mul_zero, ENNReal.ofReal_zero]
  · -- FTC on [b, a] for 0 < b < a
    have hftc : ∀ b : ℝ, 0 < b → b < a →
        ∫⁻ s in Set.Ioo b a, ENNReal.ofReal (s ^ (-(1 / conjExp p))) =
          ENNReal.ofReal (p * a ^ (1 / p) - p * b ^ (1 / p)) := by
      intro b hb hba
      have hcont : ContinuousOn (fun s : ℝ => s ^ (-(1 / conjExp p))) (Set.Icc b a) := by
        intro s hs
        exact (continuousAt_id.rpow_const (Or.inl (lt_of_lt_of_le hb hs.1).ne')).continuousWithinAt
      have hint : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / conjExp p))) volume b a :=
        hcont.intervalIntegrable_of_Icc hba.le
      have hderiv : ∀ s ∈ Set.uIcc b a,
          HasDerivAt (fun x : ℝ => p * x ^ (1 / p)) (s ^ (-(1 / conjExp p))) s := by
        intro s hs
        rw [Set.uIcc_of_le hba.le] at hs
        have hspos : 0 < s := lt_of_lt_of_le hb hs.1
        have h1 := (Real.hasDerivAt_rpow_const (p := 1 / p) (Or.inl hspos.ne')).const_mul p
        convert h1 using 1
        have hexp : 1 / p - 1 = -(1 / conjExp p) := by linarith [hid.1]
        rw [hexp]; field_simp [hp0.ne']
      have hEq_int : ∫ s in b..a, s ^ (-(1 / conjExp p)) = p * a ^ (1 / p) - p * b ^ (1 / p) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [← hEq_int, intervalIntegral.integral_of_le hba.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      rw [ofReal_integral_eq_lintegral_ofReal]
      · exact (hint.1).mono_set Set.Ioo_subset_Ioc_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact Real.rpow_nonneg (lt_trans hb hs.1).le _
    -- Exhaust Ioo 0 a by Ioo (a / (n + 2)) a
    let U : ℕ → Set ℝ := fun n => Set.Ioo (a / ((n : ℝ) + 2)) a
    have hU_mono : Monotone U := by
      intro m n hmn s ⟨hs1, hs2⟩
      refine ⟨lt_of_le_of_lt ?_ hs1, hs2⟩
      exact div_le_div_of_nonneg_left ha_pos.le (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ n + 2))
    have hU_union : (⋃ n : ℕ, U n) = Set.Ioo (0 : ℝ) a := by
      ext s; simp only [Set.mem_iUnion, U, Set.mem_Ioo]
      constructor
      · rintro ⟨n, h1, h2⟩; exact ⟨lt_trans (by positivity) h1, h2⟩
      · rintro ⟨hs0, hsa⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (a / s)
        refine ⟨n, ?_, hsa⟩
        rw [div_lt_iff₀ (by positivity)]
        have h1 : a < (n : ℝ) * s := (div_lt_iff₀ hs0).mp hn
        nlinarith
    have hmeas_g : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (-(1 / conjExp p)))) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
    have hsup_eq : ∫⁻ s in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (s ^ (-(1 / conjExp p))) =
        ⨆ n : ℕ, ∫⁻ s in U n, ENNReal.ofReal (s ^ (-(1 / conjExp p))) := by
      rw [← hU_union, ← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioo)]
      have hpt : (⋃ n, U n).indicator (fun s : ℝ => ENNReal.ofReal (s ^ (-(1 / conjExp p)))) =
          fun s => ⨆ n : ℕ, (U n).indicator (fun s : ℝ => ENNReal.ofReal (s ^ (-(1 / conjExp p)))) s := by
        ext s
        by_cases hs : s ∈ ⋃ n, U n
        · rw [Set.indicator_of_mem hs]
          rcases Set.mem_iUnion.mp hs with ⟨n₀, hn₀⟩
          refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self _ _ s)
          exact le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])
        · rw [Set.indicator_of_notMem hs]
          refine le_antisymm zero_le (iSup_le fun n => ?_)
          have hnot : s ∉ U n := fun h => hs (Set.mem_iUnion.mpr ⟨n, h⟩)
          rw [Set.indicator_of_notMem hnot]
      rw [hpt, lintegral_iSup (fun n => hmeas_g.indicator measurableSet_Ioo)
        (fun m n hmn s => Set.indicator_le_indicator_of_subset (hU_mono hmn) (fun _ => zero_le) s)]
      congr 1; ext n; exact lintegral_indicator measurableSet_Ioo _
    have hlim : Tendsto (fun n : ℕ => ∫⁻ s in U n, ENNReal.ofReal (s ^ (-(1 / conjExp p))))
        atTop (𝓝 (∫⁻ s in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (s ^ (-(1 / conjExp p))))) := by
      rw [hsup_eq]
      exact tendsto_atTop_iSup fun m n hmn => lintegral_mono_set (hU_mono hmn)
    have hlim2 : Tendsto (fun n : ℕ => ENNReal.ofReal (p * a ^ (1 / p) - p * (a / ((n : ℝ) + 2)) ^ (1 / p)))
        atTop (𝓝 (ENNReal.ofReal (p * a ^ (1 / p)))) := by
      have h0 : Tendsto (fun n : ℕ => a / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hrpow : Tendsto (fun n : ℕ => (a / ((n : ℝ) + 2)) ^ (1 / p)) atTop (𝓝 ((0 : ℝ) ^ (1 / p))) :=
        (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).continuousAt.tendsto.comp h0
      rw [Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0)] at hrpow
      have hsub : Tendsto (fun n : ℕ => p * a ^ (1 / p) - p * (a / ((n : ℝ) + 2)) ^ (1 / p))
          atTop (𝓝 (p * a ^ (1 / p) - p * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hrpow)
      rw [mul_zero, sub_zero] at hsub
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
    have heq_seq : (fun n : ℕ => ∫⁻ s in U n, ENNReal.ofReal (s ^ (-(1 / conjExp p)))) =
        (fun n : ℕ => ENNReal.ofReal (p * a ^ (1 / p) - p * (a / ((n : ℝ) + 2)) ^ (1 / p))) := by
      ext n
      apply hftc (a / ((n : ℝ) + 2)) (by positivity)
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    rw [heq_seq] at hlim
    exact tendsto_nhds_unique hlim hlim2

/-- Upper bound `∫⁻ α in Ioo t₀ 1, ofReal (α ^ (-p)) ≤ ofReal (t₀ ^ (1 - p) / (p - 1))` for `0 < t₀ ≤ 1`. -/
private lemma lintegral_Ioo_rpow_neg_le {p : ℝ} (hp : 1 < p) {t₀ : ℝ} (ht₀ : 0 < t₀) (ht1 : t₀ ≤ 1) :
    ∫⁻ α in Set.Ioo t₀ 1, ENNReal.ofReal (α ^ (-p)) ≤
      ENNReal.ofReal (t₀ ^ (1 - p) / (p - 1)) := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · simp
  · have hp1 : 0 < p - 1 := by linarith
    have hcont : ContinuousOn (fun α : ℝ => α ^ (-p)) (Set.Icc t₀ 1) := fun α hα =>
      (continuousAt_id.rpow_const (Or.inl (lt_of_lt_of_le ht₀ hα.1).ne')).continuousWithinAt
    have hint : IntervalIntegrable (fun α : ℝ => α ^ (-p)) volume t₀ 1 :=
      hcont.intervalIntegrable_of_Icc hlt.le
    have hderiv : ∀ α ∈ Set.uIcc t₀ 1,
        HasDerivAt (fun x : ℝ => -(x ^ (1 - p) / (p - 1))) (α ^ (-p)) α := by
      intro α hα
      rw [Set.uIcc_of_le hlt.le] at hα
      have hαpos : 0 < α := lt_of_lt_of_le ht₀ hα.1
      have h1 := ((Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hαpos.ne')).div_const (p - 1)).neg
      convert h1 using 1
      have hexp : 1 - p - 1 = -p := by ring
      rw [hexp]; field_simp [hp1.ne']; ring
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_of_le hlt.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hEq
    rw [← ofReal_integral_eq_lintegral_ofReal ((hint.1).mono_set Set.Ioo_subset_Ioc_self)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα; exact Real.rpow_nonneg (lt_trans ht₀ hα.1).le _),
      hEq]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.one_rpow]
    have : 0 < 1 / (p - 1) := div_pos zero_lt_one hp1
    linarith

/-- For any basis `B` of open sets, `maxOp d B g` is measurable. -/
private lemma measurable_maxOp {d : ℕ} {B : Set (Set (Euc d))}
    (hB_open : ∀ R ∈ B, IsOpen R) (g : Euc d → ℝ) :
    Measurable (maxOp d B g) := by
  apply measurable_of_Ioi
  intro a
  have hopen : IsOpen (maxOp d B g ⁻¹' Set.Ioi a) := by
    have hEq : maxOp d B g ⁻¹' Set.Ioi a =
        ⋃ R ∈ B, if a < lavg d R (fun x => ENNReal.ofReal |g x|) then R else ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ioi, maxOp, lt_iSup_iff, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨R, hRB, hzR, hlt⟩
        exact ⟨R, hRB, by simp [hlt, hzR]⟩
      · rintro ⟨R, hRB, hmem⟩
        by_cases hlt : a < lavg d R (fun x => ENNReal.ofReal |g x|)
        · simp only [hlt, ↓reduceIte] at hmem
          exact ⟨R, hRB, hmem, hlt⟩
        · simp [hlt] at hmem
    rw [hEq]
    refine isOpen_biUnion fun R hRB => ?_
    split_ifs
    · exact hB_open R hRB
    · exact isOpen_empty
  exact hopen.measurableSet

/-- Joint measurability of `(z, t) ↦ M_B 1_{|f| > t}(z)` on `Euc d × ℝ`. -/
private lemma measurable_maxOp_superlevel {d : ℕ} {B : Set (Set (Euc d))}
    (hB_open : ∀ R ∈ B, IsOpen R) {f : Euc d → ℝ} (hf : Measurable f) :
    Measurable (fun p : Euc d × ℝ =>
      maxOp d B ({y : Euc d | p.2 < |f y|}.indicator (fun _ => (1 : ℝ))) p.1) := by
  apply measurable_of_Ioi
  intro a
  -- Rewrite superlevel set as union of open products R ×ˢ U_R
  let gR (R : Set (Euc d)) (t : ℝ) : ℝ≥0∞ :=
    lavg d R (fun x => ENNReal.ofReal |({y : Euc d | t < |f y|}.indicator (fun _ => (1 : ℝ))) x|)
  have hgR_eq : ∀ (R : Set (Euc d)) (t : ℝ),
      gR R t = volume (R ∩ {y : Euc d | t < |f y|}) / volume R := by
    intro R t
    unfold gR lavg
    congr 1
    have hmeas_t : MeasurableSet {y : Euc d | t < |f y|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
    have hfn : (fun x => ENNReal.ofReal |({y : Euc d | t < |f y|}.indicator (fun _ => (1 : ℝ))) x|) =
        {y : Euc d | t < |f y|}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext x; by_cases hx : t < |f x| <;> simp [hx]
    rw [hfn, lintegral_indicator hmeas_t, setLIntegral_const, one_mul,
      Measure.restrict_apply hmeas_t, Set.inter_comm]
  have hUR_open : ∀ R ∈ B, IsOpen {t : ℝ | a < gR R t} := by
    intro R _
    rw [isOpen_iff_mem_nhds]
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    -- Monotone increasing exhaustion R ∩ {t < |f|} = ⋃ n, R ∩ {t + 1/(n+1) < |f|}
    have hunion : R ∩ {y : Euc d | t < |f y|} =
        ⋃ n : ℕ, R ∩ {y : Euc d | t + 1 / ((n : ℝ) + 1) < |f y|} := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hyR, hty⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hty)
        exact ⟨n, hyR, by linarith⟩
      · rintro ⟨n, hyR, hty⟩
        exact ⟨hyR, lt_trans (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) hty⟩
    have hmono : Monotone (fun n : ℕ => R ∩ {y : Euc d | t + 1 / ((n : ℝ) + 1) < |f y|}) := by
      intro m n hmn y ⟨hyR, hty⟩
      have hty' : t + 1 / ((m : ℝ) + 1) < |f y| := hty
      refine ⟨hyR, ?_⟩
      change t + 1 / ((n : ℝ) + 1) < |f y|
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have hvol_sup : volume (R ∩ {y : Euc d | t < |f y|}) =
        ⨆ n : ℕ, volume (R ∩ {y : Euc d | t + 1 / ((n : ℝ) + 1) < |f y|}) := by
      rw [hunion, hmono.measure_iUnion]
    have hgR_sup : gR R t = ⨆ n : ℕ, gR R (t + 1 / ((n : ℝ) + 1)) := by
      simp_rw [hgR_eq, hvol_sup, ENNReal.iSup_div]
    rw [hgR_sup, lt_iSup_iff] at ht
    rcases ht with ⟨n, hn⟩
    refine Filter.mem_of_superset (isOpen_Iio.mem_nhds
      (show t < t + 1 / ((n : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])) ?_
    intro s hs
    simp only [Set.mem_ofPred_eq]
    refine lt_of_lt_of_le hn ?_
    rw [hgR_eq, hgR_eq]
    apply ENNReal.div_le_div_right
    apply measure_mono
    intro y ⟨hyR, hty⟩
    exact ⟨hyR, lt_trans hs hty⟩
  have hEq : (fun p : Euc d × ℝ =>
        maxOp d B ({y : Euc d | p.2 < |f y|}.indicator (fun _ => (1 : ℝ))) p.1) ⁻¹' Set.Ioi a =
      ⋃ R ∈ B, R ×ˢ {t : ℝ | a < gR R t} := by
    ext ⟨z, t⟩
    simp only [Set.mem_preimage, Set.mem_Ioi, maxOp, lt_iSup_iff, Set.mem_iUnion, Set.mem_prod,
      Set.mem_ofPred_eq, exists_prop, gR]
  rw [hEq]
  exact (isOpen_biUnion fun R hRB => (hB_open R hRB).prod (hUR_open R hRB)).measurableSet

/-- Layer-cake `L^1(G)` bound for `M_B 1_E` from restricted weak type `(p, p)`. -/
private lemma lintegral_maxOp_indicator_le {d : ℕ} {p : ℝ} (hp : 1 < p)
    {B : Set (Set (Euc d))} (hB_open : ∀ R ∈ B, IsOpen R)
    {C : ℝ} (hC : 0 < C)
    (hRWT : ∀ E : Set (Euc d), MeasurableSet E → 0 < volume E → volume E < ⊤ →
      ∀ α : ℝ, 0 < α → α < 1 →
        volume {z | ENNReal.ofReal α < maxOp d B (E.indicator (fun _ => (1 : ℝ))) z} ≤
          ENNReal.ofReal (C * α ^ (-p)) * volume E)
    {E G : Set (Euc d)} (hE : MeasurableSet E) (hE_fin : volume E < ⊤)
    (_hG : MeasurableSet G) (hG_fin : volume G < ⊤) :
    ∫⁻ z in G, maxOp d B (E.indicator (fun _ => (1 : ℝ))) z ≤
      ENNReal.ofReal (C ^ (1 / p) * conjExp p) * (volume G) ^ (1 / conjExp p) * (volume E) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < conjExp p := lt_trans zero_lt_one (conjExp_gt_one hp)
  have hid := conjExp_identities hp
  by_cases hG0 : volume G = 0
  · simp [Measure.restrict_eq_zero.mpr hG0]
  by_cases hE0 : volume E = 0
  · have hzero : ∀ z, maxOp d B (E.indicator (fun _ => (1 : ℝ))) z = 0 := by
      intro z; unfold maxOp
      refine le_antisymm (iSup₂_le fun R _ => iSup_le fun _ => ?_) zero_le
      unfold lavg
      have hfn : (fun x => ENNReal.ofReal |(E.indicator (fun _ => (1 : ℝ))) x|) =
          E.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext x; by_cases hx : x ∈ E <;> simp [hx]
      rw [hfn, lintegral_indicator hE, setLIntegral_const, one_mul,
        Measure.restrict_apply hE]
      have : volume (E ∩ R) = 0 := measure_mono_null Set.inter_subset_left hE0
      rw [this, ENNReal.zero_div]
    simp [hzero]
  have hG_pos : 0 < volume G := pos_iff_ne_zero.mpr hG0
  have hE_pos : 0 < volume E := pos_iff_ne_zero.mpr hE0
  -- Pointwise bound maxOp d B 1_E ≤ 1
  have hle1 : ∀ z, maxOp d B (E.indicator (fun _ => (1 : ℝ))) z ≤ 1 := by
    intro z; unfold maxOp
    refine iSup₂_le fun R _ => iSup_le fun _ => ?_
    unfold lavg
    have hnum : ∫⁻ x in R, ENNReal.ofReal |(E.indicator (fun _ => (1 : ℝ))) x| ≤ volume R := by
      calc ∫⁻ x in R, ENNReal.ofReal |(E.indicator (fun _ => (1 : ℝ))) x|
          ≤ ∫⁻ _x in R, (1 : ℝ≥0∞) := lintegral_mono fun x => by
            by_cases hx : x ∈ E <;> simp [hx]
        _ = volume R := by rw [setLIntegral_const, one_mul]
    exact ENNReal.div_le_of_le_mul (by rwa [one_mul])
  -- Apply layer cake on μ = volume.restrict G
  let φ : Euc d → ℝ := fun z => (maxOp d B (E.indicator (fun _ => (1 : ℝ))) z).toReal
  have hφ_eq : ∀ z, ENNReal.ofReal (φ z) = maxOp d B (E.indicator (fun _ => (1 : ℝ))) z := fun z =>
    ENNReal.ofReal_toReal (lt_of_le_of_lt (hle1 z) ENNReal.one_lt_top).ne
  have hφ_meas : Measurable φ := (measurable_maxOp hB_open _).ennreal_toReal
  have hlayer : ∫⁻ z in G, maxOp d B (E.indicator (fun _ => (1 : ℝ))) z =
      ∫⁻ α in Set.Ioo (0 : ℝ) 1,
        volume (G ∩ {z | ENNReal.ofReal α < maxOp d B (E.indicator (fun _ => (1 : ℝ))) z}) := by
    have hEq_lhs : ∫⁻ z in G, maxOp d B (E.indicator (fun _ => (1 : ℝ))) z =
        ∫⁻ z in G, ENNReal.ofReal (φ z) := by
      congr 1; ext z; exact (hφ_eq z).symm
    rw [hEq_lhs]
    rw [lintegral_eq_lintegral_meas_lt (volume.restrict G)
      (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hφ_meas.aemeasurable]
    have hzero_ge1 : ∀ α : ℝ, 1 ≤ α →
        volume.restrict G {z | α < φ z} = 0 := by
      intro α hα
      have hemp : {z | α < φ z} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have h1 : φ z ≤ 1 := by
          have := hle1 z
          simpa [φ] using ENNReal.toReal_mono ENNReal.one_ne_top this
        linarith
      rw [hemp, measure_empty]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 ∪ Set.Ici (1 : ℝ) := by
      ext α; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · intro h
        by_cases h1 : α < 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr (not_lt.mp h1)
      · rintro (⟨h, _⟩ | h)
        · exact h
        · linarith
    rw [hsplit, lintegral_union measurableSet_Ici (Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2 h1.2)]
    have htail0 : ∫⁻ α in Set.Ici (1 : ℝ), volume.restrict G {z | α < φ z} = 0 := by
      have hcongr : Set.EqOn (fun α : ℝ => volume.restrict G {z | α < φ z}) (fun _ => 0) (Set.Ici 1) :=
        fun α hα => hzero_ge1 α hα
      rw [setLIntegral_congr_fun measurableSet_Ici hcongr, lintegral_zero]
    rw [htail0, add_zero]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro α hα
    have hset : {z | α < φ z} =
        {z | ENNReal.ofReal α < maxOp d B (E.indicator (fun _ => (1 : ℝ))) z} := by
      ext z; simp only [Set.mem_ofPred_eq, ← hφ_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hα.1.le).symm
    change volume.restrict G {z | α < φ z} =
      volume (G ∩ {z | ENNReal.ofReal α < maxOp d B (E.indicator (fun _ => (1 : ℝ))) z})
    rw [hset, Measure.restrict_apply (measurableSet_lt measurable_const (measurable_maxOp hB_open _)),
      Set.inter_comm]
  rw [hlayer]
  -- Split Ioo 0 1 at t₀ = min 1 ((C * |E| / |G|)^(1/p))
  set gVol := (volume G).toReal
  set eVol := (volume E).toReal
  have hgVol_pos : 0 < gVol := ENNReal.toReal_pos hG0 hG_fin.ne
  have heVol_pos : 0 < eVol := ENNReal.toReal_pos hE0 hE_fin.ne
  have hG_eq : volume G = ENNReal.ofReal gVol := (ENNReal.ofReal_toReal hG_fin.ne).symm
  have hE_eq : volume E = ENNReal.ofReal eVol := (ENNReal.ofReal_toReal hE_fin.ne).symm
  set s := (C * eVol / gVol) ^ (1 / p)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos (mul_pos hC heVol_pos) hgVol_pos) _
  set t₀ := min 1 s
  have ht₀_pos : 0 < t₀ := lt_min zero_lt_one hs_pos
  have ht₀_le1 : t₀ ≤ 1 := min_le_left _ _
  have hsplit_t₀ : Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 t₀ ∪ Set.Ico t₀ 1 := by
    ext α; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : α < t₀
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨not_lt.mp h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, lt_of_lt_of_le h2 ht₀_le1⟩
      · exact ⟨lt_of_lt_of_le ht₀_pos h1, h2⟩
  rw [hsplit_t₀, lintegral_union measurableSet_Ico
    (Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2.1 h1.2)]
  -- Part 1: integral on Ioo 0 t₀ ≤ ofReal (t₀ * gVol)
  have hpart1 : ∫⁻ α in Set.Ioo 0 t₀,
      volume (G ∩ {z | ENNReal.ofReal α < maxOp d B (E.indicator (fun _ => (1 : ℝ))) z}) ≤
      ENNReal.ofReal (t₀ * gVol) := by
    calc ∫⁻ α in Set.Ioo 0 t₀,
            volume (G ∩ {z | ENNReal.ofReal α < maxOp d B (E.indicator (fun _ => (1 : ℝ))) z})
        ≤ ∫⁻ _α in Set.Ioo 0 t₀, volume G :=
          lintegral_mono fun _ => measure_mono Set.inter_subset_left
      _ = volume G * ENNReal.ofReal t₀ := by rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      _ = ENNReal.ofReal (t₀ * gVol) := by
          rw [hG_eq, ← ENNReal.ofReal_mul hgVol_pos.le, mul_comm]
  -- Part 2: integral on Ico t₀ 1 = integral on Ioo t₀ 1 ≤ ofReal (C * eVol * t₀^(1-p) / (p-1)) (or 0 if t₀ = 1)
  have hpart2 : ∫⁻ α in Set.Ico t₀ 1,
      volume (G ∩ {z | ENNReal.ofReal α < maxOp d B (E.indicator (fun _ => (1 : ℝ))) z}) ≤
      if s ≤ 1 then ENNReal.ofReal (C * eVol * (s ^ (1 - p) / (p - 1))) else 0 := by
    by_cases hs1 : s ≤ 1
    · simp only [hs1, ↓reduceIte]
      have ht₀_eq : t₀ = s := min_eq_right hs1
      rw [ht₀_eq, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
      calc ∫⁻ α in Set.Ioo s 1,
              volume (G ∩ {z | ENNReal.ofReal α < maxOp d B (E.indicator (fun _ => (1 : ℝ))) z})
          ≤ ∫⁻ α in Set.Ioo s 1, ENNReal.ofReal (C * α ^ (-p)) * volume E := by
            refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun α hα => ?_)
            exact le_trans (measure_mono Set.inter_subset_right)
              (hRWT E hE hE_pos hE_fin α (lt_trans hs_pos hα.1) hα.2)
        _ = (ENNReal.ofReal C * volume E) * ∫⁻ α in Set.Ioo s 1, ENNReal.ofReal (α ^ (-p)) := by
            have hfn : ∀ α ∈ Set.Ioo s 1,
                ENNReal.ofReal (C * α ^ (-p)) * volume E =
                  (ENNReal.ofReal C * volume E) * ENNReal.ofReal (α ^ (-p)) := fun α _ => by
              rw [ENNReal.ofReal_mul hC.le]; ring
            rw [setLIntegral_congr_fun measurableSet_Ioo hfn, lintegral_const_mul]
            exact ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-p))
        _ ≤ (ENNReal.ofReal C * volume E) * ENNReal.ofReal (s ^ (1 - p) / (p - 1)) := by
            gcongr; exact lintegral_Ioo_rpow_neg_le hp hs_pos hs1
        _ = ENNReal.ofReal (C * eVol * (s ^ (1 - p) / (p - 1))) := by
            rw [hE_eq, ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (mul_nonneg hC.le heVol_pos.le)]
    · simp only [hs1, ↓reduceIte]
      have ht₀_eq : t₀ = 1 := min_eq_left (le_of_not_ge hs1)
      rw [ht₀_eq, Set.Ico_self, Measure.restrict_empty, lintegral_zero_measure]
  -- Combine Part 1 and Part 2
  have hrhs_eq :
      ENNReal.ofReal (C ^ (1 / p) * conjExp p) * (volume G) ^ (1 / conjExp p) * (volume E) ^ (1 / p) =
      ENNReal.ofReal (C ^ (1 / p) * conjExp p * gVol ^ (1 / conjExp p) * eVol ^ (1 / p)) := by
    rw [hG_eq, hE_eq, ENNReal.ofReal_rpow_of_pos hgVol_pos, ENNReal.ofReal_rpow_of_pos heVol_pos,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  rw [hrhs_eq]
  refine le_trans (add_le_add hpart1 hpart2) ?_
  by_cases hs1 : s ≤ 1
  · simp only [hs1, ↓reduceIte]
    have ht₀_eq : t₀ = s := min_eq_right hs1
    rw [ht₀_eq, ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (mul_nonneg hC.le heVol_pos.le) (div_nonneg (Real.rpow_nonneg hs_pos.le _) (by linarith)))]
    apply ENNReal.ofReal_le_ofReal
    have hs_eval : s * gVol = C ^ (1 / p) * gVol ^ (1 / conjExp p) * eVol ^ (1 / p) := by
      dsimp only [s]
      rw [Real.div_rpow (mul_nonneg hC.le heVol_pos.le) hgVol_pos.le,
        Real.mul_rpow hC.le heVol_pos.le]
      have hg_id : gVol / gVol ^ (1 / p) = gVol ^ (1 / conjExp p) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hgVol_pos.le,
          ← Real.rpow_one_add' hgVol_pos.le (by
            have : 0 < 1 / conjExp p := by positivity
            linarith [hid.2.2.2] : (1 : ℝ) + -(1 / p) ≠ 0)]
        congr 1; linarith [hid.2.2.2]
      calc C ^ (1 / p) * eVol ^ (1 / p) / gVol ^ (1 / p) * gVol
          = C ^ (1 / p) * (gVol / gVol ^ (1 / p)) * eVol ^ (1 / p) := by ring
        _ = C ^ (1 / p) * gVol ^ (1 / conjExp p) * eVol ^ (1 / p) := by rw [hg_id]
    have hs_eval2 : C * eVol * s ^ (1 - p) = C ^ (1 / p) * gVol ^ (1 / conjExp p) * eVol ^ (1 / p) := by
      dsimp only [s]
      rw [← Real.rpow_mul (div_nonneg (mul_nonneg hC.le heVol_pos.le) hgVol_pos.le),
        Real.div_rpow (mul_nonneg hC.le heVol_pos.le) hgVol_pos.le,
        Real.mul_rpow hC.le heVol_pos.le]
      have hexp : 1 / p * (1 - p) = 1 / p - 1 := by field_simp [hp0.ne']
      rw [hexp]
      have hne_p : (1 : ℝ) + (1 / p - 1) ≠ 0 := by
        have : 0 < 1 / p := by positivity
        linarith
      have hC_id : C * C ^ (1 / p - 1) = C ^ (1 / p) := by
        rw [← Real.rpow_one_add' hC.le hne_p]; congr 1; ring
      have hE_id : eVol * eVol ^ (1 / p - 1) = eVol ^ (1 / p) := by
        rw [← Real.rpow_one_add' heVol_pos.le hne_p]; congr 1; ring
      have hG_id : (gVol ^ (1 / p - 1))⁻¹ = gVol ^ (1 / conjExp p) := by
        rw [← Real.rpow_neg hgVol_pos.le]; congr 1; linarith [hid.1]
      calc C * eVol * (C ^ (1 / p - 1) * eVol ^ (1 / p - 1) / gVol ^ (1 / p - 1))
          = (C * C ^ (1 / p - 1)) * (gVol ^ (1 / p - 1))⁻¹ * (eVol * eVol ^ (1 / p - 1)) := by
            rw [div_eq_mul_inv]; ring
        _ = C ^ (1 / p) * gVol ^ (1 / conjExp p) * eVol ^ (1 / p) := by rw [hC_id, hE_id, hG_id]
    have hq_sum : 1 + 1 / (p - 1) = conjExp p := by unfold conjExp; field_simp [show p - 1 ≠ 0 by linarith]; ring
    exact le_of_eq <| calc s * gVol + C * eVol * (s ^ (1 - p) / (p - 1))
        = s * gVol + (C * eVol * s ^ (1 - p)) / (p - 1) := by ring
      _ = (C ^ (1 / p) * gVol ^ (1 / conjExp p) * eVol ^ (1 / p)) * (1 + 1 / (p - 1)) := by
          rw [hs_eval, hs_eval2]; ring
      _ = C ^ (1 / p) * conjExp p * gVol ^ (1 / conjExp p) * eVol ^ (1 / p) := by rw [hq_sum]; ring
  · simp only [hs1, ↓reduceIte, add_zero]
    have ht₀_eq : t₀ = 1 := min_eq_left (le_of_not_ge hs1)
    rw [ht₀_eq, one_mul]
    apply ENNReal.ofReal_le_ofReal
    have hs_gt1 : 1 < s := not_le.mp hs1
    have hg_le : gVol ≤ C * eVol := by
      have h1 : (1 : ℝ) ≤ (C * eVol / gVol) ^ (1 / p) := hs_gt1.le
      have h2 : (1 : ℝ) ≤ C * eVol / gVol := by
        have := Real.rpow_le_rpow zero_le_one h1 hp0.le
        rw [Real.one_rpow, ← Real.rpow_mul (div_nonneg (mul_nonneg hC.le heVol_pos.le) hgVol_pos.le),
          one_div_mul_cancel hp0.ne', Real.rpow_one] at this
        exact this
      exact (one_le_div hgVol_pos).mp h2
    have hgp : gVol ^ (1 / p) ≤ C ^ (1 / p) * eVol ^ (1 / p) := by
      rw [← Real.mul_rpow hC.le heVol_pos.le]
      exact Real.rpow_le_rpow hgVol_pos.le hg_le (by positivity)
    have hprod_g : gVol = gVol ^ (1 / conjExp p) * gVol ^ (1 / p) := by
      rw [← Real.rpow_add hgVol_pos, add_comm, hid.1, Real.rpow_one]
    calc gVol = gVol ^ (1 / conjExp p) * gVol ^ (1 / p) := hprod_g
      _ ≤ gVol ^ (1 / conjExp p) * (C ^ (1 / p) * eVol ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hgp (Real.rpow_nonneg hgVol_pos.le _)
      _ = C ^ (1 / p) * 1 * gVol ^ (1 / conjExp p) * eVol ^ (1 / p) := by ring
      _ ≤ C ^ (1 / p) * conjExp p * gVol ^ (1 / conjExp p) * eVol ^ (1 / p) := by
          have hq1 : 1 ≤ conjExp p := (conjExp_gt_one hp).le
          have hnn : 0 ≤ C ^ (1 / p) * gVol ^ (1 / conjExp p) * eVol ^ (1 / p) := by positivity
          nlinarith

/-- Fubini / Lorentz `L^{p,1}` layer-cake bound:
`p * ∫⁻ t in Ioi 0, (volume {z | t < |f z|}) ^ (1 / p) ≤ lorentzL p h`. -/
private lemma lorentzL_ge_lintegral_dist {d : ℕ} {p : ℝ} (hp : 1 < p)
    {h : ℝ → ℝ} (hh : IsValidProfile h)
    {f : Euc d → ℝ} (hf_supp : ∀ x, x ∉ unitCube d → f x = 0)
    (hf_dist : HasDistOnQ d f h) :
    ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ), (volume {z : Euc d | t < |f z|}) ^ (1 / p) ≤
      lorentzL p h := by
  have hp0 : 0 < p := by linarith
  let h0 : ℝ → ℝ := fun s => if 0 < s ∧ s < 1 then h s else 0
  have hh0_meas : Measurable h0 := measurable_profile_zeroExt hh
  -- Express lorentzL p h as double integral via Tonelli
  let K : ℝ × ℝ → ℝ≥0∞ := fun st =>
    if st.2 < h0 st.1 then ENNReal.ofReal (st.1 ^ (-(1 / conjExp p))) else 0
  have hK_meas : Measurable K := by
    refine Measurable.ite (measurableSet_lt measurable_snd (hh0_meas.comp measurable_fst)) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)
  have hlhs_eq :
      lorentzL p h =
        ∫⁻ s in Set.Ioo (0 : ℝ) 1, ∫⁻ t in Set.Ioi (0 : ℝ), K (s, t) := by
    unfold lorentzL
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have hhs_nn : 0 ≤ h s := hh.1 s hs
    have hs_pos : 0 < s := hs.1
    have hh0s : h0 s = h s := by dsimp [h0]; simp [hs.1, hs.2]
    have hinner : ∫⁻ t in Set.Ioi (0 : ℝ), K (s, t) =
        ENNReal.ofReal (s ^ (-(1 / conjExp p))) * ENNReal.ofReal (h s) := by
      have hfn : (fun t : ℝ => K (s, t)) =
          (Set.Iio (h s)).indicator (fun _ => ENNReal.ofReal (s ^ (-(1 / conjExp p)))) := by
        ext t; dsimp only [K]; rw [hh0s]
        by_cases ht : t < h s <;> simp [ht]
      rw [hfn, lintegral_indicator measurableSet_Iio, setLIntegral_const,
        Measure.restrict_apply measurableSet_Iio]
      have hinter : Set.Iio (h s) ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 (h s) := by
        ext t; simp [and_comm]
      rw [hinter, Real.volume_Ioo, sub_zero]
    change ENNReal.ofReal (h s * s ^ (-(1 / conjExp p))) = ∫⁻ t in Set.Ioi (0 : ℝ), K (s, t)
    rw [hinner, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _), mul_comm]
  rw [hlhs_eq, lintegral_lintegral_swap hK_meas.aemeasurable]
  have hmeas_lhs : Measurable (fun t : ℝ => (volume {z : Euc d | t < |f z|}) ^ (1 / p)) :=
    measurable_of_antitone_ennreal fun t₁ t₂ h12 =>
      ENNReal.rpow_le_rpow (measure_mono fun z hz => lt_of_le_of_lt h12 hz) (by positivity)
  rw [← lintegral_const_mul _ hmeas_lhs]
  apply setLIntegral_mono_ae' measurableSet_Ioi
  filter_upwards with t ht
  have hdist_t : volume {z : Euc d | t < |f z|} = volume {s ∈ Set.Ioo (0 : ℝ) 1 | t < h s} := by
    have hsub : {z : Euc d | t < |f z|} = {z ∈ unitCube d | t < |f z|} := by
      ext z; simp only [Set.mem_ofPred_eq]
      constructor
      · intro hlt
        refine ⟨?_, hlt⟩
        by_contra hnot
        rw [hf_supp z hnot, abs_zero] at hlt
        linarith [Set.mem_Ioi.mp ht]
      · exact fun h => h.2
    rw [hsub]
    exact hf_dist t (Set.mem_Ioi.mp ht).le
  rw [hdist_t]
  set A := volume {s ∈ Set.Ioo (0 : ℝ) 1 | t < h s}
  have hA_le1 : A ≤ 1 := by
    calc A ≤ volume (Set.Ioo (0 : ℝ) 1) := measure_mono (fun _ hx => hx.1)
      _ = 1 := by simp [Real.volume_Ioo]
  have hA_fin : A ≠ ⊤ := (lt_of_le_of_lt hA_le1 ENNReal.one_lt_top).ne
  set a := A.toReal
  have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
  have ha_le1 : a ≤ 1 := by simpa [a] using ENNReal.toReal_mono ENNReal.one_ne_top hA_le1
  have hA_eq : A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hA_fin).symm
  -- Since h is antitone on (0, 1), Ioo 0 a ⊆ {s ∈ Ioo 0 1 | t < h s}
  have hIoo_sub : Set.Ioo (0 : ℝ) a ⊆ {s ∈ Set.Ioo (0 : ℝ) 1 | t < h s} := by
    intro s ⟨hs0, hsa⟩
    have hs1 : s < 1 := lt_of_lt_of_le hsa ha_le1
    refine ⟨⟨hs0, hs1⟩, ?_⟩
    by_contra hle
    have hhs_le : h s ≤ t := not_lt.mp hle
    have hsub_Ioc : {u ∈ Set.Ioo (0 : ℝ) 1 | t < h u} ⊆ Set.Ioc (0 : ℝ) s := by
      intro u ⟨huIoo, htu⟩
      refine ⟨huIoo.1, ?_⟩
      by_contra hgt
      have hsu : s < u := not_le.mp hgt
      have : h u ≤ h s := hh.2.1 ⟨hs0, hs1⟩ huIoo hsu.le
      linarith
    have hAle : A ≤ ENNReal.ofReal s := by
      calc A ≤ volume (Set.Ioc (0 : ℝ) s) := measure_mono hsub_Ioc
        _ = ENNReal.ofReal s := by rw [Real.volume_Ioc, sub_zero]
    rw [hA_eq] at hAle
    have := (ENNReal.ofReal_le_ofReal_iff hs0.le).mp hAle
    linarith
  have hinner_ge : ∫⁻ s in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (s ^ (-(1 / conjExp p))) ≤
      ∫⁻ s in Set.Ioo (0 : ℝ) 1, K (s, t) := by
    calc ∫⁻ s in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (s ^ (-(1 / conjExp p)))
        = ∫⁻ s in Set.Ioo (0 : ℝ) a, K (s, t) := by
          apply setLIntegral_congr_fun measurableSet_Ioo
          intro s hs
          have hmem := hIoo_sub hs
          dsimp only [K, h0]
          simp [hmem.1.1, hmem.1.2, hmem.2]
      _ ≤ ∫⁻ s in Set.Ioo (0 : ℝ) 1, K (s, t) :=
          lintegral_mono_set (fun s hs => ⟨hs.1, lt_of_lt_of_le hs.2 ha_le1⟩)
  rw [lintegral_Ioo_rpow_neg_inv_conjExp hp ha_nn] at hinner_ge
  rw [hA_eq, ENNReal.ofReal_rpow_of_nonneg ha_nn (by positivity),
    ← ENNReal.ofReal_mul hp0.le]
  exact hinner_ge

/-- A bounded measurable function is differentiated a.e. by any density basis `B`. -/
private lemma differentiates_of_bounded {d : ℕ} {B : Set (Set (Euc d))}
    (hB_dens : IsDensityBasis d B)
    {g : Euc d → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M) :
    Differentiates d B g := by
  -- Helper: finite linear combinations of measurable indicators are differentiated a.e.
  have hdiff_lincomb : ∀ (n : ℕ) (c : Fin n → ℝ) (E : Fin n → Set (Euc d)),
      (∀ i, MeasurableSet (E i)) →
      Differentiates d B (fun x => ∑ i : Fin n, c i * (E i).indicator (fun _ => (1 : ℝ)) x) := by
    intro n c E hE
    have hae : ∀ᵐ z ∂(volume : Measure (Euc d)), ∀ i : Fin n,
        ∀ ε > 0, ∃ δ > 0, ∀ R ∈ B, z ∈ R → Metric.diam R < δ →
          |setAvg d R ((E i).indicator (fun _ => (1 : ℝ))) - (E i).indicator (fun _ => (1 : ℝ)) z| < ε := by
      rw [ae_all_iff]
      intro i
      exact hB_dens.2 (E i) (hE i)
    filter_upwards [hae] with z hz ε hε
    set W : ℝ := 1 + ∑ i : Fin n, |c i|
    have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one
      (by linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (c i))])
    have hδ_ex : ∀ i : Fin n, ∃ δ > 0, ∀ R ∈ B, z ∈ R → Metric.diam R < δ →
        |setAvg d R ((E i).indicator (fun _ => (1 : ℝ))) - (E i).indicator (fun _ => (1 : ℝ)) z| < ε / W :=
      fun i => hz i (ε / W) (div_pos hε hW_pos)
    choose δ hδ_pos hδ_spec using hδ_ex
    by_cases hn : n = 0
    · subst hn
      refine ⟨1, zero_lt_one, fun R _ _ _ => ?_⟩
      simp [setAvg, hε]
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      set δ₀ := (Finset.univ : Finset (Fin n)).inf' hne δ
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne).mpr fun i _ => hδ_pos i
      refine ⟨δ₀, hδ₀_pos, fun R hRB hzR hdiam => ?_⟩
      have hR_open := (hB_dens.1.1 R hRB).1
      have hR_bdd := (hB_dens.1.1 R hRB).2.1
      have hR_fin : volume R < ⊤ := hR_bdd.measure_lt_top
      have hint_ind : ∀ i : Fin n,
          IntegrableOn (fun x => c i * (E i).indicator (fun _ => (1 : ℝ)) x) R volume := fun i => by
        have h1 : IntegrableOn ((E i).indicator (fun _ => (1 : ℝ))) R volume := by
          refine Integrable.indicator (integrableOn_const hR_fin.ne) (hE i)
        exact h1.const_mul (c i)
      have havg_sum : setAvg d R (fun x => ∑ i : Fin n, c i * (E i).indicator (fun _ => (1 : ℝ)) x) =
          ∑ i : Fin n, c i * setAvg d R ((E i).indicator (fun _ => (1 : ℝ))) := by
        unfold setAvg
        rw [integral_finsetSum _ (fun i _ => hint_ind i), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [integral_const_mul]; ring
      rw [havg_sum, ← Finset.sum_sub_distrib]
      calc |∑ i : Fin n, (c i * setAvg d R ((E i).indicator (fun _ => (1 : ℝ))) -
              c i * (E i).indicator (fun _ => (1 : ℝ)) z)|
          ≤ ∑ i : Fin n, |c i * setAvg d R ((E i).indicator (fun _ => (1 : ℝ))) -
              c i * (E i).indicator (fun _ => (1 : ℝ)) z| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, |c i| * |setAvg d R ((E i).indicator (fun _ => (1 : ℝ))) -
              (E i).indicator (fun _ => (1 : ℝ)) z| := by
            apply Finset.sum_congr rfl; intro i _; rw [← mul_sub, abs_mul]
        _ ≤ ∑ i : Fin n, |c i| * (ε / W) := by
            apply Finset.sum_le_sum; intro i _
            exact mul_le_mul_of_nonneg_left
              (hδ_spec i R hRB hzR (lt_of_lt_of_le hdiam (Finset.inf'_le _ (Finset.mem_univ i)))).le
              (abs_nonneg _)
        _ = (∑ i : Fin n, |c i|) * (ε / W) := (Finset.sum_mul _ _ _).symm
        _ < W * (ε / W) := by
            apply mul_lt_mul_of_pos_right _ (div_pos hε hW_pos)
            dsimp only [W]; linarith
        _ = ε := mul_div_cancel₀ ε hW_pos.ne'
  -- For each k ≥ 1, build uniform simple approximation s_k within 1 / k
  let approx (k : ℕ) : Euc d → ℝ :=
    let N := k + 1
    let step : ℝ := (2 * M + 1) / (N : ℝ)
    fun x => ∑ j : Fin N, (-M + (j.1 : ℝ) * step) *
      {y : Euc d | -M + (j.1 : ℝ) * step ≤ g y ∧
        (if j.1 + 1 = N then g y ≤ M else g y < -M + ((j.1 : ℝ) + 1) * step)}.indicator
        (fun _ => (1 : ℝ)) x
  have happrox_diff : ∀ k : ℕ, Differentiates d B (approx k) := fun k => by
    apply hdiff_lincomb
    intro j
    refine MeasurableSet.inter (measurableSet_le measurable_const hg_meas) ?_
    change MeasurableSet {y : Euc d | if j.1 + 1 = k + 1 then g y ≤ M else g y < -M + ((j.1 : ℝ) + 1) * ((2 * M + 1) / ((k + 1 : ℕ) : ℝ))}
    by_cases hlast : j.1 + 1 = k + 1
    · simp only [hlast, ↓reduceIte]; exact measurableSet_le hg_meas measurable_const
    · simp only [hlast, ↓reduceIte]; exact measurableSet_lt hg_meas measurable_const
  have happrox_close : ∀ (k : ℕ) (x : Euc d), |g x - approx k x| ≤ (2 * M + 1) / ((k : ℝ) + 1) := by
    intro k x
    set N := k + 1
    set step : ℝ := (2 * M + 1) / (N : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hstep_pos : 0 < step := div_pos (by linarith) hN_pos
    have hgx := abs_le.mp (hg_bdd x)
    -- Find unique j ∈ Fin N containing g x
    set idx : ℕ := min (Int.toNat ⌊(g x + M) / step⌋) (N - 1)
    have hidx_lt : idx < N := by dsimp [idx]; omega
    let j₀ : Fin N := ⟨idx, hidx_lt⟩
    have hfl_nn : 0 ≤ ⌊(g x + M) / step⌋ := Int.floor_nonneg.mpr (div_nonneg (by linarith) hstep_pos.le)
    have hfl_lt : ⌊(g x + M) / step⌋ < (N : ℤ) := by
      rw [Int.floor_lt]
      have h1 : g x + M < 2 * M + 1 := by linarith
      have h2 : (N : ℝ) * step = 2 * M + 1 := mul_div_cancel₀ _ hN_pos.ne'
      rw [div_lt_iff₀ hstep_pos]; push_cast; linarith
    have hidx_eq : (idx : ℝ) = (⌊(g x + M) / step⌋ : ℝ) := by
      dsimp only [idx]
      have hle : Int.toNat ⌊(g x + M) / step⌋ ≤ N - 1 := by omega
      rw [min_eq_left hle]
      exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hj₀_lo : -M + (j₀.1 : ℝ) * step ≤ g x := by
      have := (le_div_iff₀ hstep_pos).mp (Int.floor_le ((g x + M) / step))
      change -M + (idx : ℝ) * step ≤ g x; rw [hidx_eq]; linarith
    have hj₀_hi : g x < -M + ((j₀.1 : ℝ) + 1) * step := by
      have := (div_lt_iff₀ hstep_pos).mp (Int.lt_floor_add_one ((g x + M) / step))
      change g x < -M + ((idx : ℝ) + 1) * step; rw [hidx_eq]; linarith
    have hj₀_mem : x ∈ {y : Euc d | -M + (j₀.1 : ℝ) * step ≤ g y ∧
        (if j₀.1 + 1 = N then g y ≤ M else g y < -M + ((j₀.1 : ℝ) + 1) * step)} := by
      refine ⟨hj₀_lo, ?_⟩
      by_cases hlast : j₀.1 + 1 = N
      · simp only [hlast, ↓reduceIte]; exact hgx.2
      · simp only [hlast, ↓reduceIte]; exact hj₀_hi
    have hother : ∀ j : Fin N, j ≠ j₀ →
        x ∉ {y : Euc d | -M + (j.1 : ℝ) * step ≤ g y ∧
           (if j.1 + 1 = N then g y ≤ M else g y < -M + ((j.1 : ℝ) + 1) * step)} := by
      intro j hne ⟨h1, h2⟩
      have hval_ne : j.1 ≠ j₀.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hnotN : j.1 + 1 ≠ N := by have := j₀.2; omega
        simp only [hnotN, ↓reduceIte] at h2
        have hle : (j.1 : ℝ) + 1 ≤ (j₀.1 : ℝ) := by exact_mod_cast hlt
        nlinarith
      · have hle : (j₀.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hgt
        nlinarith
    have hval : approx k x = -M + (j₀.1 : ℝ) * step := by
      change ∑ j : Fin N, (-M + (j.1 : ℝ) * step) *
        {y : Euc d | -M + (j.1 : ℝ) * step ≤ g y ∧
          (if j.1 + 1 = N then g y ≤ M else g y < -M + ((j.1 : ℝ) + 1) * step)}.indicator
          (fun _ => (1 : ℝ)) x = _
      rw [Finset.sum_eq_single j₀]
      · rw [Set.indicator_of_mem hj₀_mem, mul_one]
      · intro j _ hne; rw [Set.indicator_of_notMem (hother j hne), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hval, abs_le]
    have hN_cast : ((k : ℝ) + 1) = (N : ℝ) := by push_cast [N]; rfl
    rw [hN_cast]
    exact ⟨by linarith, by linarith⟩
  have hae : ∀ᵐ z ∂(volume : Measure (Euc d)), ∀ k : ℕ,
      ∀ ε > 0, ∃ δ > 0, ∀ R ∈ B, z ∈ R → Metric.diam R < δ →
        |setAvg d R (approx k) - approx k z| < ε := by
    rw [ae_all_iff]; exact happrox_diff
  filter_upwards [hae] with z hz ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * M + 1) / (ε / 3))
  have hstep_lt : (2 * M + 1) / ((k : ℝ) + 1) < ε / 3 := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 2 * M + 1 < (k : ℝ) * (ε / 3) := (div_lt_iff₀ (by linarith)).mp hk
    nlinarith
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hz k (ε / 3) (by linarith)
  refine ⟨δ, hδ_pos, fun R hRB hzR hdiam => ?_⟩
  have hR_open := (hB_dens.1.1 R hRB).1
  have hR_bdd := (hB_dens.1.1 R hRB).2.1
  have hR_ne := (hB_dens.1.1 R hRB).2.2
  have hR_pos : 0 < volume R := hR_open.measure_pos volume hR_ne
  have hR_fin : volume R < ⊤ := hR_bdd.measure_lt_top
  have hR_toReal_pos : 0 < (volume R).toReal := ENNReal.toReal_pos hR_pos.ne' hR_fin.ne
  have hg_int : IntegrableOn g R volume :=
    IntegrableOn.of_bound hR_fin hg_meas.aestronglyMeasurable M (ae_of_all _ fun x => by simpa using hg_bdd x)
  have happrox_meas : Measurable (approx k) := by
    dsimp only [approx]
    refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
    refine measurable_const.indicator ?_
    refine MeasurableSet.inter (measurableSet_le measurable_const hg_meas) ?_
    change MeasurableSet {y : Euc d | if j.1 + 1 = k + 1 then g y ≤ M else g y < -M + ((j.1 : ℝ) + 1) * ((2 * M + 1) / ((k + 1 : ℕ) : ℝ))}
    by_cases hlast : j.1 + 1 = k + 1
    · simp only [hlast, ↓reduceIte]; exact measurableSet_le hg_meas measurable_const
    · simp only [hlast, ↓reduceIte]; exact measurableSet_lt hg_meas measurable_const
  have happrox_int : IntegrableOn (approx k) R volume := by
    refine IntegrableOn.of_bound hR_fin happrox_meas.aestronglyMeasurable (M + (2 * M + 1)) (ae_of_all _ fun x => ?_)
    have h1 := happrox_close k x
    have h2 : (2 * M + 1) / ((k : ℝ) + 1) ≤ 2 * M + 1 :=
      div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [Real.norm_eq_abs]
    have h3 := abs_sub_abs_le_abs_sub (approx k x) (g x)
    rw [abs_sub_comm] at h3
    linarith [hg_bdd x]
  have havg_diff : |setAvg d R g - setAvg d R (approx k)| ≤ (2 * M + 1) / ((k : ℝ) + 1) := by
    unfold setAvg
    rw [← mul_sub, ← integral_sub hg_int happrox_int, abs_mul,
      abs_of_pos (inv_pos.mpr hR_toReal_pos)]
    calc (volume R).toReal⁻¹ * |∫ x in R, (g x - approx k x)|
        ≤ (volume R).toReal⁻¹ * ∫ x in R, |g x - approx k x| :=
          mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (inv_nonneg.mpr hR_toReal_pos.le)
      _ ≤ (volume R).toReal⁻¹ * ∫ _x in R, ((2 * M + 1) / ((k : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hR_toReal_pos.le)
          exact integral_mono (hg_int.sub happrox_int).abs (integrableOn_const hR_fin.ne)
            (fun x => happrox_close k x)
      _ = (2 * M + 1) / ((k : ℝ) + 1) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, ← mul_assoc,
            inv_mul_cancel₀ hR_toReal_pos.ne', one_mul]
  have h1 := hδ_spec R hRB hzR hdiam
  have h2 := happrox_close k z
  calc |setAvg d R g - g z|
      = |(setAvg d R g - setAvg d R (approx k)) + (setAvg d R (approx k) - approx k z) +
          (approx k z - g z)| := by ring_nf
    _ ≤ |setAvg d R g - setAvg d R (approx k)| + |setAvg d R (approx k) - approx k z| +
          |approx k z - g z| := by
        have htri1 := abs_add_le ((setAvg d R g - setAvg d R (approx k)) + (setAvg d R (approx k) - approx k z))
          (approx k z - g z)
        have htri2 := abs_add_le (setAvg d R g - setAvg d R (approx k)) (setAvg d R (approx k) - approx k z)
        linarith
    _ = |setAvg d R g - setAvg d R (approx k)| + |setAvg d R (approx k) - approx k z| +
          |g z - approx k z| := by rw [abs_sub_comm (approx k z) (g z)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Proposition 10.1 (Differentiation of `L^{p,1}`, proved).** -/
theorem prop_10_1_pos_diff_proved
    (d : ℕ) [NeZero d] (p : ℝ) (hp : 1 < p)
    (B : Set (Set (Euc d)))
    (hB_dens : IsDensityBasis d B) (hB_rwt : HasRestrictedWeakType d B p)
    (h : ℝ → ℝ) (hh : IsValidProfile h) (hL : lorentzL p h < ⊤)
    (f : Euc d → ℝ) (hf_meas : Measurable f)
    (hf_supp : ∀ x, x ∉ unitCube d → f x = 0)
    (hf_dist : HasDistOnQ d f h) :
    Differentiates d B f := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < conjExp p := lt_trans zero_lt_one (conjExp_gt_one hp)
  have hid := conjExp_identities hp
  have hB_open : ∀ R ∈ B, IsOpen R := fun R hR => (hB_dens.1.1 R hR).1
  rcases hB_rwt with ⟨C, hC_pos, hRWT⟩
  set C' : ℝ := C ^ (1 / p) * conjExp p
  have hC'_pos : 0 < C' := mul_pos (Real.rpow_pos_of_pos hC_pos _) hq0
  -- Step 1: f is integrable on ℝ^d (by HasDistOnQ and IntegrableOn h (Ioo 0 1))
  let h0 : ℝ → ℝ := fun s => if 0 < s ∧ s < 1 then h s else 0
  have hh0_meas : Measurable h0 := measurable_profile_zeroExt hh
  have hh0_nn : ∀ s, 0 ≤ h0 s := fun s => by
    dsimp [h0]
    by_cases hs : 0 < s ∧ s < 1
    · simp only [hs.1, hs.2, and_self, ↓reduceIte]; exact hh.1 s hs
    · simp only [hs, ↓reduceIte]; exact le_rfl
  have hf_abs_meas : Measurable (fun x : Euc d => |f x|) := continuous_abs.measurable.comp hf_meas
  have hf_int : Integrable f volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    show ∫⁻ x, ‖f x‖ₑ < ⊤
    simp_rw [Real.enorm_eq_ofReal_abs]
    rw [lintegral_eq_lintegral_meas_lt volume (ae_of_all _ fun _ => abs_nonneg _) hf_abs_meas.aemeasurable]
    have hdist_eq : Set.EqOn
        (fun t : ℝ => volume {x : Euc d | t < |f x|})
        (fun t : ℝ => volume {s : ℝ | t < h0 s}) (Set.Ioi (0 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := ht
      have h1 : {x : Euc d | t < |f x|} = {x ∈ unitCube d | t < |f x|} := by
        ext x; simp only [Set.mem_ofPred_eq]
        constructor
        · intro hlt; refine ⟨?_, hlt⟩
          by_contra hnot; rw [hf_supp x hnot, abs_zero] at hlt; linarith
        · exact fun h => h.2
      have h2 : {s : ℝ | t < h0 s} = {s ∈ Set.Ioo (0 : ℝ) 1 | t < h s} := by
        ext s; simp only [Set.mem_ofPred_eq, h0]
        by_cases hs : 0 < s ∧ s < 1
        · simp [hs]
        · simp only [hs, ↓reduceIte, Set.mem_Ioo, false_and, iff_false, not_lt]; exact ht0.le
      change volume {x : Euc d | t < |f x|} = volume {s : ℝ | t < h0 s}
      rw [h1, h2, hf_dist t ht0.le]
    rw [setLIntegral_congr_fun measurableSet_Ioi hdist_eq,
      ← lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hh0_nn) hh0_meas.aemeasurable]
    have hh0_supp : ∫⁻ s : ℝ, ENNReal.ofReal (h0 s) = ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) := by
      have hfn : (fun s : ℝ => ENNReal.ofReal (h0 s)) =
          (Set.Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (h s)) := by
        ext s; dsimp only [h0]
        by_cases hs : 0 < s ∧ s < 1
        · simp [Set.mem_Ioo, hs]
        · simp [Set.mem_Ioo, hs]
      rw [hfn, lintegral_indicator measurableSet_Ioo]
    rw [hh0_supp]
    have hh_fin : ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal |h s| < ⊤ := by
      have hfin := hh.2.2.2
      unfold HasFiniteIntegral at hfin
      simpa only [Real.enorm_eq_ofReal_abs] using hfin
    refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun s hs => ?_)) hh_fin
    rw [abs_of_nonneg (hh.1 s hs)]
  -- Step 2: Lorentz tail integral A_N := ∫⁻ t in Ioi N, (volume {|f| > t})^(1/p) → 0
  let μf : ℝ → ℝ≥0∞ := fun t => (volume {z : Euc d | t < |f z|}) ^ (1 / p)
  have hμf_meas : Measurable μf := measurable_of_antitone_ennreal fun t₁ t₂ h12 =>
    ENNReal.rpow_le_rpow (measure_mono fun z hz => lt_of_le_of_lt h12 hz) (by positivity)
  have hμf_fin : ∫⁻ t in Set.Ioi (0 : ℝ), μf t < ⊤ := by
    have hbound := lorentzL_ge_lintegral_dist hp hh hf_supp hf_dist
    have hlt : ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ), μf t < ⊤ := lt_of_le_of_lt hbound hL
    by_contra htop
    have heq : ∫⁻ t in Set.Ioi (0 : ℝ), μf t = ⊤ := top_le_iff.mp (not_lt.mp htop)
    rw [heq, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp0).ne'] at hlt
    exact lt_irrefl ⊤ hlt
  have htail_tendsto : Tendsto (fun N : ℕ => ∫⁻ t in Set.Ioi (N : ℝ), μf t) atTop (𝓝 0) := by
    have hfn_eq : ∀ N : ℕ, ∫⁻ t in Set.Ioi (N : ℝ), μf t =
        ∫⁻ t in Set.Ioi (0 : ℝ), (Set.Ioi (N : ℝ)).indicator μf t := fun N => by
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      have hset : Set.Ioi (N : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ioi (N : ℝ) := by
        ext t; exact ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_lt (Nat.cast_nonneg N) h⟩⟩
      rw [hset]
    simp_rw [hfn_eq]
    rw [← lintegral_zero (μ := volume.restrict (Set.Ioi (0 : ℝ)))]
    refine tendsto_lintegral_of_dominated_convergence μf
      (fun N => hμf_meas.indicator measurableSet_Ioi)
      (fun N => ae_of_all _ fun t => Set.indicator_le_self _ _ t)
      hμf_fin.ne ?_
    filter_upwards with t
    have hev : ∀ᶠ N : ℕ in atTop, (Set.Ioi (N : ℝ)).indicator μf t = 0 := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt t
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
      have hnot : t ∉ Set.Ioi (N : ℝ) := not_lt.mpr (le_trans hN₀.le (by exact_mod_cast hN))
      exact Set.indicator_of_notMem hnot _
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  -- Step 3: For each N, f_N := max (|f| - N) 0 satisfies M_B f_N → 0 in measure
  let fN (N : ℕ) : Euc d → ℝ := fun x => max (|f x| - (N : ℝ)) 0
  have hmaxOp_tail_le : ∀ (N : ℕ) (z : Euc d),
      maxOp d B (fN N) z ≤
        ∫⁻ t in Set.Ioi (N : ℝ), maxOp d B ({y : Euc d | t < |f y|}.indicator (fun _ => (1 : ℝ))) z := by
    intro N z
    unfold maxOp
    refine iSup₂_le fun R hRB => iSup_le fun hzR => ?_
    have hR_open := (hB_dens.1.1 R hRB).1
    have hR_bdd := (hB_dens.1.1 R hRB).2.1
    have hR_ne := (hB_dens.1.1 R hRB).2.2
    have hR_pos : 0 < volume R := hR_open.measure_pos volume hR_ne
    have hR_fin : volume R < ⊤ := hR_bdd.measure_lt_top
    unfold lavg
    -- Layer-cake for fN N on R: ∫⁻ x in R, ofReal |fN N x| = ∫⁻ t in Ioi N, volume (R ∩ {t < |f|})
    let J : Euc d × ℝ → ℝ≥0∞ := fun xt => if xt.2 < |f xt.1| then 1 else 0
    have hJ_meas : Measurable J :=
      Measurable.ite (measurableSet_lt measurable_snd (hf_abs_meas.comp measurable_fst))
        measurable_const measurable_const
    have hnum_eq : ∫⁻ x in R, ENNReal.ofReal |fN N x| =
        ∫⁻ t in Set.Ioi (N : ℝ), ∫⁻ x in R, ENNReal.ofReal |({y : Euc d | t < |f y|}.indicator (fun _ => (1 : ℝ))) x| := by
      have hpt : ∀ x : Euc d, ENNReal.ofReal |fN N x| = ∫⁻ t in Set.Ioi (N : ℝ), J (x, t) := by
        intro x
        have hnn : 0 ≤ fN N x := le_max_right _ _
        rw [abs_of_nonneg hnn]
        have hfn : (fun t : ℝ => J (x, t)) = (Set.Iio |f x|).indicator (fun _ => (1 : ℝ≥0∞)) := by
          ext t; dsimp only [J]; by_cases h : t < |f x| <;> simp [h]
        rw [hfn, lintegral_indicator measurableSet_Iio, setLIntegral_const, one_mul,
          Measure.restrict_apply measurableSet_Iio]
        have hinter : Set.Iio |f x| ∩ Set.Ioi (N : ℝ) = Set.Ioo (N : ℝ) |f x| := by
          ext t; simp [and_comm]
        rw [hinter, Real.volume_Ioo]
        dsimp only [fN]
        by_cases hle : |f x| - (N : ℝ) ≤ 0
        · rw [max_eq_right hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
        · rw [max_eq_left (not_le.mp hle).le]
      simp_rw [hpt]
      rw [lintegral_lintegral_swap hJ_meas.aemeasurable]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t _
      apply setLIntegral_congr_fun hR_open.measurableSet
      intro x _
      dsimp only [J]; by_cases hx : t < |f x| <;> simp [hx]
    rw [hnum_eq, ENNReal.div_eq_inv_mul, ← lintegral_const_mul _ (by
      have h1 : Measurable (fun t : ℝ => ∫⁻ x in R, J (x, t)) :=
        hJ_meas.lintegral_prod_left'
      have heq : (fun t : ℝ => ∫⁻ x in R, ENNReal.ofReal |({y : Euc d | t < |f y|}.indicator (fun _ => (1 : ℝ))) x|) =
          (fun t : ℝ => ∫⁻ x in R, J (x, t)) := by
        ext t; apply setLIntegral_congr_fun hR_open.measurableSet; intro x _
        dsimp only [J]; by_cases hx : t < |f x| <;> simp [hx]
      rw [heq]; exact h1)]
    apply setLIntegral_mono_ae' measurableSet_Ioi
    filter_upwards with t _
    rw [← ENNReal.div_eq_inv_mul]
    exact le_iSup_of_le R (le_iSup_of_le hRB (le_iSup_of_le hzR le_rfl))
  have hmaxOp_in_meas : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ => volume {z : Euc d | ENNReal.ofReal ε < maxOp d B (fN N) z}) atTop (𝓝 0) := by
    intro ε hε
    have hbound_N : ∀ N : ℕ,
        volume {z : Euc d | ENNReal.ofReal ε < maxOp d B (fN N) z} ≤
          (ENNReal.ofReal (C' / ε) * ∫⁻ t in Set.Ioi (N : ℝ), μf t) ^ p := by
      intro N
      set S := {z : Euc d | ENNReal.ofReal ε < maxOp d B (fN N) z}
      have hS_meas : MeasurableSet S := measurableSet_lt measurable_const (measurable_maxOp hB_open _)
      let Gk (k : ℕ) : Set (Euc d) := Metric.ball (0 : Euc d) (k : ℝ) ∩ S
      have hGk_mono : Monotone Gk := fun k₁ k₂ h12 =>
        Set.inter_subset_inter_left S (Metric.ball_subset_ball (by exact_mod_cast h12))
      have hGk_union : (⋃ k : ℕ, Gk k) = S := by
        ext z; simp only [Set.mem_iUnion, Gk, Set.mem_inter_iff, Metric.mem_ball]
        constructor
        · rintro ⟨_, _, hzS⟩; exact hzS
        · intro hzS; obtain ⟨k, hk⟩ := exists_nat_gt (dist z 0); exact ⟨k, hk, hzS⟩
      rw [← hGk_union, hGk_mono.measure_iUnion]
      refine iSup_le fun k => ?_
      have hGk_meas : MeasurableSet (Gk k) := Metric.isOpen_ball.measurableSet.inter hS_meas
      have hGk_fin : volume (Gk k) < ⊤ :=
        lt_of_le_of_lt (measure_mono Set.inter_subset_left) Metric.isBounded_ball.measure_lt_top
      by_cases hGk0 : volume (Gk k) = 0
      · rw [hGk0]; exact zero_le
      -- Tonelli on Gk k × Ioi N
      have hmarkov : ENNReal.ofReal ε * volume (Gk k) ≤
          ENNReal.ofReal C' * (volume (Gk k)) ^ (1 / conjExp p) * ∫⁻ t in Set.Ioi (N : ℝ), μf t := by
        calc ENNReal.ofReal ε * volume (Gk k)
            = ∫⁻ _z in Gk k, ENNReal.ofReal ε := by rw [setLIntegral_const]
          _ ≤ ∫⁻ z in Gk k, maxOp d B (fN N) z :=
              setLIntegral_mono_ae' hGk_meas (ae_of_all _ fun z hz => (hz.2).le)
          _ ≤ ∫⁻ z in Gk k, ∫⁻ t in Set.Ioi (N : ℝ),
                maxOp d B ({y : Euc d | t < |f y|}.indicator (fun _ => (1 : ℝ))) z :=
              lintegral_mono (hmaxOp_tail_le N)
          _ = ∫⁻ t in Set.Ioi (N : ℝ), ∫⁻ z in Gk k,
                maxOp d B ({y : Euc d | t < |f y|}.indicator (fun _ => (1 : ℝ))) z :=
              lintegral_lintegral_swap (measurable_maxOp_superlevel hB_open hf_meas).aemeasurable
          _ ≤ ∫⁻ t in Set.Ioi (N : ℝ),
                ENNReal.ofReal C' * (volume (Gk k)) ^ (1 / conjExp p) * μf t := by
              apply setLIntegral_mono_ae' measurableSet_Ioi
              filter_upwards with t ht
              have hEt_meas : MeasurableSet {y : Euc d | t < |f y|} :=
                measurableSet_lt measurable_const hf_abs_meas
              have hEt_fin : volume {y : Euc d | t < |f y|} < ⊤ := by
                have hsub : {y : Euc d | t < |f y|} ⊆ unitCube d := fun y hy => by
                  have hy' : t < |f y| := hy
                  by_contra hnot; rw [hf_supp y hnot, abs_zero] at hy'
                  have ht_pos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg N) (Set.mem_Ioi.mp ht)
                  linarith
                exact lt_of_le_of_lt (measure_mono hsub) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
              exact lintegral_maxOp_indicator_le hp hB_open hC_pos hRWT hEt_meas hEt_fin hGk_meas hGk_fin
          _ = ENNReal.ofReal C' * (volume (Gk k)) ^ (1 / conjExp p) * ∫⁻ t in Set.Ioi (N : ℝ), μf t :=
              lintegral_const_mul _ hμf_meas
      -- Divide by (volume (Gk k))^(1/q) and raise to power p
      set g := (volume (Gk k)).toReal
      have hg_pos : 0 < g := ENNReal.toReal_pos hGk0 hGk_fin.ne
      have hGk_eq : volume (Gk k) = ENNReal.ofReal g := (ENNReal.ofReal_toReal hGk_fin.ne).symm
      set A := ∫⁻ t in Set.Ioi (N : ℝ), μf t
      have hA_fin : A < ⊤ :=
        lt_of_le_of_lt (lintegral_mono_set fun t (ht : (N : ℝ) < t) => lt_of_le_of_lt (Nat.cast_nonneg N) ht) hμf_fin
      set a := A.toReal
      have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
      have hA_eq : A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hA_fin.ne).symm
      rw [hGk_eq, hA_eq] at hmarkov ⊢
      rw [← ENNReal.ofReal_mul hε.le, ENNReal.ofReal_rpow_of_pos hg_pos,
        ← ENNReal.ofReal_mul hC'_pos.le, ← ENNReal.ofReal_mul (by positivity)] at hmarkov
      have hreal : ε * g ≤ C' * g ^ (1 / conjExp p) * a :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmarkov
      have hgp_le : g ^ (1 / p) ≤ (C' / ε) * a := by
        have hg_prod : g = g ^ (1 / conjExp p) * g ^ (1 / p) := by
          rw [← Real.rpow_add hg_pos, add_comm, hid.1, Real.rpow_one]
        have hgq_pos : 0 < g ^ (1 / conjExp p) := Real.rpow_pos_of_pos hg_pos _
        have hreal' : ε * (g ^ (1 / conjExp p) * g ^ (1 / p)) ≤ C' * g ^ (1 / conjExp p) * a := by
          rwa [← hg_prod]
        have h1 : ε * g ^ (1 / p) ≤ C' * a := by
          have : g ^ (1 / conjExp p) * (ε * g ^ (1 / p)) ≤ g ^ (1 / conjExp p) * (C' * a) := by linarith
          exact le_of_mul_le_mul_left this hgq_pos
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
      have hg_le : g ≤ ((C' / ε) * a) ^ p := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hg_pos.le _) hgp_le hp0.le
        rw [← Real.rpow_mul hg_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one] at h1
        exact h1
      rw [← ENNReal.ofReal_mul (div_nonneg hC'_pos.le hε.le),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (div_nonneg hC'_pos.le hε.le) ha_nn) hp0.le]
      exact ENNReal.ofReal_le_ofReal hg_le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hbound_N
    have hmul : Tendsto (fun N : ℕ => ENNReal.ofReal (C' / ε) * ∫⁻ t in Set.Ioi (N : ℝ), μf t) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul htail_tendsto (a := ENNReal.ofReal (C' / ε)) (Or.inr ENNReal.ofReal_ne_top)
      simpa using this
    have hrpow : Tendsto (fun N : ℕ => (ENNReal.ofReal (C' / ε) * ∫⁻ t in Set.Ioi (N : ℝ), μf t) ^ p) atTop (𝓝 ((0 : ℝ≥0∞) ^ p)) :=
      (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hmul
    rwa [ENNReal.zero_rpow_of_pos hp0] at hrpow
  -- Step 4: Truncation f = g_N + r_N, where g_N is bounded and |r_N| = f_N
  let gN (N : ℕ) : Euc d → ℝ := fun x => max (-(N : ℝ)) (min (N : ℝ) (f x))
  let rN (N : ℕ) : Euc d → ℝ := fun x => f x - gN N x
  have hgN_meas : ∀ N, Measurable (gN N) := fun N =>
    measurable_const.max (measurable_const.min hf_meas)
  have hgN_bdd : ∀ N x, |gN N x| ≤ (N : ℝ) := fun N x => by
    dsimp only [gN]; rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) (min_le_left _ _)
  have hrN_abs : ∀ N x, |rN N x| = fN N x := fun N x => by
    dsimp only [rN, gN, fN]
    by_cases h1 : (N : ℝ) ≤ f x
    · have hnn : 0 ≤ f x := le_trans (Nat.cast_nonneg N) h1
      rw [min_eq_left h1, max_eq_right (by linarith : -(N : ℝ) ≤ (N : ℝ)),
        abs_of_nonneg (by linarith), abs_of_nonneg hnn, max_eq_left (by linarith)]
    · by_cases h2 : f x ≤ -(N : ℝ)
      · have hnp : f x ≤ 0 := le_trans h2 (by linarith [Nat.cast_nonneg (α := ℝ) N])
        rw [min_eq_right (by linarith), max_eq_left h2, abs_of_nonpos (by linarith),
          abs_of_nonpos hnp, max_eq_left (by linarith)]
        ring
      · push Not at h1 h2
        rw [min_eq_right h1.le, max_eq_right h2.le, sub_self, abs_zero]
        have habs : |f x| ≤ (N : ℝ) := abs_le.mpr ⟨h2.le, h1.le⟩
        rw [max_eq_right (by linarith)]
  have hgN_diff : ∀ N : ℕ, Differentiates d B (gN N) := fun N =>
    differentiates_of_bounded hB_dens (hgN_meas N) (Nat.cast_nonneg N) (hgN_bdd N)
  -- Almost every z differentiates every gN N
  set Good : Set (Euc d) :=
    {z : Euc d | ∀ N : ℕ, ∀ ε > 0, ∃ δ > 0, ∀ R ∈ B, z ∈ R → Metric.diam R < δ →
      |setAvg d R (gN N) - gN N z| < ε}
  have hGood_compl : volume Goodᶜ = 0 := by
    have hcompl : Goodᶜ = ⋃ N : ℕ, {z : Euc d | ¬ ∀ ε > 0, ∃ δ > 0, ∀ R ∈ B, z ∈ R → Metric.diam R < δ →
        |setAvg d R (gN N) - gN N z| < ε} := by
      ext z; simp [Good]
    rw [hcompl]
    exact measure_iUnion_null fun N => hgN_diff N
  -- For any fixed ε > 0, the bad set has measure zero
  have hBad_zero : ∀ ε : ℝ, 0 < ε →
      volume {z : Euc d | ¬ ∃ δ > 0, ∀ R ∈ B, z ∈ R → Metric.diam R < δ →
        |setAvg d R f - f z| < ε} = 0 := by
    intro ε hε
    set Bad := {z : Euc d | ¬ ∃ δ > 0, ∀ R ∈ B, z ∈ R → Metric.diam R < δ → |setAvg d R f - f z| < ε}
    have hsub_N : ∀ N : ℕ, Bad ∩ Good ⊆
        {z : Euc d | ENNReal.ofReal (ε / 3) < maxOp d B (fN N) z} ∪
        {z : Euc d | ε / 3 < fN N z} := by
      intro N z ⟨hzBad, hzGood⟩
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hM_le : maxOp d B (fN N) z ≤ ENNReal.ofReal (ε / 3) := not_lt.mp hnot.1
      have hfN_le : fN N z ≤ ε / 3 := not_lt.mp hnot.2
      obtain ⟨δ, hδ_pos, hδ_spec⟩ := hzGood N (ε / 3) (by linarith)
      apply hzBad
      refine ⟨δ, hδ_pos, fun R hRB hzR hdiam => ?_⟩
      have hR_open := (hB_dens.1.1 R hRB).1
      have hR_bdd := (hB_dens.1.1 R hRB).2.1
      have hR_ne := (hB_dens.1.1 R hRB).2.2
      have hR_pos : 0 < volume R := hR_open.measure_pos volume hR_ne
      have hR_fin : volume R < ⊤ := hR_bdd.measure_lt_top
      have hR_toReal_pos : 0 < (volume R).toReal := ENNReal.toReal_pos hR_pos.ne' hR_fin.ne
      have hgN_int : IntegrableOn (gN N) R volume :=
        IntegrableOn.of_bound hR_fin (hgN_meas N).aestronglyMeasurable (N : ℝ)
          (ae_of_all _ fun x => by simpa using hgN_bdd N x)
      have hf_int_R : IntegrableOn f R volume := hf_int.integrableOn
      have hrN_int : IntegrableOn (rN N) R volume := hf_int_R.sub hgN_int
      have havg_split : setAvg d R f = setAvg d R (gN N) + setAvg d R (rN N) := by
        unfold setAvg
        have hEq : (fun x => gN N x + rN N x) = f := by ext x; dsimp [rN]; ring
        rw [← mul_add, ← integral_add hgN_int hrN_int, hEq]
      have hrN_avg_le : |setAvg d R (rN N)| ≤ ε / 3 := by
        have h1 : ENNReal.ofReal |setAvg d R (rN N)| ≤ maxOp d B (fN N) z := by
          have h2 : |setAvg d R (rN N)| ≤ (volume R).toReal⁻¹ * ∫ x in R, |rN N x| := by
            unfold setAvg
            rw [abs_mul, abs_of_pos (inv_pos.mpr hR_toReal_pos)]
            exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hR_toReal_pos.le)
          calc ENNReal.ofReal |setAvg d R (rN N)|
              ≤ ENNReal.ofReal ((volume R).toReal⁻¹ * ∫ x in R, |rN N x|) := ENNReal.ofReal_le_ofReal h2
            _ = ENNReal.ofReal ((volume R).toReal⁻¹) * ENNReal.ofReal (∫ x in R, |rN N x|) :=
                ENNReal.ofReal_mul (inv_nonneg.mpr hR_toReal_pos.le)
            _ = (volume R)⁻¹ * ∫⁻ x in R, ENNReal.ofReal |rN N x| := by
                rw [ENNReal.ofReal_inv_of_pos hR_toReal_pos, ENNReal.ofReal_toReal hR_fin.ne,
                  ofReal_integral_eq_lintegral_ofReal hrN_int.abs (ae_of_all _ fun _ => abs_nonneg _)]
            _ = lavg d R (fun x => ENNReal.ofReal |fN N x|) := by
                unfold lavg; rw [ENNReal.div_eq_inv_mul]
                congr 1; apply setLIntegral_congr_fun hR_open.measurableSet
                intro x _; change ENNReal.ofReal |rN N x| = ENNReal.ofReal |fN N x|
                rw [hrN_abs N x, abs_of_nonneg (le_max_right _ _)]
            _ ≤ maxOp d B (fN N) z := le_iSup_of_le R (le_iSup_of_le hRB (le_iSup_of_le hzR le_rfl))
        exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp (le_trans h1 hM_le)
      have h1 := hδ_spec R hRB hzR hdiam
      have h2 : |rN N z| ≤ ε / 3 := by rw [hrN_abs]; exact hfN_le
      have hfz : f z = gN N z + rN N z := by dsimp [rN]; ring
      rw [havg_split, hfz]
      have hdiff_eq : (setAvg d R (gN N) + setAvg d R (rN N)) - (gN N z + rN N z) =
          (setAvg d R (gN N) - gN N z) + setAvg d R (rN N) - rN N z := by ring
      rw [hdiff_eq]
      have htri1 := abs_sub ((setAvg d R (gN N) - gN N z) + setAvg d R (rN N)) (rN N z)
      have htri2 := abs_add_le (setAvg d R (gN N) - gN N z) (setAvg d R (rN N))
      linarith
    have hBad_le_N : ∀ N : ℕ, volume Bad ≤
        volume {z : Euc d | ENNReal.ofReal (ε / 3) < maxOp d B (fN N) z} +
        volume {z : Euc d | (N : ℝ) < |f z|} := by
      intro N
      have hcover : Bad ⊆ (Bad ∩ Good) ∪ Goodᶜ := fun z hz => by
        by_cases hG : z ∈ Good
        · exact Or.inl ⟨hz, hG⟩
        · exact Or.inr hG
      have hfN_sub : {z : Euc d | ε / 3 < fN N z} ⊆ {z : Euc d | (N : ℝ) < |f z|} := by
        intro z hz; simp only [Set.mem_ofPred_eq, fN] at hz ⊢
        have hgt : ε / 3 < |f z| - (N : ℝ) := by
          rcases lt_max_iff.mp hz with h | h
          · exact h
          · linarith
        linarith
      calc volume Bad ≤ volume ((Bad ∩ Good) ∪ Goodᶜ) := measure_mono hcover
        _ ≤ volume (Bad ∩ Good) + volume Goodᶜ := measure_union_le _ _
        _ = volume (Bad ∩ Good) := by rw [hGood_compl, add_zero]
        _ ≤ volume ({z : Euc d | ENNReal.ofReal (ε / 3) < maxOp d B (fN N) z} ∪
              {z : Euc d | ε / 3 < fN N z}) := measure_mono (hsub_N N)
        _ ≤ volume {z : Euc d | ENNReal.ofReal (ε / 3) < maxOp d B (fN N) z} +
              volume {z : Euc d | ε / 3 < fN N z} := measure_union_le _ _
        _ ≤ _ := add_le_add_right (measure_mono hfN_sub) _
    have htail_f : Tendsto (fun N : ℕ => volume {z : Euc d | (N : ℝ) < |f z|}) atTop (𝓝 0) := by
      have hmarkov_f : ∀ N : ℕ, 1 ≤ N →
          volume {z : Euc d | (N : ℝ) < |f z|} ≤
            (ENNReal.ofReal (N : ℝ))⁻¹ * ∫⁻ z, ENNReal.ofReal |f z| := by
        intro N hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hmul_le : ENNReal.ofReal (N : ℝ) * volume {z : Euc d | (N : ℝ) < |f z|} ≤
            ∫⁻ z, ENNReal.ofReal |f z| := by
          calc ENNReal.ofReal (N : ℝ) * volume {z : Euc d | (N : ℝ) < |f z|}
              ≤ ∫⁻ z in {z : Euc d | (N : ℝ) < |f z|}, ENNReal.ofReal |f z| := by
                rw [← setLIntegral_const]
                exact setLIntegral_mono_ae' (measurableSet_lt measurable_const hf_abs_meas)
                  (ae_of_all _ fun z hz => ENNReal.ofReal_le_ofReal hz.le)
            _ ≤ ∫⁻ z, ENNReal.ofReal |f z| := setLIntegral_le_lintegral _ _
        calc volume {z : Euc d | (N : ℝ) < |f z|}
            = (ENNReal.ofReal (N : ℝ))⁻¹ * (ENNReal.ofReal (N : ℝ) * volume {z : Euc d | (N : ℝ) < |f z|}) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hN_pos).ne' ENNReal.ofReal_ne_top,
                one_mul]
          _ ≤ (ENNReal.ofReal (N : ℝ))⁻¹ * ∫⁻ z, ENNReal.ofReal |f z| := by gcongr
      have hint_fin : ∫⁻ z, ENNReal.ofReal |f z| ≠ ⊤ := by
        have hfin := hf_int.2
        unfold HasFiniteIntegral at hfin
        have hlt : ∫⁻ z, ENNReal.ofReal |f z| < ⊤ := by simpa only [Real.enorm_eq_ofReal_abs] using hfin
        exact hlt.ne
      have hinv_zero : Tendsto (fun N : ℕ => (ENNReal.ofReal (N : ℝ))⁻¹) atTop (𝓝 0) := by
        rw [ENNReal.tendsto_atTop_zero]
        intro ε' hε'
        by_cases htop : ε' = ⊤
        · subst htop; exact ⟨0, fun _ _ => le_top⟩
        · have hpos : 0 < ε'.toReal := ENNReal.toReal_pos hε'.ne' htop
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt (ε'.toReal)⁻¹
          refine ⟨max N₀ 1, fun N hN => ?_⟩
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right N₀ 1) hN
          have hN_gt : (ε'.toReal)⁻¹ < (N : ℝ) :=
            lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left N₀ 1) hN)
          have hinv_le : (N : ℝ)⁻¹ ≤ ε'.toReal := by
            rw [inv_le_comm₀ (by linarith) hpos]; exact hN_gt.le
          rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_toReal htop]
          exact ENNReal.ofReal_le_ofReal hinv_le
      have hprod_zero : Tendsto (fun N : ℕ => (ENNReal.ofReal (N : ℝ))⁻¹ * ∫⁻ z, ENNReal.ofReal |f z|) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul_const hinv_zero (Or.inr hint_fin)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_zero
        (Filter.Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact hmarkov_f N hN
    have hrhs_zero : Tendsto (fun N : ℕ =>
        volume {z : Euc d | ENNReal.ofReal (ε / 3) < maxOp d B (fN N) z} +
        volume {z : Euc d | (N : ℝ) < |f z|}) atTop (𝓝 0) := by
      simpa using (hmaxOp_in_meas (ε / 3) (by linarith)).add htail_f
    exact le_antisymm (ge_of_tendsto' hrhs_zero hBad_le_N) zero_le
  -- Countable union over ε = 1 / (k + 1) yields Differentiates d B f
  unfold Differentiates
  rw [ae_iff]
  have hsub : {z : Euc d | ¬ ∀ ε > 0, ∃ δ > 0, ∀ R ∈ B, z ∈ R → Metric.diam R < δ →
      |setAvg d R f - f z| < ε} ⊆
      ⋃ k : ℕ, {z : Euc d | ¬ ∃ δ > 0, ∀ R ∈ B, z ∈ R → Metric.diam R < δ →
        |setAvg d R f - f z| < 1 / ((k : ℝ) + 1)} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, not_forall] at hz
    rcases hz with ⟨ε, hε, hnot⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    intro ⟨δ, hδ_pos, hδ_spec⟩
    exact hnot ⟨δ, hδ_pos, fun R hRB hzR hdiam => lt_trans (hδ_spec R hRB hzR hdiam) hk⟩
  exact measure_mono_null hsub (measure_iUnion_null fun k => hBad_zero (1 / ((k : ℝ) + 1)) (by positivity))

/-! ### Part 5: Proposition 10.2 (Adverse Rearrangement when `ℒ(h) = ∞`) -/

/-- Composition of two homotheties: `(S.comp T).apply x = S.apply (T.apply x)`. -/
private def homothetyComp {d : ℕ} (S T : Homothety d) : Homothety d where
  b := fun j => S.b j + S.L * T.b j
  L := S.L * T.L
  hL := mul_pos S.hL T.hL

private lemma homothetyComp_apply {d : ℕ} (S T : Homothety d) (x : Euc d) :
    (homothetyComp S T).apply x = S.apply (T.apply x) := by
  ext j; unfold homothetyComp Homothety.apply; dsimp only; ring

private lemma diam_homothety_unitCube_le {d : ℕ} (S : Homothety d) :
    Metric.diam (S.apply '' unitCube d) ≤ S.L := by
  apply Metric.diam_le_of_forall_dist_le S.hL.le
  rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
  rw [dist_pi_le_iff S.hL.le]
  intro j
  rw [Real.dist_eq]
  have hEq : S.apply u j - S.apply w j = S.L * (u j - w j) := by unfold Homothety.apply; ring
  rw [hEq, abs_mul, abs_of_pos S.hL]
  have huj : 0 < u j ∧ u j < 1 := hu j (Set.mem_univ j)
  have hwj : 0 < w j ∧ w j < 1 := hw j (Set.mem_univ j)
  have habs : |u j - w j| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [S.hL]

/-- `Int.fract : ℝ → ℝ` is Borel measurable. -/
private lemma measurable_fract' : Measurable (Int.fract : ℝ → ℝ) := by
  have hfl : Measurable (Int.floor : ℝ → ℤ) := fun s _ => by
    have hEq : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ n ∈ s, Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
      ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
      exact ⟨fun h => ⟨⌊x⌋, h, Int.floor_le x, Int.lt_floor_add_one x⟩,
             fun ⟨n, hns, h1, h2⟩ => (Int.floor_eq_iff.mpr ⟨h1, h2⟩).symm ▸ hns⟩
    rw [hEq]
    exact MeasurableSet.biUnion (Set.to_countable s) fun _ _ => measurableSet_Ico
  have hEq : (Int.fract : ℝ → ℝ) = fun x => x - (⌊x⌋ : ℝ) := by ext x; rfl
  rw [hEq]
  exact measurable_id.sub ((measurable_from_top : Measurable ((↑) : ℤ → ℝ)).comp hfl)

/-- Finite union upper bound for Lebesgue integrals. -/
private lemma lintegral_biUnion_finset_le' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (t : ι → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s, t i, f x ∂μ ≤ ∑ i ∈ s, ∫⁻ x in t i, f x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact le_trans (lintegral_union_le _ _ _) (add_le_add_right ih _)

/-- Open dyadic cube of level `e` (side `2^{-e}`) indexed by `c : Fin d → ℕ`. -/
private def dyadCube (d : ℕ) (e : ℕ) (c : Fin d → ℕ) : Set (Euc d) :=
  Set.pi Set.univ (fun j : Fin d =>
    Set.Ioo ((c j : ℝ) * (2 : ℝ) ^ (-(e : ℤ))) (((c j : ℝ) + 1) * (2 : ℝ) ^ (-(e : ℤ))))

private lemma volume_dyadCube (d : ℕ) (e : ℕ) (c : Fin d → ℕ) :
    volume (dyadCube d e c) = ENNReal.ofReal (((2 : ℝ) ^ (-(e : ℤ))) ^ d) := by
  unfold dyadCube
  rw [volume_pi_univ]
  have hterm : ∀ j : Fin d,
      volume (Set.Ioo ((c j : ℝ) * (2 : ℝ) ^ (-(e : ℤ))) (((c j : ℝ) + 1) * (2 : ℝ) ^ (-(e : ℤ)))) =
        ENNReal.ofReal ((2 : ℝ) ^ (-(e : ℤ))) := by
    intro j; rw [Real.volume_Ioo]; congr 1; ring
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- Almost every `z ∈ unitCube d` hits `obsRegion d` in relative `2^{-3i}`-dyadic coordinates
for infinitely many `i ≥ 1`. -/
private lemma ae_infinitely_many_obsRegion {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) :
    ∀ᵐ z ∂((volume : Measure (Euc d)).restrict (unitCube d)),
      ∀ N : ℕ, ∃ i ≥ max N 1,
        (fun j : Fin d => Int.fract (z j * (2 : ℝ) ^ (3 * i))) ∈ obsRegion d := by
  let Egood (i : ℕ) : Set (Euc d) :=
    {z ∈ unitCube d | (fun j : Fin d => Int.fract (z j * (2 : ℝ) ^ (3 * i))) ∈ obsRegion d}
  -- Helper: grid hyperplanes of level e have measure zero
  have hGrid_zero : ∀ e : ℕ,
      volume (⋃ j : Fin d, ⋃ r ∈ Finset.range (2 ^ e + 1),
        {z : Euc d | z j = (r : ℝ) * (2 : ℝ) ^ (-(e : ℤ))}) = 0 := by
    intro e
    apply measure_iUnion_null; intro j
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr ?_
    intro r _
    have heq : {z : Euc d | z j = (r : ℝ) * (2 : ℝ) ^ (-(e : ℤ))} =
        Set.pi Set.univ (fun i : Fin d => if i = j then {(r : ℝ) * (2 : ℝ) ^ (-(e : ℤ))} else Set.univ) := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro h i
        split_ifs with hi
        · subst hi; exact Set.mem_singleton_iff.mpr h
        · exact Set.mem_univ _
      · intro h; simpa using h j
    rw [heq, volume_pi_univ]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  -- The single observation sub-block index in Fin 8^d
  let rObs : Fin d → Fin 8 :=
    if d = 1 then fun _ => ⟨2, by decide⟩
    else fun j => if j = 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
  -- For any N ≥ 1, volume {z ∈ Q | ∀ i ≥ N, z ∉ Egood i} = 0 via dyadic cube induction
  have hbad_zero : ∀ N : ℕ, 1 ≤ N →
      volume {z ∈ unitCube d | ∀ i ≥ N, z ∉ Egood i} = 0 := by
    intro N _hN
    let badK (k : ℕ) : Set (Euc d) :=
      {z ∈ unitCube d | ∀ i ∈ Finset.Ico N (N + k), z ∉ Egood i}
    have hstep : ∀ k : ℕ, ∃ S : Finset (Fin d → ℕ),
        (∀ c ∈ S, ∀ j, c j < 2 ^ (3 * (N + k))) ∧
        (S.card : ℝ) * ((2 : ℝ) ^ (-(3 * (N + k) : ℤ))) ^ d ≤ (1 - (1 / 8 : ℝ) ^ d) ^ k ∧
        volume (badK k \ ⋃ c ∈ S, dyadCube d (3 * (N + k)) c) = 0 := by
      intro k
      induction k with
      | zero =>
        let S0 : Finset (Fin d → ℕ) :=
          Fintype.piFinset (fun _ : Fin d => Finset.range (2 ^ (3 * N)))
        refine ⟨S0, ?_, ?_, ?_⟩
        · intro c hc j; simpa using Finset.mem_range.mp (Fintype.mem_piFinset.mp hc j)
        · have hcard : S0.card = (2 ^ (3 * N)) ^ d := by
            unfold S0; rw [Fintype.card_piFinset]; simp
          simp only [Nat.cast_zero, add_zero, pow_zero]
          rw [hcard, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
          have h1 : (2 : ℝ) ^ (3 * N) * (2 : ℝ) ^ (-(3 * (N : ℤ))) = 1 := by
            rw [← zpow_natCast (2 : ℝ) (3 * N), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            have : ((3 * N : ℕ) : ℤ) + -(3 * (N : ℤ)) = 0 := by push_cast; omega
            rw [this, zpow_zero]
          rw [h1, one_pow]
        · refine measure_mono_null ?_ (hGrid_zero (3 * N))
          intro z ⟨⟨hzQ, _⟩, hnot⟩
          by_contra hzG
          have hoff : ∀ (j : Fin d) (r : ℕ), r ≤ 2 ^ (3 * N) → z j ≠ (r : ℝ) * (2 : ℝ) ^ (-(3 * N : ℤ)) := by
            intro j r hr hEq
            exact hzG (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr (by omega), hEq⟩⟩)
          set c : Fin d → ℕ := fun j => Int.toNat ⌊z j * (2 : ℝ) ^ (3 * N)⌋
          have hc_lt : ∀ j, c j < 2 ^ (3 * N) := fun j => by
            have hzj : 0 < z j ∧ z j < 1 := hzQ j (Set.mem_univ j)
            have hfl_nn : 0 ≤ ⌊z j * (2 : ℝ) ^ (3 * N)⌋ :=
              Int.floor_nonneg.mpr (mul_nonneg hzj.1.le (by positivity))
            have hfl_lt : ⌊z j * (2 : ℝ) ^ (3 * N)⌋ < (2 ^ (3 * N) : ℕ) := by
              rw [Int.floor_lt]; push_cast
              have hpos : (0 : ℝ) < (2 : ℝ) ^ (3 * N) := by positivity
              nlinarith
            dsimp [c]; omega
          have hc_mem : c ∈ S0 := Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (hc_lt j)
          have hz_in : z ∈ dyadCube d (3 * (N + 0)) c := by
            intro j _
            rw [add_zero]
            have hzj : 0 < z j ∧ z j < 1 := hzQ j (Set.mem_univ j)
            have hfl_nn : 0 ≤ ⌊z j * (2 : ℝ) ^ (3 * N)⌋ :=
              Int.floor_nonneg.mpr (mul_nonneg hzj.1.le (by positivity))
            have hc_eq : (c j : ℝ) = (⌊z j * (2 : ℝ) ^ (3 * N)⌋ : ℝ) := by
              dsimp [c]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(3 * N : ℤ)) := by positivity
            have hinv : (2 : ℝ) ^ (3 * N) * (2 : ℝ) ^ (-(3 * N : ℤ)) = 1 := by
              rw [← zpow_natCast (2 : ℝ) (3 * N), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
            have hlo : (c j : ℝ) * (2 : ℝ) ^ (-(3 * N : ℤ)) ≤ z j := by
              rw [hc_eq]
              have hfl := Int.floor_le (z j * (2 : ℝ) ^ (3 * N))
              calc (⌊z j * (2 : ℝ) ^ (3 * N)⌋ : ℝ) * (2 : ℝ) ^ (-(3 * N : ℤ))
                  ≤ (z j * (2 : ℝ) ^ (3 * N)) * (2 : ℝ) ^ (-(3 * N : ℤ)) := mul_le_mul_of_nonneg_right hfl h2pos.le
                _ = z j * ((2 : ℝ) ^ (3 * N) * (2 : ℝ) ^ (-(3 * N : ℤ))) := by ring
                _ = z j := by rw [hinv, mul_one]
            have hhi : z j < ((c j : ℝ) + 1) * (2 : ℝ) ^ (-(3 * N : ℤ)) := by
              rw [hc_eq]
              have hfl := Int.lt_floor_add_one (z j * (2 : ℝ) ^ (3 * N))
              calc z j = z j * ((2 : ℝ) ^ (3 * N) * (2 : ℝ) ^ (-(3 * N : ℤ))) := by rw [hinv, mul_one]
                _ = (z j * (2 : ℝ) ^ (3 * N)) * (2 : ℝ) ^ (-(3 * N : ℤ)) := by ring
                _ < ((⌊z j * (2 : ℝ) ^ (3 * N)⌋ : ℝ) + 1) * (2 : ℝ) ^ (-(3 * N : ℤ)) :=
                    mul_lt_mul_of_pos_right hfl h2pos
            exact ⟨lt_of_le_of_ne hlo (fun hEq => hoff j (c j) (hc_lt j).le hEq.symm), hhi⟩
          exact hnot (Set.mem_iUnion₂.mpr ⟨c, hc_mem, hz_in⟩)
      | succ k ih =>
        rcases ih with ⟨Sk, hSk_lt, hSk_vol, hSk_null⟩
        let Snext : Finset (Fin d → ℕ) :=
          Sk.biUnion (fun c => (Finset.univ.erase rObs).image (fun r j => c j * 8 + (r j).1))
        refine ⟨Snext, ?_, ?_, ?_⟩
        · intro c' hc' j
          rcases Finset.mem_biUnion.mp hc' with ⟨c, hc, hr_img⟩
          rcases Finset.mem_image.mp hr_img with ⟨r, _, rfl⟩
          have h1 := hSk_lt c hc j
          have h2 := (r j).2
          have hpow : 2 ^ (3 * (N + (k + 1))) = 2 ^ (3 * (N + k)) * 8 := by
            have : 3 * (N + (k + 1)) = 3 * (N + k) + 3 := by omega
            rw [this, pow_add]; norm_num
          rw [hpow]; nlinarith
        · have hcard_le : Snext.card ≤ Sk.card * (8 ^ d - 1) := by
            calc Snext.card
                ≤ ∑ c ∈ Sk, ((Finset.univ.erase rObs).image (fun r j => c j * 8 + (r j).1)).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _c ∈ Sk, (Finset.univ.erase rObs).card :=
                  Finset.sum_le_sum fun _ _ => Finset.card_image_le
              _ = Sk.card * (8 ^ d - 1) := by
                  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
                    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          have hpow_step : ((2 : ℝ) ^ (-(3 * (N + (k + 1)) : ℤ))) ^ d =
              ((2 : ℝ) ^ (-(3 * (N + k) : ℤ))) ^ d / (8 : ℝ) ^ d := by
            have h1 : (2 : ℝ) ^ (-(3 * (N + (k + 1)) : ℤ)) =
                (2 : ℝ) ^ (-(3 * (N + k) : ℤ)) / 8 := by
              have hexp : -(3 * (N + (k + 1)) : ℤ) = -(3 * (N + k) : ℤ) + (-3 : ℤ) := by omega
              rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
            rw [h1, div_pow]
          have h8d_pos : (0 : ℝ) < (8 : ℝ) ^ d := by positivity
          have h8d_ge1 : 1 ≤ 8 ^ d := Nat.one_le_pow d 8 (by norm_num)
          have hratio : ((8 ^ d - 1 : ℕ) : ℝ) / (8 : ℝ) ^ d = 1 - (1 / 8 : ℝ) ^ d := by
            rw [Nat.cast_sub h8d_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_div,
              div_self h8d_pos.ne', one_div, ← inv_pow, ← one_div]
          calc (Snext.card : ℝ) * ((2 : ℝ) ^ (-(3 * (N + (k + 1)) : ℤ))) ^ d
              ≤ ((Sk.card * (8 ^ d - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (-(3 * (N + (k + 1)) : ℤ))) ^ d :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
            _ = ((Sk.card : ℝ) * ((2 : ℝ) ^ (-(3 * (N + k) : ℤ))) ^ d) *
                  (((8 ^ d - 1 : ℕ) : ℝ) / (8 : ℝ) ^ d) := by
                rw [Nat.cast_mul, hpow_step]; ring
            _ = ((Sk.card : ℝ) * ((2 : ℝ) ^ (-(3 * (N + k) : ℤ))) ^ d) * (1 - (1 / 8 : ℝ) ^ d) := by
                rw [hratio]
            _ ≤ (1 - (1 / 8 : ℝ) ^ d) ^ k * (1 - (1 / 8 : ℝ) ^ d) := by
                have hnn : 0 ≤ 1 - (1 / 8 : ℝ) ^ d := by
                  have : (1 / 8 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
                  linarith
                exact mul_le_mul_of_nonneg_right hSk_vol hnn
            _ = (1 - (1 / 8 : ℝ) ^ d) ^ (k + 1) := by rw [pow_succ]
        · -- Null residual check
          have hsub_null : badK (k + 1) \ (⋃ c' ∈ Snext, dyadCube d (3 * (N + (k + 1))) c') ⊆
              (badK k \ ⋃ c ∈ Sk, dyadCube d (3 * (N + k)) c) ∪
              (⋃ j : Fin d, ⋃ r ∈ Finset.range (2 ^ (3 * (N + (k + 1))) + 1),
                {z : Euc d | z j = (r : ℝ) * (2 : ℝ) ^ (-(3 * (N + (k + 1)) : ℤ))}) := by
            intro z ⟨hzBad1, hnotNext⟩
            have hzBad0 : z ∈ badK k := ⟨hzBad1.1, fun i hi =>
              hzBad1.2 i (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, by have := (Finset.mem_Ico.mp hi).2; omega⟩)⟩
            by_cases hzSk : z ∈ ⋃ c ∈ Sk, dyadCube d (3 * (N + k)) c
            · right
              by_contra hzG
              rcases Set.mem_iUnion₂.mp hzSk with ⟨c, hcSk, hzc⟩
              have hoff : ∀ (j : Fin d) (r : ℕ), r ≤ 2 ^ (3 * (N + (k + 1))) →
                  z j ≠ (r : ℝ) * (2 : ℝ) ^ (-(3 * (N + (k + 1)) : ℤ)) := fun j r hr hEq =>
                hzG (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr (by omega), hEq⟩⟩)
              -- Find sub-index r : Fin d → Fin 8 for z inside dyadCube c
              have hinv_k : (2 : ℝ) ^ (3 * (N + k)) * (2 : ℝ) ^ (-(3 * (N + k) : ℤ)) = 1 := by
                rw [← zpow_natCast (2 : ℝ) (3 * (N + k)), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
              have hrel_step : (2 : ℝ) ^ (-(3 * (N + k) : ℤ)) = 8 * (2 : ℝ) ^ (-(3 * (N + (k + 1)) : ℤ)) := by
                have hexp : -(3 * (N + (k + 1)) : ℤ) = -(3 * (N + k) : ℤ) + (-3 : ℤ) := by omega
                rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
              have hfract : ∀ j : Fin d,
                  Int.fract (z j * (2 : ℝ) ^ (3 * (N + k))) = z j * (2 : ℝ) ^ (3 * (N + k)) - (c j : ℝ) := by
                intro j
                have hzj : (c j : ℝ) * (2 : ℝ) ^ (-(3 * (N + k) : ℤ)) < z j ∧
                    z j < ((c j : ℝ) + 1) * (2 : ℝ) ^ (-(3 * (N + k) : ℤ)) := hzc j (Set.mem_univ j)
                have h2pos : (0 : ℝ) < (2 : ℝ) ^ (3 * (N + k)) := by positivity
                have hlo : (c j : ℝ) < z j * (2 : ℝ) ^ (3 * (N + k)) := by
                  have := mul_lt_mul_of_pos_right hzj.1 h2pos
                  rw [mul_assoc, mul_comm ((2 : ℝ) ^ (-(3 * (N + k) : ℤ))), hinv_k, mul_one] at this
                  exact this
                have hhi : z j * (2 : ℝ) ^ (3 * (N + k)) < (c j : ℝ) + 1 := by
                  have := mul_lt_mul_of_pos_right hzj.2 h2pos
                  rw [mul_assoc, mul_comm ((2 : ℝ) ^ (-(3 * (N + k) : ℤ))), hinv_k, mul_one] at this
                  exact this
                have hfl : ⌊z j * (2 : ℝ) ^ (3 * (N + k))⌋ = (c j : ℤ) := by
                  rw [Int.floor_eq_iff]; push_cast; exact ⟨hlo.le, hhi⟩
                rw [Int.fract, hfl]; simp
              let r : Fin d → Fin 8 := fun j =>
                ⟨Int.toNat ⌊Int.fract (z j * (2 : ℝ) ^ (3 * (N + k))) * 8⌋, by
                  have h0 := Int.fract_nonneg (z j * (2 : ℝ) ^ (3 * (N + k)))
                  have h1 := Int.fract_lt_one (z j * (2 : ℝ) ^ (3 * (N + k)))
                  have hnn : 0 ≤ ⌊Int.fract (z j * (2 : ℝ) ^ (3 * (N + k))) * 8⌋ :=
                    Int.floor_nonneg.mpr (by linarith)
                  have hlt : ⌊Int.fract (z j * (2 : ℝ) ^ (3 * (N + k))) * 8⌋ < (8 : ℤ) := by
                    rw [Int.floor_lt]; push_cast; linarith
                  omega⟩
              have hr_bounds : ∀ j : Fin d,
                  ((r j).1 : ℝ) / 8 < Int.fract (z j * (2 : ℝ) ^ (3 * (N + k))) ∧
                  Int.fract (z j * (2 : ℝ) ^ (3 * (N + k))) < (((r j).1 : ℝ) + 1) / 8 := by
                intro j
                have h0 := Int.fract_nonneg (z j * (2 : ℝ) ^ (3 * (N + k)))
                have hnn : 0 ≤ ⌊Int.fract (z j * (2 : ℝ) ^ (3 * (N + k))) * 8⌋ :=
                  Int.floor_nonneg.mpr (by linarith)
                have hr_eq : ((r j).1 : ℝ) = (⌊Int.fract (z j * (2 : ℝ) ^ (3 * (N + k))) * 8⌋ : ℝ) := by
                  dsimp [r]; exact_mod_cast Int.toNat_of_nonneg hnn
                have hlo : ((r j).1 : ℝ) / 8 ≤ Int.fract (z j * (2 : ℝ) ^ (3 * (N + k))) := by
                  rw [hr_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]; exact Int.floor_le _
                have hhi : Int.fract (z j * (2 : ℝ) ^ (3 * (N + k))) < (((r j).1 : ℝ) + 1) / 8 := by
                  rw [hr_eq, lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)]; exact Int.lt_floor_add_one _
                refine ⟨lt_of_le_of_ne hlo ?_, hhi⟩
                intro hEq
                have hzj_eq : z j = ((c j * 8 + (r j).1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(3 * (N + (k + 1)) : ℤ)) := by
                  have hf_eq := hfract j
                  rw [← hEq] at hf_eq
                  have hmul : z j = ((c j : ℝ) + ((r j).1 : ℝ) / 8) * (2 : ℝ) ^ (-(3 * (N + k) : ℤ)) := by
                    have h1 : z j * (2 : ℝ) ^ (3 * (N + k)) = (c j : ℝ) + ((r j).1 : ℝ) / 8 := by linarith
                    calc z j = (z j * (2 : ℝ) ^ (3 * (N + k))) * (2 : ℝ) ^ (-(3 * (N + k) : ℤ)) := by
                          rw [mul_assoc, hinv_k, mul_one]
                      _ = _ := by rw [h1]
                  rw [hmul, hrel_step]; push_cast; ring
                have hle_bound : c j * 8 + (r j).1 ≤ 2 ^ (3 * (N + (k + 1))) := by
                  have h1 := hSk_lt c hcSk j
                  have h2 := (r j).2
                  have hpow : 2 ^ (3 * (N + (k + 1))) = 2 ^ (3 * (N + k)) * 8 := by
                    have : 3 * (N + (k + 1)) = 3 * (N + k) + 3 := by omega
                    rw [this, pow_add]; norm_num
                  rw [hpow]; nlinarith
                exact hoff j (c j * 8 + (r j).1) hle_bound hzj_eq
              have hr_ne : r ≠ rObs := by
                intro hr_eq
                have hnot_obs : z ∉ Egood (N + k) :=
                  hzBad1.2 (N + k) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
                apply hnot_obs
                refine ⟨hzBad1.1, ?_⟩
                rcases hd with rfl | rfl
                · unfold obsRegion; simp only [↓reduceIte, Set.mem_ofPred_eq]
                  have h0 := hr_bounds 0
                  rw [hr_eq] at h0
                  dsimp [rObs] at h0; norm_num at h0; exact h0
                · unfold obsRegion; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Set.mem_ofPred_eq]
                  have h0 := hr_bounds 0
                  have h1 := hr_bounds 1
                  rw [hr_eq] at h0 h1
                  have hr0 : (rObs 0).1 = 1 := by dsimp [rObs]
                  have hr1 : (rObs 1).1 = 3 := by dsimp [rObs]
                  rw [hr0] at h0; rw [hr1] at h1
                  norm_num at h0 h1
                  refine ⟨h0.1, h0.2, fun j hj => ?_⟩
                  fin_cases j
                  · exact absurd rfl hj
                  · exact h1
              -- Hence z lies in dyadCube (c * 8 + r) with (c * 8 + r) ∈ Snext, contradicting hnotNext
              have hc'_mem : (fun j => c j * 8 + (r j).1) ∈ Snext :=
                Finset.mem_biUnion.mpr ⟨c, hcSk, Finset.mem_image.mpr
                  ⟨r, Finset.mem_erase.mpr ⟨hr_ne, Finset.mem_univ _⟩, rfl⟩⟩
              have hz_in_next : z ∈ dyadCube d (3 * (N + (k + 1))) (fun j => c j * 8 + (r j).1) := by
                intro j _
                have hb := hr_bounds j
                rw [hfract j] at hb
                have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(3 * (N + k) : ℤ)) := by positivity
                have hz_eq : z j = ((c j : ℝ) + (z j * (2 : ℝ) ^ (3 * (N + k)) - (c j : ℝ))) *
                    (2 : ℝ) ^ (-(3 * (N + k) : ℤ)) := by
                  have : (c j : ℝ) + (z j * (2 : ℝ) ^ (3 * (N + k)) - (c j : ℝ)) =
                      z j * (2 : ℝ) ^ (3 * (N + k)) := by ring
                  rw [this, mul_assoc, hinv_k, mul_one]
                rw [hz_eq, hrel_step]
                push_cast
                have hpos' : (0 : ℝ) < (2 : ℝ) ^ (-(3 * (N + (k + 1)) : ℤ)) := by positivity
                exact ⟨by nlinarith, by nlinarith⟩
              exact hnotNext (Set.mem_iUnion₂.mpr ⟨fun j => c j * 8 + (r j).1, hc'_mem, hz_in_next⟩)
            · exact Or.inl ⟨hzBad0, hzSk⟩
          exact measure_mono_null hsub_null (measure_union_null hSk_null (hGrid_zero _))
    have hvol_badK : ∀ k : ℕ, volume (badK k) ≤ ENNReal.ofReal ((1 - (1 / 8 : ℝ) ^ d) ^ k) := by
      intro k
      obtain ⟨Sk, _, hSk_vol, hSk_null⟩ := hstep k
      calc volume (badK k)
          ≤ volume ((⋃ c ∈ Sk, dyadCube d (3 * (N + k)) c) ∪
              (badK k \ ⋃ c ∈ Sk, dyadCube d (3 * (N + k)) c)) :=
            measure_mono fun z hz => by
              by_cases h : z ∈ ⋃ c ∈ Sk, dyadCube d (3 * (N + k)) c
              · exact Or.inl h
              · exact Or.inr ⟨hz, h⟩
        _ ≤ volume (⋃ c ∈ Sk, dyadCube d (3 * (N + k)) c) +
              volume (badK k \ ⋃ c ∈ Sk, dyadCube d (3 * (N + k)) c) := measure_union_le _ _
        _ = volume (⋃ c ∈ Sk, dyadCube d (3 * (N + k)) c) := by rw [hSk_null, add_zero]
        _ ≤ ∑ c ∈ Sk, volume (dyadCube d (3 * (N + k)) c) := measure_biUnion_finset_le _ _
        _ = ENNReal.ofReal ((Sk.card : ℝ) * ((2 : ℝ) ^ (-(3 * (N + k) : ℤ))) ^ d) := by
            simp_rw [volume_dyadCube]
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            push_cast; rfl
        _ ≤ ENNReal.ofReal ((1 - (1 / 8 : ℝ) ^ d) ^ k) := ENNReal.ofReal_le_ofReal hSk_vol
    have hsub_all : ∀ k : ℕ, {z ∈ unitCube d | ∀ i ≥ N, z ∉ Egood i} ⊆ badK k := by
      intro k z ⟨hzQ, hzall⟩
      exact ⟨hzQ, fun i hi => hzall i (Finset.mem_Ico.mp hi).1⟩
    have hle_all : ∀ k : ℕ, volume {z ∈ unitCube d | ∀ i ≥ N, z ∉ Egood i} ≤
        ENNReal.ofReal ((1 - (1 / 8 : ℝ) ^ d) ^ k) := fun k =>
      le_trans (measure_mono (hsub_all k)) (hvol_badK k)
    have hlim0 : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 - (1 / 8 : ℝ) ^ d) ^ k)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      apply tendsto_pow_atTop_nhds_zero_of_lt_one
      · have : (1 / 8 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      · have : 0 < (1 / 8 : ℝ) ^ d := by positivity
        linarith
    exact le_antisymm (ge_of_tendsto' hlim0 hle_all) zero_le
  -- Combine over all N ≥ 1
  rw [ae_iff]
  have hsub : unitCube d ∩ {z : Euc d | ¬ ∀ N : ℕ, ∃ i ≥ max N 1,
      (fun j : Fin d => Int.fract (z j * (2 : ℝ) ^ (3 * i))) ∈ obsRegion d} ⊆
      ⋃ N : ℕ, {z ∈ unitCube d | ∀ i ≥ N + 1, z ∉ Egood i} := by
    intro z ⟨hzQ, hnot⟩
    simp only [Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hnot
    rcases hnot with ⟨N, hN⟩
    refine Set.mem_iUnion.mpr ⟨N, hzQ, fun i hi hE => ?_⟩
    exact hN i (by omega) hE.2
  rw [Measure.restrict_apply']
  · rw [Set.inter_comm]
    exact measure_mono_null hsub (measure_iUnion_null fun N => hbad_zero (N + 1) (by omega))
  · exact (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).measurableSet

/-- **Proposition 10.2 (Adverse rearrangement when `ℒ(h) = ∞`, proved).** -/
theorem prop_10_2_neg_diff_proved
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (G : ℕ → Set (Euc d))
    (hG_open : ∀ m, 1 ≤ m → IsOpen (G m))
    (hG_sub : ∀ m (hm : 1 ≤ m), G m ⊆ (seq m hm).Omega)
    (hG_loss : ∀ m (hm : 1 ≤ m),
      volume ((seq m hm).Omega \ G m) < ENNReal.ofReal (tau m ^ conjExp p / 16))
    (h : ℝ → ℝ) (hh : IsValidProfile h) (hL : lorentzL p h = ⊤) :
    ∃ f : Euc d → ℝ,
      Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, x ∉ unitCube d → f x = 0) ∧
      HasDistOnQ d f h ∧ LimsupAvgInfOn d (homothecyBasis d G) f (unitCube d) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hid := conjExp_identities hp
  have hQ_open : IsOpen (unitCube d) := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hQ_meas : MeasurableSet (unitCube d) := hQ_open.measurableSet
  -- Normalized profile h0 on ℝ (0 outside (0, 1))
  let h0 : ℝ → ℝ := fun s => if 0 < s ∧ s < 1 then h s else 0
  have hh0_meas : Measurable h0 := measurable_profile_zeroExt hh
  have hh0_nn : ∀ s, 0 ≤ h0 s := fun s => by
    dsimp [h0]; by_cases hs : 0 < s ∧ s < 1
    · simp only [hs.1, hs.2, and_self, ↓reduceIte]; exact hh.1 s hs
    · simp only [hs, ↓reduceIte]; exact le_rfl
  have hh0_anti : AntitoneOn h0 (Set.Ioi (0 : ℝ)) := by
    intro s hs t ht hst
    have hs0 : 0 < s := hs
    have ht0 : 0 < t := ht
    dsimp only [h0]
    by_cases ht1 : t < 1
    · have hs1 : s < 1 := lt_of_le_of_lt hst ht1
      simp only [hs0, hs1, ht0, ht1, and_self, ↓reduceIte]
      exact hh.2.1 ⟨hs0, hs1⟩ ⟨ht0, ht1⟩ hst
    · have hnt : ¬ (0 < t ∧ t < 1) := fun hc => ht1 hc.2
      simp only [hnt, ↓reduceIte]
      by_cases hs1 : s < 1
      · simp only [hs0, hs1, and_self, ↓reduceIte]; exact hh.1 s ⟨hs0, hs1⟩
      · have hns : ¬ (0 < s ∧ s < 1) := fun hc => hs1 hc.2
        simp only [hns, ↓reduceIte]; exact le_rfl
  -- Step 1: Adverse superposition v_i and v
  let vi (i : ℕ) (z : Euc d) : ℝ :=
    if z ∈ unitCube d then h0 ((2 : ℝ) ^ i * Int.fract (z 0 * (2 : ℝ) ^ (3 * i))) else 0
  have hvi_meas : ∀ i, Measurable (vi i) := fun i =>
    Measurable.ite hQ_meas
      (hh0_meas.comp (measurable_const.mul (measurable_fract'.comp ((measurable_pi_apply 0).mul measurable_const))))
      measurable_const
  have hvi_nn : ∀ i z, 0 ≤ vi i z := fun i z => by
    dsimp [vi]
    split_ifs
    · exact hh0_nn _
    · exact le_rfl
  -- Distribution of vi i on Q: |{z ∈ Q | t < vi i z}| = 2^{-i} |{s ∈ (0,1) | t < h s}|
  have hvi_dist : ∀ (i : ℕ) (t : ℝ), 0 ≤ t →
      volume {z ∈ unitCube d | t < vi i z} =
        ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℤ))) * volume {s ∈ Set.Ioo (0 : ℝ) 1 | t < h s} := by
    intro i t ht
    set S1 : Set ℝ := {u ∈ Set.Ioo (0 : ℝ) 1 | t < h0 ((2 : ℝ) ^ i * Int.fract (u * (2 : ℝ) ^ (3 * i)))}
    have hpi : {z ∈ unitCube d | t < vi i z} =
        Set.pi Set.univ (fun j : Fin d => if j = 0 then S1 else Set.Ioo (0 : ℝ) 1) := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · rintro ⟨hzQ, hlt⟩ j
        split_ifs with hj
        · subst hj; refine ⟨hzQ 0 (Set.mem_univ 0), ?_⟩
          dsimp only [vi] at hlt; simp only [hzQ, ↓reduceIte] at hlt; exact hlt
        · exact hzQ j (Set.mem_univ j)
      · intro h
        have hzQ : z ∈ unitCube d := fun j _ => by
          by_cases hj : j = 0
          · subst hj; have h0 := h 0; simp only [↓reduceIte] at h0; exact h0.1
          · simpa [hj] using h j
        refine ⟨hzQ, ?_⟩
        have h0 := h 0; simp only [↓reduceIte] at h0
        dsimp only [vi]; simp only [hzQ, ↓reduceIte]; exact h0.2
    rw [hpi, volume_pi_univ, Finset.prod_eq_single (0 : Fin d)]
    · simp only [↓reduceIte]
      -- Partition (0, 1) into 2^(3*i) open intervals I_k of length 2^(-3*i)
      set M := 2 ^ (3 * i)
      let Ik (k : ℕ) : Set ℝ :=
        Set.Ioo ((k : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ))) (((k : ℝ) + 1) * (2 : ℝ) ^ (-(3 * i : ℤ)))
      let Pts : Set ℝ := ⋃ k ∈ Finset.range (M + 1), {((k : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ)))}
      have hPts_zero : volume Pts = 0 :=
        (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun _ _ => Real.volume_singleton
      have hS1_eq : volume S1 = volume (⋃ k ∈ Finset.range M, S1 ∩ Ik k) := by
        apply le_antisymm
        · have hsub : S1 ⊆ (⋃ k ∈ Finset.range M, S1 ∩ Ik k) ∪ Pts := by
            intro u hu
            by_cases huP : u ∈ Pts
            · exact Or.inr huP
            · left
              have hu01 : 0 < u ∧ u < 1 := hu.1
              have hfl_nn : 0 ≤ ⌊u * (2 : ℝ) ^ (3 * i)⌋ :=
                Int.floor_nonneg.mpr (mul_nonneg hu01.1.le (by positivity))
              have hfl_lt : ⌊u * (2 : ℝ) ^ (3 * i)⌋ < (M : ℕ) := by
                rw [Int.floor_lt]; push_cast [M]
                have hpos : (0 : ℝ) < (2 : ℝ) ^ (3 * i) := by positivity
                nlinarith [hu01.2]
              set k := Int.toNat ⌊u * (2 : ℝ) ^ (3 * i)⌋
              have hk_lt : k < M := by dsimp [k]; omega
              have hk_eq : (k : ℝ) = (⌊u * (2 : ℝ) ^ (3 * i)⌋ : ℝ) := by
                dsimp [k]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
              have hinv : (2 : ℝ) ^ (3 * i) * (2 : ℝ) ^ (-(3 * i : ℤ)) = 1 := by
                rw [← zpow_natCast (2 : ℝ) (3 * i), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(3 * i : ℤ)) := by positivity
              have hlo : (k : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ)) ≤ u := by
                rw [hk_eq]
                calc (⌊u * (2 : ℝ) ^ (3 * i)⌋ : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ))
                    ≤ (u * (2 : ℝ) ^ (3 * i)) * (2 : ℝ) ^ (-(3 * i : ℤ)) :=
                      mul_le_mul_of_nonneg_right (Int.floor_le _) h2pos.le
                  _ = u * ((2 : ℝ) ^ (3 * i) * (2 : ℝ) ^ (-(3 * i : ℤ))) := by ring
                  _ = u := by rw [hinv, mul_one]
              have hhi : u < ((k : ℝ) + 1) * (2 : ℝ) ^ (-(3 * i : ℤ)) := by
                rw [hk_eq]
                calc u = u * ((2 : ℝ) ^ (3 * i) * (2 : ℝ) ^ (-(3 * i : ℤ))) := by rw [hinv, mul_one]
                  _ = (u * (2 : ℝ) ^ (3 * i)) * (2 : ℝ) ^ (-(3 * i : ℤ)) := by ring
                  _ < ((⌊u * (2 : ℝ) ^ (3 * i)⌋ : ℝ) + 1) * (2 : ℝ) ^ (-(3 * i : ℤ)) :=
                      mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) h2pos
              have hne : u ≠ (k : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ)) := fun hEq =>
                huP (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), hEq⟩)
              exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, hu, lt_of_le_of_ne hlo hne.symm, hhi⟩
          calc volume S1 ≤ volume ((⋃ k ∈ Finset.range M, S1 ∩ Ik k) ∪ Pts) := measure_mono hsub
            _ ≤ volume (⋃ k ∈ Finset.range M, S1 ∩ Ik k) + volume Pts := measure_union_le _ _
            _ = volume (⋃ k ∈ Finset.range M, S1 ∩ Ik k) := by rw [hPts_zero, add_zero]
        · exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
      have hpiece : ∀ k ∈ Finset.range M,
          volume (S1 ∩ Ik k) =
            ENNReal.ofReal ((2 : ℝ) ^ (-(4 * i : ℤ))) * volume {s ∈ Set.Ioo (0 : ℝ) 1 | t < h s} := by
        intro k hk
        have hk_lt : k < M := Finset.mem_range.mp hk
        set b : ℝ := (k : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ))
        set L : ℝ := (2 : ℝ) ^ (-(4 * i : ℤ))
        have hL_pos : 0 < L := by dsimp [L]; positivity
        have hinv3 : (2 : ℝ) ^ (3 * i) * (2 : ℝ) ^ (-(3 * i : ℤ)) = 1 := by
          rw [← zpow_natCast (2 : ℝ) (3 * i), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
        have hL_mul : (2 : ℝ) ^ i * (L * (2 : ℝ) ^ (3 * i)) = 1 := by
          dsimp only [L]
          rw [← zpow_natCast (2 : ℝ) i, ← zpow_natCast (2 : ℝ) (3 * i),
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have : (i : ℤ) + (-(4 * (i : ℤ)) + ((3 * i : ℕ) : ℤ)) = 0 := by push_cast; omega
          rw [this, zpow_zero]
        have hEq_set : S1 ∩ Ik k = (fun u => -b + u) ⁻¹' (L • {s ∈ Set.Ioo (0 : ℝ) 1 | t < h s}) := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_smul_set, smul_eq_mul]
          constructor
          · rintro ⟨huS1, huIk⟩
            have hu_lo : (k : ℝ) < u * (2 : ℝ) ^ (3 * i) := by
              have := mul_lt_mul_of_pos_right huIk.1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 * i))
              rw [mul_assoc, mul_comm ((2 : ℝ) ^ (-(3 * i : ℤ))), hinv3, mul_one] at this; exact this
            have hu_hi : u * (2 : ℝ) ^ (3 * i) < (k : ℝ) + 1 := by
              have := mul_lt_mul_of_pos_right huIk.2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 * i))
              rw [mul_assoc, mul_comm ((2 : ℝ) ^ (-(3 * i : ℤ))), hinv3, mul_one] at this; exact this
            have hfl : ⌊u * (2 : ℝ) ^ (3 * i)⌋ = (k : ℤ) := by
              rw [Int.floor_eq_iff]; push_cast; exact ⟨hu_lo.le, hu_hi⟩
            have hfr : Int.fract (u * (2 : ℝ) ^ (3 * i)) = u * (2 : ℝ) ^ (3 * i) - (k : ℝ) := by
              rw [Int.fract, hfl]; simp
            set s := (2 : ℝ) ^ i * Int.fract (u * (2 : ℝ) ^ (3 * i))
            have hs_gt : t < h0 s := huS1.2
            have hs_Ioo : 0 < s ∧ s < 1 := by
              by_contra hnot; dsimp only [h0] at hs_gt; simp only [hnot, ↓reduceIte] at hs_gt; linarith
            have hs_h : t < h s := by dsimp only [h0] at hs_gt; simpa only [hs_Ioo.1, hs_Ioo.2, and_self, ↓reduceIte] using hs_gt
            refine ⟨s, ⟨hs_Ioo, hs_h⟩, ?_⟩
            dsimp only [s, b]; rw [hfr]
            have hLs : L * ((2 : ℝ) ^ i * (u * (2 : ℝ) ^ (3 * i) - (k : ℝ))) =
                (2 : ℝ) ^ i * (L * (2 : ℝ) ^ (3 * i)) * (u - (k : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ))) := by
              have h1 : (k : ℝ) = (k : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ)) * (2 : ℝ) ^ (3 * i) := by
                rw [mul_assoc, mul_comm ((2 : ℝ) ^ (-(3 * i : ℤ))), hinv3, mul_one]
              conv_lhs => rw [h1]
              ring
            rw [hLs, hL_mul, one_mul]; ring
          · rintro ⟨s, ⟨hsIoo, hsh⟩, hu_eq⟩
            have hu_val : u = b + L * s := by linarith
            have h2i_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
            have hLs_lt : L * s < (2 : ℝ) ^ (-(3 * i : ℤ)) := by
              have hL_le : L ≤ (2 : ℝ) ^ (-(3 * i : ℤ)) :=
                zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
              nlinarith [hsIoo.1, hsIoo.2]
            have huIk : u ∈ Ik k := ⟨by rw [hu_val]; dsimp [b]; linarith [mul_pos hL_pos hsIoo.1],
              by rw [hu_val]; dsimp [b]; linarith⟩
            have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := by
              have hM_mul : (M : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ)) = 1 := by
                dsimp [M]; rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
                  ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
              have hk1_le : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk_lt
              exact ⟨lt_of_le_of_lt (by positivity) huIk.1,
                lt_of_lt_of_le huIk.2 (calc ((k : ℝ) + 1) * (2 : ℝ) ^ (-(3 * i : ℤ))
                    ≤ (M : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ)) := mul_le_mul_of_nonneg_right hk1_le (by positivity)
                  _ = 1 := hM_mul)⟩
            have hu_lo : (k : ℝ) < u * (2 : ℝ) ^ (3 * i) := by
              have := mul_lt_mul_of_pos_right huIk.1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 * i))
              rw [mul_assoc, mul_comm ((2 : ℝ) ^ (-(3 * i : ℤ))), hinv3, mul_one] at this; exact this
            have hu_hi : u * (2 : ℝ) ^ (3 * i) < (k : ℝ) + 1 := by
              have := mul_lt_mul_of_pos_right huIk.2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 * i))
              rw [mul_assoc, mul_comm ((2 : ℝ) ^ (-(3 * i : ℤ))), hinv3, mul_one] at this; exact this
            have hfl : ⌊u * (2 : ℝ) ^ (3 * i)⌋ = (k : ℤ) := by
              rw [Int.floor_eq_iff]; push_cast; exact ⟨hu_lo.le, hu_hi⟩
            have hfr : (2 : ℝ) ^ i * Int.fract (u * (2 : ℝ) ^ (3 * i)) = s := by
              rw [Int.fract, hfl, Int.cast_natCast, hu_val]
              dsimp only [b]
              have h1 : ((k : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ)) + L * s) * (2 : ℝ) ^ (3 * i) - (k : ℝ) =
                  L * (2 : ℝ) ^ (3 * i) * s := by
                calc ((k : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ)) + L * s) * (2 : ℝ) ^ (3 * i) - (k : ℝ)
                    = (k : ℝ) * ((2 : ℝ) ^ (3 * i) * (2 : ℝ) ^ (-(3 * i : ℤ))) + L * (2 : ℝ) ^ (3 * i) * s - (k : ℝ) := by ring
                  _ = L * (2 : ℝ) ^ (3 * i) * s := by rw [hinv3, mul_one]; ring
              rw [h1, ← mul_assoc, hL_mul, one_mul]
            refine ⟨⟨hu01, ?_⟩, huIk⟩
            rw [hfr]; dsimp only [h0]
            simp only [hsIoo.1, hsIoo.2, and_self, ↓reduceIte]; exact hsh
        rw [hEq_set, measure_preimage_add volume (-b), Measure.addHaar_smul volume L,
          Module.finrank_self, pow_one, abs_of_pos hL_pos]
      rw [hS1_eq, measure_biUnion_finset]
      · rw [Finset.sum_congr rfl hpiece, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 2
        dsimp only [M]; rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast; omega
      · intro k₁ _ k₂ _ hne
        refine Set.disjoint_left.mpr fun u hu1 hu2 => ?_
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(3 * i : ℤ)) := by positivity
          nlinarith [hu1.2.2, hu2.2.1]
        · have h1 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(3 * i : ℤ)) := by positivity
          nlinarith [hu2.2.2, hu1.2.1]
      · intro k _
        have hS1_meas : MeasurableSet S1 :=
          measurableSet_Ioo.inter (measurableSet_lt measurable_const
            (hh0_meas.comp (measurable_const.mul (measurable_fract'.comp (measurable_id.mul measurable_const)))))
        exact hS1_meas.inter measurableSet_Ioo
    · intro j _ hj; simp [hj, Real.volume_Ioo]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  -- Define v_enn = ⨆ i, ofReal (vi (i+1)) and v = toReal v_enn
  let vEnn : Euc d → ℝ≥0∞ := fun z => ⨆ i : ℕ, ENNReal.ofReal (vi (i + 1) z)
  let v : Euc d → ℝ := fun z => (vEnn z).toReal
  have hvEnn_meas : Measurable vEnn :=
    Measurable.iSup fun i => ENNReal.measurable_ofReal.comp (hvi_meas (i + 1))
  have hv_meas : Measurable v := hvEnn_meas.ennreal_toReal
  have hv_nn : ∀ z, 0 ≤ v z := fun _ => ENNReal.toReal_nonneg
  have hv_supp : ∀ z, z ∉ unitCube d → v z = 0 := fun z hz => by
    have h0 : vEnn z = 0 := by
      dsimp only [vEnn]
      refine le_antisymm (iSup_le fun i => ?_) zero_le
      dsimp only [vi]; simp only [hz, ↓reduceIte, ENNReal.ofReal_zero]; exact le_rfl
    simp [v, h0]
  -- Distribution bound for vEnn and v: volume {z ∈ Q | ofReal t < vEnn z} ≤ volume {s ∈ (0,1) | t < h s}
  have hvEnn_dist : ∀ t : ℝ, 0 ≤ t →
      volume {z ∈ unitCube d | ENNReal.ofReal t < vEnn z} ≤
        volume {s ∈ Set.Ioo (0 : ℝ) 1 | t < h s} := by
    intro t ht
    have hsub : {z ∈ unitCube d | ENNReal.ofReal t < vEnn z} ⊆
        ⋃ i : ℕ, {z ∈ unitCube d | t < vi (i + 1) z} := by
      intro z ⟨hzQ, hlt⟩
      dsimp only [vEnn] at hlt
      rw [lt_iSup_iff] at hlt
      rcases hlt with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hzQ, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hi⟩
    calc volume {z ∈ unitCube d | ENNReal.ofReal t < vEnn z}
        ≤ volume (⋃ i : ℕ, {z ∈ unitCube d | t < vi (i + 1) z}) := measure_mono hsub
      _ ≤ ∑' i : ℕ, volume {z ∈ unitCube d | t < vi (i + 1) z} := measure_iUnion_le _
      _ = ∑' i : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) *
            volume {s ∈ Set.Ioo (0 : ℝ) 1 | t < h s} := by
          congr 1; ext i; exact hvi_dist (i + 1) t ht
      _ = (∑' i : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)))) *
            volume {s ∈ Set.Ioo (0 : ℝ) 1 | t < h s} := ENNReal.tsum_mul_right
      _ = volume {s ∈ Set.Ioo (0 : ℝ) 1 | t < h s} := by
          have hgeom : ∑' i : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) = 1 := by
            have hterm : ∀ i : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) =
                (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ i := by
              intro i
              have h1 : (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i := by
                rw [zpow_neg, zpow_natCast, ← inv_pow, pow_succ']
              rw [h1, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
                ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
            simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
            have hsub1 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
                ← ENNReal.ofReal_sub _ (by norm_num)]
              congr 1; norm_num
            rw [hsub1, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
          rw [hgeom, one_mul]
  have hv_dist_le : ∀ t : ℝ, 0 ≤ t →
      volume {z ∈ unitCube d | t < v z} ≤ volume {s ∈ Set.Ioo (0 : ℝ) 1 | t < h s} := by
    intro t ht
    refine le_trans (measure_mono ?_) (hvEnn_dist t ht)
    intro z ⟨hzQ, hlt⟩
    refine ⟨hzQ, ?_⟩
    have hv_pos : 0 < v z := lt_of_le_of_lt ht hlt
    have hne_top : vEnn z ≠ ⊤ := by
      intro htop; dsimp only [v] at hv_pos; rw [htop, ENNReal.toReal_top] at hv_pos; exact lt_irrefl 0 hv_pos
    rw [← ENNReal.ofReal_toReal hne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hv_pos).mpr hlt
  -- vEnn is finite a.e. on Q, so vi i ≤ v a.e., and v is integrable
  have hvEnn_finite_ae : volume {z ∈ unitCube d | vEnn z = ⊤} = 0 := by
    have hle_N : ∀ N : ℕ, 1 ≤ N →
        volume {z ∈ unitCube d | vEnn z = ⊤} ≤
          (ENNReal.ofReal (N : ℝ))⁻¹ * ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) := by
      intro N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hsub : {z ∈ unitCube d | vEnn z = ⊤} ⊆ {z ∈ unitCube d | ENNReal.ofReal (N : ℝ) < vEnn z} :=
        fun z ⟨hzQ, htop⟩ => ⟨hzQ, htop ▸ ENNReal.ofReal_lt_top⟩
      have hmarkov : ENNReal.ofReal (N : ℝ) * volume {s ∈ Set.Ioo (0 : ℝ) 1 | (N : ℝ) < h s} ≤
          ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) := by
        have hmeas_N : MeasurableSet {s ∈ Set.Ioo (0 : ℝ) 1 | (N : ℝ) < h s} := by
          have hEq : {s ∈ Set.Ioo (0 : ℝ) 1 | (N : ℝ) < h s} = {s : ℝ | (N : ℝ) < h0 s} := by
            ext s; simp only [Set.mem_ofPred_eq, h0]
            by_cases hs : 0 < s ∧ s < 1
            · simp [hs]
            · simp [hs, not_lt.mpr hN_pos.le]
          rw [hEq]; exact measurableSet_lt measurable_const hh0_meas
        calc ENNReal.ofReal (N : ℝ) * volume {s ∈ Set.Ioo (0 : ℝ) 1 | (N : ℝ) < h s}
            = ∫⁻ _s in {s ∈ Set.Ioo (0 : ℝ) 1 | (N : ℝ) < h s}, ENNReal.ofReal (N : ℝ) := by rw [setLIntegral_const]
          _ ≤ ∫⁻ s in {s ∈ Set.Ioo (0 : ℝ) 1 | (N : ℝ) < h s}, ENNReal.ofReal (h s) :=
              setLIntegral_mono_ae' hmeas_N (ae_of_all _ fun s hs => ENNReal.ofReal_le_ofReal hs.2.le)
          _ ≤ ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) :=
              lintegral_mono_set (fun _ hs => hs.1)
      calc volume {z ∈ unitCube d | vEnn z = ⊤}
          ≤ volume {z ∈ unitCube d | ENNReal.ofReal (N : ℝ) < vEnn z} := measure_mono hsub
        _ ≤ volume {s ∈ Set.Ioo (0 : ℝ) 1 | (N : ℝ) < h s} := hvEnn_dist (N : ℝ) hN_pos.le
        _ = (ENNReal.ofReal (N : ℝ))⁻¹ * (ENNReal.ofReal (N : ℝ) * volume {s ∈ Set.Ioo (0 : ℝ) 1 | (N : ℝ) < h s}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hN_pos).ne' ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal (N : ℝ))⁻¹ * ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) := by gcongr
    have hh_int_fin : ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) ≠ ⊤ := by
      have hfin := hh.2.2.2
      unfold HasFiniteIntegral at hfin
      have hlt : ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal |h s| < ⊤ := by
        simpa only [Real.enorm_eq_ofReal_abs] using hfin
      have hle : ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) ≤
          ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal |h s| :=
        setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun s hs => by rw [abs_of_nonneg (hh.1 s hs)])
      exact (lt_of_le_of_lt hle hlt).ne
    have hinv_zero : Tendsto (fun N : ℕ => (ENNReal.ofReal (N : ℝ))⁻¹) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_atTop_zero]
      intro ε' hε'
      by_cases htop : ε' = ⊤
      · subst htop; exact ⟨0, fun _ _ => le_top⟩
      · have hpos : 0 < ε'.toReal := ENNReal.toReal_pos hε'.ne' htop
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (ε'.toReal)⁻¹
        refine ⟨max N₀ 1, fun N hN => ?_⟩
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right N₀ 1) hN
        have hN_gt : (ε'.toReal)⁻¹ < (N : ℝ) :=
          lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left N₀ 1) hN)
        have hinv_le : (N : ℝ)⁻¹ ≤ ε'.toReal := by
          rw [inv_le_comm₀ (by linarith) hpos]; exact hN_gt.le
        rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal hinv_le
    have hprod_zero : Tendsto (fun N : ℕ =>
        (ENNReal.ofReal (N : ℝ))⁻¹ * ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h s)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hinv_zero (Or.inr hh_int_fin)
    exact le_antisymm (ge_of_tendsto hprod_zero (Filter.eventually_ge_atTop 1 |>.mono hle_N)) zero_le
  have hvi_le_v_ae : ∀ i : ℕ, ∀ᵐ z ∂(volume : Measure (Euc d)), vi (i + 1) z ≤ v z := by
    intro i
    rw [ae_iff]
    refine measure_mono_null ?_ hvEnn_finite_ae
    intro z hz
    simp only [Set.mem_ofPred_eq, not_le] at hz
    have hzQ : z ∈ unitCube d := by
      by_contra hnot
      have h1 : vi (i + 1) z = 0 := by dsimp [vi]; simp only [hnot, ↓reduceIte]
      linarith [hv_nn z]
    refine ⟨hzQ, ?_⟩
    by_contra hne_top
    have hle : ENNReal.ofReal (vi (i + 1) z) ≤ vEnn z := le_iSup (fun j => ENNReal.ofReal (vi (j + 1) z)) i
    have hle' : vi (i + 1) z ≤ v z := by
      dsimp only [v]
      have := ENNReal.toReal_mono hne_top hle
      rwa [ENNReal.toReal_ofReal (hvi_nn (i + 1) z)] at this
    linarith
  have hv_int : Integrable v volume := by
    refine ⟨hv_meas.aestronglyMeasurable, ?_⟩
    show ∫⁻ z, ‖v z‖ₑ < ⊤
    simp_rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hv_nn _)]
    rw [lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hv_nn) hv_meas.aemeasurable]
    have hle_h : ∫⁻ t in Set.Ioi (0 : ℝ), volume {z : Euc d | t < v z} ≤
        ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) := by
      have hstep1 : ∫⁻ t in Set.Ioi (0 : ℝ), volume {z : Euc d | t < v z} ≤
          ∫⁻ t in Set.Ioi (0 : ℝ), volume {s : ℝ | t < h0 s} := by
        apply setLIntegral_mono_ae' measurableSet_Ioi
        filter_upwards with t ht
        have ht0 : 0 < t := ht
        have h1 : {z : Euc d | t < v z} = {z ∈ unitCube d | t < v z} := by
          ext z; simp only [Set.mem_ofPred_eq]
          exact ⟨fun hlt => ⟨by by_contra hnot; rw [hv_supp z hnot] at hlt; linarith, hlt⟩, fun h => h.2⟩
        have h2 : {s : ℝ | t < h0 s} = {s ∈ Set.Ioo (0 : ℝ) 1 | t < h s} := by
          ext s; simp only [Set.mem_ofPred_eq, h0]
          by_cases hs : 0 < s ∧ s < 1
          · simp [hs]
          · simp [hs, not_lt.mpr ht0.le]
        rw [h1, h2]; exact hv_dist_le t ht0.le
      refine le_trans hstep1 ?_
      rw [← lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hh0_nn) hh0_meas.aemeasurable]
      have hfn : (fun s : ℝ => ENNReal.ofReal (h0 s)) =
          (Set.Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (h s)) := by
        ext s; dsimp only [h0]
        by_cases hs : 0 < s ∧ s < 1 <;> simp [Set.mem_Ioo, hs]
      rw [hfn, lintegral_indicator measurableSet_Ioo]
    refine lt_of_le_of_lt hle_h ?_
    have hfin := hh.2.2.2
    unfold HasFiniteIntegral at hfin
    have hlt : ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal |h s| < ⊤ := by
      simpa only [Real.enorm_eq_ofReal_abs] using hfin
    refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun s hs => ?_)) hlt
    rw [abs_of_nonneg (hh.1 s hs)]
  -- Step 1b: For any z ∈ Q landing in obsRegion at scale 2^{-3i} (i ≥ 1), avg_{S_{i,m} G_m} v → ∞
  have havg_div : ∀ (i : ℕ), 1 ≤ i → ∀ z ∈ unitCube d,
      (fun j : Fin d => Int.fract (z j * (2 : ℝ) ^ (3 * i))) ∈ obsRegion d →
      ∀ M : ℝ, ∃ R ∈ homothecyBasis d G, z ∈ R ∧ Metric.diam R ≤ (2 : ℝ) ^ (-(3 * i : ℤ)) ∧
        M < setAvg d R v := by
    intro i hi z hzQ hzObs M
    set x : Euc d := fun j => Int.fract (z j * (2 : ℝ) ^ (3 * i))
    have hxQ : x ∈ unitCube d := obsRegion_subset_unitCube hd hzObs
    set K_hom : Homothety d :=
      { b := fun j => (⌊z j * (2 : ℝ) ^ (3 * i)⌋ : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ))
        L := (2 : ℝ) ^ (-(3 * i : ℤ))
        hL := by positivity }
    have hinv3 : (2 : ℝ) ^ (3 * i) * (2 : ℝ) ^ (-(3 * i : ℤ)) = 1 := by
      rw [← zpow_natCast (2 : ℝ) (3 * i), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    have hKx : K_hom.apply x = z := by
      ext j; unfold K_hom Homothety.apply; dsimp only [x]
      rw [Int.fract]
      calc (⌊z j * (2 : ℝ) ^ (3 * i)⌋ : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ)) +
              (2 : ℝ) ^ (-(3 * i : ℤ)) * (z j * (2 : ℝ) ^ (3 * i) - (⌊z j * (2 : ℝ) ^ (3 * i)⌋ : ℝ))
          = z j * ((2 : ℝ) ^ (3 * i) * (2 : ℝ) ^ (-(3 * i : ℤ))) := by ring
        _ = z j := by rw [hinv3, mul_one]
    have hKQ : K_hom.apply '' unitCube d ⊆ unitCube d := by
      rintro _ ⟨u, huQ, rfl⟩ j _
      have hzj : 0 < z j ∧ z j < 1 := hzQ j (Set.mem_univ j)
      have huj : 0 < u j ∧ u j < 1 := huQ j (Set.mem_univ j)
      have hfl_nn : 0 ≤ ⌊z j * (2 : ℝ) ^ (3 * i)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hzj.1.le (by positivity))
      have hfl_lt : ⌊z j * (2 : ℝ) ^ (3 * i)⌋ < (2 ^ (3 * i) : ℕ) := by
        rw [Int.floor_lt]; push_cast
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (3 * i) := by positivity
        nlinarith
      have hfl_r : (0 : ℝ) ≤ (⌊z j * (2 : ℝ) ^ (3 * i)⌋ : ℝ) := by exact_mod_cast hfl_nn
      have hfl_r1 : (⌊z j * (2 : ℝ) ^ (3 * i)⌋ : ℝ) + 1 ≤ (2 : ℝ) ^ (3 * i) := by
        have : ⌊z j * (2 : ℝ) ^ (3 * i)⌋ + 1 ≤ (2 ^ (3 * i) : ℕ) := by omega
        exact_mod_cast this
      unfold K_hom Homothety.apply; dsimp only
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(3 * i : ℤ)) := by positivity
      constructor
      · have h1 : 0 ≤ (⌊z j * (2 : ℝ) ^ (3 * i)⌋ : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ)) := mul_nonneg hfl_r h2pos.le
        have h2 : 0 < (2 : ℝ) ^ (-(3 * i : ℤ)) * u j := mul_pos h2pos huj.1
        linarith
      · calc (⌊z j * (2 : ℝ) ^ (3 * i)⌋ : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ)) + (2 : ℝ) ^ (-(3 * i : ℤ)) * u j
            < ((⌊z j * (2 : ℝ) ^ (3 * i)⌋ : ℝ) + 1) * (2 : ℝ) ^ (-(3 * i : ℤ)) := by nlinarith
          _ ≤ (2 : ℝ) ^ (3 * i) * (2 : ℝ) ^ (-(3 * i : ℤ)) := mul_le_mul_of_nonneg_right hfl_r1 h2pos.le
          _ = 1 := hinv3
    -- Lower bound on average of v over S_{i,m}(G_m) for every m ≥ 1
    let ωTerm (a : ℕ) : ℝ := h0 ((2 : ℝ) ^ i * bandPt p a) * (2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1))
    have hω_nn : ∀ a, 0 ≤ ωTerm a := fun a =>
      mul_nonneg (mul_nonneg (hh0_nn _) (by positivity)) (sub_nonneg.mpr (bandPt_strictAnti' hp (Nat.lt_succ_self a)).le)
    have havg_m : ∀ m : ℕ, 1 ≤ m →
        ∃ R ∈ homothecyBasis d G, z ∈ R ∧ Metric.diam R ≤ (2 : ℝ) ^ (-(3 * i : ℤ)) ∧
          (1 / (2 * (p + 1))) * ∑ a ∈ Finset.range m, ωTerm a ≤ setAvg d R v := by
      intro m hm
      obtain ⟨am, hamG, hamQ, ham_pos⟩ :=
        exists_anchor_point hd hp hm (seq m hm) (hG_sub m hm) (hG_loss m hm)
      have ha0 : 0 < am 0 := (hamQ 0 (Set.mem_univ 0)).1
      have hx0 : 0 < x 0 := (hxQ 0 (Set.mem_univ 0)).1
      set T := anchorHom am x ha0 hx0
      obtain ⟨hTL_lt1, hTa, hTQ, hTx0⟩ := anchorHom_props hd hamQ ham_pos hzObs
      set S := homothetyComp K_hom T
      set R := S.apply '' G m
      have hR_mem : R ∈ homothecyBasis d G := ⟨m, S, hm, rfl⟩
      have hz_in_R : z ∈ R := ⟨am, hamG, by rw [homothetyComp_apply, hTa, hKx]⟩
      have hG_sub_Q : G m ⊆ unitCube d := by
        refine Set.Subset.trans (hG_sub m hm) ?_
        rcases hd with rfl | rfl
        · unfold StageRealization.Omega envelopeOmega; simp [retainedR_subset_unitCube]
        · exact (envelopeOmega_d2_regular p hp m hm (seq m hm)).1
      have hR_sub_K : R ⊆ K_hom.apply '' unitCube d := by
        rintro _ ⟨w, hwG, rfl⟩
        rw [homothetyComp_apply]
        exact ⟨T.apply w, hTQ ⟨w, hG_sub_Q hwG, rfl⟩, rfl⟩
      have hK_bdd : Bornology.IsBounded (K_hom.apply '' unitCube d) := by
        rw [Metric.isBounded_iff_subset_closedBall (K_hom.apply 0)]
        refine ⟨K_hom.L, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        rw [Metric.mem_closedBall, dist_pi_le_iff K_hom.hL.le]
        intro j; rw [Real.dist_eq]
        have hEq : K_hom.apply u j - K_hom.apply 0 j = K_hom.L * u j := by unfold Homothety.apply; simp
        have huj : 0 < u j ∧ u j < 1 := hu j (Set.mem_univ j)
        rw [hEq, abs_mul, abs_of_pos K_hom.hL, abs_of_pos huj.1]
        nlinarith [huj.2, K_hom.hL]
      have hdiam : Metric.diam R ≤ (2 : ℝ) ^ (-(3 * i : ℤ)) :=
        le_trans (Metric.diam_mono hR_sub_K hK_bdd) (diam_homothety_unitCube_le K_hom)
      refine ⟨R, hR_mem, hz_in_R, hdiam, ?_⟩
      -- Lower bound ∫_R v via bands a < m
      have hG_vol_pos : 0 < volume (G m) := (hG_open m hm).measure_pos volume ⟨am, hamG⟩
      have hG_vol_le : volume (G m) ≤ ENNReal.ofReal ((p + 1) * tau m) :=
        volume_G_le hd hp hm (seq m hm) (hG_sub m hm)
      have hR_vol_pos : 0 < volume R := by
        dsimp only [R]; rw [volume_homothety_image]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos S.hL d)).ne' hG_vol_pos.ne'
      have hR_vol_le : volume R ≤ ENNReal.ofReal (S.L ^ d * ((p + 1) * tau m)) := by
        dsimp only [R]; rw [volume_homothety_image, ENNReal.ofReal_mul (pow_nonneg S.hL.le d)]
        gcongr
      have hR_vol_fin : volume R < ⊤ := lt_of_le_of_lt hR_vol_le ENNReal.ofReal_lt_top
      have hR_toReal_pos : 0 < (volume R).toReal := ENNReal.toReal_pos hR_vol_pos.ne' hR_vol_fin.ne
      -- On S '' (G m ∩ bandSet a), vi i y ≥ h0 (2^i * bandPt p a)
      have hvi_on_band : ∀ a < m, ∀ y ∈ S.apply '' (G m ∩ bandSet d p m a),
          h0 ((2 : ℝ) ^ i * bandPt p a) ≤ vi i y := by
        rintro a ham _ ⟨w, ⟨_, hwB⟩, rfl⟩
        have huQ : T.apply w ∈ unitCube d := hTQ ⟨w, hwB.1, rfl⟩
        have hyQ : S.apply w ∈ unitCube d := by rw [homothetyComp_apply]; exact hKQ ⟨T.apply w, huQ, rfl⟩
        have hfr0 : Int.fract (S.apply w 0 * (2 : ℝ) ^ (3 * i)) = T.apply w 0 := by
          rw [homothetyComp_apply]
          have h0 : K_hom.apply (T.apply w) 0 * (2 : ℝ) ^ (3 * i) =
              (⌊z 0 * (2 : ℝ) ^ (3 * i)⌋ : ℝ) + T.apply w 0 := by
            unfold K_hom Homothety.apply; dsimp only
            calc ((⌊z 0 * (2 : ℝ) ^ (3 * i)⌋ : ℝ) * (2 : ℝ) ^ (-(3 * i : ℤ)) +
                    (2 : ℝ) ^ (-(3 * i : ℤ)) * T.apply w 0) * (2 : ℝ) ^ (3 * i)
                = ((⌊z 0 * (2 : ℝ) ^ (3 * i)⌋ : ℝ) + T.apply w 0) *
                    ((2 : ℝ) ^ (3 * i) * (2 : ℝ) ^ (-(3 * i : ℤ))) := by ring
              _ = (⌊z 0 * (2 : ℝ) ^ (3 * i)⌋ : ℝ) + T.apply w 0 := by rw [hinv3, mul_one]
          rw [h0, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨(huQ 0 (Set.mem_univ 0)).1.le, (huQ 0 (Set.mem_univ 0)).2⟩]
        dsimp only [vi]; simp only [hyQ, ↓reduceIte]; rw [hfr0]
        have hwB2 : w 0 ∈ bandInterval p m a := hwB.2
        unfold bandInterval at hwB2; simp only [ham, ↓reduceIte, Set.mem_Ioo] at hwB2
        have hTw0_lt : T.apply w 0 < bandPt p a := lt_trans (hTx0 w hwB.1).2 hwB2.2
        have hTw0_pos : 0 < T.apply w 0 := (huQ 0 (Set.mem_univ 0)).1
        exact hh0_anti (mul_pos (by positivity) hTw0_pos) (mul_pos (by positivity) (bandPt_pos' p a))
          (mul_le_mul_of_nonneg_left hTw0_lt.le (by positivity))
      -- Sum lintegral lower bounds over disjoint bands a < m
      have hlint_ge : ENNReal.ofReal (S.L ^ d * ((1 / 2 : ℝ) * tau m) * ∑ a ∈ Finset.range m, ωTerm a) ≤
          ∫⁻ y in R, ENNReal.ofReal (v y) := by
        have hvi_le : ∫⁻ y in R, ENNReal.ofReal (vi i y) ≤ ∫⁻ y in R, ENNReal.ofReal (v y) := by
          have hi_eq : i = (i - 1) + 1 := by omega
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_of_ae (hvi_le_v_ae (i - 1))] with y hy
          rw [hi_eq]; exact ENNReal.ofReal_le_ofReal hy
        refine le_trans ?_ hvi_le
        let piece (a : ℕ) : Set (Euc d) := S.apply '' (G m ∩ bandSet d p m a)
        have hpiece_open : ∀ a < m, IsOpen (piece a) := fun a ham => by
          apply homothety_apply_isOpen
          have hband_open : IsOpen (bandSet d p m a) := by
            have hI : IsOpen (bandInterval p m a) := by unfold bandInterval; simp [ham, isOpen_Ioo]
            exact hQ_open.inter (hI.preimage (continuous_apply 0))
          exact (hG_open m hm).inter hband_open
        have hpiece_disj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) piece := by
          intro a₁ ha₁ a₂ ha₂ hne
          change Disjoint (piece a₁) (piece a₂)
          rw [Set.disjoint_left]
          rintro _ ⟨w₁, ⟨_, hw₁⟩, rfl⟩ ⟨w₂, ⟨_, hw₂⟩, hEq⟩
          have hw_eq := homothety_apply_injective S hEq
          subst hw_eq
          exact Set.disjoint_left.mp
            (bandInterval_disjoint hp m (Finset.mem_range.mp ha₁).le (Finset.mem_range.mp ha₂).le hne)
            hw₁.2 hw₂.2
        have hunion_sub : (⋃ a ∈ Finset.range m, piece a) ⊆ R :=
          Set.iUnion₂_subset fun _ _ => Set.image_mono Set.inter_subset_left
        calc ENNReal.ofReal (S.L ^ d * ((1 / 2 : ℝ) * tau m) * ∑ a ∈ Finset.range m, ωTerm a)
            = ∑ a ∈ Finset.range m, ENNReal.ofReal (h0 ((2 : ℝ) ^ i * bandPt p a)) *
                ENNReal.ofReal (S.L ^ d * ((1 / 2 : ℝ) * tau m * (2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1)))) := by
              rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
              · apply Finset.sum_congr rfl; intro a _
                rw [← ENNReal.ofReal_mul (hh0_nn _)]
                congr 1; dsimp only [ωTerm]; ring
              · intro a _; exact mul_nonneg (mul_nonneg (pow_nonneg S.hL.le d) (mul_nonneg (by norm_num) (tau_pos m).le)) (hω_nn a)
          _ ≤ ∑ a ∈ Finset.range m, ENNReal.ofReal (h0 ((2 : ℝ) ^ i * bandPt p a)) * volume (piece a) := by
              apply Finset.sum_le_sum; intro a ha
              have ham : a < m := Finset.mem_range.mp ha
              gcongr
              dsimp only [piece]
              rw [volume_homothety_image, ENNReal.ofReal_mul (pow_nonneg S.hL.le d)]
              gcongr
              have hgb := volume_G_inter_band_ge hd hp hm (seq m hm) (hG_loss m hm) ham.le
              simpa only [ham, ↓reduceIte] using hgb
          _ ≤ ∑ a ∈ Finset.range m, ∫⁻ y in piece a, ENNReal.ofReal (vi i y) := by
              apply Finset.sum_le_sum; intro a ha
              have ham : a < m := Finset.mem_range.mp ha
              rw [← setLIntegral_const]
              exact setLIntegral_mono_ae' (hpiece_open a ham).measurableSet
                (ae_of_all _ fun y hy => ENNReal.ofReal_le_ofReal (hvi_on_band a ham y hy))
          _ = ∫⁻ y in (⋃ a ∈ Finset.range m, piece a), ENNReal.ofReal (vi i y) :=
              (lintegral_biUnion_finset hpiece_disj (fun a ha => (hpiece_open a (Finset.mem_range.mp ha)).measurableSet) _).symm
          _ ≤ ∫⁻ y in R, ENNReal.ofReal (vi i y) := lintegral_mono_set hunion_sub
      -- Convert lintegral bound to real setAvg bound
      have hsetAvg_eq : ENNReal.ofReal (setAvg d R v) = (∫⁻ y in R, ENNReal.ofReal (v y)) / volume R := by
        unfold setAvg
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hR_toReal_pos.le),
          ENNReal.ofReal_inv_of_pos hR_toReal_pos, ENNReal.ofReal_toReal hR_vol_fin.ne,
          ofReal_integral_eq_lintegral_ofReal hv_int.integrableOn (ae_of_all _ hv_nn),
          ENNReal.div_eq_inv_mul]
      have hden_pos : (0 : ℝ) < S.L ^ d * ((p + 1) * tau m) := by
        have := S.hL; have := tau_pos m; positivity
      have havg_enn : ENNReal.ofReal ((1 / (2 * (p + 1))) * ∑ a ∈ Finset.range m, ωTerm a) ≤
          ENNReal.ofReal (setAvg d R v) := by
        rw [hsetAvg_eq]
        calc ENNReal.ofReal ((1 / (2 * (p + 1))) * ∑ a ∈ Finset.range m, ωTerm a)
            = ENNReal.ofReal (S.L ^ d * ((1 / 2 : ℝ) * tau m) * ∑ a ∈ Finset.range m, ωTerm a) /
                ENNReal.ofReal (S.L ^ d * ((p + 1) * tau m)) := by
              rw [← ENNReal.ofReal_div_of_pos hden_pos]
              congr 1; field_simp [(pow_pos S.hL d).ne', (tau_pos m).ne', (show p + 1 ≠ 0 by linarith)]
          _ ≤ (∫⁻ y in R, ENNReal.ofReal (v y)) / volume R := ENNReal.div_le_div hlint_ge hR_vol_le
      have havg_nn : 0 ≤ setAvg d R v := by
        unfold setAvg
        exact mul_nonneg (inv_nonneg.mpr hR_toReal_pos.le) (integral_nonneg hv_nn)
      exact (ENNReal.ofReal_le_ofReal_iff havg_nn).mp havg_enn
    -- Now prove ∑_{a=0}^{m-1} ωTerm a → ∞ as m → ∞ (using lorentzL p h = ⊤)
    set Cp : ℝ := 4 * p * ((2 : ℝ) ^ bandExp p 1) ^ (1 / p)
    have hCp_pos : 0 < Cp := by dsimp [Cp]; positivity
    have hband_comp : ∀ a : ℕ,
        ∫⁻ X in Set.Ioo (bandPt p (a + 1)) (bandPt p a),
          ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p))) ≤
        ENNReal.ofReal (Cp * ωTerm (a + 1)) := by
      intro a
      have hta_pos := bandPt_pos' p a
      have hta1_pos := bandPt_pos' p (a + 1)
      have hlt : bandPt p (a + 1) < bandPt p a := bandPt_strictAnti' hp (Nat.lt_succ_self a)
      have hmono_h : ∀ X ∈ Set.Ioo (bandPt p (a + 1)) (bandPt p a),
          ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p))) ≤
            ENNReal.ofReal (h0 ((2 : ℝ) ^ i * bandPt p (a + 1))) *
              ENNReal.ofReal (X ^ (-(1 / conjExp p))) := by
        intro X hX
        rw [← ENNReal.ofReal_mul (hh0_nn _)]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (lt_trans hta1_pos hX.1).le _)
        exact hh0_anti (mul_pos (by positivity) hta1_pos)
          (mul_pos (by positivity) (lt_trans hta1_pos hX.1))
          (mul_le_mul_of_nonneg_left hX.1.le (by positivity))
      calc ∫⁻ X in Set.Ioo (bandPt p (a + 1)) (bandPt p a),
              ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p)))
          ≤ ∫⁻ X in Set.Ioo (bandPt p (a + 1)) (bandPt p a),
              ENNReal.ofReal (h0 ((2 : ℝ) ^ i * bandPt p (a + 1))) *
                ENNReal.ofReal (X ^ (-(1 / conjExp p))) :=
            setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hmono_h)
        _ = ENNReal.ofReal (h0 ((2 : ℝ) ^ i * bandPt p (a + 1))) *
              ∫⁻ X in Set.Ioo (bandPt p (a + 1)) (bandPt p a), ENNReal.ofReal (X ^ (-(1 / conjExp p))) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
        _ ≤ ENNReal.ofReal (h0 ((2 : ℝ) ^ i * bandPt p (a + 1))) *
              ∫⁻ X in Set.Ioo (0 : ℝ) (bandPt p a), ENNReal.ofReal (X ^ (-(1 / conjExp p))) := by
            apply mul_le_mul_of_nonneg_left
            · exact lintegral_mono_set (fun X hX => ⟨lt_trans hta1_pos hX.1, hX.2⟩)
            · exact zero_le
        _ = ENNReal.ofReal (h0 ((2 : ℝ) ^ i * bandPt p (a + 1)) * (p * (bandPt p a) ^ (1 / p))) := by
            rw [lintegral_Ioo_rpow_neg_inv_conjExp hp hta_pos.le, ← ENNReal.ofReal_mul (hh0_nn _)]
        _ ≤ ENNReal.ofReal (Cp * ωTerm (a + 1)) := by
            apply ENNReal.ofReal_le_ofReal
            -- Prove (bandPt p a)^(1/p) ≤ 4 * (2^(bandExp p 1))^(1/p) * 2^(a+1) * (t_{a+1} - t_{a+2})
            have hratio1 := (bandPt_ratio_bounds hp a).2
            have hratio2 := (bandPt_ratio_bounds hp (a + 1)).1
            have hta1_lo := (bandPt_rpow_bounds hp (a + 1)).1
            have hta_p_le : (bandPt p a) ^ (1 / p) ≤
                ((2 : ℝ) ^ bandExp p 1) ^ (1 / p) * (bandPt p (a + 1)) ^ (1 / p) := by
              rw [← Real.mul_rpow (by positivity) hta1_pos.le]
              exact Real.rpow_le_rpow hta_pos.le hratio1 (by positivity)
            have hta1_negq : (bandPt p (a + 1)) ^ (-(1 / conjExp p)) ≤ 2 * (2 : ℝ) ^ (a + 1) := by
              have h1 : ((1 / 2 : ℝ) * (2 : ℝ) ^ (-((a + 1 : ℕ) : ℝ) * conjExp p)) ^ (-(1 / conjExp p)) =
                  (2 : ℝ) ^ (1 / conjExp p) * (2 : ℝ) ^ (a + 1) := by
                rw [Real.mul_rpow (by norm_num) (by positivity),
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                have hexp : -((a + 1 : ℕ) : ℝ) * conjExp p * -(1 / conjExp p) = ((a + 1 : ℕ) : ℝ) := by
                  have hq0 : conjExp p ≠ 0 := by linarith
                  field_simp [hq0]
                rw [hexp, Real.rpow_natCast, one_div, Real.inv_rpow (by norm_num),
                  Real.rpow_neg (by norm_num), inv_inv]
              have h2 : (bandPt p (a + 1)) ^ (-(1 / conjExp p)) ≤
                  ((1 / 2 : ℝ) * (2 : ℝ) ^ (-((a + 1 : ℕ) : ℝ) * conjExp p)) ^ (-(1 / conjExp p)) := by
                rw [Real.rpow_neg hta1_pos.le, Real.rpow_neg (by positivity)]
                exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
                  (Real.rpow_le_rpow (by positivity) hta1_lo.le (by positivity))
              have h2q : (2 : ℝ) ^ (1 / conjExp p) ≤ 2 := by
                calc (2 : ℝ) ^ (1 / conjExp p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one (by linarith)]; exact hq.le)
                  _ = 2 := Real.rpow_one 2
              rw [h1] at h2
              exact le_trans h2 (mul_le_mul_of_nonneg_right h2q (by positivity))
            have hta1_p : (bandPt p (a + 1)) ^ (1 / p) =
                (bandPt p (a + 1)) ^ (-(1 / conjExp p)) * bandPt p (a + 1) := by
              rw [← Real.rpow_add_one hta1_pos.ne']; congr 1; linarith [hid.1]
            have hdiff2 : bandPt p (a + 1) ≤ 2 * (bandPt p (a + 1) - bandPt p (a + 2)) := by linarith
            have hkey : (bandPt p a) ^ (1 / p) ≤
                4 * ((2 : ℝ) ^ bandExp p 1) ^ (1 / p) * (2 : ℝ) ^ (a + 1) *
                  (bandPt p (a + 1) - bandPt p (a + 2)) := by
              calc (bandPt p a) ^ (1 / p)
                  ≤ ((2 : ℝ) ^ bandExp p 1) ^ (1 / p) *
                      ((bandPt p (a + 1)) ^ (-(1 / conjExp p)) * bandPt p (a + 1)) := by
                    rw [← hta1_p]; exact hta_p_le
                _ ≤ ((2 : ℝ) ^ bandExp p 1) ^ (1 / p) *
                      ((2 * (2 : ℝ) ^ (a + 1)) * (2 * (bandPt p (a + 1) - bandPt p (a + 2)))) := by
                    apply mul_le_mul_of_nonneg_left _ (by positivity)
                    exact mul_le_mul hta1_negq hdiff2 hta1_pos.le (by positivity)
                _ = 4 * ((2 : ℝ) ^ bandExp p 1) ^ (1 / p) * (2 : ℝ) ^ (a + 1) *
                      (bandPt p (a + 1) - bandPt p (a + 2)) := by ring
            have hEqR : Cp * ωTerm (a + 1) =
                h0 ((2 : ℝ) ^ i * bandPt p (a + 1)) *
                  (p * (4 * ((2 : ℝ) ^ bandExp p 1) ^ (1 / p) * (2 : ℝ) ^ (a + 1) *
                    (bandPt p (a + 1) - bandPt p (a + 2)))) := by
              dsimp only [Cp, ωTerm]; ring
            rw [hEqR]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkey hp0.le) (hh0_nn _)
    -- Sum hband_comp from a = 0 to m - 2 to get ∫_{t_{m-1}}^1 ... ≤ ofReal (Cp * ∑_{a < m} ωTerm a)
    have htail_bound : ∀ m : ℕ, 2 ≤ m →
        ∫⁻ X in Set.Ioo (bandPt p (m - 1)) 1,
          ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p))) ≤
        ENNReal.ofReal (Cp * ∑ a ∈ Finset.range m, ωTerm a) := by
      intro m hm2
      have hcover : Set.Ioo (bandPt p (m - 1)) 1 ⊆
          (⋃ a ∈ Finset.range (m - 1), Set.Ioo (bandPt p (a + 1)) (bandPt p a)) ∪
          (⋃ a ∈ Finset.range m, {bandPt p a}) := by
        intro X ⟨hXlo, hXhi⟩
        by_cases hpt : X ∈ ⋃ a ∈ Finset.range m, {bandPt p a}
        · exact Or.inr hpt
        · left
          have hne : ∀ a < m, X ≠ bandPt p a := fun a ha hEq =>
            hpt (Set.mem_iUnion₂.mpr ⟨a, Finset.mem_range.mpr ha, hEq⟩)
          let S := (Finset.range m).filter (fun a => X < bandPt p a)
          have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by rw [bandPt_zero']; exact hXhi⟩⟩
          set a := S.max' hSne
          have ha_mem : a ∈ Finset.range m ∧ X < bandPt p a :=
            Finset.mem_filter.mp (Finset.max'_mem S hSne)
          have ha_lt : a < m - 1 := by
            have ha_m : a < m := Finset.mem_range.mp ha_mem.1
            rcases eq_or_lt_of_le (show a ≤ m - 1 by omega) with ha_eq | hlt
            · have h2 := ha_mem.2; rw [ha_eq] at h2; linarith
            · exact hlt
          have ha1_gt : bandPt p (a + 1) < X := by
            have hnot : ¬ (X < bandPt p (a + 1)) := fun hlt => by
              have := Finset.le_max' S (a + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩)
              omega
            exact lt_of_le_of_ne (not_lt.mp hnot) (hne (a + 1) (by omega)).symm
          exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_range.mpr ha_lt, ha1_gt, ha_mem.2⟩
      have hpts_zero : volume (⋃ a ∈ Finset.range m, {bandPt p a}) = 0 :=
        (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun _ _ => Real.volume_singleton
      calc ∫⁻ X in Set.Ioo (bandPt p (m - 1)) 1,
              ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p)))
          ≤ ∫⁻ X in (⋃ a ∈ Finset.range (m - 1), Set.Ioo (bandPt p (a + 1)) (bandPt p a)) ∪
              (⋃ a ∈ Finset.range m, {bandPt p a}),
              ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p))) := lintegral_mono_set hcover
        _ ≤ (∫⁻ X in ⋃ a ∈ Finset.range (m - 1), Set.Ioo (bandPt p (a + 1)) (bandPt p a),
              ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p)))) +
            (∫⁻ X in ⋃ a ∈ Finset.range m, {bandPt p a},
              ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p)))) := lintegral_union_le _ _ _
        _ = ∫⁻ X in ⋃ a ∈ Finset.range (m - 1), Set.Ioo (bandPt p (a + 1)) (bandPt p a),
              ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p))) := by
            rw [Measure.restrict_eq_zero.mpr hpts_zero, lintegral_zero_measure, add_zero]
        _ ≤ ∑ a ∈ Finset.range (m - 1), ∫⁻ X in Set.Ioo (bandPt p (a + 1)) (bandPt p a),
              ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p))) :=
            lintegral_biUnion_finset_le' _ _ _
        _ ≤ ∑ a ∈ Finset.range (m - 1), ENNReal.ofReal (Cp * ωTerm (a + 1)) :=
            Finset.sum_le_sum fun a _ => hband_comp a
        _ = ENNReal.ofReal (Cp * ∑ a ∈ Finset.range (m - 1), ωTerm (a + 1)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg hCp_pos.le (hω_nn (a + 1))),
              ← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (Cp * ∑ a ∈ Finset.range m, ωTerm a) := by
            apply ENNReal.ofReal_le_ofReal
            apply mul_le_mul_of_nonneg_left _ hCp_pos.le
            have hm_eq : m = (m - 1) + 1 := by omega
            conv_rhs => rw [hm_eq, Finset.sum_range_succ']
            linarith [hω_nn 0]
    -- Show ∫⁻ X in Ioo 0 1, ofReal (h0 (2^i * X) * X^(-1/q)) = ⊤
    have hscaled_top : ∫⁻ X in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p))) = ⊤ := by
      have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
      have hsub_ge : ∫⁻ X in Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-(i : ℤ))),
          ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p))) ≤
          ∫⁻ X in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p))) :=
        lintegral_mono_set fun X hX => ⟨hX.1, lt_of_lt_of_le hX.2 (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))⟩
      -- Change variable s = 2^i * X via Real.map_volume_mul_left
      have hchg : ∫⁻ X in Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-(i : ℤ))),
          ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p))) =
          ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℤ)) * ((2 : ℝ) ^ i) ^ (1 / conjExp p)) * lorentzL p h := by
        have hpt : ∀ X ∈ Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-(i : ℤ))),
            ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p))) =
            ENNReal.ofReal (((2 : ℝ) ^ i) ^ (1 / conjExp p)) *
              ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * ((2 : ℝ) ^ i * X) ^ (-(1 / conjExp p))) := by
          intro X hX
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow h2i_pos.le hX.1.le, Real.rpow_neg h2i_pos.le]
          have hcancel : ((2 : ℝ) ^ i) ^ (1 / conjExp p) * (((2 : ℝ) ^ i) ^ (1 / conjExp p))⁻¹ = 1 :=
            mul_inv_cancel₀ (Real.rpow_pos_of_pos h2i_pos _).ne'
          calc h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p))
              = ((2 : ℝ) ^ i) ^ (1 / conjExp p) * (((2 : ℝ) ^ i) ^ (1 / conjExp p))⁻¹ *
                  (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p))) := by rw [hcancel, one_mul]
            _ = _ := by ring
        let g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (h0 s * s ^ (-(1 / conjExp p)))
        have hg_meas : Measurable g :=
          ENNReal.measurable_ofReal.comp (hh0_meas.mul (measurable_id.pow_const _))
        rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
        have hconst_pull : ∫⁻ X in Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-(i : ℤ))),
            ENNReal.ofReal (((2 : ℝ) ^ i) ^ (1 / conjExp p)) * g ((2 : ℝ) ^ i * X) =
            ENNReal.ofReal (((2 : ℝ) ^ i) ^ (1 / conjExp p)) *
              ∫⁻ X in Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-(i : ℤ))), g ((2 : ℝ) ^ i * X) :=
          lintegral_const_mul _ (hg_meas.comp (measurable_const.mul measurable_id))
        change ∫⁻ X in Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-(i : ℤ))),
            ENNReal.ofReal (((2 : ℝ) ^ i) ^ (1 / conjExp p)) * g ((2 : ℝ) ^ i * X) = _
        rw [hconst_pull]
        have hpre : (fun X : ℝ => (2 : ℝ) ^ i * X) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-(i : ℤ))) := by
          ext X; simp only [Set.mem_preimage, Set.mem_Ioo]
          have hinv : (2 : ℝ) ^ (-(i : ℤ)) = ((2 : ℝ) ^ i)⁻¹ := by rw [zpow_neg, zpow_natCast]
          rw [hinv, mul_pos_iff_of_pos_left h2i_pos]
          constructor
          · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
            have h3 := (lt_inv_mul_iff₀ h2i_pos).mpr (by linarith : (2 : ℝ) ^ i * X < 1)
            simpa [mul_one] using h3
          · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
            have := mul_lt_mul_of_pos_left h2 h2i_pos
            rwa [mul_inv_cancel₀ h2i_pos.ne'] at this
        have hmap : ∫⁻ X in Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-(i : ℤ))), g ((2 : ℝ) ^ i * X) =
            ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℤ))) * ∫⁻ s in Set.Ioo (0 : ℝ) 1, g s := by
          have hpre_meas : MeasurableSet ((fun X : ℝ => (2 : ℝ) ^ i * X) ⁻¹' Set.Ioo (0 : ℝ) 1) :=
            measurableSet_Ioo.preimage (measurable_const.mul measurable_id)
          rw [← hpre, ← lintegral_indicator hpre_meas]
          have hind : (fun X : ℝ => ((fun X => (2 : ℝ) ^ i * X) ⁻¹' Set.Ioo (0 : ℝ) 1).indicator (fun X => g ((2 : ℝ) ^ i * X)) X) =
              fun X => ((Set.Ioo (0 : ℝ) 1).indicator g) ((2 : ℝ) ^ i * X) := by
            ext X
            by_cases hX : (2 : ℝ) ^ i * X ∈ Set.Ioo (0 : ℝ) 1
            · rw [Set.indicator_of_mem (show X ∈ (fun X : ℝ => (2 : ℝ) ^ i * X) ⁻¹' Set.Ioo (0 : ℝ) 1 from hX),
                Set.indicator_of_mem hX]
            · rw [Set.indicator_of_notMem (show X ∉ (fun X : ℝ => (2 : ℝ) ^ i * X) ⁻¹' Set.Ioo (0 : ℝ) 1 from hX),
                Set.indicator_of_notMem hX]
          have hmul_meas : Measurable (fun X : ℝ => (2 : ℝ) ^ i * X) := measurable_const.mul measurable_id
          rw [hind, ← lintegral_map (hg_meas.indicator measurableSet_Ioo) hmul_meas,
            Real.map_volume_mul_left h2i_pos.ne', lintegral_smul_measure, smul_eq_mul,
            lintegral_indicator measurableSet_Ioo, abs_of_pos (inv_pos.mpr h2i_pos),
            ← zpow_natCast (2 : ℝ) i, ← zpow_neg]
        rw [hmap, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm (((2 : ℝ) ^ i) ^ (1 / conjExp p))]
        congr 1
        unfold lorentzL
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro s hs; dsimp only [g, h0]; simp only [hs.1, hs.2, and_self, ↓reduceIte]
      rw [hchg, hL, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hsub_ge
      exact top_le_iff.mp hsub_ge
    -- Exhaust Ioo 0 1 by Ioo (bandPt p (m - 1)) 1 to find m ≥ 2 with average > M
    have hsup_top : ⨆ n : ℕ, ∫⁻ X in Set.Ioo (bandPt p (n + 1)) 1,
        ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p))) = ⊤ := by
      let U (n : ℕ) : Set ℝ := Set.Ioo (bandPt p (n + 1)) 1
      have hU_mono : Monotone U := fun n₁ n₂ h12 X hX =>
        ⟨lt_of_le_of_lt ((bandPt_strictAnti' hp).antitone (Nat.add_le_add_right h12 1)) hX.1, hX.2⟩
      have hU_union : (⋃ n : ℕ, U n) = Set.Ioo (0 : ℝ) 1 := by
        ext X; simp only [Set.mem_iUnion, U, Set.mem_Ioo]
        constructor
        · rintro ⟨n, h1, h2⟩; exact ⟨lt_trans (bandPt_pos' p (n + 1)) h1, h2⟩
        · rintro ⟨hX0, hX1⟩
          have hbase : 1 < (2 : ℝ) ^ conjExp p := Real.one_lt_rpow (by norm_num) (by linarith)
          obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt X⁻¹ hbase
          refine ⟨n, ?_, hX1⟩
          have hle : bandPt p (n + 1) ≤ (((2 : ℝ) ^ conjExp p) ^ (n + 1))⁻¹ := by
            have h1 := (bandPt_rpow_bounds hp (n + 1)).2
            calc bandPt p (n + 1) ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * conjExp p) := h1
              _ = ((2 : ℝ) ^ conjExp p) ^ (-((n + 1 : ℕ) : ℝ)) := by
                  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
              _ = (((2 : ℝ) ^ conjExp p) ^ (n + 1))⁻¹ := by
                  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
          have hlt2 : (((2 : ℝ) ^ conjExp p) ^ (n + 1))⁻¹ < X := by
            rw [inv_lt_comm₀ (by positivity) hX0]
            exact lt_of_lt_of_le hn (pow_le_pow_right₀ hbase.le (Nat.le_succ n))
          exact lt_of_le_of_lt hle hlt2
      let F : ℝ → ℝ≥0∞ := fun X => ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p)))
      have hF_meas : Measurable F :=
        ENNReal.measurable_ofReal.comp ((hh0_meas.comp (measurable_const.mul measurable_id)).mul
          (measurable_id.pow_const _))
      have hpt : (⋃ n, U n).indicator F = fun X => ⨆ n : ℕ, (U n).indicator F X := by
        ext X
        by_cases hX : X ∈ ⋃ n, U n
        · rw [Set.indicator_of_mem hX]
          rcases Set.mem_iUnion.mp hX with ⟨n₀, hn₀⟩
          exact le_antisymm (le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀]))
            (iSup_le fun n => Set.indicator_le_self _ _ X)
        · rw [Set.indicator_of_notMem hX]
          exact le_antisymm zero_le (iSup_le fun n => by
            rw [Set.indicator_of_notMem (fun h => hX (Set.mem_iUnion.mpr ⟨n, h⟩))])
      have hEq_sup : ∫⁻ X in Set.Ioo (0 : ℝ) 1, F X = ⨆ n : ℕ, ∫⁻ X in U n, F X := by
        rw [← hU_union, ← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioo),
          hpt, lintegral_iSup (fun n => hF_meas.indicator measurableSet_Ioo)
            (fun n₁ n₂ h12 X => Set.indicator_le_indicator_of_subset (hU_mono h12) (fun _ => zero_le) X)]
        congr 1; ext n; exact lintegral_indicator measurableSet_Ioo _
      rw [← hEq_sup]; exact hscaled_top
    set target : ℝ := Cp * (2 * (p + 1) * max M 0 + 1)
    have hlt_top : ENNReal.ofReal target < ⨆ n : ℕ, ∫⁻ X in Set.Ioo (bandPt p (n + 1)) 1,
        ENNReal.ofReal (h0 ((2 : ℝ) ^ i * X) * X ^ (-(1 / conjExp p))) := by
      rw [hsup_top]; exact ENNReal.ofReal_lt_top
    rw [lt_iSup_iff] at hlt_top
    rcases hlt_top with ⟨n, hn⟩
    have hm_bound := htail_bound (n + 2) (by omega)
    have hsub2 : n + 2 - 1 = n + 1 := by omega
    rw [hsub2] at hm_bound
    have hsum_gt : ENNReal.ofReal target < ENNReal.ofReal (Cp * ∑ a ∈ Finset.range (n + 2), ωTerm a) :=
      lt_of_lt_of_le hn hm_bound
    have hsum_gt_real : target < Cp * ∑ a ∈ Finset.range (n + 2), ωTerm a :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by dsimp [target]; positivity)).mp hsum_gt
    have havg_gt : M < (1 / (2 * (p + 1))) * ∑ a ∈ Finset.range (n + 2), ωTerm a := by
      have h1 : 2 * (p + 1) * max M 0 + 1 < ∑ a ∈ Finset.range (n + 2), ωTerm a :=
        lt_of_mul_lt_mul_left hsum_gt_real hCp_pos.le
      have hp1 : 0 < 2 * (p + 1) := by linarith
      have h2 : M ≤ max M 0 := le_max_left M 0
      rw [one_div_mul_eq_div, lt_div_iff₀ hp1]
      nlinarith
    obtain ⟨R, hRB, hzR, hdiam, havg_le⟩ := havg_m (n + 2) (by omega)
    exact ⟨R, hRB, hzR, hdiam, lt_of_lt_of_le havg_gt havg_le⟩
  -- Deduce LimsupAvgInfOn for v
  have hv_div : LimsupAvgInfOn d (homothecyBasis d G) v (unitCube d) := by
    unfold LimsupAvgInfOn
    filter_upwards [ae_infinitely_many_obsRegion hd, ae_restrict_mem hQ_meas] with z hz hzQ M δ hδ
    have hbase : 1 < (8 : ℝ) := by norm_num
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt δ⁻¹ hbase
    obtain ⟨i, hi, hiObs⟩ := hz N
    have hi1 : 1 ≤ i := le_trans (le_max_right N 1) hi
    have hiN : N ≤ i := le_trans (le_max_left N 1) hi
    obtain ⟨R, hRB, hzR, hdiam, havg⟩ := havg_div i hi1 z hzQ hiObs M
    refine ⟨R, hRB, hzR, lt_of_le_of_lt hdiam ?_, havg⟩
    have h2_eq : (2 : ℝ) ^ (-(3 * i : ℤ)) = ((8 : ℝ) ^ i)⁻¹ := by
      have hexp : -(3 * i : ℤ) = -((3 * i : ℕ) : ℤ) := by push_cast; rfl
      rw [hexp, zpow_neg, zpow_natCast, pow_mul]; norm_num
    rw [h2_eq, inv_lt_comm₀ (by positivity) hδ]
    exact lt_of_lt_of_le hN (pow_le_pow_right₀ hbase.le hiN)
  -- Step 2: Rank function U(z) = |{w ∈ Q : v w > v z}| + |{w ∈ Q : v w = v z ∧ w 0 < z 0}|
  let U : Euc d → ℝ := fun z =>
    (volume {w ∈ unitCube d | v z < v w}).toReal +
    (volume {w ∈ unitCube d | v w = v z ∧ w 0 < z 0}).toReal
  have hU_meas : Measurable U := by
    have h1 : Measurable (fun z : Euc d => (volume {w ∈ unitCube d | v z < v w}).toReal) := by
      have hanti : Antitone (fun y : ℝ => volume {w ∈ unitCube d | y < v w}) :=
        fun y₁ y₂ h12 => measure_mono fun w ⟨hwQ, hw⟩ => ⟨hwQ, lt_of_le_of_lt h12 hw⟩
      exact (measurable_of_antitone_ennreal hanti).ennreal_toReal.comp hv_meas
    have h2 : Measurable (fun z : Euc d => (volume {w ∈ unitCube d | v w = v z ∧ w 0 < z 0}).toReal) := by
      let K2 : Euc d × Euc d → ℝ≥0∞ := fun zw =>
        if zw.2 ∈ unitCube d ∧ v zw.2 = v zw.1 ∧ zw.2 0 < zw.1 0 then 1 else 0
      have hK2_meas : Measurable K2 := by
        refine Measurable.ite ?_ measurable_const measurable_const
        exact (hQ_meas.preimage measurable_snd).inter
          ((measurableSet_eq_fun (hv_meas.comp measurable_snd) (hv_meas.comp measurable_fst)).inter
            (measurableSet_lt ((measurable_pi_apply 0).comp measurable_snd)
              ((measurable_pi_apply 0).comp measurable_fst)))
      have hEq : (fun z : Euc d => volume {w ∈ unitCube d | v w = v z ∧ w 0 < z 0}) =
          fun z => ∫⁻ w, K2 (z, w) := by
        ext z
        have hS_meas : MeasurableSet {w ∈ unitCube d | v w = v z ∧ w 0 < z 0} :=
          hQ_meas.inter ((measurableSet_eq_fun hv_meas measurable_const).inter
            (measurableSet_lt (measurable_pi_apply 0) measurable_const))
        have hind : (fun w => K2 (z, w)) = {w ∈ unitCube d | v w = v z ∧ w 0 < z 0}.indicator (fun _ => (1 : ℝ≥0∞)) := by
          ext w; dsimp only [K2]
          by_cases hw : w ∈ unitCube d ∧ v w = v z ∧ w 0 < z 0
          · have hw' : w ∈ {w ∈ unitCube d | v w = v z ∧ w 0 < z 0} := hw
            simp only [hw.1, hw.2.1, hw.2.2, and_self, ↓reduceIte, Set.indicator_of_mem hw']
          · have hw' : w ∉ {w ∈ unitCube d | v w = v z ∧ w 0 < z 0} := hw
            simp only [hw, ↓reduceIte, Set.indicator_of_notMem hw']
        rw [hind, lintegral_indicator hS_meas, setLIntegral_const, one_mul]
      have hmeas_enn : Measurable (fun z : Euc d => volume {w ∈ unitCube d | v w = v z ∧ w 0 < z 0}) := by
        rw [hEq]; exact hK2_meas.lintegral_prod_right'
      exact hmeas_enn.ennreal_toReal
    exact h1.add h2
  have hU_bounds : ∀ z : Euc d, 0 ≤ U z ∧ U z ≤ 1 := by
    intro z
    refine ⟨add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
    set A1 := {w ∈ unitCube d | v z < v w}
    set A2 := {w ∈ unitCube d | v w = v z ∧ w 0 < z 0}
    have hA1_fin : volume A1 ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
    have hA2_fin : volume A2 ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
    have hdisj : Disjoint A1 A2 := Set.disjoint_left.mpr fun w h1 h2 => ne_of_gt h1.2 h2.2.1
    have hA2_meas : MeasurableSet A2 :=
      hQ_meas.inter ((measurableSet_eq_fun hv_meas measurable_const).inter
        (measurableSet_lt (measurable_pi_apply 0) measurable_const))
    have hsum : volume A1 + volume A2 ≤ 1 := by
      rw [← measure_union hdisj hA2_meas, ← volume_unitCube d]
      exact measure_mono (Set.union_subset (fun _ hw => hw.1) (fun _ hw => hw.1))
    change (volume A1).toReal + (volume A2).toReal ≤ 1
    rw [← ENNReal.toReal_add hA1_fin hA2_fin]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hsum
  -- Decreasing rearrangement vStar(t) = sInf {b ≥ 0 | |{w ∈ Q : b < v w}| ≤ t}
  let vStar (t : ℝ) : ℝ :=
    sInf {b : ℝ | 0 ≤ b ∧ (volume {w ∈ unitCube d | b < v w}).toReal ≤ t}
  have hSt_ne : ∀ t : ℝ, 0 < t →
      {b : ℝ | 0 ≤ b ∧ (volume {w ∈ unitCube d | b < v w}).toReal ≤ t}.Nonempty := by
    intro t ht
    have hfin := hv_int.2
    unfold HasFiniteIntegral at hfin
    have hlt_top : ∫⁻ z, ENNReal.ofReal (v z) < ⊤ := by
      simpa only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hv_nn _)] using hfin
    set I := (∫⁻ z, ENNReal.ofReal (v z)).toReal
    set b := I / t + 1
    have hb_pos : 0 < b := by
      have : 0 ≤ I / t := div_nonneg ENNReal.toReal_nonneg ht.le
      linarith
    refine ⟨b, hb_pos.le, ?_⟩
    have hmarkov : ENNReal.ofReal b * volume {w ∈ unitCube d | b < v w} ≤ ∫⁻ z, ENNReal.ofReal (v z) := by
      calc ENNReal.ofReal b * volume {w ∈ unitCube d | b < v w}
          = ∫⁻ _w in {w ∈ unitCube d | b < v w}, ENNReal.ofReal b := by rw [setLIntegral_const]
        _ ≤ ∫⁻ w in {w ∈ unitCube d | b < v w}, ENNReal.ofReal (v w) :=
            setLIntegral_mono_ae' (hQ_meas.inter (measurableSet_lt measurable_const hv_meas))
              (ae_of_all _ fun w hw => ENNReal.ofReal_le_ofReal hw.2.le)
        _ ≤ ∫⁻ z, ENNReal.ofReal (v z) := setLIntegral_le_lintegral _ _
    have hvol_fin : volume {w ∈ unitCube d | b < v w} ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
    have hreal : b * (volume {w ∈ unitCube d | b < v w}).toReal ≤ I := by
      have := ENNReal.toReal_mono hlt_top.ne hmarkov
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb_pos.le] at this
    have h1 : (volume {w ∈ unitCube d | b < v w}).toReal ≤ I / b := (le_div_iff₀ hb_pos).mpr (by linarith)
    have h2 : I / b ≤ t := by
      rw [div_le_iff₀ hb_pos]
      have : I / t * t = I := div_mul_cancel₀ I ht.ne'
      dsimp only [b]; nlinarith [ENNReal.toReal_nonneg (a := ∫⁻ z, ENNReal.ofReal (v z))]
    exact le_trans h1 h2
  -- Uniformity of U on (0, 1): volume {z ∈ Q | U z < t} ≤ ofReal t ≤ volume {z ∈ Q | U z ≤ t}
  have hU_sand : ∀ t : ℝ, 0 < t → t < 1 →
      volume {z ∈ unitCube d | U z < t} ≤ ENNReal.ofReal t ∧
      ENNReal.ofReal t ≤ volume {z ∈ unitCube d | U z ≤ t} := by
    intro t ht0 ht1
    set y := vStar t
    have hy_nn : 0 ≤ y := Real.sInf_nonneg fun b hb => hb.1
    set A := {w ∈ unitCube d | y < v w}
    set Ey := {w ∈ unitCube d | v w = y}
    set B := {w ∈ unitCube d | v w < y}
    have hA_fin : volume A ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
    have hEy_fin : volume Ey ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
    have hA_meas : MeasurableSet A := hQ_meas.inter (measurableSet_lt measurable_const hv_meas)
    have hEy_meas : MeasurableSet Ey := hQ_meas.inter (measurableSet_eq_fun hv_meas measurable_const)
    set r_minus := (volume A).toReal
    set r_plus := (volume {w ∈ unitCube d | y ≤ v w}).toReal
    have hr_plus_eq : volume {w ∈ unitCube d | y ≤ v w} = volume A + volume Ey := by
      have hunion : {w ∈ unitCube d | y ≤ v w} = A ∪ Ey := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_union, A, Ey]
        exact ⟨fun ⟨hwQ, hle⟩ => (lt_or_eq_of_le hle).elim (fun h => Or.inl ⟨hwQ, h⟩) (fun h => Or.inr ⟨hwQ, h.symm⟩),
               fun h => h.elim (fun h => ⟨h.1, h.2.le⟩) (fun h => ⟨h.1, h.2.ge⟩)⟩
      rw [hunion, measure_union (Set.disjoint_left.mpr fun _ h1 h2 => ne_of_gt h1.2 h2.2) hEy_meas]
    have hrm_le_t : r_minus ≤ t := by
      have hA_eq : A = ⋃ n : ℕ, {w ∈ unitCube d | y + 1 / ((n : ℝ) + 1) < v w} := by
        ext w; simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · rintro ⟨hwQ, hlt⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          exact ⟨n, hwQ, by linarith⟩
        · rintro ⟨n, hwQ, hlt⟩
          exact ⟨hwQ, lt_trans (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) hlt⟩
      have hmono : Monotone (fun n : ℕ => {w ∈ unitCube d | y + 1 / ((n : ℝ) + 1) < v w}) := by
        intro n₁ n₂ h12 w ⟨hwQ, hlt⟩
        refine ⟨hwQ, lt_of_le_of_lt ?_ hlt⟩
        have h1 : 1 / ((n₂ : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h12 1)
        linarith
      have hvol_le : volume A ≤ ENNReal.ofReal t := by
        rw [hA_eq, hmono.measure_iUnion]
        refine iSup_le fun n => ?_
        obtain ⟨b, hbS, hb_lt⟩ := exists_lt_of_csInf_lt (hSt_ne t ht0)
          (show y < y + 1 / ((n : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
        have hsub : {w ∈ unitCube d | y + 1 / ((n : ℝ) + 1) < v w} ⊆ {w ∈ unitCube d | b < v w} :=
          fun w ⟨hwQ, hlt⟩ => ⟨hwQ, lt_trans hb_lt hlt⟩
        have hbfin : volume {w ∈ unitCube d | b < v w} ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
        calc volume {w ∈ unitCube d | y + 1 / ((n : ℝ) + 1) < v w}
            ≤ volume {w ∈ unitCube d | b < v w} := measure_mono hsub
          _ = ENNReal.ofReal (volume {w ∈ unitCube d | b < v w}).toReal := (ENNReal.ofReal_toReal hbfin).symm
          _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal hbS.2
      simpa [r_minus, ENNReal.toReal_ofReal ht0.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    have ht_le_rp : t ≤ r_plus := by
      rcases eq_or_lt_of_le hy_nn with hy0 | hy_pos
      · have hfull : {w ∈ unitCube d | y ≤ v w} = unitCube d := by
          ext w; simp only [Set.mem_ofPred_eq, ← hy0]
          exact ⟨fun h => h.1, fun h => ⟨h, hv_nn w⟩⟩
        dsimp only [r_plus]; rw [hfull, volume_unitCube]; simp [ht1.le]
      · have hinter : {w ∈ unitCube d | y ≤ v w} =
            ⋂ n : ℕ, {w ∈ unitCube d | max 0 (y - 1 / ((n : ℝ) + 1)) < v w} := by
          ext w; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          constructor
          · rintro ⟨hwQ, hle⟩ n
            refine ⟨hwQ, lt_of_lt_of_le ?_ hle⟩
            exact max_lt hy_pos (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
          · intro hall
            refine ⟨(hall 0).1, ?_⟩
            by_contra hlt
            have hv_lt : v w < y := not_le.mp hlt
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hv_lt)
            have h1 := (hall n).2
            have h2 : y - 1 / ((n : ℝ) + 1) ≤ max 0 (y - 1 / ((n : ℝ) + 1)) := le_max_right _ _
            linarith
        have hanti : Antitone (fun n : ℕ => {w ∈ unitCube d | max 0 (y - 1 / ((n : ℝ) + 1)) < v w}) := by
          intro n₁ n₂ h12 w ⟨hwQ, hlt⟩
          refine ⟨hwQ, lt_of_le_of_lt ?_ hlt⟩
          have h1 : 1 / ((n₂ : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h12 1)
          exact max_le_max_left 0 (by linarith)
        have hvol_ge : ENNReal.ofReal t ≤ volume {w ∈ unitCube d | y ≤ v w} := by
          rw [hinter, hanti.measure_iInter (fun n => (hQ_meas.inter (measurableSet_lt measurable_const hv_meas)).nullMeasurableSet)
            ⟨0, (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne⟩]
          refine le_iInf fun n => ?_
          set b := max 0 (y - 1 / ((n : ℝ) + 1))
          have hb_lt : b < y := max_lt hy_pos (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
          have hb_not : ¬ (volume {w ∈ unitCube d | b < v w}).toReal ≤ t := by
            intro hle
            have : y ≤ b := csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨le_max_left _ _, hle⟩
            linarith
          have hb_fin : volume {w ∈ unitCube d | b < v w} ≠ ⊤ :=
            (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
          rw [← ENNReal.ofReal_toReal hb_fin]
          exact ENNReal.ofReal_le_ofReal (not_le.mp hb_not).le
        have hrp_fin : volume {w ∈ unitCube d | y ≤ v w} ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
        simpa [r_plus, ENNReal.toReal_ofReal ht0.le] using ENNReal.toReal_mono hrp_fin hvol_ge
    -- Continuous cumulative function φ(c) = |{w ∈ Ey | w 0 < c}| on [0, 1]
    let φ (c : ℝ) : ℝ := (volume {w ∈ Ey | w 0 < c}).toReal
    have hφ_mono : Monotone φ := fun c₁ c₂ h12 => by
      have hfin : volume {w ∈ Ey | w 0 < c₂} ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
      exact ENNReal.toReal_mono hfin (measure_mono fun w ⟨hwEy, hlt⟩ => ⟨hwEy, lt_of_lt_of_le hlt h12⟩)
    have hφ0 : φ 0 = 0 := by
      have hemp : {w ∈ Ey | w 0 < 0} = ∅ := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro hwEy; exact (hwEy.1 0 (Set.mem_univ 0)).1.le
      simp [φ, hemp]
    have hφ1 : φ 1 = r_plus - r_minus := by
      have hfull : {w ∈ Ey | w 0 < 1} = Ey := by
        ext w; simp only [Set.mem_ofPred_eq]
        exact ⟨fun h => h.1, fun h => ⟨h, (h.1 0 (Set.mem_univ 0)).2⟩⟩
      dsimp only [φ, r_plus, r_minus]
      rw [hfull, hr_plus_eq, ENNReal.toReal_add hA_fin hEy_fin]; ring
    have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
      -- φ is 1-Lipschitz on [0, 1]
      have hlip : ∀ c₁ ∈ Set.Icc (0 : ℝ) 1, ∀ c₂ ∈ Set.Icc (0 : ℝ) 1, |φ c₁ - φ c₂| ≤ |c₁ - c₂| := by
        have hstep_lip : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 → φ c₂ - φ c₁ ≤ c₂ - c₁ := by
          intro c₁ c₂ hc1 h12 hc2
          have hsub : {w ∈ Ey | w 0 < c₂} ⊆ {w ∈ Ey | w 0 < c₁} ∪
              Set.pi Set.univ (fun j : Fin d => if j = 0 then Set.Ico c₁ c₂ else Set.Ioo (0 : ℝ) 1) := by
            intro w ⟨hwEy, hw2⟩
            by_cases hw1 : w 0 < c₁
            · exact Or.inl ⟨hwEy, hw1⟩
            · right; intro j _; dsimp only; split_ifs with hj
              · subst hj; exact ⟨not_lt.mp hw1, hw2⟩
              · exact hwEy.1 j (Set.mem_univ j)
          have hbox_vol : volume (Set.pi Set.univ (fun j : Fin d => if j = 0 then Set.Ico c₁ c₂ else Set.Ioo (0 : ℝ) 1)) =
              ENNReal.ofReal (c₂ - c₁) := by
            rw [volume_pi_univ, Finset.prod_eq_single (0 : Fin d)]
            · simp [Real.volume_Ico]
            · intro j _ hj; simp [hj, Real.volume_Ioo]
            · intro h; exact absurd (Finset.mem_univ 0) h
          have h1fin : volume {w ∈ Ey | w 0 < c₁} ≠ ⊤ :=
            (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
          have hle : volume {w ∈ Ey | w 0 < c₂} ≤ volume {w ∈ Ey | w 0 < c₁} + ENNReal.ofReal (c₂ - c₁) := by
            rw [← hbox_vol]; exact le_trans (measure_mono hsub) (measure_union_le _ _)
          have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1fin, ENNReal.ofReal_ne_top⟩) hle
          rw [ENNReal.toReal_add h1fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (sub_nonneg.mpr h12)] at hreal
          dsimp only [φ]; linarith
        intro c₁ hc1 c₂ hc2
        rcases le_total c₁ c₂ with h12 | h21
        · rw [abs_of_nonpos (sub_nonpos.mpr (hφ_mono h12)), abs_of_nonpos (sub_nonpos.mpr h12)]
          linarith [hstep_lip c₁ c₂ hc1.1 h12 hc2.2]
        · rw [abs_of_nonneg (sub_nonneg.mpr (hφ_mono h21)), abs_of_nonneg (sub_nonneg.mpr h21)]
          exact hstep_lip c₂ c₁ hc2.1 h21 hc1.2
      rw [Metric.continuousOn_iff]
      intro c hc ε hε
      refine ⟨ε, hε, fun c' hc' hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      exact lt_of_le_of_lt (hlip c' hc' c hc) hdist
    -- By IVT, there exists cStar ∈ [0, 1] with φ cStar = t - r_minus
    have hmem_Icc : t - r_minus ∈ Set.Icc (φ 0) (φ 1) := ⟨by rw [hφ0]; linarith, by rw [hφ1]; linarith⟩
    obtain ⟨cStar, hcStar_mem, hcStar_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hφ_cont hmem_Icc
    -- Evaluate U on A, Ey, B
    have hU_on_A : ∀ z ∈ A, U z ≤ r_minus := by
      intro z ⟨hzQ, hzy⟩
      set A1 := {w ∈ unitCube d | v z < v w}
      set A2 := {w ∈ unitCube d | v w = v z ∧ w 0 < z 0}
      have hA1_fin : volume A1 ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
      have hA2_fin : volume A2 ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
      have hdisj : Disjoint A1 A2 := Set.disjoint_left.mpr fun w h1 h2 => ne_of_gt h1.2 h2.2.1
      have hA2_meas : MeasurableSet A2 :=
        hQ_meas.inter ((measurableSet_eq_fun hv_meas measurable_const).inter
          (measurableSet_lt (measurable_pi_apply 0) measurable_const))
      have hsub : A1 ∪ A2 ⊆ A := Set.union_subset
        (fun w ⟨hwQ, hw⟩ => ⟨hwQ, lt_trans hzy hw⟩)
        (fun w ⟨hwQ, hw, _⟩ => ⟨hwQ, hw.symm ▸ hzy⟩)
      have hle : volume A1 + volume A2 ≤ volume A := by
        rw [← measure_union hdisj hA2_meas]; exact measure_mono hsub
      dsimp only [U, r_minus]
      rw [← ENNReal.toReal_add hA1_fin hA2_fin]
      exact ENNReal.toReal_mono hA_fin hle
    have hU_on_B : ∀ z ∈ B, r_plus ≤ U z := by
      intro z ⟨_, hzy⟩
      have hsub : {w ∈ unitCube d | y ≤ v w} ⊆ {w ∈ unitCube d | v z < v w} :=
        fun w ⟨hwQ, hw⟩ => ⟨hwQ, lt_of_lt_of_le hzy hw⟩
      have hfin : volume {w ∈ unitCube d | v z < v w} ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
      have hle := ENNReal.toReal_mono hfin (measure_mono hsub)
      dsimp only [U, r_plus]
      linarith [ENNReal.toReal_nonneg (a := volume {w ∈ unitCube d | v w = v z ∧ w 0 < z 0})]
    have hU_on_Ey : ∀ z ∈ Ey, U z = r_minus + φ (z 0) := by
      intro z ⟨_, hzy⟩
      have h1 : {w ∈ unitCube d | v z < v w} = A := by ext w; simp [A, hzy]
      have h2 : {w ∈ unitCube d | v w = v z ∧ w 0 < z 0} = {w ∈ Ey | w 0 < z 0} := by
        ext w; simp only [Set.mem_ofPred_eq, Ey, hzy, and_assoc]
      dsimp only [U, r_minus, φ]
      rw [h1, h2]
    have hEy_vol_eq : volume {w ∈ Ey | w 0 < cStar} = ENNReal.ofReal (t - r_minus) := by
      have hfin : volume {w ∈ Ey | w 0 < cStar} ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
      rw [← hcStar_eq]; exact (ENNReal.ofReal_toReal hfin).symm
    constructor
    · -- Upper bound: {z ∈ Q | U z < t} ⊆ A ∪ {z ∈ Ey | z 0 < cStar}
      have hsub : {z ∈ unitCube d | U z < t} ⊆ A ∪ {z ∈ Ey | z 0 < cStar} := by
        intro z ⟨hzQ, hzU⟩
        rcases lt_trichotomy y (v z) with hlt | heq | hgt
        · exact Or.inl ⟨hzQ, hlt⟩
        · right
          have hzEy : z ∈ Ey := ⟨hzQ, heq.symm⟩
          refine ⟨hzEy, ?_⟩
          rw [hU_on_Ey z hzEy] at hzU
          by_contra hge
          have : φ cStar ≤ φ (z 0) := hφ_mono (not_lt.mp hge)
          linarith
        · exfalso
          have := hU_on_B z ⟨hzQ, hgt⟩
          linarith
      calc volume {z ∈ unitCube d | U z < t}
          ≤ volume (A ∪ {z ∈ Ey | z 0 < cStar}) := measure_mono hsub
        _ ≤ volume A + volume {z ∈ Ey | z 0 < cStar} := measure_union_le _ _
        _ = ENNReal.ofReal r_minus + ENNReal.ofReal (t - r_minus) := by
            rw [hEy_vol_eq, ENNReal.ofReal_toReal hA_fin]
        _ = ENNReal.ofReal t := by
            rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr hrm_le_t), add_sub_cancel]
    · -- Lower bound: A ∪ {z ∈ Ey | z 0 < cStar} ⊆ {z ∈ Q | U z ≤ t}
      have hsub : A ∪ {z ∈ Ey | z 0 < cStar} ⊆ {z ∈ unitCube d | U z ≤ t} := by
        rintro z (hzA | ⟨hzEy, hzc⟩)
        · exact ⟨hzA.1, le_trans (hU_on_A z hzA) hrm_le_t⟩
        · refine ⟨hzEy.1, ?_⟩
          rw [hU_on_Ey z hzEy]
          have := hφ_mono hzc.le
          linarith
      have hdisj : Disjoint A {z ∈ Ey | z 0 < cStar} :=
        Set.disjoint_left.mpr fun _ h1 h2 => ne_of_gt h1.2 h2.1.2
      have hmeas2 : MeasurableSet {z ∈ Ey | z 0 < cStar} :=
        hEy_meas.inter (measurableSet_lt (measurable_pi_apply 0) measurable_const)
      calc ENNReal.ofReal t
          = ENNReal.ofReal r_minus + ENNReal.ofReal (t - r_minus) := by
            rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr hrm_le_t), add_sub_cancel]
        _ = volume A + volume {z ∈ Ey | z 0 < cStar} := by
            rw [hEy_vol_eq, ENNReal.ofReal_toReal hA_fin]
        _ = volume (A ∪ {z ∈ Ey | z 0 < cStar}) := (measure_union hdisj hmeas2).symm
        _ ≤ volume {z ∈ unitCube d | U z ≤ t} := measure_mono hsub
  -- Exact pushforward law: Measure.map U (volume.restrict Q) = volume.restrict (Ioo 0 1)
  have hU_map : Measure.map U (volume.restrict (unitCube d)) = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    have hfin_map : IsFiniteMeasure (Measure.map U (volume.restrict (unitCube d))) := by
      constructor
      rw [Measure.map_apply hU_meas MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, volume_unitCube]
      exact ENNReal.one_lt_top
    apply Measure.ext_of_Iic
    intro t
    rw [Measure.map_apply hU_meas measurableSet_Iic,
      Measure.restrict_apply (hU_meas measurableSet_Iic),
      Measure.restrict_apply measurableSet_Iic]
    have hpre_eq : U ⁻¹' Set.Iic t ∩ unitCube d = {z ∈ unitCube d | U z ≤ t} := by
      ext z; simp [and_comm]
    rw [hpre_eq]
    by_cases ht0 : t ≤ 0
    · have hR : volume (Set.Iic t ∩ Set.Ioo (0 : ℝ) 1) = 0 := by
        have hemp : Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
          ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
            iff_false, not_and]; intro h1 h2; linarith
        rw [hemp, measure_empty]
      rw [hR]
      have hle_n : ∀ n : ℕ, volume {z ∈ unitCube d | U z ≤ t} ≤ ENNReal.ofReal (1 / ((n : ℝ) + 2)) := by
        intro n
        have hsub : {z ∈ unitCube d | U z ≤ t} ⊆ {z ∈ unitCube d | U z < 1 / ((n : ℝ) + 2)} :=
          fun z ⟨hzQ, hzle⟩ => ⟨hzQ, lt_of_le_of_lt (le_trans hzle ht0) (by positivity)⟩
        exact le_trans (measure_mono hsub)
          (hU_sand (1 / ((n : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)).1
      have hlim0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      exact le_antisymm (ge_of_tendsto' hlim0 hle_n) zero_le
    · push Not at ht0
      by_cases ht1 : t < 1
      · have hinter : Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) t := by
          ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, lt_of_le_of_lt h2 ht1⟩⟩
        rw [hinter, Real.volume_Ioc, sub_zero]
        apply le_antisymm _ (hU_sand t ht0 ht1).2
        -- Let ε_n ↓ 0 with t + ε_n < 1
        have hle_n : ∀ n : ℕ, volume {z ∈ unitCube d | U z ≤ t} ≤
            ENNReal.ofReal (t + (1 - t) / ((n : ℝ) + 2)) := by
          intro n
          set t' := t + (1 - t) / ((n : ℝ) + 2)
          have ht'_gt : t < t' := by dsimp [t']; linarith [div_pos (sub_pos.mpr ht1) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
          have ht'_lt1 : t' < 1 := by
            dsimp [t']
            have h1 : (1 - t) / ((n : ℝ) + 2) < 1 - t := by
              rw [div_lt_iff₀ (by positivity)]; nlinarith
            linarith
          have hsub_t' : {z ∈ unitCube d | U z ≤ t} ⊆ {z ∈ unitCube d | U z < t'} :=
            fun z ⟨hzQ, hzle⟩ => ⟨hzQ, lt_of_le_of_lt hzle ht'_gt⟩
          exact le_trans (measure_mono hsub_t') (hU_sand t' (lt_trans ht0 ht'_gt) ht'_lt1).1
        have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (t + (1 - t) / ((n : ℝ) + 2))) atTop (𝓝 (ENNReal.ofReal t)) := by
          have h0 : Tendsto (fun n : ℕ => t + (1 - t) / ((n : ℝ) + 2)) atTop (𝓝 (t + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [add_zero] at h0
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
        exact ge_of_tendsto' hlim hle_n
      · push Not at ht1
        have hL : {z ∈ unitCube d | U z ≤ t} = unitCube d := by
          ext z; simp only [Set.mem_ofPred_eq]
          exact ⟨fun h => h.1, fun h => ⟨h, le_trans (hU_bounds z).2 ht1⟩⟩
        have hR : Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
          ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo]
          exact ⟨fun h => h.2, fun h => ⟨le_trans h.2.le ht1, h⟩⟩
        rw [hL, hR, volume_unitCube]; simp [Real.volume_Ioo]
  -- Every level set {z ∈ Q | U z = c} has measure 0
  have hU_level_zero : ∀ c : ℝ, volume {z ∈ unitCube d | U z = c} = 0 := by
    intro c
    have hEq : {z ∈ unitCube d | U z = c} = U ⁻¹' {c} ∩ unitCube d := by ext z; simp [and_comm]
    rw [hEq, ← Measure.restrict_apply (hU_meas (measurableSet_singleton c)),
      ← Measure.map_apply hU_meas (measurableSet_singleton c), hU_map,
      Measure.restrict_apply (measurableSet_singleton c)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  -- Define final rearrangement f(z) = h0(U(z)) on Q, 0 outside Q
  let f : Euc d → ℝ := fun z => if z ∈ unitCube d then h0 (U z) else 0
  have hf_meas : Measurable f := Measurable.ite hQ_meas (hh0_meas.comp hU_meas) measurable_const
  have hf_nn : ∀ z, 0 ≤ f z := fun z => by
    dsimp [f]
    split_ifs
    · exact hh0_nn _
    · exact le_rfl
  have hf_supp : ∀ z, z ∉ unitCube d → f z = 0 := fun z hz => by dsimp [f]; simp only [hz, ↓reduceIte]
  -- Exact distribution of f on Q
  have hf_dist : HasDistOnQ d f h := by
    intro t ht
    have h1 : {z ∈ unitCube d | t < |f z|} = U ⁻¹' {s : ℝ | t < h0 s} ∩ unitCube d := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hzQ, hlt⟩
        refine ⟨?_, hzQ⟩
        dsimp only [f] at hlt; simp only [hzQ, ↓reduceIte] at hlt
        rwa [abs_of_nonneg (hh0_nn _)] at hlt
      · rintro ⟨hlt, hzQ⟩
        refine ⟨hzQ, ?_⟩
        dsimp only [f]; simp only [hzQ, ↓reduceIte]
        rwa [abs_of_nonneg (hh0_nn _)]
    have hmeas_s : MeasurableSet {s : ℝ | t < h0 s} := measurableSet_lt measurable_const hh0_meas
    rw [h1, ← Measure.restrict_apply (hU_meas hmeas_s), ← Measure.map_apply hU_meas hmeas_s,
      hU_map, Measure.restrict_apply hmeas_s]
    congr 1
    ext s; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h0]
    constructor
    · rintro ⟨hlt, hs⟩; simp only [hs.1, hs.2, and_self, ↓reduceIte] at hlt; exact ⟨hs, hlt⟩
    · rintro ⟨hs, hlt⟩; simp only [hs.1, hs.2, and_self, ↓reduceIte]; exact ⟨hlt, hs⟩
  -- Pointwise bound vStar(t) ≤ h(t) for all t ∈ (0, 1)
  have hvStar_le_h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, vStar t ≤ h t := by
    intro t ht
    apply csInf_le ⟨0, fun _ hb => hb.1⟩
    refine ⟨hh.1 t ht, ?_⟩
    have hsub : {s ∈ Set.Ioo (0 : ℝ) 1 | h t < h s} ⊆ Set.Ioo (0 : ℝ) t := by
      intro s ⟨hs, hlt⟩
      refine ⟨hs.1, ?_⟩
      by_contra hge
      have := hh.2.1 ht hs (not_lt.mp hge)
      linarith
    have hvol_le : volume {w ∈ unitCube d | h t < v w} ≤ ENNReal.ofReal t := by
      calc volume {w ∈ unitCube d | h t < v w}
          ≤ volume {s ∈ Set.Ioo (0 : ℝ) 1 | h t < h s} := hv_dist_le (h t) (hh.1 t ht)
        _ ≤ volume (Set.Ioo (0 : ℝ) t) := measure_mono hsub
        _ = ENNReal.ofReal t := by rw [Real.volume_Ioo, sub_zero]
    simpa [ENNReal.toReal_ofReal ht.1.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
  -- Almost-everywhere domination v ≤ f on ℝ^d
  have hv_le_f_ae : v ≤ᵐ[volume] f := by
    let αq (q : ℚ) : ℝ := (volume {w ∈ unitCube d | (q : ℝ) < v w}).toReal
    let NullSet : Set (Euc d) :=
      {z ∈ unitCube d | U z = 0} ∪ {z ∈ unitCube d | U z = 1} ∪
      ⋃ q : ℚ, {z ∈ unitCube d | U z = αq q}
    have hNull_zero : volume NullSet = 0 :=
      measure_union_null (measure_union_null (hU_level_zero 0) (hU_level_zero 1))
        (measure_iUnion_null fun q => hU_level_zero (αq q))
    rw [Filter.EventuallyLE, ae_iff]
    refine measure_mono_null ?_ hNull_zero
    intro z hz
    simp only [Set.mem_ofPred_eq, not_le] at hz
    have hzQ : z ∈ unitCube d := by
      by_contra hnot
      rw [hv_supp z hnot, hf_supp z hnot] at hz; exact lt_irrefl 0 hz
    by_contra hnotNull
    have hU0 : U z ≠ 0 := fun hEq => hnotNull (Or.inl (Or.inl ⟨hzQ, hEq⟩))
    have hU1 : U z ≠ 1 := fun hEq => hnotNull (Or.inl (Or.inr ⟨hzQ, hEq⟩))
    have hUq : ∀ q : ℚ, U z ≠ αq q := fun q hEq =>
      hnotNull (Or.inr (Set.mem_iUnion.mpr ⟨q, hzQ, hEq⟩))
    have hU_Ioo : U z ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne (hU_bounds z).1 hU0.symm, lt_of_le_of_ne (hU_bounds z).2 hU1⟩
    -- Show v z ≤ vStar (U z) by rational approximation
    have hv_le_star : v z ≤ vStar (U z) := by
      by_contra hlt_star
      have hstar_lt : vStar (U z) < v z := not_le.mp hlt_star
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hstar_lt
      have hq_nn : 0 ≤ (q : ℝ) := le_trans (Real.sInf_nonneg fun _ hb => hb.1) hq1.le
      -- Since q < v z, U z ≤ αq q
      have hU_le_q : U z ≤ αq q := by
        set A1 := {w ∈ unitCube d | v z < v w}
        set A2 := {w ∈ unitCube d | v w = v z ∧ w 0 < z 0}
        have hA1_fin : volume A1 ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
        have hA2_fin : volume A2 ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
        have hq_fin : volume {w ∈ unitCube d | (q : ℝ) < v w} ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
        have hdisj : Disjoint A1 A2 := Set.disjoint_left.mpr fun w h1 h2 => ne_of_gt h1.2 h2.2.1
        have hA2_meas : MeasurableSet A2 :=
          hQ_meas.inter ((measurableSet_eq_fun hv_meas measurable_const).inter
            (measurableSet_lt (measurable_pi_apply 0) measurable_const))
        have hsub : A1 ∪ A2 ⊆ {w ∈ unitCube d | (q : ℝ) < v w} := Set.union_subset
          (fun w ⟨hwQ, hw⟩ => ⟨hwQ, lt_trans hq2 hw⟩)
          (fun w ⟨hwQ, hw, _⟩ => ⟨hwQ, hw.symm ▸ hq2⟩)
        dsimp only [U, αq]
        rw [← ENNReal.toReal_add hA1_fin hA2_fin, ← measure_union hdisj hA2_meas]
        exact ENNReal.toReal_mono hq_fin (measure_mono hsub)
      have hU_lt_q : U z < αq q := lt_of_le_of_ne hU_le_q (hUq q)
      -- Therefore q is a lower bound of S(U z), so q ≤ vStar (U z), contradiction!
      have hq_le_star : (q : ℝ) ≤ vStar (U z) := by
        apply le_csInf (hSt_ne (U z) hU_Ioo.1)
        intro b ⟨_, hb_le⟩
        by_contra hlt_b
        have hbq : b ≤ (q : ℝ) := (not_le.mp hlt_b).le
        have hq_fin : volume {w ∈ unitCube d | b < v w} ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1)) (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
        have hle_vol : αq q ≤ (volume {w ∈ unitCube d | b < v w}).toReal :=
          ENNReal.toReal_mono hq_fin (measure_mono fun w ⟨hwQ, hw⟩ => ⟨hwQ, lt_of_le_of_lt hbq hw⟩)
        linarith
      linarith
    have hf_val : f z = h (U z) := by
      dsimp only [f, h0]
      simp only [hzQ, hU_Ioo.1, hU_Ioo.2, and_self, ↓reduceIte]
    have hle_f : v z ≤ f z := by rw [hf_val]; exact le_trans hv_le_star (hvStar_le_h (U z) hU_Ioo)
    linarith
  -- f is integrable (same distribution as h)
  have hf_int : Integrable f volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    show ∫⁻ z, ‖f z‖ₑ < ⊤
    simp_rw [Real.enorm_eq_ofReal_abs]
    rw [lintegral_eq_lintegral_meas_lt volume (ae_of_all _ fun _ => abs_nonneg _)
      (continuous_abs.measurable.comp hf_meas).aemeasurable]
    have hdist_eq : Set.EqOn
        (fun t : ℝ => volume {x : Euc d | t < |f x|})
        (fun t : ℝ => volume {s : ℝ | t < h0 s}) (Set.Ioi (0 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := ht
      have h1 : {x : Euc d | t < |f x|} = {x ∈ unitCube d | t < |f x|} := by
        ext x; simp only [Set.mem_ofPred_eq]
        exact ⟨fun hlt => ⟨by by_contra hnot; rw [hf_supp x hnot, abs_zero] at hlt; linarith, hlt⟩, fun h => h.2⟩
      have h2 : {s : ℝ | t < h0 s} = {s ∈ Set.Ioo (0 : ℝ) 1 | t < h s} := by
        ext s; simp only [Set.mem_ofPred_eq, h0]
        by_cases hs : 0 < s ∧ s < 1 <;> simp [hs, not_lt.mpr ht0.le]
      change volume {x : Euc d | t < |f x|} = volume {s : ℝ | t < h0 s}
      rw [h1, h2, hf_dist t ht0.le]
    rw [setLIntegral_congr_fun measurableSet_Ioi hdist_eq,
      ← lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hh0_nn) hh0_meas.aemeasurable]
    have hfn : (fun s : ℝ => ENNReal.ofReal (h0 s)) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (h s)) := by
      ext s; dsimp only [h0]; by_cases hs : 0 < s ∧ s < 1 <;> simp [Set.mem_Ioo, hs]
    rw [hfn, lintegral_indicator measurableSet_Ioo]
    have hfin := hh.2.2.2
    unfold HasFiniteIntegral at hfin
    have hlt : ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal |h s| < ⊤ := by
      simpa only [Real.enorm_eq_ofReal_abs] using hfin
    refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun s hs => ?_)) hlt
    rw [abs_of_nonneg (hh.1 s hs)]
  -- Transfer LimsupAvgInfOn from v to f via v ≤ᵐ f
  have hf_div : LimsupAvgInfOn d (homothecyBasis d G) f (unitCube d) := by
    unfold LimsupAvgInfOn at hv_div ⊢
    filter_upwards [hv_div] with z hz M δ hδ
    obtain ⟨R, hRB, hzR, hdiam, havg⟩ := hz M δ hδ
    refine ⟨R, hRB, hzR, hdiam, lt_of_lt_of_le havg ?_⟩
    unfold setAvg
    exact mul_le_mul_of_nonneg_left
      (integral_mono_ae hv_int.integrableOn hf_int.integrableOn (ae_restrict_of_ae hv_le_f_ae))
      (inv_nonneg.mpr ENNReal.toReal_nonneg)
  exact ⟨f, hf_meas, hf_nn, hf_supp, hf_dist, hf_div⟩

/-! ### Part 6: Explicit Counterexample Profile and Theorem 1.1 Assembly (`d = 1` and `d = 2`) -/

/-- Explicit witness profile `h(t) = t^{-1/p} / log(1/t)` for `0 < t < e^{-2p}`, `0` otherwise. -/
private def witnessProfile (p : ℝ) (t : ℝ) : ℝ :=
  if 0 < t ∧ t < Real.exp (-2 * p) then
    t ^ (-(1 / p)) / Real.log (1 / t)
  else 0

private lemma witnessProfile_props {p : ℝ} (hp : 1 < p) :
    IsValidProfile (witnessProfile p) ∧
    lorentzL p (witnessProfile p) = ⊤ ∧
    (∀ r : ℝ, 1 < r →
      ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((t ^ (1 / p) * witnessProfile p t) ^ r / t) < ⊤) ∧
    (∃ M : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ^ (1 / p) * witnessProfile p t ≤ M) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hid := conjExp_identities hp
  set ep : ℝ := Real.exp (-2 * p)
  have hep_pos : 0 < ep := Real.exp_pos _
  have hep_lt1 : ep < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hlog_gt : ∀ t : ℝ, 0 < t → t < ep → 2 * p < Real.log (1 / t) := by
    intro t ht0 htep
    have h1 : Real.exp (2 * p) < 1 / t := by
      rw [lt_div_iff₀ ht0]
      have hmul := mul_lt_mul_of_pos_left htep (Real.exp_pos (2 * p))
      have hcancel : Real.exp (2 * p) * ep = 1 := by
        dsimp only [ep]; rw [← Real.exp_add]; simp
      linarith
    have := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  -- 1. Nonnegativity
  have hnn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ witnessProfile p t := by
    intro t _
    unfold witnessProfile
    by_cases ht : 0 < t ∧ t < Real.exp (-2 * p)
    · simp only [ht.1, ht.2, and_self, ↓reduceIte]
      have hlog_pos : 0 < Real.log (1 / t) := lt_trans (by linarith) (hlog_gt t ht.1 ht.2)
      exact div_nonneg (Real.rpow_nonneg ht.1.le _) hlog_pos.le
    · simp only [ht, ↓reduceIte]; exact le_rfl
  -- 2. Antitonicity on (0, 1) via ψ(u) = exp(u / p) / u strictly increasing on (p, ∞)
  have hanti : AntitoneOn (witnessProfile p) (Set.Ioo (0 : ℝ) 1) := by
    let ψ : ℝ → ℝ := fun u => Real.exp (u / p) / u
    have hψ_mono : StrictMonoOn ψ (Set.Ioi p) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi p)
      · intro u hu
        have hu_pos : 0 < u := lt_trans hp0 hu
        exact ((Real.continuous_exp.comp (continuous_id.div_const p)).continuousAt.div
          continuousAt_id hu_pos.ne').continuousWithinAt
      · intro u hu
        rw [interior_Ioi] at hu
        have hu_pos : 0 < u := lt_trans hp0 hu
        have hderiv : HasDerivAt ψ ((Real.exp (u / p) * (1 / p) * u - Real.exp (u / p) * 1) / u ^ 2) u := by
          have h1 : HasDerivAt (fun x : ℝ => Real.exp (x / p)) (Real.exp (u / p) * (1 / p)) u := by
            have hd := (hasDerivAt_id u).div_const p
            simpa [one_div] using hd.exp
          exact h1.div (hasDerivAt_id u) hu_pos.ne'
        rw [hderiv.deriv]
        apply div_pos _ (sq_pos_of_pos hu_pos)
        have h1 : 1 < u / p := (one_lt_div hp0).mpr hu
        have hexp_pos : 0 < Real.exp (u / p) := Real.exp_pos _
        have hEq : Real.exp (u / p) * (1 / p) * u - Real.exp (u / p) * 1 =
            Real.exp (u / p) * (u / p - 1) := by ring
        rw [hEq]; exact mul_pos hexp_pos (sub_pos.mpr h1)
    have hEq_ψ : ∀ t : ℝ, 0 < t → t < ep → witnessProfile p t = ψ (Real.log (1 / t)) := by
      intro t ht0 htep
      unfold witnessProfile ψ
      have htep' : t < Real.exp (-2 * p) := htep
      simp only [ht0, htep', and_self, ↓reduceIte]
      congr 1
      rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub, neg_div, Real.rpow_def_of_pos ht0]
      congr 1; ring
    intro s hs t ht hst
    by_cases htep : t < ep
    · have hsep : s < ep := lt_of_le_of_lt hst htep
      rw [hEq_ψ s hs.1 hsep, hEq_ψ t ht.1 htep]
      have hlog_s : p < Real.log (1 / s) := lt_trans (by linarith) (hlog_gt s hs.1 hsep)
      have hlog_t : p < Real.log (1 / t) := lt_trans (by linarith) (hlog_gt t ht.1 htep)
      have hlog_le : Real.log (1 / t) ≤ Real.log (1 / s) :=
        Real.log_le_log (one_div_pos.mpr ht.1) (one_div_le_one_div_of_le hs.1 hst)
      exact hψ_mono.monotoneOn hlog_t hlog_s hlog_le
    · unfold witnessProfile
      have hnt : ¬ (0 < t ∧ t < Real.exp (-2 * p)) := fun hc => htep hc.2
      simp only [hnt, ↓reduceIte]
      exact hnn s hs
  -- 3. Uniform bound t^(1/p) * h(t) ≤ 1 / (2 * p)
  have hunif : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ^ (1 / p) * witnessProfile p t ≤ 1 / (2 * p) := by
    intro t ht
    unfold witnessProfile
    by_cases htep : 0 < t ∧ t < Real.exp (-2 * p)
    · simp only [htep.1, htep.2, and_self, ↓reduceIte]
      have hcancel : t ^ (1 / p) * t ^ (-(1 / p)) = 1 := by
        rw [← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero]
      rw [mul_div_assoc', hcancel]
      exact one_div_le_one_div_of_le (by linarith) (hlog_gt t htep.1 htep.2).le
    · simp only [htep, ↓reduceIte, mul_zero]; positivity
  -- 4. Integrability on (0, 1)
  have hint : IntegrableOn (witnessProfile p) (Set.Ioo (0 : ℝ) 1) volume := by
    have hmeas : Measurable (witnessProfile p) := by
      unfold witnessProfile
      exact Measurable.ite (measurableSet_Ioo (a := 0) (b := ep))
        ((measurable_id.pow_const _).div (Real.measurable_log.comp (measurable_const.div measurable_id)))
        measurable_const
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    show ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖witnessProfile p t‖ₑ < ⊤
    simp_rw [Real.enorm_eq_ofReal_abs]
    have hdom : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal |witnessProfile p t| ≤ ENNReal.ofReal (1 / (2 * p)) * ENNReal.ofReal (t ^ (-(1 / p))) := by
      intro t ht
      rw [abs_of_nonneg (hnn t ht), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1 := hunif t ht
      have hcancel : t ^ (-(1 / p)) * t ^ (1 / p) = 1 := by
        rw [← Real.rpow_add ht.1, neg_add_cancel, Real.rpow_zero]
      calc witnessProfile p t = t ^ (-(1 / p)) * (t ^ (1 / p) * witnessProfile p t) := by
            rw [← mul_assoc, hcancel, one_mul]
        _ ≤ t ^ (-(1 / p)) * (1 / (2 * p)) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.1.le _)
        _ = 1 / (2 * p) * t ^ (-(1 / p)) := by ring
    have hfin_pow : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / p))) < ⊤ := by
      have hq' : 1 < conjExp p := hq
      have h1 : conjExp (conjExp p) = p := by
        unfold conjExp; field_simp [show p - 1 ≠ 0 by linarith]; ring
      have hval := lintegral_Ioo_rpow_neg_inv_conjExp hq' (a := 1) zero_le_one
      rw [h1] at hval
      rw [hval]; exact ENNReal.ofReal_lt_top
    calc ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal |witnessProfile p t|
        ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (2 * p)) * ENNReal.ofReal (t ^ (-(1 / p))) :=
          setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hdom)
      _ = ENNReal.ofReal (1 / (2 * p)) * ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / p))) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_pow
  -- 5. lorentzL p (witnessProfile p) = ⊤ via FTC on [a, ep] with F(t) = -log(log(1/t))
  have hlorentz_top : lorentzL p (witnessProfile p) = ⊤ := by
    rw [eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    by_cases htop : c = ⊤
    · subst htop; exact absurd hc (lt_irrefl ⊤)
    set K : ℝ := max c.toReal 0 + Real.log (2 * p) + 1
    set a : ℝ := Real.exp (-Real.exp K)
    have ha_pos : 0 < a := Real.exp_pos _
    have hK_gt : Real.log (2 * p) < K := by dsimp [K]; linarith [le_max_right c.toReal 0]
    have hexpK_gt : 2 * p < Real.exp K := by
      have := Real.exp_lt_exp.mpr hK_gt
      rwa [Real.exp_log (by linarith)] at this
    have ha_lt_ep : a < ep := Real.exp_lt_exp.mpr (by linarith)
    have hlog_inv_a : Real.log (1 / a) = Real.exp K := by
      dsimp only [a]; rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
    have hlog_inv_ep : Real.log (1 / ep) = 2 * p := by
      dsimp only [ep]; rw [one_div, Real.log_inv, Real.log_exp]; ring
    -- FTC on [a, ep] for f(t) = (t * log(1/t))⁻¹ with antiderivative F(t) = -log(log(1/t))
    have hcont : ContinuousOn (fun t : ℝ => (t * Real.log (1 / t))⁻¹) (Set.Icc a ep) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
      have hlog_pos : 0 < Real.log (1 / t) := by
        have h1 : 1 / ep ≤ 1 / t := one_div_le_one_div_of_le ht_pos ht.2
        have h2 := Real.log_le_log (one_div_pos.mpr hep_pos) h1
        rw [hlog_inv_ep] at h2; linarith
      have hcont_log : ContinuousAt (fun x : ℝ => Real.log (1 / x)) t :=
        Real.continuousAt_log (one_div_pos.mpr ht_pos).ne' |>.comp
          (continuousAt_const.div continuousAt_id ht_pos.ne')
      exact (continuousAt_id.mul hcont_log).inv₀ (mul_pos ht_pos hlog_pos).ne' |>.continuousWithinAt
    have hint_ae : IntervalIntegrable (fun t : ℝ => (t * Real.log (1 / t))⁻¹) volume a ep :=
      hcont.intervalIntegrable_of_Icc ha_lt_ep.le
    have hderiv : ∀ t ∈ Set.uIcc a ep,
        HasDerivAt (fun x : ℝ => -Real.log (Real.log (1 / x))) ((t * Real.log (1 / t))⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le ha_lt_ep.le] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
      have hlog_pos : 0 < Real.log (1 / t) := by
        have h1 : 1 / ep ≤ 1 / t := one_div_le_one_div_of_le ht_pos ht.2
        have h2 := Real.log_le_log (one_div_pos.mpr hep_pos) h1
        rw [hlog_inv_ep] at h2; linarith
      have hd1 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / t ^ 2)) t := by
        simpa [one_div] using (hasDerivAt_inv ht_pos.ne')
      have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 / x)) (-(1 / t)) t := by
        have h := hd1.log (one_div_pos.mpr ht_pos).ne'
        convert h using 1; field_simp [ht_pos.ne']
      have hd3 := (hd2.log hlog_pos.ne').neg
      convert hd3 using 1; field_simp [ht_pos.ne', hlog_pos.ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ae
    rw [intervalIntegral.integral_of_le ha_lt_ep.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hftc
    have hlhs_ge : ENNReal.ofReal (K - Real.log (2 * p)) ≤ lorentzL p (witnessProfile p) := by
      have hval : -Real.log (Real.log (1 / ep)) - (-Real.log (Real.log (1 / a))) = K - Real.log (2 * p) := by
        rw [hlog_inv_ep, hlog_inv_a, Real.log_exp]; ring
      rw [hval] at hftc
      rw [← hftc, ofReal_integral_eq_lintegral_ofReal ((hint_ae.1).mono_set Set.Ioo_subset_Ioc_self)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            have ht0 : 0 < t := lt_trans ha_pos ht.1
            have hlog_pos : 0 < Real.log (1 / t) := lt_trans (by linarith) (hlog_gt t ht0 ht.2)
            exact inv_nonneg.mpr (mul_pos ht0 hlog_pos).le)]
      unfold lorentzL
      calc ∫⁻ t in Set.Ioo a ep, ENNReal.ofReal (t * Real.log (1 / t))⁻¹
          = ∫⁻ t in Set.Ioo a ep, ENNReal.ofReal (witnessProfile p t * t ^ (-(1 / conjExp p))) := by
            apply setLIntegral_congr_fun measurableSet_Ioo
            intro t ht
            have ht0 : 0 < t := lt_trans ha_pos ht.1
            have htep : t < Real.exp (-2 * p) := ht.2
            dsimp only; congr 1
            unfold witnessProfile; simp only [ht0, htep, and_self, ↓reduceIte]
            rw [div_mul_eq_mul_div, ← Real.rpow_add ht0]
            have hexp : -(1 / p) + -(1 / conjExp p) = -1 := by linarith [hid.1]
            rw [hexp, Real.rpow_neg_one, div_eq_mul_inv, mul_inv, mul_comm]
            ring
        _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (witnessProfile p t * t ^ (-(1 / conjExp p))) :=
            lintegral_mono_set fun t ht => ⟨lt_trans ha_pos ht.1, lt_trans ht.2 hep_lt1⟩
    calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal htop).symm
      _ ≤ ENNReal.ofReal (K - Real.log (2 * p)) :=
          ENNReal.ofReal_le_ofReal (by dsimp [K]; linarith [le_max_left c.toReal 0])
      _ ≤ lorentzL p (witnessProfile p) := hlhs_ge
  -- 6. For every r > 1, ∫_0^1 (t^(1/p) h(t))^r / t < ⊤ via FTC with G(t) = (log(1/t))^(1-r) / (r - 1)
  have hlorentz_r : ∀ r : ℝ, 1 < r →
      ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((t ^ (1 / p) * witnessProfile p t) ^ r / t) < ⊤ := by
    intro r hr
    have hr1 : 0 < r - 1 := by linarith
    have hlog_inv_ep : Real.log (1 / ep) = 2 * p := by
      dsimp only [ep]; rw [one_div, Real.log_inv, Real.log_exp]; ring
    -- Integrand vanishes on [ep, 1)
    have hrestrict : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((t ^ (1 / p) * witnessProfile p t) ^ r / t) =
        ∫⁻ t in Set.Ioo (0 : ℝ) ep, ENNReal.ofReal ((t * (Real.log (1 / t)) ^ r)⁻¹) := by
      have hsplit : Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) ep ∪ Set.Ico ep 1 := by
        ext t; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases h : t < ep
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨not_lt.mp h, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, lt_trans h2 hep_lt1⟩
          · exact ⟨lt_of_lt_of_le hep_pos h1, h2⟩
      rw [hsplit, lintegral_union measurableSet_Ico
        (Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2.1 h1.2)]
      have hzero : ∫⁻ t in Set.Ico ep 1, ENNReal.ofReal ((t ^ (1 / p) * witnessProfile p t) ^ r / t) = 0 := by
        have hcongr : Set.EqOn (fun t : ℝ => ENNReal.ofReal ((t ^ (1 / p) * witnessProfile p t) ^ r / t))
            (fun _ => 0) (Set.Ico ep 1) := by
          intro t ht
          have hnt : ¬ (0 < t ∧ t < Real.exp (-2 * p)) := fun hc => not_lt.mpr ht.1 hc.2
          dsimp only; unfold witnessProfile; simp only [hnt, ↓reduceIte, mul_zero,
            Real.zero_rpow (by linarith : r ≠ 0), zero_div, ENNReal.ofReal_zero]
        rw [setLIntegral_congr_fun measurableSet_Ico hcongr, lintegral_zero]
      rw [hzero, add_zero]
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have htep : t < Real.exp (-2 * p) := ht.2
      dsimp only; congr 1
      unfold witnessProfile; simp only [ht.1, htep, and_self, ↓reduceIte]
      have hcancel : t ^ (1 / p) * t ^ (-(1 / p)) = 1 := by
        rw [← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero]
      have hlog_pos : 0 < Real.log (1 / t) := lt_trans (by linarith) (hlog_gt t ht.1 ht.2)
      rw [mul_div_assoc', hcancel, one_div, Real.inv_rpow hlog_pos.le, div_eq_mul_inv, mul_inv, mul_comm]
    rw [hrestrict]
    -- Exhaust Ioo 0 ep by Ioo (ep / (n + 2)) ep and bound each by (2 * p)^(1 - r) / (r - 1)
    let U (n : ℕ) : Set ℝ := Set.Ioo (ep / ((n : ℝ) + 2)) ep
    have hU_mono : Monotone U := fun n₁ n₂ h12 t ht =>
      ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left hep_pos.le (by positivity)
        (by exact_mod_cast (by omega : n₁ + 2 ≤ n₂ + 2))) ht.1, ht.2⟩
    have hU_union : (⋃ n : ℕ, U n) = Set.Ioo (0 : ℝ) ep := by
      ext t; simp only [Set.mem_iUnion, U, Set.mem_Ioo]
      constructor
      · rintro ⟨n, h1, h2⟩; exact ⟨lt_trans (by positivity) h1, h2⟩
      · rintro ⟨ht0, htep⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (ep / t)
        refine ⟨n, ?_, htep⟩
        rw [div_lt_iff₀ (by positivity)]
        have h1 : ep < (n : ℝ) * t := (div_lt_iff₀ ht0).mp hn
        nlinarith
    let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((t * (Real.log (1 / t)) ^ r)⁻¹)
    have hF_meas : Measurable F :=
      ENNReal.measurable_ofReal.comp
        ((measurable_id.mul ((Real.measurable_log.comp (measurable_const.div measurable_id)).pow_const r)).inv)
    have hsup_eq : ∫⁻ t in Set.Ioo (0 : ℝ) ep, F t = ⨆ n : ℕ, ∫⁻ t in U n, F t := by
      rw [← hU_union, ← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioo)]
      have hpt : (⋃ n, U n).indicator F = fun t => ⨆ n : ℕ, (U n).indicator F t := by
        ext t
        by_cases ht : t ∈ ⋃ n, U n
        · rw [Set.indicator_of_mem ht]
          rcases Set.mem_iUnion.mp ht with ⟨n₀, hn₀⟩
          exact le_antisymm (le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀]))
            (iSup_le fun n => Set.indicator_le_self _ _ t)
        · rw [Set.indicator_of_notMem ht]
          exact le_antisymm zero_le (iSup_le fun n => by
            rw [Set.indicator_of_notMem (fun h => ht (Set.mem_iUnion.mpr ⟨n, h⟩))])
      rw [hpt, lintegral_iSup (fun n => hF_meas.indicator measurableSet_Ioo)
        (fun n₁ n₂ h12 t => Set.indicator_le_indicator_of_subset (hU_mono h12) (fun _ => zero_le) t)]
      congr 1; ext n; exact lintegral_indicator measurableSet_Ioo _
    change ∫⁻ t in Set.Ioo (0 : ℝ) ep, F t < ⊤
    rw [hsup_eq]
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := (2 * p) ^ (1 - r) / (r - 1)))
    set a := ep / ((n : ℝ) + 2)
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have ha_lt_ep : a < ep := by dsimp [a]; rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hcont : ContinuousOn (fun t : ℝ => (t * (Real.log (1 / t)) ^ r)⁻¹) (Set.Icc a ep) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
      have hlog_pos : 0 < Real.log (1 / t) := by
        have h1 : 1 / ep ≤ 1 / t := one_div_le_one_div_of_le ht_pos ht.2
        have h2 := Real.log_le_log (one_div_pos.mpr hep_pos) h1
        rw [hlog_inv_ep] at h2; linarith
      have hcont_log : ContinuousAt (fun x : ℝ => Real.log (1 / x)) t :=
        Real.continuousAt_log (one_div_pos.mpr ht_pos).ne' |>.comp
          (continuousAt_const.div continuousAt_id ht_pos.ne')
      have hcont_rpow : ContinuousAt (fun x : ℝ => (Real.log (1 / x)) ^ r) t :=
        hcont_log.rpow_const (Or.inl hlog_pos.ne')
      exact (continuousAt_id.mul hcont_rpow).inv₀
        (mul_pos ht_pos (Real.rpow_pos_of_pos hlog_pos _)).ne' |>.continuousWithinAt
    have hint_ae : IntervalIntegrable (fun t : ℝ => (t * (Real.log (1 / t)) ^ r)⁻¹) volume a ep :=
      hcont.intervalIntegrable_of_Icc ha_lt_ep.le
    have hderiv : ∀ t ∈ Set.uIcc a ep,
        HasDerivAt (fun x : ℝ => (Real.log (1 / x)) ^ (1 - r) / (r - 1))
          ((t * (Real.log (1 / t)) ^ r)⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le ha_lt_ep.le] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
      have hlog_pos : 0 < Real.log (1 / t) := by
        have h1 : 1 / ep ≤ 1 / t := one_div_le_one_div_of_le ht_pos ht.2
        have h2 := Real.log_le_log (one_div_pos.mpr hep_pos) h1
        rw [hlog_inv_ep] at h2; linarith
      have hd1 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / t ^ 2)) t := by
        simpa [one_div] using (hasDerivAt_inv ht_pos.ne')
      have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 / x)) (-(1 / t)) t := by
        have h := hd1.log (one_div_pos.mpr ht_pos).ne'
        convert h using 1; field_simp [ht_pos.ne']
      have hd3 := (hd2.rpow_const (p := 1 - r) (Or.inl hlog_pos.ne')).div_const (r - 1)
      convert hd3 using 1
      have hexp : 1 - r - 1 = -r := by ring
      rw [hexp, Real.rpow_neg hlog_pos.le]
      field_simp [ht_pos.ne', hr1.ne', (Real.rpow_pos_of_pos hlog_pos r).ne']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ae
    rw [intervalIntegral.integral_of_le ha_lt_ep.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hftc
    dsimp only [U, F]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hint_ae.1).mono_set Set.Ioo_subset_Ioc_self)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have ht0 : 0 < t := lt_trans ha_pos ht.1
          have hlog_pos : 0 < Real.log (1 / t) := lt_trans (by linarith) (hlog_gt t ht0 ht.2)
          exact inv_nonneg.mpr (mul_pos ht0 (Real.rpow_pos_of_pos hlog_pos _)).le),
      hftc, hlog_inv_ep]
    apply ENNReal.ofReal_le_ofReal
    have hlog_a_pos : 0 < Real.log (1 / a) := lt_trans (by linarith) (hlog_gt a ha_pos ha_lt_ep)
    have hga_nn : 0 ≤ (Real.log (1 / a)) ^ (1 - r) / (r - 1) :=
      div_nonneg (Real.rpow_nonneg hlog_a_pos.le _) hr1.le
    linarith
  exact ⟨⟨hnn, hanti, hint⟩, hlorentz_top, hlorentz_r, ⟨1 / (2 * p), hunif⟩⟩

/-- Shared assembly for Theorem 1.1 given any prototypes `G` satisfying `hG_open`, `hG_sub`, `hG_loss`
and the conclusions of Proposition 8.2. -/
private lemma thm_1_1_main_common
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (G : ℕ → Set (Euc d))
    (hG_open : ∀ m, 1 ≤ m → IsOpen (G m))
    (hG_sub : ∀ m (hm : 1 ≤ m), G m ⊆ (seq m hm).Omega)
    (hG_loss : ∀ m (hm : 1 ≤ m),
      volume ((seq m hm).Omega \ G m) < ENNReal.ofReal (tau m ^ conjExp p / 16))
    (h82_res :
      let B := homothecyBasis d G
      IsDensityBasis d B ∧
      HasRestrictedWeakType d B p ∧
      ∃ C_p : ℝ, 0 < C_p ∧ ∀ u : ℝ, 1 ≤ u → halo d B u ≤ ENNReal.ofReal (C_p * u ^ p)) :
    let B := homothecyBasis d G
    IsDensityBasis d B ∧
    (∃ c_p C_p : ℝ, 0 < c_p ∧ c_p ≤ C_p ∧
      ∀ u : ℝ, 1 ≤ u →
        ENNReal.ofReal (c_p * u ^ p) ≤ halo d B u ∧
        halo d B u ≤ ENNReal.ofReal (C_p * u ^ p)) ∧
    (∀ h : ℝ → ℝ, IsValidProfile h →
      (lorentzL p h < ⊤ →
        ∀ f : Euc d → ℝ, Measurable f → (∀ x, x ∉ unitCube d → f x = 0) →
          HasDistOnQ d f h → Differentiates d B f) ∧
      (lorentzL p h = ⊤ →
        ∃ f : Euc d → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
          (∀ x, x ∉ unitCube d → f x = 0) ∧
          HasDistOnQ d f h ∧ LimsupAvgInfOn d B f (unitCube d))) ∧
    (∃ (f : Euc d → ℝ) (h : ℝ → ℝ),
      Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, x ∉ unitCube d → f x = 0) ∧
      IsValidProfile h ∧ HasDistOnQ d f h ∧
      (∫⁻ x, ENNReal.ofReal (|f x| ^ p) < ⊤) ∧
      (∀ r : ℝ, 1 < r →
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((t ^ (1 / p) * h t) ^ r / t) < ⊤) ∧
      (∃ M : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ^ (1 / p) * h t ≤ M) ∧
      (∫⁻ x, halo d B |f x| < ⊤) ∧
      LimsupAvgInfOn d B f (unitCube d) ∧
      HasRestrictedWeakType d B p ∧
      ¬ HasWeakType d B p) := by
  have hp0 : 0 < p := by linarith
  set B := homothecyBasis d G
  rcases h82_res with ⟨hB_dens, hB_rwt, C_p, hCp_pos, hCp_upper⟩
  obtain ⟨c_p, hcp_pos, hcp_lower⟩ := prop_9_1_lower_halo_proved d hd p hp seq G hG_open hG_sub hG_loss
  refine ⟨hB_dens, ?_, ?_, ?_⟩
  · -- Exact power-law halo
    refine ⟨c_p, max c_p C_p, hcp_pos, le_max_left _ _, fun u hu => ⟨hcp_lower u hu, ?_⟩⟩
    exact le_trans (hCp_upper u hu)
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · -- Sharp L^{p,1} differentiation threshold
    intro h hh
    exact ⟨fun hL f hf_meas hf_supp hf_dist =>
        prop_10_1_pos_diff_proved d p hp B hB_dens hB_rwt h hh hL f hf_meas hf_supp hf_dist,
      fun hL => prop_10_2_neg_diff_proved d hd p hp seq G hG_open hG_sub hG_loss h hh hL⟩
  · -- Single counterexample witness f with profile h = witnessProfile p
    set h := witnessProfile p
    obtain ⟨hh, hL_top, hlorentz_r, hM⟩ := witnessProfile_props hp
    obtain ⟨f, hf_meas, hf_nn, hf_supp, hf_dist, hf_div⟩ :=
      prop_10_2_neg_diff_proved d hd p hp seq G hG_open hG_sub hG_loss h hh hL_top
    -- L^p integrability of f via layer cake and r = p instance of hlorentz_r
    have hf_Lp : ∫⁻ x, ENNReal.ofReal (|f x| ^ p) < ⊤ := by
      let h0 : ℝ → ℝ := fun s => if 0 < s ∧ s < 1 then h s else 0
      have hh0_meas : Measurable h0 := measurable_profile_zeroExt hh
      have hh0_nn : ∀ s, 0 ≤ h0 s := fun s => by
        dsimp [h0]; by_cases hs : 0 < s ∧ s < 1
        · simp only [hs.1, hs.2, and_self, ↓reduceIte]; exact hh.1 s hs
        · simp only [hs, ↓reduceIte]; exact le_rfl
      have hf_abs_p_meas : Measurable (fun x : Euc d => |f x| ^ p) :=
        (continuous_abs.measurable.comp hf_meas).pow_const p
      rw [lintegral_eq_lintegral_meas_lt volume (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        hf_abs_p_meas.aemeasurable]
      have hdist_p : Set.EqOn
          (fun t : ℝ => volume {x : Euc d | t < |f x| ^ p})
          (fun t : ℝ => volume {s : ℝ | t < (h0 s) ^ p}) (Set.Ioi (0 : ℝ)) := by
        intro t ht
        have ht0 : 0 < t := ht
        have hiff : ∀ a : ℝ, 0 ≤ a → (t < a ^ p ↔ t ^ (1 / p) < a) := fun a ha => by
          constructor
          · intro hlt
            have h1 := Real.rpow_lt_rpow ht0.le hlt (by positivity : (0 : ℝ) < 1 / p)
            rwa [← Real.rpow_mul ha, mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
          · intro hlt
            have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg ht0.le _) hlt hp0
            rwa [← Real.rpow_mul ht0.le, one_div_mul_cancel hp0.ne', Real.rpow_one] at h1
        have h1 : {x : Euc d | t < |f x| ^ p} = {x ∈ unitCube d | t ^ (1 / p) < |f x|} := by
          ext x; simp only [Set.mem_ofPred_eq, hiff |f x| (abs_nonneg _)]
          exact ⟨fun hlt => ⟨by by_contra hnot; rw [hf_supp x hnot, abs_zero] at hlt
                                linarith [Real.rpow_pos_of_pos ht0 (1 / p)], hlt⟩, fun h => h.2⟩
        have h2 : {s : ℝ | t < (h0 s) ^ p} = {s ∈ Set.Ioo (0 : ℝ) 1 | t ^ (1 / p) < h s} := by
          ext s; simp only [Set.mem_ofPred_eq, hiff (h0 s) (hh0_nn s), h0]
          by_cases hs : 0 < s ∧ s < 1
          · simp [hs]
          · simp only [hs, ↓reduceIte, Set.mem_Ioo, false_and, iff_false, not_lt]
            exact Real.rpow_nonneg ht0.le _
        change volume {x : Euc d | t < |f x| ^ p} = volume {s : ℝ | t < (h0 s) ^ p}
        rw [h1, h2, hf_dist (t ^ (1 / p)) (Real.rpow_nonneg ht0.le _)]
      rw [setLIntegral_congr_fun measurableSet_Ioi hdist_p,
        ← lintegral_eq_lintegral_meas_lt volume (ae_of_all _ fun s => Real.rpow_nonneg (hh0_nn s) _)
          (hh0_meas.pow_const p).aemeasurable]
      have hsupp : ∫⁻ s : ℝ, ENNReal.ofReal ((h0 s) ^ p) =
          ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((s ^ (1 / p) * h s) ^ p / s) := by
        have hind : (fun s : ℝ => ENNReal.ofReal ((h0 s) ^ p)) =
            (Set.Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal ((s ^ (1 / p) * h s) ^ p / s)) := by
          ext s; dsimp only [h0]
          by_cases hs : 0 < s ∧ s < 1
          · have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := hs
            simp only [hs.1, hs.2, and_self, ↓reduceIte, Set.indicator_of_mem hsIoo]
            congr 1
            rw [Real.mul_rpow (Real.rpow_nonneg hs.1.le _) (hh.1 s hsIoo),
              ← Real.rpow_mul hs.1.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
              mul_div_cancel_left₀ _ hs.1.ne']
          · have hsIoo : s ∉ Set.Ioo (0 : ℝ) 1 := hs
            simp only [hs, ↓reduceIte, Real.zero_rpow hp0.ne', ENNReal.ofReal_zero,
              Set.indicator_of_notMem hsIoo]
        rw [hind, lintegral_indicator measurableSet_Ioo]
      rw [hsupp]
      exact hlorentz_r p hp
    -- ∫⁻ x, halo d B |f x| < ⊤
    have hhalo_int : ∫⁻ x, halo d B |f x| < ⊤ := by
      have hpt : ∀ x : Euc d, halo d B |f x| ≤
          (unitCube d).indicator (fun _ => (1 : ℝ≥0∞)) x +
            ENNReal.ofReal C_p * ENNReal.ofReal (|f x| ^ p) := by
        intro x
        by_cases hxQ : x ∈ unitCube d
        · rw [Set.indicator_of_mem hxQ]
          by_cases h1 : 1 ≤ |f x|
          · exact le_trans (hCp_upper |f x| h1) (by
              rw [ENNReal.ofReal_mul hCp_pos.le]; exact le_add_self)
          · push Not at h1
            unfold halo
            simp only [not_lt.mpr h1.le, ↓reduceIte]
            exact le_trans (le_trans (ENNReal.ofReal_le_ofReal h1.le) (by rw [ENNReal.ofReal_one]))
              le_self_add
        · rw [hf_supp x hxQ, abs_zero]
          have h0 : halo d B 0 = 0 := by unfold halo; simp [show ¬ ((1 : ℝ) < 0) by norm_num]
          rw [h0]; exact zero_le
      have hQ_meas : MeasurableSet (unitCube d) :=
        (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).measurableSet
      have hmeas_lp : Measurable (fun x : Euc d => ENNReal.ofReal (|f x| ^ p)) :=
        ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hf_meas).pow_const p)
      calc ∫⁻ x, halo d B |f x|
          ≤ ∫⁻ x, ((unitCube d).indicator (fun _ => (1 : ℝ≥0∞)) x +
              ENNReal.ofReal C_p * ENNReal.ofReal (|f x| ^ p)) := lintegral_mono hpt
        _ = (∫⁻ x, (unitCube d).indicator (fun _ => (1 : ℝ≥0∞)) x) +
              ∫⁻ x, ENNReal.ofReal C_p * ENNReal.ofReal (|f x| ^ p) :=
            lintegral_add_left (measurable_const.indicator hQ_meas) _
        _ = volume (unitCube d) + ENNReal.ofReal C_p * ∫⁻ x, ENNReal.ofReal (|f x| ^ p) := by
            rw [lintegral_indicator hQ_meas, setLIntegral_const, one_mul,
              lintegral_const_mul _ hmeas_lp]
        _ < ⊤ := by
            rw [volume_unitCube]
            exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_Lp⟩
    -- Failure of full weak type (p, p)
    have hnot_wt : ¬ HasWeakType d B p := by
      rintro ⟨C, hC_pos, hWT⟩
      have hQ_meas : MeasurableSet (unitCube d) :=
        (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).measurableSet
      -- For every α > 0, almost every z ∈ Q has ofReal α < maxOp d B f z
      have hvol_ge1 : ∀ α : ℝ, 0 < α → 1 ≤ volume {z : Euc d | ENNReal.ofReal α < maxOp d B f z} := by
        intro α hα
        have hae : ∀ᵐ z ∂((volume : Measure (Euc d)).restrict (unitCube d)),
            ENNReal.ofReal α < maxOp d B f z := by
          filter_upwards [hf_div] with z hz
          obtain ⟨R, hRB, hzR, _, havg⟩ := hz α 1 zero_lt_one
          have hR_open := (hB_dens.1.1 R hRB).1
          have hR_bdd := (hB_dens.1.1 R hRB).2.1
          have hR_ne := (hB_dens.1.1 R hRB).2.2
          have hR_pos : 0 < volume R := hR_open.measure_pos volume hR_ne
          have hR_fin : volume R < ⊤ := hR_bdd.measure_lt_top
          have hR_toReal_pos : 0 < (volume R).toReal := ENNReal.toReal_pos hR_pos.ne' hR_fin.ne
          have hf_int_R : IntegrableOn f R volume := by
            -- f is L^p integrable hence L^1 integrable on bounded R
            have h1 : ∀ x : Euc d, ENNReal.ofReal |f x| ≤ 1 + ENNReal.ofReal (|f x| ^ p) := fun x => by
              by_cases hfx : 1 ≤ |f x|
              · refine le_trans ?_ le_add_self
                apply ENNReal.ofReal_le_ofReal
                calc |f x| = |f x| ^ (1 : ℝ) := (Real.rpow_one _).symm
                  _ ≤ |f x| ^ p := Real.rpow_le_rpow_of_exponent_le hfx hp.le
              · refine le_trans (ENNReal.ofReal_le_ofReal (not_le.mp hfx).le) ?_
                rw [ENNReal.ofReal_one]; exact le_self_add
            refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
            show ∫⁻ x in R, ‖f x‖ₑ < ⊤
            simp_rw [Real.enorm_eq_ofReal_abs]
            calc ∫⁻ x in R, ENNReal.ofReal |f x|
                ≤ ∫⁻ x in R, (1 + ENNReal.ofReal (|f x| ^ p)) := lintegral_mono h1
              _ = volume R + ∫⁻ x in R, ENNReal.ofReal (|f x| ^ p) := by
                  rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
              _ ≤ volume R + ∫⁻ x, ENNReal.ofReal (|f x| ^ p) :=
                  add_le_add_right (setLIntegral_le_lintegral _ _) _
              _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hR_fin, hf_Lp⟩
          have hlavg_eq : ENNReal.ofReal (setAvg d R f) =
              lavg d R (fun x => ENNReal.ofReal |f x|) := by
            unfold setAvg lavg
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hR_toReal_pos.le),
              ENNReal.ofReal_inv_of_pos hR_toReal_pos, ENNReal.ofReal_toReal hR_fin.ne,
              ofReal_integral_eq_lintegral_ofReal hf_int_R (ae_of_all _ hf_nn),
              ENNReal.div_eq_inv_mul]
            congr 1; apply setLIntegral_congr_fun hR_open.measurableSet
            intro x _; change ENNReal.ofReal (f x) = ENNReal.ofReal |f x|
            rw [abs_of_nonneg (hf_nn x)]
          have hlt : ENNReal.ofReal α < lavg d R (fun x => ENNReal.ofReal |f x|) := by
            rw [← hlavg_eq]
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hα havg)).mpr havg
          exact lt_of_lt_of_le hlt (le_iSup_of_le R (le_iSup_of_le hRB (le_iSup_of_le hzR le_rfl)))
        have hzero : volume (unitCube d \ {z : Euc d | ENNReal.ofReal α < maxOp d B f z}) = 0 := by
          rw [ae_iff] at hae
          rw [Measure.restrict_apply' hQ_meas] at hae
          have hEq : unitCube d \ {z : Euc d | ENNReal.ofReal α < maxOp d B f z} =
              {z : Euc d | ¬ ENNReal.ofReal α < maxOp d B f z} ∩ unitCube d := by
            ext z; simp [and_comm]
          rw [hEq]; exact hae
        have hsub : unitCube d ⊆ {z : Euc d | ENNReal.ofReal α < maxOp d B f z} ∪
            (unitCube d \ {z : Euc d | ENNReal.ofReal α < maxOp d B f z}) := fun z hz => by
          by_cases h : ENNReal.ofReal α < maxOp d B f z
          · exact Or.inl h
          · exact Or.inr ⟨hz, h⟩
        calc (1 : ℝ≥0∞) = volume (unitCube d) := (volume_unitCube d).symm
          _ ≤ volume ({z : Euc d | ENNReal.ofReal α < maxOp d B f z} ∪
                (unitCube d \ {z : Euc d | ENNReal.ofReal α < maxOp d B f z})) := measure_mono hsub
          _ ≤ volume {z : Euc d | ENNReal.ofReal α < maxOp d B f z} +
                volume (unitCube d \ {z : Euc d | ENNReal.ofReal α < maxOp d B f z}) := measure_union_le _ _
          _ = volume {z : Euc d | ENNReal.ofReal α < maxOp d B f z} := by rw [hzero, add_zero]
      set I : ℝ := (∫⁻ x, ENNReal.ofReal (|f x| ^ p)).toReal
      have hI_nn : 0 ≤ I := ENNReal.toReal_nonneg
      set α : ℝ := (2 * C * I + 1) ^ (1 / p)
      have hα_pos : 0 < α := Real.rpow_pos_of_pos (by positivity) _
      have hbound := le_trans (hvol_ge1 α hα_pos) (hWT f hf_meas α hα_pos)
      rw [← ENNReal.ofReal_toReal hf_Lp.ne, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_mul (mul_nonneg hC_pos.le (Real.rpow_nonneg hα_pos.le _))] at hbound
      have hreal : 1 ≤ C * α ^ (-p) * I :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hα_pos.le _)) hI_nn)).mp hbound
      have hα_p : α ^ (-p) = (2 * C * I + 1)⁻¹ := by
        dsimp only [α]
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * C * I + 1)]
        have hexp : 1 / p * -p = -1 := by field_simp [hp0.ne']
        rw [hexp, Real.rpow_neg_one]
      rw [hα_p] at hreal
      have hmul := mul_le_mul_of_nonneg_right hreal (by positivity : (0 : ℝ) ≤ 2 * C * I + 1)
      have hsimp : C * (2 * C * I + 1)⁻¹ * I * (2 * C * I + 1) = C * I := by
        field_simp [show 2 * C * I + 1 ≠ 0 by positivity]
      rw [one_mul, hsimp] at hmul
      have : 0 ≤ C * I := mul_nonneg hC_pos.le hI_nn
      linarith
    exact ⟨f, h, hf_meas, hf_nn, hf_supp, hh, hf_dist, hf_Lp, hlorentz_r, hM,
      hhalo_int, hf_div, hB_rwt, hnot_wt⟩

/-- **Theorem 1.1 (`d = 1`, Main Theorem on the line), parameterized by Theorem 3.2 and Proposition 8.2.** -/
theorem thm_1_1_main_d1_of
    (h32 : ∀ (d : ℕ) [NeZero d], d = 1 ∨ d = 2 → ∀ (p : ℝ), 1 < p →
      ∃ seq : (m : ℕ) → 1 ≤ m → StageRealization d p m,
        SatisfiesU d p seq ∧
        SatisfiesP d p seq ∧
        (∀ m₁ m₂ (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂), m₁ < m₂ →
          meshRho p m₂ (seq m₂ h₂).P0 1 ≤ meshRho p m₁ (seq m₁ h₁).P0 m₁))
    (h82 : ∀ (d : ℕ) [NeZero d], d = 1 ∨ d = 2 →
      HardyLittlewoodCubeBounds d →
      ∀ (p : ℝ), 1 < p →
      ∀ (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m),
        SatisfiesU d p seq → SatisfiesP d p seq →
        ∀ (G : ℕ → Set (Euc d)),
          (∀ m, 1 ≤ m → IsOpen (G m)) →
          (∀ m (hm : 1 ≤ m), G m ⊆ (seq m hm).Omega) →
          (∀ m (hm : 1 ≤ m),
            volume ((seq m hm).Omega \ G m) < ENNReal.ofReal (tau m ^ conjExp p / 16)) →
          let B := homothecyBasis d G
          IsDensityBasis d B ∧
          HasRestrictedWeakType d B p ∧
          ∃ C_p : ℝ, 0 < C_p ∧ ∀ u : ℝ, 1 ≤ u → halo d B u ≤ ENNReal.ofReal (C_p * u ^ p))
    (HL : HardyLittlewoodCubeBounds 1)
    (p : ℝ) (hp : 1 < p) :
    ∃ G : ℕ → Set (Euc 1),
      (∀ m, 1 ≤ m → G m ⊆ unitCube 1 ∧ IsOpen (G m) ∧ Bornology.IsBounded (G m) ∧
        (G m).Nonempty ∧ IsDisconnectedFiniteUnionOpenIntervals (G m)) ∧
      let B := homothecyBasis 1 G
      IsDensityBasis 1 B ∧
      (∃ c_p C_p : ℝ, 0 < c_p ∧ c_p ≤ C_p ∧
        ∀ u : ℝ, 1 ≤ u →
          ENNReal.ofReal (c_p * u ^ p) ≤ halo 1 B u ∧
          halo 1 B u ≤ ENNReal.ofReal (C_p * u ^ p)) ∧
      (∀ h : ℝ → ℝ, IsValidProfile h →
        (lorentzL p h < ⊤ →
          ∀ f : Euc 1 → ℝ, Measurable f → (∀ x, x ∉ unitCube 1 → f x = 0) →
            HasDistOnQ 1 f h → Differentiates 1 B f) ∧
        (lorentzL p h = ⊤ →
          ∃ f : Euc 1 → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
            (∀ x, x ∉ unitCube 1 → f x = 0) ∧
            HasDistOnQ 1 f h ∧ LimsupAvgInfOn 1 B f (unitCube 1))) ∧
      (∃ (f : Euc 1 → ℝ) (h : ℝ → ℝ),
        Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, x ∉ unitCube 1 → f x = 0) ∧
        IsValidProfile h ∧ HasDistOnQ 1 f h ∧
        (∫⁻ x, ENNReal.ofReal (|f x| ^ p) < ⊤) ∧
        (∀ r : ℝ, 1 < r →
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((t ^ (1 / p) * h t) ^ r / t) < ⊤) ∧
        (∃ M : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ^ (1 / p) * h t ≤ M) ∧
        (∫⁻ x, halo 1 B |f x| < ⊤) ∧
        LimsupAvgInfOn 1 B f (unitCube 1) ∧
        HasRestrictedWeakType 1 B p ∧
        ¬ HasWeakType 1 B p) := by
  obtain ⟨seq, hU, hP, _⟩ := h32 1 (Or.inl rfl) p hp
  let G : ℕ → Set (Euc 1) := fun m => if hm : 1 ≤ m then (seq m hm).Rset else ∅
  have hG_eq : ∀ m (hm : 1 ≤ m), G m = (seq m hm).Rset := fun m hm => by dsimp [G]; simp [hm]
  have hOm_eq : ∀ m (hm : 1 ≤ m), (seq m hm).Omega = (seq m hm).Rset := fun m hm => by
    unfold StageRealization.Omega StageRealization.Rset envelopeOmega; simp
  have hG_open : ∀ m, 1 ≤ m → IsOpen (G m) := fun m hm => by
    rw [hG_eq m hm]
    exact retainedR_isOpen 1 (Or.inl rfl) p hp m hm (seq m hm).P0 (seq m hm).hP0 (seq m hm).ω
  have hG_sub : ∀ m (hm : 1 ≤ m), G m ⊆ (seq m hm).Omega := fun m hm => by
    rw [hG_eq m hm, hOm_eq m hm]
  have hG_loss : ∀ m (hm : 1 ≤ m),
      volume ((seq m hm).Omega \ G m) < ENNReal.ofReal (tau m ^ conjExp p / 16) := fun m hm => by
    rw [hG_eq m hm, hOm_eq m hm, Set.sdiff_self, measure_empty]
    exact ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos (tau_pos m) _) (by norm_num))
  have hG_reg : ∀ m, 1 ≤ m → G m ⊆ unitCube 1 ∧ IsOpen (G m) ∧ Bornology.IsBounded (G m) ∧
      (G m).Nonempty ∧ IsDisconnectedFiniteUnionOpenIntervals (G m) := fun m hm => by
    have hsubQ : G m ⊆ unitCube 1 := by
      rw [hG_eq m hm]; exact retainedR_subset_unitCube 1 p m (seq m hm).P0 (seq m hm).ω
    have hbdd : Bornology.IsBounded (G m) := by
      refine (Metric.isBounded_closedBall (x := (0 : Euc 1)) (r := 1)).subset fun z hz => ?_
      have hzQ := hsubQ hz
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j; have hj : 0 < z j ∧ z j < 1 := hzQ j (Set.mem_univ j)
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, hj.2.le⟩
    have hdisc : IsDisconnectedFiniteUnionOpenIntervals (seq m hm).Rset ∧ (seq m hm).Rset.Nonempty :=
      retainedR_d1_disconnected_intervals p hp m hm (seq m hm).P0 (seq m hm).hP0 (seq m hm).ω
    rw [← hG_eq m hm] at hdisc
    exact ⟨hsubQ, hG_open m hm, hbdd, hdisc.2, hdisc.1⟩
  have h82_res := h82 1 (Or.inl rfl) HL p hp seq hU hP G hG_open hG_sub hG_loss
  exact ⟨G, hG_reg, thm_1_1_main_common 1 (Or.inl rfl) p hp seq G hG_open hG_sub hG_loss h82_res⟩

/-- **Theorem 1.1 (`d = 2`, Main Theorem in the plane), parameterized by Theorem 3.2 and Proposition 8.2.** -/
theorem thm_1_1_main_d2_of
    (h32 : ∀ (d : ℕ) [NeZero d], d = 1 ∨ d = 2 → ∀ (p : ℝ), 1 < p →
      ∃ seq : (m : ℕ) → 1 ≤ m → StageRealization d p m,
        SatisfiesU d p seq ∧
        SatisfiesP d p seq ∧
        (∀ m₁ m₂ (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂), m₁ < m₂ →
          meshRho p m₂ (seq m₂ h₂).P0 1 ≤ meshRho p m₁ (seq m₁ h₁).P0 m₁))
    (h82 : ∀ (d : ℕ) [NeZero d], d = 1 ∨ d = 2 →
      HardyLittlewoodCubeBounds d →
      ∀ (p : ℝ), 1 < p →
      ∀ (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m),
        SatisfiesU d p seq → SatisfiesP d p seq →
        ∀ (G : ℕ → Set (Euc d)),
          (∀ m, 1 ≤ m → IsOpen (G m)) →
          (∀ m (hm : 1 ≤ m), G m ⊆ (seq m hm).Omega) →
          (∀ m (hm : 1 ≤ m),
            volume ((seq m hm).Omega \ G m) < ENNReal.ofReal (tau m ^ conjExp p / 16)) →
          let B := homothecyBasis d G
          IsDensityBasis d B ∧
          HasRestrictedWeakType d B p ∧
          ∃ C_p : ℝ, 0 < C_p ∧ ∀ u : ℝ, 1 ≤ u → halo d B u ≤ ENNReal.ofReal (C_p * u ^ p))
    (HL : HardyLittlewoodCubeBounds 2)
    (JC : JordanCurveHomotopyInput)
    (hSmooth : SmoothJordanApproxProp)
    (p : ℝ) (hp : 1 < p) :
    ∃ G : ℕ → Set (Euc 2),
      (∀ m, 1 ≤ m → G m ⊆ unitCube 2 ∧ IsAnalyticJordanDomain (G m) ∧ (G m).Nonempty) ∧
      let B := homothecyBasis 2 G
      IsDensityBasis 2 B ∧
      (∃ c_p C_p : ℝ, 0 < c_p ∧ c_p ≤ C_p ∧
        ∀ u : ℝ, 1 ≤ u →
          ENNReal.ofReal (c_p * u ^ p) ≤ halo 2 B u ∧
          halo 2 B u ≤ ENNReal.ofReal (C_p * u ^ p)) ∧
      (∀ h : ℝ → ℝ, IsValidProfile h →
        (lorentzL p h < ⊤ →
          ∀ f : Euc 2 → ℝ, Measurable f → (∀ x, x ∉ unitCube 2 → f x = 0) →
            HasDistOnQ 2 f h → Differentiates 2 B f) ∧
        (lorentzL p h = ⊤ →
          ∃ f : Euc 2 → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
            (∀ x, x ∉ unitCube 2 → f x = 0) ∧
            HasDistOnQ 2 f h ∧ LimsupAvgInfOn 2 B f (unitCube 2))) ∧
      (∃ (f : Euc 2 → ℝ) (h : ℝ → ℝ),
        Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, x ∉ unitCube 2 → f x = 0) ∧
        IsValidProfile h ∧ HasDistOnQ 2 f h ∧
        (∫⁻ x, ENNReal.ofReal (|f x| ^ p) < ⊤) ∧
        (∀ r : ℝ, 1 < r →
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((t ^ (1 / p) * h t) ^ r / t) < ⊤) ∧
        (∃ M : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ^ (1 / p) * h t ≤ M) ∧
        (∫⁻ x, halo 2 B |f x| < ⊤) ∧
        LimsupAvgInfOn 2 B f (unitCube 2) ∧
        HasRestrictedWeakType 2 B p ∧
        ¬ HasWeakType 2 B p) := by
  obtain ⟨seq, hU, hP, _⟩ := h32 2 (Or.inr rfl) p hp
  have hEx : ∀ m (hm : 1 ≤ m), ∃ Gm : Set (Euc 2),
      IsAnalyticJordanDomain Gm ∧ Gm.Nonempty ∧ Gm ⊆ (seq m hm).Omega ∧
      volume ((seq m hm).Omega \ Gm) < ENNReal.ofReal (tau m ^ conjExp p / 16) := by
    intro m hm
    obtain ⟨_, hOm_open, hOm_bdd, hOm_conn, ⟨x₀, hx₀⟩⟩ :=
      envelopeOmega_d2_regular p hp m hm (seq m hm)
    have hε_pos : 0 < tau m ^ conjExp p / 16 := div_pos (Real.rpow_pos_of_pos (tau_pos m) _) (by norm_num)
    obtain ⟨Gm, hGm_jd, hx₀_Gm, hcl_sub, hloss⟩ :=
      prop_8_1_jordan_proved JC hSmooth (seq m hm).Omega x₀ (tau m ^ conjExp p / 16)
        hOm_open hOm_bdd hOm_conn hx₀ hε_pos
    exact ⟨Gm, hGm_jd, ⟨x₀, hx₀_Gm⟩, Set.Subset.trans subset_closure hcl_sub, hloss⟩
  let G : ℕ → Set (Euc 2) := fun m => if hm : 1 ≤ m then Classical.choose (hEx m hm) else ∅
  have hG_spec : ∀ m (hm : 1 ≤ m),
      IsAnalyticJordanDomain (G m) ∧ (G m).Nonempty ∧ G m ⊆ (seq m hm).Omega ∧
      volume ((seq m hm).Omega \ G m) < ENNReal.ofReal (tau m ^ conjExp p / 16) := fun m hm => by
    have heq : G m = Classical.choose (hEx m hm) := by dsimp [G]; simp [hm]
    rw [heq]; exact Classical.choose_spec (hEx m hm)
  have hG_open : ∀ m, 1 ≤ m → IsOpen (G m) := fun m hm => (hG_spec m hm).1.1
  have hG_sub : ∀ m (hm : 1 ≤ m), G m ⊆ (seq m hm).Omega := fun m hm => (hG_spec m hm).2.2.1
  have hG_loss : ∀ m (hm : 1 ≤ m),
      volume ((seq m hm).Omega \ G m) < ENNReal.ofReal (tau m ^ conjExp p / 16) := fun m hm => (hG_spec m hm).2.2.2
  have hG_reg : ∀ m, 1 ≤ m → G m ⊆ unitCube 2 ∧ IsAnalyticJordanDomain (G m) ∧ (G m).Nonempty := fun m hm =>
    ⟨Set.Subset.trans (hG_sub m hm) (envelopeOmega_d2_regular p hp m hm (seq m hm)).1,
     (hG_spec m hm).1, (hG_spec m hm).2.1⟩
  have h82_res := h82 2 (Or.inr rfl) HL p hp seq hU hP G hG_open hG_sub hG_loss
  exact ⟨G, hG_reg, thm_1_1_main_common 2 (Or.inr rfl) p hp seq G hG_open hG_sub hG_loss h82_res⟩

end HaloDisproof







