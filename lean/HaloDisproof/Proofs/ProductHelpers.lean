/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import HaloDisproof.Defs.Construction
public import HaloDisproof.Defs.Analysis
public import HaloDisproof.Proofs.BFBlowupAndCoupling
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic

/-! # Proofs of Lemma 5.1 (Separated Conditional Mean) and Lemma 5.2 (Discretization)

Pure Mathlib proofs of:
- `lem_5_1_sep_mean_proved`: Conditional expectation error bound for a separated active tuple
  (Section 5.1, Lemma 5.1), using Lemma 2.1 (`lem_2_1_word_coupling_proved`).
- `lem_5_2_discretize_proved`: Deterministic finite discretization of normalized configurations
  via 2D affine line-arrangement sign-vector counting (Section 5.2, Lemma 5.2). -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset Filter Topology
open scoped ENNReal NNReal Classical

/-! ### Section 1: Mesh, Grid, Measurability, and Density Helpers -/

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma conjExp_gt_one {p : ℝ} (hp : 1 < p) : 1 < conjExp p := by
  unfold conjExp
  have hsub : 0 < p - 1 := by linarith
  rw [one_lt_div hsub]
  linarith

private lemma momentExp_ge_three {p : ℝ} : 3 ≤ momentExp p := by
  unfold momentExp
  have h2 : (2 : ℝ) ≤ max (conjExp p) 2 := le_max_right _ _
  have hf : 2 ≤ Nat.floor (max (conjExp p) 2) := Nat.le_floor h2
  omega

private lemma bandExp_mono {p : ℝ} (hp : 1 < p) {a b : ℕ} (hab : a ≤ b) :
    bandExp p a ≤ bandExp p b := by
  unfold bandExp
  have hq : 0 ≤ conjExp p := by linarith [conjExp_gt_one hp]
  have hmul : (a : ℝ) * conjExp p ≤ (b : ℝ) * conjExp p :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hq
  exact Int.toNat_le_toNat (Int.ceil_mono hmul)

private lemma rhoExp_mono {p : ℝ} {m P0 a b : ℕ} (hab : a ≤ b) :
    rhoExp p m P0 a ≤ rhoExp p m P0 b := by
  unfold rhoExp
  split_ifs with ha hb hb
  · exact le_rfl
  · omega
  · omega
  · have h8 : 8 ^ a ≤ 8 ^ b := Nat.pow_le_pow_right (by decide) hab
    exact Nat.add_le_add_left (Nat.mul_le_mul_left P0 h8) _

private lemma rhoExp_ge_sixteen {p : ℝ} {m P0 k : ℕ} (hk1 : 1 ≤ k) (hP0 : 2 ≤ P0) :
    16 ≤ rhoExp p m P0 k := by
  unfold rhoExp
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte]
  have h8 : 8 ≤ 8 ^ k := by
    calc 8 = 8 ^ 1 := by norm_num
      _ ≤ 8 ^ k := Nat.pow_le_pow_right (by decide) hk1
  nlinarith

private lemma subdivExp_ge_sixteen {p : ℝ} {m P0 k : ℕ} (hk1 : 1 ≤ k) (hP0 : 2 ≤ P0) :
    16 ≤ subdivExp p m P0 k := by
  unfold subdivExp rhoExp
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte]
  by_cases hk1' : k - 1 = 0
  · simp only [hk1', ↓reduceIte]
    have hk_eq : k = 1 := by omega
    subst hk_eq
    omega
  · simp only [hk1', ↓reduceIte]
    have hpow : 8 ^ k = 8 * 8 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
    have hge8 : 8 ≤ 8 ^ (k - 1) := by
      have hk2 : 1 ≤ k - 1 := by omega
      calc 8 = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ (k - 1) := Nat.pow_le_pow_right (by decide) hk2
    have hdiff : P0 * 8 ^ k - P0 * 8 ^ (k - 1) = P0 * (7 * 8 ^ (k - 1)) := by
      rw [hpow]
      have : P0 * (8 * 8 ^ (k - 1)) = P0 * (7 * 8 ^ (k - 1)) + P0 * 8 ^ (k - 1) := by ring
      omega
    have h1 : P0 * 8 ^ k - P0 * 8 ^ (k - 1) =
        (bandExp p m + P0 * 8 ^ k) - (bandExp p m + P0 * 8 ^ (k - 1)) := by omega
    rw [← h1, hdiff]
    nlinarith

private lemma wordsPerParent_pos {d : ℕ} {p : ℝ} {m P0 k : ℕ} :
    0 < wordsPerParent d p m P0 k := by
  unfold wordsPerParent; positivity

private lemma wordsPerParent_dvd_eight {d : ℕ} [NeZero d] {p : ℝ} {m P0 k : ℕ}
    (hk1 : 1 ≤ k) (hP0 : 2 ≤ P0) :
    8 ∣ wordsPerParent d p m P0 k := by
  unfold wordsPerParent
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hs : 16 ≤ subdivExp p m P0 k := subdivExp_ge_sixteen hk1 hP0
  have hge3 : 3 ≤ d * subdivExp p m P0 k - 2 := by
    have : 16 ≤ d * subdivExp p m P0 k := by nlinarith
    omega
  have hpow : (2 : ℕ) ^ 3 ∣ 2 ^ (d * subdivExp p m P0 k - 2) :=
    Nat.pow_dvd_pow 2 hge3
  simpa using hpow

private lemma meshRho_pos (p : ℝ) (m P0 k : ℕ) : 0 < meshRho p m P0 k := by
  unfold meshRho; positivity

private lemma meshRho_le_one (p : ℝ) (m P0 k : ℕ) : meshRho p m P0 k ≤ 1 := by
  unfold meshRho
  have hle : (-(rhoExp p m P0 k : ℤ)) ≤ 0 := by omega
  calc (2 : ℝ) ^ (-(rhoExp p m P0 k : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    _ = 1 := by norm_num

private lemma meshRho_eq_inv_pow (p : ℝ) (m P0 k : ℕ) :
    meshRho p m P0 k = ((2 ^ rhoExp p m P0 k : ℕ) : ℝ)⁻¹ := by
  unfold meshRho
  rw [zpow_neg, zpow_natCast]
  norm_cast

private lemma gridCoord_lt (e : ℕ) (t : ℝ) : gridCoord e t < 2 ^ e := by
  unfold gridCoord
  have hpos : 0 < 2 ^ e := by positivity
  omega

private lemma gridCoord_bounds_of_Ioo {e : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (gridCoord e t : ℝ) * (2 : ℝ) ^ (-(e : ℤ)) ≤ t ∧
      t < ((gridCoord e t : ℝ) + 1) * (2 : ℝ) ^ (-(e : ℤ)) := by
  have h2e : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hprod0 : 0 ≤ t * (2 : ℝ) ^ e := by positivity
  have hprod_lt : t * (2 : ℝ) ^ e < (2 : ℝ) ^ e := by nlinarith
  have hfl_nn : 0 ≤ ⌊t * (2 : ℝ) ^ e⌋ := Int.floor_nonneg.mpr hprod0
  have hfl_lt : ⌊t * (2 : ℝ) ^ e⌋ < (2 ^ e : ℕ) := by
    rw [Int.floor_lt]
    simpa using hprod_lt
  have hnat_lt : Int.toNat ⌊t * (2 : ℝ) ^ e⌋ < 2 ^ e := by omega
  have hgc : gridCoord e t = Int.toNat ⌊t * (2 : ℝ) ^ e⌋ := by
    unfold gridCoord; omega
  have hcast : (gridCoord e t : ℝ) = (⌊t * (2 : ℝ) ^ e⌋ : ℝ) := by
    rw [hgc]
    exact_mod_cast Int.toNat_of_nonneg hfl_nn
  have hinv : (2 : ℝ) ^ (-(e : ℤ)) = ((2 : ℝ) ^ e)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hcast, hinv]
  constructor
  · rw [mul_inv_le_iff₀ h2e]
    exact Int.floor_le (t * (2 : ℝ) ^ e)
  · rw [lt_mul_inv_iff₀ h2e]
    exact Int.lt_floor_add_one (t * (2 : ℝ) ^ e)

private lemma gridCoord_div_pow_of_Ioo {e₁ e₂ s : ℕ} (hs : e₁ + s = e₂)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    gridCoord e₁ t = gridCoord e₂ t / 2 ^ s := by
  have hb1 := gridCoord_bounds_of_Ioo (e := e₁) ht0 ht1
  have hb2 := gridCoord_bounds_of_Ioo (e := e₂) ht0 ht1
  have hpow : (2 : ℝ) ^ (-(e₁ : ℤ)) = (2 ^ s : ℕ) * (2 : ℝ) ^ (-(e₂ : ℤ)) := by
    rw [← hs]
    push_cast
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have h2s : (2 : ℝ) ^ (s : ℕ) * (2 : ℝ) ^ (-(s : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
    have hmul : (2 : ℝ) ^ (-(e₁ : ℤ)) * ((2 : ℝ) ^ (s : ℕ) * (2 : ℝ) ^ (-(s : ℤ))) =
        (2 : ℝ) ^ (-(e₁ : ℤ)) := by rw [h2s, mul_one]
    linarith
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(e₂ : ℤ)) := by positivity
  have hle1 : ((gridCoord e₁ t * 2 ^ s : ℕ) : ℝ) < (gridCoord e₂ t : ℝ) + 1 := by
    have h1 : (gridCoord e₁ t : ℝ) * ((2 ^ s : ℕ) * (2 : ℝ) ^ (-(e₂ : ℤ))) <
        ((gridCoord e₂ t : ℝ) + 1) * (2 : ℝ) ^ (-(e₂ : ℤ)) := by
      rw [← hpow]; exact lt_of_le_of_lt hb1.1 hb2.2
    have h1' : ((gridCoord e₁ t * 2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ (-(e₂ : ℤ)) <
        ((gridCoord e₂ t : ℝ) + 1) * (2 : ℝ) ^ (-(e₂ : ℤ)) := by
      push_cast; simpa [mul_assoc] using h1
    exact lt_of_mul_lt_mul_right h1' hpos2.le
  have hle2 : (gridCoord e₂ t : ℝ) < (((gridCoord e₁ t + 1) * 2 ^ s : ℕ) : ℝ) := by
    have h2 : (gridCoord e₂ t : ℝ) * (2 : ℝ) ^ (-(e₂ : ℤ)) <
        ((gridCoord e₁ t : ℝ) + 1) * ((2 ^ s : ℕ) * (2 : ℝ) ^ (-(e₂ : ℤ))) := by
      rw [← hpow]; exact lt_of_le_of_lt hb2.1 hb1.2
    have h2' : (gridCoord e₂ t : ℝ) * (2 : ℝ) ^ (-(e₂ : ℤ)) <
        (((gridCoord e₁ t + 1) * 2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ (-(e₂ : ℤ)) := by
      push_cast; simpa [mul_assoc] using h2
    exact lt_of_mul_lt_mul_right h2' hpos2.le
  have hnat1 : gridCoord e₁ t * 2 ^ s ≤ gridCoord e₂ t := by
    have : gridCoord e₁ t * 2 ^ s < gridCoord e₂ t + 1 := by exact_mod_cast hle1
    omega
  have hnat2 : gridCoord e₂ t < (gridCoord e₁ t + 1) * 2 ^ s := by
    exact_mod_cast hle2
  have h2s_pos : 0 < 2 ^ s := by positivity
  have hdm := Nat.div_add_mod (gridCoord e₂ t) (2 ^ s)
  have hml := Nat.mod_lt (gridCoord e₂ t) h2s_pos
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hge : gridCoord e₁ t + 1 ≤ gridCoord e₂ t / 2 ^ s := by omega
    have : (gridCoord e₁ t + 1) * 2 ^ s ≤ 2 ^ s * (gridCoord e₂ t / 2 ^ s) := by
      rw [mul_comm (2 ^ s)]; exact Nat.mul_le_mul_right _ hge
    omega
  · have hge : gridCoord e₂ t / 2 ^ s + 1 ≤ gridCoord e₁ t := by omega
    have : (gridCoord e₂ t / 2 ^ s + 1) * 2 ^ s ≤ gridCoord e₁ t * 2 ^ s :=
      Nat.mul_le_mul_right _ hge
    have : 2 ^ s * (gridCoord e₂ t / 2 ^ s) + 2 ^ s = (gridCoord e₂ t / 2 ^ s + 1) * 2 ^ s := by
      ring
    omega

private lemma measurable_gridCoord (e : ℕ) : Measurable (gridCoord e) := by
  unfold gridCoord
  have h1 : Measurable (fun t : ℝ => ⌊t * (2 : ℝ) ^ e⌋) :=
    Int.measurable_floor.comp (measurable_id.mul_const ((2 : ℝ) ^ e))
  have h2 : Measurable (fun t : ℝ => Int.toNat ⌊t * (2 : ℝ) ^ e⌋) :=
    (measurable_of_countable Int.toNat).comp h1
  exact (measurable_of_countable (fun n : ℕ => min n (2 ^ e - 1))).comp h2

private lemma measurable_homothety_inv {d : ℕ} (T : Homothety d) :
    Measurable T.inv := by
  rw [measurable_pi_iff]
  intro i
  have hi : Measurable (fun x : Euc d => x i) := measurable_pi_apply i
  exact (hi.sub measurable_const).div_const T.L

private lemma measurable_parentIdx (d : ℕ) [NeZero d] (p : ℝ) (m P0 k : ℕ) :
    Measurable (parentIdx d p m P0 k) := by
  by_cases hd : d = 1
  · subst hd
    have hEq : parentIdx 1 p m P0 k =
        (fun n : ℕ =>
          if hn : n < numParents 1 p m P0 k then (⟨n, hn⟩ : Fin (numParents 1 p m P0 k))
          else ⟨0, by unfold numParents; positivity⟩) ∘
        (fun x : Euc 1 => gridCoord (rhoExp p m P0 (k - 1)) (x 0)) := by
      funext x
      unfold parentIdx
      have hlt : gridCoord (rhoExp p m P0 (k - 1)) (x 0) < numParents 1 p m P0 k := by
        have h := gridCoord_lt (rhoExp p m P0 (k - 1)) (x 0)
        simpa [numParents] using h
      simp [hlt]
    rw [hEq]
    exact (measurable_of_countable _).comp ((measurable_gridCoord _).comp (measurable_pi_apply 0))
  · have hEq : parentIdx d p m P0 k =
        (fun ab : ℕ × ℕ =>
          (⟨(ab.1 * 2 ^ rhoExp p m P0 (k - 1) + ab.2) % numParents d p m P0 k,
            Nat.mod_lt _ (by unfold numParents; positivity)⟩ : Fin (numParents d p m P0 k))) ∘
        (fun x : Euc d =>
          (gridCoord (rhoExp p m P0 (k - 1)) (x 0),
           if h1 : 1 < d then gridCoord (rhoExp p m P0 (k - 1)) (x ⟨1, h1⟩) else 0)) := by
      funext x; unfold parentIdx; simp [hd]
    rw [hEq]
    have h0 : Measurable (fun x : Euc d => gridCoord (rhoExp p m P0 (k - 1)) (x 0)) :=
      (measurable_gridCoord _).comp (measurable_pi_apply 0)
    have h1 : Measurable (fun x : Euc d =>
        if h1 : 1 < d then gridCoord (rhoExp p m P0 (k - 1)) (x ⟨1, h1⟩) else 0) := by
      by_cases h1' : 1 < d
      · simp only [h1', ↓reduceDIte]
        exact (measurable_gridCoord _).comp (measurable_pi_apply (⟨1, h1'⟩ : Fin d))
      · simp only [h1', ↓reduceDIte]
        exact measurable_const
    exact (measurable_of_countable _).comp (h0.prodMk h1)

private lemma measurable_localWordAndPos (d : ℕ) [NeZero d] (p : ℝ) (m P0 k : ℕ) :
    Measurable (localWordAndPos d p m P0 k) := by
  have hc0 : Measurable (fun x : Euc d =>
      gridCoord (rhoExp p m P0 k) (x 0) % 2 ^ subdivExp p m P0 k) :=
    (measurable_of_countable (fun n : ℕ => n % 2 ^ subdivExp p m P0 k)).comp
      ((measurable_gridCoord _).comp (measurable_pi_apply 0))
  by_cases hd : d = 1
  · have hEq : localWordAndPos d p m P0 k =
        (fun c0 : ℕ =>
          ((⟨(c0 / 4) % wordsPerParent d p m P0 k,
              Nat.mod_lt _ (by unfold wordsPerParent; positivity)⟩ :
              Fin (wordsPerParent d p m P0 k)),
           (⟨c0 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4))) ∘
        (fun x : Euc d => gridCoord (rhoExp p m P0 k) (x 0) % 2 ^ subdivExp p m P0 k) := by
      funext x; unfold localWordAndPos; simp [hd]
    rw [hEq]
    exact (measurable_of_countable _).comp hc0
  · have hc1 : Measurable (fun x : Euc d =>
        if h1 : 1 < d then gridCoord (rhoExp p m P0 k) (x ⟨1, h1⟩) % 2 ^ subdivExp p m P0 k else 0) := by
      by_cases h1' : 1 < d
      · simp only [h1', ↓reduceDIte]
        exact (measurable_of_countable (fun n : ℕ => n % 2 ^ subdivExp p m P0 k)).comp
          ((measurable_gridCoord _).comp (measurable_pi_apply (⟨1, h1'⟩ : Fin d)))
      · simp only [h1', ↓reduceDIte]
        exact measurable_const
    have hEq : localWordAndPos d p m P0 k =
        (fun ab : ℕ × ℕ =>
          let w0 := ab.1 / 2
          let w1 := ab.2 / 2
          let half := 2 ^ (subdivExp p m P0 k - 1)
          ((⟨(w0 * half + w1) % wordsPerParent d p m P0 k,
              Nat.mod_lt _ (by unfold wordsPerParent; positivity)⟩ :
              Fin (wordsPerParent d p m P0 k)),
           (⟨2 * (ab.1 % 2) + (ab.2 % 2), by omega⟩ : Fin 4))) ∘
        (fun x : Euc d =>
          (gridCoord (rhoExp p m P0 k) (x 0) % 2 ^ subdivExp p m P0 k,
           if h1 : 1 < d then gridCoord (rhoExp p m P0 k) (x ⟨1, h1⟩) % 2 ^ subdivExp p m P0 k else 0)) := by
      funext x; unfold localWordAndPos; simp [hd]
    rw [hEq]
    exact (measurable_of_countable _).comp (hc0.prodMk hc1)

private lemma measurable_bitAt (d : ℕ) [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) (k : Fin m) :
    Measurable (bitAt d p m P0 ω k) := by
  have hEq : bitAt d p m P0 ω k =
      (fun pw : Fin (numParents d p m P0 (k.1 + 1)) ×
          (Fin (wordsPerParent d p m P0 (k.1 + 1)) × Fin 4) =>
        (oddWordOfFin8 ⟨(ω k pw.1 pw.2.1).val % 8, Nat.mod_lt _ (by decide)⟩).1 pw.2.2) ∘
      (fun x : Euc d => (parentIdx d p m P0 (k.1 + 1) x, localWordAndPos d p m P0 (k.1 + 1) x)) := by
    funext x; rfl
  rw [hEq]
  exact (measurable_of_countable _).comp
    ((measurable_parentIdx d p m P0 (k.1 + 1)).prodMk (measurable_localWordAndPos d p m P0 (k.1 + 1)))

private lemma measurableSet_axisBox {d : ℕ} (a b : Euc d) :
    MeasurableSet (axisBox a b) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

private lemma measurableSet_unitCube (d : ℕ) :
    MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

private lemma volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  unfold unitCube
  change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ)))
      (Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1)) = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Ioo]

private lemma measurableSet_bandSet (d : ℕ) [NeZero d] (p : ℝ) (m a : ℕ) :
    MeasurableSet (bandSet d p m a) := by
  unfold bandSet bandInterval
  have hI : MeasurableSet (if a < m then Set.Ioo (bandPt p (a + 1)) (bandPt p a)
      else Set.Ioo (0 : ℝ) (bandPt p m)) := by
    split_ifs <;> exact measurableSet_Ioo
  exact (measurableSet_unitCube d).inter (hI.preimage (measurable_pi_apply 0))

private lemma measurable_bandFind (d : ℕ) [NeZero d] (p : ℝ) (m : ℕ) :
    Measurable (fun x : Euc d => if h : ∃ a ≤ m, x ∈ bandSet d p m a then Nat.find h else m + 1) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) (fun k _ => ?_)
  by_cases hkm : k ≤ m
  · have hEq : (fun x : Euc d => if h : ∃ a ≤ m, x ∈ bandSet d p m a then Nat.find h else m + 1) ⁻¹' {k} =
        bandSet d p m k \ ⋃ (b : Fin k), bandSet d p m b.1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_iUnion, not_exists]
      constructor
      · intro hx
        split_ifs at hx with h
        · have hspec := Nat.find_spec h
          rw [hx] at hspec
          refine ⟨hspec.2, fun b => ?_⟩
          have hmin := Nat.find_min h (show b.1 < Nat.find h by omega)
          intro hb
          exact hmin ⟨by omega, hb⟩
        · omega
      · rintro ⟨hkx, hno⟩
        have h : ∃ a ≤ m, x ∈ bandSet d p m a := ⟨k, hkm, hkx⟩
        simp only [h, ↓reduceDIte]
        exact (Nat.find_eq_iff h).mpr ⟨⟨hkm, hkx⟩, fun b hbk ⟨_, hb⟩ => hno ⟨b, hbk⟩ hb⟩
    rw [hEq]
    exact (measurableSet_bandSet d p m k).diff
      (MeasurableSet.iUnion (fun b : Fin k => measurableSet_bandSet d p m b.1))
  · by_cases hkeq : k = m + 1
    · subst hkeq
      have hEq : (fun x : Euc d => if h : ∃ a ≤ m, x ∈ bandSet d p m a then Nat.find h else m + 1) ⁻¹' {m + 1} =
          (⋃ (a : Fin (m + 1)), bandSet d p m a.1)ᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        constructor
        · intro hx
          split_ifs at hx with h
          · have hle := (Nat.find_spec h).1; omega
          · intro a ha; exact h ⟨a.1, by omega, ha⟩
        · intro hno
          have h : ¬ ∃ a ≤ m, x ∈ bandSet d p m a := by
            rintro ⟨a, ham, ha⟩; exact hno ⟨a, by omega⟩ ha
          simp only [h, ↓reduceDIte]
      rw [hEq]
      exact (MeasurableSet.iUnion (fun a : Fin (m + 1) => measurableSet_bandSet d p m a.1)).compl
    · have hEq : (fun x : Euc d => if h : ∃ a ≤ m, x ∈ bandSet d p m a then Nat.find h else m + 1) ⁻¹' {k} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        split_ifs with h
        · have := (Nat.find_spec h).1; omega
        · omega
      rw [hEq]
      exact MeasurableSet.empty

private lemma measurable_profileW (d : ℕ) [NeZero d] (p : ℝ) (m : ℕ) :
    Measurable (profileW d p m) := by
  have hEq : profileW d p m =
      (fun k : ℕ => if k ≤ m then (2 : ℝ) ^ k else 0) ∘
      (fun x : Euc d => if h : ∃ a ≤ m, x ∈ bandSet d p m a then Nat.find h else m + 1) := by
    funext x
    unfold profileW
    simp only [Function.comp_apply]
    split_ifs with h h1 h2
    · rfl
    · exfalso; exact h1 (Nat.find_spec h).1
    · exfalso; omega
    · rfl
  rw [hEq]
  exact (measurable_of_countable _).comp (measurable_bandFind d p m)

private lemma measurable_densityF (d : ℕ) [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) (s : ℕ) :
    Measurable (densityF d p m P0 ω s) := by
  induction s with
  | zero => exact measurable_profileW d p m
  | succ s ih =>
    by_cases hs : s < m
    · set bf : Euc d → ℕ :=
        fun x => if h : ∃ a ≤ m, x ∈ bandSet d p m a then Nat.find h else m + 1
      have hbf : Measurable bf := measurable_bandFind d p m
      have hEq : densityF d p m P0 ω (s + 1) = fun x =>
          if bf x ≤ m then
            if s + 1 ≤ bf x then densityF d p m P0 ω s x
            else if bitAt d p m P0 ω ⟨s, hs⟩ x = true then 2 * densityF d p m P0 ω s x
            else 0
          else 0 := by
        funext x
        conv_lhs => unfold densityF
        simp only [hs, ↓reduceDIte, bf]
        by_cases h : ∃ a ≤ m, x ∈ bandSet d p m a
        · simp only [h, ↓reduceDIte, (Nat.find_spec h).1, ↓reduceIte]
        · simp only [h, ↓reduceDIte, show ¬ m + 1 ≤ m by omega, ↓reduceIte]
      rw [hEq]
      have hS1 : MeasurableSet {x : Euc d | bf x ≤ m} :=
        (MeasurableSet.of_discrete (s := {k : ℕ | k ≤ m})).preimage hbf
      have hS2 : MeasurableSet {x : Euc d | s + 1 ≤ bf x} :=
        (MeasurableSet.of_discrete (s := {k : ℕ | s + 1 ≤ k})).preimage hbf
      have hS3 : MeasurableSet {x : Euc d | bitAt d p m P0 ω ⟨s, hs⟩ x = true} :=
        measurableSet_eq_fun (measurable_bitAt d p m P0 ω ⟨s, hs⟩) measurable_const
      exact Measurable.ite hS1
        (Measurable.ite hS2 ih (Measurable.ite hS3 (measurable_const.mul ih) measurable_const))
        measurable_const
    · have hEq : densityF d p m P0 ω (s + 1) = densityF d p m P0 ω s := by
        funext x; conv_lhs => unfold densityF
        simp only [hs, ↓reduceDIte]
      rw [hEq]
      exact ih

private lemma densityF_nonneg (d : ℕ) [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) (s : ℕ) (x : Euc d) :
    0 ≤ densityF d p m P0 ω s x := by
  induction s with
  | zero =>
    unfold densityF profileW
    split_ifs <;> positivity
  | succ s ih =>
    unfold densityF
    split_ifs <;> linarith

private lemma densityF_le_pow_max (d : ℕ) [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) (s : ℕ) (x : Euc d) :
    densityF d p m P0 ω s x ≤
      if h : ∃ a ≤ m, x ∈ bandSet d p m a then (2 : ℝ) ^ (max (Nat.find h) s) else 0 := by
  induction s with
  | zero =>
    unfold densityF profileW
    split_ifs <;> simp
  | succ s ih =>
    unfold densityF
    by_cases hs : s < m
    · simp only [hs, ↓reduceDIte]
      by_cases h : ∃ a ≤ m, x ∈ bandSet d p m a
      · simp only [h, ↓reduceDIte] at ih ⊢
        by_cases hle : s + 1 ≤ Nat.find h
        · simp only [hle, ↓reduceIte]
          have h1 : max (Nat.find h) s = Nat.find h := Nat.max_eq_left (by omega)
          have h2 : max (Nat.find h) (s + 1) = Nat.find h := Nat.max_eq_left hle
          rw [h1] at ih; rw [h2]; exact ih
        · simp only [hle, ↓reduceIte]
          have h1 : max (Nat.find h) s = s := Nat.max_eq_right (by omega)
          have h2 : max (Nat.find h) (s + 1) = s + 1 := Nat.max_eq_right (by omega)
          rw [h1] at ih; rw [h2]
          split_ifs
          · rw [pow_succ']; linarith
          · positivity
      · simp only [h, ↓reduceDIte]; exact le_rfl
    · simp only [hs, ↓reduceDIte]
      refine le_trans ih ?_
      split_ifs
      · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (max_le_max_left _ (Nat.le_succ s))
      · exact le_rfl

private lemma densityF_le_pow (d : ℕ) [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) {s : ℕ} (hs : s ≤ m) (x : Euc d) :
    densityF d p m P0 ω s x ≤ (2 : ℝ) ^ m := by
  refine le_trans (densityF_le_pow_max d p m P0 ω s x) ?_
  split_ifs with h
  · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (max_le (Nat.find_spec h).1 hs)
  · positivity

private lemma measurable_stepFactorAt {d : ℕ} [NeZero d] (p : ℝ) (m k P0 : ℕ)
    (T : Homothety d) (active : Bool) (baseVal : Euc d → ℝ)
    (hbase : Measurable baseVal)
    (π : (pid : Fin (numParents d p m P0 k)) → Equiv.Perm (Fin (wordsPerParent d p m P0 k))) :
    Measurable (stepFactorAt p m k P0 T active baseVal π) := by
  unfold stepFactorAt
  by_cases hact : active = true
  · simp only [hact, ↓reduceIte]
    have hpred : Measurable (fun x : Euc d =>
        (oddWordOfFin8 ⟨(π (parentIdx d p m P0 k (T.inv x))
          (localWordAndPos d p m P0 k (T.inv x)).1).val % 8,
          Nat.mod_lt _ (by decide)⟩).1
          (localWordAndPos d p m P0 k (T.inv x)).2) := by
      have hpair : Measurable (fun x : Euc d =>
          (parentIdx d p m P0 k (T.inv x), localWordAndPos d p m P0 k (T.inv x))) :=
        ((measurable_parentIdx d p m P0 k).comp (measurable_homothety_inv T)).prodMk
          ((measurable_localWordAndPos d p m P0 k).comp (measurable_homothety_inv T))
      exact (measurable_of_countable (fun pw : Fin (numParents d p m P0 k) ×
          (Fin (wordsPerParent d p m P0 k) × Fin 4) =>
        (oddWordOfFin8 ⟨(π pw.1 pw.2.1).val % 8, Nat.mod_lt _ (by decide)⟩).1 pw.2.2)).comp hpair
    exact Measurable.ite (measurableSet_eq_fun hpred measurable_const)
      (measurable_const.mul hbase) measurable_const
  · simp only [hact]
    exact hbase

/-! ### Section 2: Lemma 5.1 (Separated Conditional Mean) -/

/-- Two points in `Q = (0,1)^d` sharing the same depth-`k` four-cell word agree within `4 ρ_k`
in every coordinate. -/
private lemma same_word_coord_dist_le
    {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ} {m k P0 : ℕ}
    (hk1 : 1 ≤ k) (hP0 : 2 ≤ P0)
    {u v : Euc d} (hu : u ∈ unitCube d) (hv : v ∈ unitCube d)
    (hpid : parentIdx d p m P0 k u = parentIdx d p m P0 k v)
    (hwid : (localWordAndPos d p m P0 k u).1 = (localWordAndPos d p m P0 k v).1) :
    ∀ j : Fin d, |u j - v j| ≤ 4 * meshRho p m P0 k := by
  set ek := rhoExp p m P0 k
  set ep := rhoExp p m P0 (k - 1)
  set s := subdivExp p m P0 k
  have hs_ge : 16 ≤ s := subdivExp_ge_sixteen hk1 hP0
  have hep_le : ep ≤ ek := rhoExp_mono (Nat.sub_le k 1)
  have hs_eq : ep + s = ek := by
    have : s = ek - ep := rfl
    omega
  have hu_gc : ∀ j : Fin d, gridCoord ep (u j) = gridCoord ek (u j) / 2 ^ s := by
    intro j
    have hj := hu j (Set.mem_univ j)
    exact gridCoord_div_pow_of_Ioo hs_eq hj.1 hj.2
  have hv_gc : ∀ j : Fin d, gridCoord ep (v j) = gridCoord ek (v j) / 2 ^ s := by
    intro j
    have hj := hv j (Set.mem_univ j)
    exact gridCoord_div_pow_of_Ioo hs_eq hj.1 hj.2
  have hcoord_of_div : ∀ (j : Fin d) (q : ℕ), q ≤ 4 → 0 < q →
      gridCoord ek (u j) / q = gridCoord ek (v j) / q →
      |u j - v j| ≤ 4 * meshRho p m P0 k := by
    intro j q hq4 hq0 hdiv
    have hbu := gridCoord_bounds_of_Ioo (e := ek) (hu j (Set.mem_univ j)).1 (hu j (Set.mem_univ j)).2
    have hbv := gridCoord_bounds_of_Ioo (e := ek) (hv j (Set.mem_univ j)).1 (hv j (Set.mem_univ j)).2
    have hdu := Nat.div_add_mod (gridCoord ek (u j)) q
    have hdv := Nat.div_add_mod (gridCoord ek (v j)) q
    have hmu := Nat.mod_lt (gridCoord ek (u j)) hq0
    have hmv := Nat.mod_lt (gridCoord ek (v j)) hq0
    have hq_eq : q * (gridCoord ek (u j) / q) = q * (gridCoord ek (v j) / q) := by rw [hdiv]
    have hdiff_nat1 : gridCoord ek (u j) + 1 ≤ gridCoord ek (v j) + 4 := by omega
    have hdiff_nat2 : gridCoord ek (v j) + 1 ≤ gridCoord ek (u j) + 4 := by omega
    have hdiff_r1 : (gridCoord ek (u j) : ℝ) + 1 ≤ (gridCoord ek (v j) : ℝ) + 4 := by
      exact_mod_cast hdiff_nat1
    have hdiff_r2 : (gridCoord ek (v j) : ℝ) + 1 ≤ (gridCoord ek (u j) : ℝ) + 4 := by
      exact_mod_cast hdiff_nat2
    have hρ_pos : 0 < (2 : ℝ) ^ (-(ek : ℤ)) := by positivity
    rw [abs_le]
    change -(4 * (2 : ℝ) ^ (-(ek : ℤ))) ≤ u j - v j ∧ u j - v j ≤ 4 * (2 : ℝ) ^ (-(ek : ℤ))
    constructor <;> nlinarith
  rcases hd with rfl | rfl
  · intro j
    fin_cases j
    have hpid_val := congrArg Fin.val hpid
    have hwid_val := congrArg Fin.val hwid
    simp only [parentIdx, localWordAndPos, ↓reduceDIte, ↓reduceIte] at hpid_val hwid_val
    have hwp : wordsPerParent 1 p m P0 k = 2 ^ (s - 2) := by
      unfold wordsPerParent; simp [s]
    have hpow_s : 2 ^ s = 4 * 2 ^ (s - 2) := by
      have h1 : s = (s - 2) + 2 := by omega
      calc 2 ^ s = 2 ^ ((s - 2) + 2) := by rw [← h1]
        _ = 2 ^ (s - 2) * 2 ^ 2 := pow_add 2 (s - 2) 2
        _ = 4 * 2 ^ (s - 2) := by ring
    have hc0u : gridCoord ek (u 0) % 2 ^ s / 4 < wordsPerParent 1 p m P0 k := by
      rw [hwp]
      have hlt : gridCoord ek (u 0) % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
      omega
    have hc0v : gridCoord ek (v 0) % 2 ^ s / 4 < wordsPerParent 1 p m P0 k := by
      rw [hwp]
      have hlt : gridCoord ek (v 0) % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
      omega
    rw [Nat.mod_eq_of_lt hc0u, Nat.mod_eq_of_lt hc0v] at hwid_val
    have hdiv_s : gridCoord ek (u 0) / 2 ^ s = gridCoord ek (v 0) / 2 ^ s := by
      rw [← hu_gc 0, ← hv_gc 0]; exact hpid_val
    have hdiv4 : gridCoord ek (u 0) / 4 = gridCoord ek (v 0) / 4 := by
      have h1 := Nat.div_add_mod (gridCoord ek (u 0)) (2 ^ s)
      have h2 := Nat.div_add_mod (gridCoord ek (v 0)) (2 ^ s)
      have h3 := Nat.div_add_mod (gridCoord ek (u 0) % 2 ^ s) 4
      have h4 := Nat.div_add_mod (gridCoord ek (v 0) % 2 ^ s) 4
      have hm3 := Nat.mod_lt (gridCoord ek (u 0) % 2 ^ s) (by decide : 0 < 4)
      have hm4 := Nat.mod_lt (gridCoord ek (v 0) % 2 ^ s) (by decide : 0 < 4)
      set q_u := 2 ^ (s - 2) * (gridCoord ek (u 0) / 2 ^ s) + gridCoord ek (u 0) % 2 ^ s / 4
      set q_v := 2 ^ (s - 2) * (gridCoord ek (v 0) / 2 ^ s) + gridCoord ek (v 0) % 2 ^ s / 4
      have hq_eq : q_u = q_v := by dsimp [q_u, q_v]; rw [hdiv_s, hwid_val]
      have hu_eq : gridCoord ek (u 0) = 4 * q_u + (gridCoord ek (u 0) % 2 ^ s) % 4 := by
        dsimp [q_u]
        have hm1 : 2 ^ s * (gridCoord ek (u 0) / 2 ^ s) =
            4 * (2 ^ (s - 2) * (gridCoord ek (u 0) / 2 ^ s)) := by rw [hpow_s]; ring
        linarith
      have hv_eq : gridCoord ek (v 0) = 4 * q_v + (gridCoord ek (v 0) % 2 ^ s) % 4 := by
        dsimp [q_v]
        have hm2 : 2 ^ s * (gridCoord ek (v 0) / 2 ^ s) =
            4 * (2 ^ (s - 2) * (gridCoord ek (v 0) / 2 ^ s)) := by rw [hpow_s]; ring
        linarith
      rw [hu_eq, hv_eq, hq_eq]
      omega
    exact hcoord_of_div 0 4 le_rfl (by decide) hdiv4
  · have hpid_val := congrArg Fin.val hpid
    have hwid_val := congrArg Fin.val hwid
    simp only [parentIdx, localWordAndPos, show ¬ (2 : ℕ) = 1 by decide,
      show (1 : ℕ) < 2 by decide, ↓reduceDIte, ↓reduceIte] at hpid_val hwid_val
    change (gridCoord ep (u 0) * 2 ^ ep + gridCoord ep (u 1)) % numParents 2 p m P0 k =
      (gridCoord ep (v 0) * 2 ^ ep + gridCoord ep (v 1)) % numParents 2 p m P0 k at hpid_val
    change (gridCoord ek (u 0) % 2 ^ s / 2 * 2 ^ (s - 1) + gridCoord ek (u 1) % 2 ^ s / 2) %
        wordsPerParent 2 p m P0 k =
      (gridCoord ek (v 0) % 2 ^ s / 2 * 2 ^ (s - 1) + gridCoord ek (v 1) % 2 ^ s / 2) %
        wordsPerParent 2 p m P0 k at hwid_val
    have hnp : numParents 2 p m P0 k = 2 ^ ep * 2 ^ ep := by
      unfold numParents; simp [ep, sq]
    have hlu_pid : gridCoord ep (u 0) * 2 ^ ep + gridCoord ep (u 1) < numParents 2 p m P0 k := by
      rw [hnp]
      have h0 := gridCoord_lt ep (u 0)
      have h1 := gridCoord_lt ep (u 1)
      nlinarith
    have hlv_pid : gridCoord ep (v 0) * 2 ^ ep + gridCoord ep (v 1) < numParents 2 p m P0 k := by
      rw [hnp]
      have h0 := gridCoord_lt ep (v 0)
      have h1 := gridCoord_lt ep (v 1)
      nlinarith
    rw [Nat.mod_eq_of_lt hlu_pid, Nat.mod_eq_of_lt hlv_pid] at hpid_val
    have hgep0 : gridCoord ep (u 0) = gridCoord ep (v 0) := by
      have h1u := gridCoord_lt ep (u 1)
      have h1v := gridCoord_lt ep (v 1)
      nlinarith
    have hgep1 : gridCoord ep (u 1) = gridCoord ep (v 1) := by
      rw [hgep0] at hpid_val; omega
    have hwp : wordsPerParent 2 p m P0 k = 2 ^ (s - 1) * 2 ^ (s - 1) := by
      unfold wordsPerParent
      rw [← pow_add]
      congr 1; change 2 * s - 2 = (s - 1) + (s - 1); omega
    have hpow_s : 2 ^ s = 2 * 2 ^ (s - 1) := by
      have h1 : s = (s - 1) + 1 := by omega
      calc 2 ^ s = 2 ^ ((s - 1) + 1) := by rw [← h1]
        _ = 2 ^ (s - 1) * 2 ^ 1 := pow_add 2 (s - 1) 1
        _ = 2 * 2 ^ (s - 1) := by ring
    have hw_lt : ∀ (w : Euc 2) (j : Fin 2),
        gridCoord ek (w j) % 2 ^ s / 2 < 2 ^ (s - 1) := by
      intro w j
      have hlt : gridCoord ek (w j) % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
      omega
    have hlu_wid : gridCoord ek (u 0) % 2 ^ s / 2 * 2 ^ (s - 1) +
        gridCoord ek (u 1) % 2 ^ s / 2 < wordsPerParent 2 p m P0 k := by
      rw [hwp]
      have h0 : gridCoord ek (u 0) % 2 ^ s / 2 + 1 ≤ 2 ^ (s - 1) := hw_lt u 0
      have h1 := hw_lt u 1
      have hmul := Nat.mul_le_mul_right (2 ^ (s - 1)) h0
      linarith
    have hlv_wid : gridCoord ek (v 0) % 2 ^ s / 2 * 2 ^ (s - 1) +
        gridCoord ek (v 1) % 2 ^ s / 2 < wordsPerParent 2 p m P0 k := by
      rw [hwp]
      have h0 : gridCoord ek (v 0) % 2 ^ s / 2 + 1 ≤ 2 ^ (s - 1) := hw_lt v 0
      have h1 := hw_lt v 1
      have hmul := Nat.mul_le_mul_right (2 ^ (s - 1)) h0
      linarith
    rw [Nat.mod_eq_of_lt hlu_wid, Nat.mod_eq_of_lt hlv_wid] at hwid_val
    have hw0_eq : gridCoord ek (u 0) % 2 ^ s / 2 = gridCoord ek (v 0) % 2 ^ s / 2 := by
      have h1u := hw_lt u 1
      have h1v := hw_lt v 1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : gridCoord ek (u 0) % 2 ^ s / 2 + 1 ≤ gridCoord ek (v 0) % 2 ^ s / 2 := hlt
        have hmul := Nat.mul_le_mul_right (2 ^ (s - 1)) hle
        rw [Nat.add_mul, one_mul] at hmul
        omega
      · have hle : gridCoord ek (v 0) % 2 ^ s / 2 + 1 ≤ gridCoord ek (u 0) % 2 ^ s / 2 := hgt
        have hmul := Nat.mul_le_mul_right (2 ^ (s - 1)) hle
        rw [Nat.add_mul, one_mul] at hmul
        omega
    have hw1_eq : gridCoord ek (u 1) % 2 ^ s / 2 = gridCoord ek (v 1) % 2 ^ s / 2 := by
      rw [hw0_eq] at hwid_val; omega
    have hdiv2 : ∀ j : Fin 2, gridCoord ek (u j) / 2 = gridCoord ek (v j) / 2 := by
      intro j
      have hdiv_s : gridCoord ek (u j) / 2 ^ s = gridCoord ek (v j) / 2 ^ s := by
        rw [← hu_gc j, ← hv_gc j]
        fin_cases j
        · exact hgep0
        · exact hgep1
      have hwj : gridCoord ek (u j) % 2 ^ s / 2 = gridCoord ek (v j) % 2 ^ s / 2 := by
        fin_cases j
        · exact hw0_eq
        · exact hw1_eq
      have h1 := Nat.div_add_mod (gridCoord ek (u j)) (2 ^ s)
      have h2 := Nat.div_add_mod (gridCoord ek (v j)) (2 ^ s)
      have h3 := Nat.div_add_mod (gridCoord ek (u j) % 2 ^ s) 2
      have h4 := Nat.div_add_mod (gridCoord ek (v j) % 2 ^ s) 2
      have hm3 := Nat.mod_lt (gridCoord ek (u j) % 2 ^ s) (by decide : 0 < 2)
      have hm4 := Nat.mod_lt (gridCoord ek (v j) % 2 ^ s) (by decide : 0 < 2)
      set q_u := 2 ^ (s - 1) * (gridCoord ek (u j) / 2 ^ s) + gridCoord ek (u j) % 2 ^ s / 2
      set q_v := 2 ^ (s - 1) * (gridCoord ek (v j) / 2 ^ s) + gridCoord ek (v j) % 2 ^ s / 2
      have hq_eq : q_u = q_v := by dsimp [q_u, q_v]; rw [hdiv_s, hwj]
      have hu_eq : gridCoord ek (u j) = 2 * q_u + (gridCoord ek (u j) % 2 ^ s) % 2 := by
        dsimp [q_u]
        have hm1 : 2 ^ s * (gridCoord ek (u j) / 2 ^ s) =
            2 * (2 ^ (s - 1) * (gridCoord ek (u j) / 2 ^ s)) := by rw [hpow_s]; ring
        linarith
      have hv_eq : gridCoord ek (v j) = 2 * q_v + (gridCoord ek (v j) % 2 ^ s) % 2 := by
        dsimp [q_v]
        have hm2 : 2 ^ s * (gridCoord ek (v j) / 2 ^ s) =
            2 * (2 ^ (s - 1) * (gridCoord ek (v j) / 2 ^ s)) := by rw [hpow_s]; ring
        linarith
      rw [hu_eq, hv_eq, hq_eq]
      omega
    intro j
    exact hcoord_of_div j 2 (by decide) (by decide) (hdiv2 j)

/-- Two copies in blocks of the same template and color whose enclosing cubes intersect and whose
scales satisfy `L₂ ≤ L₁ < 2 L₂` must lie in the exact same block. -/
private lemma same_block_of_color_and_scale
    {d : ℕ} {T₁ T₂ : IndexedCopy d} {B₁ B₂ : Block d}
    (h1 : InBlock T₁ B₁) (h2 : InBlock T₂ B₂)
    (hm : T₁.m = T₂.m) (hcol : B₁.color = B₂.color)
    {x : Euc d} (hx1 : x ∈ T₁.T.enclosingCube) (hx2 : x ∈ T₂.T.enclosingCube)
    (hle : T₂.T.L ≤ T₁.T.L) (hlt : T₁.T.L < 2 * T₂.T.L) :
    B₁ = B₂ := by
  have hBm : B₁.m = B₂.m := by rw [← h1.1, ← h2.1, hm]
  have hcol_D : (B₁.D_exp : ZMod 2) = (B₂.D_exp : ZMod 2) := (Prod.mk.inj hcol).1
  have hcol_j : ∀ i : Fin d, (B₁.j i : ZMod 4) = (B₂.j i : ZMod 4) := fun i =>
    congrFun (Prod.mk.inj hcol).2 i
  have hD_dvd : (2 : ℤ) ∣ B₁.D_exp - B₂.D_exp := by
    change ((2 : ℕ) : ℤ) ∣ B₁.D_exp - B₂.D_exp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hcol_D, sub_self]
  have hD1_lt : (2 : ℝ) ^ B₁.D_exp < (2 : ℝ) ^ (B₂.D_exp + 2) := by
    have hB1 : (2 : ℝ) ^ B₁.D_exp ≤ T₁.T.L := h1.2.1
    have hB2 : T₂.T.L < 2 * (2 : ℝ) ^ B₂.D_exp := h2.2.2.1
    have hpow : (2 : ℝ) ^ (B₂.D_exp + 2) = 4 * (2 : ℝ) ^ B₂.D_exp := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
    linarith
  have hD2_lt : (2 : ℝ) ^ B₂.D_exp < (2 : ℝ) ^ (B₁.D_exp + 1) := by
    have hB2 : (2 : ℝ) ^ B₂.D_exp ≤ T₂.T.L := h2.2.1
    have hB1 : T₁.T.L < 2 * (2 : ℝ) ^ B₁.D_exp := h1.2.2.1
    have hpow : (2 : ℝ) ^ (B₁.D_exp + 1) = 2 * (2 : ℝ) ^ B₁.D_exp := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
    linarith
  have hD_le1 : B₁.D_exp < B₂.D_exp + 2 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hD1_lt
  have hD_le2 : B₂.D_exp < B₁.D_exp + 1 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hD2_lt
  have hD_eq : B₁.D_exp = B₂.D_exp := by
    rcases hD_dvd with ⟨t, ht⟩
    omega
  have hD_pos : 0 < B₁.D := by unfold Block.D; positivity
  have hD_same : B₂.D = B₁.D := by unfold Block.D; rw [hD_eq]
  rcases hx1 with ⟨u₁, hu₁, rfl⟩
  rcases hx2 with ⟨u₂, hu₂, hxeq⟩
  have hj_eq : B₁.j = B₂.j := by
    funext i
    have hci : (4 : ℤ) ∣ B₁.j i - B₂.j i := by
      change ((4 : ℕ) : ℤ) ∣ B₁.j i - B₂.j i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hcol_j i, sub_self]
    have hxi : T₂.T.b i + T₂.T.L * u₂ i = T₁.T.b i + T₁.T.L * u₁ i := congrFun hxeq i
    have hu1i : 0 < u₁ i ∧ u₁ i < 1 := hu₁ i (Set.mem_univ i)
    have hu2i : 0 < u₂ i ∧ u₂ i < 1 := hu₂ i (Set.mem_univ i)
    have hb1i := h1.2.2.2 i
    have hb2i := h2.2.2.2 i
    rw [hD_same] at hb2i
    have hL1_lt : T₁.T.L < 2 * B₁.D := h1.2.2.1
    have hL2_lt : T₂.T.L < 2 * B₁.D := by rw [← hD_same]; exact h2.2.2.1
    have hlt1 : B₁.D * (B₁.j i : ℝ) < B₁.D * ((B₂.j i : ℝ) + 3) := by
      have h1a : 0 < T₁.T.L * u₁ i := mul_pos T₁.T.hL hu1i.1
      have h2a : T₂.T.L * u₂ i < 2 * B₁.D := by nlinarith [T₂.T.hL]
      linarith
    have hlt2 : B₁.D * (B₂.j i : ℝ) < B₁.D * ((B₁.j i : ℝ) + 3) := by
      have h1a : 0 < T₂.T.L * u₂ i := mul_pos T₂.T.hL hu2i.1
      have h2a : T₁.T.L * u₁ i < 2 * B₁.D := by nlinarith [T₁.T.hL]
      linarith
    have hj1 : (B₁.j i : ℝ) < (B₂.j i : ℝ) + 3 := lt_of_mul_lt_mul_left hlt1 hD_pos.le
    have hj2 : (B₂.j i : ℝ) < (B₁.j i : ℝ) + 3 := lt_of_mul_lt_mul_left hlt2 hD_pos.le
    have hj1z : B₁.j i < B₂.j i + 3 := by exact_mod_cast hj1
    have hj2z : B₂.j i < B₁.j i + 3 := by exact_mod_cast hj2
    rcases hci with ⟨t, ht⟩
    omega
  cases B₁; cases B₂
  simp only at hBm hD_eq hj_eq
  subst hBm; subst hD_eq; subst hj_eq
  rfl

/-- Volume bound for a single separated active pair colliding on the same depth-`k` word. -/
private lemma badPair_volume_le
    {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ}
    {m k P0 deltaExp : ℕ} (hk1 : 1 ≤ k) (hP0 : 2 ≤ P0)
    (hsep_mesh : 4 * meshRho p m P0 k <
      3 * ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 (k - 1)) / 2)
    {c : ZMod 2 × (Fin d → ZMod 4)}
    {T₁ T₂ : IndexedCopy d} {B₁ B₂ : Block d}
    {aJ bJ : Euc d} {L_star : ℝ} (hL_star : 0 < L_star)
    (hJ1 : axisBox aJ bJ ⊆ T₁.T.enclosingCube)
    (hJ2 : axisBox aJ bJ ⊆ T₂.T.enclosingCube)
    (hcol1 : InBlock T₁ B₁ ∧ B₁.color = c)
    (hcol2 : InBlock T₂ B₂ ∧ B₂.color = c)
    (hm1 : T₁.m = m) (hm2 : T₂.m = m)
    (_hL1_le : T₁.T.L ≤ L_star) (hL2_le : T₂.T.L ≤ L_star)
    (hL_ord : T₂.T.L ≤ T₁.T.L)
    (hnotclose : ∀ B₀ : Block d, B₀.m = m →
      ¬ IsCloseAt p P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) B₀ k T₁ T₂) :
    let delta := (2 : ℝ) ^ (-(deltaExp : ℤ))
    let ξ := delta * meshRho p m P0 (k - 1)
    let ρ := meshRho p m P0 k
    volume {x ∈ axisBox aJ bJ |
      parentIdx d p m P0 k (T₁.T.inv x) = parentIdx d p m P0 k (T₂.T.inv x) ∧
      (localWordAndPos d p m P0 k (T₁.T.inv x)).1 = (localWordAndPos d p m P0 k (T₂.T.inv x)).1} ≤
      ENNReal.ofReal (L_star ^ d * (16 * ρ / ξ)) := by
  intro delta ξ ρ
  set Bad := {x ∈ axisBox aJ bJ |
    parentIdx d p m P0 k (T₁.T.inv x) = parentIdx d p m P0 k (T₂.T.inv x) ∧
    (localWordAndPos d p m P0 k (T₁.T.inv x)).1 = (localWordAndPos d p m P0 k (T₂.T.inv x)).1}
  have hρ_pos : 0 < ρ := meshRho_pos p m P0 k
  have hdelta_pos : 0 < delta := by dsimp [delta]; positivity
  have hdelta_le1 : delta ≤ 1 := by
    dsimp [delta]
    have hle : (-(deltaExp : ℤ)) ≤ 0 := by omega
    calc (2 : ℝ) ^ (-(deltaExp : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
      _ = 1 := by norm_num
  have hξ_pos : 0 < ξ := mul_pos hdelta_pos (meshRho_pos p m P0 (k - 1))
  have hξ_le1 : ξ ≤ 1 := by
    have h1 := meshRho_le_one p m P0 (k - 1)
    nlinarith
  by_cases hBad_empty : Bad = ∅
  · rw [hBad_empty, measure_empty]; exact bot_le
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hBad_empty
  have hx₀_1 : x₀ ∈ T₁.T.enclosingCube := hJ1 hx₀.1
  have hx₀_2 : x₀ ∈ T₂.T.enclosingCube := hJ2 hx₀.1
  set L₁ := T₁.T.L
  set L₂ := T₂.T.L
  have hL1_pos : 0 < L₁ := T₁.T.hL
  have hL2_pos : 0 < L₂ := T₂.T.hL
  set lam : ℝ := L₂ / L₁
  have hlam_pos : 0 < lam := div_pos hL2_pos hL1_pos
  have hlam_le1 : lam ≤ 1 := (div_le_one hL1_pos).mpr hL_ord
  have hinv_mem : ∀ {T : Homothety d} {x : Euc d}, x ∈ T.enclosingCube → T.inv x ∈ unitCube d := by
    intro T x hx
    rcases hx with ⟨u, hu, hux⟩
    have hEq : T.inv x = u := by
      rw [← hux]
      funext j
      simp only [Homothety.inv, Homothety.apply]
      field_simp [T.hL.ne']
      ring
    rwa [hEq]
  have hdist_all : ∀ x ∈ Bad, ∀ j : Fin d, |T₁.T.inv x j - T₂.T.inv x j| ≤ 4 * ρ := by
    intro x hx
    exact same_word_coord_dist_le hd hk1 hP0 (hinv_mem (hJ1 hx.1)) (hinv_mem (hJ2 hx.1)) hx.2.1 hx.2.2
  have hbox_bound : ξ / 2 ≤ 1 - lam → volume Bad ≤ ENNReal.ofReal (L_star ^ d * (16 * ρ / ξ)) := by
    intro hgap
    have hgap_pos : 0 < 1 - lam := by linarith
    set c0 : ℝ := ((T₂.T.b 0 - T₁.T.b 0) / L₁) / (1 - lam)
    set r0 : ℝ := 4 * ρ / (1 - lam)
    have hr0_pos : 0 < r0 := div_pos (by positivity) hgap_pos
    set box : Set (Euc d) := Set.pi Set.univ (fun j : Fin d =>
      if j = 0 then Set.Icc (T₂.T.b 0 + L₂ * (c0 - r0)) (T₂.T.b 0 + L₂ * (c0 + r0))
      else Set.Ioo (T₂.T.b j) (T₂.T.b j + L₂))
    have hBad_sub : Bad ⊆ box := by
      intro x hx j _
      have hu2 : T₂.T.inv x ∈ unitCube d := hinv_mem (hJ2 hx.1)
      have hj_u : 0 < T₂.T.inv x j ∧ T₂.T.inv x j < 1 := hu2 j (Set.mem_univ j)
      have hx_eq : x j = T₂.T.b j + L₂ * T₂.T.inv x j := by
        dsimp only [Homothety.inv, L₂]
        field_simp [T₂.T.hL.ne']
        ring
      by_cases hj0 : j = 0
      · subst hj0
        simp only [↓reduceIte]
        have hd0 := hdist_all x hx 0
        have hrel : T₁.T.inv x 0 - T₂.T.inv x 0 =
            (T₂.T.b 0 - T₁.T.b 0) / L₁ - (1 - lam) * T₂.T.inv x 0 := by
          dsimp only [Homothety.inv, lam, L₁, L₂]
          field_simp [T₁.T.hL.ne', T₂.T.hL.ne']
          ring
        rw [hrel, abs_le] at hd0
        have hu_lo : c0 - r0 ≤ T₂.T.inv x 0 := by
          dsimp [c0, r0]
          rw [← sub_div, div_le_iff₀ hgap_pos]
          linarith
        have hu_hi : T₂.T.inv x 0 ≤ c0 + r0 := by
          dsimp [c0, r0]
          rw [← add_div, le_div_iff₀ hgap_pos]
          linarith
        rw [hx_eq]
        exact ⟨by nlinarith, by nlinarith⟩
      · simp only [hj0, ↓reduceIte]
        rw [hx_eq]
        exact ⟨by nlinarith [hj_u.1], by nlinarith [hj_u.2]⟩
    have hvol_box : volume box = ENNReal.ofReal (L₂ ^ d * (8 * ρ / (1 - lam))) := by
      dsimp only [box]
      change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) _ = _
      rw [Measure.pi_pi]
      rcases hd with rfl | rfl
      · simp only [Fin.prod_univ_one, ↓reduceIte, Real.volume_Icc, pow_one]
        congr 1
        dsimp [r0]
        field_simp [hgap_pos.ne']
        ring
      · rw [Fin.prod_univ_two]
        have h1ne0 : (1 : Fin 2) ≠ 0 := fun h => by cases h
        simp only [↓reduceIte, h1ne0, Real.volume_Icc, Real.volume_Ioo]
        rw [← ENNReal.ofReal_mul (by
          have : 0 ≤ T₂.T.b 0 + L₂ * (c0 + r0) - (T₂.T.b 0 + L₂ * (c0 - r0)) := by nlinarith
          exact this)]
        congr 1
        dsimp [r0]
        field_simp [hgap_pos.ne']
        ring
    calc volume Bad ≤ volume box := measure_mono hBad_sub
      _ = ENNReal.ofReal (L₂ ^ d * (8 * ρ / (1 - lam))) := hvol_box
      _ ≤ ENNReal.ofReal (L_star ^ d * (16 * ρ / ξ)) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : L₂ ^ d ≤ L_star ^ d := pow_le_pow_left₀ hL2_pos.le hL2_le d
        have h2 : 8 * ρ / (1 - lam) ≤ 16 * ρ / ξ := by
          rw [div_le_div_iff₀ hgap_pos hξ_pos]
          nlinarith
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
  by_cases hlam_half : lam ≤ 1 / 2
  · exact hbox_bound (by linarith)
  push Not at hlam_half
  have hL1_lt : L₁ < 2 * L₂ := by
    have : 1 / 2 < L₂ / L₁ := hlam_half
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hL1_pos] at this
    linarith
  have hBeq : B₁ = B₂ :=
    same_block_of_color_and_scale hcol1.1 hcol2.1 (by rw [hm1, hm2])
      (by rw [hcol1.2, hcol2.2]) hx₀_1 hx₀_2 hL_ord hL1_lt
  subst hBeq
  have hB1m : B₁.m = m := by rw [← hcol1.1.1, hm1]
  have hnc := hnotclose B₁ hB1m
  unfold IsCloseAt at hnc
  have hnot_and : ¬ ((∀ i : Fin d, |T₁.T.b i - T₂.T.b i| / B₁.D ≤ 4 * delta * meshRho p B₁.m P0 (k - 1)) ∧
      |L₁ - L₂| / B₁.D ≤ 4 * delta * meshRho p B₁.m P0 (k - 1)) := by
    intro h
    exact hnc ⟨hcol1.1, hcol2.1, Or.inr h⟩
  rw [hB1m] at hnot_and
  have hD_pos : 0 < B₁.D := by unfold Block.D; positivity
  set s₁ : ℝ := L₁ / B₁.D
  set s₂ : ℝ := L₂ / B₁.D
  have hs1_lt2 : s₁ < 2 := by
    dsimp [s₁]; rw [div_lt_iff₀ hD_pos]; linarith [hcol1.1.2.2.1]
  have hs1_pos : 0 < s₁ := div_pos hL1_pos hD_pos
  have hs_le : s₂ ≤ s₁ := div_le_div_of_nonneg_right hL_ord hD_pos.le
  by_cases hscale_gap : ξ ≤ s₁ - s₂
  · refine hbox_bound ?_
    have h1_sub : 1 - lam = (s₁ - s₂) / s₁ := by
      dsimp [lam, s₁, s₂]; field_simp [hL1_pos.ne', hD_pos.ne']
    rw [h1_sub, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hs1_pos]
    nlinarith
  · push Not at hscale_gap
    have hL_close : |L₁ - L₂| / B₁.D ≤ 4 * delta * meshRho p m P0 (k - 1) := by
      have habs : |L₁ - L₂| / B₁.D = s₁ - s₂ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hL_ord)]
        dsimp [s₁, s₂]; ring
      rw [habs]
      have h4 : 4 * delta * meshRho p m P0 (k - 1) = 4 * ξ := by dsimp [ξ]; ring
      linarith
    have htrans_far : ∃ j : Fin d, 4 * ξ < |T₁.T.b j - T₂.T.b j| / B₁.D := by
      by_contra hall
      push Not at hall
      exact hnot_and ⟨fun j => by
        have h4 : 4 * delta * meshRho p m P0 (k - 1) = 4 * ξ := by dsimp [ξ]; ring
        linarith [hall j], hL_close⟩
    rcases htrans_far with ⟨j, hj_far⟩
    exfalso
    have hd_le := hdist_all x₀ hx₀ j
    have hu2 : T₂.T.inv x₀ ∈ unitCube d := hinv_mem hx₀_2
    have hu2j : 0 < T₂.T.inv x₀ j ∧ T₂.T.inv x₀ j < 1 := hu2 j (Set.mem_univ j)
    have hrel : T₁.T.inv x₀ j - T₂.T.inv x₀ j =
        ((T₂.T.b j - T₁.T.b j) + (L₂ - L₁) * T₂.T.inv x₀ j) / L₁ := by
      dsimp only [Homothety.inv, L₁, L₂]
      field_simp [T₁.T.hL.ne', T₂.T.hL.ne']
      ring
    have hnum_b : 4 * B₁.D * ξ < |T₂.T.b j - T₁.T.b j| := by
      rw [abs_sub_comm]
      have := (lt_div_iff₀ hD_pos).mp hj_far
      linarith
    have hnum_L : |(L₂ - L₁) * T₂.T.inv x₀ j| < B₁.D * ξ := by
      rw [abs_mul, abs_of_pos hu2j.1]
      have hLdiff : |L₂ - L₁| = L₁ - L₂ := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hL_ord)]
      rw [hLdiff]
      have hLdiff_lt : L₁ - L₂ < B₁.D * ξ := by
        have hdiv : (L₁ - L₂) / B₁.D < ξ := by
          have : (L₁ - L₂) / B₁.D = s₁ - s₂ := by dsimp [s₁, s₂]; ring
          rwa [this]
        have := (div_lt_iff₀ hD_pos).mp hdiv
        linarith
      nlinarith [hu2j.2]
    have htri : |T₂.T.b j - T₁.T.b j| - |(L₂ - L₁) * T₂.T.inv x₀ j| ≤
        |(T₂.T.b j - T₁.T.b j) + (L₂ - L₁) * T₂.T.inv x₀ j| := by
      have := abs_add_le ((T₂.T.b j - T₁.T.b j) + (L₂ - L₁) * T₂.T.inv x₀ j)
        (-((L₂ - L₁) * T₂.T.inv x₀ j))
      simp only [add_neg_cancel_right, abs_neg] at this
      linarith
    have hgt_3 : 3 * B₁.D * ξ < |(T₂.T.b j - T₁.T.b j) + (L₂ - L₁) * T₂.T.inv x₀ j| := by
      linarith
    have hgt_dist : 3 * ξ / 2 < |T₁.T.inv x₀ j - T₂.T.inv x₀ j| := by
      rw [hrel, abs_div, abs_of_pos hL1_pos, lt_div_iff₀ hL1_pos]
      have hL1_2D : L₁ < 2 * B₁.D := hcol1.1.2.2.1
      nlinarith
    linarith [hsep_mesh]

/-- Telescoping error bound for finite products. -/
private lemma prod_sub_prod_le {ι : Type*} (s : Finset ι)
    (a b M δ : ι → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ M i) (hb : ∀ i ∈ s, |b i| ≤ M i)
    (hM : ∀ i ∈ s, 0 ≤ M i) (hδ : ∀ i ∈ s, 0 ≤ δ i)
    (hdiff : ∀ i ∈ s, |a i - b i| ≤ M i * δ i) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ (∏ i ∈ s, M i) * ∑ i ∈ s, δ i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hprod_a : |∏ i ∈ s, a i| ≤ ∏ i ∈ s, M i := by
      rw [Finset.abs_prod]
      exact prod_le_prod_nonneg s (fun i _ => abs_nonneg _)
        (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hih := ih
      (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      (fun i hi => hM i (Finset.mem_insert_of_mem hi))
      (fun i hi => hδ i (Finset.mem_insert_of_mem hi))
      (fun i hi => hdiff i (Finset.mem_insert_of_mem hi))
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    calc |(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)|
        ≤ |(a x - b x) * ∏ i ∈ s, a i| + |b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := abs_add_le _ _
      _ = |a x - b x| * |∏ i ∈ s, a i| + |b x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by
            rw [abs_mul, abs_mul]
      _ ≤ (M x * δ x) * (∏ i ∈ s, M i) + M x * ((∏ i ∈ s, M i) * ∑ i ∈ s, δ i) := by
            have h1 : |a x - b x| * |∏ i ∈ s, a i| ≤ (M x * δ x) * (∏ i ∈ s, M i) :=
              mul_le_mul (hdiff x (Finset.mem_insert_self x s)) hprod_a (abs_nonneg _)
                (mul_nonneg (hM x (Finset.mem_insert_self x s)) (hδ x (Finset.mem_insert_self x s)))
            have h2 : |b x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ M x * ((∏ i ∈ s, M i) * ∑ i ∈ s, δ i) :=
              mul_le_mul (hb x (Finset.mem_insert_self x s)) hih (abs_nonneg _)
                (hM x (Finset.mem_insert_self x s))
            linarith
      _ = M x * (∏ i ∈ s, M i) * (δ x + ∑ i ∈ s, δ i) := by ring

/-- Every bit position of `oddWordOfFin8` is fair: sum of `2 * bit` over `Fin 8` equals `8`. -/
private lemma oddWordOfFin8_sum_bit (pos : Fin 4) :
    (∑ r : Fin 8, if (oddWordOfFin8 r).1 pos then (2 : ℝ) else 0) = 8 := by
  fin_cases pos <;> simp [Fin.sum_univ_eight, oddWordOfFin8] <;> norm_num

/-- `finExpect` of a product of coordinate functions on a finite product space factors. -/
private lemma finExpect_pi_prod {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (g : (i : ι) → Ω i → ℝ) :
    finExpect (fun π : (i : ι) → Ω i => ∏ i : ι, g i (π i)) =
      ∏ i : ι, finExpect (g i) := by
  unfold finExpect
  rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  congr 1
  rw [Fintype.prod_sum]

/-- TV error bound for a bounded observable `v : W → [0, K]`. -/
private lemma expect_sub_le_mul_tv {W : Type*} [Fintype W]
    (p q v : W → ℝ) (K : ℝ)
    (hp_sum : ∑ w, p w = 1) (hq_sum : ∑ w, q w = 1)
    (hv0 : ∀ w, 0 ≤ v w) (hvK : ∀ w, v w ≤ K) :
    |∑ w, p w * v w - ∑ w, q w * v w| ≤ K * ((1 / 2 : ℝ) * ∑ w, |p w - q w|) := by
  have hsum0 : ∑ w, (p w - q w) = 0 := by
    rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
  have hshift : ∑ w, p w * v w - ∑ w, q w * v w = ∑ w, (p w - q w) * (v w - K / 2) := by
    calc ∑ w, p w * v w - ∑ w, q w * v w
        = ∑ w, (p w - q w) * v w := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun w _ => by ring)
      _ = ∑ w, ((p w - q w) * (v w - K / 2) + (K / 2) * (p w - q w)) :=
            Finset.sum_congr rfl (fun w _ => by ring)
      _ = ∑ w, (p w - q w) * (v w - K / 2) + (K / 2) * ∑ w, (p w - q w) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ w, (p w - q w) * (v w - K / 2) := by rw [hsum0, mul_zero, add_zero]
  rw [hshift]
  calc |∑ w, (p w - q w) * (v w - K / 2)|
      ≤ ∑ w, |(p w - q w) * (v w - K / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ w, |p w - q w| * |v w - K / 2| :=
          Finset.sum_congr rfl (fun w _ => abs_mul _ _)
    _ ≤ ∑ w, |p w - q w| * (K / 2) := by
          refine Finset.sum_le_sum (fun w _ => ?_)
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_le]
          constructor <;> linarith [hv0 w, hvK w]
    _ = K * ((1 / 2 : ℝ) * ∑ w, |p w - q w|) := by
          rw [← Finset.sum_mul]; ring

/-- Single-parent coupling expectation bound from Lemma 2.1. -/
private lemma single_parent_expect_sub_one_le
    {H N_req : ℕ} (hH_pos : 0 < H) (hH_div : 8 ∣ H)
    (pos : Fin N_req ↪ Fin H) (bpos : Fin N_req → Fin 4) :
    let g : Equiv.Perm (Fin H) → ℝ := fun σ =>
      ∏ j : Fin N_req, if (oddWordOfFin8 ⟨(σ (pos j)).val % 8, Nat.mod_lt _ (by decide)⟩).1 (bpos j)
        then (2 : ℝ) else 0
    |finExpect g - 1| ≤ (2 : ℝ) ^ N_req * ((N_req * (N_req - 1) : ℝ) / (2 * (H : ℝ))) := by
  intro g
  have hN_le : N_req ≤ H := by
    have := Fintype.card_le_of_injective pos pos.injective
    simpa using this
  let p_w : (Fin N_req → Fin 8) → ℝ := fun w =>
    finProb (fun σ : Equiv.Perm (Fin H) => ∀ j, (σ (pos j)).val % 8 = (w j).val)
  let q_w : (Fin N_req → Fin 8) → ℝ := fun _ => ((8 : ℝ) ^ N_req)⁻¹
  let bitFactor : Fin N_req → Fin 8 → ℝ := fun j r =>
    if (oddWordOfFin8 r).1 (bpos j) then (2 : ℝ) else 0
  let val_w : (Fin N_req → Fin 8) → ℝ := fun w => ∏ j : Fin N_req, bitFactor j (w j)
  have hp_sum : ∑ w, p_w w = 1 := by
    unfold p_w finProb
    rw [← Finset.mul_sum]
    have hpart : ∑ w : Fin N_req → Fin 8,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin H) => ∀ j, (σ (pos j)).val % 8 = (w j).val)).card =
        Fintype.card (Equiv.Perm (Fin H)) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext σ
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
        exact ⟨fun j => ⟨(σ (pos j)).val % 8, Nat.mod_lt _ (by decide)⟩, fun _ => rfl⟩
      · intro w₁ _ w₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        apply hne; ext j; rw [← h1 j, h2 j]
    have hcard_ne : (Fintype.card (Equiv.Perm (Fin H)) : ℝ) ≠ 0 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero H)
    have hsum_r : ∑ w : Fin N_req → Fin 8,
        ((@Finset.filter _ (fun σ : Equiv.Perm (Fin H) => ∀ j, (σ (pos j)).val % 8 = (w j).val)
          (Classical.decPred _) Finset.univ).card : ℝ) =
        (Fintype.card (Equiv.Perm (Fin H)) : ℝ) := by
      have h1 : (∑ w : Fin N_req → Fin 8,
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin H) =>
            ∀ j, (σ (pos j)).val % 8 = (w j).val)).card : ℝ)) =
          (Fintype.card (Equiv.Perm (Fin H)) : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hpart
      convert h1 using 2 with w
      congr 1; congr 1
      exact Finset.filter_congr_decidable _ _ _
    rw [hsum_r]
    exact inv_mul_cancel₀ hcard_ne
  have hq_sum : ∑ w, q_w w = 1 := by
    simp only [q_w, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have hg_eq : finExpect g = ∑ w : Fin N_req → Fin 8, p_w w * val_w w := by
    unfold finExpect p_w finProb
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    let φ : Equiv.Perm (Fin H) → (Fin N_req → Fin 8) :=
      fun σ j => ⟨(σ (pos j)).val % 8, Nat.mod_lt _ (by decide)⟩
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := φ) (fun _ _ => Finset.mem_univ _) g
    rw [← hfib]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    have hfilter : Finset.univ.filter (fun σ : Equiv.Perm (Fin H) => φ σ = w) =
        @Finset.filter _ (fun σ : Equiv.Perm (Fin H) => ∀ j, (σ (pos j)).val % 8 = (w j).val)
          (Classical.decPred _) Finset.univ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
      constructor
      · intro h j; exact congrArg Fin.val (congrFun h j)
      · intro h; funext j; exact Fin.ext (h j)
    rw [hfilter]
    have hconst : ∀ σ ∈ @Finset.filter _
        (fun σ : Equiv.Perm (Fin H) => ∀ j, (σ (pos j)).val % 8 = (w j).val)
        (Classical.decPred _) Finset.univ, g σ = val_w w := by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      dsimp only [g, val_w, bitFactor]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have hfin : (⟨(σ (pos j)).val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = w j :=
        Fin.ext (hσ j)
      rw [hfin]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hq_exp : ∑ w : Fin N_req → Fin 8, q_w w * val_w w = 1 := by
    dsimp only [q_w, val_w]
    rw [← Finset.mul_sum, ← Fintype.prod_sum]
    have hbit : ∀ j : Fin N_req, ∑ r : Fin 8, bitFactor j r = 8 :=
      fun j => oddWordOfFin8_sum_bit (bpos j)
    simp_rw [hbit]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact inv_mul_cancel₀ (by positivity)
  have hv0 : ∀ w, 0 ≤ val_w w := fun w =>
    Finset.prod_nonneg (fun j _ => by dsimp only [bitFactor]; split_ifs <;> norm_num)
  have hvK : ∀ w, val_w w ≤ (2 : ℝ) ^ N_req := fun w => by
    calc val_w w ≤ ∏ _j : Fin N_req, (2 : ℝ) :=
          prod_le_prod_nonneg Finset.univ
            (fun j _ => by dsimp only [bitFactor]; split_ifs <;> norm_num)
            (fun j _ => by dsimp only [bitFactor]; split_ifs <;> norm_num)
      _ = (2 : ℝ) ^ N_req := by simp
  have hbound := expect_sub_le_mul_tv p_w q_w val_w ((2 : ℝ) ^ N_req) hp_sum hq_sum hv0 hvK
  rw [← hg_eq, hq_exp] at hbound
  refine le_trans hbound ?_
  have htv := lem_2_1_word_coupling_proved H N_req hH_pos hH_div hN_le pos
  exact mul_le_mul_of_nonneg_left htv (by positivity)

/-- **Lemma 5.1 (Separated conditional mean), proved.** -/
theorem lem_5_1_sep_mean_proved
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (m k P0 deltaExp : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hP0 : 2 ≤ P0)
    (hsep_mesh : 4 * meshRho p m P0 k < 3 * ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 (k - 1)) / 2)
    (r_len : ℕ) (hr : r_len ≤ momentExp p)
    (c : ZMod 2 × (Fin d → ZMod 4))
    (T : Fin r_len → IndexedCopy d) (B : Fin r_len → Block d)
    (active : Fin r_len → Bool)
    (baseVal : Fin r_len → Euc d → ℝ)
    (hbase_nn : ∀ i x, 0 ≤ baseVal i x)
    (hbase_le : ∀ i x, baseVal i x ≤ (2 : ℝ) ^ m)
    (hbase_act_le : ∀ i x, active i = true → baseVal i x ≤ (2 : ℝ) ^ (m - 1))
    (hbase_meas : ∀ i, Measurable (baseVal i))
    (aJ bJ : Euc d) (L_star : ℝ) (hL_star : 0 < L_star)
    (hJ_vol : volume (axisBox aJ bJ) ≤ ENNReal.ofReal (L_star ^ d))
    (hJ_act : ∀ i, active i = true → axisBox aJ bJ ⊆ (T i).T.enclosingCube)
    (hcol : ∀ i, InBlock (T i) (B i) ∧ (B i).color = c)
    (hscale_le : ∀ i, active i = true → (T i).m = m ∧ (T i).T.L ≤ L_star)
    (hnotclose : ∀ i₁ i₂, i₁ ≠ i₂ → active i₁ = true → active i₂ = true →
      ∀ B₀ : Block d, B₀.m = m →
        ¬ IsCloseAt p P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) B₀ k (T i₁) (T i₂)) :
    let delta := (2 : ℝ) ^ (-(deltaExp : ℤ))
    let ξ := delta * meshRho p m P0 (k - 1)
    let ρ := meshRho p m P0 k
    let Hk := wordsPerParent d p m P0 k
    |finExpect (fun π => ∫ x in axisBox aJ bJ,
        ∏ i : Fin r_len, stepFactorAt p m k P0 (T i).T (active i) (baseVal i) π x) -
      ∫ x in axisBox aJ bJ, ∏ i : Fin r_len, baseVal i x| ≤
      L_star ^ d * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (m * momentExp p) *
        (16 * ρ / ξ + 1 / (2 * (Hk : ℝ))) := by
  intro delta ξ ρ Hk
  have _ := hp
  have _ := hkm
  set J := axisBox aJ bJ
  set n := momentExp p
  set M_bd : ℝ := (2 : ℝ) ^ (m * n)
  have hM_pos : 0 < M_bd := by dsimp [M_bd]; positivity
  have hρ_pos : 0 < ρ := meshRho_pos p m P0 k
  have hξ_pos : 0 < ξ := mul_pos (by dsimp [delta]; positivity) (meshRho_pos p m P0 (k - 1))
  have hHk_pos : 0 < Hk := wordsPerParent_pos
  have hHk_dvd : 8 ∣ Hk := wordsPerParent_dvd_eight hk1 hP0
  have hJ_fin : volume J < ⊤ := lt_of_le_of_lt hJ_vol ENNReal.ofReal_lt_top
  have hJ_meas : MeasurableSet J := measurableSet_axisBox aJ bJ
  have hJ_toReal : (volume J).toReal ≤ L_star ^ d := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ_vol
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hstep_nn : ∀ π i x, 0 ≤ stepFactorAt p m k P0 (T i).T (active i) (baseVal i) π x := by
    intro π i x; unfold stepFactorAt
    by_cases hact : active i = true
    · simp only [hact, ↓reduceIte]
      split_ifs <;> linarith [hbase_nn i x]
    · simp only [hact]; exact hbase_nn i x
  have hstep_le : ∀ π i x, stepFactorAt p m k P0 (T i).T (active i) (baseVal i) π x ≤ (2 : ℝ) ^ m := by
    intro π i x; unfold stepFactorAt
    by_cases hact : active i = true
    · simp only [hact, ↓reduceIte]
      split_ifs
      · have h2m : (2 : ℝ) * (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ m := by
          conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
        linarith [hbase_act_le i x hact]
      · positivity
    · simp only [hact]; exact hbase_le i x
  have hprod_step_nn : ∀ π x,
      0 ≤ ∏ i : Fin r_len, stepFactorAt p m k P0 (T i).T (active i) (baseVal i) π x :=
    fun π x => Finset.prod_nonneg (fun i _ => hstep_nn π i x)
  have hprod_step_le : ∀ π x,
      ∏ i : Fin r_len, stepFactorAt p m k P0 (T i).T (active i) (baseVal i) π x ≤ M_bd := by
    intro π x
    calc ∏ i : Fin r_len, stepFactorAt p m k P0 (T i).T (active i) (baseVal i) π x
        ≤ ∏ _i : Fin r_len, (2 : ℝ) ^ m :=
          prod_le_prod_nonneg Finset.univ (fun i _ => hstep_nn π i x) (fun i _ => hstep_le π i x)
      _ = ((2 : ℝ) ^ m) ^ r_len := by simp
      _ = (2 : ℝ) ^ (m * r_len) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (m * n) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul_left m hr)
  have hprod_base_nn : ∀ x, 0 ≤ ∏ i : Fin r_len, baseVal i x :=
    fun x => Finset.prod_nonneg (fun i _ => hbase_nn i x)
  have hprod_base_le : ∀ x, ∏ i : Fin r_len, baseVal i x ≤ M_bd := by
    intro x
    calc ∏ i : Fin r_len, baseVal i x
        ≤ ∏ _i : Fin r_len, (2 : ℝ) ^ m :=
          prod_le_prod_nonneg Finset.univ (fun i _ => hbase_nn i x) (fun i _ => hbase_le i x)
      _ = (2 : ℝ) ^ (m * r_len) := by simp [← pow_mul]
      _ ≤ (2 : ℝ) ^ (m * n) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul_left m hr)
  have hprod_step_meas : ∀ π, Measurable (fun x =>
      ∏ i : Fin r_len, stepFactorAt p m k P0 (T i).T (active i) (baseVal i) π x) := fun π =>
    Finset.measurable_prod Finset.univ (fun i _ =>
      measurable_stepFactorAt p m k P0 (T i).T (active i) (baseVal i) (hbase_meas i) π)
  have hprod_base_meas : Measurable (fun x => ∏ i : Fin r_len, baseVal i x) :=
    Finset.measurable_prod Finset.univ (fun i _ => hbase_meas i)
  have hprod_step_int : ∀ π, IntegrableOn (fun x =>
      ∏ i : Fin r_len, stepFactorAt p m k P0 (T i).T (active i) (baseVal i) π x) J volume := fun π =>
    Integrable.mono' (integrableOn_const (C := M_bd) hJ_fin.ne)
      (hprod_step_meas π).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (hprod_step_nn π x)]; exact hprod_step_le π x))
  have hprod_base_int : IntegrableOn (fun x => ∏ i : Fin r_len, baseVal i x) J volume :=
    Integrable.mono' (integrableOn_const (C := M_bd) hJ_fin.ne)
      hprod_base_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (hprod_base_nn x)]; exact hprod_base_le x))
  set f_exp : Euc d → ℝ := fun x =>
    finExpect (fun π => ∏ i : Fin r_len, stepFactorAt p m k P0 (T i).T (active i) (baseVal i) π x)
  set f_base : Euc d → ℝ := fun x => ∏ i : Fin r_len, baseVal i x
  have hswap : finExpect (fun π => ∫ x in J,
      ∏ i : Fin r_len, stepFactorAt p m k P0 (T i).T (active i) (baseVal i) π x) =
      ∫ x in J, f_exp x := by
    unfold f_exp finExpect
    rw [← integral_finsetSum _ (fun π _ => hprod_step_int π), integral_const_mul]
  have hf_exp_meas : Measurable f_exp := by
    unfold f_exp finExpect
    exact measurable_const.mul (Finset.measurable_sum Finset.univ (fun π _ => hprod_step_meas π))
  have hf_exp_nn : ∀ x, 0 ≤ f_exp x := fun x => by
    unfold f_exp finExpect
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun π _ => hprod_step_nn π x))
  have hf_exp_le : ∀ x, f_exp x ≤ M_bd := fun x => by
    unfold f_exp finExpect
    have hcard_pos : (0 : ℝ) <
        (Fintype.card ((pid : Fin (numParents d p m P0 k)) →
          Equiv.Perm (Fin (wordsPerParent d p m P0 k))) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    calc _ ≤ (Fintype.card ((pid : Fin (numParents d p m P0 k)) →
              Equiv.Perm (Fin (wordsPerParent d p m P0 k))) : ℝ)⁻¹ * ∑ _π, M_bd :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun π _ => hprod_step_le π x)) (by positivity)
      _ = M_bd := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hcard_pos.ne']
  have hf_exp_int : IntegrableOn f_exp J volume :=
    Integrable.mono' (integrableOn_const (C := M_bd) hJ_fin.ne)
      hf_exp_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (hf_exp_nn x)]; exact hf_exp_le x))
  let BadPair : Fin r_len × Fin r_len → Set (Euc d) := fun ij =>
    if ij.1 ≠ ij.2 ∧ active ij.1 = true ∧ active ij.2 = true then
      {x ∈ J |
        parentIdx d p m P0 k ((T ij.1).T.inv x) = parentIdx d p m P0 k ((T ij.2).T.inv x) ∧
        (localWordAndPos d p m P0 k ((T ij.1).T.inv x)).1 =
          (localWordAndPos d p m P0 k ((T ij.2).T.inv x)).1}
    else ∅
  set BadAll : Set (Euc d) := ⋃ ij : Fin r_len × Fin r_len, BadPair ij
  have hBadPair_meas : ∀ ij, MeasurableSet (BadPair ij) := by
    intro ij
    dsimp only [BadPair]
    split_ifs
    · refine hJ_meas.inter (MeasurableSet.inter ?_ ?_)
      · exact measurableSet_eq_fun
          ((measurable_parentIdx d p m P0 k).comp (measurable_homothety_inv (T ij.1).T))
          ((measurable_parentIdx d p m P0 k).comp (measurable_homothety_inv (T ij.2).T))
      · exact measurableSet_eq_fun
          (measurable_fst.comp ((measurable_localWordAndPos d p m P0 k).comp
            (measurable_homothety_inv (T ij.1).T)))
          (measurable_fst.comp ((measurable_localWordAndPos d p m P0 k).comp
            (measurable_homothety_inv (T ij.2).T)))
    · exact MeasurableSet.empty
  have hBadAll_meas : MeasurableSet BadAll := MeasurableSet.iUnion hBadPair_meas
  have hBadPair_vol : ∀ ij : Fin r_len × Fin r_len,
      volume (BadPair ij) ≤ ENNReal.ofReal (L_star ^ d * (16 * ρ / ξ)) := by
    intro ⟨i₁, i₂⟩
    dsimp only [BadPair]
    split_ifs with hcond
    · rcases hcond with ⟨hne, hact1, hact2⟩
      rcases le_total (T i₂).T.L (T i₁).T.L with hord | hord
      · exact badPair_volume_le hd hk1 hP0 hsep_mesh hL_star
          (hJ_act i₁ hact1) (hJ_act i₂ hact2) (hcol i₁) (hcol i₂)
          (hscale_le i₁ hact1).1 (hscale_le i₂ hact2).1
          (hscale_le i₁ hact1).2 (hscale_le i₂ hact2).2
          hord (hnotclose i₁ i₂ hne hact1 hact2)
      · have hsym : {x ∈ J |
            parentIdx d p m P0 k ((T i₁).T.inv x) = parentIdx d p m P0 k ((T i₂).T.inv x) ∧
            (localWordAndPos d p m P0 k ((T i₁).T.inv x)).1 =
              (localWordAndPos d p m P0 k ((T i₂).T.inv x)).1} =
            {x ∈ J |
            parentIdx d p m P0 k ((T i₂).T.inv x) = parentIdx d p m P0 k ((T i₁).T.inv x) ∧
            (localWordAndPos d p m P0 k ((T i₂).T.inv x)).1 =
              (localWordAndPos d p m P0 k ((T i₁).T.inv x)).1} := by
          ext x; simp only [Set.mem_ofPred_eq, eq_comm]
        rw [hsym]
        exact badPair_volume_le hd hk1 hP0 hsep_mesh hL_star
          (hJ_act i₂ hact2) (hJ_act i₁ hact1) (hcol i₂) (hcol i₁)
          (hscale_le i₂ hact2).1 (hscale_le i₁ hact1).1
          (hscale_le i₂ hact2).2 (hscale_le i₁ hact1).2
          hord (hnotclose i₂ i₁ hne.symm hact2 hact1)
    · rw [measure_empty]; exact bot_le
  have hBadAll_vol : volume BadAll ≤ ENNReal.ofReal (L_star ^ d * (n : ℝ) ^ 2 * (16 * ρ / ξ)) := by
    calc volume BadAll
        ≤ ∑ ij : Fin r_len × Fin r_len, volume (BadPair ij) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ij : Fin r_len × Fin r_len, ENNReal.ofReal (L_star ^ d * (16 * ρ / ξ)) :=
          Finset.sum_le_sum (fun ij _ => hBadPair_vol ij)
      _ = ((r_len * r_len : ℕ) : ℝ≥0∞) * ENNReal.ofReal (L_star ^ d * (16 * ρ / ξ)) := by
          simp [Finset.sum_const, Fintype.card_prod]
      _ = ENNReal.ofReal ((r_len : ℝ) ^ 2 * (L_star ^ d * (16 * ρ / ξ))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; ring
      _ ≤ ENNReal.ofReal (L_star ^ d * (n : ℝ) ^ 2 * (16 * ρ / ξ)) := by
          apply ENNReal.ofReal_le_ofReal
          have hr_r : (r_len : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
            have : (r_len : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr
            nlinarith
          have hpos : 0 ≤ L_star ^ d * (16 * ρ / ξ) := by positivity
          nlinarith
  have hBadAll_toReal : (volume (J ∩ BadAll)).toReal ≤ L_star ^ d * (n : ℝ) ^ 2 * (16 * ρ / ξ) := by
    have hle : volume (J ∩ BadAll) ≤ ENNReal.ofReal (L_star ^ d * (n : ℝ) ^ 2 * (16 * ρ / ξ)) :=
      le_trans (measure_mono Set.inter_subset_right) hBadAll_vol
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  set C_cpl : ℝ := (n : ℝ) ^ 2 * M_bd * (1 / (2 * (Hk : ℝ)))
  have hpointwise : ∀ x ∈ J, x ∉ BadAll → |f_exp x - f_base x| ≤ C_cpl := by
    intro x hxJ hxNotBad
    set Act := Finset.univ.filter (fun i : Fin r_len => active i = true)
    let pidOf : Fin r_len → Fin (numParents d p m P0 k) :=
      fun i => parentIdx d p m P0 k ((T i).T.inv x)
    let widOf : Fin r_len → Fin Hk :=
      fun i => (localWordAndPos d p m P0 k ((T i).T.inv x)).1
    let bposOf : Fin r_len → Fin 4 :=
      fun i => (localWordAndPos d p m P0 k ((T i).T.inv x)).2
    have hdisj_words : ∀ i₁ ∈ Act, ∀ i₂ ∈ Act, i₁ ≠ i₂ →
        pidOf i₁ = pidOf i₂ → widOf i₁ ≠ widOf i₂ := by
      intro i₁ hi₁ i₂ hi₂ hne hpid hwid
      apply hxNotBad
      refine Set.mem_iUnion.mpr ⟨(i₁, i₂), ?_⟩
      have hcond : i₁ ≠ i₂ ∧ active i₁ = true ∧ active i₂ = true :=
        ⟨hne, (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2⟩
      have hbp : BadPair (i₁, i₂) = {y ∈ J |
          parentIdx d p m P0 k ((T i₁).T.inv y) = parentIdx d p m P0 k ((T i₂).T.inv y) ∧
          (localWordAndPos d p m P0 k ((T i₁).T.inv y)).1 =
            (localWordAndPos d p m P0 k ((T i₂).T.inv y)).1} := by
        dsimp only [BadPair]
        exact ite_eq_left_iff.mpr (fun h => absurd hcond h)
      rw [hbp]
      exact ⟨hxJ, hpid, hwid⟩
    let ActP : Fin (numParents d p m P0 k) → Finset (Fin r_len) :=
      fun P => Act.filter (fun i => pidOf i = P)
    let gP : Fin (numParents d p m P0 k) → Equiv.Perm (Fin Hk) → ℝ := fun P σ =>
      ∏ i ∈ ActP P,
        if (oddWordOfFin8 ⟨(σ (widOf i)).val % 8, Nat.mod_lt _ (by decide)⟩).1 (bposOf i)
        then (2 : ℝ) else 0
    have hfactor : ∀ π : (pid : Fin (numParents d p m P0 k)) → Equiv.Perm (Fin Hk),
        (∏ i : Fin r_len, stepFactorAt p m k P0 (T i).T (active i) (baseVal i) π x) =
        f_base x * ∏ P : Fin (numParents d p m P0 k), gP P (π P) := by
      intro π
      have h1 : ∀ i : Fin r_len,
          stepFactorAt p m k P0 (T i).T (active i) (baseVal i) π x =
          baseVal i x * (if active i = true then
            (if (oddWordOfFin8 ⟨(π (pidOf i) (widOf i)).val % 8, Nat.mod_lt _ (by decide)⟩).1 (bposOf i)
             then (2 : ℝ) else 0)
            else 1) := by
        intro i; unfold stepFactorAt; dsimp only [pidOf, widOf, bposOf]
        split_ifs <;> ring
      simp_rw [h1, Finset.prod_mul_distrib]
      congr 1
      have hact_prod :
          (∏ i : Fin r_len, if active i = true then
            (if (oddWordOfFin8 ⟨(π (pidOf i) (widOf i)).val % 8, Nat.mod_lt _ (by decide)⟩).1 (bposOf i)
             then (2 : ℝ) else 0) else 1) =
          ∏ i ∈ Act,
            if (oddWordOfFin8 ⟨(π (pidOf i) (widOf i)).val % 8, Nat.mod_lt _ (by decide)⟩).1 (bposOf i)
            then (2 : ℝ) else 0 := by
        rw [← Finset.prod_filter]
      rw [hact_prod]
      rw [← Finset.prod_fiberwise_of_maps_to (s := Act) (t := Finset.univ)
        (g := pidOf) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl (fun P _ => ?_)
      dsimp only [gP, ActP]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hPi : pidOf i = P := (Finset.mem_filter.mp hi).2
      rw [hPi]
    have hf_exp_eq : f_exp x = f_base x * ∏ P : Fin (numParents d p m P0 k), finExpect (gP P) := by
      unfold f_exp
      have hfactor' : ∀ π : (pid : Fin (numParents d p m P0 k)) →
            Equiv.Perm (Fin (wordsPerParent d p m P0 k)),
          (∏ i : Fin r_len, stepFactorAt p m k P0 (T i).T (active i) (baseVal i) π x) =
          f_base x * ∏ P : Fin (numParents d p m P0 k), gP P (π P) := hfactor
      simp_rw [hfactor']
      unfold finExpect
      rw [← Finset.mul_sum]
      rw [mul_left_comm]
      congr 1
      rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      congr 1
      exact (Fintype.prod_sum gP).symm
    have hgP_nn : ∀ P σ, 0 ≤ gP P σ := fun P σ =>
      Finset.prod_nonneg (fun i _ => by split_ifs <;> norm_num)
    have hgP_le : ∀ P σ, gP P σ ≤ (2 : ℝ) ^ (ActP P).card := fun P σ => by
      calc gP P σ ≤ ∏ _i ∈ ActP P, (2 : ℝ) :=
            prod_le_prod_nonneg (ActP P)
              (fun i _ => by split_ifs <;> norm_num)
              (fun i _ => by split_ifs <;> norm_num)
        _ = (2 : ℝ) ^ (ActP P).card := by simp
    have hexp_le : ∀ P, |finExpect (gP P)| ≤ (2 : ℝ) ^ (ActP P).card := by
      intro P
      have hnn : 0 ≤ finExpect (gP P) := by
        unfold finExpect
        exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun σ _ => hgP_nn P σ))
      rw [abs_of_nonneg hnn]
      unfold finExpect
      have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin Hk)) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      calc _ ≤ (Fintype.card (Equiv.Perm (Fin Hk)) : ℝ)⁻¹ * ∑ _σ, (2 : ℝ) ^ (ActP P).card :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => hgP_le P σ)) (by positivity)
        _ = (2 : ℝ) ^ (ActP P).card := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hcard_pos.ne']
    have hdiff_P : ∀ P, |finExpect (gP P) - 1| ≤
        (2 : ℝ) ^ (ActP P).card * (((ActP P).card * ((ActP P).card - 1) : ℝ) / (2 * (Hk : ℝ))) := by
      intro P
      let eP : Fin (ActP P).card ≃ {i // i ∈ ActP P} := (ActP P).equivFin.symm
      have hinj : Function.Injective (fun j : Fin (ActP P).card => widOf (eP j).1) := by
        intro j₁ j₂ hEq
        apply eP.injective
        apply Subtype.ext
        by_contra hne
        have hm1 := Finset.mem_filter.mp (eP j₁).2
        have hm2 := Finset.mem_filter.mp (eP j₂).2
        exact hdisj_words _ hm1.1 _ hm2.1 hne (by rw [hm1.2, hm2.2]) hEq
      let posP : Fin (ActP P).card ↪ Fin Hk := ⟨fun j => widOf (eP j).1, hinj⟩
      let bposP : Fin (ActP P).card → Fin 4 := fun j => bposOf (eP j).1
      have hgP_eq : gP P = fun σ =>
          ∏ j : Fin (ActP P).card,
            if (oddWordOfFin8 ⟨(σ (posP j)).val % 8, Nat.mod_lt _ (by decide)⟩).1 (bposP j)
            then (2 : ℝ) else 0 := by
        funext σ
        dsimp only [gP, posP, bposP]
        rw [← Finset.prod_attach (ActP P)]
        exact (Fintype.prod_equiv eP _ _ (fun _ => rfl)).symm
      rw [hgP_eq]
      exact single_parent_expect_sub_one_le hHk_pos hHk_dvd posP bposP
    have htele := prod_sub_prod_le (s := (Finset.univ : Finset (Fin (numParents d p m P0 k))))
      (a := fun P => finExpect (gP P))
      (b := fun _ => (1 : ℝ))
      (M := fun P => (2 : ℝ) ^ (ActP P).card)
      (δ := fun P => ((ActP P).card * ((ActP P).card - 1) : ℝ) / (2 * (Hk : ℝ)))
      (fun P _ => hexp_le P)
      (fun P _ => by rw [abs_one]; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (fun P _ => by positivity)
      (fun P _ => by
        have h1 : (0 : ℝ) ≤ ((ActP P).card : ℝ) * (((ActP P).card : ℝ) - 1) := by
          rcases Nat.eq_zero_or_pos (ActP P).card with h0 | hpos
          · simp [h0]
          · have hge1 : (1 : ℝ) ≤ ((ActP P).card : ℝ) := by exact_mod_cast hpos
            nlinarith
        exact div_nonneg h1 (by positivity))
      (fun P _ => hdiff_P P)
    simp only [Finset.prod_const_one] at htele
    have hsum_card : ∑ P : Fin (numParents d p m P0 k), (ActP P).card = Act.card := by
      simpa [ActP] using (Finset.card_eq_sum_card_fiberwise (f := pidOf) (s := Act)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have hprod_2 : (∏ P : Fin (numParents d p m P0 k), (2 : ℝ) ^ (ActP P).card) =
        (2 : ℝ) ^ Act.card := by
      rw [Finset.prod_pow_eq_pow_sum, hsum_card]
    have hsum_δ : (∑ P : Fin (numParents d p m P0 k),
        (((ActP P).card * ((ActP P).card - 1) : ℝ) / (2 * (Hk : ℝ)))) ≤
        (n : ℝ) ^ 2 * (1 / (2 * (Hk : ℝ))) := by
      rw [← Finset.sum_div]
      have hnum : (∑ P : Fin (numParents d p m P0 k),
          ((ActP P).card : ℝ) * (((ActP P).card : ℝ) - 1)) ≤ (n : ℝ) ^ 2 := by
        have h1 : (∑ P : Fin (numParents d p m P0 k),
            ((ActP P).card : ℝ) * (((ActP P).card : ℝ) - 1)) ≤
            ∑ P : Fin (numParents d p m P0 k), ((ActP P).card : ℝ) ^ 2 :=
          Finset.sum_le_sum (fun P _ => by nlinarith)
        have h2 : ∑ P : Fin (numParents d p m P0 k), ((ActP P).card : ℝ) ^ 2 ≤
            (∑ P : Fin (numParents d p m P0 k), ((ActP P).card : ℝ)) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg (fun P _ => Nat.cast_nonneg _)
        have h3 : (∑ P : Fin (numParents d p m P0 k), ((ActP P).card : ℝ)) = (Act.card : ℝ) := by
          rw [← Nat.cast_sum, hsum_card]
        have hAct_le : Act.card ≤ n := le_trans (Finset.card_filter_le _ _) (by simpa using hr)
        have h4 : (Act.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hAct_le
        nlinarith
      calc (∑ P, ((ActP P).card : ℝ) * (((ActP P).card : ℝ) - 1)) / (2 * (Hk : ℝ))
          ≤ (n : ℝ) ^ 2 / (2 * (Hk : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (n : ℝ) ^ 2 * (1 / (2 * (Hk : ℝ))) := by ring
    have hbase_2act : f_base x * (2 : ℝ) ^ Act.card ≤ M_bd := by
      have h2act : (2 : ℝ) ^ Act.card = ∏ i : Fin r_len, if active i = true then (2 : ℝ) else 1 := by
        rw [← Finset.prod_filter]; simp [Act]
      rw [h2act]
      dsimp only [f_base]
      rw [← Finset.prod_mul_distrib]
      calc ∏ i : Fin r_len, baseVal i x * (if active i = true then (2 : ℝ) else 1)
          ≤ ∏ _i : Fin r_len, (2 : ℝ) ^ m := by
            refine prod_le_prod_nonneg Finset.univ
              (fun i _ => mul_nonneg (hbase_nn i x) (by split_ifs <;> norm_num))
              (fun i _ => ?_)
            split_ifs with hact
            · have h2m : (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ m := by
                conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ]
              linarith [hbase_act_le i x hact]
            · rw [mul_one]; exact hbase_le i x
        _ = (2 : ℝ) ^ (m * r_len) := by simp [← pow_mul]
        _ ≤ (2 : ℝ) ^ (m * n) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul_left m hr)
    rw [hf_exp_eq]
    have hsub_eq : f_base x * ∏ P, finExpect (gP P) - f_base x =
        f_base x * (∏ P, finExpect (gP P) - 1) := by ring
    rw [hsub_eq, abs_mul, abs_of_nonneg (hprod_base_nn x)]
    calc f_base x * |∏ P, finExpect (gP P) - 1|
        ≤ f_base x * ((2 : ℝ) ^ Act.card *
            ∑ P, ((ActP P).card * ((ActP P).card - 1) : ℝ) / (2 * (Hk : ℝ))) := by
          rw [← hprod_2]
          exact mul_le_mul_of_nonneg_left htele (hprod_base_nn x)
      _ = (f_base x * (2 : ℝ) ^ Act.card) *
            ∑ P, ((ActP P).card * ((ActP P).card - 1) : ℝ) / (2 * (Hk : ℝ)) := by ring
      _ ≤ M_bd * ((n : ℝ) ^ 2 * (1 / (2 * (Hk : ℝ)))) :=
          mul_le_mul hbase_2act hsum_δ
            (Finset.sum_nonneg (fun P _ => by
              have h1 : (0 : ℝ) ≤ ((ActP P).card : ℝ) * (((ActP P).card : ℝ) - 1) := by
                rcases Nat.eq_zero_or_pos (ActP P).card with h0 | hpos
                · simp [h0]
                · have hge1 : (1 : ℝ) ≤ ((ActP P).card : ℝ) := by exact_mod_cast hpos
                  nlinarith
              exact div_nonneg h1 (by positivity)))
            hM_pos.le
      _ = C_cpl := by dsimp [C_cpl]; ring
  rw [hswap, ← integral_sub hf_exp_int hprod_base_int]
  have hdom : ∀ x ∈ J, |f_exp x - f_base x| ≤ BadAll.indicator (fun _ => M_bd) x + C_cpl := by
    intro x hxJ
    by_cases hxBad : x ∈ BadAll
    · rw [Set.indicator_of_mem hxBad]
      have h1 : |f_exp x - f_base x| ≤ M_bd := by
        rw [abs_le]; constructor <;> linarith [hf_exp_nn x, hf_exp_le x, hprod_base_nn x, hprod_base_le x]
      have hC_nn : 0 ≤ C_cpl := by dsimp [C_cpl]; positivity
      linarith
    · rw [Set.indicator_of_notMem hxBad, zero_add]
      exact hpointwise x hxJ hxBad
  have hind_int : IntegrableOn (BadAll.indicator (fun _ => M_bd)) J volume :=
    (integrableOn_const (C := M_bd) hJ_fin.ne).indicator hBadAll_meas
  have hconst_int : IntegrableOn (fun _ => C_cpl) J volume :=
    integrableOn_const (C := C_cpl) hJ_fin.ne
  have habs_int : IntegrableOn (fun x => |f_exp x - f_base x|) J volume :=
    (hf_exp_int.sub hprod_base_int).norm
  have hC_nn : 0 ≤ C_cpl := by dsimp [C_cpl]; positivity
  calc |∫ x in J, (f_exp x - f_base x)|
      ≤ ∫ x in J, |f_exp x - f_base x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in J, (BadAll.indicator (fun _ => M_bd) x + C_cpl) :=
        setIntegral_mono_on habs_int (hind_int.add hconst_int) hJ_meas hdom
    _ = (∫ x in J, BadAll.indicator (fun _ => M_bd) x) + ∫ _ in J, C_cpl :=
        integral_add hind_int hconst_int
    _ = (volume (J ∩ BadAll)).toReal * M_bd + (volume J).toReal * C_cpl := by
        rw [setIntegral_indicator hBadAll_meas, setIntegral_const, setIntegral_const,
          smul_eq_mul, smul_eq_mul]
        rfl
    _ ≤ (L_star ^ d * (n : ℝ) ^ 2 * (16 * ρ / ξ)) * M_bd + (L_star ^ d) * C_cpl := by
        have h1 := mul_le_mul_of_nonneg_right hBadAll_toReal hM_pos.le
        have h2 := mul_le_mul_of_nonneg_right hJ_toReal hC_nn
        linarith
    _ = L_star ^ d * (n : ℝ) ^ 2 * M_bd * (16 * ρ / ξ + 1 / (2 * (Hk : ℝ))) := by
        dsimp [C_cpl]; ring

/-! ### Section 3: Affine Line-Arrangement Sign-Vector Counting -/

/-- Positive linear combination of two reals with the same sign preserves `compare · 0`. -/
private lemma compare_convex_eq {u v x y : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hxy : compare x 0 = compare y 0) :
    compare (u * x + v * y) 0 = compare x 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcx : compare x 0 = Ordering.lt := compare_lt_iff_lt.mpr hx
    have hy : y < 0 := compare_lt_iff_lt.mp (hxy.symm.trans hcx)
    rw [hcx, compare_lt_iff_lt]; nlinarith
  · have hcx : compare (0 : ℝ) 0 = Ordering.eq := compare_eq_iff_eq.mpr rfl
    have hy : y = 0 := compare_eq_iff_eq.mp (hxy.symm.trans hcx)
    rw [hy, mul_zero, mul_zero, add_zero]
  · have hcx : compare x 0 = Ordering.gt := compare_gt_iff_gt.mpr hx
    have hy : 0 < y := compare_gt_iff_gt.mp (hxy.symm.trans hcx)
    rw [hcx, compare_gt_iff_gt]; nlinarith

/-- If two nonzero reals have different signs, a strict convex combination vanishes. -/
private lemma exists_convex_zero {v₁ v₂ : ℝ} (h1 : v₁ ≠ 0) (h2 : v₂ ≠ 0)
    (hdiff : compare v₁ 0 ≠ compare v₂ 0) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ (1 - w) * v₁ + w * v₂ = 0 := by
  have hprod_neg : (v₁ < 0 ∧ 0 < v₂) ∨ (0 < v₁ ∧ v₂ < 0) := by
    rcases lt_or_gt_of_ne h1 with h1' | h1' <;> rcases lt_or_gt_of_ne h2 with h2' | h2'
    · exfalso; apply hdiff
      rw [compare_lt_iff_lt.mpr h1', compare_lt_iff_lt.mpr h2']
    · exact Or.inl ⟨h1', h2'⟩
    · exact Or.inr ⟨h1', h2'⟩
    · exfalso; apply hdiff
      rw [compare_gt_iff_gt.mpr h1', compare_gt_iff_gt.mpr h2']
  refine ⟨(-v₁) / (v₂ - v₁), ?_, ?_, ?_⟩
  · rcases hprod_neg with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact div_pos (by linarith) (by linarith)
    · rw [div_pos_iff]; right; exact ⟨by linarith, by linarith⟩
  · rcases hprod_neg with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [div_lt_one (by linarith)]; linarith
    · have h12 : v₂ - v₁ ≠ 0 := by linarith
      have h21 : v₁ - v₂ ≠ 0 := by linarith
      have hrew : (-v₁) / (v₂ - v₁) = v₁ / (v₁ - v₂) := by field_simp [h12, h21]; ring
      rw [hrew, div_lt_one (by linarith)]; linarith
  · have hne : v₂ - v₁ ≠ 0 := by rcases hprod_neg with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    field_simp [hne]
    ring

/-- 1D sign-vector bound: `N` affine functions on `ℝ` produce at most `2 N + 1` sign vectors. -/
private lemma card_signVec_1d (N : ℕ) (α β : Fin N → ℝ) :
    (Finset.univ.filter (fun s : Fin N → Ordering =>
      ∃ t : ℝ, ∀ i, compare (α i * t + β i) 0 = s i)).card ≤ 2 * N + 1 := by
  induction N with
  | zero =>
    calc (Finset.univ.filter (fun s : Fin 0 → Ordering =>
            ∃ t : ℝ, ∀ i, compare (α i * t + β i) 0 = s i)).card
        ≤ (Finset.univ : Finset (Fin 0 → Ordering)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
      _ = 2 * 0 + 1 := by norm_num
  | succ N ih =>
    set S_full := Finset.univ.filter (fun s : Fin (N + 1) → Ordering =>
      ∃ t : ℝ, ∀ i, compare (α i * t + β i) 0 = s i)
    set S_prev := Finset.univ.filter (fun s : Fin N → Ordering =>
      ∃ t : ℝ, ∀ i, compare (α i.castSucc * t + β i.castSucc) 0 = s i)
    have hih : S_prev.card ≤ 2 * N + 1 := ih (fun i => α i.castSucc) (fun i => β i.castSucc)
    let proj : (Fin (N + 1) → Ordering) → (Fin N → Ordering) := fun s i => s i.castSucc
    have hmaps : ∀ s ∈ S_full, proj s ∈ S_prev := by
      intro s hs
      rcases (Finset.mem_filter.mp hs).2 with ⟨t, ht⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, fun i => ht i.castSucc⟩⟩
    have hfib_le3 : ∀ s₀ : Fin N → Ordering, (S_full.filter (fun s => proj s = s₀)).card ≤ 3 := by
      intro s₀
      have hinj : Set.InjOn (fun s : Fin (N + 1) → Ordering => s (Fin.last N))
          (S_full.filter (fun s => proj s = s₀)) := by
        intro s₁ h1 s₂ h2 hlast
        have hp1 : proj s₁ = s₀ := (Finset.mem_filter.mp h1).2
        have hp2 : proj s₂ = s₀ := (Finset.mem_filter.mp h2).2
        funext i
        refine Fin.lastCases hlast (fun j => ?_) i
        exact congrFun (hp1.trans hp2.symm) j
      calc (S_full.filter (fun s => proj s = s₀)).card
          = ((S_full.filter (fun s => proj s = s₀)).image (fun s => s (Fin.last N))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset Ordering).card := Finset.card_le_univ _
        _ = 3 := by decide
    by_cases hα0 : α (Fin.last N) = 0
    · have hinj : Set.InjOn proj S_full := by
        intro s₁ h1 s₂ h2 hpeq
        rcases (Finset.mem_filter.mp h1).2 with ⟨t₁, ht₁⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨t₂, ht₂⟩
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun hpeq j) i
        rw [← ht₁ (Fin.last N), ← ht₂ (Fin.last N), hα0, zero_mul, zero_mul]
      calc S_full.card = (S_full.image proj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ S_prev.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
        _ ≤ 2 * N + 1 := hih
        _ ≤ 2 * (N + 1) + 1 := by omega
    · set t_star : ℝ := -(β (Fin.last N)) / (α (Fin.last N))
      set s_star : Fin N → Ordering := fun i => compare (α i.castSucc * t_star + β i.castSucc) 0
      have hfib_le1 : ∀ s₀ ∈ S_prev, s₀ ≠ s_star →
          (S_full.filter (fun s => proj s = s₀)).card ≤ 1 := by
        intro s₀ _ hne
        rw [Finset.card_le_one]
        intro s₁ h1 s₂ h2
        have hp1 : proj s₁ = s₀ := (Finset.mem_filter.mp h1).2
        have hp2 : proj s₂ = s₀ := (Finset.mem_filter.mp h2).2
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 with ⟨t₁, ht₁⟩
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 with ⟨t₂, ht₂⟩
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun (hp1.trans hp2.symm) j) i
        by_contra hdiff
        set v₁ := α (Fin.last N) * t₁ + β (Fin.last N)
        set v₂ := α (Fin.last N) * t₂ + β (Fin.last N)
        have hv1 : v₁ ≠ 0 := by
          intro hv0
          apply hne
          have ht_eq : t₁ = t_star := by
            dsimp [t_star]; field_simp [hα0]; linarith
          funext j; rw [← congrFun hp1 j]; dsimp [proj, s_star]; rw [← ht_eq, ht₁ j.castSucc]
        have hv2 : v₂ ≠ 0 := by
          intro hv0
          apply hne
          have ht_eq : t₂ = t_star := by
            dsimp [t_star]; field_simp [hα0]; linarith
          funext j; rw [← congrFun hp2 j]; dsimp [proj, s_star]; rw [← ht_eq, ht₂ j.castSucc]
        have hcdiff : compare v₁ 0 ≠ compare v₂ 0 := by
          rwa [ht₁ (Fin.last N), ht₂ (Fin.last N)]
        rcases exists_convex_zero hv1 hv2 hcdiff with ⟨w, hw0, hw1, hzero⟩
        set t_mid := (1 - w) * t₁ + w * t₂
        have hmid_zero : α (Fin.last N) * t_mid + β (Fin.last N) = 0 := by
          have : α (Fin.last N) * t_mid + β (Fin.last N) = (1 - w) * v₁ + w * v₂ := by
            dsimp [t_mid, v₁, v₂]; ring
          linarith
        have ht_mid : t_mid = t_star := by
          dsimp [t_star]; field_simp [hα0]; linarith
        apply hne
        funext j
        have h1j : compare (α j.castSucc * t₁ + β j.castSucc) 0 = s₀ j := by
          rw [ht₁ j.castSucc]; exact congrFun hp1 j
        have h2j : compare (α j.castSucc * t₂ + β j.castSucc) 0 = s₀ j := by
          rw [ht₂ j.castSucc]; exact congrFun hp2 j
        have hlin : α j.castSucc * t_mid + β j.castSucc =
            (1 - w) * (α j.castSucc * t₁ + β j.castSucc) +
            w * (α j.castSucc * t₂ + β j.castSucc) := by
          dsimp [t_mid]; ring
        dsimp [s_star]
        rw [← ht_mid, hlin, compare_convex_eq (by linarith) hw0 (h1j.trans h2j.symm), h1j]
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ s₀ ∈ S_prev, (S_full.filter (fun s => proj s = s₀)).card
          ≤ ∑ s₀ ∈ S_prev, (1 + if s₀ = s_star then 2 else 0) := by
            refine Finset.sum_le_sum (fun s₀ hs₀ => ?_)
            by_cases h : s₀ = s_star
            · simp only [h, ↓reduceIte]; exact hfib_le3 s_star
            · simp only [h, ↓reduceIte, add_zero]; exact hfib_le1 s₀ hs₀ h
        _ = S_prev.card + ∑ s₀ ∈ S_prev, (if s₀ = s_star then 2 else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ S_prev.card + 2 := by
            have hsum_le : ∑ s₀ ∈ S_prev, (if s₀ = s_star then 2 else 0) ≤ 2 := by
              rw [Finset.sum_ite_eq' S_prev s_star (fun _ => 2)]
              split_ifs <;> omega
            omega
        _ ≤ 2 * (N + 1) + 1 := by omega

/-- 2D sign-vector bound: `N` affine lines in `ℝ²` produce at most `1 + 2 N²` sign vectors. -/
private lemma card_signVec_2d (N : ℕ) (a b c : Fin N → ℝ) :
    (Finset.univ.filter (fun s : Fin N → Ordering =>
      ∃ pt : ℝ × ℝ, ∀ i, compare (a i * pt.1 + b i * pt.2 - c i) 0 = s i)).card ≤
      1 + 2 * N ^ 2 := by
  induction N with
  | zero =>
    calc (Finset.univ.filter (fun s : Fin 0 → Ordering =>
            ∃ pt : ℝ × ℝ, ∀ i, compare (a i * pt.1 + b i * pt.2 - c i) 0 = s i)).card
        ≤ (Finset.univ : Finset (Fin 0 → Ordering)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
      _ = 1 + 2 * 0 ^ 2 := by norm_num
  | succ N ih =>
    set S_full := Finset.univ.filter (fun s : Fin (N + 1) → Ordering =>
      ∃ pt : ℝ × ℝ, ∀ i, compare (a i * pt.1 + b i * pt.2 - c i) 0 = s i)
    set S_prev := Finset.univ.filter (fun s : Fin N → Ordering =>
      ∃ pt : ℝ × ℝ, ∀ i, compare (a i.castSucc * pt.1 + b i.castSucc * pt.2 - c i.castSucc) 0 = s i)
    have hih : S_prev.card ≤ 1 + 2 * N ^ 2 :=
      ih (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => c i.castSucc)
    let proj : (Fin (N + 1) → Ordering) → (Fin N → Ordering) := fun s i => s i.castSucc
    have hmaps : ∀ s ∈ S_full, proj s ∈ S_prev := by
      intro s hs
      rcases (Finset.mem_filter.mp hs).2 with ⟨pt, hpt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨pt, fun i => hpt i.castSucc⟩⟩
    have hfib_le3 : ∀ s₀ : Fin N → Ordering, (S_full.filter (fun s => proj s = s₀)).card ≤ 3 := by
      intro s₀
      have hinj : Set.InjOn (fun s : Fin (N + 1) → Ordering => s (Fin.last N))
          (S_full.filter (fun s => proj s = s₀)) := by
        intro s₁ h1 s₂ h2 hlast
        have hp1 : proj s₁ = s₀ := (Finset.mem_filter.mp h1).2
        have hp2 : proj s₂ = s₀ := (Finset.mem_filter.mp h2).2
        funext i
        refine Fin.lastCases hlast (fun j => ?_) i
        exact congrFun (hp1.trans hp2.symm) j
      calc (S_full.filter (fun s => proj s = s₀)).card
          = ((S_full.filter (fun s => proj s = s₀)).image (fun s => s (Fin.last N))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset Ordering).card := Finset.card_le_univ _
        _ = 3 := by decide
    set aN := a (Fin.last N)
    set bN := b (Fin.last N)
    set cN := c (Fin.last N)
    by_cases hdeg : aN = 0 ∧ bN = 0
    · have hinj : Set.InjOn proj S_full := by
        intro s₁ h1 s₂ h2 hpeq
        rcases (Finset.mem_filter.mp h1).2 with ⟨pt₁, hpt₁⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨pt₂, hpt₂⟩
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun hpeq j) i
        rw [← hpt₁ (Fin.last N), ← hpt₂ (Fin.last N)]
        change compare (aN * pt₁.1 + bN * pt₁.2 - cN) 0 = compare (aN * pt₂.1 + bN * pt₂.2 - cN) 0
        rw [hdeg.1, hdeg.2]; simp
      have hsq : N ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ N) 2
      calc S_full.card = (S_full.image proj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ S_prev.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
        _ ≤ 1 + 2 * N ^ 2 := hih
        _ ≤ 1 + 2 * (N + 1) ^ 2 := by omega
    · have hD_pos : 0 < aN ^ 2 + bN ^ 2 := by
        by_contra hle
        push Not at hle
        have ha0 : aN = 0 := by nlinarith [sq_nonneg aN, sq_nonneg bN]
        have hb0 : bN = 0 := by nlinarith [sq_nonneg aN, sq_nonneg bN]
        exact hdeg ⟨ha0, hb0⟩
      set S_zero := Finset.univ.filter (fun s₀ : Fin N → Ordering =>
        ∃ pt : ℝ × ℝ,
          (∀ i, compare (a i.castSucc * pt.1 + b i.castSucc * pt.2 - c i.castSucc) 0 = s₀ i) ∧
          aN * pt.1 + bN * pt.2 - cN = 0)
      have hSzero_le : S_zero.card ≤ 2 * N + 1 := by
        set D := aN ^ 2 + bN ^ 2
        have hD_ne : aN ^ 2 + bN ^ 2 ≠ 0 := hD_pos.ne'
        set x₀ := aN * cN / D
        set y₀ := bN * cN / D
        let α : Fin N → ℝ := fun i => -a i.castSucc * bN + b i.castSucc * aN
        let β : Fin N → ℝ := fun i => a i.castSucc * x₀ + b i.castSucc * y₀ - c i.castSucc
        have hsub : S_zero ⊆ Finset.univ.filter (fun s₀ : Fin N → Ordering =>
            ∃ t : ℝ, ∀ i, compare (α i * t + β i) 0 = s₀ i) := by
          intro s₀ hs₀
          rcases (Finset.mem_filter.mp hs₀).2 with ⟨pt, hpt, hline⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          set t : ℝ := (-bN * (pt.1 - x₀) + aN * (pt.2 - y₀)) / D
          refine ⟨t, fun i => ?_⟩
          have hx_eq : x₀ - bN * t = pt.1 := by
            have hcN : cN = aN * pt.1 + bN * pt.2 := by linarith
            dsimp only [t, x₀, y₀, D]
            rw [hcN]
            field_simp [hD_ne]
            ring
          have hy_eq : y₀ + aN * t = pt.2 := by
            have hcN : cN = aN * pt.1 + bN * pt.2 := by linarith
            dsimp only [t, x₀, y₀, D]
            rw [hcN]
            field_simp [hD_ne]
            ring
          have hlin : α i * t + β i = a i.castSucc * pt.1 + b i.castSucc * pt.2 - c i.castSucc := by
            rw [← hx_eq, ← hy_eq]; dsimp [α, β]; ring
          rw [hlin]
          exact hpt i
        exact le_trans (Finset.card_le_card hsub) (card_signVec_1d N α β)
      have hfib_le1 : ∀ s₀ ∈ S_prev, s₀ ∉ S_zero →
          (S_full.filter (fun s => proj s = s₀)).card ≤ 1 := by
        intro s₀ _ hnotz
        rw [Finset.card_le_one]
        intro s₁ h1 s₂ h2
        have hp1 : proj s₁ = s₀ := (Finset.mem_filter.mp h1).2
        have hp2 : proj s₂ = s₀ := (Finset.mem_filter.mp h2).2
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 with ⟨pt₁, hpt₁⟩
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 with ⟨pt₂, hpt₂⟩
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun (hp1.trans hp2.symm) j) i
        by_contra hdiff
        set v₁ := aN * pt₁.1 + bN * pt₁.2 - cN
        set v₂ := aN * pt₂.1 + bN * pt₂.2 - cN
        have hv1 : v₁ ≠ 0 := by
          intro hv0
          apply hnotz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨pt₁, fun j => by rw [hpt₁ j.castSucc]; exact congrFun hp1 j, hv0⟩⟩
        have hv2 : v₂ ≠ 0 := by
          intro hv0
          apply hnotz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨pt₂, fun j => by rw [hpt₂ j.castSucc]; exact congrFun hp2 j, hv0⟩⟩
        have hcdiff : compare v₁ 0 ≠ compare v₂ 0 := by
          have e1 : compare v₁ 0 = s₁ (Fin.last N) := hpt₁ (Fin.last N)
          have e2 : compare v₂ 0 = s₂ (Fin.last N) := hpt₂ (Fin.last N)
          rw [e1, e2]; exact hdiff
        rcases exists_convex_zero hv1 hv2 hcdiff with ⟨w, hw0, hw1, hzero⟩
        set pt_mid : ℝ × ℝ := ((1 - w) * pt₁.1 + w * pt₂.1, (1 - w) * pt₁.2 + w * pt₂.2)
        apply hnotz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨pt_mid, ?_, ?_⟩⟩
        · intro j
          have h1j : compare (a j.castSucc * pt₁.1 + b j.castSucc * pt₁.2 - c j.castSucc) 0 = s₀ j := by
            rw [hpt₁ j.castSucc]; exact congrFun hp1 j
          have h2j : compare (a j.castSucc * pt₂.1 + b j.castSucc * pt₂.2 - c j.castSucc) 0 = s₀ j := by
            rw [hpt₂ j.castSucc]; exact congrFun hp2 j
          have hlin : a j.castSucc * pt_mid.1 + b j.castSucc * pt_mid.2 - c j.castSucc =
              (1 - w) * (a j.castSucc * pt₁.1 + b j.castSucc * pt₁.2 - c j.castSucc) +
              w * (a j.castSucc * pt₂.1 + b j.castSucc * pt₂.2 - c j.castSucc) := by
            dsimp [pt_mid]; ring
          rw [hlin, compare_convex_eq (by linarith) hw0 (h1j.trans h2j.symm), h1j]
        · have hlin : aN * pt_mid.1 + bN * pt_mid.2 - cN = (1 - w) * v₁ + w * v₂ := by
            dsimp [pt_mid, v₁, v₂]; ring
          linarith
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ s₀ ∈ S_prev, (S_full.filter (fun s => proj s = s₀)).card
          ≤ ∑ s₀ ∈ S_prev, (1 + if s₀ ∈ S_zero then 2 else 0) := by
            refine Finset.sum_le_sum (fun s₀ hs₀ => ?_)
            by_cases h : s₀ ∈ S_zero
            · simp only [h, ↓reduceIte]; exact hfib_le3 s₀
            · simp only [h, ↓reduceIte, add_zero]; exact hfib_le1 s₀ hs₀ h
        _ = S_prev.card + ∑ s₀ ∈ S_prev, (if s₀ ∈ S_zero then 2 else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ = S_prev.card + 2 * (S_prev.filter (fun s₀ => s₀ ∈ S_zero)).card := by
            congr 1
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ S_prev.card + 2 * S_zero.card := by
            have hle : (S_prev.filter (fun s₀ => s₀ ∈ S_zero)).card ≤ S_zero.card :=
              Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
            omega
        _ ≤ (1 + 2 * N ^ 2) + 2 * (2 * N + 1) := by omega
        _ = 1 + 2 * (N + 1) ^ 2 := by ring

/-! ### Section 4: Lemma 5.2 (Geometric Discretization via Line Arrangements) -/

private lemma tile_nonempty {d : ℕ} (hd : d = 1 ∨ d = 2) {p : ℝ} {i : ℕ} :
    Nonempty (Tile d p i) := by
  have hpos : 0 < 2 ^ bandExp p i := by positivity
  refine ⟨⟨⟨i, Nat.lt_succ_self i⟩, ⟨0, hpos⟩, ⟨0, hpos⟩, ?_⟩⟩
  unfold TileValid
  rcases hd with rfl | rfl
  · simp
  · simp only [show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte, lt_irrefl, Nat.cast_zero, zero_add, one_mul]
    refine ⟨trivial, ?_⟩
    unfold tileSide bandPt
    simp only [lt_irrefl, ↓reduceIte]
    have hle : (-(bandExp p i : ℤ)) ≤ 0 := by omega
    calc (2 : ℝ) ^ (-(bandExp p i : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
      _ = 1 := by norm_num

private lemma slotHeader_sum_le_totalTileCount {d : ℕ} (hd : d = 1 ∨ d = 2) {p : ℝ} {m : ℕ} :
    ∑ i ∈ Finset.Icc 1 m, (i + 1) ≤ totalTileCount d p m := by
  unfold totalTileCount
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hne : Nonempty (Tile d p i) := tile_nonempty hd
  have h1 : 1 ≤ Nat.card (Tile d p i) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  nlinarith

private lemma sigma_fin_eq {n : ℕ} {α : Type*} {r₁ r₂ : Fin (n + 1)}
    {f₁ : Fin r₁.1 → α} {f₂ : Fin r₂.1 → α}
    (h : (⟨r₁, f₁⟩ : Σ r : Fin (n + 1), Fin r.1 → α) = ⟨r₂, f₂⟩) :
    ∃ hr : r₁.1 = r₂.1, ∀ i : Fin r₁.1, f₁ i = f₂ (Fin.cast hr i) := by
  cases h
  exact ⟨rfl, fun _ => rfl⟩

private lemma slotHeader_eq_vals {m : ℕ} {a₁ a₂ : Finset.Icc 1 m}
    {b₁ : Fin (a₁.1 + 1)} {b₂ : Fin (a₂.1 + 1)}
    (h : (⟨a₁, b₁⟩ : Σ i : Finset.Icc 1 m, Fin (i.1 + 1)) = ⟨a₂, b₂⟩) :
    a₁.1 = a₂.1 ∧ b₁.1 = b₂.1 := by
  cases h
  exact ⟨rfl, rfl⟩

/-- If two reals agree on `compare · (r * 2^{-E})` for all `0 ≤ r ≤ 2^E`, then they have the same
`gridCoord e` for every `e ≤ E`. -/
private lemma gridCoord_eq_of_compare_eq {E e : ℕ} (heE : e ≤ E) {u v : ℝ}
    (hcmp : ∀ r : Fin (2 ^ E + 1),
      compare u ((r.1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹) =
      compare v ((r.1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹)) :
    gridCoord e u = gridCoord e v := by
  have h2E_pos : (0 : ℝ) < (2 ^ E : ℕ) := by positivity
  have h2e_pos : (0 : ℝ) < (2 ^ e : ℕ) := by positivity
  have hlt_iff : ∀ r : Fin (2 ^ E + 1),
      u < (r.1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹ ↔ v < (r.1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹ := by
    intro r
    rw [← compare_lt_iff_lt, hcmp r, compare_lt_iff_lt]
  have hle_iff : ∀ r : Fin (2 ^ E + 1),
      (r.1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹ ≤ u ↔ (r.1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹ ≤ v := by
    intro r
    rw [← not_lt, ← not_lt, hlt_iff r]
  have hpow_mul : ∀ m : ℕ, m ≤ 2 ^ e →
      ((m * 2 ^ (E - e) : ℕ) : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹ = (m : ℝ) * ((2 ^ e : ℕ) : ℝ)⁻¹ := by
    intro m _
    have hE : 2 ^ E = 2 ^ e * 2 ^ (E - e) := by rw [← pow_add, Nat.add_sub_of_le heE]
    rw [hE]
    push_cast
    field_simp [h2e_pos.ne', (show ((2 : ℝ) ^ (E - e)) ≠ 0 by positivity)]
  have hm_lt : ∀ m : ℕ, m ≤ 2 ^ e →
      (u * (2 : ℝ) ^ e < (m : ℝ) ↔ v * (2 : ℝ) ^ e < (m : ℝ)) := by
    intro m hm
    have hidx : m * 2 ^ (E - e) < 2 ^ E + 1 := by
      have hE : 2 ^ E = 2 ^ e * 2 ^ (E - e) := by rw [← pow_add, Nat.add_sub_of_le heE]
      have : m * 2 ^ (E - e) ≤ 2 ^ e * 2 ^ (E - e) := Nat.mul_le_mul_right _ hm
      omega
    have h1 := hlt_iff ⟨m * 2 ^ (E - e), hidx⟩
    rw [hpow_mul m hm] at h1
    have h2e_r : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    have hcast : ((2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ e := by norm_cast
    rw [hcast] at h1
    rw [← lt_mul_inv_iff₀ h2e_r, ← lt_mul_inv_iff₀ h2e_r]
    exact h1
  unfold gridCoord
  by_cases hu0 : u < 0
  · have hv0 : v < 0 := by
      have := (hlt_iff ⟨0, Nat.zero_lt_succ _⟩).mp (by simpa using hu0)
      simpa using this
    have h1 : ⌊u * (2 : ℝ) ^ e⌋ < 0 := Int.floor_lt.mpr (by
      have : u * (2 : ℝ) ^ e < 0 := mul_neg_of_neg_of_pos hu0 (by positivity)
      simpa using this)
    have h2 : ⌊v * (2 : ℝ) ^ e⌋ < 0 := Int.floor_lt.mpr (by
      have : v * (2 : ℝ) ^ e < 0 := mul_neg_of_neg_of_pos hv0 (by positivity)
      simpa using this)
    have ht1 : Int.toNat ⌊u * (2 : ℝ) ^ e⌋ = 0 := Int.toNat_of_nonpos h1.le
    have ht2 : Int.toNat ⌊v * (2 : ℝ) ^ e⌋ = 0 := Int.toNat_of_nonpos h2.le
    rw [ht1, ht2]
  · push Not at hu0
    have hv0 : 0 ≤ v := by
      have := (hle_iff ⟨0, Nat.zero_lt_succ _⟩).mp (by simpa using hu0)
      simpa using this
    by_cases hu1 : 1 ≤ u
    · have hv1 : 1 ≤ v := by
        have hself : ((2 ^ E : ℕ) : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹ = 1 :=
          mul_inv_cancel₀ h2E_pos.ne'
        have := (hle_iff ⟨2 ^ E, Nat.lt_succ_self _⟩).mp (by simpa [hself] using hu1)
        simpa [hself] using this
      have h1 : (2 ^ e : ℕ) ≤ Int.toNat ⌊u * (2 : ℝ) ^ e⌋ := by
        have hfl : ((2 ^ e : ℕ) : ℤ) ≤ ⌊u * (2 : ℝ) ^ e⌋ :=
          Int.le_floor.mpr (by push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ e by positivity])
        omega
      have h2 : (2 ^ e : ℕ) ≤ Int.toNat ⌊v * (2 : ℝ) ^ e⌋ := by
        have hfl : ((2 ^ e : ℕ) : ℤ) ≤ ⌊v * (2 : ℝ) ^ e⌋ :=
          Int.le_floor.mpr (by push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ e by positivity])
        omega
      omega
    · push Not at hu1
      have hv1 : v < 1 := by
        have hself : ((2 ^ E : ℕ) : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹ = 1 :=
          mul_inv_cancel₀ h2E_pos.ne'
        have := (hlt_iff ⟨2 ^ E, Nat.lt_succ_self _⟩).mp (by simpa [hself] using hu1)
        simpa [hself] using this
      have hfl_u_nn : 0 ≤ ⌊u * (2 : ℝ) ^ e⌋ := Int.floor_nonneg.mpr (by positivity)
      have hfl_v_nn : 0 ≤ ⌊v * (2 : ℝ) ^ e⌋ := Int.floor_nonneg.mpr (by positivity)
      have hnu : Int.toNat ⌊u * (2 : ℝ) ^ e⌋ < 2 ^ e := by
        have hlt : ⌊u * (2 : ℝ) ^ e⌋ < (2 ^ e : ℕ) :=
          Int.floor_lt.mpr (by push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ e by positivity])
        omega
      have hnv : Int.toNat ⌊v * (2 : ℝ) ^ e⌋ < 2 ^ e := by
        have hlt : ⌊v * (2 : ℝ) ^ e⌋ < (2 ^ e : ℕ) :=
          Int.floor_lt.mpr (by push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ e by positivity])
        omega
      have hfl_eq : Int.toNat ⌊u * (2 : ℝ) ^ e⌋ = Int.toNat ⌊v * (2 : ℝ) ^ e⌋ := by
        set nu := Int.toNat ⌊u * (2 : ℝ) ^ e⌋
        set nv := Int.toNat ⌊v * (2 : ℝ) ^ e⌋
        have hu_lt : u * (2 : ℝ) ^ e < ((nu + 1 : ℕ) : ℝ) := by
          have := Int.lt_floor_add_one (u * (2 : ℝ) ^ e)
          have hcast : (nu : ℝ) = (⌊u * (2 : ℝ) ^ e⌋ : ℝ) := by
            dsimp [nu]; exact_mod_cast Int.toNat_of_nonneg hfl_u_nn
          push_cast; linarith
        have hv_lt : v * (2 : ℝ) ^ e < ((nv + 1 : ℕ) : ℝ) := by
          have := Int.lt_floor_add_one (v * (2 : ℝ) ^ e)
          have hcast : (nv : ℝ) = (⌊v * (2 : ℝ) ^ e⌋ : ℝ) := by
            dsimp [nv]; exact_mod_cast Int.toNat_of_nonneg hfl_v_nn
          push_cast; linarith
        have hv_lt_nu : v * (2 : ℝ) ^ e < ((nu + 1 : ℕ) : ℝ) :=
          (hm_lt (nu + 1) (by omega)).mp hu_lt
        have hu_lt_nv : u * (2 : ℝ) ^ e < ((nv + 1 : ℕ) : ℝ) :=
          (hm_lt (nv + 1) (by omega)).mpr hv_lt
        have h1 : ⌊v * (2 : ℝ) ^ e⌋ < ((nu + 1 : ℕ) : ℤ) :=
          Int.floor_lt.mpr (by exact_mod_cast hv_lt_nu)
        have h2 : ⌊u * (2 : ℝ) ^ e⌋ < ((nv + 1 : ℕ) : ℤ) :=
          Int.floor_lt.mpr (by exact_mod_cast hu_lt_nv)
        omega
      rw [hfl_eq]

/-- If two points `u, v ∈ ℝ^d` have the exact same comparisons against the `2^{-E}`-mesh in every
coordinate, then `densityF` at any template `i`, depth `s` whose mesh is no finer than `2^{-E}`
gives the exact same value at `u` and `v`. -/
private lemma densityF_eq_of_compare_eq
    {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {E i P0_i s : ℕ}
    (hband : bandExp p i ≤ E) (hrho : rhoExp p i P0_i s ≤ E)
    (ω_i : StageSampleSpace d p i P0_i)
    {u v : Euc d}
    (hcmp : ∀ (j : Fin d) (r : Fin (2 ^ E + 1)),
      compare (u j) ((r.1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹) =
      compare (v j) ((r.1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹)) :
    densityF d p i P0_i ω_i s u = densityF d p i P0_i ω_i s v := by
  have h2E_pos : (0 : ℝ) < (2 ^ E : ℕ) := by positivity
  have hlt_iff : ∀ (j : Fin d) (r : Fin (2 ^ E + 1)),
      u j < (r.1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹ ↔ v j < (r.1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹ := fun j r => by
    rw [← compare_lt_iff_lt, hcmp j r, compare_lt_iff_lt]
  have hgt_iff : ∀ (j : Fin d) (r : Fin (2 ^ E + 1)),
      (r.1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹ < u j ↔ (r.1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹ < v j := fun j r => by
    rw [← compare_gt_iff_gt, hcmp j r, compare_gt_iff_gt]
  have hQ_iff : u ∈ unitCube d ↔ v ∈ unitCube d := by
    have hself : ((2 ^ E : ℕ) : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ h2E_pos.ne'
    constructor <;> intro h j _
    · have hj : 0 < u j ∧ u j < 1 := h j (Set.mem_univ j)
      exact ⟨by simpa using (hgt_iff j ⟨0, Nat.zero_lt_succ _⟩).mp (by simpa using hj.1),
             by simpa [hself] using (hlt_iff j ⟨2 ^ E, Nat.lt_succ_self _⟩).mp (by simpa [hself] using hj.2)⟩
    · have hj : 0 < v j ∧ v j < 1 := h j (Set.mem_univ j)
      exact ⟨by simpa using (hgt_iff j ⟨0, Nat.zero_lt_succ _⟩).mpr (by simpa using hj.1),
             by simpa [hself] using (hlt_iff j ⟨2 ^ E, Nat.lt_succ_self _⟩).mpr (by simpa [hself] using hj.2)⟩
  have hbandPt_eq : ∀ a ≤ i, ∃ r : Fin (2 ^ E + 1),
      bandPt p a = (r.1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹ := by
    intro a hai
    have haE : bandExp p a ≤ E := le_trans (bandExp_mono hp hai) hband
    have hr_lt : 2 ^ (E - bandExp p a) < 2 ^ E + 1 := by
      have : 2 ^ (E - bandExp p a) ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (Nat.sub_le E _)
      omega
    refine ⟨⟨2 ^ (E - bandExp p a), hr_lt⟩, ?_⟩
    unfold bandPt
    dsimp only
    rw [zpow_neg, zpow_natCast]
    have hE : 2 ^ E = 2 ^ bandExp p a * 2 ^ (E - bandExp p a) := by
      rw [← pow_add, Nat.add_sub_of_le haE]
    rw [hE]
    push_cast
    field_simp [show (2 : ℝ) ^ bandExp p a ≠ 0 by positivity,
      show (2 : ℝ) ^ (E - bandExp p a) ≠ 0 by positivity]
  have hband_iff : ∀ a ≤ i, u ∈ bandSet d p i a ↔ v ∈ bandSet d p i a := by
    intro a hai
    unfold bandSet bandInterval
    simp only [Set.mem_ofPred_eq]
    refine and_congr hQ_iff ?_
    by_cases ha : a < i
    · simp only [ha, ↓reduceIte, Set.mem_Ioo]
      rcases hbandPt_eq (a + 1) (by omega) with ⟨r₁, hr₁⟩
      rcases hbandPt_eq a hai with ⟨r₂, hr₂⟩
      rw [hr₁, hr₂]
      exact and_congr (hgt_iff 0 r₁) (hlt_iff 0 r₂)
    · simp only [ha, ↓reduceIte, Set.mem_Ioo]
      rcases hbandPt_eq i le_rfl with ⟨r₂, hr₂⟩
      rw [hr₂]
      exact and_congr (by simpa using hgt_iff 0 ⟨0, Nat.zero_lt_succ _⟩) (hlt_iff 0 r₂)
  have hgc : ∀ (e : ℕ), e ≤ E → ∀ j : Fin d, gridCoord e (u j) = gridCoord e (v j) :=
    fun e he j => gridCoord_eq_of_compare_eq he (hcmp j)
  induction s with
  | zero =>
    unfold densityF profileW
    have hex : (∃ a ≤ i, u ∈ bandSet d p i a) ↔ (∃ a ≤ i, v ∈ bandSet d p i a) :=
      exists_congr (fun a => and_congr_right (fun hai => hband_iff a hai))
    by_cases hu : ∃ a ≤ i, u ∈ bandSet d p i a
    · have hv : ∃ a ≤ i, v ∈ bandSet d p i a := hex.mp hu
      simp only [hu, hv, ↓reduceDIte]
      congr 1
      have hfind : Nat.find hu = Nat.find hv := by
        apply Nat.find_congr'
        intro a; exact and_congr_right (fun hai => hband_iff a hai)
      rw [hfind]
    · have hv : ¬ ∃ a ≤ i, v ∈ bandSet d p i a := fun h => hu (hex.mpr h)
      simp only [hu, hv, ↓reduceDIte]
  | succ s ih =>
    have hih := ih (le_trans (rhoExp_mono (Nat.le_succ s)) hrho)
    unfold densityF
    by_cases hs : s < i
    · simp only [hs, ↓reduceDIte]
      have hex : (∃ a ≤ i, u ∈ bandSet d p i a) ↔ (∃ a ≤ i, v ∈ bandSet d p i a) :=
        exists_congr (fun a => and_congr_right (fun hai => hband_iff a hai))
      by_cases hu : ∃ a ≤ i, u ∈ bandSet d p i a
      · have hv : ∃ a ≤ i, v ∈ bandSet d p i a := hex.mp hu
        simp only [hu, hv, ↓reduceDIte]
        have hfind : Nat.find hu = Nat.find hv := by
          apply Nat.find_congr'
          intro a; exact and_congr_right (fun hai => hband_iff a hai)
        rw [hfind]
        by_cases hle : s + 1 ≤ Nat.find hv
        · simp only [hle, ↓reduceIte]; exact hih
        · simp only [hle, ↓reduceIte]
          have hbit : bitAt d p i P0_i ω_i ⟨s, hs⟩ u = bitAt d p i P0_i ω_i ⟨s, hs⟩ v := by
            have he_prev : rhoExp p i P0_i (s + 1 - 1) ≤ E :=
              le_trans (rhoExp_mono (Nat.sub_le (s + 1) 1)) hrho
            have hpid : parentIdx d p i P0_i (s + 1) u = parentIdx d p i P0_i (s + 1) v := by
              unfold parentIdx
              by_cases hd1 : d = 1
              · simp only [hd1, ↓reduceDIte]; ext; exact hgc _ he_prev 0
              · simp only [hd1, ↓reduceDIte]; ext; simp only [hgc _ he_prev 0]
                by_cases h1d : 1 < d
                · simp only [h1d, ↓reduceDIte, hgc _ he_prev ⟨1, h1d⟩]
                · simp only [h1d, ↓reduceDIte]
            have hwp : localWordAndPos d p i P0_i (s + 1) u = localWordAndPos d p i P0_i (s + 1) v := by
              unfold localWordAndPos
              by_cases hd1 : d = 1
              · simp only [hd1, ↓reduceIte, hgc _ hrho 0]
              · simp only [hd1, ↓reduceIte, hgc _ hrho 0]
                by_cases h1d : 1 < d
                · simp only [h1d, ↓reduceDIte, hgc _ hrho ⟨1, h1d⟩]
                · simp only [h1d, ↓reduceDIte]
            unfold bitAt
            have hfun : ∀ (p₁ p₂ : Fin (numParents d p i P0_i (s + 1)))
                (wp₁ wp₂ : Fin (wordsPerParent d p i P0_i (s + 1)) × Fin 4),
                p₁ = p₂ → wp₁ = wp₂ →
                (oddWordOfFin8 ⟨(ω_i ⟨s, hs⟩ p₁ wp₁.1).val % 8, Nat.mod_lt _ (by decide)⟩).1 wp₁.2 =
                (oddWordOfFin8 ⟨(ω_i ⟨s, hs⟩ p₂ wp₂.1).val % 8, Nat.mod_lt _ (by decide)⟩).1 wp₂.2 := by
              rintro p₁ _ wp₁ _ rfl rfl; rfl
            exact hfun _ _ _ _ hpid hwp
          rw [hbit, hih]
      · have hv : ¬ ∃ a ≤ i, v ∈ bandSet d p i a := fun h => hu (hex.mpr h)
        simp only [hu, hv, ↓reduceDIte]
    · simp only [hs, ↓reduceDIte]; exact hih

/-- Strip volume bound: if two reals `y₁, y₂` have the exact same comparisons against the
`R⁻³`-mesh `{q / R³ : 0 ≤ q ≤ R³}`, then the strip `{x ∈ Q : min y₁ y₂ ≤ x j ≤ max y₁ y₂}` has
volume at most `R⁻³`. -/
private lemma strip_volume_le {d : ℕ} {R : ℕ} (hR : 1 ≤ R) (j : Fin d) {y₁ y₂ : ℝ}
    (hcmp : ∀ q : Fin (R ^ 3 + 1),
      compare (y₁ - (q.1 : ℝ) * ((R : ℝ)⁻¹) ^ 3) 0 =
      compare (y₂ - (q.1 : ℝ) * ((R : ℝ)⁻¹) ^ 3) 0) :
    volume {x ∈ unitCube d | min y₁ y₂ ≤ x j ∧ x j ≤ max y₁ y₂} ≤
      ENNReal.ofReal (((R : ℝ)⁻¹) ^ 3) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  set step : ℝ := ((R : ℝ)⁻¹) ^ 3
  have hstep_pos : 0 < step := by dsimp [step]; positivity
  have hR3_step : (R : ℝ) ^ 3 * step = 1 := by
    dsimp [step]; field_simp [hR_pos.ne']
  have hlt_iff : ∀ q : Fin (R ^ 3 + 1),
      y₁ < (q.1 : ℝ) * step ↔ y₂ < (q.1 : ℝ) * step := by
    intro q
    have h1 : y₁ - (q.1 : ℝ) * step < 0 ↔ y₂ - (q.1 : ℝ) * step < 0 := by
      rw [← compare_lt_iff_lt, hcmp q, compare_lt_iff_lt]
    constructor
    · intro h; have := h1.mp (by linarith); linarith
    · intro h; have := h1.mpr (by linarith); linarith
  have hle_iff : ∀ q : Fin (R ^ 3 + 1),
      (q.1 : ℝ) * step ≤ y₁ ↔ (q.1 : ℝ) * step ≤ y₂ := by
    intro q
    rw [← not_lt, ← not_lt, hlt_iff q]
  have hgt_iff : ∀ q : Fin (R ^ 3 + 1),
      (q.1 : ℝ) * step < y₁ ↔ (q.1 : ℝ) * step < y₂ := by
    intro q
    have h1 : 0 < y₁ - (q.1 : ℝ) * step ↔ 0 < y₂ - (q.1 : ℝ) * step := by
      rw [← compare_gt_iff_gt, hcmp q, compare_gt_iff_gt]
    constructor
    · intro h; have := h1.mp (by linarith); linarith
    · intro h; have := h1.mpr (by linarith); linarith
  by_cases hy0 : y₁ ≤ 0
  · have hy2 : y₂ ≤ 0 := by
      by_contra h; push Not at h
      have := (hgt_iff ⟨0, Nat.zero_lt_succ _⟩).mpr (by simpa using h)
      simp at this; linarith
    have hempty : {x ∈ unitCube d | min y₁ y₂ ≤ x j ∧ x j ≤ max y₁ y₂} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxQ, _, hhi⟩
      have hj : 0 < x j ∧ x j < 1 := hxQ j (Set.mem_univ j)
      have : max y₁ y₂ ≤ 0 := max_le hy0 hy2
      linarith
    rw [hempty, measure_empty]; exact bot_le
  push Not at hy0
  have hy2_0 : 0 < y₂ := by
    have := (hgt_iff ⟨0, Nat.zero_lt_succ _⟩).mp (by simpa using hy0)
    simpa using this
  by_cases hy1 : 1 ≤ y₁
  · have hy2 : 1 ≤ y₂ := by
      have harg : ((⟨R ^ 3, Nat.lt_succ_self _⟩ : Fin (R ^ 3 + 1)).1 : ℝ) * step = 1 := by
        simpa using hR3_step
      have h1 := (hle_iff ⟨R ^ 3, Nat.lt_succ_self _⟩).mp (by rwa [harg])
      rwa [harg] at h1
    have hempty : {x ∈ unitCube d | min y₁ y₂ ≤ x j ∧ x j ≤ max y₁ y₂} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxQ, hlo, _⟩
      have hj : 0 < x j ∧ x j < 1 := hxQ j (Set.mem_univ j)
      have : 1 ≤ min y₁ y₂ := le_min hy1 hy2
      linarith
    rw [hempty, measure_empty]; exact bot_le
  push Not at hy1
  have hy2_1 : y₂ < 1 := by
    have harg : ((⟨R ^ 3, Nat.lt_succ_self _⟩ : Fin (R ^ 3 + 1)).1 : ℝ) * step = 1 := by
      simpa using hR3_step
    have h1 := (hlt_iff ⟨R ^ 3, Nat.lt_succ_self _⟩).mp (by rwa [harg])
    rwa [harg] at h1
  set q₀ : ℕ := Int.toNat ⌊y₁ * (R : ℝ) ^ 3⌋
  have hfl_nn : 0 ≤ ⌊y₁ * (R : ℝ) ^ 3⌋ := Int.floor_nonneg.mpr (by positivity)
  have hq0_lt : q₀ < R ^ 3 := by
    have hlt : ⌊y₁ * (R : ℝ) ^ 3⌋ < (R ^ 3 : ℕ) :=
      Int.floor_lt.mpr (by push_cast; nlinarith [show (0 : ℝ) < (R : ℝ) ^ 3 by positivity])
    omega
  have hq0_cast : (q₀ : ℝ) = (⌊y₁ * (R : ℝ) ^ 3⌋ : ℝ) := by
    dsimp [q₀]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
  have hinv_eq : step = ((R : ℝ) ^ 3)⁻¹ := by dsimp [step]; rw [inv_pow]
  have hy1_lo : (q₀ : ℝ) * step ≤ y₁ := by
    rw [hq0_cast, hinv_eq, mul_inv_le_iff₀ (by positivity)]
    exact Int.floor_le _
  have hy1_hi : y₁ < ((q₀ + 1 : ℕ) : ℝ) * step := by
    rw [Nat.cast_add, Nat.cast_one, hq0_cast, hinv_eq, lt_mul_inv_iff₀ (by positivity)]
    exact Int.lt_floor_add_one _
  have hy2_lo : (q₀ : ℝ) * step ≤ y₂ :=
    (hle_iff ⟨q₀, by omega⟩).mp hy1_lo
  have hy2_hi : y₂ < ((q₀ + 1 : ℕ) : ℝ) * step :=
    (hlt_iff ⟨q₀ + 1, by omega⟩).mp hy1_hi
  have hwidth : max y₁ y₂ - min y₁ y₂ ≤ step := by
    have hlo : (q₀ : ℝ) * step ≤ min y₁ y₂ := le_min hy1_lo hy2_lo
    have hhi : max y₁ y₂ ≤ ((q₀ + 1 : ℕ) : ℝ) * step := max_le hy1_hi.le hy2_hi.le
    push_cast at hhi
    linarith
  set box : Set (Euc d) := Set.pi Set.univ (fun l : Fin d =>
    if l = j then Set.Icc (min y₁ y₂) (max y₁ y₂) else Set.Ioo (0 : ℝ) 1)
  have hsub : {x ∈ unitCube d | min y₁ y₂ ≤ x j ∧ x j ≤ max y₁ y₂} ⊆ box := by
    intro x hx l _
    by_cases hlj : l = j
    · subst hlj; simp only [↓reduceIte]; exact hx.2
    · simp only [hlj, ↓reduceIte]; exact hx.1 l (Set.mem_univ l)
  have hvol_box : volume box = ENNReal.ofReal (max y₁ y₂ - min y₁ y₂) := by
    dsimp only [box]
    change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) _ = _
    rw [Measure.pi_pi]
    have hprod : ∏ l : Fin d, volume (if l = j then Set.Icc (min y₁ y₂) (max y₁ y₂) else Set.Ioo (0 : ℝ) 1) =
        volume (Set.Icc (min y₁ y₂) (max y₁ y₂)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte]
      have hrest : ∏ l ∈ Finset.univ.erase j,
          volume (if l = j then Set.Icc (min y₁ y₂) (max y₁ y₂) else Set.Ioo (0 : ℝ) 1) = 1 := by
        refine Finset.prod_eq_one (fun l hl => ?_)
        have hne : l ≠ j := Finset.ne_of_mem_erase hl
        simp [hne, Real.volume_Ioo]
      rw [hrest, mul_one]
    rw [hprod, Real.volume_Icc]
  calc volume {x ∈ unitCube d | min y₁ y₂ ≤ x j ∧ x j ≤ max y₁ y₂}
      ≤ volume box := measure_mono hsub
    _ = ENNReal.ofReal (max y₁ y₂ - min y₁ y₂) := hvol_box
    _ ≤ ENNReal.ofReal step := ENNReal.ofReal_le_ofReal hwidth

/-- Deterministic configuration integral difference bound for two `NormConfig`s sharing the same
combinatorial sign record. -/
private lemma configIntegral_sub_le_of_same_record
    {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p)
    {m P0 : ℕ} {k : Fin m} (hP0 : 2 ≤ P0)
    (prev : (i : ℕ) → 1 ≤ i → i < m → StageRealization d p i)
    (hrefine : ∀ (i : ℕ) (hi1 : 1 ≤ i) (him : i < m),
      meshRho p m P0 (k.1 + 1) ≤ meshRho p i (prev i hi1 him).P0 i)
    (cfg rep : NormConfig d p m P0 (k.1 + 1))
    (hr_eq : cfg.r_len = rep.r_len)
    (htmpl_eq : ∀ i : Fin cfg.r_len, cfg.tmpl i = rep.tmpl (Fin.cast hr_eq i))
    (hdepth_eq : ∀ i : Fin cfg.r_len, cfg.depth i = rep.depth (Fin.cast hr_eq i))
    (hhom_sign : ∀ (i : Fin cfg.r_len) (j : Fin d)
      (r : Fin (2 ^ rhoExp p m P0 (k.1 + 1) + 1))
      (q : Fin ((2 ^ rhoExp p m P0 (k.1 + 1)) ^ 3 + 1)),
      compare (((cfg.hom i).b j + (cfg.hom i).L * ((r.1 : ℝ) * meshRho p m P0 (k.1 + 1))) -
        (q.1 : ℝ) * (meshRho p m P0 (k.1 + 1)) ^ 3) 0 =
      compare (((rep.hom (Fin.cast hr_eq i)).b j +
        (rep.hom (Fin.cast hr_eq i)).L * ((r.1 : ℝ) * meshRho p m P0 (k.1 + 1))) -
        (q.1 : ℝ) * (meshRho p m P0 (k.1 + 1)) ^ 3) 0)
    (haJ_sign : ∀ (j : Fin d) (q : Fin ((2 ^ rhoExp p m P0 (k.1 + 1)) ^ 3 + 1)),
      compare (cfg.aJ j - (q.1 : ℝ) * (meshRho p m P0 (k.1 + 1)) ^ 3) 0 =
      compare (rep.aJ j - (q.1 : ℝ) * (meshRho p m P0 (k.1 + 1)) ^ 3) 0)
    (hbJ_sign : ∀ (j : Fin d) (q : Fin ((2 ^ rhoExp p m P0 (k.1 + 1)) ^ 3 + 1)),
      compare (cfg.bJ j - (q.1 : ℝ) * (meshRho p m P0 (k.1 + 1)) ^ 3) 0 =
      compare (rep.bJ j - (q.1 : ℝ) * (meshRho p m P0 (k.1 + 1)) ^ 3) 0)
    (ω : StageSampleSpace d p m P0) :
    |configIntegral prev cfg ω - configIntegral prev rep ω| ≤
      discError d p m P0 (k.1 + 1) := by
  set n := momentExp p
  set E := rhoExp p m P0 (k.1 + 1)
  set R : ℕ := 2 ^ E
  have hE16 : 16 ≤ E := rhoExp_ge_sixteen (Nat.succ_le_succ (Nat.zero_le _)) hP0
  have hR_ge1 : 1 ≤ R := Nat.one_le_pow E 2 (by decide)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  set ρ : ℝ := meshRho p m P0 (k.1 + 1)
  have hρ_pos : 0 < ρ := meshRho_pos p m P0 (k.1 + 1)
  have hρ_eq : ρ = (R : ℝ)⁻¹ := meshRho_eq_inv_pow p m P0 (k.1 + 1)
  have hρ_le1 : ρ ≤ 1 := meshRho_le_one p m P0 (k.1 + 1)
  let cutStrip : Fin cfg.r_len × Fin d × Fin (R + 1) → Set (Euc d) := fun ⟨i, j, r⟩ =>
    let y₁ := (cfg.hom i).b j + (cfg.hom i).L * ((r.1 : ℝ) * ρ)
    let y₂ := (rep.hom (Fin.cast hr_eq i)).b j + (rep.hom (Fin.cast hr_eq i)).L * ((r.1 : ℝ) * ρ)
    {x ∈ unitCube d | min y₁ y₂ ≤ x j ∧ x j ≤ max y₁ y₂}
  let aStrip : Fin d → Set (Euc d) := fun j =>
    {x ∈ unitCube d | min (cfg.aJ j) (rep.aJ j) ≤ x j ∧ x j ≤ max (cfg.aJ j) (rep.aJ j)}
  let bStrip : Fin d → Set (Euc d) := fun j =>
    {x ∈ unitCube d | min (cfg.bJ j) (rep.bJ j) ≤ x j ∧ x j ≤ max (cfg.bJ j) (rep.bJ j)}
  set BadStrips : Set (Euc d) :=
    (⋃ idx : Fin cfg.r_len × Fin d × Fin (R + 1), cutStrip idx) ∪
    ((⋃ j : Fin d, aStrip j) ∪ (⋃ j : Fin d, bStrip j))
  have hstrip_meas : ∀ (j : Fin d) (lo hi : ℝ),
      MeasurableSet {x ∈ unitCube d | lo ≤ x j ∧ x j ≤ hi} := fun j lo hi =>
    (measurableSet_unitCube d).inter
      (measurableSet_Icc.preimage (measurable_pi_apply j))
  have hBad_meas : MeasurableSet BadStrips :=
    (MeasurableSet.iUnion (fun ⟨_, j, _⟩ => hstrip_meas j _ _)).union
      ((MeasurableSet.iUnion (fun j => hstrip_meas j _ _)).union
       (MeasurableSet.iUnion (fun j => hstrip_meas j _ _)))
  have hBad_vol : volume BadStrips ≤
      ENNReal.ofReal ((2 * (d : ℝ) * ((n : ℝ) + 1)) * ρ ^ 2) := by
    have hcut_v : ∀ idx : Fin cfg.r_len × Fin d × Fin (R + 1),
        volume (cutStrip idx) ≤ ENNReal.ofReal (ρ ^ 3) := by
      intro ⟨i, j, r⟩
      rw [hρ_eq]
      exact strip_volume_le hR_ge1 j (fun q => by simpa [hρ_eq] using hhom_sign i j r q)
    have ha_v : ∀ j : Fin d, volume (aStrip j) ≤ ENNReal.ofReal (ρ ^ 3) := by
      intro j; rw [hρ_eq]
      exact strip_volume_le hR_ge1 j (fun q => by simpa [hρ_eq] using haJ_sign j q)
    have hb_v : ∀ j : Fin d, volume (bStrip j) ≤ ENNReal.ofReal (ρ ^ 3) := by
      intro j; rw [hρ_eq]
      exact strip_volume_le hR_ge1 j (fun q => by simpa [hρ_eq] using hbJ_sign j q)
    have hU1 : volume (⋃ idx : Fin cfg.r_len × Fin d × Fin (R + 1), cutStrip idx) ≤
        ((cfg.r_len * (d * (R + 1)) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ρ ^ 3) := by
      calc _ ≤ ∑ idx : Fin cfg.r_len × Fin d × Fin (R + 1), volume (cutStrip idx) :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ _idx : Fin cfg.r_len × Fin d × Fin (R + 1), ENNReal.ofReal (ρ ^ 3) :=
            Finset.sum_le_sum (fun idx _ => hcut_v idx)
        _ = _ := by simp [Finset.sum_const, Fintype.card_prod]
    have hU2 : volume (⋃ j : Fin d, aStrip j) ≤ (d : ℝ≥0∞) * ENNReal.ofReal (ρ ^ 3) := by
      calc _ ≤ ∑ j : Fin d, volume (aStrip j) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _j : Fin d, ENNReal.ofReal (ρ ^ 3) := Finset.sum_le_sum (fun j _ => ha_v j)
        _ = _ := by simp [Finset.sum_const]
    have hU3 : volume (⋃ j : Fin d, bStrip j) ≤ (d : ℝ≥0∞) * ENNReal.ofReal (ρ ^ 3) := by
      calc _ ≤ ∑ j : Fin d, volume (bStrip j) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _j : Fin d, ENNReal.ofReal (ρ ^ 3) := Finset.sum_le_sum (fun j _ => hb_v j)
        _ = _ := by simp [Finset.sum_const]
    calc volume BadStrips
        ≤ volume (⋃ idx : Fin cfg.r_len × Fin d × Fin (R + 1), cutStrip idx) +
          (volume (⋃ j : Fin d, aStrip j) + volume (⋃ j : Fin d, bStrip j)) :=
          le_trans (measure_union_le _ _) (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ ((cfg.r_len * (d * (R + 1)) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ρ ^ 3) +
          ((d : ℝ≥0∞) * ENNReal.ofReal (ρ ^ 3) + (d : ℝ≥0∞) * ENNReal.ofReal (ρ ^ 3)) :=
          add_le_add hU1 (add_le_add hU2 hU3)
      _ = ENNReal.ofReal (((cfg.r_len * (d * (R + 1)) + (d + d) : ℕ) : ℝ) * ρ ^ 3) := by
          rw [← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((2 * (d : ℝ) * ((n : ℝ) + 1)) * ρ ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hhr : (cfg.r_len : ℝ) ≤ (n : ℝ) := by exact_mod_cast cfg.hr_len
          have hR1 : ((R : ℝ) + 1) * ρ ≤ 2 := by
            rw [hρ_eq, add_mul, mul_inv_cancel₀ hR_pos.ne', one_mul]
            have : (R : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hR_ge1)
            linarith
          have hcalc : ((cfg.r_len * (d * (R + 1)) + (d + d) : ℕ) : ℝ) * ρ ^ 3 =
              ((d : ℝ) * ((cfg.r_len : ℝ) * (((R : ℝ) + 1) * ρ) + 2 * ρ)) * ρ ^ 2 := by
            push_cast; ring
          rw [hcalc]
          have hinner : (d : ℝ) * ((cfg.r_len : ℝ) * (((R : ℝ) + 1) * ρ) + 2 * ρ) ≤
              2 * (d : ℝ) * ((n : ℝ) + 1) := by
            have h1 : (cfg.r_len : ℝ) * (((R : ℝ) + 1) * ρ) ≤ (n : ℝ) * 2 :=
              mul_le_mul hhr hR1 (by positivity) (by positivity)
            have h2 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            nlinarith
          exact mul_le_mul_of_nonneg_right hinner (by positivity)
  let F_of : (c : NormConfig d p m P0 (k.1 + 1)) → Euc d → ℝ := fun c x =>
    (axisBox c.aJ c.bJ).indicator (fun y =>
      ∏ i : Fin c.r_len,
        if hlt : c.tmpl i < m then
          (c.hom i).pushFn ((prev (c.tmpl i) (c.htmpl_ge i) hlt).F (c.depth i)) y
        else
          (c.hom i).pushFn (densityF d p m P0 ω (c.depth i)) y) x
  have hF_eq_int : ∀ c : NormConfig d p m P0 (k.1 + 1),
      configIntegral prev c ω = ∫ x in unitCube d, F_of c x := by
    intro c
    unfold configIntegral
    dsimp only [F_of]
    rw [setIntegral_indicator (measurableSet_axisBox c.aJ c.bJ),
      Set.inter_eq_right.mpr c.hJQ]
  have hF_bounds : ∀ (c : NormConfig d p m P0 (k.1 + 1)) (x : Euc d),
      0 ≤ F_of c x ∧ F_of c x ≤ (2 : ℝ) ^ (m * n) := by
    intro c x
    dsimp only [F_of]
    by_cases hx : x ∈ axisBox c.aJ c.bJ
    · rw [Set.indicator_of_mem hx]
      have hfac_nn : ∀ i : Fin c.r_len, 0 ≤
          (if hlt : c.tmpl i < m then
            (c.hom i).pushFn ((prev (c.tmpl i) (c.htmpl_ge i) hlt).F (c.depth i)) x
          else
            (c.hom i).pushFn (densityF d p m P0 ω (c.depth i)) x) := by
        intro i
        split_ifs with hlt
        · unfold Homothety.pushFn StageRealization.F
          split_ifs
          · exact densityF_nonneg _ _ _ _ _ _ _
          · exact le_rfl
        · unfold Homothety.pushFn
          split_ifs
          · exact densityF_nonneg _ _ _ _ _ _ _
          · exact le_rfl
      have hfac_le : ∀ i : Fin c.r_len,
          (if hlt : c.tmpl i < m then
            (c.hom i).pushFn ((prev (c.tmpl i) (c.htmpl_ge i) hlt).F (c.depth i)) x
          else
            (c.hom i).pushFn (densityF d p m P0 ω (c.depth i)) x) ≤ (2 : ℝ) ^ m := by
        intro i
        split_ifs with hlt
        · unfold Homothety.pushFn StageRealization.F
          split_ifs
          · exact le_trans (densityF_le_pow _ _ _ _ _ (c.hdepth_le i) _)
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (c.htmpl_le i))
          · positivity
        · unfold Homothety.pushFn
          split_ifs
          · have hcm : c.tmpl i = m := by have := c.htmpl_le i; omega
            have hdm : c.depth i ≤ m := by have := c.hdepth_le i; omega
            exact densityF_le_pow _ _ _ _ _ hdm _
          · positivity
      refine ⟨Finset.prod_nonneg (fun i _ => hfac_nn i), ?_⟩
      calc _ ≤ ∏ _i : Fin c.r_len, (2 : ℝ) ^ m :=
            prod_le_prod_nonneg Finset.univ (fun i _ => hfac_nn i) (fun i _ => hfac_le i)
        _ = (2 : ℝ) ^ (m * c.r_len) := by simp [← pow_mul]
        _ ≤ (2 : ℝ) ^ (m * n) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul_left m c.hr_len)
    · rw [Set.indicator_of_notMem hx]
      exact ⟨le_rfl, by positivity⟩
  have hF_meas : ∀ c : NormConfig d p m P0 (k.1 + 1), Measurable (F_of c) := by
    intro c
    dsimp only [F_of]
    refine Measurable.indicator ?_ (measurableSet_axisBox c.aJ c.bJ)
    refine Finset.measurable_prod Finset.univ (fun i _ => ?_)
    by_cases hlt : c.tmpl i < m
    · simp only [hlt, ↓reduceDIte]
      unfold Homothety.pushFn StageRealization.F
      exact Measurable.ite ((measurableSet_unitCube d).preimage (measurable_homothety_inv (c.hom i)))
        ((measurable_densityF _ _ _ _ _ _).comp (measurable_homothety_inv (c.hom i)))
        measurable_const
    · simp only [hlt, ↓reduceDIte]
      unfold Homothety.pushFn
      exact Measurable.ite ((measurableSet_unitCube d).preimage (measurable_homothety_inv (c.hom i)))
        ((measurable_densityF _ _ _ _ _ _).comp (measurable_homothety_inv (c.hom i)))
        measurable_const
  have hQ_fin : volume (unitCube d) ≠ ⊤ := by rw [volume_unitCube]; exact ENNReal.one_ne_top
  have hF_int : ∀ c : NormConfig d p m P0 (k.1 + 1), IntegrableOn (F_of c) (unitCube d) volume :=
    fun c => Integrable.mono' (integrableOn_const (C := (2 : ℝ) ^ (m * n)) hQ_fin)
      (hF_meas c).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (hF_bounds c x).1]; exact (hF_bounds c x).2))
  have hagree : ∀ x ∈ unitCube d, x ∉ BadStrips → F_of cfg x = F_of rep x := by
    intro x hxQ hxNotBad
    have hnot_cut : ∀ (i : Fin cfg.r_len) (j : Fin d) (r : Fin (R + 1)),
        x ∉ cutStrip (i, j, r) := fun i j r h =>
      hxNotBad (Or.inl (Set.mem_iUnion.mpr ⟨(i, j, r), h⟩))
    have hnot_a : ∀ j : Fin d, x ∉ aStrip j := fun j h =>
      hxNotBad (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨j, h⟩)))
    have hnot_b : ∀ j : Fin d, x ∉ bStrip j := fun j h =>
      hxNotBad (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)))
    have hbox_iff : x ∈ axisBox cfg.aJ cfg.bJ ↔ x ∈ axisBox rep.aJ rep.bJ := by
      unfold axisBox
      simp only [Set.mem_univ_pi, Set.mem_Ioo]
      refine forall_congr' (fun j => ?_)
      have ha_out : ¬ (min (cfg.aJ j) (rep.aJ j) ≤ x j ∧ x j ≤ max (cfg.aJ j) (rep.aJ j)) :=
        fun h => hnot_a j ⟨hxQ, h⟩
      have hb_out : ¬ (min (cfg.bJ j) (rep.bJ j) ≤ x j ∧ x j ≤ max (cfg.bJ j) (rep.bJ j)) :=
        fun h => hnot_b j ⟨hxQ, h⟩
      have ha_iff : cfg.aJ j < x j ↔ rep.aJ j < x j := by
        rcases lt_or_ge (x j) (min (cfg.aJ j) (rep.aJ j)) with h | h
        · have h1 : x j < cfg.aJ j := lt_of_lt_of_le h (min_le_left _ _)
          have h2 : x j < rep.aJ j := lt_of_lt_of_le h (min_le_right _ _)
          constructor <;> intro <;> linarith
        · have hgt : max (cfg.aJ j) (rep.aJ j) < x j := by
            by_contra hle; push Not at hle; exact ha_out ⟨h, hle⟩
          have h1 : cfg.aJ j < x j := lt_of_le_of_lt (le_max_left _ _) hgt
          have h2 : rep.aJ j < x j := lt_of_le_of_lt (le_max_right _ _) hgt
          exact ⟨fun _ => h2, fun _ => h1⟩
      have hb_iff : x j < cfg.bJ j ↔ x j < rep.bJ j := by
        rcases lt_or_ge (x j) (min (cfg.bJ j) (rep.bJ j)) with h | h
        · have h1 : x j < cfg.bJ j := lt_of_lt_of_le h (min_le_left _ _)
          have h2 : x j < rep.bJ j := lt_of_lt_of_le h (min_le_right _ _)
          exact ⟨fun _ => h2, fun _ => h1⟩
        · have hgt : max (cfg.bJ j) (rep.bJ j) < x j := by
            by_contra hle; push Not at hle; exact hb_out ⟨h, hle⟩
          have h1 : cfg.bJ j < x j := lt_of_le_of_lt (le_max_left _ _) hgt
          have h2 : rep.bJ j < x j := lt_of_le_of_lt (le_max_right _ _) hgt
          constructor <;> intro <;> linarith
      exact and_congr ha_iff hb_iff
    dsimp only [F_of]
    by_cases hxJ : x ∈ axisBox cfg.aJ cfg.bJ
    · have hxJr : x ∈ axisBox rep.aJ rep.bJ := hbox_iff.mp hxJ
      rw [Set.indicator_of_mem hxJ, Set.indicator_of_mem hxJr]
      let eFin : Fin cfg.r_len ≃ Fin rep.r_len := finCongr hr_eq
      rw [← Fintype.prod_equiv eFin]
      intro i
      have heFin : eFin i = Fin.cast hr_eq i := rfl
      rw [heFin]
      set i' := Fin.cast hr_eq i
      have hcmp_inv : ∀ (j : Fin d) (r : Fin (2 ^ E + 1)),
          compare ((cfg.hom i).inv x j) ((r.1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹) =
          compare ((rep.hom i').inv x j) ((r.1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹) := by
        intro j r
        set y₁ := (cfg.hom i).b j + (cfg.hom i).L * ((r.1 : ℝ) * ρ)
        set y₂ := (rep.hom i').b j + (rep.hom i').L * ((r.1 : ℝ) * ρ)
        have hout : ¬ (min y₁ y₂ ≤ x j ∧ x j ≤ max y₁ y₂) :=
          fun h => hnot_cut i j r ⟨hxQ, h⟩
        have hL1 : 0 < (cfg.hom i).L := (cfg.hom i).hL
        have hL2 : 0 < (rep.hom i').L := (rep.hom i').hL
        rw [← hρ_eq]
        rcases lt_or_ge (x j) (min y₁ y₂) with hlt | hge
        · have h1 : (cfg.hom i).inv x j < (r.1 : ℝ) * ρ := by
            unfold Homothety.inv
            rw [div_lt_iff₀ hL1]
            have : x j < y₁ := lt_of_lt_of_le hlt (min_le_left _ _)
            dsimp [y₁] at this; linarith
          have h2 : (rep.hom i').inv x j < (r.1 : ℝ) * ρ := by
            unfold Homothety.inv
            rw [div_lt_iff₀ hL2]
            have : x j < y₂ := lt_of_lt_of_le hlt (min_le_right _ _)
            dsimp [y₂] at this; linarith
          rw [compare_lt_iff_lt.mpr h1, compare_lt_iff_lt.mpr h2]
        · have hgt : max y₁ y₂ < x j := by
            by_contra hle; push Not at hle; exact hout ⟨hge, hle⟩
          have h1 : (r.1 : ℝ) * ρ < (cfg.hom i).inv x j := by
            unfold Homothety.inv
            rw [lt_div_iff₀ hL1]
            have : y₁ < x j := lt_of_le_of_lt (le_max_left _ _) hgt
            dsimp [y₁] at this; linarith
          have h2 : (r.1 : ℝ) * ρ < (rep.hom i').inv x j := by
            unfold Homothety.inv
            rw [lt_div_iff₀ hL2]
            have : y₂ < x j := lt_of_le_of_lt (le_max_right _ _) hgt
            dsimp [y₂] at this; linarith
          rw [compare_gt_iff_gt.mpr h1, compare_gt_iff_gt.mpr h2]
      have hQ_inv : (cfg.hom i).inv x ∈ unitCube d ↔ (rep.hom i').inv x ∈ unitCube d := by
        have h0_eq : ((⟨0, Nat.zero_lt_succ _⟩ : Fin (2 ^ E + 1)).1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹ = 0 := by
          simp
        have h1_eq : ((⟨2 ^ E, Nat.lt_succ_self _⟩ : Fin (2 ^ E + 1)).1 : ℝ) * ((2 ^ E : ℕ) : ℝ)⁻¹ = 1 :=
          mul_inv_cancel₀ (by positivity)
        constructor <;> intro h j _
        · have hj : 0 < (cfg.hom i).inv x j ∧ (cfg.hom i).inv x j < 1 := h j (Set.mem_univ j)
          have h0 : 0 < (rep.hom i').inv x j := by
            have hc := hcmp_inv j ⟨0, Nat.zero_lt_succ _⟩
            rw [h0_eq] at hc
            exact compare_gt_iff_gt.mp (hc.symm.trans (compare_gt_iff_gt.mpr hj.1))
          have h1 : (rep.hom i').inv x j < 1 := by
            have hc := hcmp_inv j ⟨2 ^ E, Nat.lt_succ_self _⟩
            rw [h1_eq] at hc
            exact compare_lt_iff_lt.mp (hc.symm.trans (compare_lt_iff_lt.mpr hj.2))
          exact ⟨h0, h1⟩
        · have hj : 0 < (rep.hom i').inv x j ∧ (rep.hom i').inv x j < 1 := h j (Set.mem_univ j)
          have h0 : 0 < (cfg.hom i).inv x j := by
            have hc := hcmp_inv j ⟨0, Nat.zero_lt_succ _⟩
            rw [h0_eq] at hc
            exact compare_gt_iff_gt.mp (hc.trans (compare_gt_iff_gt.mpr hj.1))
          have h1 : (cfg.hom i).inv x j < 1 := by
            have hc := hcmp_inv j ⟨2 ^ E, Nat.lt_succ_self _⟩
            rw [h1_eq] at hc
            exact compare_lt_iff_lt.mp (hc.trans (compare_lt_iff_lt.mpr hj.2))
          exact ⟨h0, h1⟩
      have ht_eq := htmpl_eq i
      have hd_eq := hdepth_eq i
      by_cases hlt : cfg.tmpl i < m
      · have hlt' : rep.tmpl i' < m := by rwa [← ht_eq]
        simp only [hlt, hlt', ↓reduceDIte]
        unfold Homothety.pushFn StageRealization.F
        by_cases hq : (cfg.hom i).inv x ∈ unitCube d
        · have hq' : (rep.hom i').inv x ∈ unitCube d := hQ_inv.mp hq
          simp only [hq, hq', ↓reduceIte]
          have href := hrefine (cfg.tmpl i) (cfg.htmpl_ge i) hlt
          have hrho_prev_le : rhoExp p (cfg.tmpl i) (prev (cfg.tmpl i) (cfg.htmpl_ge i) hlt).P0
              (cfg.tmpl i) ≤ E := by
            unfold meshRho at href
            have hle_z := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp href
            omega
          have hband_le : bandExp p (cfg.tmpl i) ≤ E :=
            le_trans (by unfold rhoExp; split_ifs <;> omega) hrho_prev_le
          have hrho_s_le : rhoExp p (cfg.tmpl i) (prev (cfg.tmpl i) (cfg.htmpl_ge i) hlt).P0
              (cfg.depth i) ≤ E :=
            le_trans (rhoExp_mono (cfg.hdepth_le i)) hrho_prev_le
          have hsame : densityF d p (cfg.tmpl i) (prev (cfg.tmpl i) (cfg.htmpl_ge i) hlt).P0
              (prev (cfg.tmpl i) (cfg.htmpl_ge i) hlt).ω (cfg.depth i) ((cfg.hom i).inv x) =
              densityF d p (cfg.tmpl i) (prev (cfg.tmpl i) (cfg.htmpl_ge i) hlt).P0
              (prev (cfg.tmpl i) (cfg.htmpl_ge i) hlt).ω (cfg.depth i) ((rep.hom i').inv x) :=
            densityF_eq_of_compare_eq hp hband_le hrho_s_le _ hcmp_inv
          rw [hsame]
          have hcongr : ∀ (t₁ t₂ : ℕ) (ht1 : 1 ≤ t₁) (hlt1 : t₁ < m) (ht2 : 1 ≤ t₂) (hlt2 : t₂ < m)
              (s₁ s₂ : ℕ), t₁ = t₂ → s₁ = s₂ →
              densityF d p t₁ (prev t₁ ht1 hlt1).P0 (prev t₁ ht1 hlt1).ω s₁ ((rep.hom i').inv x) =
              densityF d p t₂ (prev t₂ ht2 hlt2).P0 (prev t₂ ht2 hlt2).ω s₂ ((rep.hom i').inv x) := by
            rintro t₁ _ ht1 hlt1 ht2 hlt2 s₁ _ rfl rfl; rfl
          exact hcongr _ _ _ _ _ _ _ _ ht_eq hd_eq
        · have hq' : (rep.hom i').inv x ∉ unitCube d := fun h => hq (hQ_inv.mpr h)
          simp only [hq, hq', ↓reduceIte]
      · have hlt' : ¬ rep.tmpl i' < m := by rwa [← ht_eq]
        simp only [hlt, hlt', ↓reduceDIte]
        unfold Homothety.pushFn
        by_cases hq : (cfg.hom i).inv x ∈ unitCube d
        · have hq' : (rep.hom i').inv x ∈ unitCube d := hQ_inv.mp hq
          simp only [hq, hq', ↓reduceIte]
          have hcm : cfg.tmpl i = m := by have := cfg.htmpl_le i; omega
          have hd_le_k : cfg.depth i ≤ k.1 + 1 := cfg.hdepth_act i hcm
          have hband_le : bandExp p m ≤ E := by
            dsimp [E]; unfold rhoExp; split_ifs <;> omega
          have hrho_s_le : rhoExp p m P0 (cfg.depth i) ≤ E := rhoExp_mono hd_le_k
          rw [densityF_eq_of_compare_eq hp hband_le hrho_s_le ω hcmp_inv, hd_eq]
        · have hq' : (rep.hom i').inv x ∉ unitCube d := fun h => hq (hQ_inv.mpr h)
          simp only [hq, hq', ↓reduceIte]
    · have hxJr : x ∉ axisBox rep.aJ rep.bJ := fun h => hxJ (hbox_iff.mpr h)
      rw [Set.indicator_of_notMem hxJ, Set.indicator_of_notMem hxJr]
  rw [hF_eq_int cfg, hF_eq_int rep, ← integral_sub (hF_int cfg) (hF_int rep)]
  set M_bd : ℝ := (2 : ℝ) ^ (m * n)
  have hdom : ∀ x ∈ unitCube d, |F_of cfg x - F_of rep x| ≤ BadStrips.indicator (fun _ => M_bd) x := by
    intro x hxQ
    by_cases hxB : x ∈ BadStrips
    · rw [Set.indicator_of_mem hxB, abs_le]
      constructor <;> linarith [(hF_bounds cfg x).1, (hF_bounds cfg x).2,
        (hF_bounds rep x).1, (hF_bounds rep x).2]
    · rw [Set.indicator_of_notMem hxB, hagree x hxQ hxB, sub_self, abs_zero]
  have hind_int : IntegrableOn (BadStrips.indicator (fun _ => M_bd)) (unitCube d) volume :=
    (integrableOn_const (C := M_bd) hQ_fin).indicator hBad_meas
  have habs_int : IntegrableOn (fun x => |F_of cfg x - F_of rep x|) (unitCube d) volume :=
    ((hF_int cfg).sub (hF_int rep)).norm
  have hBad_toReal : (volume (unitCube d ∩ BadStrips)).toReal ≤
      (2 * (d : ℝ) * ((n : ℝ) + 1)) * ρ ^ 2 := by
    have hle : volume (unitCube d ∩ BadStrips) ≤
        ENNReal.ofReal ((2 * (d : ℝ) * ((n : ℝ) + 1)) * ρ ^ 2) :=
      le_trans (measure_mono Set.inter_subset_right) hBad_vol
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  calc |∫ x in unitCube d, (F_of cfg x - F_of rep x)|
      ≤ ∫ x in unitCube d, |F_of cfg x - F_of rep x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in unitCube d, BadStrips.indicator (fun _ => M_bd) x :=
        setIntegral_mono_on habs_int hind_int (measurableSet_unitCube d) hdom
    _ = (volume (unitCube d ∩ BadStrips)).toReal * M_bd := by
        rw [setIntegral_indicator hBad_meas, setIntegral_const, smul_eq_mul]; rfl
    _ ≤ ((2 * (d : ℝ) * ((n : ℝ) + 1)) * ρ ^ 2) * M_bd :=
        mul_le_mul_of_nonneg_right hBad_toReal (by dsimp [M_bd]; positivity)
    _ = discError d p m P0 (k.1 + 1) := by
        unfold discError; dsimp [M_bd, n, ρ]; ring

/-- **Lemma 5.2 (Discretization lemma via line arrangements), proved.** -/
theorem lem_5_2_discretize_proved
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (m P0 : ℕ) (k : Fin m) (hm : 1 ≤ m) (hP0 : 2 ≤ P0)
    (prev : (i : ℕ) → 1 ≤ i → i < m → StageRealization d p i)
    (hrefine : ∀ (i : ℕ) (hi1 : 1 ≤ i) (him : i < m),
      meshRho p m P0 (k.1 + 1) ≤ meshRho p i (prev i hi1 him).P0 i) :
    ∃ reps : Finset (NormConfig d p m P0 (k.1 + 1)),
      (reps.card : ℝ) ≤ countNP d p m P0 (k.1 + 1) ∧
      ∀ cfg : NormConfig d p m P0 (k.1 + 1), ∃ rep ∈ reps,
        ∀ ω : StageSampleSpace d p m P0,
          |configIntegral prev cfg ω - configIntegral prev rep ω| ≤
            discError d p m P0 (k.1 + 1) ∧
          |condExpectAtDepth k (configIntegral prev cfg) ω -
            condExpectAtDepth k (configIntegral prev rep) ω| ≤
            discError d p m P0 (k.1 + 1) := by
  set n := momentExp p
  have hn3 : 3 ≤ n := momentExp_ge_three
  set E := rhoExp p m P0 (k.1 + 1)
  have hE16 : 16 ≤ E := rhoExp_ge_sixteen (Nat.succ_le_succ (Nat.zero_le _)) hP0
  set R : ℕ := 2 ^ E
  have hR_ge : 4 ≤ R := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by omega)
  set ρ : ℝ := meshRho p m P0 (k.1 + 1)
  have hρ_pos : 0 < ρ := meshRho_pos p m P0 (k.1 + 1)
  have hρ_eq : ρ = (R : ℝ)⁻¹ := meshRho_eq_inv_pow p m P0 (k.1 + 1)
  set N_lines : ℕ := (R + 1) * (R ^ 3 + 1)
  let lineEquiv : Fin N_lines ≃ Fin (R + 1) × Fin (R ^ 3 + 1) := finProdFinEquiv.symm
  let aL : Fin N_lines → ℝ := fun _ => 1
  let bL : Fin N_lines → ℝ := fun idx => ((lineEquiv idx).1.1 : ℝ) * ρ
  let cL : Fin N_lines → ℝ := fun idx => ((lineEquiv idx).2.1 : ℝ) * ρ ^ 3
  let homCoordSign : ℝ × ℝ → (Fin N_lines → Ordering) := fun pt idx =>
    compare (aL idx * pt.1 + bL idx * pt.2 - cL idx) 0
  set LineCell : Finset (Fin N_lines → Ordering) :=
    Finset.univ.filter (fun s => ∃ pt : ℝ × ℝ, ∀ idx, compare (aL idx * pt.1 + bL idx * pt.2 - cL idx) 0 = s idx)
  have hLineCell_card : LineCell.card ≤ 1 + 2 * N_lines ^ 2 := card_signVec_2d N_lines aL bL cL
  have hLineCell_pos : 1 ≤ LineCell.card := by
    have hmem : homCoordSign (0, 0) ∈ LineCell :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(0, 0), fun _ => rfl⟩⟩
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  let endptSign : ℝ → (Fin (R ^ 3 + 1) → Ordering) := fun t q =>
    compare (1 * t + (-(q.1 : ℝ) * ρ ^ 3)) 0
  set EndptCell : Finset (Fin (R ^ 3 + 1) → Ordering) :=
    Finset.univ.filter (fun s => ∃ t : ℝ, ∀ q, compare (1 * t + (-(q.1 : ℝ) * ρ ^ 3)) 0 = s q)
  have hEndptCell_card : EndptCell.card ≤ 2 * (R ^ 3 + 1) + 1 :=
    card_signVec_1d (R ^ 3 + 1) (fun _ => 1) (fun q => -(q.1 : ℝ) * ρ ^ 3)
  let SlotHeader : Type := Σ i : Finset.Icc 1 m, Fin (i.1 + 1)
  have hSlot_card : Fintype.card SlotHeader = ∑ i ∈ Finset.Icc 1 m, (i + 1) := by
    dsimp only [SlotHeader]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort (Finset.Icc 1 m) (fun i => i + 1)
  have hSlot_le : Fintype.card SlotHeader ≤ totalTileCount d p m := by
    rw [hSlot_card]; exact slotHeader_sum_le_totalTileCount hd
  have hSlot_pos : 1 ≤ Fintype.card SlotHeader := by
    rw [hSlot_card]
    have h1mem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
    calc 1 ≤ 1 + 1 := by omega
      _ ≤ ∑ i ∈ Finset.Icc 1 m, (i + 1) :=
          Finset.single_le_sum (f := fun i => i + 1) (fun _ _ => Nat.zero_le _) h1mem
  let RecType : Type :=
    (Σ r : Fin (n + 1), Fin r.1 → (SlotHeader × (Fin d → {s // s ∈ LineCell}))) ×
    (Fin d → {s // s ∈ EndptCell} × {s // s ∈ EndptCell})
  have hRec_card_le : (Fintype.card RecType : ℝ) ≤ countNP d p m P0 (k.1 + 1) := by
    have hcard_nat : Fintype.card RecType =
        (∑ r : Fin (n + 1), (Fintype.card SlotHeader * LineCell.card ^ d) ^ r.1) *
        (EndptCell.card * EndptCell.card) ^ d := by
      dsimp only [RecType]
      rw [Fintype.card_prod, Fintype.card_sigma]
      congr 1
      · refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin, Fintype.card_fin]
      · rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    have hbase_ge1 : 1 ≤ Fintype.card SlotHeader * LineCell.card ^ d :=
      Nat.mul_pos hSlot_pos (pow_pos hLineCell_pos d)
    have hsum_nat : ∑ r : Fin (n + 1), (Fintype.card SlotHeader * LineCell.card ^ d) ^ r.1 ≤
        (n + 1) * (Fintype.card SlotHeader * LineCell.card ^ d) ^ n := by
      calc ∑ r : Fin (n + 1), (Fintype.card SlotHeader * LineCell.card ^ d) ^ r.1
          ≤ ∑ _r : Fin (n + 1), (Fintype.card SlotHeader * LineCell.card ^ d) ^ n :=
            Finset.sum_le_sum (fun r _ => Nat.pow_le_pow_right hbase_ge1 (Nat.lt_succ_iff.mp r.2))
        _ = (n + 1) * (Fintype.card SlotHeader * LineCell.card ^ d) ^ n := by
            simp [Finset.sum_const]
    have hnp1_le_n2 : n + 1 ≤ n ^ 2 := by nlinarith
    have hN_le : N_lines ≤ 4 * R ^ 4 := by
      dsimp [N_lines]
      have h1 : R + 1 ≤ 2 * R := by omega
      have h2 : R ^ 3 + 1 ≤ 2 * R ^ 3 := by
        have : 1 ≤ R ^ 3 := Nat.one_le_pow 3 R (by omega)
        omega
      calc (R + 1) * (R ^ 3 + 1) ≤ (2 * R) * (2 * R ^ 3) := Nat.mul_le_mul h1 h2
        _ = 4 * R ^ 4 := by ring
    have hLine_r : (LineCell.card : ℝ) ≤ 4 * (1 + 4 * ρ ^ (-4 : ℤ)) ^ 2 := by
      have hρ4 : ρ ^ (-4 : ℤ) = (R : ℝ) ^ 4 := by
        rw [hρ_eq, show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow, inv_inv]
      rw [hρ4]
      have h1 : (LineCell.card : ℝ) ≤ (1 + 2 * N_lines ^ 2 : ℕ) := by exact_mod_cast hLineCell_card
      have h2 : (N_lines : ℝ) ≤ 4 * (R : ℝ) ^ 4 := by exact_mod_cast hN_le
      push_cast at h1
      nlinarith
    have hEndpt_r : (EndptCell.card : ℝ) ≤ 3 * ρ ^ (-3 : ℤ) := by
      have hρ3 : ρ ^ (-3 : ℤ) = (R : ℝ) ^ 3 := by
        rw [hρ_eq, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow, inv_inv]
      rw [hρ3]
      have h1 : (EndptCell.card : ℝ) ≤ (2 * (R ^ 3 + 1) + 1 : ℕ) := by exact_mod_cast hEndptCell_card
      have hR3 : (4 : ℝ) ^ 3 ≤ (R : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hR_ge) 3
      push_cast at h1
      linarith
    have hSlot_r : (Fintype.card SlotHeader : ℝ) ≤ (totalTileCount d p m : ℝ) := by
      exact_mod_cast hSlot_le
    rw [hcard_nat]
    push_cast
    have hstep1 : ((∑ r : Fin (n + 1), (Fintype.card SlotHeader * LineCell.card ^ d) ^ r.1 : ℕ) : ℝ) ≤
        (n : ℝ) ^ 2 * ((totalTileCount d p m : ℝ) * (4 * (1 + 4 * ρ ^ (-4 : ℤ)) ^ 2) ^ d) ^ n := by
      have hA : ((∑ r : Fin (n + 1), (Fintype.card SlotHeader * LineCell.card ^ d) ^ r.1 : ℕ) : ℝ) ≤
          ((n + 1 : ℕ) : ℝ) * ((Fintype.card SlotHeader : ℝ) * (LineCell.card : ℝ) ^ d) ^ n := by
        exact_mod_cast hsum_nat
      have hB : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnp1_le_n2
      have hC : ((Fintype.card SlotHeader : ℝ) * (LineCell.card : ℝ) ^ d) ^ n ≤
          ((totalTileCount d p m : ℝ) * (4 * (1 + 4 * ρ ^ (-4 : ℤ)) ^ 2) ^ d) ^ n := by
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul hSlot_r (pow_le_pow_left₀ (Nat.cast_nonneg _) hLine_r d)
          (by positivity) (Nat.cast_nonneg _)
      exact le_trans hA (mul_le_mul hB hC (by positivity) (by positivity))
    have hstep2 : ((EndptCell.card : ℝ) * (EndptCell.card : ℝ)) ^ d ≤ (3 * ρ ^ (-3 : ℤ)) ^ (2 * d) := by
      rw [← sq, ← pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hEndpt_r (2 * d)
    have hnat_sum_cast : (∑ r : Fin (n + 1),
        ((Fintype.card SlotHeader : ℝ) * (LineCell.card : ℝ) ^ d) ^ r.1) =
        ((∑ r : Fin (n + 1), (Fintype.card SlotHeader * LineCell.card ^ d) ^ r.1 : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hnat_sum_cast]
    unfold countNP
    dsimp only
    exact mul_le_mul hstep1 hstep2 (by positivity) (by positivity)
  let recOf : NormConfig d p m P0 (k.1 + 1) → RecType := fun cfg =>
    (⟨⟨cfg.r_len, Nat.lt_succ_of_le cfg.hr_len⟩,
      fun i =>
        (⟨⟨cfg.tmpl i, Finset.mem_Icc.mpr ⟨cfg.htmpl_ge i, cfg.htmpl_le i⟩⟩,
          ⟨cfg.depth i, Nat.lt_succ_of_le (cfg.hdepth_le i)⟩⟩,
         fun j => ⟨homCoordSign ((cfg.hom i).b j, (cfg.hom i).L),
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨((cfg.hom i).b j, (cfg.hom i).L), fun _ => rfl⟩⟩⟩)⟩,
     fun j =>
       (⟨endptSign (cfg.aJ j),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨cfg.aJ j, fun _ => rfl⟩⟩⟩,
        ⟨endptSign (cfg.bJ j),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨cfg.bJ j, fun _ => rfl⟩⟩⟩))
  set Attainable : Finset RecType :=
    Finset.univ.filter (fun rec => ∃ cfg : NormConfig d p m P0 (k.1 + 1), recOf cfg = rec)
  let chooseRep : {rec // rec ∈ Attainable} → NormConfig d p m P0 (k.1 + 1) :=
    fun ⟨_, hrec⟩ => Classical.choose (Finset.mem_filter.mp hrec).2
  set reps : Finset (NormConfig d p m P0 (k.1 + 1)) := Attainable.attach.image chooseRep
  refine ⟨reps, ?_, ?_⟩
  · have hcard : reps.card ≤ Fintype.card RecType := by
      calc reps.card ≤ Attainable.attach.card := Finset.card_image_le
        _ = Attainable.card := Finset.card_attach
        _ ≤ Fintype.card RecType := Finset.card_le_univ _
    exact le_trans (Nat.cast_le.mpr hcard) hRec_card_le
  · intro cfg
    have hmemA : recOf cfg ∈ Attainable :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨cfg, rfl⟩⟩
    set rep := chooseRep ⟨recOf cfg, hmemA⟩
    have hrep_mem : rep ∈ reps :=
      Finset.mem_image.mpr ⟨⟨recOf cfg, hmemA⟩, Finset.mem_attach _ _, rfl⟩
    have hrec_eq : recOf rep = recOf cfg :=
      Classical.choose_spec (Finset.mem_filter.mp hmemA).2
    refine ⟨rep, hrep_mem, ?_⟩
    have h1_eq := (Prod.mk.inj hrec_eq).1
    have h2_eq := (Prod.mk.inj hrec_eq).2
    rcases sigma_fin_eq h1_eq.symm with ⟨hr_eq, hslot_eq⟩
    have htmpl_eq : ∀ i : Fin cfg.r_len, cfg.tmpl i = rep.tmpl (Fin.cast hr_eq i) := fun i =>
      (slotHeader_eq_vals (Prod.mk.inj (hslot_eq i)).1).1
    have hdepth_eq : ∀ i : Fin cfg.r_len, cfg.depth i = rep.depth (Fin.cast hr_eq i) := fun i =>
      (slotHeader_eq_vals (Prod.mk.inj (hslot_eq i)).1).2
    have hhom_sign : ∀ (i : Fin cfg.r_len) (j : Fin d) (r : Fin (R + 1)) (q : Fin (R ^ 3 + 1)),
        compare (((cfg.hom i).b j + (cfg.hom i).L * ((r.1 : ℝ) * ρ)) - (q.1 : ℝ) * ρ ^ 3) 0 =
        compare (((rep.hom (Fin.cast hr_eq i)).b j +
          (rep.hom (Fin.cast hr_eq i)).L * ((r.1 : ℝ) * ρ)) - (q.1 : ℝ) * ρ ^ 3) 0 := by
      intro i j r q
      have hs := congrArg Subtype.val (congrFun (Prod.mk.inj (hslot_eq i)).2 j)
      have hidx := congrFun hs (lineEquiv.symm (r, q))
      have hsim : compare ((cfg.hom i).b j + ((r.1 : ℝ) * ρ) * (cfg.hom i).L - (q.1 : ℝ) * ρ ^ 3) 0 =
          compare ((rep.hom (Fin.cast hr_eq i)).b j + ((r.1 : ℝ) * ρ) * (rep.hom (Fin.cast hr_eq i)).L -
            (q.1 : ℝ) * ρ ^ 3) 0 := by
        simpa [homCoordSign, aL, bL, cL] using hidx
      rwa [mul_comm ((cfg.hom i).L), mul_comm ((rep.hom (Fin.cast hr_eq i)).L)]
    have haJ_sign : ∀ (j : Fin d) (q : Fin (R ^ 3 + 1)),
        compare (cfg.aJ j - (q.1 : ℝ) * ρ ^ 3) 0 =
        compare (rep.aJ j - (q.1 : ℝ) * ρ ^ 3) 0 := by
      intro j q
      have h := congrFun (congrArg Subtype.val (Prod.mk.inj (congrFun h2_eq.symm j)).1) q
      simpa [endptSign, sub_eq_add_neg] using h
    have hbJ_sign : ∀ (j : Fin d) (q : Fin (R ^ 3 + 1)),
        compare (cfg.bJ j - (q.1 : ℝ) * ρ ^ 3) 0 =
        compare (rep.bJ j - (q.1 : ℝ) * ρ ^ 3) 0 := by
      intro j q
      have h := congrFun (congrArg Subtype.val (Prod.mk.inj (congrFun h2_eq.symm j)).2) q
      simpa [endptSign, sub_eq_add_neg] using h
    have hdet : ∀ ω : StageSampleSpace d p m P0,
        |configIntegral prev cfg ω - configIntegral prev rep ω| ≤
          discError d p m P0 (k.1 + 1) :=
      configIntegral_sub_le_of_same_record hp hP0 prev hrefine cfg rep hr_eq
        htmpl_eq hdepth_eq hhom_sign haJ_sign hbJ_sign
    intro ω
    refine ⟨hdet ω, ?_⟩
    unfold condExpectAtDepth finExpect
    set Ωk := (pid : Fin (numParents d p m P0 (k.1 + 1))) →
      Equiv.Perm (Fin (wordsPerParent d p m P0 (k.1 + 1)))
    have hcard_pos : (0 : ℝ) < (Fintype.card Ωk : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
    calc (Fintype.card Ωk : ℝ)⁻¹ *
            |∑ π_k : Ωk, (configIntegral prev cfg (updateDepthSlice ω k π_k) -
              configIntegral prev rep (updateDepthSlice ω k π_k))|
        ≤ (Fintype.card Ωk : ℝ)⁻¹ *
            ∑ π_k : Ωk, |configIntegral prev cfg (updateDepthSlice ω k π_k) -
              configIntegral prev rep (updateDepthSlice ω k π_k)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (Fintype.card Ωk : ℝ)⁻¹ * ∑ _π_k : Ωk, discError d p m P0 (k.1 + 1) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun π_k _ => hdet (updateDepthSlice ω k π_k))) (by positivity)
      _ = discError d p m P0 (k.1 + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hcard_pos.ne']

end HaloDisproof
