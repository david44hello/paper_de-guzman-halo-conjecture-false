/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import HaloDisproof.Defs.Construction
public import HaloDisproof.Defs.Analysis
public import HaloDisproof.Proofs.PermConc
public import HaloDisproof.Proofs.Lifting
public import HaloDisproof.Proofs.Admissible
public import HaloDisproof.Proofs.ProductHelpers
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card

/-! # Stage-`m` Product Estimate `(P)` Failure Probability Bound

Formalizes Section 5.3 of the paper:
- `StageSatisfiesP`: exact stage-`m` clause of the product estimate `SatisfiesP` for fixed earlier
  realizations `prev` and a stage-`m` realization `R_m`, together with `satisfiesP_of_stageSatisfiesP`;
- `product_stage_good_prob`: under the admissibility inequalities of Proposition 5.3
  (`prop_5_3_mesh_admissible_proved`), the uniform failure probability of `StageSatisfiesP` over
  `StageSampleSpace d p m P0` is strictly less than `1 / 4`, proved by combining Lemma 3.3
  (`lem_3_3_perm_conc_proved`), Lemma 5.1 (`lem_5_1_sep_mean_proved`), and Lemma 5.2
  (`lem_5_2_discretize_proved`). -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset Filter Topology
open scoped ENNReal NNReal Classical

/-! ### Section 1: Grid, Band, Tile, Measurability, and Density Helpers -/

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
  rw [one_lt_div (by linarith : 0 < p - 1)]
  linarith

private lemma momentExp_pos {p : ℝ} : 0 < momentExp p := by
  unfold momentExp; positivity

private lemma bandExp_strictMono {p : ℝ} (hp : 1 < p) {a b : ℕ} (hab : a < b) :
    bandExp p a < bandExp p b := by
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hqa : 0 ≤ (a : ℝ) * conjExp p := by positivity
  have hqb : 0 ≤ (b : ℝ) * conjExp p := by positivity
  have ha_nn : 0 ≤ ⌈(a : ℝ) * conjExp p⌉ := Int.ceil_nonneg hqa
  have hb_nn : 0 ≤ ⌈(b : ℝ) * conjExp p⌉ := Int.ceil_nonneg hqb
  have ha_cast : (bandExp p a : ℝ) = (⌈(a : ℝ) * conjExp p⌉ : ℝ) := by
    unfold bandExp; exact_mod_cast Int.toNat_of_nonneg ha_nn
  have hb_cast : (bandExp p b : ℝ) = (⌈(b : ℝ) * conjExp p⌉ : ℝ) := by
    unfold bandExp; exact_mod_cast Int.toNat_of_nonneg hb_nn
  have hab_r : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  have hlt_r : (bandExp p a : ℝ) < (bandExp p b : ℝ) := by
    rw [ha_cast, hb_cast]
    have h1 : (⌈(a : ℝ) * conjExp p⌉ : ℝ) < (a : ℝ) * conjExp p + 1 := Int.ceil_lt_add_one _
    have h2 : (a : ℝ) * conjExp p + 1 < (b : ℝ) * conjExp p := by nlinarith
    have h3 : (b : ℝ) * conjExp p ≤ (⌈(b : ℝ) * conjExp p⌉ : ℝ) := Int.le_ceil _
    linarith
  exact_mod_cast hlt_r

private lemma bandPt_antitone {p : ℝ} (hp : 1 < p) {a b : ℕ} (hab : a ≤ b) :
    bandPt p b ≤ bandPt p a := by
  unfold bandPt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have h := bandExp_strictMono hp hlt
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

private lemma bandSet_disjoint {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m a b : ℕ}
    (ha : a ≤ m) (hb : b ≤ m) (hab : a ≠ b) {x : Euc d}
    (hxa : x ∈ bandSet d p m a) (hxb : x ∈ bandSet d p m b) : False := by
  wlog hlt : a < b generalizing a b
  · exact this hb ha hab.symm hxb hxa (by omega)
  have ham : a < m := by omega
  have ha_mem : x 0 ∈ Set.Ioo (bandPt p (a + 1)) (bandPt p a) := by
    simpa [bandSet, bandInterval, ham] using hxa.2
  have hb_lt : x 0 < bandPt p b := by
    by_cases hbm : b < m
    · exact (by simpa [bandSet, bandInterval, hbm] using hxb.2 :
        x 0 ∈ Set.Ioo (bandPt p (b + 1)) (bandPt p b)).2
    · have hbeq : b = m := by omega
      subst hbeq
      exact (by simpa [bandSet, bandInterval] using hxb.2 :
        x 0 ∈ Set.Ioo 0 (bandPt p b)).2
  have hpt : bandPt p b ≤ bandPt p (a + 1) := bandPt_antitone hp (by omega)
  linarith [ha_mem.1]

private lemma bandSet_find_eq {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m a : ℕ}
    (ha : a ≤ m) {x : Euc d} (hx : x ∈ bandSet d p m a)
    (h : ∃ b ≤ m, x ∈ bandSet d p m b) :
    Nat.find h = a := by
  have hspec := Nat.find_spec h
  by_contra hne
  exact bandSet_disjoint hp hspec.1 ha hne hspec.2 hx

private lemma tile_toSet_subset_bandSet {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} {m : ℕ} (t : Tile d p m) :
    t.toSet ⊆ bandSet d p m t.a.1 := by
  intro x hx
  unfold Tile.toSet at hx
  rcases hd with rfl | rfl
  · simpa using hx
  · simp only [show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte, Set.mem_ofPred_eq] at hx
    have hval := t.hvalid
    simp only [TileValid, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte] at hval
    refine ⟨hx.1, ?_⟩
    unfold bandInterval
    by_cases ha : t.a.1 < m
    · simp only [ha, ↓reduceIte] at hval ⊢
      exact ⟨lt_of_le_of_lt hval.1.1 hx.2.1, lt_of_lt_of_le hx.2.2.1 hval.1.2⟩
    · simp only [ha, ↓reduceIte] at hval ⊢
      have hs : tileSide 2 p m t.a.1 = bandPt p m := by
        unfold tileSide; simp [ha]
      rw [hval.1, hs] at hx
      have h0 : (0 : ℝ) < x 0 := by simpa using hx.2.1
      have h1 : x 0 < bandPt p m := by simpa using hx.2.2.1
      exact ⟨h0, h1⟩

private lemma tile_toSet_subset_bandSet_eq {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} {m' m : ℕ} (hm' : m' = m) (t : Tile d p m') :
    t.toSet ⊆ bandSet d p m t.a.1 := by
  subst hm'
  exact tile_toSet_subset_bandSet hd t

private lemma tile_toSet_subset_unitCube {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ} (t : Tile d p m) :
    t.toSet ⊆ unitCube d := by
  intro x hx
  unfold Tile.toSet at hx
  split_ifs at hx with hd
  · exact hx.1
  · exact hx.1

private lemma subdivExp_ge_sixteen {p : ℝ} {m P0 k : ℕ} (hk1 : 1 ≤ k) (hP0 : 2 ≤ P0) :
    16 ≤ subdivExp p m P0 k := by
  unfold subdivExp rhoExp
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte]
  by_cases hk1' : k - 1 = 0
  · simp only [hk1', ↓reduceIte]
    have hk_eq : k = 1 := by omega
    subst hk_eq; omega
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

private lemma meshRho_antitone (p : ℝ) (m P0 : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    meshRho p m P0 k₂ ≤ meshRho p m P0 k₁ := by
  unfold meshRho
  have hexp := rhoExp_mono p m P0 h
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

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
    rw [Int.floor_lt]; simpa using hprod_lt
  have hnat_lt : Int.toNat ⌊t * (2 : ℝ) ^ e⌋ < 2 ^ e := by omega
  have hgc : gridCoord e t = Int.toNat ⌊t * (2 : ℝ) ^ e⌋ := by
    unfold gridCoord; omega
  have hcast : (gridCoord e t : ℝ) = (⌊t * (2 : ℝ) ^ e⌋ : ℝ) := by
    rw [hgc]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
  have hinv : (2 : ℝ) ^ (-(e : ℤ)) = ((2 : ℝ) ^ e)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hcast, hinv]
  exact ⟨(mul_inv_le_iff₀ h2e).mpr (Int.floor_le _),
         (lt_mul_inv_iff₀ h2e).mpr (Int.lt_floor_add_one _)⟩

private lemma gridCoord_div_pow_of_Ioo {e₁ e₂ s : ℕ} (hs : e₁ + s = e₂)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    gridCoord e₁ t = gridCoord e₂ t / 2 ^ s := by
  have hb1 := gridCoord_bounds_of_Ioo (e := e₁) ht0 ht1
  have hb2 := gridCoord_bounds_of_Ioo (e := e₂) ht0 ht1
  have hpow : (2 : ℝ) ^ (-(e₁ : ℤ)) = (2 ^ s : ℕ) * (2 : ℝ) ^ (-(e₂ : ℤ)) := by
    rw [← hs]; push_cast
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
  have hnat2 : gridCoord e₂ t < (gridCoord e₁ t + 1) * 2 ^ s := by exact_mod_cast hle2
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

private lemma measurable_homothety_apply {d : ℕ} (T : Homothety d) :
    Measurable T.apply := by
  rw [measurable_pi_iff]
  intro i
  have hi : Measurable (fun x : Euc d => x i) := measurable_pi_apply i
  exact measurable_const.add (measurable_const.mul hi)

private lemma measurableSet_axisBox {d : ℕ} (a b : Euc d) :
    MeasurableSet (axisBox a b) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

private lemma measurableSet_unitCube (d : ℕ) :
    MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

private lemma measurable_parentIdx (d : ℕ) [NeZero d] (p : ℝ) (m P0 k : ℕ) :
    Measurable (parentIdx d p m P0 k) := by
  by_cases hd : d = 1
  · subst hd
    have hEq : parentIdx 1 p m P0 k =
        (fun n : ℕ =>
          if hn : n < numParents 1 p m P0 k then (⟨n, hn⟩ : Fin (numParents 1 p m P0 k))
          else ⟨0, by unfold numParents; positivity⟩) ∘
        (fun x : Euc 1 => gridCoord (rhoExp p m P0 (k - 1)) (x 0)) := by
      funext x; unfold parentIdx
      have hlt : gridCoord (rhoExp p m P0 (k - 1)) (x 0) < numParents 1 p m P0 k := by
        simpa [numParents] using gridCoord_lt (rhoExp p m P0 (k - 1)) (x 0)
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
      · simp only [h1', ↓reduceDIte]; exact measurable_const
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
      · simp only [h1', ↓reduceDIte]; exact measurable_const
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
        · have hspec := Nat.find_spec h; rw [hx] at hspec
          refine ⟨hspec.2, fun b => ?_⟩
          have hmin := Nat.find_min h (show b.1 < Nat.find h by omega)
          intro hb; exact hmin ⟨by omega, hb⟩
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
          · have := (Nat.find_spec h).1; omega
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
      rw [hEq]; exact MeasurableSet.empty

private lemma measurable_profileW (d : ℕ) [NeZero d] (p : ℝ) (m : ℕ) :
    Measurable (profileW d p m) := by
  have hEq : profileW d p m =
      (fun k : ℕ => if k ≤ m then (2 : ℝ) ^ k else 0) ∘
      (fun x : Euc d => if h : ∃ a ≤ m, x ∈ bandSet d p m a then Nat.find h else m + 1) := by
    funext x; unfold profileW; simp only [Function.comp_apply]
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
        funext x; conv_lhs => unfold densityF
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
        funext x; conv_lhs => unfold densityF; simp only [hs, ↓reduceDIte]
      rw [hEq]; exact ih

private lemma measurable_pushFn {d : ℕ} (T : Homothety d) {f : Euc d → ℝ} (hf : Measurable f) :
    Measurable (T.pushFn f) := by
  unfold Homothety.pushFn
  exact Measurable.ite ((measurableSet_unitCube d).preimage (measurable_homothety_inv T))
    (hf.comp (measurable_homothety_inv T)) measurable_const

private lemma densityF_nonneg (d : ℕ) [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) (s : ℕ) (x : Euc d) :
    0 ≤ densityF d p m P0 ω s x := by
  induction s with
  | zero => unfold densityF profileW; split_ifs <;> positivity
  | succ s ih => unfold densityF; split_ifs <;> linarith

private lemma pushFn_nonneg {d : ℕ} (T : Homothety d) {f : Euc d → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : Euc d) : 0 ≤ T.pushFn f x := by
  unfold Homothety.pushFn; split_ifs; exact hf _; exact le_rfl

private lemma densityF_le_pow_max (d : ℕ) [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) (s : ℕ) (x : Euc d) :
    densityF d p m P0 ω s x ≤
      if h : ∃ a ≤ m, x ∈ bandSet d p m a then (2 : ℝ) ^ (max (Nat.find h) s) else 0 := by
  induction s with
  | zero => unfold densityF profileW; split_ifs <;> simp
  | succ s ih =>
    unfold densityF
    by_cases hs : s < m
    · simp only [hs, ↓reduceDIte]
      by_cases h : ∃ a ≤ m, x ∈ bandSet d p m a
      · simp only [h, ↓reduceDIte] at ih ⊢
        by_cases hle : s + 1 ≤ Nat.find h
        · simp only [hle, ↓reduceIte]
          rw [Nat.max_eq_left (by omega)] at ih; rw [Nat.max_eq_left hle]; exact ih
        · simp only [hle, ↓reduceIte]
          rw [Nat.max_eq_right (by omega)] at ih; rw [Nat.max_eq_right (by omega)]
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

private lemma pushFn_le_pow {d : ℕ} (T : Homothety d) {f : Euc d → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x, f x ≤ M) (x : Euc d) : T.pushFn f x ≤ M := by
  unfold Homothety.pushFn; split_ifs; exact hf _; exact hM

private lemma volume_axisBox_le {d : ℕ} (a b : Euc d) {L : ℝ} (hL : 0 ≤ L)
    (hside : ∀ j : Fin d, b j - a j ≤ L) :
    volume (axisBox a b) ≤ ENNReal.ofReal (L ^ d) := by
  unfold axisBox
  change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ)))
      (Set.pi Set.univ (fun j => Set.Ioo (a j) (b j))) ≤ ENNReal.ofReal (L ^ d)
  rw [Measure.pi_pi]
  calc ∏ j : Fin d, volume (Set.Ioo (a j) (b j))
      = ∏ j : Fin d, ENNReal.ofReal (b j - a j) := by
        refine Finset.prod_congr rfl (fun j _ => Real.volume_Ioo)
    _ ≤ ∏ _j : Fin d, ENNReal.ofReal L :=
        Finset.prod_le_prod (fun j _ => ENNReal.ofReal_le_ofReal (hside j))
    _ = (ENNReal.ofReal L) ^ d := by simp
    _ = ENNReal.ofReal (L ^ d) := (ENNReal.ofReal_pow hL d).symm

/-! ### Section 2: Homothety Algebra and Change of Variables -/

private lemma homothety_inv_apply {d : ℕ} (T : Homothety d) (x : Euc d) :
    T.inv (T.apply x) = x := by
  funext j
  unfold Homothety.inv Homothety.apply
  have hL : T.L ≠ 0 := T.hL.ne'
  field_simp [hL]
  ring

private lemma homothety_apply_inv {d : ℕ} (T : Homothety d) (x : Euc d) :
    T.apply (T.inv x) = x := by
  funext j
  unfold Homothety.inv Homothety.apply
  have hL : T.L ≠ 0 := T.hL.ne'
  field_simp [hL]
  ring

private lemma homothety_apply_injective {d : ℕ} (T : Homothety d) :
    Function.Injective T.apply := by
  intro x y h
  have := congrArg T.inv h
  rwa [homothety_inv_apply, homothety_inv_apply] at this

private def rescaleHom {d : ℕ} (T_star H : Homothety d) : Homothety d where
  b := T_star.inv H.b
  L := H.L / T_star.L
  hL := div_pos H.hL T_star.hL

private lemma rescaleHom_apply {d : ℕ} (T_star H : Homothety d) (z : Euc d) :
    (rescaleHom T_star H).apply z = T_star.inv (H.apply z) := by
  funext j
  unfold rescaleHom Homothety.apply Homothety.inv
  have hL : T_star.L ≠ 0 := T_star.hL.ne'
  field_simp [hL]
  ring

private lemma rescaleHom_inv {d : ℕ} (T_star H : Homothety d) (y : Euc d) :
    (rescaleHom T_star H).inv y = H.inv (T_star.apply y) := by
  funext j
  unfold rescaleHom Homothety.apply Homothety.inv
  have hLs : T_star.L ≠ 0 := T_star.hL.ne'
  have hLH : H.L ≠ 0 := H.hL.ne'
  field_simp [hLs, hLH]
  ring

private lemma rescaleHom_pushFn {d : ℕ} (T_star H : Homothety d) (f : Euc d → ℝ) (y : Euc d) :
    (rescaleHom T_star H).pushFn f y = H.pushFn f (T_star.apply y) := by
  unfold Homothety.pushFn
  rw [rescaleHom_inv]

private lemma mem_axisBox_inv_iff {d : ℕ} (T : Homothety d) (a b y : Euc d) :
    y ∈ axisBox (T.inv a) (T.inv b) ↔ T.apply y ∈ axisBox a b := by
  have hL : 0 < T.L := T.hL
  simp only [axisBox, Set.mem_univ_pi, Set.mem_Ioo, Homothety.inv, Homothety.apply]
  refine forall_congr' (fun j => ?_)
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (div_lt_iff₀ hL).mp h1
    have h2' := (lt_div_iff₀ hL).mp h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨(div_lt_iff₀ hL).mpr (by linarith), (lt_div_iff₀ hL).mpr (by linarith)⟩

private lemma image_axisBox_inv {d : ℕ} (T : Homothety d) (a b : Euc d) :
    T.apply '' axisBox (T.inv a) (T.inv b) = axisBox a b := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_axisBox_inv_iff T a b y).mp hy
  · intro hx
    refine ⟨T.inv x, ?_, homothety_apply_inv T x⟩
    rw [mem_axisBox_inv_iff, homothety_apply_inv]
    exact hx

private lemma volume_eq_smul_map_homothety_apply {d : ℕ} (T : Homothety d) :
    (volume : Measure (Euc d)) = ENNReal.ofReal (T.L ^ d) • Measure.map T.apply volume := by
  have hL : 0 < T.L := T.hL
  have hmeas : Measurable T.apply := measurable_homothety_apply T
  change Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) =
    ENNReal.ofReal (T.L ^ d) • Measure.map T.apply (Measure.pi (fun _ : Fin d => (volume : Measure ℝ)))
  refine Measure.pi_eq (fun s hs => ?_)
  have hpre : T.apply ⁻¹' (Set.pi Set.univ s) =
      Set.pi Set.univ (fun j : Fin d => (fun t : ℝ => T.b j + T.L * t) ⁻¹' s j) := by
    ext y; simp [Homothety.apply]
  have h1d : ∀ j : Fin d,
      (volume : Measure ℝ) ((fun t : ℝ => T.b j + T.L * t) ⁻¹' s j) =
      ENNReal.ofReal T.L⁻¹ * (volume : Measure ℝ) (s j) := by
    intro j
    have hcomp : (fun t : ℝ => T.b j + T.L * t) ⁻¹' s j =
        (fun t : ℝ => T.L * t) ⁻¹' ((fun u : ℝ => T.b j + u) ⁻¹' s j) := rfl
    rw [hcomp, Real.volume_preimage_mul_left hL.ne', measure_preimage_add,
      abs_of_pos (inv_pos.mpr hL)]
  symm
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hmeas (MeasurableSet.univ_pi hs),
    hpre, Measure.pi_pi]
  simp_rw [h1d]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr hL.le), inv_pow, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

private lemma measurableSet_image_homothety_apply {d : ℕ} (T : Homothety d)
    {S : Set (Euc d)} (hS : MeasurableSet S) :
    MeasurableSet (T.apply '' S) := by
  have hEq : T.apply '' S = T.inv ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [Set.mem_preimage, homothety_inv_apply]
      exact hy
    · intro hx; exact ⟨T.inv x, hx, homothety_apply_inv T x⟩
  rw [hEq]
  exact hS.preimage (measurable_homothety_inv T)

private lemma setIntegral_homothety_apply {d : ℕ} (T : Homothety d)
    {S : Set (Euc d)} (hS : MeasurableSet S) {f : Euc d → ℝ} (hf : Measurable f) :
    ∫ x in T.apply '' S, f x = T.L ^ d * ∫ y in S, f (T.apply y) := by
  have hL : 0 < T.L := T.hL
  have hmeas : Measurable T.apply := measurable_homothety_apply T
  have hIS : MeasurableSet (T.apply '' S) := measurableSet_image_homothety_apply T hS
  have hpre : T.apply ⁻¹' (T.apply '' S) = S :=
    Set.preimage_image_eq S (homothety_apply_injective T)
  conv_lhs => rw [volume_eq_smul_map_homothety_apply T]
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, setIntegral_map hIS hf.aestronglyMeasurable hmeas.aemeasurable, hpre]

/-! ### Section 3: Depth-Slice Invariance and Transposition Bounded Differences -/

private lemma updateDepthSlice_self {d : ℕ} {p : ℝ} {m P0 : ℕ}
    (ω : StageSampleSpace d p m P0) (k : Fin m) :
    updateDepthSlice ω k (ω k) = ω := by
  funext j
  unfold updateDepthSlice
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma updateDepthSlice_apply_same {d : ℕ} {p : ℝ} {m P0 : ℕ}
    (ω : StageSampleSpace d p m P0) (k : Fin m)
    (π : (pid : Fin (numParents d p m P0 (k.1 + 1))) →
      Equiv.Perm (Fin (wordsPerParent d p m P0 (k.1 + 1)))) :
    updateDepthSlice ω k π k = π := by
  simp [updateDepthSlice]

private lemma updateDepthSlice_updateDepthSlice {d : ℕ} {p : ℝ} {m P0 : ℕ}
    (ω : StageSampleSpace d p m P0) (k : Fin m)
    (π₁ π₂ : (pid : Fin (numParents d p m P0 (k.1 + 1))) →
      Equiv.Perm (Fin (wordsPerParent d p m P0 (k.1 + 1)))) :
    updateDepthSlice (updateDepthSlice ω k π₁) k π₂ = updateDepthSlice ω k π₂ := by
  funext j
  unfold updateDepthSlice
  split_ifs <;> rfl

private lemma condExpectAtDepth_updateDepthSlice {d : ℕ} [NeZero d] {p : ℝ} {m P0 : ℕ}
    (k : Fin m) (X : StageSampleSpace d p m P0 → ℝ)
    (ω : StageSampleSpace d p m P0)
    (π : (pid : Fin (numParents d p m P0 (k.1 + 1))) →
      Equiv.Perm (Fin (wordsPerParent d p m P0 (k.1 + 1)))) :
    condExpectAtDepth k X (updateDepthSlice ω k π) = condExpectAtDepth k X ω := by
  unfold condExpectAtDepth
  congr 1; funext π'
  rw [updateDepthSlice_updateDepthSlice]

private lemma densityF_updateDepthSlice_of_le {d : ℕ} [NeZero d] {p : ℝ} {m P0 : ℕ}
    (ω : StageSampleSpace d p m P0) (k : Fin m)
    (π : (pid : Fin (numParents d p m P0 (k.1 + 1))) →
      Equiv.Perm (Fin (wordsPerParent d p m P0 (k.1 + 1))))
    {s : ℕ} (hs : s ≤ k.1) (x : Euc d) :
    densityF d p m P0 (updateDepthSlice ω k π) s x = densityF d p m P0 ω s x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hsm : s < m := by omega
    have hne : (⟨s, hsm⟩ : Fin m) ≠ k := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hbit : bitAt d p m P0 (updateDepthSlice ω k π) ⟨s, hsm⟩ x =
        bitAt d p m P0 ω ⟨s, hsm⟩ x := by
      unfold bitAt updateDepthSlice
      simp [hne]
    conv_lhs => unfold densityF
    conv_rhs => unfold densityF
    simp only [hsm, ↓reduceDIte, ih (by omega), hbit]

private lemma densityF_swap_eq_of_ne {d : ℕ} [NeZero d] {p : ℝ} {m P0 : ℕ}
    (ω : StageSampleSpace d p m P0) (k : Fin m)
    (π : (pid : Fin (numParents d p m P0 (k.1 + 1))) →
      Equiv.Perm (Fin (wordsPerParent d p m P0 (k.1 + 1))))
    (pid : Fin (numParents d p m P0 (k.1 + 1)))
    (w₁ w₂ : Fin (wordsPerParent d p m P0 (k.1 + 1)))
    (x : Euc d)
    (houtside : ¬ (parentIdx d p m P0 (k.1 + 1) x = pid ∧
      ((localWordAndPos d p m P0 (k.1 + 1) x).1 = w₁ ∨
       (localWordAndPos d p m P0 (k.1 + 1) x).1 = w₂))) :
    densityF d p m P0 (updateDepthSlice ω k (Function.update π pid (π pid * Equiv.swap w₁ w₂)))
        (k.1 + 1) x =
      densityF d p m P0 (updateDepthSlice ω k π) (k.1 + 1) x := by
  have hprev :
      densityF d p m P0 (updateDepthSlice ω k (Function.update π pid (π pid * Equiv.swap w₁ w₂))) k.1 x =
      densityF d p m P0 (updateDepthSlice ω k π) k.1 x := by
    rw [densityF_updateDepthSlice_of_le ω k _ le_rfl, densityF_updateDepthSlice_of_le ω k _ le_rfl]
  have hval_eq :
      updateDepthSlice ω k (Function.update π pid (π pid * Equiv.swap w₁ w₂)) k
        (parentIdx d p m P0 (k.1 + 1) x) (localWordAndPos d p m P0 (k.1 + 1) x).1 =
      updateDepthSlice ω k π k
        (parentIdx d p m P0 (k.1 + 1) x) (localWordAndPos d p m P0 (k.1 + 1) x).1 := by
    rw [updateDepthSlice_apply_same, updateDepthSlice_apply_same]
    by_cases hpid : parentIdx d p m P0 (k.1 + 1) x = pid
    · have hne1 : (localWordAndPos d p m P0 (k.1 + 1) x).1 ≠ w₁ := fun h => houtside ⟨hpid, Or.inl h⟩
      have hne2 : (localWordAndPos d p m P0 (k.1 + 1) x).1 ≠ w₂ := fun h => houtside ⟨hpid, Or.inr h⟩
      rw [hpid, Function.update_self]
      simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · rw [Function.update_of_ne hpid]
  have hbit :
      bitAt d p m P0 (updateDepthSlice ω k (Function.update π pid (π pid * Equiv.swap w₁ w₂))) k x =
      bitAt d p m P0 (updateDepthSlice ω k π) k x := by
    unfold bitAt
    dsimp only
    simp only [hval_eq]
  conv_lhs => unfold densityF
  conv_rhs => unfold densityF
  simp only [k.2, ↓reduceDIte, hprev, hbit]

/-- Each single four-cell word `(pid, w)` inside `Q = (0,1)^d` is contained in an explicit
half-open coordinate box of volume `4 ρ_k^d`. -/
private lemma word_cell_subset_box {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} {m P0 k : ℕ} (hk1 : 1 ≤ k) (hP0 : 2 ≤ P0)
    (pid : Fin (numParents d p m P0 k)) (w : Fin (wordsPerParent d p m P0 k)) :
    ∃ (lo hi : Euc d),
      (∀ j : Fin d, lo j ≤ hi j) ∧
      volume (Set.pi Set.univ (fun j : Fin d => Set.Ico (lo j) (hi j))) =
        ENNReal.ofReal (4 * (meshRho p m P0 k) ^ d) ∧
      ∀ u ∈ unitCube d,
        parentIdx d p m P0 k u = pid →
        (localWordAndPos d p m P0 k u).1 = w →
        u ∈ Set.pi Set.univ (fun j : Fin d => Set.Ico (lo j) (hi j)) := by
  set ek := rhoExp p m P0 k
  set ep := rhoExp p m P0 (k - 1)
  set s := subdivExp p m P0 k
  set ρ := meshRho p m P0 k
  have hρ_pos : 0 < ρ := meshRho_pos p m P0 k
  have hs_ge : 16 ≤ s := subdivExp_ge_sixteen hk1 hP0
  have hep_le : ep ≤ ek := rhoExp_mono p m P0 (Nat.sub_le k 1)
  have hs_eq : ep + s = ek := by change ep + (ek - ep) = ek; omega
  rcases hd with rfl | rfl
  · set c_base : ℕ := pid.val * 2 ^ s + w.val * 4
    refine ⟨fun _ => (c_base : ℝ) * ρ, fun _ => ((c_base : ℝ) + 4) * ρ, ?_, ?_, ?_⟩
    · intro j; nlinarith
    · change (Measure.pi (fun _ : Fin 1 => (volume : Measure ℝ)))
          (Set.pi Set.univ (fun _ => Set.Ico ((c_base : ℝ) * ρ) (((c_base : ℝ) + 4) * ρ))) =
          ENNReal.ofReal (4 * ρ ^ 1)
      rw [Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, Real.volume_Ico]
      congr 1; ring
    · intro u hu hpid hwid j _
      fin_cases j
      have hu0 : 0 < u 0 ∧ u 0 < 1 := hu 0 (Set.mem_univ 0)
      have hdiv : gridCoord ep (u 0) = gridCoord ek (u 0) / 2 ^ s :=
        gridCoord_div_pow_of_Ioo hs_eq hu0.1 hu0.2
      have hpid_val := congrArg Fin.val hpid
      have hwid_val := congrArg Fin.val hwid
      simp only [parentIdx, localWordAndPos, ↓reduceDIte, ↓reduceIte] at hpid_val hwid_val
      have hwp : wordsPerParent 1 p m P0 k = 2 ^ (s - 2) := by unfold wordsPerParent; simp [s]
      have hpow_s : 2 ^ s = 4 * 2 ^ (s - 2) := by
        have h1 : s = (s - 2) + 2 := by omega
        calc 2 ^ s = 2 ^ ((s - 2) + 2) := by rw [← h1]
          _ = 2 ^ (s - 2) * 2 ^ 2 := pow_add 2 (s - 2) 2
          _ = 4 * 2 ^ (s - 2) := by ring
      have hc0_lt : gridCoord ek (u 0) % 2 ^ s / 4 < wordsPerParent 1 p m P0 k := by
        rw [hwp]
        have := Nat.mod_lt (gridCoord ek (u 0)) (show 0 < 2 ^ s by positivity)
        omega
      rw [Nat.mod_eq_of_lt hc0_lt] at hwid_val
      have h1 := Nat.div_add_mod (gridCoord ek (u 0)) (2 ^ s)
      have h2 := Nat.div_add_mod (gridCoord ek (u 0) % 2 ^ s) 4
      have hmod4 : (gridCoord ek (u 0) % 2 ^ s) % 4 < 4 := Nat.mod_lt _ (by decide)
      have hgc_eq : gridCoord ek (u 0) = c_base + (gridCoord ek (u 0) % 2 ^ s) % 4 := by
        dsimp only [c_base]
        have hq : gridCoord ek (u 0) / 2 ^ s = pid.val := by rw [← hdiv]; exact hpid_val
        have hr : gridCoord ek (u 0) % 2 ^ s / 4 = w.val := hwid_val
        rw [hq] at h1; rw [hr] at h2
        linarith
      have hb := gridCoord_bounds_of_Ioo (e := ek) hu0.1 hu0.2
      have hlo : (c_base : ℝ) ≤ (gridCoord ek (u 0) : ℝ) := by
        have : c_base ≤ gridCoord ek (u 0) := by omega
        exact_mod_cast this
      have hhi : (gridCoord ek (u 0) : ℝ) + 1 ≤ (c_base : ℝ) + 4 := by
        have : gridCoord ek (u 0) + 1 ≤ c_base + 4 := by omega
        exact_mod_cast this
      exact ⟨by change (c_base : ℝ) * (2 : ℝ) ^ (-(ek : ℤ)) ≤ u 0; nlinarith [hb.1],
             by change u 0 < ((c_base : ℝ) + 4) * (2 : ℝ) ^ (-(ek : ℤ)); nlinarith [hb.2]⟩
  · set p0 : ℕ := pid.val / 2 ^ ep
    set p1 : ℕ := pid.val % 2 ^ ep
    set w0 : ℕ := w.val / 2 ^ (s - 1)
    set w1 : ℕ := w.val % 2 ^ (s - 1)
    set c : Fin 2 → ℕ := fun j => if j.1 = 0 then p0 * 2 ^ s + 2 * w0 else p1 * 2 ^ s + 2 * w1
    refine ⟨fun j => (c j : ℝ) * ρ, fun j => ((c j : ℝ) + 2) * ρ, ?_, ?_, ?_⟩
    · intro j; nlinarith
    · change (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)))
          (Set.pi Set.univ (fun j : Fin 2 => Set.Ico ((c j : ℝ) * ρ) (((c j : ℝ) + 2) * ρ))) =
          ENNReal.ofReal (4 * ρ ^ 2)
      rw [Measure.pi_pi, Fin.prod_univ_two]
      simp only [Real.volume_Ico]
      rw [← ENNReal.ofReal_mul (by nlinarith)]
      congr 1; ring
    · intro u hu hpid hwid j _
      have hu0 : 0 < u 0 ∧ u 0 < 1 := hu 0 (Set.mem_univ 0)
      have hu1 : 0 < u 1 ∧ u 1 < 1 := hu 1 (Set.mem_univ 1)
      have hdiv0 : gridCoord ep (u 0) = gridCoord ek (u 0) / 2 ^ s :=
        gridCoord_div_pow_of_Ioo hs_eq hu0.1 hu0.2
      have hdiv1 : gridCoord ep (u 1) = gridCoord ek (u 1) / 2 ^ s :=
        gridCoord_div_pow_of_Ioo hs_eq hu1.1 hu1.2
      have hpid_val := congrArg Fin.val hpid
      have hwid_val := congrArg Fin.val hwid
      simp only [parentIdx, localWordAndPos, show ¬ (2 : ℕ) = 1 by decide,
        show (1 : ℕ) < 2 by decide, ↓reduceDIte, ↓reduceIte] at hpid_val hwid_val
      change (gridCoord ep (u 0) * 2 ^ ep + gridCoord ep (u 1)) % numParents 2 p m P0 k =
        pid.val at hpid_val
      change (gridCoord ek (u 0) % 2 ^ s / 2 * 2 ^ (s - 1) + gridCoord ek (u 1) % 2 ^ s / 2) %
        wordsPerParent 2 p m P0 k = w.val at hwid_val
      have hnp : numParents 2 p m P0 k = 2 ^ ep * 2 ^ ep := by
        unfold numParents; simp [ep, sq]
      have hlu_pid : gridCoord ep (u 0) * 2 ^ ep + gridCoord ep (u 1) < numParents 2 p m P0 k := by
        rw [hnp]
        have h0 := gridCoord_lt ep (u 0); have h1 := gridCoord_lt ep (u 1); nlinarith
      rw [Nat.mod_eq_of_lt hlu_pid] at hpid_val
      have hp0_eq : gridCoord ep (u 0) = p0 := by
        dsimp only [p0]; rw [← hpid_val, mul_comm (gridCoord ep (u 0)) (2 ^ ep)]
        have h1 := gridCoord_lt ep (u 1)
        have hpos : 0 < 2 ^ ep := by positivity
        rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt h1, add_zero]
      have hp1_eq : gridCoord ep (u 1) = p1 := by
        dsimp only [p1]; rw [← hpid_val, mul_comm (gridCoord ep (u 0)) (2 ^ ep)]
        have h1 := gridCoord_lt ep (u 1)
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      have hwp : wordsPerParent 2 p m P0 k = 2 ^ (s - 1) * 2 ^ (s - 1) := by
        unfold wordsPerParent; rw [← pow_add]; congr 1
        change 2 * s - 2 = (s - 1) + (s - 1); omega
      have hpow_s : 2 ^ s = 2 * 2 ^ (s - 1) := by
        have h1 : s = (s - 1) + 1 := by omega
        calc 2 ^ s = 2 ^ ((s - 1) + 1) := by rw [← h1]
          _ = 2 ^ (s - 1) * 2 ^ 1 := pow_add 2 (s - 1) 1
          _ = 2 * 2 ^ (s - 1) := by ring
      have hw_lt : ∀ j' : Fin 2, gridCoord ek (u j') % 2 ^ s / 2 < 2 ^ (s - 1) := by
        intro j'
        have := Nat.mod_lt (gridCoord ek (u j')) (show 0 < 2 ^ s by positivity)
        omega
      have hlu_wid : gridCoord ek (u 0) % 2 ^ s / 2 * 2 ^ (s - 1) +
          gridCoord ek (u 1) % 2 ^ s / 2 < wordsPerParent 2 p m P0 k := by
        rw [hwp]
        have h0 : gridCoord ek (u 0) % 2 ^ s / 2 + 1 ≤ 2 ^ (s - 1) := hw_lt 0
        have h1 := hw_lt 1
        have hmul := Nat.mul_le_mul_right (2 ^ (s - 1)) h0
        linarith
      rw [Nat.mod_eq_of_lt hlu_wid] at hwid_val
      have hw0_eq : gridCoord ek (u 0) % 2 ^ s / 2 = w0 := by
        dsimp only [w0]; rw [← hwid_val, mul_comm (gridCoord ek (u 0) % 2 ^ s / 2) (2 ^ (s - 1))]
        have h1 := hw_lt 1
        have hpos : 0 < 2 ^ (s - 1) := by positivity
        rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt h1, add_zero]
      have hw1_eq : gridCoord ek (u 1) % 2 ^ s / 2 = w1 := by
        dsimp only [w1]; rw [← hwid_val, mul_comm (gridCoord ek (u 0) % 2 ^ s / 2) (2 ^ (s - 1))]
        have h1 := hw_lt 1
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      have hgc_bounds : ∀ j' : Fin 2, c j' ≤ gridCoord ek (u j') ∧ gridCoord ek (u j') < c j' + 2 := by
        intro j'
        fin_cases j'
        · have h1 := Nat.div_add_mod (gridCoord ek (u 0)) (2 ^ s)
          have h2 := Nat.div_add_mod (gridCoord ek (u 0) % 2 ^ s) 2
          have hm2 := Nat.mod_lt (gridCoord ek (u 0) % 2 ^ s) (by decide : 0 < 2)
          have hq : gridCoord ek (u 0) / 2 ^ s = p0 := by rw [← hdiv0]; exact hp0_eq
          have hcomm : 2 ^ s * p0 = p0 * 2 ^ s := mul_comm _ _
          dsimp only [c]; simp only [↓reduceIte]
          change p0 * 2 ^ s + 2 * w0 ≤ gridCoord ek (u 0) ∧
            gridCoord ek (u 0) < p0 * 2 ^ s + 2 * w0 + 2
          rw [hq] at h1; rw [hw0_eq] at h2; omega
        · have h1 := Nat.div_add_mod (gridCoord ek (u 1)) (2 ^ s)
          have h2 := Nat.div_add_mod (gridCoord ek (u 1) % 2 ^ s) 2
          have hm2 := Nat.mod_lt (gridCoord ek (u 1) % 2 ^ s) (by decide : 0 < 2)
          have hq : gridCoord ek (u 1) / 2 ^ s = p1 := by rw [← hdiv1]; exact hp1_eq
          have hcomm : 2 ^ s * p1 = p1 * 2 ^ s := mul_comm _ _
          dsimp only [c]; simp only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
          change p1 * 2 ^ s + 2 * w1 ≤ gridCoord ek (u 1) ∧
            gridCoord ek (u 1) < p1 * 2 ^ s + 2 * w1 + 2
          rw [hq] at h1; rw [hw1_eq] at h2; omega
      have huj := hu j (Set.mem_univ j)
      have hb := gridCoord_bounds_of_Ioo (e := ek) huj.1 huj.2
      have hgb := hgc_bounds j
      have hlo : (c j : ℝ) ≤ (gridCoord ek (u j) : ℝ) := by exact_mod_cast hgb.1
      have hhi : (gridCoord ek (u j) : ℝ) + 1 ≤ (c j : ℝ) + 2 := by
        have : gridCoord ek (u j) + 1 ≤ c j + 2 := by omega
        exact_mod_cast this
      exact ⟨by change (c j : ℝ) * (2 : ℝ) ^ (-(ek : ℤ)) ≤ u j; nlinarith [hb.1],
             by change u j < ((c j : ℝ) + 2) * (2 : ℝ) ^ (-(ek : ℤ)); nlinarith [hb.2]⟩

/-- Bounded-differences estimate for `configIntegral` under a single transposition at depth `k`. -/
private lemma configIntegral_swap_diff_le
    {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ} {m P0 : ℕ} (hP0 : 2 ≤ P0)
    (prev : (i : ℕ) → 1 ≤ i → i < m → StageRealization d p i)
    (k : Fin m) (cfg : NormConfig d p m P0 (k.1 + 1))
    (ω : StageSampleSpace d p m P0)
    (π : (pid : Fin (numParents d p m P0 (k.1 + 1))) →
      Equiv.Perm (Fin (wordsPerParent d p m P0 (k.1 + 1))))
    (pid : Fin (numParents d p m P0 (k.1 + 1)))
    (w₁ w₂ : Fin (wordsPerParent d p m P0 (k.1 + 1))) :
    |configIntegral prev cfg (updateDepthSlice ω k (Function.update π pid (π pid * Equiv.swap w₁ w₂))) -
      configIntegral prev cfg (updateDepthSlice ω k π)| ≤
      8 * (momentExp p : ℝ) * (2 : ℝ) ^ (m * momentExp p) * (meshRho p m P0 (k.1 + 1)) ^ d := by
  let kk := k.1 + 1
  let ρ := meshRho p m P0 kk
  let n := momentExp p
  let M_bd : ℝ := (2 : ℝ) ^ (m * n)
  let ω₁ := updateDepthSlice ω k π
  let ω₂ := updateDepthSlice ω k (Function.update π pid (π pid * Equiv.swap w₁ w₂))
  have hk1 : 1 ≤ kk := Nat.succ_le_succ (Nat.zero_le _)
  have hρ_pos : 0 < ρ := meshRho_pos p m P0 kk
  have hM_nn : 0 ≤ M_bd := by positivity
  let fac : StageSampleSpace d p m P0 → Fin cfg.r_len → Euc d → ℝ := fun ω' i x =>
    if hlt : cfg.tmpl i < m then
      (cfg.hom i).pushFn ((prev (cfg.tmpl i) (cfg.htmpl_ge i) hlt).F (cfg.depth i)) x
    else
      (cfg.hom i).pushFn (densityF d p m P0 ω' (cfg.depth i)) x
  let g : StageSampleSpace d p m P0 → Euc d → ℝ := fun ω' x => ∏ i : Fin cfg.r_len, fac ω' i x
  have hfac_meas : ∀ ω' i, Measurable (fac ω' i) := by
    intro ω' i; dsimp only [fac]
    split_ifs with hlt
    · exact measurable_pushFn _ (measurable_densityF _ _ _ _ _ _)
    · exact measurable_pushFn _ (measurable_densityF _ _ _ _ _ _)
  have hg_meas : ∀ ω', Measurable (g ω') := fun ω' =>
    Finset.measurable_prod Finset.univ (fun i _ => hfac_meas ω' i)
  have hfac_nn : ∀ ω' i x, 0 ≤ fac ω' i x := by
    intro ω' i x; dsimp only [fac]
    split_ifs with hlt
    · exact pushFn_nonneg _ (densityF_nonneg _ _ _ _ _ _) _
    · exact pushFn_nonneg _ (densityF_nonneg _ _ _ _ _ _) _
  have hfac_le : ∀ ω' i x, fac ω' i x ≤ (2 : ℝ) ^ m := by
    intro ω' i x; dsimp only [fac]
    split_ifs with hlt
    · refine pushFn_le_pow _ (by positivity) (fun u => ?_) _
      exact le_trans (densityF_le_pow _ _ _ _ _ (cfg.hdepth_le i) u)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (cfg.htmpl_le i))
    · have htm : cfg.tmpl i = m := by have := cfg.htmpl_le i; omega
      refine pushFn_le_pow _ (by positivity) (fun u => ?_) _
      exact densityF_le_pow _ _ _ _ _ (by have := cfg.hdepth_le i; omega) u
  have hg_nn : ∀ ω' x, 0 ≤ g ω' x := fun ω' x => Finset.prod_nonneg (fun i _ => hfac_nn ω' i x)
  have hg_le : ∀ ω' x, g ω' x ≤ M_bd := by
    intro ω' x
    calc g ω' x ≤ ∏ _i : Fin cfg.r_len, (2 : ℝ) ^ m :=
          prod_le_prod_nonneg Finset.univ (fun i _ => hfac_nn ω' i x) (fun i _ => hfac_le ω' i x)
      _ = ((2 : ℝ) ^ m) ^ cfg.r_len := by simp
      _ = (2 : ℝ) ^ (m * cfg.r_len) := (pow_mul (2 : ℝ) m cfg.r_len).symm
      _ ≤ M_bd := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul_left m cfg.hr_len)
  have hJ_fin : volume (axisBox cfg.aJ cfg.bJ) < ⊤ := by
    have hvolQ : volume (unitCube d) = 1 := by
      unfold unitCube
      change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ)))
          (Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1)) = 1
      rw [Measure.pi_pi]; simp [Real.volume_Ioo]
    exact lt_of_le_of_lt (measure_mono cfg.hJQ) (by rw [hvolQ]; exact ENNReal.one_lt_top)
  have hg_int : ∀ ω', IntegrableOn (g ω') (axisBox cfg.aJ cfg.bJ) volume := by
    intro ω'
    refine Integrable.mono' (integrableOn_const (C := M_bd) hJ_fin.ne)
      (hg_meas ω').aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hg_nn ω' x)]; exact hg_le ω' x
  obtain ⟨lo₁, hi₁, _, hvol₁, hsub₁⟩ := word_cell_subset_box hd hk1 hP0 pid w₁
  obtain ⟨lo₂, hi₂, _, hvol₂, hsub₂⟩ := word_cell_subset_box hd hk1 hP0 pid w₂
  let B₁ : Set (Euc d) := Set.pi Set.univ (fun j : Fin d => Set.Ico (lo₁ j) (hi₁ j))
  let B₂ : Set (Euc d) := Set.pi Set.univ (fun j : Fin d => Set.Ico (lo₂ j) (hi₂ j))
  have hB₁_meas : MeasurableSet B₁ := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have hB₂_meas : MeasurableSet B₂ := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  let Diff_i : Fin cfg.r_len → Set (Euc d) := fun i =>
    if cfg.tmpl i = m ∧ cfg.depth i = kk then
      (cfg.hom i).apply '' B₁ ∪ (cfg.hom i).apply '' B₂
    else ∅
  let DiffSet : Set (Euc d) := ⋃ i : Fin cfg.r_len, Diff_i i
  have hDiff_i_meas : ∀ i, MeasurableSet (Diff_i i) := by
    intro i; dsimp only [Diff_i]
    split_ifs
    · exact (measurableSet_image_homothety_apply _ hB₁_meas).union
        (measurableSet_image_homothety_apply _ hB₂_meas)
    · exact MeasurableSet.empty
  have hDiffSet_meas : MeasurableSet DiffSet := MeasurableSet.iUnion hDiff_i_meas
  have hvol_image : ∀ (H : Homothety d) (B : Set (Euc d)), MeasurableSet B →
      volume (H.apply '' B) = ENNReal.ofReal (H.L ^ d) * volume B := by
    intro H B hB
    have hIB : MeasurableSet (H.apply '' B) := measurableSet_image_homothety_apply H hB
    conv_lhs => rw [volume_eq_smul_map_homothety_apply H]
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_homothety_apply H) hIB,
      Set.preimage_image_eq B (homothety_apply_injective H)]
  have hDiff_i_vol : ∀ i : Fin cfg.r_len, volume (Diff_i i) ≤ ENNReal.ofReal (8 * ρ ^ d) := by
    intro i; dsimp only [Diff_i]
    split_ifs with hact
    · have hL_le1 : (cfg.hom i).L ≤ 1 := (cfg.hact_scale i hact.1 hact.2).2
      have hLd_le1 : (cfg.hom i).L ^ d ≤ 1 := pow_le_one₀ (cfg.hom i).hL.le hL_le1
      calc volume ((cfg.hom i).apply '' B₁ ∪ (cfg.hom i).apply '' B₂)
          ≤ volume ((cfg.hom i).apply '' B₁) + volume ((cfg.hom i).apply '' B₂) :=
            measure_union_le _ _
        _ = ENNReal.ofReal ((cfg.hom i).L ^ d) * ENNReal.ofReal (4 * ρ ^ d) +
            ENNReal.ofReal ((cfg.hom i).L ^ d) * ENNReal.ofReal (4 * ρ ^ d) := by
            rw [hvol_image _ _ hB₁_meas, hvol_image _ _ hB₂_meas, hvol₁, hvol₂]
        _ ≤ ENNReal.ofReal 1 * ENNReal.ofReal (4 * ρ ^ d) +
            ENNReal.ofReal 1 * ENNReal.ofReal (4 * ρ ^ d) := by
            gcongr
        _ = ENNReal.ofReal (8 * ρ ^ d) := by
            rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    · simp
  have hDiffSet_vol : volume DiffSet ≤ ENNReal.ofReal (8 * (n : ℝ) * ρ ^ d) := by
    calc volume DiffSet
        ≤ ∑ i : Fin cfg.r_len, volume (Diff_i i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin cfg.r_len, ENNReal.ofReal (8 * ρ ^ d) :=
          Finset.sum_le_sum (fun i _ => hDiff_i_vol i)
      _ = (cfg.r_len : ℝ≥0∞) * ENNReal.ofReal (8 * ρ ^ d) := by simp
      _ = ENNReal.ofReal ((cfg.r_len : ℝ) * (8 * ρ ^ d)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (8 * (n : ℝ) * ρ ^ d) := by
          apply ENNReal.ofReal_le_ofReal
          have hr : (cfg.r_len : ℝ) ≤ (n : ℝ) := by exact_mod_cast cfg.hr_len
          nlinarith [show 0 ≤ ρ ^ d by positivity]
  have hEq_outside : ∀ x, x ∉ DiffSet → g ω₂ x = g ω₁ x := by
    intro x hx
    refine Finset.prod_congr rfl (fun i _ => ?_)
    dsimp only [fac]
    split_ifs with hlt
    · rfl
    · have htm : cfg.tmpl i = m := by have := cfg.htmpl_le i; omega
      have hdk : cfg.depth i ≤ kk := cfg.hdepth_act i htm
      unfold Homothety.pushFn
      split_ifs with hu
      · by_cases hdeq : cfg.depth i = kk
        · rw [hdeq]
          refine densityF_swap_eq_of_ne ω k π pid w₁ w₂ ((cfg.hom i).inv x) ?_
          rintro ⟨hpid, hw | hw⟩
          · apply hx; refine Set.mem_iUnion.mpr ⟨i, ?_⟩
            dsimp only [Diff_i]
            simp only [htm, hdeq, and_self, ↓reduceIte]
            exact Or.inl ⟨(cfg.hom i).inv x, hsub₁ _ hu hpid hw, homothety_apply_inv _ x⟩
          · apply hx; refine Set.mem_iUnion.mpr ⟨i, ?_⟩
            dsimp only [Diff_i]
            simp only [htm, hdeq, and_self, ↓reduceIte]
            exact Or.inr ⟨(cfg.hom i).inv x, hsub₂ _ hu hpid hw, homothety_apply_inv _ x⟩
        · have hdle : cfg.depth i ≤ k.1 := by omega
          rw [densityF_updateDepthSlice_of_le ω k _ hdle,
              densityF_updateDepthSlice_of_le ω k _ hdle]
      · rfl
  have hpt : ∀ x, |g ω₂ x - g ω₁ x| ≤ DiffSet.indicator (fun _ => M_bd) x := by
    intro x
    by_cases hx : x ∈ DiffSet
    · rw [Set.indicator_of_mem hx, abs_le]
      exact ⟨by linarith [hg_nn ω₂ x, hg_le ω₁ x], by linarith [hg_nn ω₁ x, hg_le ω₂ x]⟩
    · rw [Set.indicator_of_notMem hx, hEq_outside x hx, sub_self, abs_zero]
  have hind_int : IntegrableOn (DiffSet.indicator (fun _ => M_bd)) (axisBox cfg.aJ cfg.bJ) volume :=
    (integrableOn_const (C := M_bd) hJ_fin.ne).indicator hDiffSet_meas
  have hcfg_eq : ∀ ω' : StageSampleSpace d p m P0,
      configIntegral prev cfg ω' = ∫ x in axisBox cfg.aJ cfg.bJ, g ω' x := fun _ => rfl
  rw [show configIntegral prev cfg (updateDepthSlice ω k (Function.update π pid (π pid * Equiv.swap w₁ w₂))) =
        ∫ x in axisBox cfg.aJ cfg.bJ, g ω₂ x from hcfg_eq ω₂,
      show configIntegral prev cfg (updateDepthSlice ω k π) =
        ∫ x in axisBox cfg.aJ cfg.bJ, g ω₁ x from hcfg_eq ω₁]
  rw [← integral_sub (hg_int ω₂) (hg_int ω₁)]
  calc |∫ x in axisBox cfg.aJ cfg.bJ, (g ω₂ x - g ω₁ x)|
      ≤ ∫ x in axisBox cfg.aJ cfg.bJ, |g ω₂ x - g ω₁ x| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in axisBox cfg.aJ cfg.bJ, DiffSet.indicator (fun _ => M_bd) x :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hind_int (ae_of_all _ hpt)
    _ = ∫ x in axisBox cfg.aJ cfg.bJ ∩ DiffSet, M_bd := by
        rw [setIntegral_indicator hDiffSet_meas]
    _ = (volume (axisBox cfg.aJ cfg.bJ ∩ DiffSet)).toReal * M_bd := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
    _ ≤ (8 * (n : ℝ) * ρ ^ d) * M_bd := by
        have hvol_toReal : (volume (axisBox cfg.aJ cfg.bJ ∩ DiffSet)).toReal ≤ 8 * (n : ℝ) * ρ ^ d := by
          have hle : volume (axisBox cfg.aJ cfg.bJ ∩ DiffSet) ≤ ENNReal.ofReal (8 * (n : ℝ) * ρ ^ d) :=
            le_trans (measure_mono Set.inter_subset_right) hDiffSet_vol
          have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
          rwa [ENNReal.toReal_ofReal (by positivity)] at htr
        exact mul_le_mul_of_nonneg_right hvol_toReal hM_nn
    _ = 8 * (n : ℝ) * (2 : ℝ) ^ (m * n) * ρ ^ d := by dsimp only [M_bd]; ring

/-! ### Section 4: Unconditional Concentration and Union Bound -/

private lemma finProb_le_of_cond_slice
    {d : ℕ} {p : ℝ} {m P0 : ℕ} (k : Fin m)
    (P : StageSampleSpace d p m P0 → Prop) (C : ℝ)
    (hcond : ∀ ω : StageSampleSpace d p m P0,
      finProb (fun π_k => P (updateDepthSlice ω k π_k)) ≤ C) :
    finProb P ≤ C := by
  let Ω_all := StageSampleSpace d p m P0
  let Ω_k := (pid : Fin (numParents d p m P0 (k.1 + 1))) →
    Equiv.Perm (Fin (wordsPerParent d p m P0 (k.1 + 1)))
  have : Nonempty Ω_all := ⟨fun _ _ => 1⟩
  let e : Ω_all × Ω_k ≃ Ω_all × Ω_k :=
    { toFun := fun q => (updateDepthSlice q.1 k q.2, q.1 k)
      invFun := fun q => (updateDepthSlice q.1 k q.2, q.1 k)
      left_inv := fun ⟨ω, π⟩ => by
        dsimp only
        apply Prod.ext
        · exact (updateDepthSlice_updateDepthSlice ω k π (ω k)).trans (updateDepthSlice_self ω k)
        · exact updateDepthSlice_apply_same ω k π
      right_inv := fun ⟨ω, π⟩ => by
        dsimp only
        apply Prod.ext
        · exact (updateDepthSlice_updateDepthSlice ω k π (ω k)).trans (updateDepthSlice_self ω k)
        · exact updateDepthSlice_apply_same ω k π }
  have hsum_eq :
      ∑ ω : Ω_all, ∑ π : Ω_k, (if P (updateDepthSlice ω k π) then (1 : ℝ) else 0) =
      (Fintype.card Ω_k : ℝ) * ∑ ω : Ω_all, (if P ω then (1 : ℝ) else 0) := by
    rw [← Fintype.sum_prod_type']
    have hcomp := Equiv.sum_comp e (fun q : Ω_all × Ω_k => if P q.1 then (1 : ℝ) else 0)
    change ∑ q : Ω_all × Ω_k, (if P (e q).1 then (1 : ℝ) else 0) = _
    rw [hcomp, Fintype.sum_prod_type]
    have hinner : ∀ ω : Ω_all,
        ∑ _π : Ω_k, (if P ω then (1 : ℝ) else 0) =
        (Fintype.card Ω_k : ℝ) * (if P ω then (1 : ℝ) else 0) := fun ω => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hinner]
    rw [← Finset.mul_sum]
  have hprob_sum : ∀ {α : Type} [Fintype α] (Q : α → Prop),
      finProb Q = (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (if Q a then (1 : ℝ) else 0) := by
    intro α _ Q; unfold finProb
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_all_pos : (0 : ℝ) < (Fintype.card Ω_all : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_k_pos : (0 : ℝ) < (Fintype.card Ω_k : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have havg : finProb P = (Fintype.card Ω_all : ℝ)⁻¹ *
      ∑ ω : Ω_all, finProb (fun π : Ω_k => P (updateDepthSlice ω k π)) := by
    rw [hprob_sum P]
    simp_rw [hprob_sum (fun π : Ω_k => P (updateDepthSlice _ k π))]
    rw [← Finset.mul_sum, hsum_eq]
    dsimp only [Ω_all] at hcard_all_pos ⊢
    field_simp [hcard_all_pos.ne', hcard_k_pos.ne']
  rw [havg]
  calc (Fintype.card Ω_all : ℝ)⁻¹ *
        ∑ ω : Ω_all, finProb (fun π : Ω_k => P (updateDepthSlice ω k π))
      ≤ (Fintype.card Ω_all : ℝ)⁻¹ * ∑ _ω : Ω_all, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ω _ => hcond ω)) (by positivity)
    _ = C := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hcard_all_pos.ne']

private lemma finProb_rep_tail_le
    {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ} {m P0 : ℕ} (hP0 : 2 ≤ P0)
    (prev : (i : ℕ) → 1 ≤ i → i < m → StageRealization d p i)
    (k : Fin m) (rep : NormConfig d p m P0 (k.1 + 1)) :
    finProb (fun ω : StageSampleSpace d p m P0 =>
      epsLevel m (k.1 + 1) * (betaLevel p m P0 (k.1 + 1)) ^ d / 4 ≤
        |configIntegral prev rep ω - condExpectAtDepth k (configIntegral prev rep) ω|) ≤
      2 * Real.exp (-(epsLevel m (k.1 + 1)) ^ 2 * (betaLevel p m P0 (k.1 + 1)) ^ (2 * d) /
        (128 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
          (meshRho p m P0 (k.1 + 1)) ^ d)) := by
  let kk := k.1 + 1
  let ρ := meshRho p m P0 kk
  let n := momentExp p
  let u := epsLevel m kk * (betaLevel p m P0 kk) ^ d / 4
  let b_val : ℝ := 8 * (n : ℝ) * (2 : ℝ) ^ (m * n) * ρ ^ d
  have hk1 : 1 ≤ kk := Nat.succ_le_succ (Nat.zero_le _)
  have hρ_pos : 0 < ρ := meshRho_pos p m P0 kk
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr momentExp_pos
  have hu_pos : 0 < u := by
    dsimp only [u]; unfold epsLevel betaLevel
    have := meshRho_pos p m P0 (kk - 1)
    positivity
  have hb_nn : 0 ≤ b_val := by positivity
  have hMHk : (numParents d p m P0 kk : ℝ) * (wordsPerParent d p m P0 kk : ℝ) =
      (4 * ρ ^ d)⁻¹ := by
    set ep := rhoExp p m P0 (kk - 1)
    set ek := rhoExp p m P0 kk
    set s := subdivExp p m P0 kk
    have hs_ge : 16 ≤ s := subdivExp_ge_sixteen hk1 hP0
    have hep_le : ep ≤ ek := rhoExp_mono p m P0 (Nat.sub_le kk 1)
    have hds_ge2 : 2 ≤ d * s := by
      have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
      nlinarith
    have hexp_eq : d * ep + (d * s - 2) + 2 = d * ek := by
      have : ep + s = ek := by change ep + (ek - ep) = ek; omega
      have : d * ep + d * s = d * ek := by rw [← Nat.mul_add, this]
      omega
    have hprod_nat : numParents d p m P0 kk * wordsPerParent d p m P0 kk * 4 =
        (2 ^ ek) ^ d := by
      unfold numParents wordsPerParent
      change (2 ^ ep) ^ d * 2 ^ (d * s - 2) * 4 = (2 ^ ek) ^ d
      rw [← pow_mul, mul_comm ep d, ← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num,
        ← pow_add, hexp_eq, ← pow_mul, mul_comm ek d]
    have hρd : ρ ^ d = (((2 ^ ek) ^ d : ℕ) : ℝ)⁻¹ := by
      dsimp only [ρ]; unfold meshRho
      rw [zpow_neg, zpow_natCast, inv_pow]
      push_cast; rfl
    have hprod_r : ((numParents d p m P0 kk : ℝ) * (wordsPerParent d p m P0 kk : ℝ)) * 4 =
        (((2 ^ ek) ^ d : ℕ) : ℝ) := by exact_mod_cast hprod_nat
    have hpos_pow : (0 : ℝ) < (((2 ^ ek) ^ d : ℕ) : ℝ) := by positivity
    rw [hρd]
    field_simp [hpos_pow.ne']
    linarith
  have hSigma_eq :
      (∑ _pid : Fin (numParents d p m P0 kk),
        (wordsPerParent d p m P0 kk : ℝ) * b_val ^ 2) =
      16 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * n) * ρ ^ d := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    rw [hMHk]
    dsimp only [b_val]
    have h2pow : ((2 : ℝ) ^ (m * n)) ^ 2 = (2 : ℝ) ^ (2 * m * n) := by
      rw [← pow_mul]; congr 1; ring
    field_simp [hρ_pos.ne']
    rw [← h2pow]; ring
  have hSigma_pos : 0 < ∑ _pid : Fin (numParents d p m P0 kk),
      (wordsPerParent d p m P0 kk : ℝ) * b_val ^ 2 := by
    rw [hSigma_eq]; positivity
  refine finProb_le_of_cond_slice k _ _ (fun ω => ?_)
  let Z : ((pid : Fin (numParents d p m P0 kk)) →
      Equiv.Perm (Fin (wordsPerParent d p m P0 kk))) → ℝ :=
    fun π_k => configIntegral prev rep (updateDepthSlice ω k π_k)
  have hEq_pred : (fun π_k =>
      u ≤ |configIntegral prev rep (updateDepthSlice ω k π_k) -
        condExpectAtDepth k (configIntegral prev rep) (updateDepthSlice ω k π_k)|) =
      (fun π_k => u ≤ |Z π_k - finExpect Z|) := by
    funext π_k
    rw [condExpectAtDepth_updateDepthSlice]
    rfl
  rw [hEq_pred]
  have hconc := lem_3_3_perm_conc_proved
    (fun _ : Fin (numParents d p m P0 kk) => wordsPerParent d p m P0 kk)
    (fun _ => b_val) (fun _ => hb_nn) Z
    (fun π pid w₁ w₂ => configIntegral_swap_diff_le hd hP0 prev k rep ω π pid w₁ w₂)
    u hu_pos hSigma_pos
  refine le_trans hconc ?_
  apply le_of_eq
  congr 1; congr 1
  rw [hSigma_eq]
  dsimp only [u, n, ρ, kk]
  have hpow2d : ((betaLevel p m P0 (k.1 + 1)) ^ d) ^ 2 = (betaLevel p m P0 (k.1 + 1)) ^ (2 * d) := by
    rw [← pow_mul, mul_comm d 2]
  have hden_ne : (16 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
      (meshRho p m P0 (k.1 + 1)) ^ d) ≠ 0 := by positivity
  field_simp [hden_ne]
  rw [hpow2d]; ring

private lemma finProb_union_le {Ω : Type*} [Fintype Ω] {ι : Type*} (s : Finset ι)
    (P : ι → Ω → Prop) :
    finProb (fun ω => ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, finProb (P i) := by
  unfold finProb
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  norm_cast
  refine le_trans (Finset.card_le_card (fun ω hω => ?_)) Finset.card_biUnion_le
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hω ⊢
  exact hω

private lemma finProb_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    (h : ∀ ω, P ω → Q ω) : finProb P ≤ finProb Q := by
  unfold finProb
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast Finset.card_le_card (fun ω hω =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ω (Finset.mem_filter.mp hω).2⟩)

/-! ### Section 5: `StageSatisfiesP` and Proof of `product_stage_good_prob` -/

/-- Exact stage-`m` clause of `SatisfiesP` for fixed earlier realizations `prev` (`1 ≤ i < m`)
and a stage-`m` realization `R_m`. -/
def StageSatisfiesP (d : ℕ) [NeZero d] (p : ℝ) (m : ℕ)
    (prev : (i : ℕ) → 1 ≤ i → i < m → StageRealization d p i)
    (R_m : StageRealization d p m) : Prop :=
  ∀ (c : ZMod 2 × (Fin d → ZMod 4)) (r_len : ℕ), r_len ≤ momentExp p →
    ∀ (k : ℕ), 1 ≤ k → k ≤ m →
    ∀ (T : Fin r_len → IndexedCopy d) (B : Fin r_len → Block d)
      (s : Fin r_len → ℕ)
      (P : (i : Fin r_len) → Tile d p (T i).m)
      (aJ bJ : Euc d) (l : ℝ),
      0 < l →
      (∀ i, InBlock (T i) (B i) ∧ (B i).color = c) →
      (∀ i, (T i).m ≤ m) →
      (∀ i, s i ≤ (T i).m) →
      (∀ i, (T i).m = m → s i ≤ k) →
      (∀ i, l ≤ (T i).T.L) →
      (∀ j : Fin d, bJ j - aJ j ≤ l) →
      (∀ i, axisBox aJ bJ ⊆ (P i).image (T i).T) →
      (∀ i, (T i).m = m → s i = k →
        betaLevel p m R_m.P0 k * (T i).T.L ≤ l) →
      (∀ i₁ i₂, i₁ ≠ i₂ → (T i₁).m = m → s i₁ = k → (T i₂).m = m → s i₂ = k →
        ∀ B₀ : Block d, B₀.m = m → ¬ IsCloseAt p R_m.P0 R_m.delta B₀ k (T i₁) (T i₂)) →
      ∫⁻ x in axisBox aJ bJ,
          (∏ i : Fin r_len,
            ENNReal.ofReal ((T i).T.pushFn
              (if hlt : (T i).m < m then
                 (prev (T i).m (T i).hm hlt).F (s i)
               else
                 R_m.F (s i)) x)) ≤
        (∫⁻ x in axisBox aJ bJ,
          (∏ i : Fin r_len,
            ENNReal.ofReal ((T i).T.pushFn
              (if hlt : (T i).m < m then
                 (prev (T i).m (T i).hm hlt).F (s i)
               else
                 R_m.F (if (T i).m = m ∧ s i = k then k - 1 else s i)) x))) +
        ENNReal.ofReal (epsLevel m k * l ^ d)

/-- If every stage `m ≥ 1` of a sequence `seq` satisfies `StageSatisfiesP` relative to its
predecessors, then `seq` satisfies the full product estimate `SatisfiesP`. -/
theorem satisfiesP_of_stageSatisfiesP (d : ℕ) [NeZero d] (p : ℝ)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (h : ∀ (m : ℕ) (hm : 1 ≤ m),
      StageSatisfiesP d p m (fun i hi _ => seq i hi) (seq m hm)) :
    SatisfiesP d p seq := by
  intro c r_len hr_len m k hm hk1 hkm T B s P aJ bJ l hl hcol hm_le hs_le hs_k
    hl_le hJ_side hJ_tile hbeta hnotclose
  have hst := h m hm c r_len hr_len k hk1 hkm T B s P aJ bJ l hl hcol hm_le hs_le hs_k
    hl_le hJ_side hJ_tile hbeta hnotclose
  have heqL : ∀ x : Euc d,
      (∏ i : Fin r_len,
        ENNReal.ofReal ((T i).T.pushFn ((seq (T i).m (T i).hm).F (s i)) x)) =
      (∏ i : Fin r_len,
        ENNReal.ofReal ((T i).T.pushFn
          (if hlt : (T i).m < m then (seq (T i).m (T i).hm).F (s i)
           else (seq m hm).F (s i)) x)) := by
    intro x
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases hlt : (T i).m < m
    · simp [hlt]
    · have hm_eq : (T i).m = m := by have := hm_le i; omega
      simp only [hlt, ↓reduceDIte]
      have hF : (seq (T i).m (T i).hm).F (s i) = (seq m hm).F (s i) := by
        cases hm_eq; rfl
      rw [hF]
  have heqR : ∀ x : Euc d,
      (∏ i : Fin r_len,
        ENNReal.ofReal ((T i).T.pushFn
          ((seq (T i).m (T i).hm).F (if (T i).m = m ∧ s i = k then k - 1 else s i)) x)) =
      (∏ i : Fin r_len,
        ENNReal.ofReal ((T i).T.pushFn
          (if hlt : (T i).m < m then (seq (T i).m (T i).hm).F (s i)
           else (seq m hm).F (if (T i).m = m ∧ s i = k then k - 1 else s i)) x)) := by
    intro x
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases hlt : (T i).m < m
    · have hne : (T i).m ≠ m := by omega
      simp [hlt, hne]
    · have hm_eq : (T i).m = m := by have := hm_le i; omega
      simp only [hlt, ↓reduceDIte]
      have hF : (seq (T i).m (T i).hm).F (if (T i).m = m ∧ s i = k then k - 1 else s i) =
          (seq m hm).F (if (T i).m = m ∧ s i = k then k - 1 else s i) := by
        cases hm_eq; rfl
      rw [hF]
  simp_rw [heqL, heqR]
  exact hst

/-- Deterministic deduction: if every discretized representative at every depth `1 ≤ k ≤ m`
concentrates within `ε_{(m,k)} β_{(m,k)}^d / 4`, then `StageSatisfiesP` holds for every separated
tuple. -/
private lemma stageSatisfiesP_of_good
    {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ} (hp : 1 < p)
    {m : ℕ} (hm : 1 ≤ m)
    (prev : (i : ℕ) → 1 ≤ i → i < m → StageRealization d p i)
    {P0 : ℕ} (hP0 : 2 ≤ P0)
    {deltaExp : ℕ}
    (hdelta : (512 * stageLambda m : ℝ) * (2 : ℝ) ^ (-(deltaExp : ℤ)) ≤ tau m)
    {ζ : ℝ} (hζ_pos : 0 < ζ)
    (hζ_le : ζ ≤ min ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 m)
                      (tau m ^ conjExp p * meshRho p m P0 m / 8))
    (hper_k : ∀ k ∈ Finset.Icc 1 m,
      let ρ := meshRho p m P0 k
      let σ := meshRho p m P0 (k - 1)
      let δ := (2 : ℝ) ^ (-(deltaExp : ℤ))
      let ξ := δ * σ
      let β := betaLevel p m P0 k
      let Hk := wordsPerParent d p m P0 k
      let n := momentExp p
      4 * ρ < 3 * ξ / 2 ∧
      (n : ℝ) ^ 2 * (2 : ℝ) ^ (m * n) * (16 * ρ / ξ + 1 / (2 * (Hk : ℝ))) ≤
        epsLevel m k * β ^ d / 4 ∧
      discError d p m P0 k ≤ epsLevel m k * β ^ d / 8)
    (reps : (k : Fin m) → Finset (NormConfig d p m P0 (k.1 + 1)))
    (hreps_approx : ∀ (k : Fin m) (cfg : NormConfig d p m P0 (k.1 + 1)), ∃ rep ∈ reps k,
      ∀ ω : StageSampleSpace d p m P0,
        |configIntegral prev cfg ω - configIntegral prev rep ω| ≤
          discError d p m P0 (k.1 + 1) ∧
        |condExpectAtDepth k (configIntegral prev cfg) ω -
          condExpectAtDepth k (configIntegral prev rep) ω| ≤
          discError d p m P0 (k.1 + 1))
    (ω : StageSampleSpace d p m P0)
    (hGood : ∀ (k : Fin m), ∀ rep ∈ reps k,
      |configIntegral prev rep ω - condExpectAtDepth k (configIntegral prev rep) ω| <
        epsLevel m (k.1 + 1) * (betaLevel p m P0 (k.1 + 1)) ^ d / 4) :
    StageSatisfiesP d p m prev ⟨P0, hP0, deltaExp, hdelta, ζ, hζ_pos, hζ_le, ω⟩ := by
  intro c r_len hr_len k hk1 hkm T B s P aJ bJ l hl hcol hm_le hs_le hs_k
    hl_le hJ_side hJ_tile hbeta hnotclose
  -- Edge case 1: no factor has (T i).m = m ∧ s i = k
  by_cases hAct : ∃ i : Fin r_len, (T i).m = m ∧ s i = k
  swap
  · push Not at hAct
    have hEq : ∀ i : Fin r_len, (if (T i).m = m ∧ s i = k then k - 1 else s i) = s i := by
      intro i
      have hne : ¬ ((T i).m = m ∧ s i = k) := fun ⟨h1, h2⟩ => hAct i h1 h2
      simp only [hne, ↓reduceIte]
    simp_rw [hEq]
    exact le_self_add
  -- Edge case 2: axisBox aJ bJ = ∅
  by_cases hJ_ne : (axisBox aJ bJ).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hJ_ne]
    simp
  -- Write k = k' + 1 so k_fin : Fin m has k_fin.1 + 1 = k definitionally
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
  let k_fin : Fin m := ⟨k', by omega⟩
  have hk_mem : k' + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hk1, hkm⟩
  obtain ⟨hsep_mesh, hmean_err, hdisc_err⟩ := hper_k (k' + 1) hk_mem
  -- Pick active index i_star of largest scale L_star
  set ActIdx : Finset (Fin r_len) := Finset.univ.filter (fun i => (T i).m = m ∧ s i = k' + 1)
  have hAct_ne : ActIdx.Nonempty := by
    rcases hAct with ⟨i₀, hi₀⟩
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  obtain ⟨i_star, hi_star_mem, hi_star_max⟩ :=
    Finset.exists_max_image ActIdx (fun i => (T i).T.L) hAct_ne
  have hi_star_act : (T i_star).m = m ∧ s i_star = k' + 1 := (Finset.mem_filter.mp hi_star_mem).2
  set T_star : Homothety d := (T i_star).T
  set L_star : ℝ := T_star.L
  have hL_star_pos : 0 < L_star := T_star.hL
  have hL_star_ge : ∀ i, (T i).m = m → s i = k' + 1 → (T i).T.L ≤ L_star := fun i h1 h2 =>
    hi_star_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
  have hl_le_Lstar : l ≤ L_star := hl_le i_star
  have hbeta_Lstar : betaLevel p m P0 (k' + 1) * L_star ≤ l :=
    hbeta i_star hi_star_act.1 hi_star_act.2
  -- Build the normalized configuration cfg : NormConfig d p m P0 (k' + 1)
  let cfg : NormConfig d p m P0 (k' + 1) :=
    { r_len := r_len
      hr_len := hr_len
      tmpl := fun i => (T i).m
      htmpl_ge := fun i => (T i).hm
      htmpl_le := hm_le
      depth := s
      hdepth_le := hs_le
      hdepth_act := hs_k
      tile := P
      hom := fun i => rescaleHom T_star (T i).T
      hact_scale := fun i htm hsk => by
        dsimp only [rescaleHom]
        constructor
        · rw [le_div_iff₀ hL_star_pos]
          exact le_trans hbeta_Lstar (hl_le i)
        · rw [div_le_one hL_star_pos]
          exact hL_star_ge i htm hsk
      aJ := T_star.inv aJ
      bJ := T_star.inv bJ
      hJQ := by
        intro y hy
        have hTy : T_star.apply y ∈ axisBox aJ bJ := (mem_axisBox_inv_iff T_star aJ bJ y).mp hy
        have him : T_star.apply y ∈ (P i_star).image T_star := hJ_tile i_star hTy
        rcases him with ⟨u, hu, hu_eq⟩
        have hyu : y = u := (homothety_apply_injective T_star hu_eq).symm
        rw [hyu]
        exact tile_toSet_subset_unitCube (P i_star) hu
      hJtile := by
        intro i y hy
        have hTy : T_star.apply y ∈ axisBox aJ bJ := (mem_axisBox_inv_iff T_star aJ bJ y).mp hy
        rcases hJ_tile i hTy with ⟨u, hu, hu_eq⟩
        refine ⟨u, hu, ?_⟩
        rw [rescaleHom_apply, hu_eq, homothety_inv_apply] }
  -- Define original and pre-step factors on the unnormalized space
  let origFac : StageSampleSpace d p m P0 → Fin r_len → Euc d → ℝ := fun ω' i x =>
    (T i).T.pushFn
      (if hlt : (T i).m < m then (prev (T i).m (T i).hm hlt).F (s i)
       else densityF d p m P0 ω' (s i)) x
  let prevFac : Fin r_len → Euc d → ℝ := fun i x =>
    (T i).T.pushFn
      (if hlt : (T i).m < m then (prev (T i).m (T i).hm hlt).F (s i)
       else densityF d p m P0 ω (if (T i).m = m ∧ s i = k' + 1 then k' else s i)) x
  let X_orig : StageSampleSpace d p m P0 → ℝ := fun ω' =>
    ∫ x in axisBox aJ bJ, ∏ i : Fin r_len, origFac ω' i x
  let X_prev : ℝ := ∫ x in axisBox aJ bJ, ∏ i : Fin r_len, prevFac i x
  have horigFac_meas : ∀ ω' i, Measurable (origFac ω' i) := by
    intro ω' i; dsimp only [origFac]
    split_ifs <;> exact measurable_pushFn _ (measurable_densityF _ _ _ _ _ _)
  -- Change of variables: X_orig ω' = L_star^d * configIntegral prev cfg ω'
  have hcov : ∀ ω' : StageSampleSpace d p m P0,
      X_orig ω' = L_star ^ d * configIntegral prev cfg ω' := by
    intro ω'
    dsimp only [X_orig, configIntegral]
    have hprod_meas : Measurable (fun x : Euc d => ∏ i : Fin r_len, origFac ω' i x) :=
      Finset.measurable_prod Finset.univ (fun i _ => horigFac_meas ω' i)
    rw [← image_axisBox_inv T_star aJ bJ,
      setIntegral_homothety_apply T_star (measurableSet_axisBox _ _) hprod_meas]
    congr 1
    refine setIntegral_congr_fun (measurableSet_axisBox _ _) (fun y _ => ?_)
    refine Finset.prod_congr rfl (fun i _ => ?_)
    dsimp only [origFac, cfg]
    split_ifs with hlt <;> rw [rescaleHom_pushFn]
  have hcov_cond : condExpectAtDepth k_fin X_orig ω =
      L_star ^ d * condExpectAtDepth k_fin (configIntegral prev cfg) ω := by
    unfold condExpectAtDepth finExpect
    simp_rw [hcov]
    rw [← Finset.mul_sum]; ring
  -- Concentration of cfg from hGood + hreps_approx
  obtain ⟨rep, hrep_mem, hrep_err⟩ := hreps_approx k_fin cfg
  have hcfg_conc :
      |configIntegral prev cfg ω - condExpectAtDepth k_fin (configIntegral prev cfg) ω| ≤
        epsLevel m (k' + 1) * (betaLevel p m P0 (k' + 1)) ^ d / 2 := by
    have h1 := (hrep_err ω).1
    have h2 := (hrep_err ω).2
    have h3 := (hGood k_fin rep hrep_mem).le
    have htri :
        |configIntegral prev cfg ω - condExpectAtDepth k_fin (configIntegral prev cfg) ω| ≤
        |configIntegral prev cfg ω - configIntegral prev rep ω| +
        |configIntegral prev rep ω - condExpectAtDepth k_fin (configIntegral prev rep) ω| +
        |condExpectAtDepth k_fin (configIntegral prev rep) ω -
          condExpectAtDepth k_fin (configIntegral prev cfg) ω| := by
      have ha := abs_sub_le (configIntegral prev cfg ω) (configIntegral prev rep ω)
        (condExpectAtDepth k_fin (configIntegral prev cfg) ω)
      have hb := abs_sub_le (configIntegral prev rep ω)
        (condExpectAtDepth k_fin (configIntegral prev rep) ω)
        (condExpectAtDepth k_fin (configIntegral prev cfg) ω)
      linarith
    rw [abs_sub_comm (condExpectAtDepth k_fin (configIntegral prev rep) ω)] at htri
    linarith
  have hX_conc :
      |X_orig ω - condExpectAtDepth k_fin X_orig ω| ≤
        L_star ^ d * (epsLevel m (k' + 1) * (betaLevel p m P0 (k' + 1)) ^ d / 2) := by
    rw [hcov ω, hcov_cond, ← mul_sub, abs_mul, abs_of_pos (pow_pos hL_star_pos d)]
    exact mul_le_mul_of_nonneg_left hcfg_conc (by positivity)
  -- Apply Lemma 5.1 (lem_5_1_sep_mean_proved) to the original separated tuple
  let active : Fin r_len → Bool := fun i => decide ((T i).m = m ∧ s i = k' + 1 ∧ (P i).a.1 < k' + 1)
  let baseVal : Fin r_len → Euc d → ℝ := fun i x => if x ∈ axisBox aJ bJ then prevFac i x else 0
  have hprevFac_nn : ∀ i x, 0 ≤ prevFac i x := by
    intro i x; dsimp only [prevFac]
    split_ifs <;> exact pushFn_nonneg _ (densityF_nonneg _ _ _ _ _ _) _
  have hprevFac_meas : ∀ i, Measurable (prevFac i) := by
    intro i; dsimp only [prevFac]
    split_ifs <;> exact measurable_pushFn _ (measurable_densityF _ _ _ _ _ _)
  have hprevFac_le : ∀ i x, prevFac i x ≤ (2 : ℝ) ^ m := by
    intro i x; dsimp only [prevFac]
    by_cases hlt : (T i).m < m
    · simp only [hlt, ↓reduceDIte]
      refine pushFn_le_pow _ (by positivity) (fun u => ?_) _
      exact le_trans (densityF_le_pow _ _ _ _ _ (hs_le i) u)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hm_le i))
    · simp only [hlt, ↓reduceDIte]
      have htm : (T i).m = m := by have := hm_le i; omega
      have hdep : (if (T i).m = m ∧ s i = k' + 1 then k' else s i) ≤ m := by
        split_ifs
        · omega
        · have := hs_le i; omega
      exact pushFn_le_pow _ (by positivity) (fun u => densityF_le_pow _ _ _ _ _ hdep u) _
  have hbase_nn : ∀ i x, 0 ≤ baseVal i x := fun i x => by
    dsimp only [baseVal]; by_cases hxJ : x ∈ axisBox aJ bJ
    · simp only [hxJ, ↓reduceIte]; exact hprevFac_nn i x
    · simp only [hxJ, ↓reduceIte]; exact le_rfl
  have hbase_le : ∀ i x, baseVal i x ≤ (2 : ℝ) ^ m := fun i x => by
    dsimp only [baseVal]; by_cases hxJ : x ∈ axisBox aJ bJ
    · simp only [hxJ, ↓reduceIte]; exact hprevFac_le i x
    · simp only [hxJ, ↓reduceIte]; positivity
  have hbase_act_le : ∀ i x, active i = true → baseVal i x ≤ (2 : ℝ) ^ (m - 1) := by
    intro i x hact
    have hcond : (T i).m = m ∧ s i = k' + 1 ∧ (P i).a.1 < k' + 1 := by
      simpa [active] using hact
    dsimp only [baseVal]
    by_cases hxJ : x ∈ axisBox aJ bJ
    · simp only [hxJ, ↓reduceIte]
      dsimp only [prevFac]
      have hnotlt : ¬ (T i).m < m := by omega
      simp only [hnotlt, ↓reduceDIte]
      simp only [hcond.1, hcond.2.1, and_self, ↓reduceIte]
      unfold Homothety.pushFn
      by_cases hu : (T i).T.inv x ∈ unitCube d
      · simp only [hu, ↓reduceIte]
        rcases hJ_tile i hxJ with ⟨u, huP, hu_eq⟩
        have hinv_u : (T i).T.inv x = u := by rw [← hu_eq, homothety_inv_apply]
        have hu_band : (T i).T.inv x ∈ bandSet d p m (P i).a.1 := by
          rw [hinv_u]; exact tile_toSet_subset_bandSet_eq hd hcond.1 (P i) huP
        have ha_le : (P i).a.1 ≤ m := by have := (P i).a.2; omega
        have hbound := densityF_le_pow_max d p m P0 ω k' ((T i).T.inv x)
        have hex : ∃ a ≤ m, (T i).T.inv x ∈ bandSet d p m a := ⟨(P i).a.1, ha_le, hu_band⟩
        simp only [hex, ↓reduceDIte] at hbound
        rw [bandSet_find_eq hp ha_le hu_band hex] at hbound
        exact le_trans hbound (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      · simp only [hu, ↓reduceIte]; positivity
    · simp only [hxJ, ↓reduceIte]; positivity
  have hbase_meas : ∀ i, Measurable (baseVal i) := fun i =>
    Measurable.ite (measurableSet_axisBox aJ bJ) (hprevFac_meas i) measurable_const
  have hJ_vol : volume (axisBox aJ bJ) ≤ ENNReal.ofReal (L_star ^ d) :=
    volume_axisBox_le aJ bJ hL_star_pos.le (fun j => le_trans (hJ_side j) hl_le_Lstar)
  have hJ_act : ∀ i, active i = true → axisBox aJ bJ ⊆ (T i).T.enclosingCube := by
    intro i _
    exact Set.Subset.trans (hJ_tile i) (Set.image_mono (tile_toSet_subset_unitCube (P i)))
  have hscale_le : ∀ i, active i = true → (T i).m = m ∧ (T i).T.L ≤ L_star := by
    intro i hact
    have hcond : (T i).m = m ∧ s i = k' + 1 ∧ (P i).a.1 < k' + 1 := by simpa [active] using hact
    exact ⟨hcond.1, hL_star_ge i hcond.1 hcond.2.1⟩
  have hnotclose_act : ∀ i₁ i₂, i₁ ≠ i₂ → active i₁ = true → active i₂ = true →
      ∀ B₀ : Block d, B₀.m = m →
        ¬ IsCloseAt p P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) B₀ (k' + 1) (T i₁) (T i₂) := by
    intro i₁ i₂ hne h1 h2 B₀ hB₀
    have hc1 : (T i₁).m = m ∧ s i₁ = k' + 1 ∧ (P i₁).a.1 < k' + 1 := by simpa [active] using h1
    have hc2 : (T i₂).m = m ∧ s i₂ = k' + 1 ∧ (P i₂).a.1 < k' + 1 := by simpa [active] using h2
    exact hnotclose i₁ i₂ hne hc1.1 hc1.2.1 hc2.1 hc2.2.1 B₀ hB₀
  have hsep_bound := lem_5_1_sep_mean_proved d hd p hp m (k' + 1) P0 deltaExp hm hk1 hkm hP0
    hsep_mesh r_len hr_len c T B active baseVal hbase_nn hbase_le hbase_act_le hbase_meas
    aJ bJ L_star hL_star_pos hJ_vol hJ_act hcol hscale_le hnotclose_act
  -- Match stepFactorAt with origFac on axisBox aJ bJ
  have hstep_match : ∀ (π : (pid : Fin (numParents d p m P0 (k' + 1))) →
        Equiv.Perm (Fin (wordsPerParent d p m P0 (k' + 1))))
      (i : Fin r_len) (x : Euc d), x ∈ axisBox aJ bJ →
      stepFactorAt p m (k' + 1) P0 (T i).T (active i) (baseVal i) π x =
        origFac (updateDepthSlice ω k_fin π) i x := by
    intro π i x hxJ
    by_cases hlt : (T i).m < m
    · have hact_f : active i = false := by simp [active]; omega
      unfold stepFactorAt; simp [hact_f, baseVal, hxJ, prevFac, origFac, hlt]
    · have htm : (T i).m = m := by have := hm_le i; omega
      by_cases hsk : s i = k' + 1
      · rcases hJ_tile i hxJ with ⟨u, huP, hu_eq⟩
        have hinv_u : (T i).T.inv x = u := by rw [← hu_eq, homothety_inv_apply]
        have hu_Q : (T i).T.inv x ∈ unitCube d := by
          rw [hinv_u]; exact tile_toSet_subset_unitCube (P i) huP
        have hu_band : (T i).T.inv x ∈ bandSet d p m (P i).a.1 := by
          rw [hinv_u]; exact tile_toSet_subset_bandSet_eq hd htm (P i) huP
        have ha_le : (P i).a.1 ≤ m := by have := (P i).a.2; omega
        have hex : ∃ a ≤ m, (T i).T.inv x ∈ bandSet d p m a := ⟨(P i).a.1, ha_le, hu_band⟩
        have hfind : Nat.find hex = (P i).a.1 := bandSet_find_eq hp ha_le hu_band hex
        have hk'm : k' < m := k_fin.2
        by_cases hak : (P i).a.1 < k' + 1
        · have hact_t : active i = true := by
            dsimp only [active]
            exact decide_eq_true ⟨htm, hsk, hak⟩
          have hnotle : ¬ k' + 1 ≤ Nat.find hex := by omega
          have hbit_eq :
              bitAt d p m P0 (updateDepthSlice ω k_fin π) k_fin ((T i).T.inv x) =
              (oddWordOfFin8 ⟨(π (parentIdx d p m P0 (k' + 1) ((T i).T.inv x))
                (localWordAndPos d p m P0 (k' + 1) ((T i).T.inv x)).1).val % 8,
                Nat.mod_lt _ (by decide)⟩).1
                (localWordAndPos d p m P0 (k' + 1) ((T i).T.inv x)).2 := by
            unfold bitAt
            have hupd : updateDepthSlice ω k_fin π k_fin = π := updateDepthSlice_apply_same ω k_fin π
            dsimp only
            simp only [hupd]
            rfl
          have hbase_eq : baseVal i x = densityF d p m P0 ω k' ((T i).T.inv x) := by
            dsimp only [baseVal, prevFac]
            simp only [hxJ, ↓reduceIte, hlt, ↓reduceDIte]
            simp only [htm, hsk, and_self, ↓reduceIte]
            unfold Homothety.pushFn
            simp only [hu_Q, ↓reduceIte]
          have horig_eq : origFac (updateDepthSlice ω k_fin π) i x =
              densityF d p m P0 (updateDepthSlice ω k_fin π) (k' + 1) ((T i).T.inv x) := by
            dsimp only [origFac]
            simp only [hlt, ↓reduceDIte, hsk]
            unfold Homothety.pushFn
            simp only [hu_Q, ↓reduceIte]
          rw [horig_eq]
          conv_rhs => unfold densityF
          simp only [hk'm, ↓reduceDIte, hex, hnotle, ↓reduceIte]
          rw [densityF_updateDepthSlice_of_le ω k_fin π le_rfl]
          unfold stepFactorAt
          simp only [hact_t, ↓reduceIte, hbase_eq]
          rw [hbit_eq]
        · have hact_f : active i = false := by
            dsimp only [active]
            exact decide_eq_false (by omega)
          have hle_find : k' + 1 ≤ Nat.find hex := by omega
          have hbase_eq : baseVal i x = densityF d p m P0 ω k' ((T i).T.inv x) := by
            dsimp only [baseVal, prevFac]
            simp only [hxJ, ↓reduceIte, hlt, ↓reduceDIte]
            simp only [htm, hsk, and_self, ↓reduceIte]
            unfold Homothety.pushFn
            simp only [hu_Q, ↓reduceIte]
          have horig_eq : origFac (updateDepthSlice ω k_fin π) i x =
              densityF d p m P0 (updateDepthSlice ω k_fin π) (k' + 1) ((T i).T.inv x) := by
            dsimp only [origFac]
            simp only [hlt, ↓reduceDIte, hsk]
            unfold Homothety.pushFn
            simp only [hu_Q, ↓reduceIte]
          rw [horig_eq]
          conv_rhs => unfold densityF
          simp only [hk'm, ↓reduceDIte, hex, hle_find, ↓reduceIte]
          rw [densityF_updateDepthSlice_of_le ω k_fin π le_rfl]
          unfold stepFactorAt
          simp only [hact_f, Bool.false_eq_true, ↓reduceIte, hbase_eq]
          rfl
      · have hact_f : active i = false := by
          dsimp only [active]
          exact decide_eq_false (by omega)
        have hsle : s i ≤ k' := by have := hs_k i htm; omega
        unfold stepFactorAt
        simp only [hact_f, Bool.false_eq_true, ↓reduceIte]
        dsimp only [baseVal, prevFac, origFac]
        simp only [hxJ, ↓reduceIte, hlt, ↓reduceDIte]
        simp only [htm, hsk, and_false, ↓reduceIte]
        unfold Homothety.pushFn
        by_cases hu : (T i).T.inv x ∈ unitCube d
        · simp only [hu, ↓reduceIte]
          exact (densityF_updateDepthSlice_of_le ω k_fin π hsle _).symm
        · simp only [hu, ↓reduceIte]
  have hcond_eq : finExpect (fun π => ∫ x in axisBox aJ bJ,
        ∏ i : Fin r_len, stepFactorAt p m (k' + 1) P0 (T i).T (active i) (baseVal i) π x) =
      condExpectAtDepth k_fin X_orig ω := by
    unfold condExpectAtDepth
    congr 1; funext π
    exact setIntegral_congr_fun (measurableSet_axisBox aJ bJ) (fun x hx =>
      Finset.prod_congr rfl (fun i _ => hstep_match π i x hx))
  have hprev_eq : (∫ x in axisBox aJ bJ, ∏ i : Fin r_len, baseVal i x) = X_prev :=
    setIntegral_congr_fun (measurableSet_axisBox aJ bJ) (fun x hx =>
      Finset.prod_congr rfl (fun i _ => by simp [baseVal, hx]))
  rw [hcond_eq, hprev_eq] at hsep_bound
  have hX_mean : |condExpectAtDepth k_fin X_orig ω - X_prev| ≤
      L_star ^ d * (epsLevel m (k' + 1) * (betaLevel p m P0 (k' + 1)) ^ d / 4) := by
    refine le_trans hsep_bound ?_
    simp only [Nat.add_sub_cancel]
    have hEq : L_star ^ d * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (m * momentExp p) *
        (16 * meshRho p m P0 (k' + 1) /
          ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 k') +
          1 / (2 * (wordsPerParent d p m P0 (k' + 1) : ℝ))) =
        L_star ^ d * ((momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (m * momentExp p) *
          (16 * meshRho p m P0 (k' + 1) /
            ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 k') +
            1 / (2 * (wordsPerParent d p m P0 (k' + 1) : ℝ)))) := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hmean_err (by positivity)
  -- Combine concentration + conditional mean error
  have hβ_pos : 0 < betaLevel p m P0 (k' + 1) := by
    unfold betaLevel; exact div_pos (meshRho_pos p m P0 k') (by norm_num)
  have hε_pos : 0 < epsLevel m (k' + 1) := by unfold epsLevel; positivity
  have hX_le : X_orig ω ≤ X_prev + epsLevel m (k' + 1) * l ^ d := by
    have hdiff : X_orig ω - X_prev ≤
        L_star ^ d * (epsLevel m (k' + 1) * (betaLevel p m P0 (k' + 1)) ^ d) := by
      have h1 := (abs_le.mp hX_conc).2
      have h2 := (abs_le.mp hX_mean).2
      have hpos : 0 ≤ L_star ^ d * (epsLevel m (k' + 1) * (betaLevel p m P0 (k' + 1)) ^ d) := by
        positivity
      linarith
    have hβl : L_star ^ d * (betaLevel p m P0 (k' + 1)) ^ d ≤ l ^ d := by
      rw [mul_comm, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbeta_Lstar d
    have hmul : L_star ^ d * (epsLevel m (k' + 1) * (betaLevel p m P0 (k' + 1)) ^ d) ≤
        epsLevel m (k' + 1) * l ^ d := by
      have : L_star ^ d * (epsLevel m (k' + 1) * (betaLevel p m P0 (k' + 1)) ^ d) =
          epsLevel m (k' + 1) * (L_star ^ d * (betaLevel p m P0 (k' + 1)) ^ d) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hβl hε_pos.le
    linarith
  -- Convert Bochner integrals to Lebesgue integrals (∫⁻)
  have hJ_fin : volume (axisBox aJ bJ) < ⊤ := lt_of_le_of_lt hJ_vol ENNReal.ofReal_lt_top
  have horigFac_nn : ∀ i x, 0 ≤ origFac ω i x := by
    intro i x; dsimp only [origFac]
    split_ifs <;> exact pushFn_nonneg _ (densityF_nonneg _ _ _ _ _ _) _
  have horigFac_le : ∀ i x, origFac ω i x ≤ (2 : ℝ) ^ m := by
    intro i x; dsimp only [origFac]
    by_cases hlt : (T i).m < m
    · simp only [hlt, ↓reduceDIte]
      refine pushFn_le_pow _ (by positivity) (fun u => ?_) _
      exact le_trans (densityF_le_pow _ _ _ _ _ (hs_le i) u)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hm_le i))
    · simp only [hlt, ↓reduceDIte]
      have htm : (T i).m = m := by have := hm_le i; omega
      exact pushFn_le_pow _ (by positivity) (fun u =>
        densityF_le_pow _ _ _ _ _ (by have := hs_le i; omega) u) _
  have hprod_orig_int : IntegrableOn (fun x => ∏ i : Fin r_len, origFac ω i x)
      (axisBox aJ bJ) volume := by
    refine Integrable.mono' (integrableOn_const (C := ((2 : ℝ) ^ m) ^ r_len) hJ_fin.ne)
      (Finset.measurable_prod Finset.univ (fun i _ => horigFac_meas ω i)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun i _ => horigFac_nn i x))]
    calc ∏ i : Fin r_len, origFac ω i x
        ≤ ∏ _i : Fin r_len, (2 : ℝ) ^ m :=
          prod_le_prod_nonneg Finset.univ (fun i _ => horigFac_nn i x) (fun i _ => horigFac_le i x)
      _ = ((2 : ℝ) ^ m) ^ r_len := by simp
  have hprod_prev_int : IntegrableOn (fun x => ∏ i : Fin r_len, prevFac i x)
      (axisBox aJ bJ) volume := by
    refine Integrable.mono' (integrableOn_const (C := ((2 : ℝ) ^ m) ^ r_len) hJ_fin.ne)
      (Finset.measurable_prod Finset.univ (fun i _ => hprevFac_meas i)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun i _ => hprevFac_nn i x))]
    calc ∏ i : Fin r_len, prevFac i x
        ≤ ∏ _i : Fin r_len, (2 : ℝ) ^ m :=
          prod_le_prod_nonneg Finset.univ (fun i _ => hprevFac_nn i x) (fun i _ => hprevFac_le i x)
      _ = ((2 : ℝ) ^ m) ^ r_len := by simp
  have hL_lint : (∫⁻ x in axisBox aJ bJ, ∏ i : Fin r_len, ENNReal.ofReal (origFac ω i x)) =
      ENNReal.ofReal (X_orig ω) := by
    have hcongr : (∫⁻ x in axisBox aJ bJ, ∏ i : Fin r_len, ENNReal.ofReal (origFac ω i x)) =
        ∫⁻ x in axisBox aJ bJ, ENNReal.ofReal (∏ i : Fin r_len, origFac ω i x) :=
      setLIntegral_congr_fun (measurableSet_axisBox aJ bJ) (fun x _ =>
        (ENNReal.ofReal_prod_of_nonneg (fun i _ => horigFac_nn i x)).symm)
    rw [hcongr]
    exact (ofReal_integral_eq_lintegral_ofReal hprod_orig_int
      (ae_of_all _ fun x => Finset.prod_nonneg (fun i _ => horigFac_nn i x))).symm
  have hR_lint : (∫⁻ x in axisBox aJ bJ, ∏ i : Fin r_len, ENNReal.ofReal (prevFac i x)) =
      ENNReal.ofReal X_prev := by
    have hcongr : (∫⁻ x in axisBox aJ bJ, ∏ i : Fin r_len, ENNReal.ofReal (prevFac i x)) =
        ∫⁻ x in axisBox aJ bJ, ENNReal.ofReal (∏ i : Fin r_len, prevFac i x) :=
      setLIntegral_congr_fun (measurableSet_axisBox aJ bJ) (fun x _ =>
        (ENNReal.ofReal_prod_of_nonneg (fun i _ => hprevFac_nn i x)).symm)
    rw [hcongr]
    exact (ofReal_integral_eq_lintegral_ofReal hprod_prev_int
      (ae_of_all _ fun x => Finset.prod_nonneg (fun i _ => hprevFac_nn i x))).symm
  have hX_prev_nn : 0 ≤ X_prev :=
    setIntegral_nonneg (measurableSet_axisBox aJ bJ) (fun x _ =>
      Finset.prod_nonneg (fun i _ => hprevFac_nn i x))
  have hεl_nn : 0 ≤ epsLevel m (k' + 1) * l ^ d := by positivity
  change (∫⁻ x in axisBox aJ bJ, ∏ i : Fin r_len, ENNReal.ofReal (origFac ω i x)) ≤
    (∫⁻ x in axisBox aJ bJ, ∏ i : Fin r_len, ENNReal.ofReal (prevFac i x)) +
    ENNReal.ofReal (epsLevel m (k' + 1) * l ^ d)
  rw [hL_lint, hR_lint, ← ENNReal.ofReal_add hX_prev_nn hεl_nn]
  exact ENNReal.ofReal_le_ofReal hX_le

/-- **Stage-`m` product estimate `(P)` failure probability bound (`< 1/4`).**
Under the admissibility inequalities of Proposition 5.3 (`prop_5_3_mesh_admissible_proved`),
the uniform failure probability over `StageSampleSpace d p m P0` of `StageSatisfiesP` is
strictly less than `1 / 4`. -/
theorem product_stage_good_prob
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (m : ℕ) (hm : 1 ≤ m)
    (prev : (i : ℕ) → 1 ≤ i → i < m → StageRealization d p i)
    (P0 : ℕ) (hP0 : 2 ≤ P0)
    (deltaExp : ℕ)
    (hdelta : (512 * stageLambda m : ℝ) * (2 : ℝ) ^ (-(deltaExp : ℤ)) ≤ tau m)
    (ζ : ℝ) (hζ_pos : 0 < ζ)
    (hζ_le : ζ ≤ min ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 m)
                      (tau m ^ conjExp p * meshRho p m P0 m / 8))
    (hrefine : ∀ (i : ℕ) (hi1 : 1 ≤ i) (him : i < m),
      meshRho p m P0 1 ≤ meshRho p i (prev i hi1 him).P0 i)
    (hper_k : ∀ k ∈ Finset.Icc 1 m,
      let ρ := meshRho p m P0 k
      let σ := meshRho p m P0 (k - 1)
      let δ := (2 : ℝ) ^ (-(deltaExp : ℤ))
      let ξ := δ * σ
      let β := betaLevel p m P0 k
      let Hk := wordsPerParent d p m P0 k
      let n := momentExp p
      4 * ρ < 3 * ξ / 2 ∧
      (n : ℝ) ^ 2 * (2 : ℝ) ^ (m * n) * (16 * ρ / ξ + 1 / (2 * (Hk : ℝ))) ≤
        epsLevel m k * β ^ d / 4 ∧
      discError d p m P0 k ≤ epsLevel m k * β ^ d / 8)
    (hsum_tail :
      ∑ k ∈ Finset.Icc 1 m,
        2 * countNP d p m P0 k *
          Real.exp (-(epsLevel m k) ^ 2 * (betaLevel p m P0 k) ^ (2 * d) /
            (128 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
              (meshRho p m P0 k) ^ d)) < 1 / 4) :
    finProb (fun ω : StageSampleSpace d p m P0 =>
      ¬ StageSatisfiesP d p m prev ⟨P0, hP0, deltaExp, hdelta, ζ, hζ_pos, hζ_le, ω⟩) < 1 / 4 := by
  have hdisc : ∀ k : Fin m, ∃ reps : Finset (NormConfig d p m P0 (k.1 + 1)),
      (reps.card : ℝ) ≤ countNP d p m P0 (k.1 + 1) ∧
      ∀ cfg : NormConfig d p m P0 (k.1 + 1), ∃ rep ∈ reps,
        ∀ ω : StageSampleSpace d p m P0,
          |configIntegral prev cfg ω - configIntegral prev rep ω| ≤
            discError d p m P0 (k.1 + 1) ∧
          |condExpectAtDepth k (configIntegral prev cfg) ω -
            condExpectAtDepth k (configIntegral prev rep) ω| ≤
            discError d p m P0 (k.1 + 1) := fun k =>
    lem_5_2_discretize_proved d hd p hp m P0 k hm hP0 prev (fun i hi1 him =>
      le_trans (meshRho_antitone p m P0 (Nat.succ_le_succ (Nat.zero_le _))) (hrefine i hi1 him))
  choose reps hreps_card hreps_approx using hdisc
  let BadK : Fin m → StageSampleSpace d p m P0 → Prop := fun k ω =>
    ∃ rep ∈ reps k,
      epsLevel m (k.1 + 1) * (betaLevel p m P0 (k.1 + 1)) ^ d / 4 ≤
        |configIntegral prev rep ω - condExpectAtDepth k (configIntegral prev rep) ω|
  have himp : ∀ ω : StageSampleSpace d p m P0,
      (¬ StageSatisfiesP d p m prev ⟨P0, hP0, deltaExp, hdelta, ζ, hζ_pos, hζ_le, ω⟩) →
      ∃ k ∈ (Finset.univ : Finset (Fin m)), BadK k ω := by
    intro ω hbad
    by_contra hno
    push Not at hno
    apply hbad
    refine stageSatisfiesP_of_good hd hp hm prev hP0 hdelta hζ_pos hζ_le hper_k
      reps hreps_approx ω (fun k rep hrep => ?_)
    exact lt_of_not_ge (fun hge => hno k (Finset.mem_univ k) ⟨rep, hrep, hge⟩)
  have hBadK_le : ∀ k : Fin m,
      finProb (BadK k) ≤
        2 * countNP d p m P0 (k.1 + 1) *
          Real.exp (-(epsLevel m (k.1 + 1)) ^ 2 * (betaLevel p m P0 (k.1 + 1)) ^ (2 * d) /
            (128 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
              (meshRho p m P0 (k.1 + 1)) ^ d)) := by
    intro k
    calc finProb (BadK k)
        ≤ ∑ rep ∈ reps k, finProb (fun ω =>
            epsLevel m (k.1 + 1) * (betaLevel p m P0 (k.1 + 1)) ^ d / 4 ≤
              |configIntegral prev rep ω - condExpectAtDepth k (configIntegral prev rep) ω|) :=
          finProb_union_le (reps k) _
      _ ≤ ∑ _rep ∈ reps k,
            2 * Real.exp (-(epsLevel m (k.1 + 1)) ^ 2 * (betaLevel p m P0 (k.1 + 1)) ^ (2 * d) /
              (128 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
                (meshRho p m P0 (k.1 + 1)) ^ d)) :=
          Finset.sum_le_sum (fun rep _ => finProb_rep_tail_le hd hP0 prev k rep)
      _ = ((reps k).card : ℝ) *
            (2 * Real.exp (-(epsLevel m (k.1 + 1)) ^ 2 * (betaLevel p m P0 (k.1 + 1)) ^ (2 * d) /
              (128 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
                (meshRho p m P0 (k.1 + 1)) ^ d))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ countNP d p m P0 (k.1 + 1) *
            (2 * Real.exp (-(epsLevel m (k.1 + 1)) ^ 2 * (betaLevel p m P0 (k.1 + 1)) ^ (2 * d) /
              (128 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
                (meshRho p m P0 (k.1 + 1)) ^ d))) :=
          mul_le_mul_of_nonneg_right (hreps_card k) (by positivity)
      _ = 2 * countNP d p m P0 (k.1 + 1) *
            Real.exp (-(epsLevel m (k.1 + 1)) ^ 2 * (betaLevel p m P0 (k.1 + 1)) ^ (2 * d) /
              (128 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
                (meshRho p m P0 (k.1 + 1)) ^ d)) := by ring
  have hsum_eq :
      ∑ k : Fin m,
        2 * countNP d p m P0 (k.1 + 1) *
          Real.exp (-(epsLevel m (k.1 + 1)) ^ 2 * (betaLevel p m P0 (k.1 + 1)) ^ (2 * d) /
            (128 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
              (meshRho p m P0 (k.1 + 1)) ^ d)) =
      ∑ k ∈ Finset.Icc 1 m,
        2 * countNP d p m P0 k *
          Real.exp (-(epsLevel m k) ^ 2 * (betaLevel p m P0 k) ^ (2 * d) /
            (128 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
              (meshRho p m P0 k) ^ d)) := by
    refine Finset.sum_bij (fun k _ => k.1 + 1) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), k.2⟩
    · intro k₁ _ k₂ _ h; apply Fin.ext; omega
    · intro b hb
      rw [Finset.mem_Icc] at hb
      exact ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro k _; rfl
  calc finProb (fun ω : StageSampleSpace d p m P0 =>
        ¬ StageSatisfiesP d p m prev ⟨P0, hP0, deltaExp, hdelta, ζ, hζ_pos, hζ_le, ω⟩)
      ≤ finProb (fun ω => ∃ k ∈ (Finset.univ : Finset (Fin m)), BadK k ω) := finProb_mono himp
    _ ≤ ∑ k : Fin m, finProb (BadK k) := finProb_union_le Finset.univ BadK
    _ ≤ ∑ k : Fin m,
          2 * countNP d p m P0 (k.1 + 1) *
            Real.exp (-(epsLevel m (k.1 + 1)) ^ 2 * (betaLevel p m P0 (k.1 + 1)) ^ (2 * d) /
              (128 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
                (meshRho p m P0 (k.1 + 1)) ^ d)) :=
        Finset.sum_le_sum (fun k _ => hBadK_le k)
    _ = ∑ k ∈ Finset.Icc 1 m,
          2 * countNP d p m P0 k *
            Real.exp (-(epsLevel m k) ^ 2 * (betaLevel p m P0 k) ^ (2 * d) /
              (128 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
                (meshRho p m P0 k) ^ d)) := hsum_eq
    _ < 1 / 4 := hsum_tail

end HaloDisproof
