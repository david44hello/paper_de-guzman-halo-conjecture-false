/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import HaloDisproof.Defs.Construction
public import HaloDisproof.Defs.Analysis
public import HaloDisproof.Proofs.LocalAndWeights
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Profile Bound (Lemma 7.2), Forest Lemma (Lemma 7.4), and Moment Estimate (Theorem 7.3)

Proves:
- `lem_7_2_profile_bound_proved`: Lemma 7.2 (`∫ A ≤ 3^d p V` and `∫ A^n ≤ C_{p,n} V H^{n-q}`).
- `lem_7_4_forest_proved`: Lemma 7.4 (directed-forest product reduction bound).
- `thm_7_3_moment_estimate_proved`: Theorem 7.3 (positive moment estimate `(M)`). -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset
open scoped ENNReal NNReal Classical Pointwise

namespace Moments

open LocalWeights

/-! ### 1. Tile Disjointness, Triple Overlap, and Measure Helpers -/

lemma tile_disjoint {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ} (hp : 1 < p) {m : ℕ}
    {t₁ t₂ : Tile d p m} (hne : t₁ ≠ t₂) :
    Disjoint t₁.toSet t₂.toSet := by
  by_cases ha : t₁.a = t₂.a
  · rcases hd with rfl | rfl
    · exfalso; apply hne
      cases t₁ with | mk a₁ ix₁ iy₁ hv₁ =>
      cases t₂ with | mk a₂ ix₂ iy₂ hv₂ =>
      simp only [TileValid, ↓reduceIte] at hv₁ hv₂
      simp only [Tile.mk.injEq] at ha ⊢
      refine ⟨ha, Fin.ext (by omega), Fin.ext (by omega)⟩
    · rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rw [tile_toSet_eq_axisCube t₁ (Or.inr rfl) hp] at hx₁
      rw [tile_toSet_eq_axisCube t₂ (Or.inr rfl) hp] at hx₂
      have hs_pos : 0 < tileSide 2 p m t₁.a.1 := tileSide_pos hp m t₁.a.1
      have h0₁ := hx₁ 0 (Set.mem_univ 0)
      have h0₂ := hx₂ 0 (Set.mem_univ 0)
      have h1₁ := hx₁ 1 (Set.mem_univ 1)
      have h1₂ := hx₂ 1 (Set.mem_univ 1)
      have h10 : (1 : Fin 2).1 ≠ 0 := Nat.one_ne_zero
      simp only [Set.mem_Ioo, OfNat.ofNat_ne_one, ↓reduceIte, Fin.val_zero, h10, ha] at h0₁ h0₂ h1₁ h1₂
      have hix : t₁.ix = t₂.ix := by
        apply Fin.ext
        have hlt1 : (t₁.ix.1 : ℝ) < (t₂.ix.1 : ℝ) + 1 := by
          have : (t₁.ix.1 : ℝ) * tileSide 2 p m t₂.a.1 < ((t₂.ix.1 : ℝ) + 1) * tileSide 2 p m t₂.a.1 := by
            linarith [h0₁.1, h0₂.2]
          exact lt_of_mul_lt_mul_right this (le_of_lt (ha ▸ hs_pos))
        have hlt2 : (t₂.ix.1 : ℝ) < (t₁.ix.1 : ℝ) + 1 := by
          have : (t₂.ix.1 : ℝ) * tileSide 2 p m t₂.a.1 < ((t₁.ix.1 : ℝ) + 1) * tileSide 2 p m t₂.a.1 := by
            linarith [h0₂.1, h0₁.2]
          exact lt_of_mul_lt_mul_right this (le_of_lt (ha ▸ hs_pos))
        have : t₁.ix.1 < t₂.ix.1 + 1 := by exact_mod_cast hlt1
        have : t₂.ix.1 < t₁.ix.1 + 1 := by exact_mod_cast hlt2
        omega
      have hiy : t₁.iy = t₂.iy := by
        apply Fin.ext
        have hlt1 : (t₁.iy.1 : ℝ) < (t₂.iy.1 : ℝ) + 1 := by
          have : (t₁.iy.1 : ℝ) * tileSide 2 p m t₂.a.1 < ((t₂.iy.1 : ℝ) + 1) * tileSide 2 p m t₂.a.1 := by
            linarith [h1₁.1, h1₂.2]
          exact lt_of_mul_lt_mul_right this (le_of_lt (ha ▸ hs_pos))
        have hlt2 : (t₂.iy.1 : ℝ) < (t₁.iy.1 : ℝ) + 1 := by
          have : (t₂.iy.1 : ℝ) * tileSide 2 p m t₂.a.1 < ((t₁.iy.1 : ℝ) + 1) * tileSide 2 p m t₂.a.1 := by
            linarith [h1₂.1, h1₁.2]
          exact lt_of_mul_lt_mul_right this (le_of_lt (ha ▸ hs_pos))
        have : t₁.iy.1 < t₂.iy.1 + 1 := by exact_mod_cast hlt1
        have : t₂.iy.1 < t₁.iy.1 + 1 := by exact_mod_cast hlt2
        omega
      apply hne
      cases t₁; cases t₂
      simp only [Tile.mk.injEq] at ha hix hiy ⊢
      exact ⟨ha, hix, hiy⟩
  · have hne_val : t₁.a.1 ≠ t₂.a.1 := fun h => ha (Fin.ext h)
    exact Disjoint.mono (tile_toSet_subset_bandSet t₁ hd hp) (tile_toSet_subset_bandSet t₂ hd hp)
      (bandSet_disjoint hp (Nat.le_of_lt_succ t₁.a.2) (Nat.le_of_lt_succ t₂.a.2) hne_val)

lemma tile_volume_tripleImage {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ}
    (t : Tile d p m) (hd : d = 1 ∨ d = 2) (hp : 1 < p) (T : Homothety d) :
    volume (t.tripleImage T) = ENNReal.ofReal ((3 : ℝ) ^ d * T.L ^ d) * volume t.toSet := by
  unfold Tile.tripleImage concentricCube
  have hs_pos : 0 < tileSide d p m t.a.1 := tileSide_pos hp m t.a.1
  have hsc_pos : 0 < t.scaledSide T := mul_pos T.hL hs_pos
  rw [volume_axisCube _ (by positivity), tile_toSet_eq_axisCube t hd hp,
      volume_axisCube _ (le_of_lt hs_pos), ← ENNReal.ofReal_mul (by have := T.hL; positivity)]
  congr 1
  unfold Tile.scaledSide
  rw [mul_pow, mul_pow]
  ring

lemma tile_tripleImage_subset_enlarged {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ}
    (t : Tile d p m) (hd : d = 1 ∨ d = 2) (hp : 1 < p) (T : Homothety d) :
    t.tripleImage T ⊆ concentricCube T.b T.L 3 := by
  intro x hx j _
  have hxj := hx j (Set.mem_univ j)
  simp only [Set.mem_Ioo] at hxj ⊢
  have hs_le : tileSide d p m t.a.1 ≤ 1 := tileSide_le_one hp m t.a.1
  have hs_pos : 0 < tileSide d p m t.a.1 := tileSide_pos hp m t.a.1
  have hsc_le : t.scaledSide T ≤ T.L := by
    unfold Tile.scaledSide; nlinarith [T.hL]
  have hval := t.hvalid
  rcases hd with rfl | rfl
  · have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
    simp only [↓reduceIte] at hxj
    by_cases ha : t.a.1 < m
    · simp only [ha, ↓reduceIte] at hxj
      have hlo_nn : 0 ≤ bandPt p (t.a.1 + 1) := le_of_lt (bandPt_pos p (t.a.1 + 1))
      have hhi_le : bandPt p (t.a.1 + 1) + tileSide 1 p m t.a.1 ≤ 1 := by
        simp only [tileSide, ↓reduceIte, ha]; linarith [bandPt_le_one p t.a.1]
      unfold Tile.scaledSide at hxj
      constructor <;> nlinarith [T.hL]
    · simp only [ha, ↓reduceIte] at hxj
      have hhi_le : tileSide 1 p m t.a.1 ≤ 1 := tileSide_le_one hp m t.a.1
      unfold Tile.scaledSide at hxj
      constructor <;> nlinarith [T.hL]
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hxj
    simp only [TileValid, OfNat.ofNat_ne_one, ↓reduceIte] at hval
    have hlow_nn : 0 ≤ (if j.1 = 0 then (t.ix.1 : ℝ) else (t.iy.1 : ℝ)) * tileSide 2 p m t.a.1 := by
      split_ifs <;> positivity
    have hhi_le : ((if j.1 = 0 then (t.ix.1 : ℝ) else (t.iy.1 : ℝ)) + 1) * tileSide 2 p m t.a.1 ≤ 1 := by
      fin_cases j
      · simp only [↓reduceIte]
        by_cases ha : t.a.1 < m
        · simp only [ha, ↓reduceIte] at hval; exact le_trans hval.1.2 (bandPt_le_one p t.a.1)
        · simp only [ha, ↓reduceIte] at hval; rw [hval.1]; simp only [Nat.cast_zero, zero_add, one_mul]
          exact hs_le
      · simp only [one_ne_zero, ↓reduceIte]; exact hval.2
    unfold Tile.scaledSide at hxj
    constructor <;> nlinarith [T.hL]

/-- Pointwise triple-tile overlap within a single band `a` is at most `3^d`. -/
lemma tile_triple_band_overlap_le {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ} (hp : 1 < p)
    {m : ℕ} (T : Homothety d) (a : ℕ) (x : Euc d) :
    ∑ t ∈ Finset.univ.filter (fun t : Tile d p m => t.a.1 = a),
      (if x ∈ t.tripleImage T then (1 : ℝ≥0∞) else 0) ≤ (3 : ℝ≥0∞) ^ d := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  suffices hcard : ((Finset.univ.filter (fun t : Tile d p m => t.a.1 = a)).filter
      (fun t => x ∈ t.tripleImage T)).card ≤ 3 ^ d by
    exact_mod_cast hcard
  rcases hd with rfl | rfl
  · -- `d = 1`: at most 1 tile in band `a`!
    have hsub : ((Finset.univ.filter (fun t : Tile 1 p m => t.a.1 = a)).filter
        (fun t => x ∈ t.tripleImage T)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro t₁ ht₁ t₂ ht₂
      have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
      have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
      cases t₁ with | mk a₁ ix₁ iy₁ hv₁ =>
      cases t₂ with | mk a₂ ix₂ iy₂ hv₂ =>
      simp only [TileValid, ↓reduceIte] at hv₁ hv₂ ha1 ha2
      simp only [Tile.mk.injEq]
      exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
    omega
  · -- `d = 2`: map `t ↦ (t.ix.1, t.iy.1)`; each coordinate lies in `(⌊u_j⌋ - 1, ⌊u_j⌋ + 1]` (≤ 3 integers)
    set s := tileSide 2 p m a
    have hs_pos : 0 < s := tileSide_pos hp m a
    set u0 : ℝ := T.inv x 0 / s
    set u1 : ℝ := T.inv x 1 / s
    let box : Finset (ℤ × ℤ) :=
      Finset.Icc (⌊u0⌋ - 1) (⌊u0⌋ + 1) ×ˢ Finset.Icc (⌊u1⌋ - 1) (⌊u1⌋ + 1)
    have hbox_card : box.card = 9 := by
      simp only [box, Finset.card_product, Int.card_Icc]
      have h0 : ⌊u0⌋ + 1 + 1 - (⌊u0⌋ - 1) = 3 := by ring
      have h1 : ⌊u1⌋ + 1 + 1 - (⌊u1⌋ - 1) = 3 := by ring
      rw [h0, h1]; rfl
    let f : Tile 2 p m → ℤ × ℤ := fun t => ((t.ix.1 : ℤ), (t.iy.1 : ℤ))
    have hf_inj : Set.InjOn f
        (((Finset.univ.filter (fun t : Tile 2 p m => t.a.1 = a)).filter
          (fun t => x ∈ t.tripleImage T)) : Set (Tile 2 p m)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
      have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
      rcases Prod.mk.inj heq with ⟨hx, hy⟩
      cases t₁ with | mk a₁ ix₁ iy₁ hv₁ =>
      cases t₂ with | mk a₂ ix₂ iy₂ hv₂ =>
      simp only at ha1 ha2 hx hy
      simp only [Tile.mk.injEq]
      exact ⟨Fin.ext (by omega), Fin.ext (by exact_mod_cast hx), Fin.ext (by exact_mod_cast hy)⟩
    have hf_mem : ∀ t ∈ (Finset.univ.filter (fun t : Tile 2 p m => t.a.1 = a)).filter
        (fun t => x ∈ t.tripleImage T), f t ∈ box := by
      intro t ht
      have ha_eq : t.a.1 = a := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      have hx_mem : x ∈ t.tripleImage T := (Finset.mem_filter.mp ht).2
      have h0 := hx_mem 0 (Set.mem_univ 0)
      have h1 := hx_mem 1 (Set.mem_univ 1)
      have h10 : (1 : Fin 2).1 ≠ 0 := Nat.one_ne_zero
      simp only [Tile.scaledSide, OfNat.ofNat_ne_one,
        ↓reduceIte, Fin.val_zero, h10, ha_eq, Set.mem_Ioo] at h0 h1
      have hLs : 0 < T.L * s := mul_pos T.hL hs_pos
      have hdiv0 : u0 = (x 0 - T.b 0) / (T.L * s) := by
        simp only [u0, Homothety.inv, div_div]
      have hdiv1 : u1 = (x 1 - T.b 1) / (T.L * s) := by
        simp only [u1, Homothety.inv, div_div]
      have hu0_lo : (t.ix.1 : ℝ) - 1 < u0 := by
        rw [hdiv0, lt_div_iff₀ hLs]; linarith [h0.1]
      have hu0_hi : u0 < (t.ix.1 : ℝ) + 2 := by
        rw [hdiv0, div_lt_iff₀ hLs]; linarith [h0.2]
      have hu1_lo : (t.iy.1 : ℝ) - 1 < u1 := by
        rw [hdiv1, lt_div_iff₀ hLs]; linarith [h1.1]
      have hu1_hi : u1 < (t.iy.1 : ℝ) + 2 := by
        rw [hdiv1, div_lt_iff₀ hLs]; linarith [h1.2]
      have hfl0_1 : (⌊u0⌋ : ℝ) ≤ u0 := Int.floor_le u0
      have hfl0_2 : u0 < (⌊u0⌋ : ℝ) + 1 := Int.lt_floor_add_one u0
      have hfl1_1 : (⌊u1⌋ : ℝ) ≤ u1 := Int.floor_le u1
      have hfl1_2 : u1 < (⌊u1⌋ : ℝ) + 1 := Int.lt_floor_add_one u1
      have hix_lo : ⌊u0⌋ - 1 ≤ (t.ix.1 : ℤ) := by
        have : (⌊u0⌋ : ℝ) - 2 < (t.ix.1 : ℝ) := by linarith
        have : ⌊u0⌋ - 2 < (t.ix.1 : ℤ) := by exact_mod_cast this
        omega
      have hix_hi : (t.ix.1 : ℤ) ≤ ⌊u0⌋ + 1 := by
        have : (t.ix.1 : ℝ) < (⌊u0⌋ : ℝ) + 2 := by linarith
        have : (t.ix.1 : ℤ) < ⌊u0⌋ + 2 := by exact_mod_cast this
        omega
      have hiy_lo : ⌊u1⌋ - 1 ≤ (t.iy.1 : ℤ) := by
        have : (⌊u1⌋ : ℝ) - 2 < (t.iy.1 : ℝ) := by linarith
        have : ⌊u1⌋ - 2 < (t.iy.1 : ℤ) := by exact_mod_cast this
        omega
      have hiy_hi : (t.iy.1 : ℤ) ≤ ⌊u1⌋ + 1 := by
        have : (t.iy.1 : ℝ) < (⌊u1⌋ : ℝ) + 2 := by linarith
        have : (t.iy.1 : ℤ) < ⌊u1⌋ + 2 := by exact_mod_cast this
        omega
      simp only [box, f, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hix_lo, hix_hi⟩, ⟨hiy_lo, hiy_hi⟩⟩
    calc ((Finset.univ.filter (fun t : Tile 2 p m => t.a.1 = a)).filter
            (fun t => x ∈ t.tripleImage T)).card
        = (((Finset.univ.filter (fun t : Tile 2 p m => t.a.1 = a)).filter
            (fun t => x ∈ t.tripleImage T)).image f).card :=
          (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ box.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
      _ = 3 ^ 2 := by rw [hbox_card]; norm_num

lemma measurable_profileA {d : ℕ} [NeZero d] (p : ℝ)
    (F : Finset (IndexedCopy d)) (w : IndexedCopy d → ℝ) (H : ℝ) :
    Measurable (profileA p F w H) := by
  unfold profileA
  refine Finset.measurable_sum _ fun T _ => measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)
  have hmeas_tri : MeasurableSet (t.tripleImage T.T) := (isOpen_axisCube _ _).measurableSet
  by_cases ha : (2 : ℝ) ^ t.a.1 ≤ H
  · simp only [ha, true_and]
    exact Measurable.ite hmeas_tri measurable_const measurable_const
  · simp only [ha, false_and, ↓reduceIte]; exact measurable_const

lemma measurable_truncatedZ {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (F : Finset (IndexedCopy d)) (w : IndexedCopy d → ℝ) (H : ℝ) :
    Measurable (truncatedZ p seq F w H) := by
  unfold truncatedZ
  refine Finset.measurable_sum _ fun T _ => measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)
  have hmeas_im : MeasurableSet (t.image T.T) :=
    homothety_measurableSet_image T.T (by
      unfold Tile.toSet; split_ifs
      · exact measurableSet_bandSet p T.m t.a.1
      · refine (isOpen_unitCube d).measurableSet.inter ?_
        have hEq : {x : Euc d |
            (t.ix.1 : ℝ) * tileSide d p T.m t.a.1 < x 0 ∧
              x 0 < ((t.ix.1 : ℝ) + 1) * tileSide d p T.m t.a.1 ∧
              ∀ j : Fin d, j.1 ≠ 0 →
                (t.iy.1 : ℝ) * tileSide d p T.m t.a.1 < x j ∧
                  x j < ((t.iy.1 : ℝ) + 1) * tileSide d p T.m t.a.1} =
            ({x : Euc d | (t.ix.1 : ℝ) * tileSide d p T.m t.a.1 < x 0} ∩
             {x : Euc d | x 0 < ((t.ix.1 : ℝ) + 1) * tileSide d p T.m t.a.1}) ∩
            ⋂ (j : Fin d) (_ : j.1 ≠ 0),
              ({x : Euc d | (t.iy.1 : ℝ) * tileSide d p T.m t.a.1 < x j} ∩
               {x : Euc d | x j < ((t.iy.1 : ℝ) + 1) * tileSide d p T.m t.a.1}) := by
          ext x; simp [and_assoc]
        change MeasurableSet {x : Euc d |
            (t.ix.1 : ℝ) * tileSide d p T.m t.a.1 < x 0 ∧
              x 0 < ((t.ix.1 : ℝ) + 1) * tileSide d p T.m t.a.1 ∧
              ∀ j : Fin d, j.1 ≠ 0 →
                (t.iy.1 : ℝ) * tileSide d p T.m t.a.1 < x j ∧
                  x j < ((t.iy.1 : ℝ) + 1) * tileSide d p T.m t.a.1}
        rw [hEq]
        exact ((measurableSet_lt measurable_const (measurable_pi_apply (0 : Fin d))).inter
          (measurableSet_lt (measurable_pi_apply (0 : Fin d)) measurable_const)).inter
          (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
            (measurableSet_lt measurable_const (measurable_pi_apply j)).inter
              (measurableSet_lt (measurable_pi_apply j) measurable_const)))
  have hmeas_push : Measurable (T.T.pushFn ((seq T.m T.hm).F T.m)) := by
    unfold Homothety.pushFn
    exact Measurable.ite ((isOpen_unitCube d).measurableSet.preimage (homothety_measurable_inv T.T))
      ((measurable_densityF hp (seq T.m T.hm).ω T.m le_rfl).comp (homothety_measurable_inv T.T))
      measurable_const
  by_cases ha : (2 : ℝ) ^ t.a.1 ≤ H
  · simp only [ha, true_and]
    exact Measurable.ite hmeas_im hmeas_push measurable_const
  · simp only [ha, false_and, ↓reduceIte]; exact measurable_const

lemma measurable_cubeMaxOp (d : ℕ) (f : Euc d → ℝ≥0∞) :
    Measurable (cubeMaxOp d f) := by
  -- Strict superlevel sets `{z | α < cubeMaxOp d f z}` are open unions of open cubes `axisCube c s`!
  apply measurable_of_Ioi
  intro α
  have hopen : IsOpen {z : Euc d | α < cubeMaxOp d f z} := by
    have hEq : {z : Euc d | α < cubeMaxOp d f z} =
        ⋃ (c : Euc d) (s : ℝ) (_ : 0 < s) (_ : α < lavg d (axisCube c s) f), axisCube c s := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cubeMaxOp, lt_iSup_iff, exists_prop]
      constructor
      · rintro ⟨c, s, hs, hz, hlt⟩; exact ⟨c, s, hs, hlt, hz⟩
      · rintro ⟨c, s, hs, hlt, hz⟩; exact ⟨c, s, hs, hz, hlt⟩
    rw [hEq]
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_iUnion fun _ => isOpen_axisCube _ _
  exact hopen.measurableSet

/-! ### 2. Weak-Type (1,1) Layer-Cake Bound & Minkowski over Finsets -/

/-- Layer-cake consequence of weak-type `(1,1)` for `cubeMaxOp`:
for `n ≥ 3`, `r = (n - 1) / n ∈ (0, 1)`, measurable `E` of finite measure `V`, and measurable `f`,
`∫_E (ℳ f)^r ≤ n K^r V^{1 - r} (∫ f)^r`. -/
lemma lintegral_cubeMaxOp_rpow_le {d : ℕ} (HL : HardyLittlewoodCubeBounds d)
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ C_lc : ℝ, 0 < C_lc ∧
      ∀ (E : Set (Euc d)), MeasurableSet E → volume E < ⊤ →
        ∀ (f : Euc d → ℝ≥0∞), Measurable f → (∫⁻ x, f x ∂volume) < ⊤ →
          ∫⁻ z in E, (cubeMaxOp d f z) ^ (((n : ℝ) - 1) / (n : ℝ)) ∂volume ≤
            ENNReal.ofReal C_lc * (volume E) ^ (1 / (n : ℝ)) *
              (∫⁻ x, f x ∂volume) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
  obtain ⟨K, hK_pos, hK⟩ := HL.weakType11
  set r : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hn3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hr_pos : 0 < r := div_pos hn1_pos hn_pos
  have hr_lt : r < 1 := (div_lt_one hn_pos).mpr (by linarith)
  have h1sub : 1 - r = 1 / (n : ℝ) := by simp only [r]; field_simp; ring
  refine ⟨(n : ℝ) * K ^ r, by positivity, ?_⟩
  intro E hE_meas hE_fin f hf_meas hf_fin
  by_cases hV0 : volume E = 0
  · rw [Measure.restrict_eq_zero.mpr hV0, lintegral_zero_measure]; exact zero_le
  by_cases hI0 : ∫⁻ x, f x ∂volume = 0
  · -- If `∫ f = 0`, then `f = 0` a.e., so `cubeMaxOp d f = 0` everywhere!
    have hM0 : ∀ z, cubeMaxOp d f z = 0 := by
      intro z
      unfold cubeMaxOp lavg
      refine le_antisymm (iSup_le fun c => iSup_le fun s => iSup_le fun hs => iSup_le fun _ => ?_) zero_le
      have hle : ∫⁻ x in axisCube c s, f x ∂volume ≤ ∫⁻ x, f x ∂volume := by
        simpa only [setLIntegral_univ] using lintegral_mono_set (μ := volume) (f := f) (Set.subset_univ (axisCube c s))
      rw [hI0, nonpos_iff_eq_zero] at hle
      rw [hle, ENNReal.zero_div]
    simp [hM0, hr_pos]
  -- Both `V = (volume E).toReal > 0` and `I = (∫⁻ f).toReal > 0`
  set V : ℝ := (volume E).toReal
  set I : ℝ := (∫⁻ x, f x ∂volume).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos hV0 (ne_of_lt hE_fin)
  have hI_pos : 0 < I := ENNReal.toReal_pos hI0 (ne_of_lt hf_fin)
  have hVE : volume E = ENNReal.ofReal V := (ENNReal.ofReal_toReal (ne_of_lt hE_fin)).symm
  have hIf : ∫⁻ x, f x ∂volume = ENNReal.ofReal I := (ENNReal.ofReal_toReal (ne_of_lt hf_fin)).symm
  -- First show `cubeMaxOp d f z < ⊤` a.e.
  have hae_fin : ∀ᵐ z ∂volume, cubeMaxOp d f z ≠ ⊤ := by
    rw [ae_iff]
    have hsub : {z : Euc d | ¬ cubeMaxOp d f z ≠ ⊤} ⊆
        ⋂ (k : ℕ), {z : Euc d | ENNReal.ofReal ((k : ℝ) + 1) < cubeMaxOp d f z} := by
      intro z hz
      simp only [Set.mem_ofPred_eq, not_not] at hz
      refine Set.mem_iInter.mpr fun k => ?_
      change ENNReal.ofReal ((k : ℝ) + 1) < cubeMaxOp d f z
      rw [hz]; exact ENNReal.ofReal_lt_top
    apply le_antisymm _ zero_le
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    obtain ⟨k, hk⟩ := exists_nat_gt (K * I / ε.toReal)
    by_cases hεtop : ε = ⊤
    · subst hεtop; exact le_top
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) hεtop
    calc volume {z : Euc d | ¬ cubeMaxOp d f z ≠ ⊤}
        ≤ volume {z : Euc d | ENNReal.ofReal ((k : ℝ) + 1) < cubeMaxOp d f z} :=
          measure_mono (Subset.trans hsub (Set.iInter_subset _ k))
      _ ≤ ENNReal.ofReal (K / ((k : ℝ) + 1)) * ENNReal.ofReal I := by
          rw [← hIf]; exact hK f hf_meas ((k : ℝ) + 1) (by positivity)
      _ = ENNReal.ofReal (K * I / ((k : ℝ) + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal ε.toReal := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ (by positivity)]
          have h1 : K * I / ε.toReal < (k : ℝ) + 1 := by linarith
          have := (div_lt_iff₀ hε_pos).mp h1
          linarith
      _ = ε := ENNReal.ofReal_toReal hεtop
  -- Rewrite LHS as `∫⁻ z in E, ENNReal.ofReal ((cubeMaxOp d f z).toReal ^ r)` and apply layer cake!
  let g : Euc d → ℝ := fun z => (cubeMaxOp d f z).toReal ^ r
  have hg_meas : Measurable g :=
    ((measurable_cubeMaxOp d f).ennreal_toReal).pow_const r
  have hg_nn : ∀ z, 0 ≤ g z := fun z => Real.rpow_nonneg ENNReal.toReal_nonneg r
  have hLHS_eq : ∫⁻ z in E, (cubeMaxOp d f z) ^ r ∂volume =
      ∫⁻ z in E, ENNReal.ofReal (g z) ∂volume := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hae_fin] with z hz
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (le_of_lt hr_pos),
        ENNReal.ofReal_toReal hz]
  rw [hLHS_eq, MeasureTheory.lintegral_eq_lintegral_meas_lt (volume.restrict E)
    (Filter.Eventually.of_forall hg_nn) hg_meas.aemeasurable]
  -- Bound integrand at each `t > 0` by `min (ofReal V) (ofReal (K * I * t^{-1/r}))`
  set t₀ : ℝ := (K * I / V) ^ r
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (by positivity) r
  have htail_bound : ∀ t : ℝ, 0 < t →
      (volume.restrict E) {z : Euc d | t < g z} ≤
        if t ≤ t₀ then ENNReal.ofReal V else ENNReal.ofReal (K * I * t ^ (-(1 / r))) := by
    intro t ht
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hg_meas)]
    split_ifs with htle
    · rw [← hVE]; exact measure_mono Set.inter_subset_right
    · have hsub : {z : Euc d | t < g z} ∩ E ⊆
          {z : Euc d | ENNReal.ofReal (t ^ (1 / r)) < cubeMaxOp d f z} ∪
          {z : Euc d | cubeMaxOp d f z = ⊤} := by
        intro z ⟨hzt, _⟩
        by_cases htop : cubeMaxOp d f z = ⊤
        · exact Or.inr htop
        · left
          simp only [Set.mem_ofPred_eq, g] at hzt ⊢
          have hpow : t ^ (1 / r) < (cubeMaxOp d f z).toReal := by
            have h1 := Real.rpow_lt_rpow (le_of_lt ht) hzt (by positivity : 0 < 1 / r)
            rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel (ne_of_gt hr_pos),
                Real.rpow_one] at h1
            exact h1
          rw [← ENNReal.ofReal_toReal htop]
          exact ENNReal.ofReal_lt_ofReal_iff (lt_trans (Real.rpow_pos_of_pos ht _) hpow) |>.mpr hpow
      have hnull_top : volume {z : Euc d | cubeMaxOp d f z = ⊤} = 0 := by
        have := ae_iff.mp hae_fin
        simpa [not_not] using this
      calc volume ({z : Euc d | t < g z} ∩ E)
          ≤ volume {z : Euc d | ENNReal.ofReal (t ^ (1 / r)) < cubeMaxOp d f z} +
              volume {z : Euc d | cubeMaxOp d f z = ⊤} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = volume {z : Euc d | ENNReal.ofReal (t ^ (1 / r)) < cubeMaxOp d f z} := by
            rw [hnull_top, add_zero]
        _ ≤ ENNReal.ofReal (K / t ^ (1 / r)) * ENNReal.ofReal I := by
            rw [← hIf]; exact hK f hf_meas (t ^ (1 / r)) (Real.rpow_pos_of_pos ht _)
        _ = ENNReal.ofReal (K * I * t ^ (-(1 / r))) := by
            rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg (le_of_lt ht)]
            congr 1; ring
  -- Split `Ioi 0` into `Ioc 0 t₀ ∪ Ioi t₀` and integrate!
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 t₀ ∪ Set.Ioi t₀ := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; by_cases h : t ≤ t₀
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨ht, _⟩ | ht); exact ht; exact lt_trans ht₀_pos ht
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) t₀) (Set.Ioi t₀) := by
    rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2, Set.mem_Ioi.mp h2]
  rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
  have hpart1 : ∫⁻ t in Set.Ioc (0 : ℝ) t₀, (volume.restrict E) {z : Euc d | t < g z} ∂volume ≤
      ENNReal.ofReal (V * t₀) := by
    calc ∫⁻ t in Set.Ioc (0 : ℝ) t₀, (volume.restrict E) {z : Euc d | t < g z} ∂volume
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) t₀, ENNReal.ofReal V ∂volume := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro t ht
          have h := htail_bound t ht.1
          simpa only [ht.2, ↓reduceIte] using h
      _ = ENNReal.ofReal V * ENNReal.ofReal t₀ := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (V * t₀) := (ENNReal.ofReal_mul (le_of_lt hV_pos)).symm
  have hpart2 : ∫⁻ t in Set.Ioi t₀, (volume.restrict E) {z : Euc d | t < g z} ∂volume ≤
      ENNReal.ofReal (((n : ℝ) - 1) * V * t₀) := by
    have hmono : ∫⁻ t in Set.Ioi t₀, (volume.restrict E) {z : Euc d | t < g z} ∂volume ≤
        ENNReal.ofReal (K * I) * ∫⁻ t in Set.Ioi t₀, ENNReal.ofReal (t ^ (-(1 / r))) ∂volume := by
      have hm_rpow : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (-(1 / r)))) :=
        (measurable_id.pow_const _).ennreal_ofReal
      rw [← lintegral_const_mul _ hm_rpow]
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      have hgt : t₀ < t := ht
      have h := htail_bound t (lt_trans ht₀_pos hgt)
      simp only [not_le.mpr hgt, ↓reduceIte] at h
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact h
    -- Evaluate `∫_{t₀}^∞ t^{-1/r} dt = (r / (1 - r)) * t₀^{1 - 1/r} = (n - 1) * t₀^{1 - 1/r}`
    have hlt_neg1 : -(1 / r) < -1 := by
      have : 1 < 1 / r := (one_lt_div hr_pos).mpr hr_lt
      linarith
    have hInt_Ioi : IntegrableOn (fun t : ℝ => t ^ (-(1 / r))) (Set.Ioi t₀) volume :=
      integrableOn_Ioi_rpow_of_lt hlt_neg1 ht₀_pos
    have hval_Ioi : ∫ t in Set.Ioi t₀, t ^ (-(1 / r)) = -t₀ ^ (-(1 / r) + 1) / (-(1 / r) + 1) :=
      integral_Ioi_rpow_of_lt hlt_neg1 ht₀_pos
    have hlint_Ioi : ∫⁻ t in Set.Ioi t₀, ENNReal.ofReal (t ^ (-(1 / r))) ∂volume =
        ENNReal.ofReal (-t₀ ^ (-(1 / r) + 1) / (-(1 / r) + 1)) := by
      rw [← hval_Ioi, ofReal_integral_eq_lintegral_ofReal hInt_Ioi]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (le_of_lt (lt_trans ht₀_pos ht)) _
    have halg : K * I * (-t₀ ^ (-(1 / r) + 1) / (-(1 / r) + 1)) = ((n : ℝ) - 1) * V * t₀ := by
      have hexp_val : -(1 / r) + 1 = -(1 / ((n : ℝ) - 1)) := by
        simp only [r]; have : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1_pos
        field_simp; ring
      have ht0_pow : t₀ ^ (-(1 / r)) = V / (K * I) := by
        simp only [t₀]
        rw [← Real.rpow_mul (by positivity), mul_neg, mul_one_div_cancel (ne_of_gt hr_pos),
            Real.rpow_neg_one, inv_div]
      have hpow_split : t₀ ^ (-(1 / r) + 1) = t₀ ^ (-(1 / r)) * t₀ := by
        rw [Real.rpow_add ht₀_pos, Real.rpow_one]
      rw [hpow_split, ht0_pow, hexp_val]
      have hKI : K * I ≠ 0 := ne_of_gt (mul_pos hK_pos hI_pos)
      have hn1 : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1_pos
      field_simp
    calc ∫⁻ t in Set.Ioi t₀, (volume.restrict E) {z : Euc d | t < g z} ∂volume
        ≤ ENNReal.ofReal (K * I) * ENNReal.ofReal (-t₀ ^ (-(1 / r) + 1) / (-(1 / r) + 1)) := by
          rwa [hlint_Ioi] at hmono
      _ = ENNReal.ofReal (K * I * (-t₀ ^ (-(1 / r) + 1) / (-(1 / r) + 1))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (((n : ℝ) - 1) * V * t₀) := by rw [halg]
  calc ∫⁻ t in Set.Ioc 0 t₀, (volume.restrict E) {z : Euc d | t < g z} ∂volume +
        ∫⁻ t in Set.Ioi t₀, (volume.restrict E) {z : Euc d | t < g z} ∂volume
      ≤ ENNReal.ofReal (V * t₀) + ENNReal.ofReal (((n : ℝ) - 1) * V * t₀) := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal ((n : ℝ) * V * t₀) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ = ENNReal.ofReal ((n : ℝ) * K ^ r) * (ENNReal.ofReal V) ^ (1 / (n : ℝ)) *
          (ENNReal.ofReal I) ^ r := by
        rw [ENNReal.ofReal_rpow_of_pos hV_pos, ENNReal.ofReal_rpow_of_pos hI_pos,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [t₀]
        rw [Real.div_rpow (by positivity) (le_of_lt hV_pos),
            Real.mul_rpow (le_of_lt hK_pos) (le_of_lt hI_pos)]
        have hV_comb : V * (V ^ r)⁻¹ = V ^ (1 / (n : ℝ)) := by
          have hexp : (1 : ℝ) + -r = 1 / (n : ℝ) := by linarith [h1sub]
          calc V * (V ^ r)⁻¹ = V ^ (1 : ℝ) * V ^ (-r) := by rw [Real.rpow_one, Real.rpow_neg (le_of_lt hV_pos)]
            _ = V ^ ((1 : ℝ) + -r) := (Real.rpow_add hV_pos 1 (-r)).symm
            _ = V ^ (1 / (n : ℝ)) := by rw [hexp]
        calc (n : ℝ) * V * (K ^ r * I ^ r / V ^ r)
            = (n : ℝ) * K ^ r * (V * (V ^ r)⁻¹) * I ^ r := by ring
          _ = (n : ℝ) * K ^ r * V ^ (1 / (n : ℝ)) * I ^ r := by rw [hV_comb]
    _ = ENNReal.ofReal ((n : ℝ) * K ^ r) * (volume E) ^ (1 / (n : ℝ)) *
          (∫⁻ x, f x ∂volume) ^ r := by rw [hVE, hIf]

/-- Minkowski's inequality over a `Finset`: `(∫⁻ (∑ i ∈ s, f i)^p)^{1/p} ≤ ∑ i ∈ s, (∫⁻ (f i)^p)^{1/p}`. -/
lemma lintegral_Lp_finset_sum_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp1 : 1 ≤ p) (s : Finset ι) (f : ι → α → ℝ≥0∞)
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    (∫⁻ x, (∑ i ∈ s, f i x) ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ s, (∫⁻ x, (f i x) ^ p ∂μ) ^ (1 / p) := by
  induction s using Finset.induction_on with
  | empty =>
    have hp_pos : 0 < p := by linarith
    simp [ENNReal.zero_rpow_of_pos hp_pos, hp_pos]
  | insert a s ha ih =>
    have hfa : AEMeasurable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AEMeasurable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_meas : AEMeasurable (fun x => ∑ i ∈ s, f i x) μ :=
      Finset.aemeasurable_fun_sum s hfs
    simp_rw [Finset.sum_insert ha]
    exact (ENNReal.lintegral_Lp_add_le hfa hsum_meas hp1).trans (by gcongr; exact ih hfs)

/-! ### 3. Lemma 7.2: Deterministic Profile Bound `(D)` -/

end Moments

open LocalWeights Moments in
/-- **Lemma 7.2 (Deterministic profile bound `(D)`).** -/
theorem lem_7_2_profile_bound_proved
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2)
    (HL : HardyLittlewoodCubeBounds d)
    (p : ℝ) (hp : 1 < p) :
    ∃ C_pn : ℝ, 0 < C_pn ∧
      ∀ (F : Finset (IndexedCopy d)) (blk : IndexedCopy d → Block d)
        (w : IndexedCopy d → ℝ) (E_B : Block d → Set (Euc d)) (H : ℝ),
        1 ≤ H →
        (∀ T ∈ F, InBlock T (blk T)) →
        (∀ T ∈ F, 0 ≤ w T) →
        (∀ B, MeasurableSet (E_B B)) →
        (∀ B₁ B₂, B₁ ≠ B₂ → Disjoint (E_B B₁) (E_B B₂)) →
        (∀ B, E_B B ⊆ {x : Euc d | ∀ i, B.D * (B.j i : ℝ) ≤ x i ∧ x i ≤ B.D * ((B.j i : ℝ) + 3)}) →
        (∀ B, ∑ T ∈ F.filter (fun T => blk T = B), w T = (volume (E_B B)).toReal) →
        let V := ∑ T ∈ F, w T
        (∫⁻ x, ENNReal.ofReal (profileA p F w H x) ≤ ENNReal.ofReal ((3 : ℝ) ^ d * p * V)) ∧
        (∫⁻ x, ENNReal.ofReal (profileA p F w H x) ^ (momentExp p) ≤
          ENNReal.ofReal (C_pn * V * H ^ ((momentExp p : ℝ) - conjExp p))) := by
  set n : ℕ := momentExp p
  have hn3 : 3 ≤ n := momentExp_ge_three p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnq : conjExp p < (n : ℝ) := momentExp_gt_conjExp hp
  set θ : ℝ := 1 - conjExp p / (n : ℝ)
  have hθ_pos : 0 < θ := by
    simp only [θ]; rw [sub_pos, div_lt_one hn_pos]; exact hnq
  have h2θ_gt1 : 1 < (2 : ℝ) ^ θ := Real.one_lt_rpow (by norm_num) hθ_pos
  have hgeom_den : 0 < 1 - (2 : ℝ) ^ (-θ) := by
    rw [sub_pos, Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ h2θ_gt1
  obtain ⟨C_lc, hClc_pos, hlc⟩ := lintegral_cubeMaxOp_rpow_le HL hn3
  -- Final constant for `‖A‖_n^n`: `((21^d * C_lc) / (1 - 2^{-θ}))^n`
  set C_band : ℝ := (21 : ℝ) ^ d * C_lc
  set C_pn : ℝ := (C_band / (1 - (2 : ℝ) ^ (-θ))) ^ n
  refine ⟨C_pn, by positivity, ?_⟩
  intro F blk w E_B H hH hIn hw hEB_meas hEB_disj hEB_box hEB_sum V
  -- Useful finite-volume fact for `E_B B`
  have hEB_fin : ∀ B, volume (E_B B) < ⊤ := by
    intro B
    have hbox_sub : {x : Euc d | ∀ i, B.D * (B.j i : ℝ) ≤ x i ∧ x i ≤ B.D * ((B.j i : ℝ) + 3)} ⊆
        axisCube (fun i => B.D * (B.j i : ℝ) - 1) (3 * B.D + 2) := by
      intro x hx i _; simp only [Set.mem_Ioo]; constructor <;> linarith [hx i]
    calc volume (E_B B) ≤ volume (axisCube (fun i => B.D * (B.j i : ℝ) - 1) (3 * B.D + 2)) :=
          measure_mono (Subset.trans (hEB_box B) hbox_sub)
      _ = ENNReal.ofReal ((3 * B.D + 2) ^ d) := volume_axisCube _ (by unfold Block.D; positivity)
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hV_nn : 0 ≤ V := Finset.sum_nonneg hw
  constructor
  · -- Part 1: `L¹` bound `∫ A ≤ 3^d p V`
    unfold profileA
    have hterm_nn : ∀ T ∈ F, ∀ x : Euc d, 0 ≤ (w T / T.T.L ^ d) *
        ∑ t : Tile d p T.m, if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.tripleImage T.T then (2 : ℝ) ^ t.a.1 else 0 := by
      intro T hT x
      exact mul_nonneg (div_nonneg (hw T hT) (pow_nonneg (le_of_lt T.T.hL) d))
        (Finset.sum_nonneg fun t _ => by split_ifs <;> positivity)
    have hofReal_sum : ∀ x : Euc d,
        ENNReal.ofReal (∑ T ∈ F, (w T / T.T.L ^ d) *
          ∑ t : Tile d p T.m, if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.tripleImage T.T then (2 : ℝ) ^ t.a.1 else 0) =
        ∑ T ∈ F, ENNReal.ofReal (w T / T.T.L ^ d) *
          ∑ t : Tile d p T.m,
            if (2 : ℝ) ^ t.a.1 ≤ H then (t.tripleImage T.T).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ t.a.1)) x
            else 0 := by
      intro x
      rw [ENNReal.ofReal_sum_of_nonneg (fun T hT => hterm_nn T hT x)]
      apply Finset.sum_congr rfl; intro T hT
      rw [ENNReal.ofReal_mul (div_nonneg (hw T hT) (pow_nonneg (le_of_lt T.T.hL) d)),
          ENNReal.ofReal_sum_of_nonneg (fun t _ => by split_ifs <;> positivity)]
      congr 1; apply Finset.sum_congr rfl; intro t _
      by_cases ha : (2 : ℝ) ^ t.a.1 ≤ H
      · by_cases hx : x ∈ t.tripleImage T.T <;> simp [ha, hx]
      · simp [ha]
    simp_rw [hofReal_sum]
    have hmeas_tile : ∀ (T : IndexedCopy d) (t : Tile d p T.m),
        Measurable (fun x : Euc d =>
          if (2 : ℝ) ^ t.a.1 ≤ H then (t.tripleImage T.T).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ t.a.1)) x
          else 0) := fun T t => by
      by_cases ha : (2 : ℝ) ^ t.a.1 ≤ H
      · simp only [ha, ↓reduceIte]; exact measurable_const.indicator (isOpen_axisCube _ _).measurableSet
      · simp only [ha, ↓reduceIte]; exact measurable_const
    have hmeas_T : ∀ T ∈ F, Measurable (fun x : Euc d =>
        ENNReal.ofReal (w T / T.T.L ^ d) *
          ∑ t : Tile d p T.m,
            if (2 : ℝ) ^ t.a.1 ≤ H then (t.tripleImage T.T).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ t.a.1)) x
            else 0) := fun T _ => measurable_const.mul (Finset.measurable_sum _ fun t _ => hmeas_tile T t)
    rw [lintegral_finsetSum F hmeas_T]
    have hT_bound : ∀ T ∈ F,
        ∫⁻ x, ENNReal.ofReal (w T / T.T.L ^ d) *
          ∑ t : Tile d p T.m,
            (if (2 : ℝ) ^ t.a.1 ≤ H then (t.tripleImage T.T).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ t.a.1)) x
             else 0) ∂volume ≤
          ENNReal.ofReal ((3 : ℝ) ^ d * p * w T) := by
      intro T hT
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun t _ => hmeas_tile T t),
          lintegral_finsetSum _ (fun t _ => hmeas_tile T t)]
      have htiles : ∑ t : Tile d p T.m,
          ∫⁻ x, (if (2 : ℝ) ^ t.a.1 ≤ H then
            (t.tripleImage T.T).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ t.a.1)) x else 0) ∂volume ≤
          ENNReal.ofReal ((3 : ℝ) ^ d * T.T.L ^ d) * ENNReal.ofReal p := by
        have h1 : ∀ t : Tile d p T.m,
            ∫⁻ x, (if (2 : ℝ) ^ t.a.1 ≤ H then
              (t.tripleImage T.T).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ t.a.1)) x else 0) ∂volume ≤
              ENNReal.ofReal ((3 : ℝ) ^ d * T.T.L ^ d) * (ENNReal.ofReal ((2 : ℝ) ^ t.a.1) * volume t.toSet) := by
          intro t
          by_cases ha : (2 : ℝ) ^ t.a.1 ≤ H
          · simp only [ha, ↓reduceIte]
            have hmt : MeasurableSet (t.tripleImage T.T) := (isOpen_axisCube _ _).measurableSet
            rw [lintegral_indicator hmt, setLIntegral_const,
                tile_volume_tripleImage t hd hp T.T]
            exact le_of_eq (by ring)
          · simp [ha]
        calc ∑ t : Tile d p T.m, _
            ≤ ∑ t : Tile d p T.m, ENNReal.ofReal ((3 : ℝ) ^ d * T.T.L ^ d) *
                (ENNReal.ofReal ((2 : ℝ) ^ t.a.1) * volume t.toSet) := Finset.sum_le_sum fun t _ => h1 t
          _ = ENNReal.ofReal ((3 : ℝ) ^ d * T.T.L ^ d) *
                ∑ t : Tile d p T.m, ENNReal.ofReal ((2 : ℝ) ^ t.a.1) * volume t.toSet := (Finset.mul_sum ..).symm
          _ ≤ ENNReal.ofReal ((3 : ℝ) ^ d * T.T.L ^ d) * ENNReal.ofReal p := by
              gcongr
              have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Tile d p T.m)) (fun t : Tile d p T.m => t.toSet) :=
                fun t₁ _ t₂ _ hne => tile_disjoint hd hp hne
              have hmeas_t : ∀ t : Tile d p T.m, MeasurableSet t.toSet := fun t => by
                rw [tile_toSet_eq_axisCube t hd hp]; exact (isOpen_axisCube _ _).measurableSet
              calc ∑ t : Tile d p T.m, ENNReal.ofReal ((2 : ℝ) ^ t.a.1) * volume t.toSet
                  = ∑ t : Tile d p T.m, ∫⁻ x in t.toSet, ENNReal.ofReal (profileW d p T.m x) ∂volume := by
                    apply Finset.sum_congr rfl; intro t _
                    have hcongr : ∫⁻ x in t.toSet, ENNReal.ofReal (profileW d p T.m x) ∂volume =
                        ∫⁻ _ in t.toSet, ENNReal.ofReal ((2 : ℝ) ^ t.a.1) ∂volume :=
                      setLIntegral_congr_fun (hmeas_t t) fun x hx => by
                        have := densityF_on_band_le hp (P0 := 2) (fun _ _ => Equiv.refl _)
                          (Nat.le_of_lt_succ t.a.2) (tile_toSet_subset_bandSet t hd hp hx) 0 (Nat.zero_le _)
                        simp only [densityF] at this; exact congrArg ENNReal.ofReal this
                    rw [hcongr, setLIntegral_const]
                _ = ∫⁻ x in ⋃ t ∈ (Finset.univ : Finset (Tile d p T.m)), t.toSet,
                      ENNReal.ofReal (profileW d p T.m x) ∂volume :=
                    (lintegral_biUnion_finset hdisj (fun t _ => hmeas_t t) _).symm
                _ ≤ ∫⁻ x in unitCube d, ENNReal.ofReal (profileW d p T.m x) ∂volume :=
                    lintegral_mono_set (Set.iUnion₂_subset fun t _ => tile_toSet_subset_unitCube t hd hp)
                _ ≤ ENNReal.ofReal p := (lintegral_profileW_bounds hp T.m).2
      calc ENNReal.ofReal (w T / T.T.L ^ d) * ∑ t : Tile d p T.m, _
          ≤ ENNReal.ofReal (w T / T.T.L ^ d) * (ENNReal.ofReal ((3 : ℝ) ^ d * T.T.L ^ d) * ENNReal.ofReal p) := by
            gcongr
        _ = ENNReal.ofReal ((3 : ℝ) ^ d * p * w T) := by
            rw [← ENNReal.ofReal_mul (by have := T.T.hL; positivity),
                ← ENNReal.ofReal_mul (div_nonneg (hw T hT) (pow_nonneg (le_of_lt T.T.hL) d))]
            congr 1; field_simp [ne_of_gt (pow_pos T.T.hL d)]
    calc ∑ T ∈ F, _
        ≤ ∑ T ∈ F, ENNReal.ofReal ((3 : ℝ) ^ d * p * w T) := Finset.sum_le_sum hT_bound
      _ = ENNReal.ofReal (∑ T ∈ F, (3 : ℝ) ^ d * p * w T) :=
          (ENNReal.ofReal_sum_of_nonneg fun T hT => by have := hw T hT; positivity).symm
      _ = ENNReal.ofReal ((3 : ℝ) ^ d * p * V) := by rw [← Finset.mul_sum]
  · -- Part 2: `L^n` bound `∫ A^n ≤ C_{p,n} V H^{n - q}`
    by_cases hV0 : V = 0
    · -- If `V = 0`, every `w T = 0` for `T ∈ F`, so `profileA = 0`!
      have hw0 : ∀ T ∈ F, w T = 0 := fun T hT =>
        (Finset.sum_eq_zero_iff_of_nonneg hw).mp hV0 T hT
      have hA0 : ∀ x, profileA p F w H x = 0 := fun x => by
        unfold profileA; apply Finset.sum_eq_zero; intro T hT; simp [hw0 T hT]
      simp [hA0, show n ≠ 0 by omega]
    have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    -- Decompose `profileA` by band index `a ∈ bands := (range (⌊H⌋_+ + 1)).filter (2^a ≤ H)`
    let bands : Finset ℕ := (Finset.range (Nat.floor H + 1)).filter (fun a => (2 : ℝ) ^ a ≤ H)
    let Aa (a : ℕ) (x : Euc d) : ℝ≥0∞ :=
      ∑ T ∈ F, ENNReal.ofReal (w T / T.T.L ^ d * (2 : ℝ) ^ a) *
        ∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
          (t.tripleImage T.T).indicator 1 x
    have hAa_meas : ∀ a, Measurable (Aa a) := fun a =>
      Finset.measurable_sum _ fun T _ => measurable_const.mul
        (Finset.measurable_sum _ fun t _ => measurable_const.indicator (isOpen_axisCube _ _).measurableSet)
    have hA_decomp : ∀ x, ENNReal.ofReal (profileA p F w H x) = ∑ a ∈ bands, Aa a x := by
      intro x
      unfold profileA
      rw [ENNReal.ofReal_sum_of_nonneg (fun T hT =>
        mul_nonneg (div_nonneg (hw T hT) (pow_nonneg (le_of_lt T.T.hL) d))
          (Finset.sum_nonneg fun t _ => by split_ifs <;> positivity))]
      simp_rw [Aa]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T hT
      rw [ENNReal.ofReal_mul (div_nonneg (hw T hT) (pow_nonneg (le_of_lt T.T.hL) d)),
          ENNReal.ofReal_sum_of_nonneg (fun t _ => by split_ifs <;> positivity)]
      -- Group tiles of `T` by `t.a.1 ∈ bands`
      have hgroup : ∀ a ∈ bands,
          ENNReal.ofReal (w T / T.T.L ^ d * (2 : ℝ) ^ a) *
            ∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a), (t.tripleImage T.T).indicator 1 x =
          ENNReal.ofReal (w T / T.T.L ^ d) *
            ∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
              ENNReal.ofReal (if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.tripleImage T.T then (2 : ℝ) ^ t.a.1 else 0) := by
        intro a ha
        have haH : (2 : ℝ) ^ a ≤ H := (Finset.mem_filter.mp ha).2
        rw [ENNReal.ofReal_mul (div_nonneg (hw T hT) (pow_nonneg (le_of_lt T.T.hL) d)), mul_assoc,
            Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro t ht
        have hta : t.a.1 = a := (Finset.mem_filter.mp ht).2
        rw [hta]
        by_cases hx : x ∈ t.tripleImage T.T <;> simp [haH, hx]
      rw [Finset.sum_congr rfl hgroup, ← Finset.mul_sum]
      congr 1
      -- Every tile with `2^t.a.1 ≤ H` has `t.a.1 ∈ bands` since `t.a.1 < 2^t.a.1 ≤ H`
      have hfilt : ∑ t : Tile d p T.m,
            ENNReal.ofReal (if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.tripleImage T.T then (2 : ℝ) ^ t.a.1 else 0) =
          ∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => (2 : ℝ) ^ t.a.1 ≤ H),
            ENNReal.ofReal (if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.tripleImage T.T then (2 : ℝ) ^ t.a.1 else 0) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro t _
        by_cases ha : (2 : ℝ) ^ t.a.1 ≤ H <;> simp [ha]
      rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (g := fun t : Tile d p T.m => t.a.1) (t := bands)]
      · apply Finset.sum_congr rfl; intro a ha
        congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have haH := (Finset.mem_filter.mp ha).2
        exact ⟨fun ⟨_, hta⟩ => hta, fun hta => ⟨hta ▸ haH, hta⟩⟩
      · intro t ht
        have htH : (2 : ℝ) ^ t.a.1 ≤ H := (Finset.mem_filter.mp ht).2
        have hlt : (t.a.1 : ℝ) < (2 : ℝ) ^ t.a.1 := by
          exact_mod_cast Nat.lt_two_pow_self (n := t.a.1)
        have hle_fl : t.a.1 ≤ Nat.floor H := (Nat.le_floor_iff (by linarith)).mpr (le_of_lt (lt_of_lt_of_le hlt htH))
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htH⟩
    -- Single-band `L^n` bound for each `a ∈ bands`:
    -- `(∫⁻ Aa^n)^{1/n} ≤ ofReal (C_band * 2^{a θ} * V^{1/n})`
    let Bset : Finset (Block d) := F.image blk
    let E_all : Set (Euc d) := ⋃ B ∈ Bset, E_B B
    have hEall_meas : MeasurableSet E_all :=
      MeasurableSet.biUnion (Finset.countable_toSet _) fun B _ => hEB_meas B
    have hEall_vol : volume E_all = ENNReal.ofReal V := by
      rw [measure_biUnion_finset (fun B₁ _ B₂ _ hne => hEB_disj B₁ B₂ hne) (fun B _ => hEB_meas B)]
      have hfin : ∀ B ∈ Bset, volume (E_B B) ≠ ⊤ := fun B _ => ne_of_lt (hEB_fin B)
      have hV_eq : V = ∑ B ∈ Bset, (volume (E_B B)).toReal := by
        calc V = ∑ B ∈ Bset, ∑ T ∈ F.filter (fun T => blk T = B), w T :=
              (Finset.sum_fiberwise_of_maps_to (fun T hT => Finset.mem_image_of_mem blk hT) w).symm
          _ = ∑ B ∈ Bset, (volume (E_B B)).toReal := Finset.sum_congr rfl fun B _ => hEB_sum B
      rw [hV_eq, ENNReal.ofReal_sum_of_nonneg (fun B _ => ENNReal.toReal_nonneg)]
      exact Finset.sum_congr rfl fun B hB => (ENNReal.ofReal_toReal (hfin B hB)).symm
    have hband_bound : ∀ a ∈ bands,
        (∫⁻ x, (Aa a x) ^ (n : ℝ) ∂volume) ^ (1 / (n : ℝ)) ≤
          ENNReal.ofReal (C_band * (2 : ℝ) ^ ((a : ℝ) * θ) * V ^ (1 / (n : ℝ))) := by
      intro a _
      -- First show `Ia := ∫⁻ x, (Aa a x)^n < ⊤` (since `Aa a` is bounded and supported on a finite union of cubes!)
      set Ia := ∫⁻ x, (Aa a x) ^ (n : ℝ) ∂volume
      have hIa_lt_top : Ia < ⊤ := by
        let M_bnd : ℝ≥0∞ := ∑ T ∈ F, ENNReal.ofReal (w T / T.T.L ^ d * (2 : ℝ) ^ a) * (3 : ℝ≥0∞) ^ d
        let U_supp : Set (Euc d) := ⋃ T ∈ F, concentricCube T.T.b T.T.L 3
        have hM_fin : M_bnd < ⊤ :=
          ENNReal.sum_lt_top.mpr fun T _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by finiteness)
        have hU_fin : volume U_supp < ⊤ := by
          calc volume U_supp ≤ ∑ T ∈ F, volume (concentricCube T.T.b T.T.L 3) :=
                measure_biUnion_finset_le F _
            _ < ⊤ := ENNReal.sum_lt_top.mpr fun T _ => by
                unfold concentricCube; rw [volume_axisCube _ (by positivity [T.T.hL])]; exact ENNReal.ofReal_lt_top
        have hle_ind : ∀ x, (Aa a x) ^ (n : ℝ) ≤ U_supp.indicator (fun _ => M_bnd ^ (n : ℝ)) x := by
          intro x
          by_cases hx : x ∈ U_supp
          · rw [Set.indicator_of_mem hx]
            apply ENNReal.rpow_le_rpow _ (by positivity)
            apply Finset.sum_le_sum; intro T _
            gcongr
            calc ∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a), (t.tripleImage T.T).indicator 1 x
                = ∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
                    (if x ∈ t.tripleImage T.T then (1 : ℝ≥0∞) else 0) :=
                  Finset.sum_congr rfl fun t _ => by by_cases h : x ∈ t.tripleImage T.T <;> simp [h]
              _ ≤ (3 : ℝ≥0∞) ^ d := tile_triple_band_overlap_le hd hp T.T a x
          · rw [Set.indicator_of_notMem hx]
            have hAa0 : Aa a x = 0 := by
              apply Finset.sum_eq_zero; intro T hT
              apply mul_eq_zero_of_right
              apply Finset.sum_eq_zero; intro t _
              rw [Set.indicator_of_notMem]
              intro hmem; exact hx (Set.mem_biUnion hT (tile_tripleImage_subset_enlarged t hd hp T.T hmem))
            rw [hAa0, ENNReal.zero_rpow_of_pos hn_pos]
        have hU_meas : MeasurableSet U_supp :=
          MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => (isOpen_axisCube _ _).measurableSet
        calc Ia ≤ ∫⁻ x, U_supp.indicator (fun _ => M_bnd ^ (n : ℝ)) x ∂volume := lintegral_mono hle_ind
          _ = M_bnd ^ (n : ℝ) * volume U_supp := by
              rw [lintegral_indicator hU_meas, setLIntegral_const]
          _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt hM_fin)) hU_fin
      by_cases hIa0 : Ia = 0
      · rw [hIa0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
      -- Define `g x := (Aa a x) ^ ((n : ℝ) - 1)`, so `Aa a x * g x = (Aa a x)^n` and `g^{n'} = (Aa a)^n`!
      set n' : ℝ := (n : ℝ) / ((n : ℝ) - 1)
      have hn3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hconj : Real.HolderConjugate (n : ℝ) n' := by
        rw [Real.holderConjugate_iff]
        refine ⟨by linarith, ?_⟩
        simp only [n']; field_simp; ring
      let g : Euc d → ℝ≥0∞ := fun x => (Aa a x) ^ ((n : ℝ) - 1)
      have hg_meas : Measurable g := (hAa_meas a).pow_const _
      have hgn'_eq : ∀ x, (g x) ^ n' = (Aa a x) ^ (n : ℝ) := fun x => by
        simp only [g, ← ENNReal.rpow_mul]
        congr 1; simp only [n']; field_simp [ne_of_gt hn1_pos]
      have hAag_eq : ∀ x, Aa a x * g x = (Aa a x) ^ (n : ℝ) := fun x => by
        simp only [g]
        conv_lhs => arg 1; rw [← ENNReal.rpow_one (Aa a x)]
        rw [← ENNReal.rpow_add_of_nonneg (x := Aa a x) 1 ((n : ℝ) - 1) (by positivity) (le_of_lt hn1_pos)]
        congr 1; ring
      -- Bound `Ia = ∫⁻ Aa a * g` via Hölder + cubeMaxOp + layer cake!
      have hIa_le : Ia ≤ ENNReal.ofReal (C_band * (2 : ℝ) ^ ((a : ℝ) * θ) * V ^ (1 / (n : ℝ))) *
          Ia ^ (1 / n') := by
        have h1 : Ia = ∑ T ∈ F, ENNReal.ofReal (w T / T.T.L ^ d * (2 : ℝ) ^ a) *
            ∫⁻ x, (∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
              (t.tripleImage T.T).indicator 1 x) * g x ∂volume := by
          have hm_T : ∀ T ∈ F, Measurable (fun x : Euc d =>
              ENNReal.ofReal (w T / T.T.L ^ d * (2 : ℝ) ^ a) *
                ((∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
                  (t.tripleImage T.T).indicator 1 x) * g x)) := fun T _ =>
            measurable_const.mul ((Finset.measurable_sum _ fun t _ =>
              measurable_const.indicator (isOpen_axisCube _ _).measurableSet).mul hg_meas)
          calc Ia = ∫⁻ x, Aa a x * g x ∂volume := lintegral_congr (fun x => (hAag_eq x).symm)
            _ = ∫⁻ x, ∑ T ∈ F, ENNReal.ofReal (w T / T.T.L ^ d * (2 : ℝ) ^ a) *
                  ((∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
                    (t.tripleImage T.T).indicator 1 x) * g x) ∂volume := by
                apply lintegral_congr; intro x; simp only [Aa, Finset.sum_mul, mul_assoc]
            _ = ∑ T ∈ F, ∫⁻ x, ENNReal.ofReal (w T / T.T.L ^ d * (2 : ℝ) ^ a) *
                  ((∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
                    (t.tripleImage T.T).indicator 1 x) * g x) ∂volume :=
                lintegral_finsetSum F hm_T
            _ = ∑ T ∈ F, ENNReal.ofReal (w T / T.T.L ^ d * (2 : ℝ) ^ a) *
                  ∫⁻ x, (∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
                    (t.tripleImage T.T).indicator 1 x) * g x ∂volume := by
                apply Finset.sum_congr rfl; intro T _
                exact lintegral_const_mul _ ((Finset.measurable_sum _ fun t _ =>
                  measurable_const.indicator (isOpen_axisCube _ _).measurableSet).mul hg_meas)
        -- Per-copy Hölder + maximal operator bound for `T ∈ F` and any `z ∈ E_B (blk T)`
        have hT_holder : ∀ T ∈ F, ∀ z ∈ E_B (blk T),
            ENNReal.ofReal (T.T.L ^ d)⁻¹ *
              ∫⁻ x, (∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
                (t.tripleImage T.T).indicator 1 x) * g x ∂volume ≤
              ENNReal.ofReal ((21 : ℝ) ^ d * (2 : ℝ) ^ (-((a : ℝ) * conjExp p / (n : ℝ)))) *
                (cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z) ^ (1 / n') := by
          intro T hT z hz
          let hT_fn : Euc d → ℝ≥0∞ := fun x =>
            ∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a), (t.tripleImage T.T).indicator 1 x
          have hhT_meas : Measurable hT_fn := Finset.measurable_sum _ fun t _ =>
            measurable_const.indicator (isOpen_axisCube _ _).measurableSet
          have hhT_le : ∀ x, hT_fn x ≤ (3 : ℝ≥0∞) ^ d := fun x => by
            calc hT_fn x = ∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
                  (if x ∈ t.tripleImage T.T then (1 : ℝ≥0∞) else 0) :=
                  Finset.sum_congr rfl fun t _ => by by_cases h : x ∈ t.tripleImage T.T <;> simp [h]
              _ ≤ (3 : ℝ≥0∞) ^ d := tile_triple_band_overlap_le hd hp T.T a x
          have hhT_supp : ∀ x, x ∉ concentricCube T.T.b T.T.L 3 → hT_fn x = 0 := fun x hx => by
            apply Finset.sum_eq_zero; intro t _
            rw [Set.indicator_of_notMem]
            exact fun hm => hx (tile_tripleImage_subset_enlarged t hd hp T.T hm)
          -- Pointwise `hT_fn x * g x ≤ (hT_fn x)^{1/n} * ((3^d)^{1/n'} * 1_{3 U_T}(x) * g x)`
          have hpw : ∀ x, hT_fn x * g x ≤
              (hT_fn x) ^ (1 / (n : ℝ)) *
                (((3 : ℝ≥0∞) ^ d) ^ (1 / n') * (concentricCube T.T.b T.T.L 3).indicator g x) := by
            intro x
            by_cases hx : x ∈ concentricCube T.T.b T.T.L 3
            · rw [Set.indicator_of_mem hx]
              have hsplit : hT_fn x = (hT_fn x) ^ (1 / (n : ℝ)) * (hT_fn x) ^ (1 / n') := by
                symm
                rw [← ENNReal.rpow_add_of_nonneg (x := hT_fn x) (1 / (n : ℝ)) (1 / n') (by positivity) (by have := hconj.symm.pos; positivity),
                    one_div, one_div, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
              conv_lhs => rw [hsplit]
              rw [mul_assoc]; gcongr
              exact hhT_le x
            · rw [hhT_supp x hx, zero_mul]; exact zero_le
          -- Apply Hölder!
          have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
            (f := fun x => (hT_fn x) ^ (1 / (n : ℝ)))
            (g := fun x => ((3 : ℝ≥0∞) ^ d) ^ (1 / n') * (concentricCube T.T.b T.T.L 3).indicator g x)
            (hhT_meas.pow_const (1 / (n : ℝ))).aemeasurable
            (measurable_const.mul (hg_meas.indicator (isOpen_axisCube _ _).measurableSet)).aemeasurable
          -- Simplify `(∫ (hT^{1/n})^n)^{1/n} = (∫ hT)^{1/n}`
          have hhT_int : ∫⁻ x, hT_fn x ∂volume ≤
              ENNReal.ofReal ((3 : ℝ) ^ d * T.T.L ^ d * (2 : ℝ) ^ (-((a : ℝ) * conjExp p))) := by
            have hmt : ∀ t : Tile d p T.m, Measurable (fun x : Euc d => (t.tripleImage T.T).indicator (1 : Euc d → ℝ≥0∞) x) :=
              fun t => measurable_const.indicator (isOpen_axisCube _ _).measurableSet
            change ∫⁻ x, ∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
                (t.tripleImage T.T).indicator (1 : Euc d → ℝ≥0∞) x ∂volume ≤ _
            rw [lintegral_finsetSum _ (fun t _ => hmt t)]
            have hdisj : Set.PairwiseDisjoint
                (Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a) : Set (Tile d p T.m))
                (fun t => t.toSet) := fun t₁ _ t₂ _ hne => tile_disjoint hd hp hne
            have hmeas_t : ∀ t : Tile d p T.m, MeasurableSet t.toSet := fun t => by
              rw [tile_toSet_eq_axisCube t hd hp]; exact (isOpen_axisCube _ _).measurableSet
            have hsum_t : ∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
                volume t.toSet ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((a : ℝ) * conjExp p))) := by
              by_cases ham : a ≤ T.m
              · calc ∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a), volume t.toSet
                    = volume (⋃ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a), t.toSet) :=
                      (measure_biUnion_finset hdisj (fun t _ => hmeas_t t)).symm
                  _ ≤ volume (bandSet d p T.m a) :=
                      measure_mono (Set.iUnion₂_subset fun t ht =>
                        (Finset.mem_filter.mp ht).2 ▸ tile_toSet_subset_bandSet t hd hp)
                  _ = ENNReal.ofReal (if a < T.m then bandPt p a - bandPt p (a + 1) else bandPt p T.m) :=
                      volume_bandSet hp ham
                  _ ≤ ENNReal.ofReal (bandPt p a) := by
                      apply ENNReal.ofReal_le_ofReal
                      split_ifs with hlt
                      · linarith [bandPt_pos p (a + 1)]
                      · have : a = T.m := by omega
                        rw [this]
                  _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((a : ℝ) * conjExp p))) :=
                      ENNReal.ofReal_le_ofReal (bandPt_le_rpow hp a)
              · have hemp : Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]; intro t _ hta; have := t.a.2; omega
                simp [hemp]
            calc ∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
                  ∫⁻ x, (t.tripleImage T.T).indicator 1 x ∂volume
                = ∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
                    ENNReal.ofReal ((3 : ℝ) ^ d * T.T.L ^ d) * volume t.toSet := by
                  apply Finset.sum_congr rfl; intro t _
                  have hmti : MeasurableSet (t.tripleImage T.T) := (isOpen_axisCube _ _).measurableSet
                  rw [lintegral_indicator_one hmti, tile_volume_tripleImage t hd hp T.T]
              _ = ENNReal.ofReal ((3 : ℝ) ^ d * T.T.L ^ d) *
                    ∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a), volume t.toSet :=
                  (Finset.mul_sum ..).symm
              _ ≤ ENNReal.ofReal ((3 : ℝ) ^ d * T.T.L ^ d) *
                    ENNReal.ofReal ((2 : ℝ) ^ (-((a : ℝ) * conjExp p))) := by gcongr
              _ = ENNReal.ofReal ((3 : ℝ) ^ d * T.T.L ^ d * (2 : ℝ) ^ (-((a : ℝ) * conjExp p))) :=
                  (ENNReal.ofReal_mul (by positivity [T.T.hL])).symm
          -- Enclosing cube `K_T = axisCube (B.D * B.j - 2 * T.L) (7 * T.L)` contains both `z` and `3 U_T`!
          set B := blk T
          have hInT : InBlock T B := hIn T hT
          have hD_pos : 0 < B.D := by unfold Block.D; positivity
          let cK : Euc d := fun i => B.D * (B.j i : ℝ) - 2 * T.T.L
          have hz_K : z ∈ axisCube cK (7 * T.T.L) := by
            intro i _; simp only [cK, Set.mem_Ioo]
            have hzi := hEB_box B hz i
            have hL1 := hInT.2.1
            constructor <;> nlinarith [T.T.hL]
          have h3U_K : concentricCube T.T.b T.T.L 3 ⊆ axisCube cK (7 * T.T.L) := by
            intro x hx i _
            have hxi := hx i (Set.mem_univ i)
            have hbi := hInT.2.2.2 i
            have hL1 := hInT.2.1
            simp only [cK, Set.mem_Ioo] at hxi ⊢
            constructor <;> nlinarith [T.T.hL]
          have hmax_K : ∫⁻ x in concentricCube T.T.b T.T.L 3, (Aa a x) ^ (n : ℝ) ∂volume ≤
              ENNReal.ofReal ((7 * T.T.L) ^ d) * cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z := by
            have hvolK : volume (axisCube cK (7 * T.T.L)) = ENNReal.ofReal ((7 * T.T.L) ^ d) :=
              volume_axisCube _ (by positivity [T.T.hL])
            have hle_max : lavg d (axisCube cK (7 * T.T.L)) (fun x => (Aa a x) ^ (n : ℝ)) ≤
                cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z :=
              le_iSup_of_le cK (le_iSup_of_le (7 * T.T.L) (le_iSup_of_le (by positivity [T.T.hL])
                (le_iSup_of_le hz_K le_rfl)))
            calc ∫⁻ x in concentricCube T.T.b T.T.L 3, (Aa a x) ^ (n : ℝ) ∂volume
                ≤ ∫⁻ x in axisCube cK (7 * T.T.L), (Aa a x) ^ (n : ℝ) ∂volume := lintegral_mono_set h3U_K
              _ = ENNReal.ofReal ((7 * T.T.L) ^ d) *
                    lavg d (axisCube cK (7 * T.T.L)) (fun x => (Aa a x) ^ (n : ℝ)) := by
                  unfold lavg; rw [hvolK, ENNReal.mul_div_cancel]
                  · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity [T.T.hL]
                  · exact ENNReal.ofReal_ne_top
              _ ≤ ENNReal.ofReal ((7 * T.T.L) ^ d) * cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z := by
                  gcongr
          -- Combine everything!
          have hterm1 : (∫⁻ x, ((hT_fn x) ^ (1 / (n : ℝ))) ^ (n : ℝ) ∂volume) ^ (1 / (n : ℝ)) ≤
              ENNReal.ofReal (((3 : ℝ) ^ d * T.T.L ^ d * (2 : ℝ) ^ (-((a : ℝ) * conjExp p))) ^ (1 / (n : ℝ))) := by
            have hrew : ∀ x, ((hT_fn x) ^ (1 / (n : ℝ))) ^ (n : ℝ) = hT_fn x := fun x => by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hn_pos), ENNReal.rpow_one]
            simp_rw [hrew]
            rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity [T.T.hL]) (by positivity)]
            exact ENNReal.rpow_le_rpow hhT_int (by positivity)
          have hterm2 : (∫⁻ x, (((3 : ℝ≥0∞) ^ d) ^ (1 / n') *
                (concentricCube T.T.b T.T.L 3).indicator g x) ^ n' ∂volume) ^ (1 / n') ≤
              ENNReal.ofReal (((3 : ℝ) ^ d * (7 * T.T.L) ^ d) ^ (1 / n')) *
                (cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z) ^ (1 / n') := by
            have hrew : ∀ x, (((3 : ℝ≥0∞) ^ d) ^ (1 / n') *
                (concentricCube T.T.b T.T.L 3).indicator g x) ^ n' =
                ((3 : ℝ≥0∞) ^ d) * (concentricCube T.T.b T.T.L 3).indicator (fun y => (Aa a y) ^ (n : ℝ)) x := by
              intro x
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ n'),
                  ← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hconj.symm.pos), ENNReal.rpow_one]
              congr 1
              by_cases hx : x ∈ concentricCube T.T.b T.T.L 3
              · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hgn'_eq x]
              · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
                    ENNReal.zero_rpow_of_pos hconj.symm.pos]
            simp_rw [hrew]
            have hmc : MeasurableSet (concentricCube T.T.b T.T.L 3) := (isOpen_axisCube _ _).measurableSet
            have hmi : Measurable (fun x : Euc d =>
                (concentricCube T.T.b T.T.L 3).indicator (fun y => (Aa a y) ^ (n : ℝ)) x) :=
              ((hAa_meas a).pow_const _).indicator hmc
            rw [lintegral_const_mul _ hmi, lintegral_indicator hmc]
            have h3d : (3 : ℝ≥0∞) ^ d = ENNReal.ofReal ((3 : ℝ) ^ d) := by
              rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
            rw [h3d]
            calc (ENNReal.ofReal ((3 : ℝ) ^ d) *
                    ∫⁻ x in concentricCube T.T.b T.T.L 3, (Aa a x) ^ (n : ℝ) ∂volume) ^ (1 / n')
                ≤ (ENNReal.ofReal ((3 : ℝ) ^ d) *
                    (ENNReal.ofReal ((7 * T.T.L) ^ d) *
                      cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z)) ^ (1 / n') := by gcongr
              _ = (ENNReal.ofReal ((3 : ℝ) ^ d * (7 * T.T.L) ^ d) *
                    cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z) ^ (1 / n') := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity [T.T.hL])]
              _ = ENNReal.ofReal (((3 : ℝ) ^ d * (7 * T.T.L) ^ d) ^ (1 / n')) *
                    (cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z) ^ (1 / n') := by
                  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                      ENNReal.ofReal_rpow_of_nonneg (by positivity [T.T.hL]) (by positivity)]
          calc ENNReal.ofReal (T.T.L ^ d)⁻¹ * ∫⁻ x, hT_fn x * g x ∂volume
              ≤ ENNReal.ofReal (T.T.L ^ d)⁻¹ *
                  ((∫⁻ x, ((hT_fn x) ^ (1 / (n : ℝ))) ^ (n : ℝ) ∂volume) ^ (1 / (n : ℝ)) *
                   (∫⁻ x, (((3 : ℝ≥0∞) ^ d) ^ (1 / n') *
                     (concentricCube T.T.b T.T.L 3).indicator g x) ^ n' ∂volume) ^ (1 / n')) := by
                gcongr; exact (lintegral_mono hpw).trans hhol
            _ ≤ ENNReal.ofReal (T.T.L ^ d)⁻¹ *
                  (ENNReal.ofReal (((3 : ℝ) ^ d * T.T.L ^ d * (2 : ℝ) ^ (-((a : ℝ) * conjExp p))) ^ (1 / (n : ℝ))) *
                   (ENNReal.ofReal (((3 : ℝ) ^ d * (7 * T.T.L) ^ d) ^ (1 / n')) *
                     (cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z) ^ (1 / n'))) := by
                gcongr
            _ ≤ ENNReal.ofReal ((21 : ℝ) ^ d * (2 : ℝ) ^ (-((a : ℝ) * conjExp p / (n : ℝ)))) *
                  (cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z) ^ (1 / n') := by
                rw [← mul_assoc, ← mul_assoc]
                gcongr
                rw [← ENNReal.ofReal_mul (by positivity [T.T.hL]),
                    ← ENNReal.ofReal_mul (by positivity [T.T.hL])]
                apply ENNReal.ofReal_le_ofReal
                have hLpos : 0 < T.T.L ^ d := pow_pos T.T.hL d
                have h1_r : ((3 : ℝ) ^ d * T.T.L ^ d * (2 : ℝ) ^ (-((a : ℝ) * conjExp p))) ^ (1 / (n : ℝ)) =
                    ((3 : ℝ) ^ d) ^ (1 / (n : ℝ)) * (T.T.L ^ d) ^ (1 / (n : ℝ)) *
                      (2 : ℝ) ^ (-((a : ℝ) * conjExp p / (n : ℝ))) := by
                  rw [Real.mul_rpow (by positivity) (by positivity),
                      Real.mul_rpow (by positivity) (le_of_lt hLpos),
                      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                  congr 2; ring
                have h2_r : ((3 : ℝ) ^ d * (7 * T.T.L) ^ d) ^ (1 / n') =
                    ((3 : ℝ) ^ d) ^ (1 / n') * ((7 : ℝ) ^ d) ^ (1 / n') * (T.T.L ^ d) ^ (1 / n') := by
                  rw [mul_pow, ← mul_assoc, Real.mul_rpow (by positivity) (le_of_lt hLpos),
                      Real.mul_rpow (by positivity) (by positivity)]
                have h3_comb : ((3 : ℝ) ^ d) ^ (1 / (n : ℝ)) * ((3 : ℝ) ^ d) ^ (1 / n') = (3 : ℝ) ^ d := by
                  rw [← Real.rpow_add (by positivity), one_div, one_div, hconj.inv_add_inv_eq_one, Real.rpow_one]
                have hL_comb : (T.T.L ^ d) ^ (1 / (n : ℝ)) * (T.T.L ^ d) ^ (1 / n') = T.T.L ^ d := by
                  rw [← Real.rpow_add hLpos, one_div, one_div, hconj.inv_add_inv_eq_one, Real.rpow_one]
                have h7_le : ((7 : ℝ) ^ d) ^ (1 / n') ≤ (7 : ℝ) ^ d := by
                  have h1 : (1 : ℝ) ≤ (7 : ℝ) ^ d := one_le_pow₀ (by norm_num)
                  have hle1 : 1 / n' ≤ 1 := by
                    have hn'_gt1 : (1 : ℝ) < n' := (one_lt_div hn1_pos).mpr (by linarith)
                    exact le_of_lt ((div_lt_one hconj.symm.pos).mpr hn'_gt1)
                  calc ((7 : ℝ) ^ d) ^ (1 / n') ≤ ((7 : ℝ) ^ d) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hle1
                    _ = (7 : ℝ) ^ d := Real.rpow_one _
                rw [h1_r, h2_r]
                calc (T.T.L ^ d)⁻¹ *
                      (((3 : ℝ) ^ d) ^ (1 / (n : ℝ)) * (T.T.L ^ d) ^ (1 / (n : ℝ)) *
                        (2 : ℝ) ^ (-((a : ℝ) * conjExp p / (n : ℝ)))) *
                      (((3 : ℝ) ^ d) ^ (1 / n') * ((7 : ℝ) ^ d) ^ (1 / n') * (T.T.L ^ d) ^ (1 / n'))
                    = ((T.T.L ^ d)⁻¹ * ((T.T.L ^ d) ^ (1 / (n : ℝ)) * (T.T.L ^ d) ^ (1 / n'))) *
                        (((3 : ℝ) ^ d) ^ (1 / (n : ℝ)) * ((3 : ℝ) ^ d) ^ (1 / n')) *
                        ((7 : ℝ) ^ d) ^ (1 / n') * (2 : ℝ) ^ (-((a : ℝ) * conjExp p / (n : ℝ))) := by ring
                  _ = (3 : ℝ) ^ d * ((7 : ℝ) ^ d) ^ (1 / n') * (2 : ℝ) ^ (-((a : ℝ) * conjExp p / (n : ℝ))) := by
                      rw [hL_comb, inv_mul_cancel₀ (ne_of_gt hLpos), one_mul, h3_comb]
                  _ ≤ (3 : ℝ) ^ d * (7 : ℝ) ^ d * (2 : ℝ) ^ (-((a : ℝ) * conjExp p / (n : ℝ))) := by gcongr
                  _ = (21 : ℝ) ^ d * (2 : ℝ) ^ (-((a : ℝ) * conjExp p / (n : ℝ))) := by
                      rw [← mul_pow]; norm_num
        -- Sum `hT_holder` over `T ∈ F` grouped by block `B ∈ Bset`, integrating over `z ∈ E_B B`!
        have hblock_sum : ∀ B ∈ Bset,
            ∑ T ∈ F.filter (fun T => blk T = B),
              ENNReal.ofReal (w T / T.T.L ^ d * (2 : ℝ) ^ a) *
                ∫⁻ x, (∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
                  (t.tripleImage T.T).indicator 1 x) * g x ∂volume ≤
              ENNReal.ofReal ((21 : ℝ) ^ d * (2 : ℝ) ^ ((a : ℝ) * θ)) *
                ∫⁻ z in E_B B, (cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z) ^ (1 / n') ∂volume := by
          intro B _
          have h2θ_eq : (2 : ℝ) ^ a * (2 : ℝ) ^ (-((a : ℝ) * conjExp p / (n : ℝ))) = (2 : ℝ) ^ ((a : ℝ) * θ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; simp only [θ]; ring
          -- Constant upper bound per block: for every `z ∈ E_B B`, the sum over `T in B` is bounded!
          have hper_T : ∀ T ∈ F.filter (fun T => blk T = B),
              (ENNReal.ofReal (w T / T.T.L ^ d * (2 : ℝ) ^ a) *
                ∫⁻ x, (∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
                  (t.tripleImage T.T).indicator 1 x) * g x ∂volume) * volume (E_B B) ≤
              ENNReal.ofReal (w T) *
                (ENNReal.ofReal ((21 : ℝ) ^ d * (2 : ℝ) ^ ((a : ℝ) * θ)) *
                  ∫⁻ z in E_B B, (cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z) ^ (1 / n') ∂volume) := by
            intro T hTF
            have hT : T ∈ F := (Finset.mem_filter.mp hTF).1
            have hTB : blk T = B := (Finset.mem_filter.mp hTF).2
            have hm1 : Measurable (fun z : Euc d =>
                (cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z) ^ (1 / n')) :=
              (measurable_cubeMaxOp d _).pow_const _
            have hm2 : Measurable (fun z : Euc d =>
                ENNReal.ofReal ((21 : ℝ) ^ d * (2 : ℝ) ^ ((a : ℝ) * θ)) *
                  (cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z) ^ (1 / n')) :=
              measurable_const.mul hm1
            rw [← setLIntegral_const (μ := volume) (s := E_B B),
                ← lintegral_const_mul _ hm1, ← lintegral_const_mul _ hm2]
            apply setLIntegral_mono' (hEB_meas B)
            intro z hz
            have hT' := hT_holder T hT z (hTB.symm ▸ hz)
            have hrew : ENNReal.ofReal (w T / T.T.L ^ d * (2 : ℝ) ^ a) =
                ENNReal.ofReal (w T) * ENNReal.ofReal ((2 : ℝ) ^ a) * ENNReal.ofReal (T.T.L ^ d)⁻¹ := by
              rw [← ENNReal.ofReal_mul (hw T hT), ← ENNReal.ofReal_mul (by have := hw T hT; positivity)]
              congr 1; ring
            rw [hrew, mul_assoc, mul_assoc]
            calc ENNReal.ofReal (w T) * (ENNReal.ofReal ((2 : ℝ) ^ a) *
                  (ENNReal.ofReal (T.T.L ^ d)⁻¹ * ∫⁻ x, _))
                ≤ ENNReal.ofReal (w T) * (ENNReal.ofReal ((2 : ℝ) ^ a) *
                    (ENNReal.ofReal ((21 : ℝ) ^ d * (2 : ℝ) ^ (-((a : ℝ) * conjExp p / (n : ℝ)))) *
                      (cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z) ^ (1 / n'))) := by gcongr
              _ = ENNReal.ofReal (w T) * (ENNReal.ofReal ((21 : ℝ) ^ d * (2 : ℝ) ^ ((a : ℝ) * θ)) *
                    (cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z) ^ (1 / n')) := by
                  rw [← mul_assoc (ENNReal.ofReal ((2 : ℝ) ^ a)),
                      ← ENNReal.ofReal_mul (by positivity)]
                  congr 3; rw [← h2θ_eq]; ring
          by_cases hEB0 : volume (E_B B) = 0
          · have hsum0 : ∑ T ∈ F.filter (fun T => blk T = B), w T = 0 := by
              rw [hEB_sum B, hEB0]; simp
            have hwT0 : ∀ T ∈ F.filter (fun T => blk T = B), w T = 0 := fun T hT =>
              (Finset.sum_eq_zero_iff_of_nonneg (fun T hT => hw T (Finset.mem_filter.mp hT).1)).mp hsum0 T hT
            have hLHS0 : ∑ T ∈ F.filter (fun T => blk T = B),
                ENNReal.ofReal (w T / T.T.L ^ d * (2 : ℝ) ^ a) *
                  ∫⁻ x, (∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
                    (t.tripleImage T.T).indicator 1 x) * g x ∂volume = 0 := by
              apply Finset.sum_eq_zero; intro T hT; simp [hwT0 T hT]
            rw [hLHS0]; exact zero_le
          · have hEB_eq : ∑ T ∈ F.filter (fun T => blk T = B), ENNReal.ofReal (w T) = volume (E_B B) := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun T hT => hw T (Finset.mem_filter.mp hT).1),
                  hEB_sum B, ENNReal.ofReal_toReal (ne_of_lt (hEB_fin B))]
            have hmul_le : (∑ T ∈ F.filter (fun T => blk T = B),
                ENNReal.ofReal (w T / T.T.L ^ d * (2 : ℝ) ^ a) *
                  ∫⁻ x, (∑ t ∈ Finset.univ.filter (fun t : Tile d p T.m => t.a.1 = a),
                    (t.tripleImage T.T).indicator 1 x) * g x ∂volume) * volume (E_B B) ≤
                volume (E_B B) * (ENNReal.ofReal ((21 : ℝ) ^ d * (2 : ℝ) ^ ((a : ℝ) * θ)) *
                  ∫⁻ z in E_B B, (cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z) ^ (1 / n') ∂volume) := by
              conv_rhs => rw [← hEB_eq]
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_le_sum hper_T
            rw [mul_comm (volume (E_B B))] at hmul_le
            exact (ENNReal.mul_le_mul_iff_left hEB0 (ne_of_lt (hEB_fin B))).mp hmul_le
        conv_lhs => rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := blk) (t := Bset)
          (fun T hT => Finset.mem_image_of_mem blk hT)]
        have h1n'_eq : 1 / n' = ((n : ℝ) - 1) / (n : ℝ) := by simp only [n']; field_simp
        calc ∑ B ∈ Bset, ∑ T ∈ F.filter (fun T => blk T = B), _
            ≤ ∑ B ∈ Bset, ENNReal.ofReal ((21 : ℝ) ^ d * (2 : ℝ) ^ ((a : ℝ) * θ)) *
                ∫⁻ z in E_B B, (cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z) ^ (1 / n') ∂volume :=
              Finset.sum_le_sum hblock_sum
          _ = ENNReal.ofReal ((21 : ℝ) ^ d * (2 : ℝ) ^ ((a : ℝ) * θ)) *
                ∫⁻ z in E_all, (cubeMaxOp d (fun x => (Aa a x) ^ (n : ℝ)) z) ^ (1 / n') ∂volume := by
              rw [← Finset.mul_sum,
                  lintegral_biUnion_finset (fun B₁ _ B₂ _ hne => hEB_disj B₁ B₂ hne)
                    (fun B _ => hEB_meas B)]
          _ ≤ ENNReal.ofReal ((21 : ℝ) ^ d * (2 : ℝ) ^ ((a : ℝ) * θ)) *
                (ENNReal.ofReal C_lc * (volume E_all) ^ (1 / (n : ℝ)) * Ia ^ (1 / n')) := by
              gcongr
              rw [h1n'_eq]
              exact hlc E_all hEall_meas (by rw [hEall_vol]; exact ENNReal.ofReal_lt_top)
                (fun x => (Aa a x) ^ (n : ℝ)) ((hAa_meas a).pow_const _) hIa_lt_top
          _ = ENNReal.ofReal (C_band * (2 : ℝ) ^ ((a : ℝ) * θ) * V ^ (1 / (n : ℝ))) * Ia ^ (1 / n') := by
              rw [hEall_vol, ENNReal.ofReal_rpow_of_pos hV_pos, ← mul_assoc, ← mul_assoc,
                  ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 2; simp only [C_band]; ring
      -- Cancel `Ia ^ (1 / n')` using `Ia = Ia ^ (1/n) * Ia ^ (1/n')`!
      have hIa_split : Ia = Ia ^ (1 / (n : ℝ)) * Ia ^ (1 / n') := by
        symm
        rw [← ENNReal.rpow_add_of_nonneg (x := Ia) (1 / (n : ℝ)) (1 / n') (by positivity) (by have := hconj.symm.pos; positivity),
            one_div, one_div, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
      have hIa_rpow_ne0 : Ia ^ (1 / n') ≠ 0 := by
        intro h
        rw [ENNReal.rpow_eq_zero_iff] at h
        rcases h with ⟨h0, _⟩ | ⟨htop, _⟩
        · exact hIa0 h0
        · exact (ne_of_lt hIa_lt_top) htop
      have hIa_rpow_ne_top : Ia ^ (1 / n') ≠ ⊤ :=
        ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by have := hconj.symm.pos; positivity) (ne_of_lt hIa_lt_top))
      conv_lhs at hIa_le => rw [hIa_split]
      exact (ENNReal.mul_le_mul_iff_left hIa_rpow_ne0 hIa_rpow_ne_top).mp hIa_le
    -- Apply Minkowski over `bands` and bound the geometric series `∑_{2^a ≤ H} (2^θ)^a`!
    have hn3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hMink : (∫⁻ x, ENNReal.ofReal (profileA p F w H x) ^ (n : ℝ) ∂volume) ^ (1 / (n : ℝ)) ≤
        ∑ a ∈ bands, (∫⁻ x, (Aa a x) ^ (n : ℝ) ∂volume) ^ (1 / (n : ℝ)) := by
      simp_rw [hA_decomp]
      exact lintegral_Lp_finset_sum_le (by linarith) bands Aa (fun a _ => (hAa_meas a).aemeasurable)
    -- Geometric series bound: `∑ a ∈ bands, (2^θ)^a ≤ H^θ / (1 - 2^{-θ})`
    have hgeom : ∑ a ∈ bands, (2 : ℝ) ^ ((a : ℝ) * θ) ≤ H ^ θ / (1 - (2 : ℝ) ^ (-θ)) := by
      by_cases hemp : bands = ∅
      · rw [hemp, Finset.sum_empty]; positivity
      have hne : bands.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      set a_max := bands.max' hne
      have hamax_mem : a_max ∈ bands := Finset.max'_mem bands hne
      have h2amax_le : (2 : ℝ) ^ a_max ≤ H := (Finset.mem_filter.mp hamax_mem).2
      have hsub_range : bands ⊆ Finset.range (a_max + 1) := fun a ha =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' bands a ha))
      set q_r : ℝ := (2 : ℝ) ^ θ
      have hq_gt1 : 1 < q_r := h2θ_gt1
      have hsum_range : ∑ a ∈ Finset.range (a_max + 1), q_r ^ a = (q_r ^ (a_max + 1) - 1) / (q_r - 1) :=
        geom_sum_eq (ne_of_gt hq_gt1) (a_max + 1)
      have h2eq : ∀ a : ℕ, (2 : ℝ) ^ ((a : ℝ) * θ) = q_r ^ a := fun a => by
        simp only [q_r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
      calc ∑ a ∈ bands, (2 : ℝ) ^ ((a : ℝ) * θ)
          ≤ ∑ a ∈ Finset.range (a_max + 1), (2 : ℝ) ^ ((a : ℝ) * θ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ => by positivity
        _ = (q_r ^ (a_max + 1) - 1) / (q_r - 1) := by simp_rw [h2eq]; exact hsum_range
        _ ≤ q_r ^ (a_max + 1) / (q_r - 1) := by gcongr; linarith
        _ = q_r ^ a_max / (1 - (2 : ℝ) ^ (-θ)) := by
            have hq_pos : 0 < q_r := lt_trans zero_lt_one hq_gt1
            have hinv : (2 : ℝ) ^ (-θ) = q_r⁻¹ := Real.rpow_neg (by norm_num) θ
            rw [hinv, pow_succ]
            field_simp [ne_of_gt hq_pos, ne_of_gt (sub_pos.mpr hq_gt1)]
        _ ≤ H ^ θ / (1 - (2 : ℝ) ^ (-θ)) := by
            gcongr
            have hrew : q_r ^ a_max = ((2 : ℝ) ^ a_max) ^ θ := by
              simp only [q_r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
            rw [hrew]
            exact Real.rpow_le_rpow (by positivity) h2amax_le (le_of_lt hθ_pos)
    have hnorm_le : (∫⁻ x, ENNReal.ofReal (profileA p F w H x) ^ (n : ℝ) ∂volume) ^ (1 / (n : ℝ)) ≤
        ENNReal.ofReal (C_band / (1 - (2 : ℝ) ^ (-θ)) * V ^ (1 / (n : ℝ)) * H ^ θ) := by
      calc (∫⁻ x, ENNReal.ofReal (profileA p F w H x) ^ (n : ℝ) ∂volume) ^ (1 / (n : ℝ))
          ≤ ∑ a ∈ bands, ENNReal.ofReal (C_band * (2 : ℝ) ^ ((a : ℝ) * θ) * V ^ (1 / (n : ℝ))) :=
            hMink.trans (Finset.sum_le_sum hband_bound)
        _ = ENNReal.ofReal (∑ a ∈ bands, C_band * (2 : ℝ) ^ ((a : ℝ) * θ) * V ^ (1 / (n : ℝ))) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
        _ ≤ ENNReal.ofReal (C_band / (1 - (2 : ℝ) ^ (-θ)) * V ^ (1 / (n : ℝ)) * H ^ θ) := by
            apply ENNReal.ofReal_le_ofReal
            have hfac : ∑ a ∈ bands, C_band * (2 : ℝ) ^ ((a : ℝ) * θ) * V ^ (1 / (n : ℝ)) =
                C_band * V ^ (1 / (n : ℝ)) * ∑ a ∈ bands, (2 : ℝ) ^ ((a : ℝ) * θ) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
            rw [hfac]
            calc C_band * V ^ (1 / (n : ℝ)) * ∑ a ∈ bands, (2 : ℝ) ^ ((a : ℝ) * θ)
                ≤ C_band * V ^ (1 / (n : ℝ)) * (H ^ θ / (1 - (2 : ℝ) ^ (-θ))) := by gcongr
              _ = C_band / (1 - (2 : ℝ) ^ (-θ)) * V ^ (1 / (n : ℝ)) * H ^ θ := by ring
    -- Raise both sides to the `n`-th power!
    have hpow_n := ENNReal.rpow_le_rpow hnorm_le (by positivity : (0 : ℝ) ≤ (n : ℝ))
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hn_pos), ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hpow_n
    have hcast_n : ∀ x, ENNReal.ofReal (profileA p F w H x) ^ n =
        ENNReal.ofReal (profileA p F w H x) ^ (n : ℝ) := fun x => (ENNReal.rpow_natCast _ n).symm
    simp_rw [hcast_n]
    refine hpow_n.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
    rw [Real.rpow_natCast, mul_pow, mul_pow, ← Real.rpow_natCast (V ^ _), ← Real.rpow_natCast (H ^ _),
        ← Real.rpow_mul (le_of_lt hV_pos), ← Real.rpow_mul (by linarith),
        one_div_mul_cancel (ne_of_gt hn_pos), Real.rpow_one]
    congr 2; simp only [θ]; field_simp [ne_of_gt hn_pos]

namespace Moments

open LocalWeights

/-! ### 4. Lemma 7.4: Directed-Forest Product Reduction Bound -/

/-- Corner `c` of an open cube `axisCube c s` (`s > 0`) is uniquely determined by the set. -/
lemma axisCube_corner_eq {d : ℕ} {c₁ c₂ : Euc d} {s : ℝ} (hs : 0 < s)
    (h : axisCube c₁ s = axisCube c₂ s) : c₁ = c₂ := by
  ext i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let y : Euc d := fun j => if j = i then min (c₂ i) (c₁ i + s) / 2 + c₁ i / 2 else c₁ j + s / 2
    have hy1 : y ∈ axisCube c₁ s := by
      intro j _; simp only [y, Set.mem_Ioo]
      split_ifs with hj
      · subst hj; constructor <;> linarith [min_le_left (c₂ j) (c₁ j + s), min_le_right (c₂ j) (c₁ j + s),
          lt_min hlt (by linarith : c₁ j < c₁ j + s)]
      · constructor <;> linarith
    have hy2 : y ∈ axisCube c₂ s := h ▸ hy1
    have hyi := hy2 i (Set.mem_univ i)
    simp only [y, ↓reduceIte, Set.mem_Ioo] at hyi
    linarith [min_le_left (c₂ i) (c₁ i + s)]
  · let y : Euc d := fun j => if j = i then min (c₁ i) (c₂ i + s) / 2 + c₂ i / 2 else c₂ j + s / 2
    have hy2 : y ∈ axisCube c₂ s := by
      intro j _; simp only [y, Set.mem_Ioo]
      split_ifs with hj
      · subst hj; constructor <;> linarith [min_le_left (c₁ j) (c₂ j + s), min_le_right (c₁ j) (c₂ j + s),
          lt_min hgt (by linarith : c₂ j < c₂ j + s)]
      · constructor <;> linarith
    have hy1 : y ∈ axisCube c₁ s := h.symm ▸ hy2
    have hyi := hy1 i (Set.mem_univ i)
    simp only [y, ↓reduceIte, Set.mem_Ioo] at hyi
    linarith [min_le_left (c₁ i) (c₂ i + s)]

/-- Canonical lower corner of a transformed tile `t.image T`. -/
def tile_imageCorner {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ} (t : Tile d p m) (T : Homothety d) : Euc d :=
  if d = 1 then
    fun _ => T.b 0 + T.L * (if t.a.1 < m then bandPt p (t.a.1 + 1) else 0)
  else
    fun j => T.b j + T.L * ((if j.1 = 0 then (t.ix.1 : ℝ) else (t.iy.1 : ℝ)) * tileSide d p m t.a.1)

lemma tile_image_eq_imageCorner {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ}
    (t : Tile d p m) (hd : d = 1 ∨ d = 2) (hp : 1 < p) (T : Homothety d) :
    t.image T = axisCube (tile_imageCorner t T) (t.scaledSide T) := by
  exact tile_image_eq_axisCube t hd hp T

lemma tile_tripleImage_eq_concentric {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ}
    (t : Tile d p m) (T : Homothety d) :
    t.tripleImage T = concentricCube (tile_imageCorner t T) (t.scaledSide T) 3 := rfl

lemma tile_image_subset_tripleImage {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ}
    (t : Tile d p m) (hd : d = 1 ∨ d = 2) (hp : 1 < p) (T : Homothety d) :
    t.image T ⊆ t.tripleImage T := by
  rw [tile_image_eq_imageCorner t hd hp T, tile_tripleImage_eq_concentric t]
  intro x hx i _
  have hxi := hx i (Set.mem_univ i)
  have hs : 0 < t.scaledSide T := mul_pos T.hL (tileSide_pos hp m t.a.1)
  simp only [Set.mem_Ioo] at hxi ⊢
  constructor <;> linarith

lemma tile_image_subset_tripleImage_of_meet {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m₀ m : ℕ} {T₀ T : Homothety d}
    {P₀ : Tile d p m₀} {P : Tile d p m}
    (hle : P₀.scaledSide T₀ ≤ P.scaledSide T)
    (hvol : 0 < volume (P.image T ∩ P₀.image T₀)) :
    P₀.image T₀ ⊆ P.tripleImage T := by
  have hne : (P.image T ∩ P₀.image T₀).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hvol
    exact lt_irrefl 0 hvol
  obtain ⟨y, hyP, hy0⟩ := hne
  rw [tile_image_eq_imageCorner P hd hp T] at hyP
  rw [tile_image_eq_imageCorner P₀ hd hp T₀] at hy0 ⊢
  rw [tile_tripleImage_eq_concentric P]
  intro x hx i _
  have hxi := hx i (Set.mem_univ i)
  have hy0i := hy0 i (Set.mem_univ i)
  have hyPi := hyP i (Set.mem_univ i)
  simp only [Set.mem_Ioo] at hxi hy0i hyPi ⊢
  constructor <;> linarith

lemma tile_image_disjoint {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ} (hp : 1 < p)
    {m : ℕ} (T : Homothety d) {t₁ t₂ : Tile d p m} (hne : t₁ ≠ t₂) :
    Disjoint (t₁.image T) (t₂.image T) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rcases hx1 with ⟨u₁, hu₁, rfl⟩
  rcases hx2 with ⟨u₂, hu₂, heq⟩
  have hinv : u₁ = u₂ := by
    have h1 := homothety_inv_apply T u₁
    have h2 := homothety_inv_apply T u₂
    rw [heq] at h2
    exact h1.symm.trans h2
  subst hinv
  exact Set.disjoint_left.mp (tile_disjoint hd hp hne) hu₁ hu₂

/-- For any fixed copy `S` and reference tile `(T₀, P₀)`, at most `4^d` tiles `P` of `S` satisfy
`P₀.scaledSide T₀ ≤ P.scaledSide S` and `0 < volume (P.image S ∩ P₀.image T₀)`.
In fact at most `3^d ≤ 4^d`, via the 3-point grid `{c₀_j, c₀_j + l/2, c₀_j + l}^d`. -/
lemma card_eligible_tiles_le {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ} (hp : 1 < p)
    (T₀ S : IndexedCopy d) (P₀ : Tile d p T₀.m) :
    (Finset.univ.filter (fun P : Tile d p S.m =>
      P₀.scaledSide T₀.T ≤ P.scaledSide S.T ∧
      0 < volume (P.image S.T ∩ P₀.image T₀.T))).card ≤ 4 ^ d := by
  set c₀ := tile_imageCorner P₀ T₀.T
  set l := P₀.scaledSide T₀.T
  have hl_pos : 0 < l := mul_pos T₀.T.hL (tileSide_pos hp T₀.m P₀.a.1)
  let gridPt : (Fin d → Fin 3) → Euc d := fun k j => c₀ j + ((k j).1 : ℝ) * (l / 2)
  have hhit : ∀ P : Tile d p S.m,
      P₀.scaledSide T₀.T ≤ P.scaledSide S.T ∧ 0 < volume (P.image S.T ∩ P₀.image T₀.T) →
      ∃ k : Fin d → Fin 3, gridPt k ∈ P.image S.T := by
    intro P ⟨hle, hvol⟩
    have hne : (P.image S.T ∩ P₀.image T₀.T).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, measure_empty] at hvol
      exact lt_irrefl 0 hvol
    obtain ⟨y, hyP, hy0⟩ := hne
    rw [tile_image_eq_imageCorner P hd hp S.T] at hyP ⊢
    rw [tile_image_eq_imageCorner P₀ hd hp T₀.T] at hy0
    have hcoord : ∀ j : Fin d, ∃ k : Fin 3,
        c₀ j + (k.1 : ℝ) * (l / 2) ∈ Set.Ioo (tile_imageCorner P S.T j) (tile_imageCorner P S.T j + P.scaledSide S.T) := by
      intro j
      have hyPj := hyP j (Set.mem_univ j)
      have hy0j := hy0 j (Set.mem_univ j)
      simp only [Set.mem_Ioo] at hyPj hy0j ⊢
      by_cases h1 : tile_imageCorner P S.T j < c₀ j
      · refine ⟨0, ?_, ?_⟩ <;> simp <;> linarith
      · push Not at h1
        by_cases h2 : tile_imageCorner P S.T j < c₀ j + l / 2
        · refine ⟨1, ?_, ?_⟩ <;> simp <;> linarith
        · push Not at h2
          refine ⟨2, ?_, ?_⟩ <;> simp <;> linarith
    refine ⟨fun j => (hcoord j).choose, fun j _ => (hcoord j).choose_spec⟩
  let eligSet := Finset.univ.filter (fun P : Tile d p S.m =>
    P₀.scaledSide T₀.T ≤ P.scaledSide S.T ∧ 0 < volume (P.image S.T ∩ P₀.image T₀.T))
  let f : Tile d p S.m → (Fin d → Fin 3) := fun P =>
    if h : P₀.scaledSide T₀.T ≤ P.scaledSide S.T ∧ 0 < volume (P.image S.T ∩ P₀.image T₀.T)
    then (hhit P h).choose else fun _ => 0
  have hf_inj : Set.InjOn f (eligSet : Set (Tile d p S.m)) := by
    intro P₁ hP₁ P₂ hP₂ heq
    by_contra hne
    have h1 := (Finset.mem_filter.mp hP₁).2
    have h2 := (Finset.mem_filter.mp hP₂).2
    have hm1 : gridPt (f P₁) ∈ P₁.image S.T := by
      simp only [f, h1]; exact (hhit P₁ h1).choose_spec
    have hm2 : gridPt (f P₂) ∈ P₂.image S.T := by
      simp only [f, h2]; exact (hhit P₂ h2).choose_spec
    rw [heq] at hm1
    exact Set.disjoint_left.mp (tile_image_disjoint hd hp S.T hne) hm1 hm2
  calc eligSet.card = (eligSet.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (Finset.univ : Finset (Fin d → Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 3 ^ d := by simp [Fintype.card_fin]
    _ ≤ 4 ^ d := Nat.pow_le_pow_left (by omega) d

/-- General acyclic forest peeling over a finite index type: summing a product of edge weights
over all non-root slots `U \ R` multiplies any root-only function by `B^{(U \ R).card}`. -/
lemma forest_peel_finset {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (par : Fin n → Option (Fin n))
    (rank : Fin n → ℕ) (hrank : ∀ i j, par i = some j → rank j < rank i)
    (edgeW : α → α → ℝ≥0∞) (B : ℝ≥0∞) (hB : ∀ y : α, ∑ x : α, edgeW x y ≤ B)
    (R : Finset (Fin n)) (hR : R = Finset.univ.filter (fun i => par i = none))
    (U : Finset (Fin n)) (hRU : R ⊆ U)
    (hclosed : ∀ i ∈ U, ∀ j, par i = some j → j ∈ U)
    (g : ({i // i ∈ R} → α) → ℝ≥0∞) :
    (∑ f : {i // i ∈ U} → α,
      g (fun r => f ⟨r.1, hRU r.2⟩) *
      ∏ i : {i // i ∈ U},
        match h : par i.1 with
        | some j => edgeW (f i) (f ⟨j, hclosed i.1 i.2 j h⟩)
        | none => 1) ≤
      B ^ (U \ R).card * ∑ fR : {i // i ∈ R} → α, g fR := by
  induction hk : (U \ R).card generalizing U with
  | zero =>
    have hUR : U = R := by
      ext i; constructor
      · intro hi
        by_contra hni
        have hmem : i ∈ U \ R := Finset.mem_sdiff.mpr ⟨hi, hni⟩
        have hpos : 0 < (U \ R).card := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      · exact fun hi => hRU hi
    subst U
    simp only [pow_zero, one_mul]
    refine le_of_eq (Finset.sum_congr rfl fun f _ => ?_)
    have hprod1 : ∏ i : {i // i ∈ R},
        (match h : par i.1 with
        | some j => edgeW (f i) (f ⟨j, hclosed i.1 i.2 j h⟩)
        | none => 1) = 1 := by
      apply Finset.prod_eq_one; intro i _
      have hiR : par i.1 = none := by
        have hmem : i.1 ∈ Finset.univ.filter (fun i => par i = none) := hR ▸ i.2
        exact (Finset.mem_filter.mp hmem).2
      split
      · rename_i j hj; rw [hiR] at hj; exact absurd hj (by simp)
      · rfl
    rw [hprod1, mul_one]
  | succ k ih =>
    have hne : (U \ R).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image (U \ R) rank hne
    have hi₀_U : i₀ ∈ U := (Finset.mem_sdiff.mp hi₀_mem).1
    have hi₀_nR : i₀ ∉ R := (Finset.mem_sdiff.mp hi₀_mem).2
    have hpar_i₀_ne : par i₀ ≠ none := by
      intro hnone; apply hi₀_nR; rw [hR]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩
    obtain ⟨j₀, hj₀_eq⟩ := Option.ne_none_iff_exists'.mp hpar_i₀_ne
    have hj₀_U : j₀ ∈ U := hclosed i₀ hi₀_U j₀ hj₀_eq
    have hj₀_ne : j₀ ≠ i₀ := fun heq => lt_irrefl (rank i₀) (heq ▸ hrank i₀ j₀ hj₀_eq)
    have hno_child : ∀ i ∈ U, par i ≠ some i₀ := by
      intro i hi hpi
      have hi_nR : i ∉ R := by
        intro hiR; rw [hR, Finset.mem_filter] at hiR; rw [hpi] at hiR; exact absurd hiR.2 (by simp)
      have hlt : rank i₀ < rank i := hrank i i₀ hpi
      have hle : rank i ≤ rank i₀ := hi₀_max i (Finset.mem_sdiff.mpr ⟨hi, hi_nR⟩)
      omega
    let U' : Finset (Fin n) := U.erase i₀
    have hRU' : R ⊆ U' := fun r hr => Finset.mem_erase.mpr ⟨fun heq => hi₀_nR (heq ▸ hr), hRU hr⟩
    have hclosed' : ∀ i ∈ U', ∀ j, par i = some j → j ∈ U' := fun i hi j hpi =>
      Finset.mem_erase.mpr ⟨fun heq => hno_child i (Finset.mem_of_mem_erase hi) (heq ▸ hpi),
        hclosed i (Finset.mem_of_mem_erase hi) j hpi⟩
    have hcard' : (U' \ R).card = k := by
      have hsdiff : U' \ R = (U \ R).erase i₀ := by
        ext x; simp only [U', Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [hsdiff, Finset.card_erase_of_mem hi₀_mem, hk, Nat.add_sub_cancel]
    have hj₀_U' : j₀ ∈ U' := Finset.mem_erase.mpr ⟨hj₀_ne, hj₀_U⟩
    -- Bijection between `({i // i ∈ U} → α)` and `({i // i ∈ U'} → α) × α`
    let eSplit : ({i // i ∈ U} → α) ≃ ({i // i ∈ U'} → α) × α :=
      { toFun := fun f => (fun i => f ⟨i.1, Finset.mem_of_mem_erase i.2⟩, f ⟨i₀, hi₀_U⟩)
        invFun := fun p i => if h : i.1 = i₀ then p.2 else p.1 ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩
        left_inv := fun f => by
          ext ⟨i, hi⟩
          by_cases h : i = i₀
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨f', x⟩ => by
          ext i
          · have hne' : i.1 ≠ i₀ := Finset.ne_of_mem_erase i.2
            simp [hne']
          · simp }
    have hsum_split :
        (∑ f : {i // i ∈ U} → α,
          g (fun r => f ⟨r.1, hRU r.2⟩) *
          ∏ i : {i // i ∈ U},
            match h : par i.1 with
            | some j => edgeW (f i) (f ⟨j, hclosed i.1 i.2 j h⟩)
            | none => 1) =
        ∑ f' : {i // i ∈ U'} → α,
          (g (fun r => f' ⟨r.1, hRU' r.2⟩) *
            ∏ i : {i // i ∈ U'},
              match h : par i.1 with
              | some j => edgeW (f' i) (f' ⟨j, hclosed' i.1 i.2 j h⟩)
              | none => 1) *
          (∑ x : α, edgeW x (f' ⟨j₀, hj₀_U'⟩)) := by
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro f' _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      -- Split the product over `{i // i ∈ U}` at `⟨i₀, hi₀_U⟩`
      have hmem_univ : (⟨i₀, hi₀_U⟩ : {i // i ∈ U}) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase Finset.univ _ hmem_univ]
      -- Simplify the `i₀` factor
      have hfactor_i₀ :
          (match h : par i₀ with
          | some j => edgeW (eSplit.symm (f', x) ⟨i₀, hi₀_U⟩)
              (eSplit.symm (f', x) ⟨j, hclosed i₀ hi₀_U j h⟩)
          | none => 1) = edgeW x (f' ⟨j₀, hj₀_U'⟩) := by
        split
        · rename_i j hj
          have hjj : j = j₀ := Option.some.inj (hj.symm.trans hj₀_eq)
          subst hjj
          simp [eSplit, hj₀_ne]
        · rename_i hnone; rw [hj₀_eq] at hnone; exact absurd hnone (by simp)
      rw [hfactor_i₀]
      -- Match the remaining product over `Finset.univ.erase ⟨i₀, hi₀_U⟩` with `{i // i ∈ U'}`
      have hprod_rest :
          (∏ i ∈ Finset.univ.erase (⟨i₀, hi₀_U⟩ : {i // i ∈ U}),
            match h : par i.1 with
            | some j => edgeW (eSplit.symm (f', x) i)
                (eSplit.symm (f', x) ⟨j, hclosed i.1 i.2 j h⟩)
            | none => 1) =
          ∏ i : {i // i ∈ U'},
            match h : par i.1 with
            | some j => edgeW (f' i) (f' ⟨j, hclosed' i.1 i.2 j h⟩)
            | none => 1 := by
        refine (Finset.prod_nbij (fun i : {i // i ∈ U'} => (⟨i.1, Finset.mem_of_mem_erase i.2⟩ : {i // i ∈ U}))
          ?_ ?_ ?_ ?_).symm
        · intro i _
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro heq; exact Finset.ne_of_mem_erase i.2 (congrArg Subtype.val heq)
        · intro i₁ _ i₂ _ heq
          exact Subtype.ext (congrArg (fun x : {i // i ∈ U} => x.1) heq)
        · intro i hi
          have hne' : i.1 ≠ i₀ := fun heq => (Finset.mem_erase.mp hi).1 (Subtype.ext heq)
          exact ⟨⟨i.1, Finset.mem_erase.mpr ⟨hne', i.2⟩⟩, Finset.mem_univ _, rfl⟩
        · intro i _
          have hne' : i.1 ≠ i₀ := Finset.ne_of_mem_erase i.2
          split
          · rename_i j hj
            split
            · rename_i j' hj'
              have hjj : j = j' := Option.some.inj (hj.symm.trans hj')
              subst hjj
              have hne_j : j ≠ i₀ := fun heq => hno_child i.1 (Finset.mem_of_mem_erase i.2) (heq ▸ hj)
              simp [eSplit, hne', hne_j]
            · rename_i hn; rw [hj] at hn; exact absurd hn (by simp)
          · rename_i hn
            split
            · rename_i j' hj'; rw [hn] at hj'; exact absurd hj' (by simp)
            · rfl
      rw [hprod_rest]
      -- Also simplify `g (fun r => eSplit.symm (f', x) ⟨r.1, hRU r.2⟩)`
      have hg_eq : g (fun r => eSplit.symm (f', x) ⟨r.1, hRU r.2⟩) = g (fun r => f' ⟨r.1, hRU' r.2⟩) := by
        congr 1; ext r
        have hr_ne : r.1 ≠ i₀ := fun heq => hi₀_nR (heq ▸ r.2)
        simp [eSplit, hr_ne]
      rw [hg_eq]; ring
    rw [hsum_split]
    calc ∑ f' : {i // i ∈ U'} → α,
          (g (fun r => f' ⟨r.1, hRU' r.2⟩) *
            ∏ i : {i // i ∈ U'},
              match h : par i.1 with
              | some j => edgeW (f' i) (f' ⟨j, hclosed' i.1 i.2 j h⟩)
              | none => 1) *
          (∑ x : α, edgeW x (f' ⟨j₀, hj₀_U'⟩))
        ≤ ∑ f' : {i // i ∈ U'} → α,
          (g (fun r => f' ⟨r.1, hRU' r.2⟩) *
            ∏ i : {i // i ∈ U'},
              match h : par i.1 with
              | some j => edgeW (f' i) (f' ⟨j, hclosed' i.1 i.2 j h⟩)
              | none => 1) * B := Finset.sum_le_sum fun f' _ => by gcongr; exact hB _
      _ = B * ∑ f' : {i // i ∈ U'} → α,
          g (fun r => f' ⟨r.1, hRU' r.2⟩) *
          ∏ i : {i // i ∈ U'},
            match h : par i.1 with
            | some j => edgeW (f' i) (f' ⟨j, hclosed' i.1 i.2 j h⟩)
            | none => 1 := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ B * (B ^ k * ∑ fR : {i // i ∈ R} → α, g fR) := by gcongr; exact ih U' hRU' hclosed' hcard'
      _ = B ^ (k + 1) * ∑ fR : {i // i ∈ R} → α, g fR := by rw [pow_succ', mul_assoc]

end Moments

open LocalWeights Moments in
/-- **Lemma 7.4 (Forest lemma).** -/
theorem lem_7_4_forest_proved
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (C_W : ℝ) (hCW : 0 < C_W)
    (F : Finset (IndexedCopy d)) (blk : IndexedCopy d → Block d)
    (w : IndexedCopy d → ℝ) (hw : ∀ T ∈ F, 0 ≤ w T)
    (hW : ∀ T ∈ F, 0 < w T →
      ∑ k ∈ Finset.Icc 1 T.m, (2 : ℝ) ^ k *
        ∑ S ∈ F.filter (fun S =>
          IsCloseAt p (seq T.m T.hm).P0 (seq T.m T.hm).delta (blk T) k S T),
          (w S / S.T.L ^ d) ≤ C_W)
    (H : ℝ) (_hH : 1 ≤ H)
    (i_star : Fin (momentExp p))
    (par : Fin (momentExp p) → Option (Fin (momentExp p)))
    (hroot_star : par i_star = none)
    (hacyc : ∃ rank : Fin (momentExp p) → ℕ,
      ∀ i j, par i = some j → rank j < rank i)
    (isLocal : Fin (momentExp p) → Bool)
    (hstar_not_local : isLocal i_star = false)
    (e : ℝ) (he : 0 ≤ e) :
    let n := momentExp p
    let b_cnt := (Finset.univ.filter (fun i : Fin n => i ≠ i_star ∧ par i = none ∧ isLocal i = false)).card
    let j_cnt := (Finset.univ.filter (fun i : Fin n => i ≠ i_star ∧ par i = none ∧ isLocal i = true)).card
    let del_cnt := (Finset.univ.filter (fun i : Fin n => (par i).isSome)).card
    let eligible (T₀ : IndexedCopy d) (P₀ : Tile d p T₀.m) (T : IndexedCopy d) (P : Tile d p T.m) : Prop :=
      (2 : ℝ) ^ P.a.1 ≤ H ∧ P₀.scaledSide T₀.T ≤ P.scaledSide T.T ∧
      0 < volume (P.image T.T ∩ P₀.image T₀.T)
    (∑ T_tup : Fin n → {T // T ∈ F.filter (fun T => 0 < w T)},
      ∑ P_tup : (i : Fin n) → Tile d p (T_tup i).1.m,
        if (2 : ℝ) ^ (P_tup i_star).a.1 ≤ H ∧
           (∀ i, eligible (T_tup i_star).1 (P_tup i_star) (T_tup i).1 (P_tup i)) then
          ENNReal.ofReal e *
          volume ((P_tup i_star).image (T_tup i_star).1.T) *
          (∏ i : Fin n,
            ENNReal.ofReal (w (T_tup i).1 / (T_tup i).1.T.L ^ d) *
            match par i with
            | some j =>
                ENNReal.ofReal (∑ k ∈ (Finset.Icc 1 (T_tup i).1.m).filter (fun k =>
                  IsCloseAt p (seq (T_tup j).1.m (T_tup j).1.hm).P0
                    (seq (T_tup j).1.m (T_tup j).1.hm).delta (blk (T_tup j).1) k
                    (T_tup i).1 (T_tup j).1), (2 : ℝ) ^ k)
            | none =>
                if isLocal i = true then
                  ENNReal.ofReal ((112 : ℝ) ^ d) *
                    (⨆ (cI : Euc d) (_ : (P_tup i_star).image (T_tup i_star).1.T =
                        axisCube cI ((P_tup i_star).scaledSide (T_tup i_star).1.T)),
                      lavg d (concentricCube cI ((P_tup i_star).scaledSide (T_tup i_star).1.T) 7)
                        (fun y => ENNReal.ofReal
                          (if y ∈ (P_tup i).image (T_tup i).1.T then
                            (T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (T_tup i).1.m) y
                          else 0)))
                else
                  ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1))
        else 0) ≤
      ENNReal.ofReal (e * ((4 : ℝ) ^ d * C_W) ^ del_cnt * ((112 : ℝ) ^ d) ^ j_cnt) *
        ∫⁻ x, ENNReal.ofReal (profileA p F w H x) ^ (1 + b_cnt) *
          (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt := by
  intro n b_cnt j_cnt del_cnt eligible
  obtain ⟨rank, hrank⟩ := hacyc
  let Fpos := {T // T ∈ F.filter (fun T => 0 < w T)}
  let R : Finset (Fin n) := Finset.univ.filter (fun i => par i = none)
  let D : Finset (Fin n) := Finset.univ.filter (fun i => (par i).isSome)
  have hstar_R : i_star ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot_star⟩
  have hD_eq : Finset.univ \ R = D := by
    ext i; simp only [R, D, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    cases par i <;> simp
  have hD_card : (Finset.univ \ R).card = del_cnt := by rw [hD_eq]
  -- Define the per-slot root factor `rootFac T_* P_* i T_i P_i` and deleted edge weight `delEdge T_i T_j`
  let rootFac (T₀ : IndexedCopy d) (P₀ : Tile d p T₀.m) (i : Fin n)
      (T : IndexedCopy d) (P : Tile d p T.m) : ℝ≥0∞ :=
    ENNReal.ofReal (w T / T.T.L ^ d) *
      if isLocal i = true then
        ENNReal.ofReal ((112 : ℝ) ^ d) *
          (⨆ (cI : Euc d) (_ : P₀.image T₀.T = axisCube cI (P₀.scaledSide T₀.T)),
            lavg d (concentricCube cI (P₀.scaledSide T₀.T) 7)
              (fun y => ENNReal.ofReal
                (if y ∈ P.image T.T then T.T.pushFn ((seq T.m T.hm).F T.m) y else 0)))
      else
        ENNReal.ofReal ((2 : ℝ) ^ P.a.1)
  let delRaw (S T : IndexedCopy d) : ℝ≥0∞ :=
    ENNReal.ofReal (w S / S.T.L ^ d) *
      ENNReal.ofReal (∑ k ∈ (Finset.Icc 1 S.m).filter (fun k =>
        IsCloseAt p (seq T.m T.hm).P0 (seq T.m T.hm).delta (blk T) k S T), (2 : ℝ) ^ k)
  let delEdge (S T : Fpos) : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ) ^ d) * delRaw S.1 T.1
  -- Step 1: For fixed `T_tup`, sum over `P_tup` by separating roots `R` and deleted slots `D`!
  -- Each deleted slot `i ∈ D` contributes at most `4^d` eligible tiles `P_i`, independent of `delRaw`.
  let rootSum (fR : {i // i ∈ R} → Fpos) : ℝ≥0∞ :=
    ∑ PR : (i : {i // i ∈ R}) → Tile d p (fR i).1.m,
      if (2 : ℝ) ^ (PR ⟨i_star, hstar_R⟩).a.1 ≤ H ∧
         (∀ i : {i // i ∈ R}, eligible (fR ⟨i_star, hstar_R⟩).1 (PR ⟨i_star, hstar_R⟩) (fR i).1 (PR i)) then
        ENNReal.ofReal e *
        volume ((PR ⟨i_star, hstar_R⟩).image (fR ⟨i_star, hstar_R⟩).1.T) *
        ∏ i : {i // i ∈ R}, rootFac (fR ⟨i_star, hstar_R⟩).1 (PR ⟨i_star, hstar_R⟩) i.1 (fR i).1 (PR i)
      else 0
  have hstep1 : ∀ T_tup : Fin n → Fpos,
      (∑ P_tup : (i : Fin n) → Tile d p (T_tup i).1.m,
        if (2 : ℝ) ^ (P_tup i_star).a.1 ≤ H ∧
           (∀ i, eligible (T_tup i_star).1 (P_tup i_star) (T_tup i).1 (P_tup i)) then
          ENNReal.ofReal e *
          volume ((P_tup i_star).image (T_tup i_star).1.T) *
          (∏ i : Fin n,
            ENNReal.ofReal (w (T_tup i).1 / (T_tup i).1.T.L ^ d) *
            match par i with
            | some j =>
                ENNReal.ofReal (∑ k ∈ (Finset.Icc 1 (T_tup i).1.m).filter (fun k =>
                  IsCloseAt p (seq (T_tup j).1.m (T_tup j).1.hm).P0
                    (seq (T_tup j).1.m (T_tup j).1.hm).delta (blk (T_tup j).1) k
                    (T_tup i).1 (T_tup j).1), (2 : ℝ) ^ k)
            | none =>
                if isLocal i = true then
                  ENNReal.ofReal ((112 : ℝ) ^ d) *
                    (⨆ (cI : Euc d) (_ : (P_tup i_star).image (T_tup i_star).1.T =
                        axisCube cI ((P_tup i_star).scaledSide (T_tup i_star).1.T)),
                      lavg d (concentricCube cI ((P_tup i_star).scaledSide (T_tup i_star).1.T) 7)
                        (fun y => ENNReal.ofReal
                          (if y ∈ (P_tup i).image (T_tup i).1.T then
                            (T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (T_tup i).1.m) y
                          else 0)))
                else
                  ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1))
        else 0) ≤
      rootSum (fun r => T_tup r.1) *
      ∏ i : Fin n, match par i with
        | some j => delEdge (T_tup i) (T_tup j)
        | none => 1 := by
    intro T_tup
    -- Split `P_tup` into `(PR : (i : {i // i ∈ R}) → Tile ..., PD : (i : {i // i ∈ D}) → Tile ...)`
    let eP : ((i : Fin n) → Tile d p (T_tup i).1.m) ≃
        ((i : {i // i ∈ R}) → Tile d p (T_tup i.1).1.m) ×
        ((i : {i // i ∈ D}) → Tile d p (T_tup i.1).1.m) :=
      { toFun := fun P => (fun i => P i.1, fun i => P i.1)
        invFun := fun p i =>
          if h : i ∈ R then p.1 ⟨i, h⟩
          else p.2 ⟨i, by rw [← hD_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
        left_inv := fun P => by ext i; by_cases h : i ∈ R <;> simp [h]
        right_inv := fun ⟨PR, PD⟩ => by
          ext i
          · simp [i.2]
          · have hni : (i : Fin n) ∉ R := by
              have hsome : (par i.1).isSome := (Finset.mem_filter.mp i.2).2
              intro hiR; have hnone := (Finset.mem_filter.mp hiR).2; simp [hnone] at hsome
            simp [hni] }
    rw [← Equiv.sum_comp eP.symm, Fintype.sum_prod_type]
    -- Rewrite RHS as sum over `PR`
    simp only [rootSum, Finset.sum_mul]
    apply Finset.sum_le_sum; intro PR _
    by_cases hRcond : (2 : ℝ) ^ (PR ⟨i_star, hstar_R⟩).a.1 ≤ H ∧
        (∀ i : {i // i ∈ R}, eligible (T_tup i_star).1 (PR ⟨i_star, hstar_R⟩) (T_tup i.1).1 (PR i))
    · rw [ite_eq_left_iff.mpr (fun h => absurd hRcond h)]
      -- Simplify each summand over `PD`
      have hPD_eq : ∀ PD : (i : {i // i ∈ D}) → Tile d p (T_tup i.1).1.m,
          (if (2 : ℝ) ^ (eP.symm (PR, PD) i_star).a.1 ≤ H ∧
              (∀ i, eligible (T_tup i_star).1 (eP.symm (PR, PD) i_star) (T_tup i).1 (eP.symm (PR, PD) i)) then
            ENNReal.ofReal e *
            volume ((eP.symm (PR, PD) i_star).image (T_tup i_star).1.T) *
            (∏ i : Fin n,
              ENNReal.ofReal (w (T_tup i).1 / (T_tup i).1.T.L ^ d) *
              match par i with
              | some j =>
                  ENNReal.ofReal (∑ k ∈ (Finset.Icc 1 (T_tup i).1.m).filter (fun k =>
                    IsCloseAt p (seq (T_tup j).1.m (T_tup j).1.hm).P0
                      (seq (T_tup j).1.m (T_tup j).1.hm).delta (blk (T_tup j).1) k
                      (T_tup i).1 (T_tup j).1), (2 : ℝ) ^ k)
              | none =>
                  if isLocal i = true then
                    ENNReal.ofReal ((112 : ℝ) ^ d) *
                      (⨆ (cI : Euc d) (_ : (eP.symm (PR, PD) i_star).image (T_tup i_star).1.T =
                          axisCube cI ((eP.symm (PR, PD) i_star).scaledSide (T_tup i_star).1.T)),
                        lavg d (concentricCube cI ((eP.symm (PR, PD) i_star).scaledSide (T_tup i_star).1.T) 7)
                          (fun y => ENNReal.ofReal
                            (if y ∈ (eP.symm (PR, PD) i).image (T_tup i).1.T then
                              (T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (T_tup i).1.m) y
                            else 0)))
                  else
                    ENNReal.ofReal ((2 : ℝ) ^ (eP.symm (PR, PD) i).a.1))
          else 0) =
          (ENNReal.ofReal e *
            volume ((PR ⟨i_star, hstar_R⟩).image (T_tup i_star).1.T) *
            (∏ i : {i // i ∈ R}, rootFac (T_tup i_star).1 (PR ⟨i_star, hstar_R⟩) i.1 (T_tup i.1).1 (PR i))) *
          (∏ i : {i // i ∈ D},
            if eligible (T_tup i_star).1 (PR ⟨i_star, hstar_R⟩) (T_tup i.1).1 (PD i) then
              match par i.1 with
              | some j => delRaw (T_tup i.1).1 (T_tup j).1
              | none => 1
            else 0) := by
        intro PD
        have hstar_val : eP.symm (PR, PD) i_star = PR ⟨i_star, hstar_R⟩ := by simp [eP, hstar_R]
        have hcond_iff : ((2 : ℝ) ^ (eP.symm (PR, PD) i_star).a.1 ≤ H ∧
            (∀ i, eligible (T_tup i_star).1 (eP.symm (PR, PD) i_star) (T_tup i).1 (eP.symm (PR, PD) i))) ↔
            (∀ i : {i // i ∈ D}, eligible (T_tup i_star).1 (PR ⟨i_star, hstar_R⟩) (T_tup i.1).1 (PD i)) := by
          rw [hstar_val]
          constructor
          · intro ⟨_, hall⟩ i
            have hi_nR : (i : Fin n) ∉ R := by
              have hsome : (par i.1).isSome := (Finset.mem_filter.mp i.2).2
              intro hiR; have hnone := (Finset.mem_filter.mp hiR).2; simp [hnone] at hsome
            have := hall i.1; simpa [eP, hi_nR] using this
          · intro hD_all
            refine ⟨hRcond.1, fun i => ?_⟩
            by_cases hiR : i ∈ R
            · simpa [eP, hiR] using hRcond.2 ⟨i, hiR⟩
            · have hiD : i ∈ D := by rw [← hD_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiR⟩
              simpa [eP, hiR] using hD_all ⟨i, hiD⟩
        by_cases hD_all : ∀ i : {i // i ∈ D}, eligible (T_tup i_star).1 (PR ⟨i_star, hstar_R⟩) (T_tup i.1).1 (PD i)
        · have hlhs : (2 : ℝ) ^ (eP.symm (PR, PD) i_star).a.1 ≤ H ∧
              (∀ i, eligible (T_tup i_star).1 (eP.symm (PR, PD) i_star) (T_tup i).1 (eP.symm (PR, PD) i)) :=
            hcond_iff.mpr hD_all
          rw [ite_eq_left_iff.mpr (fun h => absurd hlhs h)]
          simp only [hstar_val]
          -- Split `∏ i : Fin n` into `R` and `D`
          have hRD_disj : Disjoint R D := by
            rw [← hD_eq]; exact disjoint_sdiff_self_right
          have hRD_union : R ∪ D = Finset.univ := by
            rw [← hD_eq, Finset.union_sdiff_of_subset (Finset.subset_univ R)]
          rw [← hRD_union, Finset.prod_union hRD_disj, ← mul_assoc]
          congr 1
          · congr 1
            rw [← Finset.prod_coe_sort R]
            apply Finset.prod_congr rfl; intro i _
            have hpar : par i.1 = none := (Finset.mem_filter.mp i.2).2
            simp [eP, i.2, hpar, rootFac]
          · rw [← Finset.prod_coe_sort D]
            apply Finset.prod_congr rfl; intro i _
            have hpar_ne : par i.1 ≠ none := by
              have := (Finset.mem_filter.mp i.2).2; exact Option.isSome_iff_ne_none.mp this
            obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hpar_ne
            simp [hD_all i, hj, delRaw]
        · have hlhs : ¬ ((2 : ℝ) ^ (eP.symm (PR, PD) i_star).a.1 ≤ H ∧
              (∀ i, eligible (T_tup i_star).1 (eP.symm (PR, PD) i_star) (T_tup i).1 (eP.symm (PR, PD) i))) :=
            fun h => hD_all (hcond_iff.mp h)
          simp only [hlhs, ↓reduceIte]
          obtain ⟨i₀, hi₀⟩ := not_forall.mp hD_all
          symm
          apply mul_eq_zero_of_right
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])
      simp_rw [hPD_eq, ← Finset.mul_sum]
      have hprod_sum_D :
          (∑ PD : (i : {i // i ∈ D}) → Tile d p (T_tup i.1).1.m,
            ∏ i : {i // i ∈ D},
              if eligible (T_tup i_star).1 (PR ⟨i_star, hstar_R⟩) (T_tup i.1).1 (PD i) then
                match par i.1 with | some j => delRaw (T_tup i.1).1 (T_tup j).1 | none => 1
              else 0) =
          ∏ i : {i // i ∈ D}, ∑ P : Tile d p (T_tup i.1).1.m,
              if eligible (T_tup i_star).1 (PR ⟨i_star, hstar_R⟩) (T_tup i.1).1 P then
                match par i.1 with | some j => delRaw (T_tup i.1).1 (T_tup j).1 | none => 1
              else 0 :=
        (Fintype.prod_sum (fun (i : {i // i ∈ D}) (P : Tile d p (T_tup i.1).1.m) =>
          if eligible (T_tup i_star).1 (PR ⟨i_star, hstar_R⟩) (T_tup i.1).1 P then
            match par i.1 with | some j => delRaw (T_tup i.1).1 (T_tup j).1 | none => 1
          else 0)).symm
      rw [hprod_sum_D]
      gcongr
      -- Bound `∏ i : {i // i ∈ D}, ∑ P, ... ≤ ∏ i : Fin n, match par i ...`
      have hprod_D : (∏ i : Fin n, match par i with | some j => delEdge (T_tup i) (T_tup j) | none => 1) =
          ∏ i : {i // i ∈ D}, match par i.1 with | some j => delEdge (T_tup i.1) (T_tup j) | none => 1 := by
        calc (∏ i : Fin n, match par i with | some j => delEdge (T_tup i) (T_tup j) | none => 1)
            = ∏ i ∈ D, match par i with | some j => delEdge (T_tup i) (T_tup j) | none => 1 := by
              symm
              apply Finset.prod_subset (Finset.subset_univ D)
              intro i _ hiD
              have hnone : par i = none := by
                rw [← hD_eq, Finset.mem_sdiff] at hiD
                push Not at hiD
                exact (Finset.mem_filter.mp (hiD (Finset.mem_univ _))).2
              simp [hnone]
          _ = ∏ i : {i // i ∈ D}, match par i.1 with | some j => delEdge (T_tup i.1) (T_tup j) | none => 1 :=
              (Finset.prod_coe_sort D (fun i => match par i with | some j => delEdge (T_tup i) (T_tup j) | none => 1)).symm
      rw [hprod_D]
      apply Finset.prod_le_prod
      intro i _
      have hpar_ne : par i.1 ≠ none := Option.isSome_iff_ne_none.mp (Finset.mem_filter.mp i.2).2
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hpar_ne
      simp only [hj, delEdge]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      gcongr
      have hsub : Finset.univ.filter (fun P : Tile d p (T_tup i.1).1.m =>
            eligible (T_tup i_star).1 (PR ⟨i_star, hstar_R⟩) (T_tup i.1).1 P) ⊆
          Finset.univ.filter (fun P : Tile d p (T_tup i.1).1.m =>
            (PR ⟨i_star, hstar_R⟩).scaledSide (T_tup i_star).1.T ≤ P.scaledSide (T_tup i.1).1.T ∧
            0 < volume (P.image (T_tup i.1).1.T ∩ (PR ⟨i_star, hstar_R⟩).image (T_tup i_star).1.T)) := by
        intro P hP
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, eligible] at hP ⊢
        exact ⟨hP.2.1, hP.2.2⟩
      have hcard_le : (Finset.univ.filter (fun P : Tile d p (T_tup i.1).1.m =>
            eligible (T_tup i_star).1 (PR ⟨i_star, hstar_R⟩) (T_tup i.1).1 P)).card ≤ 4 ^ d :=
        (Finset.card_le_card hsub).trans (card_eligible_tiles_le hd hp (T_tup i_star).1 (T_tup i.1).1 (PR ⟨i_star, hstar_R⟩))
      calc ((Finset.univ.filter (fun P : Tile d p (T_tup i.1).1.m =>
              eligible (T_tup i_star).1 (PR ⟨i_star, hstar_R⟩) (T_tup i.1).1 P)).card : ℝ≥0∞)
          ≤ ((4 ^ d : ℕ) : ℝ≥0∞) := by exact_mod_cast hcard_le
        _ = ENNReal.ofReal ((4 : ℝ) ^ d) := by rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
    · simp only [hRcond, ↓reduceIte, zero_mul]
      have hzero : ∀ PD : (i : {i // i ∈ D}) → Tile d p (T_tup i.1).1.m,
          (if (2 : ℝ) ^ (eP.symm (PR, PD) i_star).a.1 ≤ H ∧
              (∀ i, eligible (T_tup i_star).1 (eP.symm (PR, PD) i_star) (T_tup i).1 (eP.symm (PR, PD) i)) then
            ENNReal.ofReal e *
            volume ((eP.symm (PR, PD) i_star).image (T_tup i_star).1.T) *
            (∏ i : Fin n,
              ENNReal.ofReal (w (T_tup i).1 / (T_tup i).1.T.L ^ d) *
              match par i with
              | some j =>
                  ENNReal.ofReal (∑ k ∈ (Finset.Icc 1 (T_tup i).1.m).filter (fun k =>
                    IsCloseAt p (seq (T_tup j).1.m (T_tup j).1.hm).P0
                      (seq (T_tup j).1.m (T_tup j).1.hm).delta (blk (T_tup j).1) k
                      (T_tup i).1 (T_tup j).1), (2 : ℝ) ^ k)
              | none =>
                  if isLocal i = true then
                    ENNReal.ofReal ((112 : ℝ) ^ d) *
                      (⨆ (cI : Euc d) (_ : (eP.symm (PR, PD) i_star).image (T_tup i_star).1.T =
                          axisCube cI ((eP.symm (PR, PD) i_star).scaledSide (T_tup i_star).1.T)),
                        lavg d (concentricCube cI ((eP.symm (PR, PD) i_star).scaledSide (T_tup i_star).1.T) 7)
                          (fun y => ENNReal.ofReal
                            (if y ∈ (eP.symm (PR, PD) i).image (T_tup i).1.T then
                              (T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (T_tup i).1.m) y
                            else 0)))
                  else
                    ENNReal.ofReal ((2 : ℝ) ^ (eP.symm (PR, PD) i).a.1))
          else 0) = 0 := by
        intro PD
        refine ite_eq_right_iff.mpr fun ⟨h1, h2⟩ => False.elim (hRcond ?_)
        have hstar_val : eP.symm (PR, PD) i_star = PR ⟨i_star, hstar_R⟩ := by simp [eP, hstar_R]
        rw [hstar_val] at h1 h2
        exact ⟨h1, fun i => by simpa [eP, i.2] using h2 i.1⟩
      rw [Finset.sum_eq_zero (fun PD _ => hzero PD)]
  -- Step 2: Bound `∑ S : Fpos, delEdge S T ≤ ofReal (4^d * C_W)` using `hW`!
  have hdel_bound : ∀ T : Fpos, ∑ S : Fpos, delEdge S T ≤ ENNReal.ofReal ((4 : ℝ) ^ d * C_W) := by
    intro T
    have hT_mem : T.1 ∈ F := (Finset.mem_filter.mp T.2).1
    have hT_pos : 0 < w T.1 := (Finset.mem_filter.mp T.2).2
    simp only [delEdge, ← Finset.mul_sum]
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    have hrew : ∀ S : Fpos, delRaw S.1 T.1 =
        ENNReal.ofReal (∑ k ∈ (Finset.Icc 1 T.1.m).filter (fun k =>
          IsCloseAt p (seq T.1.m T.1.hm).P0 (seq T.1.m T.1.hm).delta (blk T.1) k S.1 T.1),
          (2 : ℝ) ^ k * (w S.1 / S.1.T.L ^ d)) := by
      intro S
      have hS_pos : 0 < w S.1 := (Finset.mem_filter.mp (show S.1 ∈ F.filter (fun T => 0 < w T) from S.2)).2
      have hS_nn : 0 ≤ w S.1 / S.1.T.L ^ d :=
        div_nonneg (le_of_lt hS_pos) (pow_nonneg (le_of_lt S.1.T.hL) d)
      simp only [delRaw]
      rw [← ENNReal.ofReal_mul hS_nn, Finset.mul_sum]
      congr 1
      by_cases hm_eq : S.1.m = T.1.m
      · rw [hm_eq]; apply Finset.sum_congr rfl; intro k _; ring
      · have hemp1 : (Finset.Icc 1 S.1.m).filter (fun k =>
            IsCloseAt p (seq T.1.m T.1.hm).P0 (seq T.1.m T.1.hm).delta (blk T.1) k S.1 T.1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro k _ hcl
          exact hm_eq (hcl.1.1.trans hcl.2.1.1.symm)
        have hemp2 : (Finset.Icc 1 T.1.m).filter (fun k =>
            IsCloseAt p (seq T.1.m T.1.hm).P0 (seq T.1.m T.1.hm).delta (blk T.1) k S.1 T.1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro k _ hcl
          exact hm_eq (hcl.1.1.trans hcl.2.1.1.symm)
        simp [hemp1, hemp2]
    simp_rw [hrew]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (by positivity) (div_nonneg
        (le_of_lt (Finset.mem_filter.mp (show S.1 ∈ F.filter (fun T => 0 < w T) from S.2)).2)
        (pow_nonneg (le_of_lt S.1.T.hL) d)))]
    apply ENNReal.ofReal_le_ofReal
    calc ∑ S : Fpos, ∑ k ∈ (Finset.Icc 1 T.1.m).filter (fun k =>
            IsCloseAt p (seq T.1.m T.1.hm).P0 (seq T.1.m T.1.hm).delta (blk T.1) k S.1 T.1),
            (2 : ℝ) ^ k * (w S.1 / S.1.T.L ^ d)
        = ∑ S : Fpos, ∑ k ∈ Finset.Icc 1 T.1.m,
            if IsCloseAt p (seq T.1.m T.1.hm).P0 (seq T.1.m T.1.hm).delta (blk T.1) k S.1 T.1
            then (2 : ℝ) ^ k * (w S.1 / S.1.T.L ^ d) else 0 := by
          apply Finset.sum_congr rfl; intro S _; rw [Finset.sum_filter]
      _ = ∑ k ∈ Finset.Icc 1 T.1.m, (2 : ℝ) ^ k *
            ∑ S : Fpos, if IsCloseAt p (seq T.1.m T.1.hm).P0 (seq T.1.m T.1.hm).delta (blk T.1) k S.1 T.1
            then (w S.1 / S.1.T.L ^ d) else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro S _; split_ifs <;> ring
      _ ≤ ∑ k ∈ Finset.Icc 1 T.1.m, (2 : ℝ) ^ k *
            ∑ S ∈ F.filter (fun S =>
              IsCloseAt p (seq T.1.m T.1.hm).P0 (seq T.1.m T.1.hm).delta (blk T.1) k S T.1),
              (w S / S.T.L ^ d) := by
          apply Finset.sum_le_sum; intro k _
          gcongr
          rw [Finset.sum_coe_sort (F.filter (fun T => 0 < w T))
            (fun S => if IsCloseAt p (seq T.1.m T.1.hm).P0 (seq T.1.m T.1.hm).delta (blk T.1) k S T.1
              then (w S / S.T.L ^ d) else 0),
            ← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro S hS
            simp only [Finset.mem_filter] at hS ⊢
            exact ⟨hS.1.1, hS.2⟩
          · intro S hS _
            exact div_nonneg (hw S (Finset.mem_filter.mp hS).1) (pow_nonneg (le_of_lt S.T.hL) d)
      _ ≤ C_W := hW T.1 hT_mem hT_pos
  -- Step 3: Apply `forest_peel_finset` at `U = Finset.univ`!
  have hpeel : (∑ T_tup : Fin n → Fpos,
      rootSum (fun r => T_tup r.1) *
      ∏ i : Fin n, match par i with | some j => delEdge (T_tup i) (T_tup j) | none => 1) ≤
      ENNReal.ofReal ((4 : ℝ) ^ d * C_W) ^ del_cnt * ∑ fR : {i // i ∈ R} → Fpos, rootSum fR := by
    let eUniv : (Fin n → Fpos) ≃ ({i // i ∈ (Finset.univ : Finset (Fin n))} → Fpos) :=
      { toFun := fun f i => f i.1
        invFun := fun f i => f ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eUniv.symm]
    have h1 := forest_peel_finset par rank hrank delEdge (ENNReal.ofReal ((4 : ℝ) ^ d * C_W)) hdel_bound
      R rfl Finset.univ (Finset.subset_univ R) (fun _ _ _ _ => Finset.mem_univ _) rootSum
    rw [hD_card] at h1
    refine (le_of_eq ?_).trans h1
    apply Finset.sum_congr rfl; intro f _
    congr 1
    rw [← Finset.prod_coe_sort (Finset.univ : Finset (Fin n))]
    apply Finset.prod_congr rfl; intro i _
    cases par i.1 <;> rfl
  -- Step 4: Bound `∑ fR, rootSum fR ≤ ofReal (e * (112^d)^j_cnt) * ∫⁻ A^{1+b_cnt} (ℳ Z)^{j_cnt}`!
  have hroots : ∑ fR : {i // i ∈ R} → Fpos, rootSum fR ≤
      ENNReal.ofReal (e * ((112 : ℝ) ^ d) ^ j_cnt) *
        ∫⁻ x, ENNReal.ofReal (profileA p F w H x) ^ (1 + b_cnt) *
          (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt := by
    let R' : Finset {i // i ∈ R} := Finset.univ.erase ⟨i_star, hstar_R⟩
    let R_nl : Finset {i // i ∈ R} := R'.filter (fun i => isLocal i.1 = false)
    let R_loc : Finset {i // i ∈ R} := R'.filter (fun i => isLocal i.1 = true)
    have hRnl_card : R_nl.card = b_cnt := by
      refine Finset.card_nbij (fun i : {i // i ∈ R} => i.1) ?_ ?_ ?_
      · intro i hi
        have h1 : i ∈ R' ∧ isLocal i.1 = false := Finset.mem_filter.mp hi
        have hne : i ≠ ⟨i_star, hstar_R⟩ := Finset.ne_of_mem_erase h1.1
        have hpar : par i.1 = none := (Finset.mem_filter.mp i.2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => hne (Subtype.ext heq), hpar, h1.2⟩
      · intro i₁ _ i₂ _ heq; exact Subtype.ext heq
      · intro i hi
        have h1 : i ∈ Finset.univ ∧ (i ≠ i_star ∧ par i = none ∧ isLocal i = false) := Finset.mem_filter.mp hi
        have hiR : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2.2.1⟩
        exact ⟨⟨i, hiR⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun heq => h1.2.1 (congrArg Subtype.val heq),
          Finset.mem_univ _⟩, h1.2.2.2⟩, rfl⟩
    have hRloc_card : R_loc.card = j_cnt := by
      refine Finset.card_nbij (fun i : {i // i ∈ R} => i.1) ?_ ?_ ?_
      · intro i hi
        have h1 : i ∈ R' ∧ isLocal i.1 = true := Finset.mem_filter.mp hi
        have hne : i ≠ ⟨i_star, hstar_R⟩ := Finset.ne_of_mem_erase h1.1
        have hpar : par i.1 = none := (Finset.mem_filter.mp i.2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => hne (Subtype.ext heq), hpar, h1.2⟩
      · intro i₁ _ i₂ _ heq; exact Subtype.ext heq
      · intro i hi
        have h1 : i ∈ Finset.univ ∧ (i ≠ i_star ∧ par i = none ∧ isLocal i = true) := Finset.mem_filter.mp hi
        have hiR : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2.2.1⟩
        exact ⟨⟨i, hiR⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun heq => h1.2.1 (congrArg Subtype.val heq),
          Finset.mem_univ _⟩, h1.2.2.2⟩, rfl⟩
    -- Separate `(T_*, P_*)` from the remaining root slots `R'` via non-dependent `Pair`!
    let slotSum (T₀ : IndexedCopy d) (P₀ : Tile d p T₀.m) (i : {i // i ∈ R}) : ℝ≥0∞ :=
      ∑ T : Fpos, ∑ P : Tile d p T.1.m,
        if eligible T₀ P₀ T.1 P then rootFac T₀ P₀ i.1 T.1 P else 0
    have hfactor : ∑ fR : {i // i ∈ R} → Fpos, rootSum fR =
        ∑ T₀ : Fpos, ∑ P₀ : Tile d p T₀.1.m,
          if (2 : ℝ) ^ P₀.a.1 ≤ H then
            ENNReal.ofReal e * volume (P₀.image T₀.1.T) *
            rootFac T₀.1 P₀ i_star T₀.1 P₀ *
            ∏ i ∈ R', slotSum T₀.1 P₀ i
          else 0 := by
      let Pair := Σ T : Fpos, Tile d p T.1.m
      -- Step A (zero casts!): `(Σ fR, Π i, Tile (fR i)) ≃ ({i // i ∈ R} → Pair)`
      let eSigmaPi : (Σ fR : {i // i ∈ R} → Fpos, (i : {i // i ∈ R}) → Tile d p (fR i).1.m) ≃
          ({i // i ∈ R} → Pair) :=
        { toFun := fun ⟨fR, PR⟩ i => ⟨fR i, PR i⟩
          invFun := fun g => ⟨fun i => (g i).1, fun i => (g i).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      -- Step B (non-dependent!): `({i // i ∈ R} → Pair) ≃ Pair × ({i // i ∈ R'} → Pair)`
      let eSplitPair : ({i // i ∈ R} → Pair) ≃ Pair × ({i // i ∈ R'} → Pair) :=
        { toFun := fun g => (g ⟨i_star, hstar_R⟩, fun i => g i.1)
          invFun := fun p i =>
            if h : i = ⟨i_star, hstar_R⟩ then p.1
            else p.2 ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
          left_inv := fun g => funext fun i => by
            by_cases h : i = ⟨i_star, hstar_R⟩
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨p₀, rest⟩ => Prod.ext (by simp) (funext fun i => by
            have hne : i.1 ≠ ⟨i_star, hstar_R⟩ := Finset.ne_of_mem_erase i.2
            simp [hne]) }
      have hLHS_pi : ∑ fR : {i // i ∈ R} → Fpos, rootSum fR =
          ∑ g : {i // i ∈ R} → Pair,
            if (2 : ℝ) ^ (g ⟨i_star, hstar_R⟩).2.a.1 ≤ H ∧
               (∀ i : {i // i ∈ R}, eligible (g ⟨i_star, hstar_R⟩).1.1 (g ⟨i_star, hstar_R⟩).2 (g i).1.1 (g i).2) then
              ENNReal.ofReal e *
              volume ((g ⟨i_star, hstar_R⟩).2.image (g ⟨i_star, hstar_R⟩).1.1.T) *
              ∏ i : {i // i ∈ R}, rootFac (g ⟨i_star, hstar_R⟩).1.1 (g ⟨i_star, hstar_R⟩).2 i.1 (g i).1.1 (g i).2
            else 0 := by
        let fnSigma : (Σ fR : {i // i ∈ R} → Fpos, (i : {i // i ∈ R}) → Tile d p (fR i).1.m) → ℝ≥0∞ :=
          fun x =>
            if (2 : ℝ) ^ (x.2 ⟨i_star, hstar_R⟩).a.1 ≤ H ∧
               (∀ i : {i // i ∈ R}, eligible (x.1 ⟨i_star, hstar_R⟩).1 (x.2 ⟨i_star, hstar_R⟩) (x.1 i).1 (x.2 i)) then
              ENNReal.ofReal e *
              volume ((x.2 ⟨i_star, hstar_R⟩).image (x.1 ⟨i_star, hstar_R⟩).1.T) *
              ∏ i : {i // i ∈ R}, rootFac (x.1 ⟨i_star, hstar_R⟩).1 (x.2 ⟨i_star, hstar_R⟩) i.1 (x.1 i).1 (x.2 i)
            else 0
        calc ∑ fR : {i // i ∈ R} → Fpos, rootSum fR
            = ∑ x, fnSigma x := (Fintype.sum_sigma fnSigma).symm
          _ = ∑ g : {i // i ∈ R} → Pair, fnSigma (eSigmaPi.symm g) := (Equiv.sum_comp eSigmaPi.symm fnSigma).symm
          _ = _ := rfl
      rw [hLHS_pi, ← Equiv.sum_comp eSplitPair.symm, Fintype.sum_prod_type, Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro T₀ _
      apply Finset.sum_congr rfl; intro P₀ _
      by_cases hP₀ : (2 : ℝ) ^ P₀.a.1 ≤ H
      · simp only [hP₀, ↓reduceIte]
        have helig_self : eligible T₀.1 P₀ T₀.1 P₀ := by
          refine ⟨hP₀, le_rfl, ?_⟩
          have hpos : 0 < P₀.scaledSide T₀.1.T := mul_pos T₀.1.T.hL (tileSide_pos hp T₀.1.m P₀.a.1)
          rw [Set.inter_self, tile_image_eq_imageCorner P₀ hd hp T₀.1.T, volume_axisCube _ (le_of_lt hpos)]
          simp only [ENNReal.ofReal_pos]
          exact pow_pos hpos d
        have hterm : ∀ rest : {i // i ∈ R'} → Pair,
            (if (2 : ℝ) ^ (eSplitPair.symm (⟨T₀, P₀⟩, rest) ⟨i_star, hstar_R⟩).2.a.1 ≤ H ∧
                (∀ i : {i // i ∈ R}, eligible (eSplitPair.symm (⟨T₀, P₀⟩, rest) ⟨i_star, hstar_R⟩).1.1
                  (eSplitPair.symm (⟨T₀, P₀⟩, rest) ⟨i_star, hstar_R⟩).2
                  (eSplitPair.symm (⟨T₀, P₀⟩, rest) i).1.1 (eSplitPair.symm (⟨T₀, P₀⟩, rest) i).2) then
              ENNReal.ofReal e *
              volume ((eSplitPair.symm (⟨T₀, P₀⟩, rest) ⟨i_star, hstar_R⟩).2.image
                (eSplitPair.symm (⟨T₀, P₀⟩, rest) ⟨i_star, hstar_R⟩).1.1.T) *
              ∏ i : {i // i ∈ R}, rootFac (eSplitPair.symm (⟨T₀, P₀⟩, rest) ⟨i_star, hstar_R⟩).1.1
                (eSplitPair.symm (⟨T₀, P₀⟩, rest) ⟨i_star, hstar_R⟩).2 i.1
                (eSplitPair.symm (⟨T₀, P₀⟩, rest) i).1.1 (eSplitPair.symm (⟨T₀, P₀⟩, rest) i).2
            else 0) =
            (ENNReal.ofReal e * volume (P₀.image T₀.1.T) * rootFac T₀.1 P₀ i_star T₀.1 P₀) *
            ∏ i : {i // i ∈ R'},
              if eligible T₀.1 P₀ (rest i).1.1 (rest i).2 then
                rootFac T₀.1 P₀ i.1.1 (rest i).1.1 (rest i).2
              else 0 := by
          intro rest
          have h0 : eSplitPair.symm (⟨T₀, P₀⟩, rest) ⟨i_star, hstar_R⟩ = ⟨T₀, P₀⟩ := by simp [eSplitPair]
          have hrest : ∀ i : {i // i ∈ R'}, eSplitPair.symm (⟨T₀, P₀⟩, rest) i.1 = rest i := fun i => by
            have hne : i.1 ≠ ⟨i_star, hstar_R⟩ := Finset.ne_of_mem_erase i.2
            simp [eSplitPair, hne]
          rw [h0]
          by_cases hall : ∀ i : {i // i ∈ R'}, eligible T₀.1 P₀ (rest i).1.1 (rest i).2
          · have hcond : (2 : ℝ) ^ P₀.a.1 ≤ H ∧
                (∀ i : {i // i ∈ R}, eligible T₀.1 P₀ (eSplitPair.symm (⟨T₀, P₀⟩, rest) i).1.1
                  (eSplitPair.symm (⟨T₀, P₀⟩, rest) i).2) := by
              refine ⟨hP₀, fun i => ?_⟩
              by_cases hi : i = ⟨i_star, hstar_R⟩
              · subst hi; rw [h0]; exact helig_self
              · have hi' : i ∈ R' := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
                rw [hrest ⟨i, hi'⟩]; exact hall ⟨i, hi'⟩
            rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨i_star, hstar_R⟩), ← mul_assoc]
            have hprod_R' :
                (∏ i ∈ R', rootFac T₀.1 P₀ i.1
                  (eSplitPair.symm (⟨T₀, P₀⟩, rest) i).1.1 (eSplitPair.symm (⟨T₀, P₀⟩, rest) i).2) =
                ∏ i : {i // i ∈ R'},
                  if eligible T₀.1 P₀ (rest i).1.1 (rest i).2 then
                    rootFac T₀.1 P₀ i.1.1 (rest i).1.1 (rest i).2
                  else 0 := by
              rw [← Finset.prod_coe_sort R']
              apply Finset.prod_congr rfl; intro i _
              rw [hrest i, ite_eq_left_iff.mpr fun h => absurd (hall i) h]
            rw [hprod_R', h0]
          · have hcond : ¬ ((2 : ℝ) ^ P₀.a.1 ≤ H ∧
                (∀ i : {i // i ∈ R}, eligible T₀.1 P₀ (eSplitPair.symm (⟨T₀, P₀⟩, rest) i).1.1
                  (eSplitPair.symm (⟨T₀, P₀⟩, rest) i).2)) := by
              intro ⟨_, h2⟩; apply hall; intro i
              have := h2 i.1; rwa [hrest i] at this
            simp only [hcond, ↓reduceIte]
            obtain ⟨i₀, hi₀⟩ := not_forall.mp hall
            symm; apply mul_eq_zero_of_right
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])
        simp_rw [hterm, ← Finset.mul_sum]
        have hps :
            (∑ rest : {i // i ∈ R'} → Pair, ∏ i : {i // i ∈ R'},
              if eligible T₀.1 P₀ (rest i).1.1 (rest i).2 then
                rootFac T₀.1 P₀ i.1.1 (rest i).1.1 (rest i).2
              else 0) =
            ∏ i : {i // i ∈ R'}, ∑ p : Pair,
              if eligible T₀.1 P₀ p.1.1 p.2 then rootFac T₀.1 P₀ i.1.1 p.1.1 p.2 else 0 :=
          (Fintype.prod_sum (fun (i : {i // i ∈ R'}) (p : Pair) =>
            if eligible T₀.1 P₀ p.1.1 p.2 then rootFac T₀.1 P₀ i.1.1 p.1.1 p.2 else 0)).symm
        rw [hps, ← Finset.prod_coe_sort R']
        congr 1; apply Finset.prod_congr rfl; intro i _
        rw [Fintype.sum_sigma]
      · simp only [hP₀, ↓reduceIte]
        apply Finset.sum_eq_zero; intro rest _
        have h0 : eSplitPair.symm (⟨T₀, P₀⟩, rest) ⟨i_star, hstar_R⟩ = ⟨T₀, P₀⟩ := by simp [eSplitPair]
        rw [h0]
        exact ite_eq_right_iff.mpr fun ⟨h1, _⟩ => False.elim (hP₀ h1)
    -- Now bound `slotSum T₀ P₀ i` pointwise for every `x ∈ P₀.image T₀.1.T`!
    have hslot_nl : ∀ (T₀ : Fpos) (P₀ : Tile d p T₀.1.m) (i : {i // i ∈ R}),
        isLocal i.1 = false → ∀ x ∈ P₀.image T₀.1.T,
        slotSum T₀.1 P₀ i ≤ ENNReal.ofReal (profileA p F w H x) := by
      intro T₀ P₀ i hnl x hx
      simp only [slotSum, rootFac, hnl, Bool.false_eq_true, ↓reduceIte]
      have hterm_le : ∀ T : Fpos, ∑ P : Tile d p T.1.m,
            (if eligible T₀.1 P₀ T.1 P then ENNReal.ofReal (w T.1 / T.1.T.L ^ d) * ENNReal.ofReal ((2 : ℝ) ^ P.a.1) else 0) ≤
          ENNReal.ofReal ((w T.1 / T.1.T.L ^ d) *
            ∑ P : Tile d p T.1.m, if (2 : ℝ) ^ P.a.1 ≤ H ∧ x ∈ P.tripleImage T.1.T then (2 : ℝ) ^ P.a.1 else 0) := by
        intro T
        have hT_nn : 0 ≤ w T.1 / T.1.T.L ^ d :=
          div_nonneg (le_of_lt (Finset.mem_filter.mp T.2).2) (pow_nonneg (le_of_lt T.1.T.hL) d)
        rw [ENNReal.ofReal_mul hT_nn, ENNReal.ofReal_sum_of_nonneg (fun P _ => by split_ifs <;> positivity),
            Finset.mul_sum]
        apply Finset.sum_le_sum; intro P _
        by_cases hel : eligible T₀.1 P₀ T.1 P
        · have hx_tri : x ∈ P.tripleImage T.1.T :=
            tile_image_subset_tripleImage_of_meet hd hp hel.2.1 hel.2.2 hx
          simp [hel, hel.1, hx_tri]
        · simp [hel]
      calc ∑ T : Fpos, ∑ P : Tile d p T.1.m, _
          ≤ ∑ T : Fpos, ENNReal.ofReal ((w T.1 / T.1.T.L ^ d) *
              ∑ P : Tile d p T.1.m, if (2 : ℝ) ^ P.a.1 ≤ H ∧ x ∈ P.tripleImage T.1.T then (2 : ℝ) ^ P.a.1 else 0) :=
            Finset.sum_le_sum fun T _ => hterm_le T
        _ = ENNReal.ofReal (∑ T : Fpos, (w T.1 / T.1.T.L ^ d) *
              ∑ P : Tile d p T.1.m, if (2 : ℝ) ^ P.a.1 ≤ H ∧ x ∈ P.tripleImage T.1.T then (2 : ℝ) ^ P.a.1 else 0) :=
            (ENNReal.ofReal_sum_of_nonneg fun T _ => mul_nonneg
              (div_nonneg (le_of_lt (Finset.mem_filter.mp (show T.1 ∈ F.filter (fun T => 0 < w T) from T.2)).2)
                (pow_nonneg (le_of_lt T.1.T.hL) d))
              (Finset.sum_nonneg fun P _ => by split_ifs <;> positivity)).symm
        _ ≤ ENNReal.ofReal (profileA p F w H x) := by
            apply ENNReal.ofReal_le_ofReal
            unfold profileA
            change (∑ T : {T // T ∈ F.filter (fun T => 0 < w T)}, (w T.1 / T.1.T.L ^ d) *
              ∑ P : Tile d p T.1.m, if (2 : ℝ) ^ P.a.1 ≤ H ∧ x ∈ P.tripleImage T.1.T then (2 : ℝ) ^ P.a.1 else 0) ≤ _
            rw [Finset.sum_coe_sort (F.filter (fun T => 0 < w T))
              (fun T => (w T / T.T.L ^ d) *
                ∑ P : Tile d p T.m, if (2 : ℝ) ^ P.a.1 ≤ H ∧ x ∈ P.tripleImage T.T then (2 : ℝ) ^ P.a.1 else 0)]
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ F)
            intro T hT _
            exact mul_nonneg (div_nonneg (hw T hT) (pow_nonneg (le_of_lt T.T.hL) d))
              (Finset.sum_nonneg fun P _ => by split_ifs <;> positivity)
    have hslot_loc : ∀ (T₀ : Fpos) (P₀ : Tile d p T₀.1.m) (i : {i // i ∈ R}),
        isLocal i.1 = true → ∀ x ∈ P₀.image T₀.1.T,
        slotSum T₀.1 P₀ i ≤ ENNReal.ofReal ((112 : ℝ) ^ d) *
          cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x := by
      intro T₀ P₀ i hloc x hx
      simp only [slotSum, rootFac, hloc, ↓reduceIte]
      set c₀ := tile_imageCorner P₀ T₀.1.T
      set l := P₀.scaledSide T₀.1.T
      have hl_pos : 0 < l := mul_pos T₀.1.T.hL (tileSide_pos hp T₀.1.m P₀.a.1)
      have hI_eq : P₀.image T₀.1.T = axisCube c₀ l := tile_image_eq_imageCorner P₀ hd hp T₀.1.T
      -- Simplify the `⨆ cI (_ : I = axisCube cI l)` to evaluation at `c₀`!
      have hiSup_eq : ∀ (T : Fpos) (P : Tile d p T.1.m),
          (⨆ (cI : Euc d) (_ : P₀.image T₀.1.T = axisCube cI l),
            lavg d (concentricCube cI l 7)
              (fun y => ENNReal.ofReal (if y ∈ P.image T.1.T then T.1.T.pushFn ((seq T.1.m T.1.hm).F T.1.m) y else 0))) =
          lavg d (concentricCube c₀ l 7)
            (fun y => ENNReal.ofReal (if y ∈ P.image T.1.T then T.1.T.pushFn ((seq T.1.m T.1.hm).F T.1.m) y else 0)) := by
        intro T P
        refine le_antisymm (iSup_le fun cI => iSup_le fun hcI => ?_) (le_iSup_of_le c₀ (le_iSup_of_le hI_eq le_rfl))
        have heq : c₀ = cI := axisCube_corner_eq hl_pos (hI_eq.symm.trans hcI)
        rw [heq]
      -- Pull `ofReal (112^d)` out and move `∑ T, ∑ P` inside `lavg`!
      have hx_7 : x ∈ concentricCube c₀ l 7 := by
        rw [hI_eq] at hx
        intro j _; have hxj := hx j (Set.mem_univ j)
        simp only [Set.mem_Ioo] at hxj ⊢
        constructor <;> linarith
      have hmeas_term : ∀ (T : Fpos) (P : Tile d p T.1.m),
          Measurable (fun y : Euc d =>
            if eligible T₀.1 P₀ T.1 P then
              ENNReal.ofReal (w T.1 / T.1.T.L ^ d) *
                ENNReal.ofReal (if y ∈ P.image T.1.T then T.1.T.pushFn ((seq T.1.m T.1.hm).F T.1.m) y else 0)
            else 0) := fun T P => by
        by_cases hel : eligible T₀.1 P₀ T.1 P
        · simp only [hel, ↓reduceIte]
          have hmp : Measurable (fun y : Euc d => T.1.T.pushFn ((seq T.1.m T.1.hm).F T.1.m) y) := by
            unfold Homothety.pushFn
            exact Measurable.ite ((isOpen_unitCube d).measurableSet.preimage (homothety_measurable_inv T.1.T))
              ((measurable_densityF hp (seq T.1.m T.1.hm).ω T.1.m le_rfl).comp (homothety_measurable_inv T.1.T))
              measurable_const
          have hmim : MeasurableSet (P.image T.1.T) := by
            rw [tile_image_eq_imageCorner P hd hp T.1.T]; exact (isOpen_axisCube _ _).measurableSet
          exact measurable_const.mul ((Measurable.ite hmim hmp measurable_const).ennreal_ofReal)
        · simp only [hel, ↓reduceIte]; exact measurable_const
      have hpull : ∑ T : Fpos, ∑ P : Tile d p T.1.m,
          (if eligible T₀.1 P₀ T.1 P then
            ENNReal.ofReal (w T.1 / T.1.T.L ^ d) *
              (ENNReal.ofReal ((112 : ℝ) ^ d) *
                (⨆ (cI : Euc d) (_ : P₀.image T₀.1.T = axisCube cI l),
                  lavg d (concentricCube cI l 7)
                    (fun y => ENNReal.ofReal (if y ∈ P.image T.1.T then T.1.T.pushFn ((seq T.1.m T.1.hm).F T.1.m) y else 0))))
          else 0) =
          ENNReal.ofReal ((112 : ℝ) ^ d) *
            lavg d (concentricCube c₀ l 7) (fun y =>
              ∑ T : Fpos, ∑ P : Tile d p T.1.m,
                if eligible T₀.1 P₀ T.1 P then
                  ENNReal.ofReal (w T.1 / T.1.T.L ^ d) *
                    ENNReal.ofReal (if y ∈ P.image T.1.T then T.1.T.pushFn ((seq T.1.m T.1.hm).F T.1.m) y else 0)
                else 0) := by
        simp_rw [hiSup_eq]
        unfold lavg
        rw [lintegral_finsetSum Finset.univ (fun T _ => Finset.measurable_sum Finset.univ fun P _ => hmeas_term T P),
            ENNReal.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro T _
        rw [lintegral_finsetSum Finset.univ (fun P _ => hmeas_term T P), ENNReal.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro P _
        by_cases hel : eligible T₀.1 P₀ T.1 P
        · simp only [hel, ↓reduceIte]
          have hmP : Measurable (fun y : Euc d =>
              ENNReal.ofReal (if y ∈ P.image T.1.T then T.1.T.pushFn ((seq T.1.m T.1.hm).F T.1.m) y else 0)) := by
            have hmp : Measurable (fun y : Euc d => T.1.T.pushFn ((seq T.1.m T.1.hm).F T.1.m) y) := by
              unfold Homothety.pushFn
              exact Measurable.ite ((isOpen_unitCube d).measurableSet.preimage (homothety_measurable_inv T.1.T))
                ((measurable_densityF hp (seq T.1.m T.1.hm).ω T.1.m le_rfl).comp (homothety_measurable_inv T.1.T))
                measurable_const
            have hmim : MeasurableSet (P.image T.1.T) := by
              rw [tile_image_eq_imageCorner P hd hp T.1.T]; exact (isOpen_axisCube _ _).measurableSet
            exact (Measurable.ite hmim hmp measurable_const).ennreal_ofReal
          rw [lintegral_const_mul _ hmP]
          simp only [div_eq_mul_inv]; ring
        · simp [hel]
      rw [hpull]
      gcongr
      have hpw_Z : ∀ y : Euc d,
          (∑ T : Fpos, ∑ P : Tile d p T.1.m,
            if eligible T₀.1 P₀ T.1 P then
              ENNReal.ofReal (w T.1 / T.1.T.L ^ d) *
                ENNReal.ofReal (if y ∈ P.image T.1.T then T.1.T.pushFn ((seq T.1.m T.1.hm).F T.1.m) y else 0)
            else 0) ≤ ENNReal.ofReal (truncatedZ p seq F w H y) := by
        intro y
        have hpush_nn : ∀ (T : IndexedCopy d), 0 ≤ T.T.pushFn ((seq T.m T.hm).F T.m) y := fun T => by
          unfold Homothety.pushFn; split_ifs
          · exact densityF_nonneg p T.m (seq T.m T.hm).P0 (seq T.m T.hm).ω T.m _
          · exact le_rfl
        calc ∑ T : Fpos, ∑ P : Tile d p T.1.m, _
            ≤ ∑ T : Fpos, ENNReal.ofReal ((w T.1 / T.1.T.L ^ d) *
                ∑ P : Tile d p T.1.m, if (2 : ℝ) ^ P.a.1 ≤ H ∧ y ∈ P.image T.1.T then
                  T.1.T.pushFn ((seq T.1.m T.1.hm).F T.1.m) y else 0) := by
              apply Finset.sum_le_sum; intro T _
              have hT_nn : 0 ≤ w T.1 / T.1.T.L ^ d :=
                div_nonneg (le_of_lt (Finset.mem_filter.mp (show T.1 ∈ F.filter (fun T => 0 < w T) from T.2)).2)
                  (pow_nonneg (le_of_lt T.1.T.hL) d)
              rw [ENNReal.ofReal_mul hT_nn,
                  ENNReal.ofReal_sum_of_nonneg (fun P _ => by split_ifs; exact hpush_nn T.1; exact le_rfl),
                  Finset.mul_sum]
              apply Finset.sum_le_sum; intro P _
              by_cases hel : eligible T₀.1 P₀ T.1 P
              · by_cases hy : y ∈ P.image T.1.T <;> simp [hel, hel.1, hy]
              · simp [hel]
          _ = ENNReal.ofReal (∑ T : Fpos, (w T.1 / T.1.T.L ^ d) *
                ∑ P : Tile d p T.1.m, if (2 : ℝ) ^ P.a.1 ≤ H ∧ y ∈ P.image T.1.T then
                  T.1.T.pushFn ((seq T.1.m T.1.hm).F T.1.m) y else 0) :=
              (ENNReal.ofReal_sum_of_nonneg fun T _ => mul_nonneg
                (div_nonneg (le_of_lt (Finset.mem_filter.mp (show T.1 ∈ F.filter (fun T => 0 < w T) from T.2)).2)
                  (pow_nonneg (le_of_lt T.1.T.hL) d))
                (Finset.sum_nonneg fun P _ => by split_ifs; exact hpush_nn T.1; exact le_rfl)).symm
          _ ≤ ENNReal.ofReal (truncatedZ p seq F w H y) := by
              apply ENNReal.ofReal_le_ofReal
              unfold truncatedZ
              change (∑ T : {T // T ∈ F.filter (fun T => 0 < w T)}, (w T.1 / T.1.T.L ^ d) *
                ∑ P : Tile d p T.1.m, if (2 : ℝ) ^ P.a.1 ≤ H ∧ y ∈ P.image T.1.T then
                  T.1.T.pushFn ((seq T.1.m T.1.hm).F T.1.m) y else 0) ≤ _
              rw [Finset.sum_coe_sort (F.filter (fun T => 0 < w T))
                (fun T => (w T / T.T.L ^ d) *
                  ∑ P : Tile d p T.m, if (2 : ℝ) ^ P.a.1 ≤ H ∧ y ∈ P.image T.T then
                    T.T.pushFn ((seq T.m T.hm).F T.m) y else 0)]
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ F)
              intro T hT _
              exact mul_nonneg (div_nonneg (hw T hT) (pow_nonneg (le_of_lt T.T.hL) d))
                (Finset.sum_nonneg fun P _ => by split_ifs; exact hpush_nn T; exact le_rfl)
      calc lavg d (concentricCube c₀ l 7) (fun y => ∑ T : Fpos, ∑ P : Tile d p T.1.m, _)
          ≤ lavg d (concentricCube c₀ l 7) (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) := by
            unfold lavg; gcongr; exact hpw_Z _
        _ ≤ cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x :=
            le_iSup_of_le (fun j => c₀ j - ((7 - 1) / 2) * l)
              (le_iSup_of_le (7 * l) (le_iSup_of_le (by positivity) (le_iSup_of_le hx_7 le_rfl)))
    -- Combine `hfactor`, `hslot_nl`, `hslot_loc`, and integrate over `x ∈ P₀.image T₀.1.T`!
    rw [hfactor]
    have hper_T0P0 : ∀ (T₀ : Fpos) (P₀ : Tile d p T₀.1.m),
        (if (2 : ℝ) ^ P₀.a.1 ≤ H then
          ENNReal.ofReal e * volume (P₀.image T₀.1.T) *
          rootFac T₀.1 P₀ i_star T₀.1 P₀ *
          ∏ i ∈ R', slotSum T₀.1 P₀ i
        else 0) ≤
        ENNReal.ofReal (e * ((112 : ℝ) ^ d) ^ j_cnt) *
          ∫⁻ x, (if (2 : ℝ) ^ P₀.a.1 ≤ H then
            (P₀.image T₀.1.T).indicator (fun _ => ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1)) x
          else 0) *
          ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
          (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt := by
      intro T₀ P₀
      by_cases hP₀ : (2 : ℝ) ^ P₀.a.1 ≤ H
      · simp only [hP₀, ↓reduceIte]
        have hmP₀ : MeasurableSet (P₀.image T₀.1.T) := by
          rw [tile_image_eq_imageCorner P₀ hd hp T₀.1.T]; exact (isOpen_axisCube _ _).measurableSet
        have hT0_nn : 0 ≤ w T₀.1 / T₀.1.T.L ^ d :=
          div_nonneg (le_of_lt (Finset.mem_filter.mp T₀.2).2) (pow_nonneg (le_of_lt T₀.1.T.hL) d)
        have hrf_star : rootFac T₀.1 P₀ i_star T₀.1 P₀ =
            ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1) := by
          simp only [rootFac, hstar_not_local, Bool.false_eq_true, ↓reduceIte,
            ENNReal.ofReal_mul hT0_nn]
        rw [hrf_star]
        have hLHS_int : ENNReal.ofReal e * volume (P₀.image T₀.1.T) *
              ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1) *
              ∏ i ∈ R', slotSum T₀.1 P₀ i =
            ∫⁻ _ in P₀.image T₀.1.T,
              ENNReal.ofReal e * ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1) *
              ∏ i ∈ R', slotSum T₀.1 P₀ i := by
          rw [setLIntegral_const]; ring
        have hRHS_int : ENNReal.ofReal (e * ((112 : ℝ) ^ d) ^ j_cnt) *
              ∫⁻ x, (P₀.image T₀.1.T).indicator
                (fun _ => ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1)) x *
                ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
                (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt =
            ∫⁻ x in P₀.image T₀.1.T,
              ENNReal.ofReal (e * ((112 : ℝ) ^ d) ^ j_cnt) *
              ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1) *
              ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
              (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt := by
          have hm_rhs : Measurable (fun x : Euc d =>
              (P₀.image T₀.1.T).indicator
                (fun _ => ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1)) x *
                ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
                (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt) :=
            ((measurable_const.indicator hmP₀).mul (((measurable_profileA p F w H).ennreal_ofReal).pow_const _)).mul
              ((measurable_cubeMaxOp d _).pow_const _)
          rw [← lintegral_const_mul _ hm_rhs]
          have hind_eq : ∀ x : Euc d,
              ENNReal.ofReal (e * ((112 : ℝ) ^ d) ^ j_cnt) *
                ((P₀.image T₀.1.T).indicator
                  (fun _ => ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1)) x *
                  ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
                  (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt) =
              (P₀.image T₀.1.T).indicator (fun x =>
                ENNReal.ofReal (e * ((112 : ℝ) ^ d) ^ j_cnt) *
                ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1) *
                ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
                (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt) x := fun x => by
            by_cases hx : x ∈ P₀.image T₀.1.T <;> simp [hx, mul_assoc]
          simp_rw [hind_eq]
          rw [lintegral_indicator hmP₀]
        rw [hLHS_int, hRHS_int]
        apply setLIntegral_mono' hmP₀
        intro x hx
        -- Split `R' = R_nl ∪ R_loc`
        have hdisj_R' : Disjoint R_nl R_loc := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          rw [h1'] at h2'; exact Bool.false_ne_true h2'
        have hunion_R' : R_nl ∪ R_loc = R' := by
          ext i; simp only [R_nl, R_loc, Finset.mem_union, Finset.mem_filter]
          cases isLocal i.1 <;> simp
        have hprod_le : ∏ i ∈ R', slotSum T₀.1 P₀ i ≤
            ENNReal.ofReal (((112 : ℝ) ^ d) ^ j_cnt) *
              ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
              (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt := by
          rw [← hunion_R', Finset.prod_union hdisj_R']
          have hnl_prod : ∏ i ∈ R_nl, slotSum T₀.1 P₀ i ≤ ENNReal.ofReal (profileA p F w H x) ^ b_cnt := by
            calc ∏ i ∈ R_nl, slotSum T₀.1 P₀ i
                ≤ ∏ _i ∈ R_nl, ENNReal.ofReal (profileA p F w H x) :=
                  Finset.prod_le_prod fun i hi => hslot_nl T₀ P₀ i (Finset.mem_filter.mp hi).2 x hx
              _ = ENNReal.ofReal (profileA p F w H x) ^ b_cnt := by rw [Finset.prod_const, hRnl_card]
          have hloc_prod : ∏ i ∈ R_loc, slotSum T₀.1 P₀ i ≤
              ENNReal.ofReal (((112 : ℝ) ^ d) ^ j_cnt) *
                (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt := by
            calc ∏ i ∈ R_loc, slotSum T₀.1 P₀ i
                ≤ ∏ _i ∈ R_loc, (ENNReal.ofReal ((112 : ℝ) ^ d) *
                    cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) :=
                  Finset.prod_le_prod fun i hi => hslot_loc T₀ P₀ i (Finset.mem_filter.mp hi).2 x hx
              _ = ENNReal.ofReal ((112 : ℝ) ^ d) ^ j_cnt *
                    (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt := by
                  rw [Finset.prod_const, hRloc_card, mul_pow]
              _ = ENNReal.ofReal (((112 : ℝ) ^ d) ^ j_cnt) *
                    (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt := by
                  rw [← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (112 : ℝ) ^ d)]
          calc (∏ i ∈ R_nl, slotSum T₀.1 P₀ i) * (∏ i ∈ R_loc, slotSum T₀.1 P₀ i)
              ≤ ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
                  (ENNReal.ofReal (((112 : ℝ) ^ d) ^ j_cnt) *
                    (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt) := by gcongr
            _ = ENNReal.ofReal (((112 : ℝ) ^ d) ^ j_cnt) *
                  ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
                  (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt := by ring
        calc ENNReal.ofReal e * ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1) *
              ∏ i ∈ R', slotSum T₀.1 P₀ i
            ≤ ENNReal.ofReal e * ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1) *
                (ENNReal.ofReal (((112 : ℝ) ^ d) ^ j_cnt) *
                  ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
                  (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt) := by gcongr
          _ = ENNReal.ofReal (e * ((112 : ℝ) ^ d) ^ j_cnt) *
                ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1) *
                ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
                (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt := by
              rw [ENNReal.ofReal_mul he]; ring
      · simp [hP₀]
    have hm_int : ∀ (T₀ : Fpos) (P₀ : Tile d p T₀.1.m),
        Measurable (fun x : Euc d =>
          (if (2 : ℝ) ^ P₀.a.1 ≤ H then
            (P₀.image T₀.1.T).indicator (fun _ => ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1)) x
          else 0) *
          ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
          (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt) := fun T₀ P₀ => by
      have hm1 : Measurable (fun x : Euc d =>
          if (2 : ℝ) ^ P₀.a.1 ≤ H then
            (P₀.image T₀.1.T).indicator (fun _ => ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1)) x
          else 0) := by
        by_cases hP₀ : (2 : ℝ) ^ P₀.a.1 ≤ H
        · simp only [hP₀, ↓reduceIte]
          have hmP₀ : MeasurableSet (P₀.image T₀.1.T) := by
            rw [tile_image_eq_imageCorner P₀ hd hp T₀.1.T]; exact (isOpen_axisCube _ _).measurableSet
          exact measurable_const.indicator hmP₀
        · simp only [hP₀, ↓reduceIte]; exact measurable_const
      exact (hm1.mul (((measurable_profileA p F w H).ennreal_ofReal).pow_const _)).mul
        ((measurable_cubeMaxOp d _).pow_const _)
    calc ∑ T₀ : Fpos, ∑ P₀ : Tile d p T₀.1.m, _
        ≤ ∑ T₀ : Fpos, ∑ P₀ : Tile d p T₀.1.m,
            ENNReal.ofReal (e * ((112 : ℝ) ^ d) ^ j_cnt) *
              ∫⁻ x, (if (2 : ℝ) ^ P₀.a.1 ≤ H then
                (P₀.image T₀.1.T).indicator (fun _ => ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1)) x
              else 0) *
              ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
              (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt :=
          Finset.sum_le_sum fun T₀ _ => Finset.sum_le_sum fun P₀ _ => hper_T0P0 T₀ P₀
      _ = ENNReal.ofReal (e * ((112 : ℝ) ^ d) ^ j_cnt) *
            ∫⁻ x, (∑ T₀ : Fpos, ∑ P₀ : Tile d p T₀.1.m,
              if (2 : ℝ) ^ P₀.a.1 ≤ H then
                (P₀.image T₀.1.T).indicator (fun _ => ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1)) x
              else 0) *
              ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
              (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt := by
          simp_rw [← Finset.mul_sum]
          congr 1
          have hinner : ∀ T₀ : Fpos,
              (∑ P₀ : Tile d p T₀.1.m, ∫⁻ x,
                (if (2 : ℝ) ^ P₀.a.1 ≤ H then
                  (P₀.image T₀.1.T).indicator (fun _ => ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1)) x
                else 0) *
                ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
                (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt) =
              ∫⁻ x, ∑ P₀ : Tile d p T₀.1.m,
                (if (2 : ℝ) ^ P₀.a.1 ≤ H then
                  (P₀.image T₀.1.T).indicator (fun _ => ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1)) x
                else 0) *
                ENNReal.ofReal (profileA p F w H x) ^ b_cnt *
                (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt :=
            fun T₀ => (lintegral_finsetSum Finset.univ (fun P₀ _ => hm_int T₀ P₀)).symm
          simp_rw [hinner]
          rw [← lintegral_finsetSum Finset.univ (fun T₀ _ =>
            Finset.measurable_sum Finset.univ fun P₀ _ => hm_int T₀ P₀)]
          apply lintegral_congr; intro x
          simp_rw [Finset.sum_mul]
      _ ≤ ENNReal.ofReal (e * ((112 : ℝ) ^ d) ^ j_cnt) *
            ∫⁻ x, ENNReal.ofReal (profileA p F w H x) ^ (1 + b_cnt) *
              (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt := by
          gcongr with x
          rw [pow_add, pow_one]
          gcongr
          -- `∑ T₀, ∑ P₀, 1_{2^a ≤ H} 1_{P₀.image} (w / L^d * 2^a) ≤ ofReal (profileA ... x)`
          have hsum_le_A : (∑ T₀ : Fpos, ∑ P₀ : Tile d p T₀.1.m,
              if (2 : ℝ) ^ P₀.a.1 ≤ H then
                (P₀.image T₀.1.T).indicator (fun _ => ENNReal.ofReal (w T₀.1 / T₀.1.T.L ^ d * (2 : ℝ) ^ P₀.a.1)) x
              else 0) ≤ ENNReal.ofReal (profileA p F w H x) := by
            calc ∑ T₀ : Fpos, ∑ P₀ : Tile d p T₀.1.m, _
                ≤ ∑ T₀ : Fpos, ENNReal.ofReal ((w T₀.1 / T₀.1.T.L ^ d) *
                    ∑ P₀ : Tile d p T₀.1.m, if (2 : ℝ) ^ P₀.a.1 ≤ H ∧ x ∈ P₀.tripleImage T₀.1.T then (2 : ℝ) ^ P₀.a.1 else 0) := by
                  apply Finset.sum_le_sum; intro T₀ _
                  have hT_nn : 0 ≤ w T₀.1 / T₀.1.T.L ^ d :=
                    div_nonneg (le_of_lt (Finset.mem_filter.mp (show T₀.1 ∈ F.filter (fun T => 0 < w T) from T₀.2)).2)
                      (pow_nonneg (le_of_lt T₀.1.T.hL) d)
                  rw [ENNReal.ofReal_mul hT_nn,
                      ENNReal.ofReal_sum_of_nonneg (fun P _ => by split_ifs <;> positivity), Finset.mul_sum]
                  apply Finset.sum_le_sum; intro P₀ _
                  by_cases ha : (2 : ℝ) ^ P₀.a.1 ≤ H
                  · by_cases hx : x ∈ P₀.image T₀.1.T
                    · have hxt : x ∈ P₀.tripleImage T₀.1.T := tile_image_subset_tripleImage P₀ hd hp T₀.1.T hx
                      simp [ha, hx, hxt, ENNReal.ofReal_mul hT_nn]
                    · simp [ha, hx]
                  · simp [ha]
              _ = ENNReal.ofReal (∑ T₀ : Fpos, (w T₀.1 / T₀.1.T.L ^ d) *
                    ∑ P₀ : Tile d p T₀.1.m, if (2 : ℝ) ^ P₀.a.1 ≤ H ∧ x ∈ P₀.tripleImage T₀.1.T then (2 : ℝ) ^ P₀.a.1 else 0) :=
                  (ENNReal.ofReal_sum_of_nonneg fun T₀ _ => mul_nonneg
                    (div_nonneg (le_of_lt (Finset.mem_filter.mp (show T₀.1 ∈ F.filter (fun T => 0 < w T) from T₀.2)).2)
                      (pow_nonneg (le_of_lt T₀.1.T.hL) d))
                    (Finset.sum_nonneg fun P _ => by split_ifs <;> positivity)).symm
              _ ≤ ENNReal.ofReal (profileA p F w H x) := by
                  apply ENNReal.ofReal_le_ofReal
                  unfold profileA
                  change (∑ T₀ : {T // T ∈ F.filter (fun T => 0 < w T)}, (w T₀.1 / T₀.1.T.L ^ d) *
                    ∑ P₀ : Tile d p T₀.1.m, if (2 : ℝ) ^ P₀.a.1 ≤ H ∧ x ∈ P₀.tripleImage T₀.1.T then (2 : ℝ) ^ P₀.a.1 else 0) ≤ _
                  rw [Finset.sum_coe_sort (F.filter (fun T => 0 < w T))
                    (fun T => (w T / T.T.L ^ d) *
                      ∑ P₀ : Tile d p T.m, if (2 : ℝ) ^ P₀.a.1 ≤ H ∧ x ∈ P₀.tripleImage T.T then (2 : ℝ) ^ P₀.a.1 else 0)]
                  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ F)
                  intro T hT _
                  exact mul_nonneg (div_nonneg (hw T hT) (pow_nonneg (le_of_lt T.T.hL) d))
                    (Finset.sum_nonneg fun P _ => by split_ifs <;> positivity)
          exact hsum_le_A
  -- Assemble Steps 1--4!
  calc (∑ T_tup : Fin n → Fpos, ∑ P_tup : (i : Fin n) → Tile d p (T_tup i).1.m, _)
      ≤ ∑ T_tup : Fin n → Fpos, rootSum (fun r => T_tup r.1) *
          ∏ i : Fin n, match par i with | some j => delEdge (T_tup i) (T_tup j) | none => 1 :=
        Finset.sum_le_sum fun T_tup _ => hstep1 T_tup
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ d * C_W) ^ del_cnt * ∑ fR : {i // i ∈ R} → Fpos, rootSum fR := hpeel
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ d * C_W) ^ del_cnt *
          (ENNReal.ofReal (e * ((112 : ℝ) ^ d) ^ j_cnt) *
            ∫⁻ x, ENNReal.ofReal (profileA p F w H x) ^ (1 + b_cnt) *
              (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt) := by gcongr
    _ = ENNReal.ofReal (e * ((4 : ℝ) ^ d * C_W) ^ del_cnt * ((112 : ℝ) ^ d) ^ j_cnt) *
          ∫⁻ x, ENNReal.ofReal (profileA p F w H x) ^ (1 + b_cnt) *
            (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt := by
        rw [← mul_assoc, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

namespace Moments

open LocalWeights

/-! ### 5. Theorem 7.3: Positive Moment Estimate `(M)` -/

/-- Exact dyadic tail sum `∑_{k=1}^m 2^{-k} = 1 - 2^{-m}`. -/
lemma sum_two_neg_Icc (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (2 : ℝ) ^ (-(k : ℤ)) = 1 - (2 : ℝ) ^ (-(m : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    have hstep : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(m : ℤ)) / 2 := by
      rw [Nat.cast_succ, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, div_eq_mul_inv]
    linarith

/-- Total error sum `∑_{m=1}^M ∑_{k=1}^m ε_{m,k} ≤ 1`. -/
lemma sum_epsLevel_le_one (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 m, epsLevel m k ≤ 1 := by
  have hinner : ∀ m ∈ Finset.Icc 1 M,
      ∑ k ∈ Finset.Icc 1 m, epsLevel m k ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hfact : ∑ k ∈ Finset.Icc 1 m, epsLevel m k =
        (2 : ℝ) ^ (-((m ^ 2 : ℕ) : ℤ)) * ∑ k ∈ Finset.Icc 1 m, (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      unfold epsLevel
      rw [Nat.cast_add, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hfact, sum_two_neg_Icc]
    have hle1 : 1 - (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 := by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(m : ℤ))]
    have hm2 : (m : ℤ) ≤ ((m ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast (show m ≤ m ^ 2 by nlinarith)
    have hpow : (2 : ℝ) ^ (-((m ^ 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(m : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-((m ^ 2 : ℕ) : ℤ))]
  calc ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 m, epsLevel m k
      ≤ ∑ m ∈ Finset.Icc 1 M, (2 : ℝ) ^ (-(m : ℤ)) := Finset.sum_le_sum hinner
    _ = 1 - (2 : ℝ) ^ (-(M : ℤ)) := sum_two_neg_Icc M
    _ ≤ 1 := by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(M : ℤ))]

/-- Cumulative error budget at lex-cap `(mc, kc)` (`1 ≤ errBudget mc kc ≤ 2`). -/
def errBudget (mc kc : ℕ) : ℝ :=
  1 + (∑ m ∈ Finset.Icc 1 (mc - 1), ∑ k ∈ Finset.Icc 1 m, epsLevel m k) +
    if 1 ≤ mc then ∑ k ∈ Finset.Icc 1 (min kc mc), epsLevel mc k else 0

lemma errBudget_ge_one (mc kc : ℕ) : 1 ≤ errBudget mc kc := by
  unfold errBudget
  have h1 : 0 ≤ ∑ m ∈ Finset.Icc 1 (mc - 1), ∑ k ∈ Finset.Icc 1 m, epsLevel m k :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by unfold epsLevel; positivity
  have h2 : 0 ≤ if 1 ≤ mc then ∑ k ∈ Finset.Icc 1 (min kc mc), epsLevel mc k else 0 := by
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => by unfold epsLevel; positivity
    · exact le_rfl
  linarith

lemma errBudget_le_two (mc kc : ℕ) : errBudget mc kc ≤ 2 := by
  unfold errBudget
  by_cases hmc : 1 ≤ mc
  · simp only [hmc, ↓reduceIte]
    have hsplit : Finset.Icc 1 mc = insert mc (Finset.Icc 1 (mc - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : mc ∉ Finset.Icc 1 (mc - 1) := by simp; omega
    have hsub : ∑ k ∈ Finset.Icc 1 (min kc mc), epsLevel mc k ≤
        ∑ k ∈ Finset.Icc 1 mc, epsLevel mc k :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
        simp only [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ => by unfold epsLevel; positivity)
    have htot := sum_epsLevel_le_one mc
    rw [hsplit, Finset.sum_insert hnot] at htot
    linarith
  · have hmc0 : mc = 0 := by omega
    subst hmc0; simp

lemma errBudget_mono_lex {m k mc kc : ℕ} (hle : m < mc ∨ (m = mc ∧ k ≤ kc)) :
    errBudget m k ≤ errBudget mc kc := by
  unfold errBudget
  rcases hle with hlt | ⟨rfl, hk⟩
  · have hmc1 : 1 ≤ mc := by omega
    simp only [hmc1, ↓reduceIte]
    have htail_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 (min kc mc), epsLevel mc j :=
      Finset.sum_nonneg fun _ _ => by unfold epsLevel; positivity
    have hle_m : (∑ j ∈ Finset.Icc 1 (m - 1), ∑ l ∈ Finset.Icc 1 j, epsLevel j l) +
        (if 1 ≤ m then ∑ l ∈ Finset.Icc 1 (min k m), epsLevel m l else 0) ≤
        ∑ j ∈ Finset.Icc 1 (mc - 1), ∑ l ∈ Finset.Icc 1 j, epsLevel j l := by
      by_cases hm1 : 1 ≤ m
      · simp only [hm1, ↓reduceIte]
        have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
        have hsub1 : ∑ l ∈ Finset.Icc 1 (min k m), epsLevel m l ≤ ∑ l ∈ Finset.Icc 1 m, epsLevel m l :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => by simp only [Finset.mem_Icc] at hl ⊢; omega)
            (fun _ _ _ => by unfold epsLevel; positivity)
        have hsub2 : ∑ j ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 j, epsLevel j l ≤
            ∑ j ∈ Finset.Icc 1 (mc - 1), ∑ l ∈ Finset.Icc 1 j, epsLevel j l :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => by unfold epsLevel; positivity)
        rw [hsplit, Finset.sum_insert hnot] at hsub2
        linarith
      · have hm0 : m = 0 := by omega
        subst hm0; simp
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by unfold epsLevel; positivity
    linarith
  · by_cases hm1 : 1 ≤ m
    · simp only [hm1, ↓reduceIte]
      have hsub : ∑ l ∈ Finset.Icc 1 (min k m), epsLevel m l ≤
          ∑ l ∈ Finset.Icc 1 (min kc m), epsLevel m l :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => by simp only [Finset.mem_Icc] at hl ⊢; omega)
          (fun _ _ _ => by unfold epsLevel; positivity)
      linarith
    · simp only [hm1, ↓reduceIte]; linarith

lemma errBudget_step_lex {m k m' k' : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hstrict : m' < m ∨ (m' = m ∧ k' < k)) :
    errBudget m' k' + epsLevel m k ≤ errBudget m k := by
  unfold errBudget
  simp only [hm, ↓reduceIte, Nat.min_eq_left hkm]
  rcases hstrict with hlt | ⟨rfl, hklt⟩
  · have hle_prev : (∑ j ∈ Finset.Icc 1 (m' - 1), ∑ l ∈ Finset.Icc 1 j, epsLevel j l) +
        (if 1 ≤ m' then ∑ l ∈ Finset.Icc 1 (min k' m'), epsLevel m' l else 0) ≤
        ∑ j ∈ Finset.Icc 1 (m - 1), ∑ l ∈ Finset.Icc 1 j, epsLevel j l := by
      by_cases hm'1 : 1 ≤ m'
      · simp only [hm'1, ↓reduceIte]
        have hsplit : Finset.Icc 1 m' = insert m' (Finset.Icc 1 (m' - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m' ∉ Finset.Icc 1 (m' - 1) := by simp; omega
        have hsub1 : ∑ l ∈ Finset.Icc 1 (min k' m'), epsLevel m' l ≤ ∑ l ∈ Finset.Icc 1 m', epsLevel m' l :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => by simp only [Finset.mem_Icc] at hl ⊢; omega)
            (fun _ _ _ => by unfold epsLevel; positivity)
        have hsub2 : ∑ j ∈ Finset.Icc 1 m', ∑ l ∈ Finset.Icc 1 j, epsLevel j l ≤
            ∑ j ∈ Finset.Icc 1 (m - 1), ∑ l ∈ Finset.Icc 1 j, epsLevel j l :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => by unfold epsLevel; positivity)
        rw [hsplit, Finset.sum_insert hnot] at hsub2
        linarith
      · have hm'0 : m' = 0 := by omega
        subst hm'0; simp
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by unfold epsLevel; positivity
    have hmem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩
    have hsingle : epsLevel m k ≤ ∑ l ∈ Finset.Icc 1 k, epsLevel m l :=
      Finset.single_le_sum (fun _ _ => by unfold epsLevel; positivity) hmem
    linarith
  · simp only [hm, ↓reduceIte]
    have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
    have hsub : ∑ l ∈ Finset.Icc 1 (min k' m'), epsLevel m' l ≤ ∑ l ∈ Finset.Icc 1 (k - 1), epsLevel m' l :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => by simp only [Finset.mem_Icc] at hl ⊢; omega)
        (fun _ _ _ => by unfold epsLevel; positivity)
    rw [hsplit, Finset.sum_insert hnot]
    linarith

/-- Every tile side `tileSide d p m a` (`a ≤ m`) is at least `meshRho p m P0 0`. -/
lemma meshRho_zero_le_tileSide {d : ℕ} {p : ℝ} (hp : 1 < p) {m P0 a : ℕ} (_ham : a ≤ m) :
    meshRho p m P0 0 ≤ tileSide d p m a := by
  have hrho0 : meshRho p m P0 0 = bandPt p m := by
    unfold meshRho bandPt; rw [rhoExp_zero]
  rw [hrho0]
  unfold tileSide
  split_ifs with hd1 hlt
  · have hstep : 2 * bandPt p (a + 1) ≤ bandPt p a := by
      have hge : bandExp p a + 1 ≤ bandExp p (a + 1) := by
        have hlt_e : bandExp p a < bandExp p (a + 1) := bandExp_strictMono hp (Nat.lt_succ_self a)
        omega
      unfold bandPt
      have h1 : (2 : ℝ) * (2 : ℝ) ^ (-(bandExp p (a + 1) : ℤ)) = (2 : ℝ) ^ (1 - (bandExp p (a + 1) : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      rw [h1]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hm_le : bandPt p m ≤ bandPt p (a + 1) := bandPt_antitone hp (by omega)
    linarith
  · exact le_rfl
  · exact bandPt_antitone hp (by omega)
  · exact le_rfl

/-- Hence `betaLevel p m P0 k < tileSide d p m a` for any `k ≥ 1` and `a ≤ m`. -/
lemma betaLevel_lt_tileSide {d : ℕ} {p : ℝ} (hp : 1 < p) {m P0 a k : ℕ} (ham : a ≤ m) :
    betaLevel p m P0 k < tileSide d p m a := by
  unfold betaLevel
  have h1 : meshRho p m P0 (k - 1) ≤ meshRho p m P0 0 := meshRho_antitone p m P0 (Nat.zero_le _)
  have hpos : 0 < meshRho p m P0 0 := meshRho_pos p m P0 0
  have h2 : meshRho p m P0 0 ≤ tileSide d p m a := meshRho_zero_le_tileSide hp ham
  linarith

/-- Valid directed forests on a subset `S ⊆ Fin n` containing the distinguished root `i_star`. -/
def IsValidForestOn {n : ℕ} (i_star : Fin n) (S : Finset (Fin n))
    (f : (Fin n → Option (Fin n)) × (Fin n → Bool)) : Prop :=
  (∀ i, i ∉ S → f.1 i = none ∧ f.2 i = false) ∧
  f.1 i_star = none ∧ f.2 i_star = false ∧
  (∀ i ∈ S, ∀ j, f.1 i = some j → j ∈ S) ∧
  (∀ i ∈ S, f.1 i ≠ none → f.2 i = false) ∧
  (∃ rank : Fin n → ℕ, ∀ i j, f.1 i = some j → rank j < rank i)

/-- The finite set of all valid directed forests on `S`. -/
def validForestsOn {n : ℕ} (i_star : Fin n) (S : Finset (Fin n)) :
    Finset ((Fin n → Option (Fin n)) × (Fin n → Bool)) :=
  Finset.univ.filter (IsValidForestOn i_star S)

lemma constForest_mem_validForestsOn {n : ℕ} (i_star : Fin n) (S : Finset (Fin n)) :
    ((fun _ : Fin n => (none : Option (Fin n))), (fun _ : Fin n => false)) ∈ validForestsOn i_star S := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  refine ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, rfl, fun _ _ _ h => absurd h (by simp),
    fun _ _ h => absurd rfl h, ⟨fun _ => 0, fun _ _ h => absurd h (by simp)⟩⟩

/-- `L¹` integral of `truncatedZ` is bounded by `p * ∑ T ∈ F, w T`. -/
lemma lintegral_truncatedZ_le {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ} (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (F : Finset (IndexedCopy d)) (w : IndexedCopy d → ℝ) (hw : ∀ T ∈ F, 0 ≤ w T) (H : ℝ) :
    ∫⁻ x, ENNReal.ofReal (truncatedZ p seq F w H x) ∂volume ≤
      ENNReal.ofReal (p * ∑ T ∈ F, w T) := by
  have hpush_nn : ∀ (T : IndexedCopy d) (x : Euc d), 0 ≤ T.T.pushFn ((seq T.m T.hm).F T.m) x := fun T x => by
    unfold Homothety.pushFn; split_ifs
    · exact densityF_nonneg p T.m (seq T.m T.hm).P0 (seq T.m T.hm).ω T.m _
    · exact le_rfl
  have hofReal : ∀ x : Euc d,
      ENNReal.ofReal (truncatedZ p seq F w H x) =
      ∑ T ∈ F, ENNReal.ofReal (w T / T.T.L ^ d) *
        ∑ t : Tile d p T.m,
          if (2 : ℝ) ^ t.a.1 ≤ H then
            (t.image T.T).indicator (fun y => ENNReal.ofReal (T.T.pushFn ((seq T.m T.hm).F T.m) y)) x
          else 0 := by
    intro x
    unfold truncatedZ
    rw [ENNReal.ofReal_sum_of_nonneg (fun T hT => mul_nonneg
      (div_nonneg (hw T hT) (pow_nonneg (le_of_lt T.T.hL) d))
      (Finset.sum_nonneg fun t _ => by split_ifs; exact hpush_nn T x; exact le_rfl))]
    apply Finset.sum_congr rfl; intro T hT
    rw [ENNReal.ofReal_mul (div_nonneg (hw T hT) (pow_nonneg (le_of_lt T.T.hL) d)),
        ENNReal.ofReal_sum_of_nonneg (fun t _ => by split_ifs; exact hpush_nn T x; exact le_rfl)]
    congr 1; apply Finset.sum_congr rfl; intro t _
    by_cases ha : (2 : ℝ) ^ t.a.1 ≤ H
    · by_cases hx : x ∈ t.image T.T <;> simp [ha, hx]
    · simp [ha]
  have hmeas_tile : ∀ (T : IndexedCopy d) (t : Tile d p T.m),
      Measurable (fun x : Euc d =>
        if (2 : ℝ) ^ t.a.1 ≤ H then
          (t.image T.T).indicator (fun y => ENNReal.ofReal (T.T.pushFn ((seq T.m T.hm).F T.m) y)) x
        else 0) := fun T t => by
    by_cases ha : (2 : ℝ) ^ t.a.1 ≤ H
    · simp only [ha, ↓reduceIte]
      have hmim : MeasurableSet (t.image T.T) := by
        rw [tile_image_eq_imageCorner t hd hp T.T]; exact (isOpen_axisCube _ _).measurableSet
      have hmp : Measurable (fun y : Euc d => ENNReal.ofReal (T.T.pushFn ((seq T.m T.hm).F T.m) y)) := by
        unfold Homothety.pushFn
        exact (Measurable.ite ((isOpen_unitCube d).measurableSet.preimage (homothety_measurable_inv T.T))
          ((measurable_densityF hp (seq T.m T.hm).ω T.m le_rfl).comp (homothety_measurable_inv T.T))
          measurable_const).ennreal_ofReal
      exact hmp.indicator hmim
    · simp only [ha, ↓reduceIte]; exact measurable_const
  have hmeas_T : ∀ T ∈ F, Measurable (fun x : Euc d =>
      ENNReal.ofReal (w T / T.T.L ^ d) *
        ∑ t : Tile d p T.m,
          if (2 : ℝ) ^ t.a.1 ≤ H then
            (t.image T.T).indicator (fun y => ENNReal.ofReal (T.T.pushFn ((seq T.m T.hm).F T.m) y)) x
          else 0) := fun T _ => measurable_const.mul (Finset.measurable_sum _ fun t _ => hmeas_tile T t)
  simp_rw [hofReal]
  rw [lintegral_finsetSum F hmeas_T]
  -- Bound each copy `T ∈ F` by `p * w T` using exact balance on `unitCube d`!
  have hper_T : ∀ T ∈ F,
      ∫⁻ x, ENNReal.ofReal (w T / T.T.L ^ d) *
        ∑ t : Tile d p T.m,
          (if (2 : ℝ) ^ t.a.1 ≤ H then
            (t.image T.T).indicator (fun y => ENNReal.ofReal (T.T.pushFn ((seq T.m T.hm).F T.m) y)) x
           else 0) ∂volume ≤ ENNReal.ofReal (p * w T) := by
    intro T hT
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun t _ => hmeas_tile T t),
        lintegral_finsetSum _ (fun t _ => hmeas_tile T t)]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Tile d p T.m)) (fun t : Tile d p T.m => t.image T.T) :=
      fun t₁ _ t₂ _ hne => tile_image_disjoint hd hp T.T hne
    have hmim : ∀ t : Tile d p T.m, MeasurableSet (t.image T.T) := fun t => by
      rw [tile_image_eq_imageCorner t hd hp T.T]; exact (isOpen_axisCube _ _).measurableSet
    have hsum_tiles : ∑ t : Tile d p T.m,
        ∫⁻ x, (if (2 : ℝ) ^ t.a.1 ≤ H then
          (t.image T.T).indicator (fun y => ENNReal.ofReal (T.T.pushFn ((seq T.m T.hm).F T.m) y)) x
        else 0) ∂volume ≤ ENNReal.ofReal (T.T.L ^ d) * ENNReal.ofReal p := by
      have hle_tile : ∀ t : Tile d p T.m,
          ∫⁻ x, (if (2 : ℝ) ^ t.a.1 ≤ H then
            (t.image T.T).indicator (fun y => ENNReal.ofReal (T.T.pushFn ((seq T.m T.hm).F T.m) y)) x
          else 0) ∂volume ≤
          ∫⁻ x in t.image T.T, ENNReal.ofReal (T.T.pushFn ((seq T.m T.hm).F T.m) x) ∂volume := by
        intro t
        by_cases ha : (2 : ℝ) ^ t.a.1 ≤ H
        · simp only [ha, ↓reduceIte]; rw [lintegral_indicator (hmim t)]
        · simp only [ha, ↓reduceIte, lintegral_zero]; exact zero_le
      have hbal_Q : ∫⁻ u in unitCube d, ENNReal.ofReal ((seq T.m T.hm).F T.m u) ∂volume ≤ ENNReal.ofReal p := by
        -- Partition `unitCube d` into dyadic cells at depth `0` (`rhoExp p T.m P0 0`) and apply `lintegral_densityF_m_eq_k`!
        set R := seq T.m T.hm
        set e0 := rhoExp p T.m R.P0 0
        let cellSet : Finset (Fin d → Fin (2 ^ e0)) := Finset.univ
        have hdisj_c : Set.PairwiseDisjoint (cellSet : Set (Fin d → Fin (2 ^ e0)))
            (fun idx => dyadicCell d e0 (fun j => (idx j).1)) := by
          intro i₁ _ i₂ _ hne
          change Disjoint _ _
          rw [Set.disjoint_left]; intro x hx1 hx2
          apply hne; ext j
          have h1 := hx1 j (Set.mem_univ j); have h2 := hx2 j (Set.mem_univ j)
          simp only [Set.mem_Ioo] at h1 h2
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(e0 : ℤ)) := by positivity
          have hlt1 : ((i₁ j).1 : ℝ) < ((i₂ j).1 : ℝ) + 1 :=
            lt_of_mul_lt_mul_right (by linarith [h1.1, h2.2] : ((i₁ j).1 : ℝ) * (2 : ℝ) ^ (-(e0 : ℤ)) < (((i₂ j).1 : ℝ) + 1) * (2 : ℝ) ^ (-(e0 : ℤ))) (le_of_lt hpos)
          have hlt2 : ((i₂ j).1 : ℝ) < ((i₁ j).1 : ℝ) + 1 :=
            lt_of_mul_lt_mul_right (by linarith [h2.1, h1.2] : ((i₂ j).1 : ℝ) * (2 : ℝ) ^ (-(e0 : ℤ)) < (((i₁ j).1 : ℝ) + 1) * (2 : ℝ) ^ (-(e0 : ℤ))) (le_of_lt hpos)
          have : (i₁ j).1 < (i₂ j).1 + 1 := by exact_mod_cast hlt1
          have : (i₂ j).1 < (i₁ j).1 + 1 := by exact_mod_cast hlt2
          omega
        have hae_part : (⋃ idx ∈ cellSet, dyadicCell d e0 (fun j => (idx j).1)) =ᵐ[volume] unitCube d := by
          apply ae_eq_of_subset_diff_null
          · exact Set.iUnion₂_subset fun idx _ => dyadicCell_subset_unitCube (fun j => (idx j).2)
          · have hsub_null : unitCube d \ (⋃ idx ∈ cellSet, dyadicCell d e0 (fun j => (idx j).1)) ⊆
                ⋃ (j : Fin d) (r : ℤ), {x : Euc d | x j = (r : ℝ) * (2 : ℝ) ^ (-(e0 : ℤ))} := by
              intro x ⟨hxQ, hnot⟩
              by_contra hoff
              simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hoff
              obtain ⟨idx, hidx⟩ := mem_dyadicCell_of_offGrid e0 hxQ hoff
              exact hnot (Set.mem_biUnion (Finset.mem_univ idx) hidx)
            exact measure_mono_null hsub_null
              (measure_iUnion_null fun j => measure_iUnion_null fun r => volume_coord_eq_const j _)
        calc ∫⁻ u in unitCube d, ENNReal.ofReal (R.F T.m u) ∂volume
            = ∫⁻ u in ⋃ idx ∈ cellSet, dyadicCell d e0 (fun j => (idx j).1),
                ENNReal.ofReal (R.F T.m u) ∂volume :=
              (setLIntegral_congr hae_part).symm
          _ = ∑ idx ∈ cellSet, ∫⁻ u in dyadicCell d e0 (fun j => (idx j).1),
                ENNReal.ofReal (R.F T.m u) ∂volume :=
              lintegral_biUnion_finset hdisj_c (fun idx _ => (isOpen_dyadicCell _ _ _).measurableSet) _
          _ = ∑ idx ∈ cellSet, ∫⁻ u in dyadicCell d e0 (fun j => (idx j).1),
                ENNReal.ofReal (profileW d p T.m u) ∂volume := by
              apply Finset.sum_congr rfl; intro idx _
              exact lintegral_densityF_m_eq_k hd hp (by have := R.hP0; omega) (Nat.zero_le T.m)
                R.ω (fun j => (idx j).1) (fun j => (idx j).2)
          _ = ∫⁻ u in ⋃ idx ∈ cellSet, dyadicCell d e0 (fun j => (idx j).1),
                ENNReal.ofReal (profileW d p T.m u) ∂volume :=
              (lintegral_biUnion_finset hdisj_c (fun idx _ => (isOpen_dyadicCell _ _ _).measurableSet) _).symm
          _ = ∫⁻ u in unitCube d, ENNReal.ofReal (profileW d p T.m u) ∂volume :=
              setLIntegral_congr hae_part
          _ ≤ ENNReal.ofReal p := (lintegral_profileW_bounds hp T.m).2
      calc ∑ t : Tile d p T.m, _
          ≤ ∑ t : Tile d p T.m, ∫⁻ x in t.image T.T, ENNReal.ofReal (T.T.pushFn ((seq T.m T.hm).F T.m) x) ∂volume :=
            Finset.sum_le_sum fun t _ => hle_tile t
        _ = ∫⁻ x in ⋃ t ∈ (Finset.univ : Finset (Tile d p T.m)), t.image T.T,
              ENNReal.ofReal (T.T.pushFn ((seq T.m T.hm).F T.m) x) ∂volume :=
            (lintegral_biUnion_finset hdisj (fun t _ => hmim t) _).symm
        _ ≤ ∫⁻ x in T.T.enclosingCube, ENNReal.ofReal (T.T.pushFn ((seq T.m T.hm).F T.m) x) ∂volume :=
            lintegral_mono_set (Set.iUnion₂_subset fun t _ => Set.image_mono (tile_toSet_subset_unitCube t hd hp))
        _ = ENNReal.ofReal (T.T.L ^ d) * ∫⁻ u in unitCube d, ENNReal.ofReal ((seq T.m T.hm).F T.m u) ∂volume := by
            unfold Homothety.enclosingCube
            have hcongr : ∫⁻ x in T.T.apply '' unitCube d, ENNReal.ofReal (T.T.pushFn ((seq T.m T.hm).F T.m) x) ∂volume =
                ∫⁻ x in T.T.apply '' unitCube d, (fun u => ENNReal.ofReal ((seq T.m T.hm).F T.m u)) (T.T.inv x) ∂volume := by
              refine setLIntegral_congr_fun (homothety_measurableSet_image T.T (isOpen_unitCube d).measurableSet) fun x hx => ?_
              rcases hx with ⟨u, hu, rfl⟩
              simp [Homothety.pushFn, homothety_inv_apply T.T, hu]
            have hmf : Measurable (fun u : Euc d => ENNReal.ofReal ((seq T.m T.hm).F T.m u)) :=
              (measurable_densityF hp (seq T.m T.hm).ω T.m le_rfl).ennreal_ofReal
            rw [hcongr, lintegral_homothety_image_meas T.T (isOpen_unitCube d).measurableSet hmf]
        _ ≤ ENNReal.ofReal (T.T.L ^ d) * ENNReal.ofReal p := by gcongr
    calc ENNReal.ofReal (w T / T.T.L ^ d) * ∑ t : Tile d p T.m, _
        ≤ ENNReal.ofReal (w T / T.T.L ^ d) * (ENNReal.ofReal (T.T.L ^ d) * ENNReal.ofReal p) := by gcongr
      _ = ENNReal.ofReal (p * w T) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (hw T hT) (pow_nonneg (le_of_lt T.T.hL) d)),
              ← ENNReal.ofReal_mul (by have := hw T hT; have := T.T.hL; positivity)]
          congr 1; field_simp [ne_of_gt (pow_pos T.T.hL d)]
  calc ∑ T ∈ F, _
      ≤ ∑ T ∈ F, ENNReal.ofReal (p * w T) := Finset.sum_le_sum hper_T
    _ = ENNReal.ofReal (∑ T ∈ F, p * w T) :=
        (ENNReal.ofReal_sum_of_nonneg fun T hT => by have := hw T hT; positivity).symm
    _ = ENNReal.ofReal (p * ∑ T ∈ F, w T) := by rw [← Finset.mul_sum]

/-- Log-convexity / Hölder interpolation between `L^1` and `L^n` (`1 ≤ r ≤ n`, `2 ≤ n`):
`∫⁻ f^r ≤ (∫⁻ f)^{1 - θ} * (∫⁻ f^n)^θ` where `θ = (r - 1) / (n - 1)`. -/
lemma lintegral_rpow_interp_one_n {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : Measurable f) {r n : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (hn2 : 2 ≤ n) :
    ∫⁻ x, f x ^ r ∂μ ≤
      (∫⁻ x, f x ∂μ) ^ (1 - ((r : ℝ) - 1) / ((n : ℝ) - 1)) *
      (∫⁻ x, f x ^ n ∂μ) ^ (((r : ℝ) - 1) / ((n : ℝ) - 1)) := by
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  by_cases h1 : r = 1
  · subst h1; simp
  by_cases hn : r = n
  · subst r
    have hdiv : ((n : ℝ) - 1) / ((n : ℝ) - 1) = 1 := div_self (ne_of_gt hn1)
    rw [hdiv, sub_self, ENNReal.rpow_zero, one_mul, ENNReal.rpow_one]
  have hr_gt1 : 1 < r := by omega
  have hr_ltn : r < n := by omega
  have hr_gt1_r : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr_gt1
  have hr_ltn_r : (r : ℝ) < (n : ℝ) := by exact_mod_cast hr_ltn
  set θ : ℝ := ((r : ℝ) - 1) / ((n : ℝ) - 1)
  have hθ_pos : 0 < θ := div_pos (by linarith) hn1
  have hθ_lt1 : θ < 1 := (div_lt_one hn1).mpr (by linarith)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  set P : ℝ := 1 / (1 - θ)
  set Q : ℝ := 1 / θ
  have hconj : Real.HolderConjugate P Q := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div h1θ_pos).mpr (by linarith), ?_⟩
    simp only [P, Q, one_div, inv_inv]; ring
  have hsplit : ∀ x, f x ^ r = f x ^ (1 - θ) * (f x ^ (n : ℝ)) ^ θ := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_add_of_nonneg (x := f x) (1 - θ) ((n : ℝ) * θ) (le_of_lt h1θ_pos) (by positivity)]
    congr 1; simp only [θ]; field_simp [ne_of_gt hn1]; ring
  simp_rw [hsplit]
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
    (f := fun x => f x ^ (1 - θ)) (g := fun x => (f x ^ (n : ℝ)) ^ θ)
    (hf.pow_const _).aemeasurable ((hf.pow_const _).pow_const _).aemeasurable
  have h1_eq : (∫⁻ x, (f x ^ (1 - θ)) ^ P ∂μ) ^ (1 / P) = (∫⁻ x, f x ∂μ) ^ (1 - θ) := by
    have hP : ∀ x, (f x ^ (1 - θ)) ^ P = f x := fun x => by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt h1θ_pos), ENNReal.rpow_one]
    simp_rw [hP, P, one_div_one_div]
  have h2_eq : (∫⁻ x, ((f x ^ (n : ℝ)) ^ θ) ^ Q ∂μ) ^ (1 / Q) = (∫⁻ x, f x ^ n ∂μ) ^ θ := by
    have hQ : ∀ x, ((f x ^ (n : ℝ)) ^ θ) ^ Q = f x ^ n := fun x => by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt hθ_pos), ENNReal.rpow_one, ENNReal.rpow_natCast]
    simp_rw [hQ, Q, one_div_one_div]
  simpa only [Pi.mul_apply, h1_eq, h2_eq] using hhol

/-- Real Young's inequality in `ℝ≥0∞` form for `0 < α < 1` and `0 < ε`:
`X * Y^α ≤ (1 - α) * ε^{-α/(1 - α)} * X^{1/(1 - α)} + α * ε * Y` (or even simpler:
`X * Y^α ≤ ofReal (ε^{-(α/(1 - α))}) * X^{1/(1 - α)} + ofReal ε * Y`). -/
lemma ennreal_young_rpow {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (X Y : ℝ≥0∞) :
    X * Y ^ α ≤ ENNReal.ofReal (ε ^ (-(α / (1 - α)))) * X ^ (1 / (1 - α)) + ENNReal.ofReal ε * Y := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  by_cases hX0 : X = 0
  · subst hX0; simp
  by_cases hY0 : Y = 0
  · subst hY0; simp [ENNReal.zero_rpow_of_pos hα0]
  by_cases hXtop : X = ⊤
  · subst hXtop
    rw [ENNReal.top_rpow_of_pos (one_div_pos.mpr h1α), ENNReal.mul_top]
    · simp
    · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  by_cases hYtop : Y = ⊤
  · subst hYtop
    rw [ENNReal.mul_top]
    · simp
    · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hε
  -- Both `X` and `Y` are positive and finite!
  set x := X.toReal
  set y := Y.toReal
  have hx : 0 < x := ENNReal.toReal_pos hX0 hXtop
  have hy : 0 < y := ENNReal.toReal_pos hY0 hYtop
  have hXeq : X = ENNReal.ofReal x := (ENNReal.ofReal_toReal hXtop).symm
  have hYeq : Y = ENNReal.ofReal y := (ENNReal.ofReal_toReal hYtop).symm
  rw [hXeq, hYeq, ENNReal.ofReal_rpow_of_pos hy, ENNReal.ofReal_rpow_of_pos hx,
      ← ENNReal.ofReal_mul (le_of_lt hx),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (le_of_lt hε),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  -- Use `Real.young_inequality_of_nonneg`: for `P = 1/(1-α)`, `Q = 1/α`, `u * v ≤ u^P / P + v^Q / Q ≤ u^P + v^Q`
  set u := ε ^ (-α) * x
  set v := (ε * y) ^ α
  have huv : u * v = x * y ^ α := by
    simp only [u, v, Real.mul_rpow (le_of_lt hε) (le_of_lt hy)]
    have hεc : ε ^ (-α) * ε ^ α = 1 := by rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
    calc ε ^ (-α) * x * (ε ^ α * y ^ α) = (ε ^ (-α) * ε ^ α) * (x * y ^ α) := by ring
      _ = x * y ^ α := by rw [hεc, one_mul]
  have hconj : Real.HolderConjugate (1 / (1 - α)) (1 / α) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div h1α).mpr (by linarith), ?_⟩
    simp only [one_div, inv_inv]; ring
  have hyoung := Real.young_inequality_of_nonneg (a := u) (b := v) (by positivity) (by positivity) hconj
  have hP1 : (1 : ℝ) ≤ 1 / (1 - α) := le_of_lt ((one_lt_div h1α).mpr (by linarith))
  have hQ1 : (1 : ℝ) ≤ 1 / α := le_of_lt ((one_lt_div hα0).mpr hα1)
  have huP : u ^ (1 / (1 - α)) = ε ^ (-(α / (1 - α))) * x ^ (1 / (1 - α)) := by
    dsimp only [u]
    rw [Real.mul_rpow (by positivity) (le_of_lt hx), ← Real.rpow_mul (le_of_lt hε)]
    congr 2; ring
  have hvQ : v ^ (1 / α) = ε * y := by
    dsimp only [v]
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hα0), Real.rpow_one]
  calc x * y ^ α = u * v := huv.symm
    _ ≤ u ^ (1 / (1 - α)) / (1 / (1 - α)) + v ^ (1 / α) / (1 / α) := hyoung
    _ ≤ u ^ (1 / (1 - α)) + v ^ (1 / α) := by
        gcongr
        · exact div_le_self (by positivity) hP1
        · exact div_le_self (by positivity) hQ1
    _ = ε ^ (-(α / (1 - α))) * x ^ (1 / (1 - α)) + ε * y := by rw [huP, hvQ]

/-- Per-forest Hölder + `L^1/L^n` interpolation + Young absorption helper for Theorem 7.3. -/
lemma forest_young_bound
    {d : ℕ} {p : ℝ} (hp : 1 < p) {n : ℕ} (hn2 : 2 ≤ n) (hnq : conjExp p < (n : ℝ))
    {C_W C_D C_HL : ℝ} (hCW : 0 < C_W) (_hCD_pos : 0 < C_D) (hCHL_ge1 : 1 ≤ C_HL)
    {N_for : ℕ} (hNfor_pos : 0 < N_for)
    {V H : ℝ} (hV_pos : 0 < V) (hH : 1 ≤ H)
    {Afn Zfn : Euc d → ℝ≥0∞} (hA_meas : Measurable Afn) (hZ_meas : Measurable Zfn)
    (hHL_unif : ∀ r : ℕ, 2 ≤ r → r ≤ n →
      ∫⁻ z, (cubeMaxOp d Zfn z) ^ r ∂volume ≤ ENNReal.ofReal C_HL * ∫⁻ x, (Zfn x) ^ r ∂volume)
    (hA1 : ∫⁻ x, Afn x ∂volume ≤ ENNReal.ofReal ((3 : ℝ) ^ d * p * V))
    (hAn : ∫⁻ x, Afn x ^ n ∂volume ≤ ENNReal.ofReal (C_D * V * H ^ ((n : ℝ) - conjExp p)))
    (hZ1 : ∫⁻ x, Zfn x ∂volume ≤ ENNReal.ofReal (p * V))
    {b_cnt j_cnt del_cnt : ℕ} (hcnt_sum : 1 + b_cnt + j_cnt + del_cnt = n) :
    let C_A : ℝ := max ((3 : ℝ) ^ d * p) C_D
    let K_max : ℝ := 2 * max 1 ((4 : ℝ) ^ d * C_W) ^ n * ((112 : ℝ) ^ d) ^ n
    let M_base : ℝ := K_max * max 1 C_A * max 1 C_HL * max 1 p
    let C_each : ℝ := (2 * (N_for : ℝ)) ^ n * M_base ^ n
    ENNReal.ofReal (2 * ((4 : ℝ) ^ d * C_W) ^ del_cnt * ((112 : ℝ) ^ d) ^ j_cnt) *
      ∫⁻ x, Afn x ^ (1 + b_cnt) * (cubeMaxOp d Zfn x) ^ j_cnt ≤
    ENNReal.ofReal (C_each * V * H ^ ((n : ℝ) - conjExp p)) +
      ENNReal.ofReal (1 / (2 * (N_for : ℝ))) * ∫⁻ x, Zfn x ^ n ∂volume := by
  intro C_A K_max M_base C_each
  set Z_int : ℝ≥0∞ := ∫⁻ x, Zfn x ^ n ∂volume
  have hCA_pos : 0 < C_A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hKmax_pos : 0 < K_max := by positivity
  have hMbase_ge1 : 1 ≤ M_base := by
    have h1 : (1 : ℝ) ≤ K_max := by
      have ha : (1 : ℝ) ≤ max 1 ((4 : ℝ) ^ d * C_W) ^ n := one_le_pow₀ (le_max_left _ _)
      have hb : (1 : ℝ) ≤ ((112 : ℝ) ^ d) ^ n := one_le_pow₀ (one_le_pow₀ (by norm_num))
      calc (1 : ℝ) ≤ 2 * 1 * 1 := by norm_num
        _ ≤ 2 * max 1 ((4 : ℝ) ^ d * C_W) ^ n * ((112 : ℝ) ^ d) ^ n := by gcongr
    have h2 : (1 : ℝ) ≤ max 1 C_A := le_max_left _ _
    have h3 : (1 : ℝ) ≤ max 1 C_HL := le_max_left _ _
    have h4 : (1 : ℝ) ≤ max 1 p := le_max_left _ _
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ K_max * max 1 C_A * max 1 C_HL * max 1 p := by gcongr
  have hNfor_rpos : (0 : ℝ) < (N_for : ℝ) := Nat.cast_pos.mpr hNfor_pos
  have hNfor_ge1 : (1 : ℝ) ≤ (N_for : ℝ) := by exact_mod_cast hNfor_pos
  set r : ℕ := 1 + b_cnt + j_cnt
  have hr1 : 1 ≤ r := by omega
  have hrn : r ≤ n := by omega
  have hK_le : 2 * ((4 : ℝ) ^ d * C_W) ^ del_cnt * ((112 : ℝ) ^ d) ^ j_cnt ≤ K_max := by
    have h1 : ((4 : ℝ) ^ d * C_W) ^ del_cnt ≤ max 1 ((4 : ℝ) ^ d * C_W) ^ n := by
      calc ((4 : ℝ) ^ d * C_W) ^ del_cnt ≤ max 1 ((4 : ℝ) ^ d * C_W) ^ del_cnt :=
            pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
        _ ≤ max 1 ((4 : ℝ) ^ d * C_W) ^ n := pow_le_pow_right₀ (le_max_left _ _) (by omega)
    have h2 : ((112 : ℝ) ^ d) ^ j_cnt ≤ ((112 : ℝ) ^ d) ^ n :=
      pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
    simp only [K_max]; gcongr
  set θ_r : ℝ := ((r : ℝ) - 1) / ((n : ℝ) - 1)
  have hr1_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hrn_r : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hθr_nn : 0 ≤ θ_r := div_nonneg (by linarith) (by linarith)
  have hθr_le1 : θ_r ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hAr_bound : ∫⁻ x, Afn x ^ r ∂volume ≤
      ENNReal.ofReal (C_A * V * H ^ (((n : ℝ) - conjExp p) * θ_r)) := by
    have hA1' : ∫⁻ x, Afn x ∂volume ≤ ENNReal.ofReal (C_A * V) :=
      hA1.trans (ENNReal.ofReal_le_ofReal (by
        have : (3 : ℝ) ^ d * p ≤ C_A := le_max_left _ _
        nlinarith))
    have hAn' : ∫⁻ x, Afn x ^ n ∂volume ≤ ENNReal.ofReal (C_A * V * H ^ ((n : ℝ) - conjExp p)) :=
      hAn.trans (ENNReal.ofReal_le_ofReal (by
        have : C_D ≤ C_A := le_max_right _ _
        have hHnn : 0 ≤ H ^ ((n : ℝ) - conjExp p) := Real.rpow_nonneg (by linarith) _
        nlinarith [mul_nonneg (le_of_lt hV_pos) hHnn]))
    calc ∫⁻ x, Afn x ^ r ∂volume
        ≤ (∫⁻ x, Afn x ∂volume) ^ (1 - θ_r) * (∫⁻ x, Afn x ^ n ∂volume) ^ θ_r :=
          lintegral_rpow_interp_one_n hA_meas hr1 hrn hn2
      _ ≤ ENNReal.ofReal (C_A * V) ^ (1 - θ_r) *
          ENNReal.ofReal (C_A * V * H ^ ((n : ℝ) - conjExp p)) ^ θ_r := by gcongr
      _ = ENNReal.ofReal (C_A * V * H ^ (((n : ℝ) - conjExp p) * θ_r)) := by
          rw [ENNReal.ofReal_rpow_of_pos (mul_pos hCA_pos hV_pos),
              ENNReal.ofReal_rpow_of_pos (mul_pos (mul_pos hCA_pos hV_pos) (Real.rpow_pos_of_pos (by linarith) _)),
              ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (le_of_lt (mul_pos hCA_pos hV_pos)) (by positivity),
              ← Real.rpow_mul (by linarith), ← mul_assoc,
              ← Real.rpow_add (mul_pos hCA_pos hV_pos), sub_add_cancel, Real.rpow_one]
  by_cases hj0 : j_cnt = 0
  · have hr_eq : r = 1 + b_cnt := by omega
    simp only [hj0, pow_zero, mul_one]
    have hH_le : H ^ (((n : ℝ) - conjExp p) * θ_r) ≤ H ^ ((n : ℝ) - conjExp p) :=
      Real.rpow_le_rpow_of_exponent_le hH (by nlinarith)
    have hC_le : K_max * C_A ≤ C_each := by
      have h1 : K_max * C_A ≤ M_base := by
        have h1' : C_A ≤ max 1 C_A := le_max_right _ _
        have h2' : (1 : ℝ) ≤ max 1 C_HL := le_max_left _ _
        have h3' : (1 : ℝ) ≤ max 1 p := le_max_left _ _
        calc K_max * C_A = K_max * C_A * 1 * 1 := by ring
          _ ≤ K_max * max 1 C_A * max 1 C_HL * max 1 p := by gcongr
      have h2 : (1 : ℝ) ≤ (2 * (N_for : ℝ)) ^ n := one_le_pow₀ (by linarith)
      have h3 : M_base ≤ M_base ^ n := le_self_pow₀ hMbase_ge1 (by omega)
      calc K_max * C_A ≤ 1 * M_base := by linarith
        _ ≤ (2 * (N_for : ℝ)) ^ n * M_base ^ n := by gcongr
    calc ENNReal.ofReal (2 * ((4 : ℝ) ^ d * C_W) ^ del_cnt) * ∫⁻ x, Afn x ^ (1 + b_cnt)
        ≤ ENNReal.ofReal K_max * ENNReal.ofReal (C_A * V * H ^ (((n : ℝ) - conjExp p) * θ_r)) := by
          rw [← hr_eq]
          gcongr
          simpa only [hj0, pow_zero, mul_one] using hK_le
      _ = ENNReal.ofReal (K_max * C_A * V * H ^ (((n : ℝ) - conjExp p) * θ_r)) := by
          rw [← ENNReal.ofReal_mul (le_of_lt hKmax_pos)]; congr 1; ring
      _ ≤ ENNReal.ofReal (C_each * V * H ^ ((n : ℝ) - conjExp p)) := by
          apply ENNReal.ofReal_le_ofReal
          have hH_nn : 0 ≤ H ^ (((n : ℝ) - conjExp p) * θ_r) := Real.rpow_nonneg (by linarith) _
          calc K_max * C_A * V * H ^ (((n : ℝ) - conjExp p) * θ_r)
              ≤ C_each * V * H ^ (((n : ℝ) - conjExp p) * θ_r) := by gcongr
            _ ≤ C_each * V * H ^ ((n : ℝ) - conjExp p) := by gcongr
      _ ≤ ENNReal.ofReal (C_each * V * H ^ ((n : ℝ) - conjExp p)) +
            ENNReal.ofReal (1 / (2 * (N_for : ℝ))) * Z_int := le_self_add
  · have hr2 : 2 ≤ r := by omega
    have hb1_pos : (0 : ℝ) < (1 + b_cnt : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) b_cnt]
    have hj_pos : (0 : ℝ) < (j_cnt : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_cast : (r : ℝ) = (1 + b_cnt : ℝ) + (j_cnt : ℝ) := by
      have : r = (1 + b_cnt) + j_cnt := rfl
      exact_mod_cast this
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    set P_h : ℝ := (r : ℝ) / (1 + b_cnt : ℝ)
    set Q_h : ℝ := (r : ℝ) / (j_cnt : ℝ)
    have hconj_h : Real.HolderConjugate P_h Q_h := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hb1_pos).mpr (by linarith), ?_⟩
      simp only [P_h, Q_h, inv_div]; field_simp [ne_of_gt hr_pos]; linarith
    have hhol_f : ∫⁻ x, Afn x ^ (1 + b_cnt) * (cubeMaxOp d Zfn x) ^ j_cnt ≤
        (∫⁻ x, Afn x ^ r ∂volume) ^ ((1 + b_cnt : ℝ) / (r : ℝ)) *
        (∫⁻ x, (cubeMaxOp d Zfn x) ^ r ∂volume) ^ ((j_cnt : ℝ) / (r : ℝ)) := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj_h
        (f := fun x => Afn x ^ (1 + b_cnt))
        (g := fun x => (cubeMaxOp d Zfn x) ^ j_cnt)
        (hA_meas.pow_const _).aemeasurable
        ((measurable_cubeMaxOp d _).pow_const _).aemeasurable
      have h1 : ∀ x, (Afn x ^ (1 + b_cnt)) ^ P_h = Afn x ^ r := fun x => by
        rw [← ENNReal.rpow_natCast _ (1 + b_cnt), ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast _ r]
        congr 1; simp only [P_h]; push_cast; field_simp [ne_of_gt hb1_pos]
      have h2 : ∀ x, ((cubeMaxOp d Zfn x) ^ j_cnt) ^ Q_h = (cubeMaxOp d Zfn x) ^ r := fun x => by
        rw [← ENNReal.rpow_natCast _ j_cnt, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast _ r]
        congr 1; simp only [Q_h]; field_simp [ne_of_gt hj_pos]
      have h1P : 1 / P_h = (1 + b_cnt : ℝ) / (r : ℝ) := by simp only [P_h, one_div_div]
      have h1Q : 1 / Q_h = (j_cnt : ℝ) / (r : ℝ) := by simp only [Q_h, one_div_div]
      simpa only [Pi.mul_apply, h1, h2, h1P, h1Q] using h
    have hMZ_r : ∫⁻ x, (cubeMaxOp d Zfn x) ^ r ∂volume ≤
        ENNReal.ofReal (C_HL * (p * V) ^ (1 - θ_r)) * Z_int ^ θ_r := by
      calc ∫⁻ x, (cubeMaxOp d Zfn x) ^ r ∂volume
          ≤ ENNReal.ofReal C_HL * ∫⁻ x, Zfn x ^ r ∂volume := hHL_unif r hr2 hrn
        _ ≤ ENNReal.ofReal C_HL * ((∫⁻ x, Zfn x ∂volume) ^ (1 - θ_r) * Z_int ^ θ_r) := by
            gcongr; exact lintegral_rpow_interp_one_n hZ_meas hr1 hrn hn2
        _ ≤ ENNReal.ofReal C_HL * (ENNReal.ofReal (p * V) ^ (1 - θ_r) * Z_int ^ θ_r) := by gcongr
        _ = ENNReal.ofReal (C_HL * (p * V) ^ (1 - θ_r)) * Z_int ^ θ_r := by
            rw [ENNReal.ofReal_rpow_of_pos (mul_pos (by linarith) hV_pos), ← mul_assoc,
                ← ENNReal.ofReal_mul (by linarith)]
    set α : ℝ := θ_r * ((j_cnt : ℝ) / (r : ℝ))
    have hr2_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have hθr_pos : 0 < θ_r := div_pos (by linarith) (by linarith)
    have hα_pos : 0 < α := mul_pos hθr_pos (div_pos hj_pos hr_pos)
    have hα_le : α ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      have hj_le : (j_cnt : ℝ) ≤ (r : ℝ) - 1 := by linarith
      have h1 : (j_cnt : ℝ) / (r : ℝ) ≤ ((r : ℝ) - 1) / (r : ℝ) := by gcongr
      have h2 : ((r : ℝ) - 1) / (r : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) := by
        rw [div_le_div_iff₀ hr_pos (by positivity)]
        nlinarith
      calc α = θ_r * ((j_cnt : ℝ) / (r : ℝ)) := rfl
        _ ≤ 1 * ((j_cnt : ℝ) / (r : ℝ)) := by gcongr
        _ = (j_cnt : ℝ) / (r : ℝ) := one_mul _
        _ ≤ ((r : ℝ) - 1) / (r : ℝ) := h1
        _ ≤ ((n : ℝ) - 1) / (n : ℝ) := h2
    have hα_lt1 : α < 1 := lt_of_le_of_lt hα_le ((div_lt_one (by positivity)).mpr (by linarith))
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
    have h1α_ge : 1 / (n : ℝ) ≤ 1 - α := by
      have : 1 - ((n : ℝ) - 1) / (n : ℝ) = 1 / (n : ℝ) := by
        have : (n : ℝ) ≠ 0 := by positivity
        field_simp; ring
      linarith
    set X_val : ℝ := M_base * (V * H ^ ((n : ℝ) - conjExp p)) ^ (1 - α)
    have hX_bound : ENNReal.ofReal (2 * ((4 : ℝ) ^ d * C_W) ^ del_cnt * ((112 : ℝ) ^ d) ^ j_cnt) *
          ∫⁻ x, Afn x ^ (1 + b_cnt) * (cubeMaxOp d Zfn x) ^ j_cnt ≤
        ENNReal.ofReal X_val * Z_int ^ α := by
      calc ENNReal.ofReal (2 * ((4 : ℝ) ^ d * C_W) ^ del_cnt * ((112 : ℝ) ^ d) ^ j_cnt) *
            ∫⁻ x, Afn x ^ (1 + b_cnt) * (cubeMaxOp d Zfn x) ^ j_cnt
          ≤ ENNReal.ofReal K_max *
              (ENNReal.ofReal (C_A * V * H ^ (((n : ℝ) - conjExp p) * θ_r)) ^ ((1 + b_cnt : ℝ) / (r : ℝ)) *
               (ENNReal.ofReal (C_HL * (p * V) ^ (1 - θ_r)) * Z_int ^ θ_r) ^ ((j_cnt : ℝ) / (r : ℝ))) := by
            gcongr; exact hhol_f.trans (by gcongr)
        _ = ENNReal.ofReal (K_max *
              (C_A * V * H ^ (((n : ℝ) - conjExp p) * θ_r)) ^ ((1 + b_cnt : ℝ) / (r : ℝ)) *
              (C_HL * (p * V) ^ (1 - θ_r)) ^ ((j_cnt : ℝ) / (r : ℝ))) * Z_int ^ α := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                ENNReal.ofReal_rpow_of_pos (mul_pos (mul_pos hCA_pos hV_pos) (Real.rpow_pos_of_pos (by linarith) _)),
                ENNReal.ofReal_rpow_of_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (mul_pos (by linarith) hV_pos) _)),
                ← mul_assoc, ← mul_assoc,
                ← ENNReal.ofReal_mul (le_of_lt hKmax_pos),
                ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal X_val * Z_int ^ α := by
            gcongr
            have hbr_le1 : (1 + b_cnt : ℝ) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
            have hjr_le1 : (j_cnt : ℝ) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
            have hV_exp : (1 + b_cnt : ℝ) / (r : ℝ) + (1 - θ_r) * ((j_cnt : ℝ) / (r : ℝ)) = 1 - α := by
              simp only [α]; field_simp [ne_of_gt hr_pos]; linarith
            have hH_exp : ((n : ℝ) - conjExp p) * θ_r * ((1 + b_cnt : ℝ) / (r : ℝ)) ≤
                ((n : ℝ) - conjExp p) * (1 - α) := by
              have h1 : θ_r * ((1 + b_cnt : ℝ) / (r : ℝ)) ≤ 1 - α := by
                have hsum : θ_r * ((1 + b_cnt : ℝ) / (r : ℝ)) + α = θ_r := by
                  simp only [α]; field_simp [ne_of_gt hr_pos]; linarith
                linarith
              nlinarith
            have hA_fac : (C_A * V * H ^ (((n : ℝ) - conjExp p) * θ_r)) ^ ((1 + b_cnt : ℝ) / (r : ℝ)) =
                C_A ^ ((1 + b_cnt : ℝ) / (r : ℝ)) * V ^ ((1 + b_cnt : ℝ) / (r : ℝ)) *
                  H ^ (((n : ℝ) - conjExp p) * θ_r * ((1 + b_cnt : ℝ) / (r : ℝ))) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (le_of_lt hCA_pos) (le_of_lt hV_pos),
                  ← Real.rpow_mul (by linarith)]
            have hZ_fac : (C_HL * (p * V) ^ (1 - θ_r)) ^ ((j_cnt : ℝ) / (r : ℝ)) =
                C_HL ^ ((j_cnt : ℝ) / (r : ℝ)) * p ^ ((1 - θ_r) * ((j_cnt : ℝ) / (r : ℝ))) *
                  V ^ ((1 - θ_r) * ((j_cnt : ℝ) / (r : ℝ))) := by
              rw [Real.mul_rpow (by linarith) (by positivity),
                  Real.mul_rpow (by linarith) (le_of_lt hV_pos),
                  Real.mul_rpow (by positivity) (by positivity),
                  ← Real.rpow_mul (by linarith), ← Real.rpow_mul (le_of_lt hV_pos), mul_assoc]
            have hCA_le : C_A ^ ((1 + b_cnt : ℝ) / (r : ℝ)) ≤ max 1 C_A := by
              calc C_A ^ ((1 + b_cnt : ℝ) / (r : ℝ))
                  ≤ (max 1 C_A) ^ ((1 + b_cnt : ℝ) / (r : ℝ)) :=
                    Real.rpow_le_rpow (le_of_lt hCA_pos) (le_max_right _ _) (by positivity)
                _ ≤ (max 1 C_A) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hbr_le1
                _ = max 1 C_A := Real.rpow_one _
            have hCHL_le : C_HL ^ ((j_cnt : ℝ) / (r : ℝ)) ≤ max 1 C_HL := by
              calc C_HL ^ ((j_cnt : ℝ) / (r : ℝ))
                  ≤ (max 1 C_HL) ^ ((j_cnt : ℝ) / (r : ℝ)) :=
                    Real.rpow_le_rpow (by linarith) (le_max_right _ _) (by positivity)
                _ ≤ (max 1 C_HL) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hjr_le1
                _ = max 1 C_HL := Real.rpow_one _
            have hp_le : p ^ ((1 - θ_r) * ((j_cnt : ℝ) / (r : ℝ))) ≤ max 1 p := by
              have h1θ_nn : 0 ≤ 1 - θ_r := sub_nonneg.mpr hθr_le1
              have h1θ_le1 : 1 - θ_r ≤ 1 := by linarith
              have hjr_nn : 0 ≤ (j_cnt : ℝ) / (r : ℝ) := div_nonneg (le_of_lt hj_pos) (le_of_lt hr_pos)
              have hexp1 : (1 - θ_r) * ((j_cnt : ℝ) / (r : ℝ)) ≤ 1 := by
                calc (1 - θ_r) * ((j_cnt : ℝ) / (r : ℝ)) ≤ 1 * 1 := mul_le_mul h1θ_le1 hjr_le1 hjr_nn zero_le_one
                  _ = 1 := one_mul 1
              calc p ^ ((1 - θ_r) * ((j_cnt : ℝ) / (r : ℝ)))
                  ≤ (max 1 p) ^ ((1 - θ_r) * ((j_cnt : ℝ) / (r : ℝ))) :=
                    Real.rpow_le_rpow (by linarith) (le_max_right _ _) (mul_nonneg h1θ_nn hjr_nn)
                _ ≤ (max 1 p) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hexp1
                _ = max 1 p := Real.rpow_one _
            rw [hA_fac, hZ_fac]
            have hV_comb : V ^ ((1 + b_cnt : ℝ) / (r : ℝ)) * V ^ ((1 - θ_r) * ((j_cnt : ℝ) / (r : ℝ))) = V ^ (1 - α) := by
              rw [← Real.rpow_add hV_pos, hV_exp]
            have hH_comb : H ^ (((n : ℝ) - conjExp p) * θ_r * ((1 + b_cnt : ℝ) / (r : ℝ))) ≤
                (H ^ ((n : ℝ) - conjExp p)) ^ (1 - α) := by
              rw [← Real.rpow_mul (by linarith)]
              exact Real.rpow_le_rpow_of_exponent_le hH hH_exp
            calc K_max * (C_A ^ ((1 + b_cnt : ℝ) / (r : ℝ)) * V ^ ((1 + b_cnt : ℝ) / (r : ℝ)) *
                    H ^ (((n : ℝ) - conjExp p) * θ_r * ((1 + b_cnt : ℝ) / (r : ℝ)))) *
                  (C_HL ^ ((j_cnt : ℝ) / (r : ℝ)) * p ^ ((1 - θ_r) * ((j_cnt : ℝ) / (r : ℝ))) *
                    V ^ ((1 - θ_r) * ((j_cnt : ℝ) / (r : ℝ))))
                = (K_max * C_A ^ ((1 + b_cnt : ℝ) / (r : ℝ)) * C_HL ^ ((j_cnt : ℝ) / (r : ℝ)) *
                    p ^ ((1 - θ_r) * ((j_cnt : ℝ) / (r : ℝ)))) *
                  (V ^ ((1 + b_cnt : ℝ) / (r : ℝ)) * V ^ ((1 - θ_r) * ((j_cnt : ℝ) / (r : ℝ)))) *
                  H ^ (((n : ℝ) - conjExp p) * θ_r * ((1 + b_cnt : ℝ) / (r : ℝ))) := by ring
              _ ≤ M_base * V ^ (1 - α) * (H ^ ((n : ℝ) - conjExp p)) ^ (1 - α) := by
                  rw [hV_comb]
                  have hscal : K_max * C_A ^ ((1 + b_cnt : ℝ) / (r : ℝ)) * C_HL ^ ((j_cnt : ℝ) / (r : ℝ)) *
                      p ^ ((1 - θ_r) * ((j_cnt : ℝ) / (r : ℝ))) ≤ M_base := by
                    simp only [M_base]; gcongr
                  gcongr
              _ = X_val := by
                  dsimp only [X_val]
                  rw [Real.mul_rpow (le_of_lt hV_pos) (by positivity), mul_assoc]
    set ε : ℝ := 1 / (2 * (N_for : ℝ))
    have hε_pos : 0 < ε := one_div_pos.mpr (mul_pos (by norm_num) hNfor_rpos)
    have hyoung := ennreal_young_rpow hα_pos hα_lt1 hε_pos (ENNReal.ofReal X_val) Z_int
    refine hX_bound.trans (hyoung.trans (add_le_add ?_ le_rfl))
    have hX_pos : 0 < X_val := mul_pos (by linarith) (Real.rpow_pos_of_pos (mul_pos hV_pos (Real.rpow_pos_of_pos (by linarith) _)) _)
    rw [ENNReal.ofReal_rpow_of_pos hX_pos, ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hε_pos) _)]
    apply ENNReal.ofReal_le_ofReal
    have h1α_inv_le : 1 / (1 - α) ≤ (n : ℝ) := by
      rw [div_le_iff₀ h1α_pos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))).mp h1α_ge
      linarith
    have hα_ratio_le : α / (1 - α) ≤ (n : ℝ) := by
      have : α / (1 - α) ≤ 1 / (1 - α) := by gcongr
      linarith
    have hε_inv : ε ^ (-(α / (1 - α))) ≤ (2 * (N_for : ℝ)) ^ n := by
      have h2N_nn : 0 ≤ 2 * (N_for : ℝ) := by linarith
      have h1 : ε ^ (-(α / (1 - α))) = (2 * (N_for : ℝ)) ^ (α / (1 - α)) := by
        dsimp only [ε]
        rw [one_div, Real.inv_rpow h2N_nn, Real.rpow_neg h2N_nn, inv_inv]
      rw [h1, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hα_ratio_le
    have hM_pow : M_base ^ (1 / (1 - α)) ≤ M_base ^ n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hMbase_ge1 h1α_inv_le
    have hX_pow : X_val ^ (1 / (1 - α)) = M_base ^ (1 / (1 - α)) * (V * H ^ ((n : ℝ) - conjExp p)) := by
      dsimp only [X_val]
      rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt h1α_pos), Real.rpow_one]
    rw [hX_pow]
    calc ε ^ (-(α / (1 - α))) * (M_base ^ (1 / (1 - α)) * (V * H ^ ((n : ℝ) - conjExp p)))
        = (ε ^ (-(α / (1 - α))) * M_base ^ (1 / (1 - α))) * (V * H ^ ((n : ℝ) - conjExp p)) := by ring
      _ ≤ ((2 * (N_for : ℝ)) ^ n * M_base ^ n) * (V * H ^ ((n : ℝ) - conjExp p)) := by gcongr
      _ = C_each * V * H ^ ((n : ℝ) - conjExp p) := by simp only [C_each]; ring

end Moments

open LocalWeights Moments in
/-- **Theorem 7.3 (Positive moment estimate `(M)`).** -/
theorem thm_7_3_moment_estimate_proved
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2)
    (HL : HardyLittlewoodCubeBounds d)
    (p : ℝ) (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (hP : SatisfiesP d p seq)
    (C_W : ℝ) (hCW : 0 < C_W) :
    ∃ C_pn : ℝ, 0 < C_pn ∧
      ∀ (c : ZMod 2 × (Fin d → ZMod 4)) (F : Finset (IndexedCopy d))
        (blk : IndexedCopy d → Block d) (w : IndexedCopy d → ℝ)
        (E_B : Block d → Set (Euc d)) (H : ℝ),
        1 ≤ H →
        (∀ T ∈ F, InBlock T (blk T) ∧ (blk T).color = c) →
        (∀ T ∈ F, 0 ≤ w T) →
        (∀ B, MeasurableSet (E_B B)) →
        (∀ B₁ B₂, B₁ ≠ B₂ → Disjoint (E_B B₁) (E_B B₂)) →
        (∀ B, E_B B ⊆ {x : Euc d | ∀ i, B.D * (B.j i : ℝ) ≤ x i ∧ x i ≤ B.D * ((B.j i : ℝ) + 3)}) →
        (∀ B, ∑ T ∈ F.filter (fun T => blk T = B), w T = (volume (E_B B)).toReal) →
        (∀ T ∈ F, 0 < w T →
          ∑ k ∈ Finset.Icc 1 T.m, (2 : ℝ) ^ k *
            ∑ S ∈ F.filter (fun S =>
              IsCloseAt p (seq T.m T.hm).P0 (seq T.m T.hm).delta (blk T) k S T),
              (w S / S.T.L ^ d) ≤ C_W) →
        ∫⁻ x, ENNReal.ofReal (truncatedZ p seq F w H x) ^ (momentExp p) ≤
          ENNReal.ofReal (C_pn * (∑ T ∈ F, w T) *
            H ^ ((momentExp p : ℝ) - conjExp p)) := by
  set n : ℕ := momentExp p
  have hn3 : 3 ≤ n := momentExp_ge_three p
  have hn2 : 2 ≤ n := by omega
  have hnq : conjExp p < (n : ℝ) := momentExp_gt_conjExp hp
  obtain ⟨C_D, hCD_pos, hD⟩ := lem_7_2_profile_bound_proved d hd HL p hp
  -- Extract a single uniform `HL.strongLn` constant `C_HL ≥ 1` covering all `2 ≤ r ≤ n`!
  have hHL_exists : ∃ C_HL : ℝ, 1 ≤ C_HL ∧ ∀ r : ℕ, 2 ≤ r → r ≤ n →
      ∀ (f : Euc d → ℝ≥0∞), Measurable f →
        ∫⁻ z, (cubeMaxOp d f z) ^ r ∂volume ≤ ENNReal.ofReal C_HL * ∫⁻ x, (f x) ^ r ∂volume := by
    have hch : ∀ r : Finset.Icc 2 n, ∃ C : ℝ, 0 < C ∧ ∀ f, Measurable f →
        ∫⁻ z, (cubeMaxOp d f z) ^ r.1 ∂volume ≤ ENNReal.ofReal C * ∫⁻ x, (f x) ^ r.1 ∂volume :=
      fun r => HL.strongLn r.1 (Finset.mem_Icc.mp r.2).1
    let C_HL : ℝ := 1 + ∑ r : Finset.Icc 2 n, (hch r).choose
    refine ⟨C_HL, ?_, fun r hr2 hrn f hf => ?_⟩
    · have : 0 ≤ ∑ r : Finset.Icc 2 n, (hch r).choose :=
        Finset.sum_nonneg fun r _ => le_of_lt (hch r).choose_spec.1
      linarith
    · let r' : Finset.Icc 2 n := ⟨r, Finset.mem_Icc.mpr ⟨hr2, hrn⟩⟩
      have hle : (hch r').choose ≤ C_HL := by
        have h1 : (hch r').choose ≤ ∑ s : Finset.Icc 2 n, (hch s).choose :=
          Finset.single_le_sum (fun s _ => le_of_lt (hch s).choose_spec.1) (Finset.mem_univ r')
        linarith
      exact ((hch r').choose_spec.2 f hf).trans (by gcongr)
  obtain ⟨C_HL, hCHL_ge1, hHL_unif⟩ := hHL_exists
  -- Total count of forest configurations `(i_star, f)` depends ONLY on `n` (opaque to avoid `whnf`!)
  obtain ⟨N_for, hNfor_pos, hNfor_eq⟩ :
      ∃ N_for : ℕ, 0 < N_for ∧ N_for = ∑ i_star : Fin n, (validForestsOn i_star Finset.univ).card := by
    refine ⟨∑ i_star : Fin n, (validForestsOn i_star Finset.univ).card, ?_, rfl⟩
    have hi0 : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    have hge1 : 1 ≤ (validForestsOn (⟨0, by omega⟩ : Fin n) Finset.univ).card :=
      Finset.card_pos.mpr ⟨_, constForest_mem_validForestsOn _ _⟩
    have hle := Finset.single_le_sum (f := fun i_star : Fin n => (validForestsOn i_star Finset.univ).card)
      (fun _ _ => Nat.zero_le _) hi0
    omega
  -- Per-forest universal constant `C_for` (depends ONLY on `d, p, C_W, C_D, C_HL`)
  let C_A : ℝ := max ((3 : ℝ) ^ d * p) C_D
  have hCA_pos : 0 < C_A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let K_max : ℝ := 2 * max 1 ((4 : ℝ) ^ d * C_W) ^ n * ((112 : ℝ) ^ d) ^ n
  have hKmax_pos : 0 < K_max := by positivity
  -- Exponent `α_max := (n - 1) / n ∈ (0, 1)` bounds every `α = θ_r * j / r` from above!
  let M_base : ℝ := K_max * max 1 C_A * max 1 C_HL * max 1 p
  have hMbase_ge1 : 1 ≤ M_base := by
    have h1 : (1 : ℝ) ≤ K_max := by
      have ha : (1 : ℝ) ≤ max 1 ((4 : ℝ) ^ d * C_W) ^ n := one_le_pow₀ (le_max_left _ _)
      have hb : (1 : ℝ) ≤ ((112 : ℝ) ^ d) ^ n := one_le_pow₀ (one_le_pow₀ (by norm_num))
      calc (1 : ℝ) ≤ 2 * 1 * 1 := by norm_num
        _ ≤ 2 * max 1 ((4 : ℝ) ^ d * C_W) ^ n * ((112 : ℝ) ^ d) ^ n := by gcongr
    have h2 : (1 : ℝ) ≤ max 1 C_A := le_max_left _ _
    have h3 : (1 : ℝ) ≤ max 1 C_HL := le_max_left _ _
    have h4 : (1 : ℝ) ≤ max 1 p := le_max_left _ _
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ K_max * max 1 C_A * max 1 C_HL * max 1 p := by gcongr
  have hNfor_rpos : (0 : ℝ) < (N_for : ℝ) := Nat.cast_pos.mpr hNfor_pos
  have hNfor_ge1 : (1 : ℝ) ≤ (N_for : ℝ) := by exact_mod_cast hNfor_pos
  -- For any `0 < α ≤ (n - 1)/n`, `1 / (1 - α) ≤ n` and `α / (1 - α) ≤ n - 1`!
  -- Using `ε := 1 / (2 * N_for) ≤ 1`, `(ε)^{-α/(1 - α)} ≤ (2 * N_for)^n` and `M_base^{1/(1 - α)} ≤ M_base^n`!
  let C_each : ℝ := (2 * (N_for : ℝ)) ^ n * M_base ^ n
  let C_pn : ℝ := 2 * (N_for : ℝ) * C_each
  have hCeach_pos : 0 < C_each :=
    mul_pos (pow_pos (mul_pos (by norm_num) hNfor_rpos) n) (pow_pos (by linarith) n)
  have hCpn_pos : 0 < C_pn := mul_pos (mul_pos (by norm_num) hNfor_rpos) hCeach_pos
  refine ⟨C_pn, hCpn_pos, ?_⟩
  intro c F blk w E_B H hH hInC hw hEB_meas hEB_disj hEB_box hEB_sum hW
  set V := ∑ T ∈ F, w T
  have hV_nn : 0 ≤ V := Finset.sum_nonneg hw
  set Z_int : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (truncatedZ p seq F w H x) ^ n ∂volume
  -- Handle `V = 0` immediately!
  by_cases hV0 : V = 0
  · have hw0 : ∀ T ∈ F, w T = 0 := fun T hT =>
      (Finset.sum_eq_zero_iff_of_nonneg hw).mp hV0 T hT
    have hZ0 : ∀ x, truncatedZ p seq F w H x = 0 := fun x => by
      unfold truncatedZ; apply Finset.sum_eq_zero; intro T hT; simp [hw0 T hT]
    simp [Z_int, hZ0, show n ≠ 0 by omega]
  have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
  -- Step A: Show `Z_int < ⊤` (since `F` is finite, `truncatedZ` is bounded and compactly supported)!
  have hZ_lt_top : Z_int < ⊤ := by
    let M_Z : ℝ≥0∞ := ∑ T ∈ F, ENNReal.ofReal (w T / T.T.L ^ d) *
      ∑ t : Tile d p T.m, ENNReal.ofReal ((2 : ℝ) ^ T.m)
    let U_Z : Set (Euc d) := ⋃ T ∈ F, T.T.enclosingCube
    have hMZ_fin : M_Z < ⊤ := ENNReal.sum_lt_top.mpr fun T _ =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top)
    have hUZ_meas : MeasurableSet U_Z :=
      MeasurableSet.biUnion (Finset.countable_toSet _) fun T _ =>
        homothety_measurableSet_image T.T (isOpen_unitCube d).measurableSet
    have hUZ_fin : volume U_Z < ⊤ := by
      calc volume U_Z ≤ ∑ T ∈ F, volume T.T.enclosingCube := measure_biUnion_finset_le F _
        _ < ⊤ := ENNReal.sum_lt_top.mpr fun T _ => by
            unfold Homothety.enclosingCube
            rw [volume_homothety_image T.T, volume_unitCube, mul_one]
            exact ENNReal.ofReal_lt_top
    have hZ_le_ind : ∀ x, ENNReal.ofReal (truncatedZ p seq F w H x) ^ n ≤
        U_Z.indicator (fun _ => M_Z ^ n) x := by
      intro x
      by_cases hx : x ∈ U_Z
      · rw [Set.indicator_of_mem hx]
        gcongr
        unfold truncatedZ
        have hpush_le : ∀ (T : IndexedCopy d) (t : Tile d p T.m),
            (if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
              T.T.pushFn ((seq T.m T.hm).F T.m) x else 0) ≤ (2 : ℝ) ^ T.m := by
          intro T t
          split_ifs with hc
          · unfold Homothety.pushFn
            split_ifs with hQ
            · have hu_t : T.T.inv x ∈ t.toSet := by
                rcases hc.2 with ⟨u, hu, heq⟩
                rw [← heq, homothety_inv_apply T.T]; exact hu
              have hu_b := tile_toSet_subset_bandSet t hd hp hu_t
              rcases densityF_zero_or_pow hp (seq T.m T.hm).ω (Nat.le_of_lt_succ t.a.2) hu_b T.m le_rfl with h0 | hpow
              · rw [StageRealization.F, h0]; positivity
              · rw [StageRealization.F, hpow, Nat.max_eq_right (Nat.le_of_lt_succ t.a.2)]
            · positivity
          · positivity
        calc ENNReal.ofReal (∑ T ∈ F, (w T / T.T.L ^ d) *
                ∑ t : Tile d p T.m, if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
                  T.T.pushFn ((seq T.m T.hm).F T.m) x else 0)
            ≤ ENNReal.ofReal (∑ T ∈ F, (w T / T.T.L ^ d) * ∑ t : Tile d p T.m, (2 : ℝ) ^ T.m) := by
              apply ENNReal.ofReal_le_ofReal
              apply Finset.sum_le_sum; intro T hT
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hpush_le T t)
                (div_nonneg (hw T hT) (pow_nonneg (le_of_lt T.T.hL) d))
          _ = M_Z := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun T hT => mul_nonneg
                (div_nonneg (hw T hT) (pow_nonneg (le_of_lt T.T.hL) d))
                (Finset.sum_nonneg fun _ _ => by positivity))]
              apply Finset.sum_congr rfl; intro T hT
              rw [ENNReal.ofReal_mul (div_nonneg (hw T hT) (pow_nonneg (le_of_lt T.T.hL) d)),
                  ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      · rw [Set.indicator_of_notMem hx]
        have hZ0 : truncatedZ p seq F w H x = 0 := by
          unfold truncatedZ
          apply Finset.sum_eq_zero; intro T hT
          apply mul_eq_zero_of_right
          apply Finset.sum_eq_zero; intro t _
          refine ite_eq_right_iff.mpr fun ⟨_, him⟩ => False.elim (hx ?_)
          exact Set.mem_biUnion hT (Set.image_mono (tile_toSet_subset_unitCube t hd hp) him)
        rw [hZ0, ENNReal.ofReal_zero, zero_pow (by omega)]
    calc Z_int ≤ ∫⁻ x, U_Z.indicator (fun _ => M_Z ^ n) x ∂volume := lintegral_mono hZ_le_ind
      _ = M_Z ^ n * volume U_Z := by rw [lintegral_indicator hUZ_meas, setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top hMZ_fin) hUZ_fin
  -- Step B: Expand `Z_int` into the `n`-fold sum over positively weighted tuples `(T_tup, P_tup)`!
  let Fpos := {T // T ∈ F.filter (fun T => 0 < w T)}
  let eligible (T₀ : IndexedCopy d) (P₀ : Tile d p T₀.m) (T : IndexedCopy d) (P : Tile d p T.m) : Prop :=
    (2 : ℝ) ^ P.a.1 ≤ H ∧ P₀.scaledSide T₀.T ≤ P.scaledSide T.T ∧
    0 < volume (P.image T.T ∩ P₀.image T₀.T)
  have hZ_expand : Z_int ≤
      ∑ i_star : Fin n,
        ∑ T_tup : Fin n → Fpos,
          ∑ P_tup : (i : Fin n) → Tile d p (T_tup i).1.m,
            if (2 : ℝ) ^ (P_tup i_star).a.1 ≤ H ∧
               (∀ i, eligible (T_tup i_star).1 (P_tup i_star) (T_tup i).1 (P_tup i)) then
              (∏ i : Fin n, ENNReal.ofReal (w (T_tup i).1 / (T_tup i).1.T.L ^ d)) *
              ∫⁻ x in ⋂ i : Fin n, (P_tup i).image (T_tup i).1.T,
                ∏ i : Fin n, ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (T_tup i).1.m) x)
            else 0 := by
    let Pair := Σ T : Fpos, Tile d p T.1.m
    let termPair (q : Pair) (x : Euc d) : ℝ≥0∞ :=
      if (2 : ℝ) ^ q.2.a.1 ≤ H ∧ x ∈ q.2.image q.1.1.T then
        ENNReal.ofReal (w q.1.1 / q.1.1.T.L ^ d) *
          ENNReal.ofReal (q.1.1.T.pushFn ((seq q.1.1.m q.1.1.hm).F q.1.1.m) x)
      else 0
    have hZ_eq_pair : ∀ x : Euc d, ENNReal.ofReal (truncatedZ p seq F w H x) = ∑ q : Pair, termPair q x := by
      intro x
      have hpush_nn : ∀ (T : IndexedCopy d), 0 ≤ T.T.pushFn ((seq T.m T.hm).F T.m) x := fun T => by
        unfold Homothety.pushFn; split_ifs
        · exact densityF_nonneg p T.m (seq T.m T.hm).P0 (seq T.m T.hm).ω T.m _
        · exact le_rfl
      rw [Fintype.sum_sigma]
      unfold truncatedZ
      have hfilt_eq : (∑ T ∈ F, (w T / T.T.L ^ d) *
          ∑ t : Tile d p T.m, if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
            T.T.pushFn ((seq T.m T.hm).F T.m) x else 0) =
          ∑ T ∈ F.filter (fun T => 0 < w T), (w T / T.T.L ^ d) *
          ∑ t : Tile d p T.m, if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
            T.T.pushFn ((seq T.m T.hm).F T.m) x else 0 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ F)
        intro T hT hnot
        have hw0 : w T = 0 := by
          have := hw T hT
          simp only [Finset.mem_filter, hT, true_and, not_lt] at hnot
          linarith
        simp [hw0]
      rw [hfilt_eq, ← Finset.sum_coe_sort (F.filter (fun T => 0 < w T)) (fun T =>
        (w T / T.T.L ^ d) * ∑ t : Tile d p T.m, if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
          T.T.pushFn ((seq T.m T.hm).F T.m) x else 0)]
      change ENNReal.ofReal (∑ T : Fpos, _) = _
      rw [ENNReal.ofReal_sum_of_nonneg (fun T _ => mul_nonneg
        (div_nonneg (le_of_lt (Finset.mem_filter.mp (show T.1 ∈ F.filter (fun T => 0 < w T) from T.2)).2)
          (pow_nonneg (le_of_lt T.1.T.hL) d))
        (Finset.sum_nonneg fun t _ => by split_ifs; exact hpush_nn T.1; exact le_rfl))]
      apply Finset.sum_congr rfl; intro T _
      have hT_nn : 0 ≤ w T.1 / T.1.T.L ^ d :=
        div_nonneg (le_of_lt (Finset.mem_filter.mp (show T.1 ∈ F.filter (fun T => 0 < w T) from T.2)).2)
          (pow_nonneg (le_of_lt T.1.T.hL) d)
      rw [ENNReal.ofReal_mul hT_nn,
          ENNReal.ofReal_sum_of_nonneg (fun t _ => by split_ifs; exact hpush_nn T.1; exact le_rfl),
          Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      by_cases hc : (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.1.T <;> simp [termPair, hc]
    have hmeas_q : ∀ q : Pair, Measurable (termPair q) := fun q => by
      by_cases ha : (2 : ℝ) ^ q.2.a.1 ≤ H
      · have hmim : MeasurableSet (q.2.image q.1.1.T) := by
          rw [tile_image_eq_imageCorner q.2 hd hp q.1.1.T]; exact (isOpen_axisCube _ _).measurableSet
        have hmp : Measurable (fun x : Euc d => ENNReal.ofReal (q.1.1.T.pushFn ((seq q.1.1.m q.1.1.hm).F q.1.1.m) x)) := by
          unfold Homothety.pushFn
          exact (Measurable.ite ((isOpen_unitCube d).measurableSet.preimage (homothety_measurable_inv q.1.1.T))
            ((measurable_densityF hp (seq q.1.1.m q.1.1.hm).ω q.1.1.m le_rfl).comp (homothety_measurable_inv q.1.1.T))
            measurable_const).ennreal_ofReal
        have heq : termPair q = fun x => if x ∈ q.2.image q.1.1.T then
            ENNReal.ofReal (w q.1.1 / q.1.1.T.L ^ d) *
              ENNReal.ofReal (q.1.1.T.pushFn ((seq q.1.1.m q.1.1.hm).F q.1.1.m) x) else 0 := by
          ext x; simp [termPair, ha]
        rw [heq]; exact Measurable.ite hmim (measurable_const.mul hmp) measurable_const
      · have heq : termPair q = fun _ => 0 := by ext x; simp [termPair, ha]
        rw [heq]; exact measurable_const
    have hpow_expand : ∀ x : Euc d, ENNReal.ofReal (truncatedZ p seq F w H x) ^ n =
        ∑ q_tup : Fin n → Pair, ∏ i : Fin n, termPair (q_tup i) x := fun x => by
      rw [hZ_eq_pair x]
      calc (∑ q : Pair, termPair q x) ^ n
          = ∏ _i : Fin n, ∑ q : Pair, termPair q x := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∑ q_tup : Fin n → Pair, ∏ i : Fin n, termPair (q_tup i) x :=
            Fintype.prod_sum (fun (_ : Fin n) (q : Pair) => termPair q x)
    -- Map `q_tup : Fin n → Pair` back to `(T_tup, P_tup)` via `eSigmaPi`!
    let eAll : (Σ T_tup : Fin n → Fpos, (i : Fin n) → Tile d p (T_tup i).1.m) ≃ (Fin n → Pair) :=
      { toFun := fun ⟨T_tup, P_tup⟩ i => ⟨T_tup i, P_tup i⟩
        invFun := fun g => ⟨fun i => (g i).1, fun i => (g i).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    calc Z_int = ∫⁻ x, ∑ q_tup : Fin n → Pair, ∏ i : Fin n, termPair (q_tup i) x ∂volume :=
          lintegral_congr hpow_expand
      _ = ∑ q_tup : Fin n → Pair, ∫⁻ x, ∏ i : Fin n, termPair (q_tup i) x ∂volume :=
          lintegral_finsetSum Finset.univ (fun q_tup _ =>
            Finset.measurable_prod Finset.univ fun i _ => hmeas_q (q_tup i))
      _ ≤ ∑ q_tup : Fin n → Pair, ∑ i_star : Fin n,
            if (2 : ℝ) ^ (q_tup i_star).2.a.1 ≤ H ∧
               (∀ i, eligible (q_tup i_star).1.1 (q_tup i_star).2 (q_tup i).1.1 (q_tup i).2) then
              (∏ i : Fin n, ENNReal.ofReal (w (q_tup i).1.1 / (q_tup i).1.1.T.L ^ d)) *
              ∫⁻ x in ⋂ i : Fin n, (q_tup i).2.image (q_tup i).1.1.T,
                ∏ i : Fin n, ENNReal.ofReal
                  ((q_tup i).1.1.T.pushFn ((seq (q_tup i).1.1.m (q_tup i).1.1.hm).F (q_tup i).1.1.m) x)
            else 0 := by
          apply Finset.sum_le_sum; intro q_tup _
          by_cases hH_all : ∀ i : Fin n, (2 : ℝ) ^ (q_tup i).2.a.1 ≤ H
          · set J := ⋂ i : Fin n, (q_tup i).2.image (q_tup i).1.1.T
            have hmJ : MeasurableSet J := MeasurableSet.iInter fun i => by
              rw [tile_image_eq_imageCorner (q_tup i).2 hd hp (q_tup i).1.1.T]
              exact (isOpen_axisCube _ _).measurableSet
            have hint_eq : ∫⁻ x, ∏ i : Fin n, termPair (q_tup i) x ∂volume =
                (∏ i : Fin n, ENNReal.ofReal (w (q_tup i).1.1 / (q_tup i).1.1.T.L ^ d)) *
                ∫⁻ x in J, ∏ i : Fin n, ENNReal.ofReal
                  ((q_tup i).1.1.T.pushFn ((seq (q_tup i).1.1.m (q_tup i).1.1.hm).F (q_tup i).1.1.m) x) := by
              have hpw : ∀ x : Euc d, (∏ i : Fin n, termPair (q_tup i) x) =
                  J.indicator (fun x =>
                    (∏ i : Fin n, ENNReal.ofReal (w (q_tup i).1.1 / (q_tup i).1.1.T.L ^ d)) *
                    ∏ i : Fin n, ENNReal.ofReal
                      ((q_tup i).1.1.T.pushFn ((seq (q_tup i).1.1.m (q_tup i).1.1.hm).F (q_tup i).1.1.m) x)) x := by
                intro x
                by_cases hx : x ∈ J
                · rw [Set.indicator_of_mem hx, ← Finset.prod_mul_distrib]
                  apply Finset.prod_congr rfl; intro i _
                  have hxi : x ∈ (q_tup i).2.image (q_tup i).1.1.T := Set.mem_iInter.mp hx i
                  simp [termPair, hH_all i, hxi]
                · rw [Set.indicator_of_notMem hx]
                  have hnot : ∃ i : Fin n, x ∉ (q_tup i).2.image (q_tup i).1.1.T := by
                    by_contra hall; push Not at hall; exact hx (Set.mem_iInter.mpr hall)
                  obtain ⟨i₀, hi₀⟩ := hnot
                  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [termPair, hi₀])
              simp_rw [hpw]
              rw [lintegral_indicator hmJ, lintegral_const_mul _ (Finset.measurable_prod Finset.univ fun i _ => by
                unfold Homothety.pushFn
                exact (Measurable.ite ((isOpen_unitCube d).measurableSet.preimage (homothety_measurable_inv (q_tup i).1.1.T))
                  ((measurable_densityF hp (seq (q_tup i).1.1.m (q_tup i).1.1.hm).ω (q_tup i).1.1.m le_rfl).comp
                    (homothety_measurable_inv (q_tup i).1.1.T))
                  measurable_const).ennreal_ofReal)]
            rw [hint_eq]
            by_cases hJ0 : volume J = 0
            · rw [Measure.restrict_eq_zero.mpr hJ0, lintegral_zero_measure, mul_zero]; exact zero_le
            · have hJpos : 0 < volume J := pos_iff_ne_zero.mpr hJ0
              have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
              obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ
                (fun i : Fin n => (q_tup i).2.scaledSide (q_tup i).1.1.T) huniv_ne
              have hel_all : ∀ i : Fin n, eligible (q_tup i₀).1.1 (q_tup i₀).2 (q_tup i).1.1 (q_tup i).2 := fun i =>
                ⟨hH_all i, hi₀_min i (Finset.mem_univ i),
                 lt_of_lt_of_le hJpos (measure_mono (Set.subset_inter (Set.iInter_subset _ i) (Set.iInter_subset _ i₀)))⟩
              have hcond : (2 : ℝ) ^ (q_tup i₀).2.a.1 ≤ H ∧
                  (∀ i, eligible (q_tup i₀).1.1 (q_tup i₀).2 (q_tup i).1.1 (q_tup i).2) := ⟨hH_all i₀, hel_all⟩
              have hle_single := Finset.single_le_sum (f := fun i_star : Fin n =>
                if (2 : ℝ) ^ (q_tup i_star).2.a.1 ≤ H ∧
                   (∀ i, eligible (q_tup i_star).1.1 (q_tup i_star).2 (q_tup i).1.1 (q_tup i).2) then
                  (∏ i : Fin n, ENNReal.ofReal (w (q_tup i).1.1 / (q_tup i).1.1.T.L ^ d)) *
                  ∫⁻ x in J, ∏ i : Fin n, ENNReal.ofReal
                    ((q_tup i).1.1.T.pushFn ((seq (q_tup i).1.1.m (q_tup i).1.1.hm).F (q_tup i).1.1.m) x)
                else 0) (fun _ _ => zero_le) (Finset.mem_univ i₀)
              rwa [ite_eq_left_iff.mpr (fun h => absurd hcond h)] at hle_single
          · obtain ⟨i₀, hi₀⟩ := not_forall.mp hH_all
            have h0 : ∀ x, ∏ i : Fin n, termPair (q_tup i) x = 0 := fun x =>
              Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [termPair, hi₀])
            simp_rw [h0, lintegral_zero]; exact zero_le
      _ = ∑ i_star : Fin n, ∑ q_tup : Fin n → Pair, _ := Finset.sum_comm
      _ = ∑ i_star : Fin n, ∑ T_tup : Fin n → Fpos, ∑ P_tup : (i : Fin n) → Tile d p (T_tup i).1.m, _ := by
          apply Finset.sum_congr rfl; intro i_star _
          rw [← Equiv.sum_comp eAll, Fintype.sum_sigma]
          rfl
  -- Step C: Descending-level reduction on a single eligible tuple `(i_star, T_tup, P_tup)`!
  -- Proves `∫⁻ x in ⋂ i, P_i.image T_i, ∏ i, F_{m_i}^{T_i} ≤ ofReal 2 * ∑ f ∈ validForestsOn i_star univ, forestCore f`!
  have hdescend : ∀ (i_star : Fin n) (T_tup : Fin n → Fpos)
      (P_tup : (i : Fin n) → Tile d p (T_tup i).1.m),
      (2 : ℝ) ^ (P_tup i_star).a.1 ≤ H →
      (∀ i, eligible (T_tup i_star).1 (P_tup i_star) (T_tup i).1 (P_tup i)) →
      ∫⁻ x in ⋂ i : Fin n, (P_tup i).image (T_tup i).1.T,
          ∏ i : Fin n, ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (T_tup i).1.m) x) ≤
        ∑ f ∈ validForestsOn i_star Finset.univ,
          ENNReal.ofReal 2 *
          volume ((P_tup i_star).image (T_tup i_star).1.T) *
          ∏ i : Fin n,
            match f.1 i with
            | some j =>
                ENNReal.ofReal (∑ k ∈ (Finset.Icc 1 (T_tup i).1.m).filter (fun k =>
                  IsCloseAt p (seq (T_tup j).1.m (T_tup j).1.hm).P0
                    (seq (T_tup j).1.m (T_tup j).1.hm).delta (blk (T_tup j).1) k
                    (T_tup i).1 (T_tup j).1), (2 : ℝ) ^ k)
            | none =>
                if f.2 i = true then
                  ENNReal.ofReal ((112 : ℝ) ^ d) *
                    (⨆ (cI : Euc d) (_ : (P_tup i_star).image (T_tup i_star).1.T =
                        axisCube cI ((P_tup i_star).scaledSide (T_tup i_star).1.T)),
                      lavg d (concentricCube cI ((P_tup i_star).scaledSide (T_tup i_star).1.T) 7)
                        (fun y => ENNReal.ofReal
                          (if y ∈ (P_tup i).image (T_tup i).1.T then
                            (T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (T_tup i).1.m) y
                          else 0)))
                else
                  ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1) := by
    intro i_star T_tup P_tup hH_star helig_all
    set J := ⋂ i : Fin n, (P_tup i).image (T_tup i).1.T
    set cI := tile_imageCorner (P_tup i_star) (T_tup i_star).1.T
    set l := (P_tup i_star).scaledSide (T_tup i_star).1.T
    have hl_pos : 0 < l := mul_pos (T_tup i_star).1.T.hL (tileSide_pos hp (T_tup i_star).1.m (P_tup i_star).a.1)
    have hI_eq : (P_tup i_star).image (T_tup i_star).1.T = axisCube cI l :=
      tile_image_eq_imageCorner (P_tup i_star) hd hp (T_tup i_star).1.T
    have hvolI : volume ((P_tup i_star).image (T_tup i_star).1.T) = ENNReal.ofReal (l ^ d) := by
      rw [hI_eq, volume_axisCube _ (le_of_lt hl_pos)]
    -- Express `J` as an open `axisBox aJ bJ`!
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i_star, Finset.mem_univ _⟩
    let aJ : Euc d := fun ν => Finset.univ.sup' huniv_ne (fun i : Fin n => tile_imageCorner (P_tup i) (T_tup i).1.T ν)
    let bJ : Euc d := fun ν => Finset.univ.inf' huniv_ne
      (fun i : Fin n => tile_imageCorner (P_tup i) (T_tup i).1.T ν + (P_tup i).scaledSide (T_tup i).1.T)
    have hJ_eq_box : J = axisBox aJ bJ := by
      ext x
      simp only [J, axisBox, Set.mem_iInter, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo, aJ, bJ]
      constructor
      · intro hx ν
        refine ⟨(Finset.sup'_lt_iff huniv_ne).mpr fun i _ => ?_, (Finset.lt_inf'_iff huniv_ne).mpr fun i _ => ?_⟩
        · have hi := hx i
          rw [tile_image_eq_imageCorner (P_tup i) hd hp (T_tup i).1.T] at hi
          exact (hi ν (Set.mem_univ ν)).1
        · have hi := hx i
          rw [tile_image_eq_imageCorner (P_tup i) hd hp (T_tup i).1.T] at hi
          exact (hi ν (Set.mem_univ ν)).2
      · intro hx i
        rw [tile_image_eq_imageCorner (P_tup i) hd hp (T_tup i).1.T]
        intro ν _
        exact ⟨lt_of_le_of_lt (Finset.le_sup' (fun j => tile_imageCorner (P_tup j) (T_tup j).1.T ν) (Finset.mem_univ i)) (hx ν).1,
               lt_of_lt_of_le (hx ν).2 (Finset.inf'_le (fun j => tile_imageCorner (P_tup j) (T_tup j).1.T ν + (P_tup j).scaledSide (T_tup j).1.T) (Finset.mem_univ i))⟩
    have hbJ_sub_aJ : ∀ ν : Fin d, bJ ν - aJ ν ≤ l := fun ν => by
      have ha_ge : cI ν ≤ aJ ν := Finset.le_sup' (fun i => tile_imageCorner (P_tup i) (T_tup i).1.T ν) (Finset.mem_univ i_star)
      have hb_le : bJ ν ≤ cI ν + l := Finset.inf'_le (fun i => tile_imageCorner (P_tup i) (T_tup i).1.T ν + (P_tup i).scaledSide (T_tup i).1.T) (Finset.mem_univ i_star)
      linarith
    have hbox_sub : ∀ i : Fin n, axisBox aJ bJ ⊆ (P_tup i).image (T_tup i).1.T := fun i =>
      hJ_eq_box ▸ Set.iInter_subset _ i
    have hmJ : MeasurableSet J := by rw [hJ_eq_box]; exact (isOpen_axisBox aJ bJ).measurableSet
    have hl_le_L : ∀ i : Fin n, l ≤ (T_tup i).1.T.L := fun i => by
      have h1 : l ≤ (P_tup i).scaledSide (T_tup i).1.T := (helig_all i).2.1
      unfold Tile.scaledSide at h1
      have h2 : tileSide d p (T_tup i).1.m (P_tup i).a.1 ≤ 1 := tileSide_le_one hp (T_tup i).1.m (P_tup i).a.1
      nlinarith [(T_tup i).1.T.hL]
    -- Define the core factor for each forest `f` on any subset `S`
    let slotFac (f : (Fin n → Option (Fin n)) × (Fin n → Bool)) (i : Fin n) : ℝ≥0∞ :=
      match f.1 i with
      | some j =>
          ENNReal.ofReal (∑ k ∈ (Finset.Icc 1 (T_tup i).1.m).filter (fun k =>
            IsCloseAt p (seq (T_tup j).1.m (T_tup j).1.hm).P0
              (seq (T_tup j).1.m (T_tup j).1.hm).delta (blk (T_tup j).1) k
              (T_tup i).1 (T_tup j).1), (2 : ℝ) ^ k)
      | none =>
          if f.2 i = true then
            ENNReal.ofReal ((112 : ℝ) ^ d) *
              (⨆ (cI' : Euc d) (_ : (P_tup i_star).image (T_tup i_star).1.T = axisCube cI' l),
                lavg d (concentricCube cI' l 7)
                  (fun y => ENNReal.ofReal
                    (if y ∈ (P_tup i).image (T_tup i).1.T then
                      (T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (T_tup i).1.m) y
                    else 0)))
          else
            ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1)
    let sumF (S : Finset (Fin n)) : ℝ≥0∞ :=
      ∑ f ∈ validForestsOn i_star S, volume ((P_tup i_star).image (T_tup i_star).1.T) * ∏ i ∈ S, slotFac f i
    -- Helper: `volume I * ∏ i ∈ S, ofReal (2 ^ a_i) ≤ sumF S` (via `constForest`)
    have hconst_le : ∀ S : Finset (Fin n),
        volume ((P_tup i_star).image (T_tup i_star).1.T) *
          ∏ i ∈ S, ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1) ≤ sumF S := fun S => by
      have hmem := constForest_mem_validForestsOn i_star S
      have hsingle := Finset.single_le_sum
        (f := fun f => volume ((P_tup i_star).image (T_tup i_star).1.T) * ∏ i ∈ S, slotFac f i)
        (fun _ _ => zero_le) hmem
      simpa [sumF, slotFac] using hsingle
    -- Helper: constant-slot pullout `i₀ ∈ S, i₀ ≠ i_star`: `ofReal (2 ^ a_{i₀}) * sumF (S.erase i₀) ≤ sumF S`
    have hpull_const : ∀ (S : Finset (Fin n)) (i₀ : Fin n), i₀ ∈ S → i₀ ≠ i_star →
        ENNReal.ofReal ((2 : ℝ) ^ (P_tup i₀).a.1) * sumF (S.erase i₀) ≤ sumF S := by
      intro S i₀ hi₀ hne
      simp only [sumF, Finset.mul_sum]
      have hsub : validForestsOn i_star (S.erase i₀) ⊆ validForestsOn i_star S := by
        intro f hf
        have h := (Finset.mem_filter.mp hf).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        refine ⟨fun i hi => h.1 i (fun hm => hi (Finset.mem_of_mem_erase hm)),
          h.2.1, h.2.2.1, fun i hi j hfi => ?_, fun i hi hne' => ?_, h.2.2.2.2.2⟩
        · by_cases heq : i = i₀
          · subst heq; rw [(h.1 i (Finset.notMem_erase i S)).1] at hfi; exact absurd hfi (by simp)
          · exact Finset.mem_of_mem_erase (h.2.2.2.1 i (Finset.mem_erase.mpr ⟨heq, hi⟩) j hfi)
        · by_cases heq : i = i₀
          · subst heq; exact absurd (h.1 i (Finset.notMem_erase i S)).1 hne'
          · exact h.2.2.2.2.1 i (Finset.mem_erase.mpr ⟨heq, hi⟩) hne'
      refine (Finset.sum_le_sum fun f hf => le_of_eq ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zero_le)
      have h0 := (Finset.mem_filter.mp hf).2.1 i₀ (Finset.notMem_erase i₀ S)
      have hfac0 : slotFac f i₀ = ENNReal.ofReal ((2 : ℝ) ^ (P_tup i₀).a.1) := by
        simp [slotFac, h0.1, h0.2]
      rw [← Finset.mul_prod_erase S (slotFac f) hi₀, hfac0]; ring
    -- Helper: local-exit lift `i₀ ∈ S, i₀ ≠ i_star`: `localFac i₀ * sumF (S.erase i₀) ≤ sumF S`
    have hpull_local : ∀ (S : Finset (Fin n)) (i₀ : Fin n), i₀ ∈ S → i₀ ≠ i_star →
        (ENNReal.ofReal ((112 : ℝ) ^ d) *
          (⨆ (cI' : Euc d) (_ : (P_tup i_star).image (T_tup i_star).1.T = axisCube cI' l),
            lavg d (concentricCube cI' l 7)
              (fun y => ENNReal.ofReal
                (if y ∈ (P_tup i₀).image (T_tup i₀).1.T then
                  (T_tup i₀).1.T.pushFn ((seq (T_tup i₀).1.m (T_tup i₀).1.hm).F (T_tup i₀).1.m) y
                else 0)))) * sumF (S.erase i₀) ≤ sumF S := by
      intro S i₀ hi₀ hne
      let liftLoc : ((Fin n → Option (Fin n)) × (Fin n → Bool)) → ((Fin n → Option (Fin n)) × (Fin n → Bool)) :=
        fun f => (f.1, Function.update f.2 i₀ true)
      have hmaps : ∀ f ∈ validForestsOn i_star (S.erase i₀), liftLoc f ∈ validForestsOn i_star S := by
        intro f hf
        have h := (Finset.mem_filter.mp hf).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        refine ⟨fun i hi => ⟨(h.1 i (fun hm => hi (Finset.mem_of_mem_erase hm))).1, by
            have hni : i ≠ i₀ := fun heq => hi (heq ▸ hi₀)
            simp [liftLoc, Function.update, hni, (h.1 i (fun hm => hi (Finset.mem_of_mem_erase hm))).2]⟩,
          h.2.1, by simp [liftLoc, Function.update, hne.symm, h.2.2.1],
          fun i hi j hfi => ?_, fun i hi hne' => ?_, h.2.2.2.2.2⟩
        · by_cases heq : i = i₀
          · subst heq; rw [(h.1 i (Finset.notMem_erase i S)).1] at hfi; exact absurd hfi (by simp)
          · exact Finset.mem_of_mem_erase (h.2.2.2.1 i (Finset.mem_erase.mpr ⟨heq, hi⟩) j hfi)
        · by_cases heq : i = i₀
          · subst heq; exact absurd (h.1 i (Finset.notMem_erase i S)).1 hne'
          · simp [liftLoc, Function.update, heq, h.2.2.2.2.1 i (Finset.mem_erase.mpr ⟨heq, hi⟩) hne']
      have hinj : Set.InjOn liftLoc (validForestsOn i_star (S.erase i₀) : Set _) := by
        intro f₁ hf₁ f₂ hf₂ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        refine Prod.ext h1 (funext fun i => ?_)
        by_cases hi : i = i₀
        · subst hi
          exact ((Finset.mem_filter.mp hf₁).2.1 i (Finset.notMem_erase i S)).2.trans
            ((Finset.mem_filter.mp hf₂).2.1 i (Finset.notMem_erase i S)).2.symm
        · have := congrFun h2 i; simpa [Function.update, hi] using this
      simp only [sumF, Finset.mul_sum]
      calc ∑ f ∈ validForestsOn i_star (S.erase i₀), _
          = ∑ f ∈ validForestsOn i_star (S.erase i₀),
              volume ((P_tup i_star).image (T_tup i_star).1.T) * ∏ i ∈ S, slotFac (liftLoc f) i := by
            apply Finset.sum_congr rfl; intro f hf
            rw [← Finset.mul_prod_erase S (slotFac (liftLoc f)) hi₀]
            have h0 := (Finset.mem_filter.mp hf).2.1 i₀ (Finset.notMem_erase i₀ S)
            have hfac0 : slotFac (liftLoc f) i₀ =
                ENNReal.ofReal ((112 : ℝ) ^ d) *
                  (⨆ (cI' : Euc d) (_ : (P_tup i_star).image (T_tup i_star).1.T = axisCube cI' l),
                    lavg d (concentricCube cI' l 7)
                      (fun y => ENNReal.ofReal
                        (if y ∈ (P_tup i₀).image (T_tup i₀).1.T then
                          (T_tup i₀).1.T.pushFn ((seq (T_tup i₀).1.m (T_tup i₀).1.hm).F (T_tup i₀).1.m) y
                        else 0))) := by
              simp [slotFac, liftLoc, h0.1, Function.update]
            have hrest : ∏ i ∈ S.erase i₀, slotFac (liftLoc f) i = ∏ i ∈ S.erase i₀, slotFac f i := by
              apply Finset.prod_congr rfl; intro i hi
              have hni : i ≠ i₀ := Finset.ne_of_mem_erase hi
              simp only [slotFac, liftLoc, Function.update, hni, ↓reduceDIte]
            rw [hfac0, hrest]; ring
        _ = ∑ f ∈ (validForestsOn i_star (S.erase i₀)).image liftLoc,
              volume ((P_tup i_star).image (T_tup i_star).1.T) * ∏ i ∈ S, slotFac f i :=
            (Finset.sum_image (f := fun f => volume ((P_tup i_star).image (T_tup i_star).1.T) * ∏ i ∈ S, slotFac f i)
              fun f₁ hf₁ f₂ hf₂ heq => hinj hf₁ hf₂ heq).symm
        _ ≤ sumF S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => zero_le
    -- Helper: close-pair deletion lift `i₀ ∈ S, i₀ ≠ i_star, j₀ ∈ S.erase i₀`
    have hpull_del : ∀ (S : Finset (Fin n)) (i₀ j₀ : Fin n), i₀ ∈ S → i₀ ≠ i_star → j₀ ∈ S.erase i₀ →
        ENNReal.ofReal (∑ k ∈ (Finset.Icc 1 (T_tup i₀).1.m).filter (fun k =>
            IsCloseAt p (seq (T_tup j₀).1.m (T_tup j₀).1.hm).P0
              (seq (T_tup j₀).1.m (T_tup j₀).1.hm).delta (blk (T_tup j₀).1) k
              (T_tup i₀).1 (T_tup j₀).1), (2 : ℝ) ^ k) * sumF (S.erase i₀) ≤ sumF S := by
      intro S i₀ j₀ hi₀ hne hj₀
      have hj₀_ne : j₀ ≠ i₀ := Finset.ne_of_mem_erase hj₀
      let liftDel : ((Fin n → Option (Fin n)) × (Fin n → Bool)) → ((Fin n → Option (Fin n)) × (Fin n → Bool)) :=
        fun f => (Function.update f.1 i₀ (some j₀), f.2)
      have hmaps : ∀ f ∈ validForestsOn i_star (S.erase i₀), liftDel f ∈ validForestsOn i_star S := by
        intro f hf
        have h := (Finset.mem_filter.mp hf).2
        obtain ⟨rk, hrk⟩ := h.2.2.2.2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        refine ⟨fun i hi => ⟨by
            have hni : i ≠ i₀ := fun heq => hi (heq ▸ hi₀)
            simp [liftDel, Function.update, hni, (h.1 i (fun hm => hi (Finset.mem_of_mem_erase hm))).1],
            (h.1 i (fun hm => hi (Finset.mem_of_mem_erase hm))).2⟩,
          by simp [liftDel, Function.update, hne.symm, h.2.1], h.2.2.1,
          fun i hi j hfi => ?_, fun i hi hne' => ?_,
          ⟨fun i => if i = i₀ then Finset.univ.sup rk + 1 else rk i, fun i j hfi => ?_⟩⟩
        · by_cases heq : i = i₀
          · subst heq; simp only [liftDel, Function.update, ↓reduceDIte] at hfi
            have hjj : j = j₀ := Option.some.inj hfi.symm; subst hjj
            exact Finset.mem_of_mem_erase hj₀
          · simp only [liftDel, Function.update, heq, ↓reduceDIte] at hfi
            exact Finset.mem_of_mem_erase (h.2.2.2.1 i (Finset.mem_erase.mpr ⟨heq, hi⟩) j hfi)
        · by_cases heq : i = i₀
          · subst heq; exact (h.1 i (Finset.notMem_erase i S)).2
          · simp only [liftDel, Function.update, heq, ↓reduceDIte] at hne'
            exact h.2.2.2.2.1 i (Finset.mem_erase.mpr ⟨heq, hi⟩) hne'
        · by_cases heq : i = i₀
          · subst heq; simp only [liftDel, Function.update, ↓reduceDIte] at hfi
            have hjj : j = j₀ := Option.some.inj hfi.symm; subst j
            simp only [hj₀_ne, ↓reduceIte]
            have hle : rk j₀ ≤ Finset.univ.sup rk := Finset.le_sup (Finset.mem_univ j₀)
            omega
          · simp only [liftDel, Function.update, heq, ↓reduceDIte] at hfi
            have hi' : i ∈ S.erase i₀ := by
              by_contra hni; rw [(h.1 i hni).1] at hfi; exact absurd hfi (by simp)
            have hj' : j ∈ S.erase i₀ := h.2.2.2.1 i hi' j hfi
            have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj'
            simp only [heq, hj_ne, ↓reduceIte]
            exact hrk i j hfi
      have hinj : Set.InjOn liftDel (validForestsOn i_star (S.erase i₀) : Set _) := by
        intro f₁ hf₁ f₂ hf₂ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        refine Prod.ext (funext fun i => ?_) h2
        by_cases hi : i = i₀
        · subst hi
          exact ((Finset.mem_filter.mp hf₁).2.1 i (Finset.notMem_erase i S)).1.trans
            ((Finset.mem_filter.mp hf₂).2.1 i (Finset.notMem_erase i S)).1.symm
        · have := congrFun h1 i; simpa [Function.update, hi] using this
      simp only [sumF, Finset.mul_sum]
      calc ∑ f ∈ validForestsOn i_star (S.erase i₀), _
          = ∑ f ∈ validForestsOn i_star (S.erase i₀),
              volume ((P_tup i_star).image (T_tup i_star).1.T) * ∏ i ∈ S, slotFac (liftDel f) i := by
            apply Finset.sum_congr rfl; intro f hf
            rw [← Finset.mul_prod_erase S (slotFac (liftDel f)) hi₀]
            have hfac0 : slotFac (liftDel f) i₀ =
                ENNReal.ofReal (∑ k ∈ (Finset.Icc 1 (T_tup i₀).1.m).filter (fun k =>
                  IsCloseAt p (seq (T_tup j₀).1.m (T_tup j₀).1.hm).P0
                    (seq (T_tup j₀).1.m (T_tup j₀).1.hm).delta (blk (T_tup j₀).1) k
                    (T_tup i₀).1 (T_tup j₀).1), (2 : ℝ) ^ k) := by
              simp [slotFac, liftDel, Function.update]
            have hrest : ∏ i ∈ S.erase i₀, slotFac (liftDel f) i = ∏ i ∈ S.erase i₀, slotFac f i := by
              apply Finset.prod_congr rfl; intro i hi
              have hni : i ≠ i₀ := Finset.ne_of_mem_erase hi
              simp only [slotFac, liftDel, Function.update, hni, ↓reduceDIte]
            rw [hfac0, hrest]; ring
        _ = ∑ f ∈ (validForestsOn i_star (S.erase i₀)).image liftDel,
              volume ((P_tup i_star).image (T_tup i_star).1.T) * ∏ i ∈ S, slotFac f i :=
            (Finset.sum_image (f := fun f => volume ((P_tup i_star).image (T_tup i_star).1.T) * ∏ i ∈ S, slotFac f i)
              fun f₁ hf₁ f₂ hf₂ heq => hinj hf₁ hf₂ heq).symm
        _ ≤ sumF S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => zero_le
    -- Main strong induction on `M := S.card + ∑ i ∈ S, s i`!
    have hind : ∀ M : ℕ, ∀ (S : Finset (Fin n)) (s : Fin n → ℕ) (mc kc : ℕ),
        S.card + ∑ i ∈ S, s i = M →
        i_star ∈ S →
        (∀ i ∈ S, (P_tup i).a.1 ≤ s i ∧ s i ≤ (T_tup i).1.m) →
        (∀ i ∈ S, s i < (T_tup i).1.m →
          betaLevel p (T_tup i).1.m (seq (T_tup i).1.m (T_tup i).1.hm).P0 (s i + 1) * (T_tup i).1.T.L ≤ l) →
        (∀ i ∈ S, (P_tup i).a.1 < s i → (T_tup i).1.m < mc ∨ ((T_tup i).1.m = mc ∧ s i ≤ kc)) →
        ∫⁻ x in J, ∏ i ∈ S, ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x) ≤
          ENNReal.ofReal (errBudget mc kc) * sumF S := by
      intro M
      induction M using Nat.strongRecOn with
      | _ M ih =>
        intro S s mc kc hM hstar_S hs_bounds hs_beta hcap
        -- Helper: for any `i ∈ S` with `s i = (P_tup i).a.1`, the `i`-th factor is constant `2^{a_i}` on `J`!
        have hconst_on_J : ∀ i : Fin n, s i = (P_tup i).a.1 → ∀ x ∈ J,
            (T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x = (2 : ℝ) ^ (P_tup i).a.1 := by
          intro i hsi x hx
          have hxi : x ∈ (P_tup i).image (T_tup i).1.T := Set.mem_iInter.mp hx i
          rcases hxi with ⟨u, hu, heq⟩
          have hinv : (T_tup i).1.T.inv x = u := by rw [← heq, homothety_inv_apply (T_tup i).1.T]
          have huQ : u ∈ unitCube d := tile_toSet_subset_unitCube (P_tup i) hd hp hu
          have hub : u ∈ bandSet d p (T_tup i).1.m (P_tup i).a.1 := tile_toSet_subset_bandSet (P_tup i) hd hp hu
          simp only [Homothety.pushFn, hinv, huQ, ↓reduceIte, StageRealization.F, hsi]
          exact densityF_on_band_le hp (seq (T_tup i).1.m (T_tup i).1.hm).ω (Nat.le_of_lt_succ (P_tup i).a.2) hub _ le_rfl
        -- Step 0: If there is any `i₀ ∈ S.erase i_star` with `s i₀ = (P_tup i₀).a.1`, pull it out!
        by_cases hstep0 : ∃ i₀ ∈ S.erase i_star, s i₀ = (P_tup i₀).a.1
        · obtain ⟨i₀, hi₀_er, hsi₀⟩ := hstep0
          have hi₀_S : i₀ ∈ S := Finset.mem_of_mem_erase hi₀_er
          have hne : i₀ ≠ i_star := Finset.ne_of_mem_erase hi₀_er
          have hM' : (S.erase i₀).card + ∑ i ∈ S.erase i₀, s i < M := by
            have hc : (S.erase i₀).card + 1 = S.card := Finset.card_erase_add_one hi₀_S
            have hsum : ∑ i ∈ S.erase i₀, s i ≤ ∑ i ∈ S, s i :=
              Finset.sum_le_sum_of_subset (Finset.erase_subset i₀ S)
            omega
          have hsplit_int : ∫⁻ x in J, ∏ i ∈ S,
                ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x) =
              ENNReal.ofReal ((2 : ℝ) ^ (P_tup i₀).a.1) *
              ∫⁻ x in J, ∏ i ∈ S.erase i₀,
                ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x) := by
            have hm_rest : Measurable (fun x : Euc d => ∏ i ∈ S.erase i₀,
                ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x)) :=
              Finset.measurable_prod (S.erase i₀) fun i _ => by
                unfold Homothety.pushFn
                exact (Measurable.ite ((isOpen_unitCube d).measurableSet.preimage (homothety_measurable_inv (T_tup i).1.T))
                  ((measurable_densityF hp (seq (T_tup i).1.m (T_tup i).1.hm).ω (s i)
                    (hs_bounds i (Finset.mem_of_mem_erase (by assumption))).2).comp (homothety_measurable_inv (T_tup i).1.T))
                  measurable_const).ennreal_ofReal
            rw [← lintegral_const_mul _ hm_rest]
            refine setLIntegral_congr_fun hmJ fun x hx => ?_
            rw [← Finset.mul_prod_erase S _ hi₀_S, hconst_on_J i₀ hsi₀ x hx]
          rw [hsplit_int]
          have hih := ih _ hM' (S.erase i₀) s mc kc rfl
            (Finset.mem_erase.mpr ⟨hne.symm, hstar_S⟩)
            (fun i hi => hs_bounds i (Finset.mem_of_mem_erase hi))
            (fun i hi => hs_beta i (Finset.mem_of_mem_erase hi))
            (fun i hi => hcap i (Finset.mem_of_mem_erase hi))
          calc ENNReal.ofReal ((2 : ℝ) ^ (P_tup i₀).a.1) * ∫⁻ x in J, _
              ≤ ENNReal.ofReal ((2 : ℝ) ^ (P_tup i₀).a.1) * (ENNReal.ofReal (errBudget mc kc) * sumF (S.erase i₀)) := by
                gcongr
            _ = ENNReal.ofReal (errBudget mc kc) * (ENNReal.ofReal ((2 : ℝ) ^ (P_tup i₀).a.1) * sumF (S.erase i₀)) := by
                ring
            _ ≤ ENNReal.ofReal (errBudget mc kc) * sumF S := by gcongr; exact hpull_const S i₀ hi₀_S hne
        push Not at hstep0
        -- Now every `i ∈ S.erase i_star` has `(P_tup i).a.1 < s i`!
        -- Base case: if `∀ i ∈ S, s i = (P_tup i).a.1`, integrate constant on `J ⊆ I`!
        by_cases hbase : ∀ i ∈ S, s i = (P_tup i).a.1
        · have hcongr : ∫⁻ x in J, ∏ i ∈ S,
                ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x) =
              ∫⁻ _ in J, ∏ i ∈ S, ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1) :=
            setLIntegral_congr_fun hmJ fun x hx => Finset.prod_congr rfl fun i hi => by
              rw [hconst_on_J i (hbase i hi) x hx]
          rw [hcongr, setLIntegral_const, mul_comm]
          calc volume J * ∏ i ∈ S, ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1)
              ≤ volume ((P_tup i_star).image (T_tup i_star).1.T) * ∏ i ∈ S, ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1) := by
                gcongr; exact Set.iInter_subset _ i_star
            _ ≤ sumF S := hconst_le S
            _ = ENNReal.ofReal 1 * sumF S := by simp
            _ ≤ ENNReal.ofReal (errBudget mc kc) * sumF S := by gcongr; exact errBudget_ge_one mc kc
        -- Step 1: Coarse-grid localization via `lem_6_1_local_proved` if `∃ i₀ ∈ S` active with `l < β_{s i₀} L_{i₀}`!
        by_cases hstep1 : ∃ i₀ ∈ S, (P_tup i₀).a.1 < s i₀ ∧
            l < betaLevel p (T_tup i₀).1.m (seq (T_tup i₀).1.m (T_tup i₀).1.hm).P0 (s i₀) * (T_tup i₀).1.T.L
        · obtain ⟨i₀, hi₀_S, hact₀, hlt_beta⟩ := hstep1
          -- Show `i₀ ≠ i_star` automatically since `betaLevel * L_* < l`!
          have hne : i₀ ≠ i_star := by
            intro heq; subst heq
            have h1 := betaLevel_lt_tileSide (d := d) hp (P0 := (seq (T_tup i₀).1.m (T_tup i₀).1.hm).P0)
              (k := s i₀) (Nat.le_of_lt_succ (P_tup i₀).a.2)
            have h2 : betaLevel p (T_tup i₀).1.m (seq (T_tup i₀).1.m (T_tup i₀).1.hm).P0 (s i₀) * (T_tup i₀).1.T.L < l := by
              simp only [l, Tile.scaledSide]
              nlinarith [(T_tup i₀).1.T.hL]
            linarith
          have hM' : (S.erase i₀).card + ∑ i ∈ S.erase i₀, s i < M := by
            have hc : (S.erase i₀).card + 1 = S.card := Finset.card_erase_add_one hi₀_S
            have hsum : ∑ i ∈ S.erase i₀, s i ≤ ∑ i ∈ S, s i :=
              Finset.sum_le_sum_of_subset (Finset.erase_subset i₀ S)
            omega
          -- Apply `lem_6_1_local_proved` to bound `F_{s i₀}^{T_{i₀}}(x)` a.e. on `J ⊆ P_{i₀} ∩ I`!
          set Lfac := ENNReal.ofReal ((112 : ℝ) ^ d) *
            (⨆ (cI' : Euc d) (_ : (P_tup i_star).image (T_tup i_star).1.T = axisCube cI' l),
              lavg d (concentricCube cI' l 7)
                (fun y => ENNReal.ofReal
                  (if y ∈ (P_tup i₀).image (T_tup i₀).1.T then
                    (T_tup i₀).1.T.pushFn ((seq (T_tup i₀).1.m (T_tup i₀).1.hm).F (T_tup i₀).1.m) y
                  else 0)))
          have hloc_ae : ∀ᵐ x ∂(volume.restrict J),
              ENNReal.ofReal ((T_tup i₀).1.T.pushFn ((seq (T_tup i₀).1.m (T_tup i₀).1.hm).F (s i₀)) x) ≤ Lfac := by
            have hmeet0 : 0 < volume ((P_tup i₀).image (T_tup i₀).1.T ∩ axisCube cI l) := by
              rw [← hI_eq]; exact (helig_all i₀).2.2
            have h61 := lem_6_1_local_proved d hd p hp (T_tup i₀).1.m (T_tup i₀).1.hm
              (seq (T_tup i₀).1.m (T_tup i₀).1.hm) (T_tup i₀).1.T (P_tup i₀)
              cI l hl_pos hmeet0 (helig_all i₀).2.1 (s i₀) hact₀ (hs_bounds i₀ hi₀_S).2
              hlt_beta (hs_beta i₀ hi₀_S)
            have hJ_sub : J ⊆ (P_tup i₀).image (T_tup i₀).1.T ∩ axisCube cI l :=
              Set.subset_inter (Set.iInter_subset _ i₀) (hI_eq ▸ Set.iInter_subset _ i_star)
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hJ_sub h61] with x hx61
            refine hx61.trans ?_
            dsimp only [Lfac]; gcongr
            exact le_iSup_of_le cI (le_iSup_of_le hI_eq le_rfl)
          have hm_rest : Measurable (fun x : Euc d => ∏ i ∈ S.erase i₀,
              ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x)) :=
            Finset.measurable_prod (S.erase i₀) fun i _ => by
              unfold Homothety.pushFn
              exact (Measurable.ite ((isOpen_unitCube d).measurableSet.preimage (homothety_measurable_inv (T_tup i).1.T))
                ((measurable_densityF hp (seq (T_tup i).1.m (T_tup i).1.hm).ω (s i)
                  (hs_bounds i (Finset.mem_of_mem_erase (by assumption))).2).comp (homothety_measurable_inv (T_tup i).1.T))
                measurable_const).ennreal_ofReal
          have hpull_int : ∫⁻ x in J, ∏ i ∈ S,
                ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x) ≤
              Lfac * ∫⁻ x in J, ∏ i ∈ S.erase i₀,
                ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x) := by
            rw [← lintegral_const_mul _ hm_rest]
            refine lintegral_mono_ae ?_
            filter_upwards [hloc_ae] with x hx
            rw [← Finset.mul_prod_erase S _ hi₀_S]
            gcongr
          have hih := ih _ hM' (S.erase i₀) s mc kc rfl
            (Finset.mem_erase.mpr ⟨hne.symm, hstar_S⟩)
            (fun i hi => hs_bounds i (Finset.mem_of_mem_erase hi))
            (fun i hi => hs_beta i (Finset.mem_of_mem_erase hi))
            (fun i hi => hcap i (Finset.mem_of_mem_erase hi))
          calc ∫⁻ x in J, _
              ≤ Lfac * ∫⁻ x in J, _ := hpull_int
            _ ≤ Lfac * (ENNReal.ofReal (errBudget mc kc) * sumF (S.erase i₀)) := by gcongr
            _ = ENNReal.ofReal (errBudget mc kc) * (Lfac * sumF (S.erase i₀)) := by ring
            _ ≤ ENNReal.ofReal (errBudget mc kc) * sumF S := by gcongr; exact hpull_local S i₀ hi₀_S hne
        push Not at hstep1
        -- Pick lex-max `(m, k)` among active slots `Act := S.filter (fun i => (P_tup i).a.1 < s i)`!
        let Act : Finset (Fin n) := S.filter (fun i => (P_tup i).a.1 < s i)
        have hAct_ne : Act.Nonempty := by
          push Not at hbase
          obtain ⟨i, hiS, hne⟩ := hbase
          exact ⟨i, Finset.mem_filter.mpr ⟨hiS, lt_of_le_of_ne (hs_bounds i hiS).1 (Ne.symm hne)⟩⟩
        let m : ℕ := Act.sup' hAct_ne (fun i => (T_tup i).1.m)
        obtain ⟨i_m, hi_m_Act, hi_m_eq⟩ := Finset.exists_mem_eq_sup' hAct_ne (fun i => (T_tup i).1.m)
        have hm1 : 1 ≤ m := by rw [show m = (T_tup i_m).1.m from hi_m_eq]; exact (T_tup i_m).1.hm
        let Act_m : Finset (Fin n) := Act.filter (fun i => (T_tup i).1.m = m)
        have hActm_ne : Act_m.Nonempty := ⟨i_m, Finset.mem_filter.mpr ⟨hi_m_Act, hi_m_eq.symm⟩⟩
        let k : ℕ := Act_m.sup' hActm_ne s
        obtain ⟨i_mk, hi_mk_Actm, hi_mk_eq⟩ := Finset.exists_mem_eq_sup' hActm_ne s
        have hi_mk_Act : i_mk ∈ Act := (Finset.mem_filter.mp hi_mk_Actm).1
        have hi_mk_S : i_mk ∈ S := (Finset.mem_filter.mp hi_mk_Act).1
        have hi_mk_m : (T_tup i_mk).1.m = m := (Finset.mem_filter.mp hi_mk_Actm).2
        have hk1 : 1 ≤ k := by
          have := (Finset.mem_filter.mp hi_mk_Act).2; omega
        have hkm : k ≤ m := by
          have := (hs_bounds i_mk hi_mk_S).2; omega
        have hmk_le_cap : m < mc ∨ (m = mc ∧ k ≤ kc) := by
          have := hcap i_mk hi_mk_S (Finset.mem_filter.mp hi_mk_Act).2
          rwa [hi_mk_m, ← hi_mk_eq] at this
        let Top : Finset (Fin n) := S.filter (fun i => (T_tup i).1.m = m ∧ s i = k)
        -- Step 2: Check if there is a close pair among `Top`!
        by_cases hclose : ∃ i₁ ∈ Top, ∃ i₂ ∈ Top, i₁ ≠ i₂ ∧
            ∃ B₀ : Block d, B₀.m = m ∧
              IsCloseAt p (seq m hm1).P0 (seq m hm1).delta B₀ k (T_tup i₁).1 (T_tup i₂).1
        · obtain ⟨i₁, hi₁_T, i₂, hi₂_T, h12_ne, B₀, _, hcl⟩ := hclose
          -- Pick `(i_del, j_par)` from `{i₁, i₂}` with `i_del ≠ i_star`!
          have hex_del : ∃ i_del j_par : Fin n,
              i_del ∈ Top ∧ j_par ∈ Top ∧ i_del ≠ i_star ∧ i_del ≠ j_par ∧
              IsCloseAt p (seq m hm1).P0 (seq m hm1).delta B₀ k (T_tup i_del).1 (T_tup j_par).1 := by
            by_cases h1 : i₁ = i_star
            · refine ⟨i₂, i₁, hi₂_T, hi₁_T, fun h => h12_ne (h1.trans h.symm), h12_ne.symm, ?_⟩
              refine ⟨hcl.2.1, hcl.1, ?_⟩
              rcases hcl.2.2 with hk1' | ⟨hb, hL⟩
              · exact Or.inl hk1'
              · exact Or.inr ⟨fun ν => by rw [abs_sub_comm]; exact hb ν, by rw [abs_sub_comm]; exact hL⟩
            · exact ⟨i₁, i₂, hi₁_T, hi₂_T, h1, h12_ne, hcl⟩
          obtain ⟨i_del, j_par, hdel_T, hj_T, hdel_ne_star, hdel_ne_j, hcl_dj⟩ := hex_del
          have hdel_S : i_del ∈ S := (Finset.mem_filter.mp hdel_T).1
          have hj_S : j_par ∈ S := (Finset.mem_filter.mp hj_T).1
          have hdel_m : (T_tup i_del).1.m = m := (Finset.mem_filter.mp hdel_T).2.1
          have hdel_s : s i_del = k := (Finset.mem_filter.mp hdel_T).2.2
          have hj_m : (T_tup j_par).1.m = m := (Finset.mem_filter.mp hj_T).2.1
          -- Identify `B₀ = blk (T_tup j_par).1` via `inBlock_unique`!
          have hB₀_eq : B₀ = blk (T_tup j_par).1 :=
            inBlock_unique hcl_dj.2.1 (hInC (T_tup j_par).1 (Finset.mem_filter.mp (show (T_tup j_par).1 ∈ F.filter (fun T => 0 < w T) from (T_tup j_par).2)).1).1
          -- Hence `IsCloseAt` holds at `(seq (T_tup j_par).1.m _)` and `blk (T_tup j_par).1`!
          have hcl_blk : IsCloseAt p (seq (T_tup j_par).1.m (T_tup j_par).1.hm).P0
              (seq (T_tup j_par).1.m (T_tup j_par).1.hm).delta (blk (T_tup j_par).1) k
              (T_tup i_del).1 (T_tup j_par).1 := by
            rw [← hB₀_eq]
            have hcast : ∀ (m₁ m₂ : ℕ) (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂), m₁ = m₂ →
                IsCloseAt p (seq m₁ h₁).P0 (seq m₁ h₁).delta B₀ k (T_tup i_del).1 (T_tup j_par).1 →
                IsCloseAt p (seq m₂ h₂).P0 (seq m₂ h₂).delta B₀ k (T_tup i_del).1 (T_tup j_par).1 := by
              rintro m₁ _ h₁ h₂ rfl h; exact h
            exact hcast m (T_tup j_par).1.m hm1 (T_tup j_par).1.hm hj_m.symm hcl_dj
          -- Bound `F_k^{T_{i_del}}(x) ≤ 2^k ≤ ∑_{k' close} 2^{k'}` on `J`!
          have h2k_le : (2 : ℝ) ^ k ≤ ∑ k' ∈ (Finset.Icc 1 (T_tup i_del).1.m).filter (fun k' =>
              IsCloseAt p (seq (T_tup j_par).1.m (T_tup j_par).1.hm).P0
                (seq (T_tup j_par).1.m (T_tup j_par).1.hm).delta (blk (T_tup j_par).1) k'
                (T_tup i_del).1 (T_tup j_par).1), (2 : ℝ) ^ k' := by
            refine Finset.single_le_sum (fun _ _ => by positivity) ?_
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hdel_m ▸ hkm⟩, hcl_blk⟩
          have hpw_del : ∀ x ∈ J,
              ENNReal.ofReal ((T_tup i_del).1.T.pushFn ((seq (T_tup i_del).1.m (T_tup i_del).1.hm).F (s i_del)) x) ≤
              ENNReal.ofReal (∑ k' ∈ (Finset.Icc 1 (T_tup i_del).1.m).filter (fun k' =>
                IsCloseAt p (seq (T_tup j_par).1.m (T_tup j_par).1.hm).P0
                  (seq (T_tup j_par).1.m (T_tup j_par).1.hm).delta (blk (T_tup j_par).1) k'
                  (T_tup i_del).1 (T_tup j_par).1), (2 : ℝ) ^ k') := by
            intro x hx
            apply ENNReal.ofReal_le_ofReal
            refine LE.le.trans ?_ h2k_le
            have hxi : x ∈ (P_tup i_del).image (T_tup i_del).1.T := Set.mem_iInter.mp hx i_del
            rcases hxi with ⟨u, hu, heq⟩
            have hinv : (T_tup i_del).1.T.inv x = u := by rw [← heq, homothety_inv_apply (T_tup i_del).1.T]
            have huQ : u ∈ unitCube d := tile_toSet_subset_unitCube (P_tup i_del) hd hp hu
            have hub : u ∈ bandSet d p (T_tup i_del).1.m (P_tup i_del).a.1 := tile_toSet_subset_bandSet (P_tup i_del) hd hp hu
            simp only [Homothety.pushFn, hinv, huQ, ↓reduceIte, StageRealization.F]
            rcases densityF_zero_or_pow hp (seq (T_tup i_del).1.m (T_tup i_del).1.hm).ω
              (Nat.le_of_lt_succ (P_tup i_del).a.2) hub (s i_del) (hs_bounds i_del hdel_S).2 with h0 | hpow
            · rw [h0]; positivity
            · rw [hpow, Nat.max_eq_right (hs_bounds i_del hdel_S).1, hdel_s]
          have hM' : (S.erase i_del).card + ∑ i ∈ S.erase i_del, s i < M := by
            have hc : (S.erase i_del).card + 1 = S.card := Finset.card_erase_add_one hdel_S
            have hsum : ∑ i ∈ S.erase i_del, s i ≤ ∑ i ∈ S, s i :=
              Finset.sum_le_sum_of_subset (Finset.erase_subset i_del S)
            omega
          set Dfac := ENNReal.ofReal (∑ k' ∈ (Finset.Icc 1 (T_tup i_del).1.m).filter (fun k' =>
            IsCloseAt p (seq (T_tup j_par).1.m (T_tup j_par).1.hm).P0
              (seq (T_tup j_par).1.m (T_tup j_par).1.hm).delta (blk (T_tup j_par).1) k'
              (T_tup i_del).1 (T_tup j_par).1), (2 : ℝ) ^ k')
          have hm_rest : Measurable (fun x : Euc d => ∏ i ∈ S.erase i_del,
              ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x)) :=
            Finset.measurable_prod (S.erase i_del) fun i _ => by
              unfold Homothety.pushFn
              exact (Measurable.ite ((isOpen_unitCube d).measurableSet.preimage (homothety_measurable_inv (T_tup i).1.T))
                ((measurable_densityF hp (seq (T_tup i).1.m (T_tup i).1.hm).ω (s i)
                  (hs_bounds i (Finset.mem_of_mem_erase (by assumption))).2).comp (homothety_measurable_inv (T_tup i).1.T))
                measurable_const).ennreal_ofReal
          have hpull_int : ∫⁻ x in J, ∏ i ∈ S,
                ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x) ≤
              Dfac * ∫⁻ x in J, ∏ i ∈ S.erase i_del,
                ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x) := by
            rw [← lintegral_const_mul _ hm_rest]
            refine setLIntegral_mono' hmJ fun x hx => ?_
            rw [← Finset.mul_prod_erase S _ hdel_S]
            gcongr; exact hpw_del x hx
          have hih := ih _ hM' (S.erase i_del) s mc kc rfl
            (Finset.mem_erase.mpr ⟨hdel_ne_star.symm, hstar_S⟩)
            (fun i hi => hs_bounds i (Finset.mem_of_mem_erase hi))
            (fun i hi => hs_beta i (Finset.mem_of_mem_erase hi))
            (fun i hi => hcap i (Finset.mem_of_mem_erase hi))
          calc ∫⁻ x in J, _
              ≤ Dfac * ∫⁻ x in J, _ := hpull_int
            _ ≤ Dfac * (ENNReal.ofReal (errBudget mc kc) * sumF (S.erase i_del)) := by gcongr
            _ = ENNReal.ofReal (errBudget mc kc) * (Dfac * sumF (S.erase i_del)) := by ring
            _ ≤ ENNReal.ofReal (errBudget mc kc) * sumF S := by
                gcongr
                exact hpull_del S i_del j_par hdel_S hdel_ne_star (Finset.mem_erase.mpr ⟨hdel_ne_j.symm, hj_S⟩)
        -- Step 3: No close pairs in `Top` -> Apply `hP` (`SatisfiesP`)!
        push Not at hclose
        -- Define decreased depths `s_next` and strictly smaller lex-cap `(m', k')`!
        let m' : ℕ := if k = 1 then m - 1 else m
        let k' : ℕ := if k = 1 then m - 1 else k - 1
        have hstrict : m' < m ∨ (m' = m ∧ k' < k) := by
          by_cases hk_eq1 : k = 1
          · left; simp only [m', hk_eq1, ↓reduceIte]; omega
          · right; simp only [m', k', hk_eq1, ↓reduceIte, true_and]; omega
        let s_next : Fin n → ℕ := fun i => if i ∈ Act ∧ (T_tup i).1.m = m ∧ s i = k then k - 1 else s i
        have hs_next_bounds : ∀ i ∈ S, (P_tup i).a.1 ≤ s_next i ∧ s_next i ≤ (T_tup i).1.m := by
          intro i hiS
          simp only [s_next]
          split_ifs with hact
          · have hlt : (P_tup i).a.1 < s i := (Finset.mem_filter.mp hact.1).2
            omega
          · exact hs_bounds i hiS
        have hs_next_beta : ∀ i ∈ S, s_next i < (T_tup i).1.m →
            betaLevel p (T_tup i).1.m (seq (T_tup i).1.m (T_tup i).1.hm).P0 (s_next i + 1) * (T_tup i).1.T.L ≤ l := by
          intro i hiS hlt
          by_cases hact : i ∈ Act ∧ (T_tup i).1.m = m ∧ s i = k
          · have hsn : s_next i = k - 1 := by simp only [s_next, hact, and_self, ↓reduceIte]
            rw [hsn, Nat.sub_add_cancel hk1, ← hact.2.2]
            exact hstep1 i hiS (Finset.mem_filter.mp hact.1).2
          · have hsn : s_next i = s i := by simp only [s_next, hact, ↓reduceIte]
            rw [hsn] at hlt ⊢
            exact hs_beta i hiS hlt
        have hs_next_cap : ∀ i ∈ S, (P_tup i).a.1 < s_next i →
            (T_tup i).1.m < m' ∨ ((T_tup i).1.m = m' ∧ s_next i ≤ k') := by
          intro i hiS hlt_next
          have hi_Act : i ∈ Act := by
            have hle : s_next i ≤ s i := by simp only [s_next]; split_ifs <;> omega
            exact Finset.mem_filter.mpr ⟨hiS, lt_of_lt_of_le hlt_next hle⟩
          have hm_le : (T_tup i).1.m ≤ m := Finset.le_sup' (fun j => (T_tup j).1.m) hi_Act
          by_cases hm_lt : (T_tup i).1.m < m
          · by_cases hk_eq1 : k = 1
            · simp only [m', k', hk_eq1, ↓reduceIte]
              by_cases hm_eq : (T_tup i).1.m = m - 1
              · right; exact ⟨hm_eq, hm_eq ▸ (hs_next_bounds i hiS).2⟩
              · left; omega
            · left; simp only [m', hk_eq1, ↓reduceIte]; exact hm_lt
          · have hm_eq : (T_tup i).1.m = m := by omega
            have hi_Actm : i ∈ Act_m := Finset.mem_filter.mpr ⟨hi_Act, hm_eq⟩
            have hs_le : s i ≤ k := Finset.le_sup' s hi_Actm
            have hnext_le : s_next i ≤ k - 1 := by
              simp only [s_next]
              split_ifs with h
              · exact le_rfl
              · have : s i ≠ k := fun hsk => h ⟨hi_Act, hm_eq, hsk⟩
                omega
            by_cases hk_eq1 : k = 1
            · exfalso; have h0 : s_next i = 0 := by omega
              omega
            · right; simp only [m', k', hk_eq1, ↓reduceIte]; exact ⟨hm_eq, hnext_le⟩
        have hM_next : S.card + ∑ i ∈ S, s_next i < M := by
          have hle : ∀ i ∈ S, s_next i ≤ s i := fun i _ => by simp only [s_next]; split_ifs <;> omega
          have hlt_mk : s_next i_mk < s i_mk := by
            have h1 : i_mk ∈ Act ∧ (T_tup i_mk).1.m = m ∧ s i_mk = k := ⟨hi_mk_Act, hi_mk_m, hi_mk_eq.symm⟩
            simp only [s_next, h1, and_self, ↓reduceIte]; omega
          have hsum_lt : ∑ i ∈ S, s_next i < ∑ i ∈ S, s i :=
            Finset.sum_lt_sum hle ⟨i_mk, hi_mk_S, hlt_mk⟩
          omega
        -- Apply `hP` on the active subset `Act ⊆ S`!
        have hP_act : ∫⁻ x in J, ∏ i ∈ Act,
              ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x) ≤
            (∫⁻ x in J, ∏ i ∈ Act,
              ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s_next i)) x)) +
            ENNReal.ofReal (epsLevel m k * l ^ d) := by
          let eAct : Fin Act.card ≃ {i // i ∈ Act} := (Finset.equivFin Act).symm
          have hr_le : Act.card ≤ momentExp p := by
            calc Act.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
              _ = momentExp p := Fintype.card_fin n
          have hP_res := hP c Act.card hr_le m k hm1 hk1 hkm
            (fun r => (T_tup (eAct r).1).1)
            (fun r => blk (T_tup (eAct r).1).1)
            (fun r => s (eAct r).1)
            (fun r => P_tup (eAct r).1)
            aJ bJ l hl_pos
            (fun r => hInC (T_tup (eAct r).1).1
              (Finset.mem_filter.mp (show (T_tup (eAct r).1).1 ∈ F.filter (fun T => 0 < w T) from (T_tup (eAct r).1).2)).1)
            (fun r => Finset.le_sup' (fun j => (T_tup j).1.m) (eAct r).2)
            (fun r => (hs_bounds (eAct r).1 (Finset.mem_filter.mp (eAct r).2).1).2)
            (fun r hm_eq => Finset.le_sup' s (Finset.mem_filter.mpr ⟨(eAct r).2, hm_eq⟩))
            (fun r => hl_le_L (eAct r).1)
            hbJ_sub_aJ
            (fun r => hbox_sub (eAct r).1)
            (fun r hm_eq hs_eq => by
              have h1 := hstep1 (eAct r).1 (Finset.mem_filter.mp (eAct r).2).1 (Finset.mem_filter.mp (eAct r).2).2
              rw [hs_eq] at h1
              have hcast : ∀ (m₁ m₂ : ℕ) (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂), m₁ = m₂ →
                  betaLevel p m₁ (seq m₁ h₁).P0 k = betaLevel p m₂ (seq m₂ h₂).P0 k := by
                rintro m₁ _ h₁ h₂ rfl; rfl
              rw [hcast m (T_tup (eAct r).1).1.m hm1 (T_tup (eAct r).1).1.hm hm_eq.symm]
              exact h1)
            (fun r₁ r₂ hne hm1' hs1 hm2' hs2 B₀ hB₀m => by
              have hi₁_T : (eAct r₁).1 ∈ Top := Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp (eAct r₁).2).1, hm1', hs1⟩
              have hi₂_T : (eAct r₂).1 ∈ Top := Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp (eAct r₂).2).1, hm2', hs2⟩
              have hne' : (eAct r₁).1 ≠ (eAct r₂).1 := fun heq => hne (eAct.injective (Subtype.ext heq))
              exact hclose (eAct r₁).1 hi₁_T (eAct r₂).1 hi₂_T hne' B₀ hB₀m)
          -- Reindex `Fin Act.card` back to `Act` and `axisBox aJ bJ` back to `J`!
          have hprod_lhs : ∀ x, (∏ i ∈ Act,
                ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x)) =
              ∏ r : Fin Act.card,
                ENNReal.ofReal ((T_tup (eAct r).1).1.T.pushFn ((seq (T_tup (eAct r).1).1.m (T_tup (eAct r).1).1.hm).F (s (eAct r).1)) x) := fun x => by
            rw [← Finset.prod_coe_sort Act, ← Equiv.prod_comp eAct]
          have hprod_rhs : ∀ x, (∏ i ∈ Act,
                ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s_next i)) x)) =
              ∏ r : Fin Act.card,
                ENNReal.ofReal ((T_tup (eAct r).1).1.T.pushFn
                  ((seq (T_tup (eAct r).1).1.m (T_tup (eAct r).1).1.hm).F
                    (if (T_tup (eAct r).1).1.m = m ∧ s (eAct r).1 = k then k - 1 else s (eAct r).1)) x) := fun x => by
            rw [← Finset.prod_coe_sort Act, ← Equiv.prod_comp eAct]
            apply Finset.prod_congr rfl; intro r _
            simp only [s_next, (eAct r).2, true_and]
          rw [hJ_eq_box]
          simp_rw [hprod_lhs, hprod_rhs]
          exact hP_res
        -- Combine `hP_act` with the possibly-constant `i_star` factor and apply IH!
        have hstep3_S : ∫⁻ x in J, ∏ i ∈ S,
              ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x) ≤
            (∫⁻ x in J, ∏ i ∈ S,
              ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s_next i)) x)) +
            ENNReal.ofReal (epsLevel m k) * sumF S := by
          by_cases hstar_act : i_star ∈ Act
          · have hAct_eq : Act = S := by
              ext i; simp only [Act, Finset.mem_filter]
              constructor
              · exact fun h => h.1
              · intro hiS
                refine ⟨hiS, ?_⟩
                by_cases hst : i = i_star
                · subst hst; exact (Finset.mem_filter.mp hstar_act).2
                · exact lt_of_le_of_ne (hs_bounds i hiS).1 (Ne.symm (hstep0 i (Finset.mem_erase.mpr ⟨hst, hiS⟩)))
            rw [← hAct_eq]
            refine hP_act.trans (add_le_add le_rfl ?_)
            rw [ENNReal.ofReal_mul (by unfold epsLevel; positivity), ← hvolI]
            have h1_le : (1 : ℝ≥0∞) ≤ ∏ i ∈ Act, ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1) := by
              calc (1 : ℝ≥0∞) = ∏ _i ∈ Act, (1 : ℝ≥0∞) := by simp
                _ ≤ ∏ i ∈ Act, ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1) :=
                    Finset.prod_le_prod fun i _ => by
                      rw [← ENNReal.ofReal_one]
                      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
            calc ENNReal.ofReal (epsLevel m k) * volume ((P_tup i_star).image (T_tup i_star).1.T)
                = ENNReal.ofReal (epsLevel m k) * (volume ((P_tup i_star).image (T_tup i_star).1.T) * 1) := by ring
              _ ≤ ENNReal.ofReal (epsLevel m k) * (volume ((P_tup i_star).image (T_tup i_star).1.T) *
                    ∏ i ∈ Act, ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1)) := by gcongr
              _ ≤ ENNReal.ofReal (epsLevel m k) * sumF Act := by gcongr; exact hconst_le Act
          · -- `i_star ∉ Act`, so `s i_star = a_*` and `Act = S.erase i_star`!
            have hstar_s : s i_star = (P_tup i_star).a.1 := by
              have hle := (hs_bounds i_star hstar_S).1
              have hnot : ¬ (P_tup i_star).a.1 < s i_star := fun hlt =>
                hstar_act (Finset.mem_filter.mpr ⟨hstar_S, hlt⟩)
              omega
            have hstar_snext : s_next i_star = (P_tup i_star).a.1 := by
              simp [s_next, hstar_act, hstar_s]
            have hAct_eq : Act = S.erase i_star := by
              ext i; simp only [Act, Finset.mem_filter, Finset.mem_erase]
              constructor
              · intro ⟨hiS, hlt⟩
                exact ⟨fun heq => hstar_act (heq ▸ Finset.mem_filter.mpr ⟨hiS, hlt⟩), hiS⟩
              · intro ⟨hne, hiS⟩
                exact ⟨hiS, lt_of_le_of_ne (hs_bounds i hiS).1 (Ne.symm (hstep0 i (Finset.mem_erase.mpr ⟨hne, hiS⟩)))⟩
            have hm_act : ∀ (t : Fin n → ℕ), (∀ i ∈ Act, t i ≤ (T_tup i).1.m) →
                Measurable (fun x : Euc d => ∏ i ∈ Act,
                  ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (t i)) x)) :=
              fun t ht => Finset.measurable_prod Act fun i hi => by
                unfold Homothety.pushFn
                exact (Measurable.ite ((isOpen_unitCube d).measurableSet.preimage (homothety_measurable_inv (T_tup i).1.T))
                  ((measurable_densityF hp (seq (T_tup i).1.m (T_tup i).1.hm).ω (t i) (ht i hi)).comp
                    (homothety_measurable_inv (T_tup i).1.T))
                  measurable_const).ennreal_ofReal
            have hpull_s : ∫⁻ x in J, ∏ i ∈ S,
                  ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x) =
                ENNReal.ofReal ((2 : ℝ) ^ (P_tup i_star).a.1) *
                ∫⁻ x in J, ∏ i ∈ Act,
                  ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s i)) x) := by
              rw [← lintegral_const_mul _ (hm_act s fun i hi => (hs_bounds i (Finset.mem_filter.mp hi).1).2)]
              refine setLIntegral_congr_fun hmJ fun x hx => ?_
              rw [← Finset.mul_prod_erase S _ hstar_S, ← hAct_eq, hconst_on_J i_star hstar_s x hx]
            have hpull_sn : ∫⁻ x in J, ∏ i ∈ S,
                  ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s_next i)) x) =
                ENNReal.ofReal ((2 : ℝ) ^ (P_tup i_star).a.1) *
                ∫⁻ x in J, ∏ i ∈ Act,
                  ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (s_next i)) x) := by
              rw [← lintegral_const_mul _ (hm_act s_next fun i hi => (hs_next_bounds i (Finset.mem_filter.mp hi).1).2)]
              refine setLIntegral_congr_fun hmJ fun x hx => ?_
              rw [← Finset.mul_prod_erase S _ hstar_S, ← hAct_eq]
              have hst_eq : (T_tup i_star).1.T.pushFn ((seq (T_tup i_star).1.m (T_tup i_star).1.hm).F (s_next i_star)) x =
                  (2 : ℝ) ^ (P_tup i_star).a.1 := by
                conv_lhs => rw [hstar_snext, ← hstar_s]
                exact hconst_on_J i_star hstar_s x hx
              rw [hst_eq]
            have herr_star : ENNReal.ofReal ((2 : ℝ) ^ (P_tup i_star).a.1) * ENNReal.ofReal (epsLevel m k * l ^ d) ≤
                ENNReal.ofReal (epsLevel m k) * sumF S := by
              rw [ENNReal.ofReal_mul (by unfold epsLevel; positivity), ← hvolI]
              have h1_le : ENNReal.ofReal ((2 : ℝ) ^ (P_tup i_star).a.1) ≤
                  ∏ i ∈ S, ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1) := by
                rw [← Finset.mul_prod_erase S _ hstar_S]
                have hrest1 : (1 : ℝ≥0∞) ≤ ∏ i ∈ S.erase i_star, ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1) := by
                  calc (1 : ℝ≥0∞) = ∏ _i ∈ S.erase i_star, (1 : ℝ≥0∞) := by simp
                    _ ≤ ∏ i ∈ S.erase i_star, ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1) :=
                        Finset.prod_le_prod fun i _ => by
                          rw [← ENNReal.ofReal_one]
                          exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
                calc ENNReal.ofReal ((2 : ℝ) ^ (P_tup i_star).a.1)
                    = ENNReal.ofReal ((2 : ℝ) ^ (P_tup i_star).a.1) * 1 := (mul_one _).symm
                  _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (P_tup i_star).a.1) *
                        ∏ i ∈ S.erase i_star, ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1) := by gcongr
              calc ENNReal.ofReal ((2 : ℝ) ^ (P_tup i_star).a.1) *
                    (ENNReal.ofReal (epsLevel m k) * volume ((P_tup i_star).image (T_tup i_star).1.T))
                  = ENNReal.ofReal (epsLevel m k) *
                      (volume ((P_tup i_star).image (T_tup i_star).1.T) *
                        ENNReal.ofReal ((2 : ℝ) ^ (P_tup i_star).a.1)) := by ring
                _ ≤ ENNReal.ofReal (epsLevel m k) *
                      (volume ((P_tup i_star).image (T_tup i_star).1.T) *
                        ∏ i ∈ S, ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1)) := by gcongr
                _ ≤ ENNReal.ofReal (epsLevel m k) * sumF S := by gcongr; exact hconst_le S
            rw [hpull_s, hpull_sn]
            calc ENNReal.ofReal ((2 : ℝ) ^ (P_tup i_star).a.1) * ∫⁻ x in J, _
                ≤ ENNReal.ofReal ((2 : ℝ) ^ (P_tup i_star).a.1) *
                    ((∫⁻ x in J, _) + ENNReal.ofReal (epsLevel m k * l ^ d)) := by gcongr
              _ = ENNReal.ofReal ((2 : ℝ) ^ (P_tup i_star).a.1) * (∫⁻ x in J, _) +
                    ENNReal.ofReal ((2 : ℝ) ^ (P_tup i_star).a.1) * ENNReal.ofReal (epsLevel m k * l ^ d) := by
                  rw [mul_add]
              _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (P_tup i_star).a.1) * (∫⁻ x in J, _) +
                    ENNReal.ofReal (epsLevel m k) * sumF S := add_le_add le_rfl herr_star
        have hih := ih _ hM_next S s_next m' k' rfl hstar_S hs_next_bounds hs_next_beta hs_next_cap
        calc ∫⁻ x in J, _
            ≤ (∫⁻ x in J, _) + ENNReal.ofReal (epsLevel m k) * sumF S := hstep3_S
          _ ≤ ENNReal.ofReal (errBudget m' k') * sumF S + ENNReal.ofReal (epsLevel m k) * sumF S := by gcongr
          _ = ENNReal.ofReal (errBudget m' k' + epsLevel m k) * sumF S := by
              rw [← add_mul, ← ENNReal.ofReal_add (by linarith [errBudget_ge_one m' k']) (by unfold epsLevel; positivity)]
          _ ≤ ENNReal.ofReal (errBudget mc kc) * sumF S := by
              gcongr
              exact (errBudget_step_lex hm1 hk1 hkm hstrict).trans (errBudget_mono_lex hmk_le_cap)
    -- Apply `hind` at `S = Finset.univ`, `s = fun i => (T_tup i).1.m`, `mc = kc = max m_i`!
    let mc0 : ℕ := Finset.univ.sup (fun i : Fin n => (T_tup i).1.m)
    have htop := hind (Finset.univ.card + ∑ i : Fin n, (T_tup i).1.m) Finset.univ
      (fun i => (T_tup i).1.m) mc0 mc0 rfl (Finset.mem_univ _)
      (fun i _ => ⟨Nat.le_of_lt_succ (P_tup i).a.2, le_rfl⟩)
      (fun _ _ hlt => absurd hlt (lt_irrefl _))
      (fun i _ _ => by
        have hle : (T_tup i).1.m ≤ mc0 := Finset.le_sup (f := fun j : Fin n => (T_tup j).1.m) (Finset.mem_univ i)
        by_cases heq : (T_tup i).1.m = mc0
        · right; exact ⟨heq, le_of_eq heq⟩
        · left; omega)
    calc ∫⁻ x in J, _
        ≤ ENNReal.ofReal (errBudget mc0 mc0) * sumF Finset.univ := htop
      _ ≤ ENNReal.ofReal 2 * sumF Finset.univ := by gcongr; exact errBudget_le_two mc0 mc0
      _ = ∑ f ∈ validForestsOn i_star Finset.univ,
            ENNReal.ofReal 2 * volume ((P_tup i_star).image (T_tup i_star).1.T) * ∏ i : Fin n, slotFac f i := by
          simp only [sumF, Finset.mul_sum, mul_assoc]
  -- Step D: Combine `hZ_expand`, `hdescend`, and `lem_7_4_forest_proved`!
  have hforest_sum : Z_int ≤
      ∑ i_star : Fin n, ∑ f ∈ validForestsOn i_star Finset.univ,
        let b_cnt := (Finset.univ.filter (fun i : Fin n => i ≠ i_star ∧ f.1 i = none ∧ f.2 i = false)).card
        let j_cnt := (Finset.univ.filter (fun i : Fin n => i ≠ i_star ∧ f.1 i = none ∧ f.2 i = true)).card
        let del_cnt := (Finset.univ.filter (fun i : Fin n => (f.1 i).isSome)).card
        ENNReal.ofReal (2 * ((4 : ℝ) ^ d * C_W) ^ del_cnt * ((112 : ℝ) ^ d) ^ j_cnt) *
          ∫⁻ x, ENNReal.ofReal (profileA p F w H x) ^ (1 + b_cnt) *
            (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt := by
    refine hZ_expand.trans (Finset.sum_le_sum fun i_star _ => ?_)
    have hswap :
        (∑ T_tup : Fin n → Fpos, ∑ P_tup : (i : Fin n) → Tile d p (T_tup i).1.m,
          if (2 : ℝ) ^ (P_tup i_star).a.1 ≤ H ∧
             (∀ i, eligible (T_tup i_star).1 (P_tup i_star) (T_tup i).1 (P_tup i)) then
            (∏ i : Fin n, ENNReal.ofReal (w (T_tup i).1 / (T_tup i).1.T.L ^ d)) *
            ∫⁻ x in ⋂ i : Fin n, (P_tup i).image (T_tup i).1.T,
              ∏ i : Fin n, ENNReal.ofReal ((T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (T_tup i).1.m) x)
          else 0) ≤
        ∑ f ∈ validForestsOn i_star Finset.univ,
          ∑ T_tup : Fin n → Fpos, ∑ P_tup : (i : Fin n) → Tile d p (T_tup i).1.m,
            if (2 : ℝ) ^ (P_tup i_star).a.1 ≤ H ∧
               (∀ i, eligible (T_tup i_star).1 (P_tup i_star) (T_tup i).1 (P_tup i)) then
              ENNReal.ofReal 2 * volume ((P_tup i_star).image (T_tup i_star).1.T) *
              (∏ i : Fin n,
                ENNReal.ofReal (w (T_tup i).1 / (T_tup i).1.T.L ^ d) *
                match f.1 i with
                | some j =>
                    ENNReal.ofReal (∑ k ∈ (Finset.Icc 1 (T_tup i).1.m).filter (fun k =>
                      IsCloseAt p (seq (T_tup j).1.m (T_tup j).1.hm).P0
                        (seq (T_tup j).1.m (T_tup j).1.hm).delta (blk (T_tup j).1) k
                        (T_tup i).1 (T_tup j).1), (2 : ℝ) ^ k)
                | none =>
                    if f.2 i = true then
                      ENNReal.ofReal ((112 : ℝ) ^ d) *
                        (⨆ (cI : Euc d) (_ : (P_tup i_star).image (T_tup i_star).1.T =
                            axisCube cI ((P_tup i_star).scaledSide (T_tup i_star).1.T)),
                          lavg d (concentricCube cI ((P_tup i_star).scaledSide (T_tup i_star).1.T) 7)
                            (fun y => ENNReal.ofReal
                              (if y ∈ (P_tup i).image (T_tup i).1.T then
                                (T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (T_tup i).1.m) y
                              else 0)))
                    else
                      ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1))
            else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro T_tup _
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro P_tup _
      by_cases hc : (2 : ℝ) ^ (P_tup i_star).a.1 ≤ H ∧
          (∀ i, eligible (T_tup i_star).1 (P_tup i_star) (T_tup i).1 (P_tup i))
      · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
        have hstep := hdescend i_star T_tup P_tup hc.1 hc.2
        calc (∏ i : Fin n, ENNReal.ofReal (w (T_tup i).1 / (T_tup i).1.T.L ^ d)) * ∫⁻ x in _, _
            ≤ (∏ i : Fin n, ENNReal.ofReal (w (T_tup i).1 / (T_tup i).1.T.L ^ d)) *
                ∑ f ∈ validForestsOn i_star Finset.univ, _ := by gcongr
          _ = ∑ f ∈ validForestsOn i_star Finset.univ, _ := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro f _
              rw [ite_eq_left_iff.mpr (fun h => absurd hc h), Finset.prod_mul_distrib]
              ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]; exact zero_le
    refine hswap.trans (Finset.sum_le_sum fun f hf => ?_)
    have hvf := (Finset.mem_filter.mp hf).2
    have h74 := lem_7_4_forest_proved d hd p hp seq C_W hCW F blk w hw hW H hH
      i_star f.1 hvf.2.1 hvf.2.2.2.2.2 f.2 hvf.2.2.1 2 (by norm_num)
    refine (le_of_eq (Finset.sum_congr rfl fun T_tup _ => Finset.sum_congr rfl fun P_tup _ => ?_)).trans h74
    by_cases hc : (2 : ℝ) ^ (P_tup i_star).a.1 ≤ H ∧
        (∀ i, eligible (T_tup i_star).1 (P_tup i_star) (T_tup i).1 (P_tup i))
    · simp only [eligible] at hc ⊢
      rw [ite_eq_left_iff.mpr (fun h => absurd hc h), ite_eq_left_iff.mpr (fun h => absurd hc h)]
      congr 1
      apply Finset.prod_congr rfl; intro i _
      congr 1
      cases f.1 i with
      | some j => congr 1
      | none =>
        split_ifs
        · congr 1
        · rfl
    · simp only [eligible] at hc ⊢
      rw [ite_eq_right_iff.mpr (fun h => absurd h hc), ite_eq_right_iff.mpr (fun h => absurd h hc)]
  -- Step E: Bound each forest integral via `forest_young_bound`!
  have hA_bounds := hD F blk w E_B H hH (fun T hT => (hInC T hT).1) hw hEB_meas hEB_disj hEB_box hEB_sum
  have hZ1_bound := lintegral_truncatedZ_le hd hp seq F w hw H
  have hper_forest : ∀ (i_star : Fin n), ∀ f ∈ validForestsOn i_star Finset.univ,
      let b_cnt := (Finset.univ.filter (fun i : Fin n => i ≠ i_star ∧ f.1 i = none ∧ f.2 i = false)).card
      let j_cnt := (Finset.univ.filter (fun i : Fin n => i ≠ i_star ∧ f.1 i = none ∧ f.2 i = true)).card
      let del_cnt := (Finset.univ.filter (fun i : Fin n => (f.1 i).isSome)).card
      ENNReal.ofReal (2 * ((4 : ℝ) ^ d * C_W) ^ del_cnt * ((112 : ℝ) ^ d) ^ j_cnt) *
        ∫⁻ x, ENNReal.ofReal (profileA p F w H x) ^ (1 + b_cnt) *
          (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt ≤
      ENNReal.ofReal (C_each * V * H ^ ((n : ℝ) - conjExp p)) +
        ENNReal.ofReal (1 / (2 * (N_for : ℝ))) * Z_int := by
    intro i_star f hf b_cnt j_cnt del_cnt
    have hvf := (Finset.mem_filter.mp hf).2
    have hcnt_sum : 1 + b_cnt + j_cnt + del_cnt = n := by
      let S0 : Finset (Fin n) := {i_star}
      let S1 := Finset.univ.filter (fun i : Fin n => i ≠ i_star ∧ f.1 i = none ∧ f.2 i = false)
      let S2 := Finset.univ.filter (fun i : Fin n => i ≠ i_star ∧ f.1 i = none ∧ f.2 i = true)
      let S3 := Finset.univ.filter (fun i : Fin n => (f.1 i).isSome)
      have hunion : S0 ∪ S1 ∪ S2 ∪ S3 = Finset.univ := by
        ext i; simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        by_cases hst : i = i_star
        · left; left; left; exact hst
        · cases hpi : f.1 i
          · cases hli : f.2 i
            · left; left; right; exact ⟨hst, rfl, rfl⟩
            · left; right; exact ⟨hst, rfl, rfl⟩
          · right; simp
      have hd01 : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro i h0 h1
        simp only [S0, S1, Finset.mem_singleton, Finset.mem_filter] at h0 h1; exact h1.2.1 h0
      have hd012 : Disjoint (S0 ∪ S1) S2 := by
        rw [Finset.disjoint_left]; intro i h01 h2
        simp only [S0, S1, S2, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at h01 h2
        rcases h01 with rfl | ⟨_, _, _, hf0⟩
        · exact h2.2.1 rfl
        · rw [hf0] at h2; exact Bool.false_ne_true h2.2.2.2
      have hd0123 : Disjoint (S0 ∪ S1 ∪ S2) S3 := by
        rw [Finset.disjoint_left]; intro i h012 h3
        simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at h012 h3
        rcases h012 with (rfl | ⟨_, _, hnone, _⟩) | ⟨_, _, hnone, _⟩
        · simp [hvf.2.1] at h3
        · simp [hnone] at h3
        · simp [hnone] at h3
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
          Finset.card_union_of_disjoint hd01, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    exact forest_young_bound hp hn2 hnq hCW hCD_pos hCHL_ge1 hNfor_pos hV_pos hH
      (measurable_profileA p F w H).ennreal_ofReal
      (measurable_truncatedZ hp seq F w H).ennreal_ofReal
      (fun r hr2 hrn => hHL_unif r hr2 hrn _ (measurable_truncatedZ hp seq F w H).ennreal_ofReal)
      hA_bounds.1 hA_bounds.2 hZ1_bound hcnt_sum
  -- Step F: Sum `hper_forest` over all `N_for` pairs `(i_star, f)` and absorb `(1/2) * Z_int`!
  have hZ_half : Z_int ≤ ENNReal.ofReal ((N_for : ℝ) * C_each * V * H ^ ((n : ℝ) - conjExp p)) +
      ENNReal.ofReal (1 / 2) * Z_int := by
    calc Z_int ≤ ∑ i_star : Fin n, ∑ f ∈ validForestsOn i_star Finset.univ, _ := hforest_sum
      _ ≤ ∑ i_star : Fin n, ∑ _f ∈ validForestsOn i_star Finset.univ,
            (ENNReal.ofReal (C_each * V * H ^ ((n : ℝ) - conjExp p)) +
              ENNReal.ofReal (1 / (2 * (N_for : ℝ))) * Z_int) :=
          Finset.sum_le_sum fun i_star _ => Finset.sum_le_sum fun f hf => hper_forest i_star f hf
      _ = (N_for : ℝ≥0∞) * (ENNReal.ofReal (C_each * V * H ^ ((n : ℝ) - conjExp p)) +
            ENNReal.ofReal (1 / (2 * (N_for : ℝ))) * Z_int) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
          congr 1; rw [hNfor_eq, Nat.cast_sum]
      _ = ENNReal.ofReal ((N_for : ℝ) * C_each * V * H ^ ((n : ℝ) - conjExp p)) +
            ENNReal.ofReal (1 / 2) * Z_int := by
          rw [mul_add, ← mul_assoc]
          have hN_ofReal : (N_for : ℝ≥0∞) = ENNReal.ofReal (N_for : ℝ) := (ENNReal.ofReal_natCast N_for).symm
          rw [hN_ofReal, ← ENNReal.ofReal_mul (le_of_lt hNfor_rpos), ← ENNReal.ofReal_mul (le_of_lt hNfor_rpos)]
          congr 2
          · ring
          · field_simp [ne_of_gt hNfor_rpos]
  have hZ_split : Z_int = ENNReal.ofReal (1 / 2) * Z_int + ENNReal.ofReal (1 / 2) * Z_int := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hhalf_ne_top : ENNReal.ofReal (1 / 2) * Z_int ≠ ⊤ :=
    ne_of_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZ_lt_top)
  conv_lhs at hZ_half => rw [hZ_split]
  have hhalf_le : ENNReal.ofReal (1 / 2) * Z_int ≤
      ENNReal.ofReal ((N_for : ℝ) * C_each * V * H ^ ((n : ℝ) - conjExp p)) :=
    (ENNReal.add_le_add_iff_right hhalf_ne_top).mp hZ_half
  calc Z_int = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * Z_int) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ((N_for : ℝ) * C_each * V * H ^ ((n : ℝ) - conjExp p)) := by gcongr
    _ = ENNReal.ofReal (C_pn * V * H ^ ((n : ℝ) - conjExp p)) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; simp only [C_pn]; ring

end HaloDisproof
