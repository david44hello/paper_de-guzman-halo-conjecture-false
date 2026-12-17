/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import HaloDisproof.Defs.Construction
public import HaloDisproof.Defs.Analysis
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Proof of Lemma 4.2 (Lifting Lemma)

Pure Mathlib proof that shortening an occupied parameter tree at the first vertex with strictly
more than `2^{m+1}` occupied children satisfies `κ(T') ≤ 2 κ(T)`. -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open Finset
open scoped Classical

lemma rhoExp_mono (p : ℝ) (m P0 : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    rhoExp p m P0 k₁ ≤ rhoExp p m P0 k₂ := by
  unfold rhoExp
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · omega
  · have hpow : 8 ^ k₁ ≤ 8 ^ k₂ := Nat.pow_le_pow_right (by decide) h
    have hmul : P0 * 8 ^ k₁ ≤ P0 * 8 ^ k₂ := Nat.mul_le_mul_left P0 hpow
    omega

lemma meshRho_pos (p : ℝ) (m P0 k : ℕ) : 0 < meshRho p m P0 k := by
  unfold meshRho; positivity

private lemma floor_div_nat_eq {x : ℝ} {M : ℕ} (hM : 0 < M) :
    ⌊x / (M : ℝ)⌋ = ⌊x⌋ / (M : ℤ) := by
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMz : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  rw [Int.floor_eq_iff]
  have h1z : (⌊x⌋ / (M : ℤ)) * (M : ℤ) ≤ ⌊x⌋ := by
    have hq := Int.mul_ediv_add_emod ⌊x⌋ (M : ℤ)
    have hr := Int.emod_nonneg ⌊x⌋ hMz.ne'
    linarith
  have h2z : ⌊x⌋ + 1 ≤ (⌊x⌋ / (M : ℤ) + 1) * (M : ℤ) := by
    have hq := Int.mul_ediv_add_emod ⌊x⌋ (M : ℤ)
    have hr := Int.emod_lt_of_pos ⌊x⌋ hMz
    linarith
  have hfl := Int.floor_le x
  have hlt := Int.lt_floor_add_one x
  have h1r : ((⌊x⌋ / (M : ℤ) : ℤ) : ℝ) * (M : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h1z
  have h2r : (⌊x⌋ : ℝ) + 1 ≤ (((⌊x⌋ / (M : ℤ) : ℤ) : ℝ) + 1) * (M : ℝ) := by exact_mod_cast h2z
  constructor
  · rw [le_div_iff₀ hMr]; linarith
  · rw [div_lt_iff₀ hMr]; linarith

lemma paramCellIdx_nested {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (_hdelta : 0 < delta)
    (B : Block d) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {T₁ T₂ : IndexedCopy d}
    (heq : paramCellIdx p m P0 delta B k₂ T₁ = paramCellIdx p m P0 delta B k₂ T₂) :
    paramCellIdx p m P0 delta B k₁ T₁ = paramCellIdx p m P0 delta B k₁ T₂ := by
  set diff := rhoExp p m P0 k₂ - rhoExp p m P0 k₁
  set M : ℕ := 2 ^ diff
  have hM_pos : 0 < M := by positivity
  have hratio : delta * meshRho p m P0 k₁ = (M : ℝ) * (delta * meshRho p m P0 k₂) := by
    have hexp : rhoExp p m P0 k₁ + diff = rhoExp p m P0 k₂ :=
      Nat.add_sub_of_le (rhoExp_mono p m P0 hk)
    have h2 : meshRho p m P0 k₁ = (M : ℝ) * meshRho p m P0 k₂ := by
      unfold meshRho
      have hMcast : (M : ℝ) = (2 : ℝ) ^ (diff : ℤ) := by simp [M]
      rw [hMcast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    rw [h2]; ring
  have hdiv : ∀ u : ℝ,
      ⌊u / (delta * meshRho p m P0 k₁)⌋ = ⌊u / (delta * meshRho p m P0 k₂)⌋ / (M : ℤ) := by
    intro u
    rw [hratio, mul_comm (M : ℝ), ← div_div, floor_div_nat_eq hM_pos]
  simp only [paramCellIdx, Prod.mk.injEq] at heq ⊢
  constructor
  · ext i; rw [hdiv, hdiv, congrFun heq.1 i]
  · rw [hdiv, hdiv, heq.2]

lemma commonParamDepth_eq_iff {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (hdelta : 0 < delta)
    (B : Block d) (T₁ T₂ : IndexedCopy d) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    k ≤ commonParamDepth p m P0 delta B T₁ T₂ ↔
      paramCellIdx p m P0 delta B k T₁ = paramCellIdx p m P0 delta B k T₂ := by
  unfold commonParamDepth
  constructor
  · intro hle
    have hne : ((Finset.Icc 1 m).filter (fun j =>
        paramCellIdx p m P0 delta B j T₁ = paramCellIdx p m P0 delta B j T₂)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sup_empty] at hle
      change k ≤ 0 at hle
      omega
    obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    have hkj : k ≤ j := by simpa [hsup] using hle
    exact paramCellIdx_nested p m P0 delta hdelta B hkj hj.2
  · intro heq
    have hmem : k ∈ (Finset.Icc 1 m).filter (fun j =>
        paramCellIdx p m P0 delta B j T₁ = paramCellIdx p m P0 delta B j T₂) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hk1, hkm⟩, heq⟩
    exact Finset.le_sup (f := id) hmem

lemma commonParamDepth_le_m {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ)
    (B : Block d) (T₁ T₂ : IndexedCopy d) :
    commonParamDepth p m P0 delta B T₁ T₂ ≤ m := by
  unfold commonParamDepth
  refine Finset.sup_le ?_
  intro k hk
  rw [Finset.mem_filter, Finset.mem_Icc] at hk
  exact hk.1.2

lemma stopDepth_le_m {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ)
    (B : Block d) (F : Finset (IndexedCopy d)) (T : IndexedCopy d) :
    stopDepth p m P0 delta B F T ≤ m := by
  unfold stopDepth
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1
  · exact le_rfl

private lemma stopDepth_eq_of_same_cell {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (hdelta : 0 < delta)
    (B : Block d) (F : Finset (IndexedCopy d)) {T₁ T₂ : IndexedCopy d}
    (hcell : stopDepth p m P0 delta B F T₁ = 0 ∨
      paramCellIdx p m P0 delta B (stopDepth p m P0 delta B F T₁) T₁ =
      paramCellIdx p m P0 delta B (stopDepth p m P0 delta B F T₁) T₂) :
    stopDepth p m P0 delta B F T₁ = stopDepth p m P0 delta B F T₂ := by
  set j₁ := stopDepth p m P0 delta B F T₁ with hj₁_def
  have hpred : ∀ j ≤ j₁,
      (F.filter (fun S => j = 0 ∨ paramCellIdx p m P0 delta B j S = paramCellIdx p m P0 delta B j T₁)) =
      (F.filter (fun S => j = 0 ∨ paramCellIdx p m P0 delta B j S = paramCellIdx p m P0 delta B j T₂)) := by
    intro j hj
    ext S
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hSF, h⟩ <;> refine ⟨hSF, ?_⟩
    · rcases h with rfl | hEq
      · exact Or.inl rfl
      · rcases hcell with hj1_0 | hEq1
        · left; omega
        · right; rw [hEq, paramCellIdx_nested p m P0 delta hdelta B hj hEq1]
    · rcases h with rfl | hEq
      · exact Or.inl rfl
      · rcases hcell with hj1_0 | hEq1
        · left; omega
        · right; rw [hEq, (paramCellIdx_nested p m P0 delta hdelta B hj hEq1).symm]
  let P₁ : ℕ → Prop := fun j => j < m ∧ 2 ^ (m + 1) <
    ((F.filter (fun S => j = 0 ∨ paramCellIdx p m P0 delta B j S = paramCellIdx p m P0 delta B j T₁)).image
      (fun S => paramCellIdx p m P0 delta B (j + 1) S)).card
  let P₂ : ℕ → Prop := fun j => j < m ∧ 2 ^ (m + 1) <
    ((F.filter (fun S => j = 0 ∨ paramCellIdx p m P0 delta B j S = paramCellIdx p m P0 delta B j T₂)).image
      (fun S => paramCellIdx p m P0 delta B (j + 1) S)).card
  have hP_iff : ∀ j ≤ j₁, P₁ j ↔ P₂ j := fun j hj => by
    dsimp only [P₁, P₂]; rw [hpred j hj]
  have hmin1 : ∀ j < j₁, ¬ P₁ j := by
    intro j hj
    have hj1_unfold : j₁ = if h : ∃ k, P₁ k then Nat.find h else m := hj₁_def
    by_cases hex : ∃ k, P₁ k
    · simp only [hex, ↓reduceDIte] at hj1_unfold
      rw [hj1_unfold] at hj
      exact Nat.find_min hex hj
    · intro hcontr; exact hex ⟨j, hcontr⟩
  by_cases hex1 : ∃ k, P₁ k
  · have hj1_eq : j₁ = Nat.find hex1 := by
      rw [hj₁_def]; unfold stopDepth
      change (if h : ∃ k, P₁ k then Nat.find h else m) = Nat.find hex1
      simp only [hex1, ↓reduceDIte]
    have hP1_j1 : P₁ j₁ := hj1_eq ▸ Nat.find_spec hex1
    have hP2_j1 : P₂ j₁ := (hP_iff j₁ le_rfl).mp hP1_j1
    have hex2 : ∃ k, P₂ k := ⟨j₁, hP2_j1⟩
    have hj2_eq : stopDepth p m P0 delta B F T₂ = Nat.find hex2 := by
      unfold stopDepth
      change (if h : ∃ k, P₂ k then Nat.find h else m) = Nat.find hex2
      simp only [hex2, ↓reduceDIte]
    rw [hj2_eq]
    exact ((Nat.find_eq_iff hex2).mpr ⟨hP2_j1, fun j hj =>
      fun h2 => hmin1 j hj ((hP_iff j (le_of_lt hj)).mpr h2)⟩).symm
  · have hj1_eq : j₁ = m := by
      rw [hj₁_def]; unfold stopDepth
      change (if h : ∃ k, P₁ k then Nat.find h else m) = m
      simp only [hex1, ↓reduceDIte]
    have hno2 : ¬ ∃ k, P₂ k := by
      rintro ⟨k, hk⟩
      have hkm : k < j₁ := hj1_eq ▸ hk.1
      exact hmin1 k hkm ((hP_iff k (le_of_lt hkm)).mpr hk)
    rw [hj1_eq]
    unfold stopDepth
    change m = (if h : ∃ k, P₂ k then Nat.find h else m)
    simp only [hno2, ↓reduceDIte]

lemma treeEnergy_ge_one {α : Type*} (F : Finset α) (r : α → α → ℕ)
    (μ : α → ℝ) (hμ : IsProbOn F μ) :
    1 ≤ treeEnergy F r μ := by
  unfold treeEnergy
  calc (1 : ℝ) = (∑ v ∈ F, μ v) * (∑ w ∈ F, μ w) := by rw [hμ.2, mul_one]
    _ = ∑ v ∈ F, ∑ w ∈ F, μ v * μ w := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun v _ => Finset.mul_sum _ _ _)
    _ ≤ ∑ v ∈ F, ∑ w ∈ F, (2 : ℝ) ^ (r v w) * μ v * μ w := by
          refine Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun w hw => ?_))
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (r v w) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          have hnn : 0 ≤ μ v * μ w := mul_nonneg (hμ.1 v hv) (hμ.1 w hw)
          nlinarith

/-- Leaf-class key of a copy in the shortened tree. -/
private def leafKey {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (B : Block d)
    (F : Finset (IndexedCopy d)) (T : IndexedCopy d) : ℕ × Option ((Fin d → ℤ) × ℤ) :=
  let j := stopDepth p m P0 delta B F T
  if j = 0 then (0, none) else (j, some (paramCellIdx p m P0 delta B j T))

private lemma leafKey_fst {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (B : Block d)
    (F : Finset (IndexedCopy d)) (T : IndexedCopy d) :
    (leafKey p m P0 delta B F T).1 = stopDepth p m P0 delta B F T := by
  unfold leafKey; dsimp only; split_ifs with h <;> simp [h]

private lemma same_leafKey_spec {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (B : Block d)
    (F : Finset (IndexedCopy d)) {T₁ T₂ : IndexedCopy d}
    (h : leafKey p m P0 delta B F T₁ = leafKey p m P0 delta B F T₂) :
    stopDepth p m P0 delta B F T₁ = stopDepth p m P0 delta B F T₂ ∧
    (stopDepth p m P0 delta B F T₁ = 0 ∨
      paramCellIdx p m P0 delta B (stopDepth p m P0 delta B F T₁) T₁ =
      paramCellIdx p m P0 delta B (stopDepth p m P0 delta B F T₁) T₂) := by
  unfold leafKey at h; dsimp only at h
  split_ifs at h with h1 h2 h2
  · exact ⟨by omega, Or.inl h1⟩
  · simp at h
  · simp at h
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact ⟨h.1, Or.inr (by rw [← h.1] at h; exact h.2)⟩

private lemma diff_leafKey_depth {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (hdelta : 0 < delta)
    (B : Block d) (F : Finset (IndexedCopy d)) {T₁ T₂ : IndexedCopy d}
    (hne : leafKey p m P0 delta B F T₁ ≠ leafKey p m P0 delta B F T₂) :
    commonParamDepth p m P0 delta B T₁ T₂ <
      min (stopDepth p m P0 delta B F T₁) (stopDepth p m P0 delta B F T₂) ∧
    commonParamDepth p m P0 delta B T₁ T₂ = shortenedCommonDepth p m P0 delta B F T₁ T₂ := by
  set j₁ := stopDepth p m P0 delta B F T₁
  set j₂ := stopDepth p m P0 delta B F T₂
  have hlt : commonParamDepth p m P0 delta B T₁ T₂ < min j₁ j₂ := by
    by_contra hge
    push Not at hge
    by_cases h0 : min j₁ j₂ = 0
    · rcases le_total j₁ j₂ with hle | hle
      · have hj1 : stopDepth p m P0 delta B F T₁ = 0 := by omega
        have heq := stopDepth_eq_of_same_cell p m P0 delta hdelta B F (T₁ := T₁) (T₂ := T₂) (Or.inl hj1)
        apply hne; unfold leafKey; dsimp only; simp [hj1, ← heq]
      · have hj2 : stopDepth p m P0 delta B F T₂ = 0 := by omega
        have heq := stopDepth_eq_of_same_cell p m P0 delta hdelta B F (T₁ := T₂) (T₂ := T₁) (Or.inl hj2)
        apply hne; unfold leafKey; dsimp only; simp [hj2, ← heq]
    · have hmin_pos : 1 ≤ min j₁ j₂ := by omega
      have hmin_le_m : min j₁ j₂ ≤ m := le_trans (min_le_left _ _) (stopDepth_le_m p m P0 delta B F T₁)
      have hcell := (commonParamDepth_eq_iff p m P0 delta hdelta B T₁ T₂ hmin_pos hmin_le_m).mp hge
      rcases le_total j₁ j₂ with hle | hle
      · rw [min_eq_left hle] at hcell
        have heq := stopDepth_eq_of_same_cell p m P0 delta hdelta B F (Or.inr hcell)
        apply hne; unfold leafKey; dsimp only
        have hj10 : stopDepth p m P0 delta B F T₁ ≠ 0 := by omega
        have hj20 : stopDepth p m P0 delta B F T₂ ≠ 0 := by omega
        simp only [hj10, hj20, ↓reduceIte, Prod.mk.injEq, Option.some.injEq]
        exact ⟨heq, by rwa [← heq]⟩
      · rw [min_eq_right hle] at hcell
        have heq := stopDepth_eq_of_same_cell p m P0 delta hdelta B F (Or.inr hcell.symm)
        apply hne; unfold leafKey; dsimp only
        have hj10 : stopDepth p m P0 delta B F T₁ ≠ 0 := by omega
        have hj20 : stopDepth p m P0 delta B F T₂ ≠ 0 := by omega
        simp only [hj10, hj20, ↓reduceIte, Prod.mk.injEq, Option.some.injEq]
        exact ⟨heq.symm, by rwa [← heq]⟩
  refine ⟨hlt, ?_⟩
  unfold shortenedCommonDepth
  exact (min_eq_left (le_of_lt hlt)).symm

private lemma commonParamDepth_const_off {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (hdelta : 0 < delta)
    (B : Block d) (F : Finset (IndexedCopy d)) {T₁ T₁' T₂ T₂' : IndexedCopy d}
    (h1 : leafKey p m P0 delta B F T₁ = leafKey p m P0 delta B F T₁')
    (h2 : leafKey p m P0 delta B F T₂ = leafKey p m P0 delta B F T₂')
    (hne : leafKey p m P0 delta B F T₁ ≠ leafKey p m P0 delta B F T₂) :
    commonParamDepth p m P0 delta B T₁ T₂ = commonParamDepth p m P0 delta B T₁' T₂' := by
  have hle : ∀ {A A' C C'},
      leafKey p m P0 delta B F A = leafKey p m P0 delta B F A' →
      leafKey p m P0 delta B F C = leafKey p m P0 delta B F C' →
      leafKey p m P0 delta B F A ≠ leafKey p m P0 delta B F C →
      commonParamDepth p m P0 delta B A C ≤ commonParamDepth p m P0 delta B A' C' := by
    intro A A' C C' hA hC hneAC
    by_cases hr0 : commonParamDepth p m P0 delta B A C = 0
    · omega
    · have hr1 : 1 ≤ commonParamDepth p m P0 delta B A C := by omega
      have hrm : commonParamDepth p m P0 delta B A C ≤ m := commonParamDepth_le_m p m P0 delta B A C
      have hlt := (diff_leafKey_depth p m P0 delta hdelta B F hneAC).1
      have hltA : commonParamDepth p m P0 delta B A C ≤ stopDepth p m P0 delta B F A :=
        le_of_lt (lt_of_lt_of_le hlt (min_le_left _ _))
      have hltC : commonParamDepth p m P0 delta B A C ≤ stopDepth p m P0 delta B F C :=
        le_of_lt (lt_of_lt_of_le hlt (min_le_right _ _))
      have hAC := (commonParamDepth_eq_iff p m P0 delta hdelta B A C hr1 hrm).mp le_rfl
      have hAA' : paramCellIdx p m P0 delta B (commonParamDepth p m P0 delta B A C) A =
          paramCellIdx p m P0 delta B (commonParamDepth p m P0 delta B A C) A' := by
        rcases (same_leafKey_spec p m P0 delta B F hA).2 with h0 | hcell
        · omega
        · exact paramCellIdx_nested p m P0 delta hdelta B hltA hcell
      have hCC' : paramCellIdx p m P0 delta B (commonParamDepth p m P0 delta B A C) C =
          paramCellIdx p m P0 delta B (commonParamDepth p m P0 delta B A C) C' := by
        rcases (same_leafKey_spec p m P0 delta B F hC).2 with h0 | hcell
        · omega
        · exact paramCellIdx_nested p m P0 delta hdelta B hltC hcell
      exact (commonParamDepth_eq_iff p m P0 delta hdelta B A' C' hr1 hrm).mpr
        (hAA'.symm.trans (hAC.trans hCC'))
  exact le_antisymm (hle h1 h2 hne) (hle h1.symm h2.symm (by rwa [← h1, ← h2]))

/-- Core lifting step: for every probability `μ'` on `F`, there exists a probability `μ` on `F`
with `I(μ) ≤ 2 I'(μ')`. -/
private lemma exists_lifted_prob {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (hdelta : 0 < delta)
    (B : Block d) (F : Finset (IndexedCopy d))
    (μ' : IndexedCopy d → ℝ) (hμ' : IsProbOn F μ') :
    ∃ μ : IndexedCopy d → ℝ, IsProbOn F μ ∧
      treeEnergy F (commonParamDepth p m P0 delta B) μ ≤
        2 * treeEnergy F (shortenedCommonDepth p m P0 delta B F) μ' := by
  let lk := leafKey p m P0 delta B F
  let classes := F.image lk
  let cls (c : ℕ × Option ((Fin d → ℤ) × ℤ)) : Finset (IndexedCopy d) := F.filter (fun T => lk T = c)
  let childSet (c : ℕ × Option ((Fin d → ℤ) × ℤ)) : Finset ((Fin d → ℤ) × ℤ) :=
    (cls c).image (fun T => paramCellIdx p m P0 delta B (c.1 + 1) T)
  let repMap (c : ℕ × Option ((Fin d → ℤ) × ℤ)) (ch : (Fin d → ℤ) × ℤ) : IndexedCopy d :=
    if hch : ch ∈ childSet c then Classical.choose (Finset.mem_image.mp hch)
    else B.m |> fun _ => ⟨1, le_rfl, ⟨0, 1, one_pos⟩⟩
  let repSet (c : ℕ × Option ((Fin d → ℤ) × ℤ)) : Finset (IndexedCopy d) :=
    (childSet c).image (repMap c)
  let mass (c : ℕ × Option ((Fin d → ℤ) × ℤ)) : ℝ := ∑ T ∈ cls c, μ' T
  let μ : IndexedCopy d → ℝ := fun T =>
    let c := lk T
    if c.1 = m then μ' T
    else if T ∈ repSet c then mass c / ((childSet c).card : ℝ)
    else 0
  have hrep_mem : ∀ c ch, ch ∈ childSet c → repMap c ch ∈ cls c := by
    intro c ch hch; dsimp only [repMap]; simp only [hch, ↓reduceDIte]
    exact (Classical.choose_spec (Finset.mem_image.mp hch)).1
  have hrep_img : ∀ c ch, ch ∈ childSet c → paramCellIdx p m P0 delta B (c.1 + 1) (repMap c ch) = ch := by
    intro c ch hch; dsimp only [repMap]; simp only [hch, ↓reduceDIte]
    exact (Classical.choose_spec (Finset.mem_image.mp hch)).2
  have hrep_sub : ∀ c, repSet c ⊆ cls c := by
    intro c T hT
    rcases Finset.mem_image.mp hT with ⟨ch, hch, rfl⟩
    exact hrep_mem c ch hch
  have hrep_card : ∀ c, (repSet c).card = (childSet c).card := by
    intro c
    refine Finset.card_image_of_injOn ?_
    intro ch₁ h1 ch₂ h2 heq
    rw [← hrep_img c ch₁ h1, ← hrep_img c ch₂ h2, heq]
  have hchild_big : ∀ c ∈ classes, c.1 < m → 2 ^ (m + 1) < (childSet c).card := by
    intro c hc hcm
    rcases Finset.mem_image.mp hc with ⟨T, hTF, rfl⟩
    have hj_eq : (lk T).1 = stopDepth p m P0 delta B F T := leafKey_fst p m P0 delta B F T
    rw [hj_eq] at hcm
    have hex : ∃ j < m, 2 ^ (m + 1) <
        ((F.filter (fun S => j = 0 ∨ paramCellIdx p m P0 delta B j S = paramCellIdx p m P0 delta B j T)).image
          (fun S => paramCellIdx p m P0 delta B (j + 1) S)).card := by
      by_contra hno
      have hst : stopDepth p m P0 delta B F T = m := by
        unfold stopDepth; simp only [hno, ↓reduceDIte]
      omega
    have hj_find : stopDepth p m P0 delta B F T = Nat.find hex := by
      unfold stopDepth; simp only [hex, ↓reduceDIte]
    have hspec := (Nat.find_spec hex).2
    rw [← hj_find] at hspec
    have hcls_eq : cls (lk T) =
        F.filter (fun S => stopDepth p m P0 delta B F T = 0 ∨
          paramCellIdx p m P0 delta B (stopDepth p m P0 delta B F T) S =
          paramCellIdx p m P0 delta B (stopDepth p m P0 delta B F T) T) := by
      ext S; simp only [cls, Finset.mem_filter]
      constructor
      · rintro ⟨hSF, hkey⟩
        refine ⟨hSF, (same_leafKey_spec p m P0 delta B F hkey.symm).2.imp id Eq.symm⟩
      · rintro ⟨hSF, hcell⟩
        refine ⟨hSF, ?_⟩
        have hst := stopDepth_eq_of_same_cell p m P0 delta hdelta B F (hcell.imp id Eq.symm)
        dsimp only [lk]; unfold leafKey; dsimp only
        by_cases h0 : stopDepth p m P0 delta B F T = 0
        · simp [h0, ← hst]
        · have h0' : stopDepth p m P0 delta B F S ≠ 0 := by omega
          simp only [h0, h0', ↓reduceIte, Prod.mk.injEq, Option.some.injEq]
          exact ⟨hst.symm, by rcases hcell with h | hEq; exact absurd h h0; rwa [← hst]⟩
    change 2 ^ (m + 1) < ((cls (lk T)).image (fun S => paramCellIdx p m P0 delta B ((lk T).1 + 1) S)).card
    rw [hj_eq, hcls_eq]; exact hspec
  have hcls_sum_μ : ∀ c ∈ classes, ∑ T ∈ cls c, μ T = mass c := by
    intro c hc
    by_cases hcm : c.1 = m
    · refine Finset.sum_congr rfl (fun T hT => ?_)
      have hk : lk T = c := (Finset.mem_filter.mp hT).2
      dsimp only [μ]; rw [hk]; simp only [hcm, ↓reduceIte]
    · have hclt : c.1 < m := by
        rcases Finset.mem_image.mp hc with ⟨T, _, rfl⟩
        have hle : (lk T).1 ≤ m := by rw [leafKey_fst]; exact stopDepth_le_m p m P0 delta B F T
        omega
      have hN_pos : 0 < (childSet c).card := lt_trans (by positivity) (hchild_big c hc hclt)
      have hsum_eq : ∑ T ∈ cls c, μ T = ∑ T ∈ repSet c, (mass c / ((childSet c).card : ℝ)) := by
        rw [← Finset.sum_subset (hrep_sub c)]
        · refine Finset.sum_congr rfl (fun T hT => ?_)
          have hk : lk T = c := (Finset.mem_filter.mp (hrep_sub c hT)).2
          dsimp only [μ]
          rw [hk]; simp only [hcm, hT, ↓reduceIte]
        · intro T hT hnot
          have hk : lk T = c := (Finset.mem_filter.mp hT).2
          dsimp only [μ]
          rw [hk]; simp only [hcm, hnot, ↓reduceIte]
      rw [hsum_eq, Finset.sum_const, hrep_card c, nsmul_eq_mul]
      have hN_ne : ((childSet c).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      field_simp [hN_ne]
  have hdisj : (classes : Set _).PairwiseDisjoint cls := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro T h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hunion : classes.biUnion cls = F := by
    ext T; simp only [Finset.mem_biUnion, classes, cls, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨lk T, ⟨T, h, rfl⟩, h, rfl⟩⟩
  have hμ_prob : IsProbOn F μ := by
    constructor
    · intro T hT
      dsimp only [μ]; split_ifs
      · exact hμ'.1 T hT
      · exact div_nonneg (Finset.sum_nonneg (fun S hS => hμ'.1 S (Finset.mem_filter.mp hS).1)) (by positivity)
      · exact le_rfl
    · rw [← hunion, Finset.sum_biUnion hdisj, Finset.sum_congr rfl hcls_sum_μ]
      have hsum' : ∑ c ∈ classes, mass c = ∑ T ∈ F, μ' T := by
        rw [← hunion, Finset.sum_biUnion hdisj]
      rw [hsum', hμ'.2]
  refine ⟨μ, hμ_prob, ?_⟩
  have hsplit : ∀ (rk : IndexedCopy d → IndexedCopy d → ℕ) (ν : IndexedCopy d → ℝ),
      treeEnergy F rk ν =
        ∑ c₁ ∈ classes, ∑ c₂ ∈ classes,
          ∑ T₁ ∈ cls c₁, ∑ T₂ ∈ cls c₂, (2 : ℝ) ^ (rk T₁ T₂) * ν T₁ * ν T₂ := by
    intro rk ν; unfold treeEnergy
    conv_lhs => rw [← hunion]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl (fun c₁ _ => ?_)
    have hinner : ∀ T₁ ∈ cls c₁,
        ∑ T₂ ∈ classes.biUnion cls, (2 : ℝ) ^ (rk T₁ T₂) * ν T₁ * ν T₂ =
        ∑ c₂ ∈ classes, ∑ T₂ ∈ cls c₂, (2 : ℝ) ^ (rk T₁ T₂) * ν T₁ * ν T₂ :=
      fun T₁ _ => Finset.sum_biUnion hdisj
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  rw [hsplit _ μ, hsplit _ μ', Finset.mul_sum]
  refine Finset.sum_le_sum (fun c₁ hc₁ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun c₂ hc₂ => ?_)
  by_cases hceq : c₁ = c₂
  · subst hceq
    have hr'_diag : ∀ T₁ ∈ cls c₁, ∀ T₂ ∈ cls c₁,
        shortenedCommonDepth p m P0 delta B F T₁ T₂ = c₁.1 := by
      intro T₁ hT₁ T₂ hT₂
      have hk1 : lk T₁ = c₁ := (Finset.mem_filter.mp hT₁).2
      have hk2 : lk T₂ = c₁ := (Finset.mem_filter.mp hT₂).2
      have hj1 : stopDepth p m P0 delta B F T₁ = c₁.1 := (leafKey_fst p m P0 delta B F T₁).symm.trans (congrArg Prod.fst hk1)
      have hj2 : stopDepth p m P0 delta B F T₂ = c₁.1 := (leafKey_fst p m P0 delta B F T₂).symm.trans (congrArg Prod.fst hk2)
      have hle_r : c₁.1 ≤ commonParamDepth p m P0 delta B T₁ T₂ := by
        rcases (same_leafKey_spec p m P0 delta B F (hk1.trans hk2.symm)).2 with h0 | hcell
        · rw [hj1] at h0; omega
        · rw [hj1] at hcell
          have hc1_le : c₁.1 ≤ m := hj1 ▸ stopDepth_le_m p m P0 delta B F T₁
          by_cases hc1_0 : c₁.1 = 0
          · omega
          · exact (commonParamDepth_eq_iff p m P0 delta hdelta B T₁ T₂ (by omega) hc1_le).mpr hcell
      unfold shortenedCommonDepth
      rw [hj1, hj2, min_self]
      exact min_eq_right hle_r
    have hRHS_diag : ∑ T₁ ∈ cls c₁, ∑ T₂ ∈ cls c₁,
        (2 : ℝ) ^ (shortenedCommonDepth p m P0 delta B F T₁ T₂) * μ' T₁ * μ' T₂ =
        (2 : ℝ) ^ c₁.1 * (mass c₁) ^ 2 := by
      have hcongr : ∑ T₁ ∈ cls c₁, ∑ T₂ ∈ cls c₁,
          (2 : ℝ) ^ (shortenedCommonDepth p m P0 delta B F T₁ T₂) * μ' T₁ * μ' T₂ =
          ∑ T₁ ∈ cls c₁, ∑ T₂ ∈ cls c₁, (2 : ℝ) ^ c₁.1 * (μ' T₁ * μ' T₂) :=
        Finset.sum_congr rfl (fun T₁ hT₁ => Finset.sum_congr rfl (fun T₂ hT₂ => by
          rw [hr'_diag T₁ hT₁ T₂ hT₂]; ring))
      rw [hcongr]
      have hpull : ∑ T₁ ∈ cls c₁, ∑ T₂ ∈ cls c₁, (2 : ℝ) ^ c₁.1 * (μ' T₁ * μ' T₂) =
          (2 : ℝ) ^ c₁.1 * ((∑ T₁ ∈ cls c₁, μ' T₁) * (∑ T₂ ∈ cls c₁, μ' T₂)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T₁ _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hpull, sq]
    rw [hRHS_diag]
    by_cases hcm : c₁.1 = m
    · have hle1 : ∑ T₁ ∈ cls c₁, ∑ T₂ ∈ cls c₁,
          (2 : ℝ) ^ (commonParamDepth p m P0 delta B T₁ T₂) * μ T₁ * μ T₂ ≤
          (2 : ℝ) ^ c₁.1 * (mass c₁) ^ 2 := by
        calc _ ≤ ∑ T₁ ∈ cls c₁, ∑ T₂ ∈ cls c₁, (2 : ℝ) ^ c₁.1 * (μ T₁ * μ T₂) := by
              refine Finset.sum_le_sum (fun T₁ hT₁ => Finset.sum_le_sum (fun T₂ hT₂ => ?_))
              have hpow : (2 : ℝ) ^ (commonParamDepth p m P0 delta B T₁ T₂) ≤ (2 : ℝ) ^ c₁.1 :=
                pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hcm ▸ commonParamDepth_le_m p m P0 delta B T₁ T₂)
              have hnn : 0 ≤ μ T₁ * μ T₂ :=
                mul_nonneg (hμ_prob.1 T₁ (Finset.mem_filter.mp hT₁).1)
                  (hμ_prob.1 T₂ (Finset.mem_filter.mp hT₂).1)
              nlinarith
          _ = (2 : ℝ) ^ c₁.1 * (mass c₁) ^ 2 := by
              have hpull : ∑ T₁ ∈ cls c₁, ∑ T₂ ∈ cls c₁, (2 : ℝ) ^ c₁.1 * (μ T₁ * μ T₂) =
                  (2 : ℝ) ^ c₁.1 * ((∑ T₁ ∈ cls c₁, μ T₁) * (∑ T₂ ∈ cls c₁, μ T₂)) := by
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun T₁ _ => ?_)
                rw [Finset.mul_sum, Finset.mul_sum]
              rw [hpull, hcls_sum_μ c₁ hc₁, sq]
      have hnn : 0 ≤ (2 : ℝ) ^ c₁.1 * (mass c₁) ^ 2 := by positivity
      linarith
    · have hclt : c₁.1 < m := by
        rcases Finset.mem_image.mp hc₁ with ⟨T, _, rfl⟩
        have hle : (lk T).1 ≤ m := by rw [leafKey_fst]; exact stopDepth_le_m p m P0 delta B F T
        omega
      have hN_gt : 2 ^ (m + 1) < (childSet c₁).card := hchild_big c₁ hc₁ hclt
      set N : ℕ := (childSet c₁).card
      have hN_pos : (0 : ℝ) < (N : ℝ) := by
        have hpos : 0 < N := lt_trans (by positivity) hN_gt
        exact_mod_cast hpos
      have hmass_nn : 0 ≤ mass c₁ :=
        Finset.sum_nonneg (fun T hT => hμ'.1 T (Finset.mem_filter.mp hT).1)
      have hpt : ∀ T₁ ∈ cls c₁, ∀ T₂ ∈ cls c₁,
          (2 : ℝ) ^ (commonParamDepth p m P0 delta B T₁ T₂) * μ T₁ * μ T₂ ≤
          (2 : ℝ) ^ c₁.1 * (μ T₁ * μ T₂) +
            (if T₁ = T₂ then (2 : ℝ) ^ m * (μ T₁ * μ T₂) else 0) := by
        intro T₁ hT₁ T₂ hT₂
        have hnn : 0 ≤ μ T₁ * μ T₂ :=
          mul_nonneg (hμ_prob.1 T₁ (Finset.mem_filter.mp hT₁).1)
            (hμ_prob.1 T₂ (Finset.mem_filter.mp hT₂).1)
        by_cases hEq : T₁ = T₂
        · subst hEq
          simp only [↓reduceIte]
          have hpow : (2 : ℝ) ^ (commonParamDepth p m P0 delta B T₁ T₁) ≤ (2 : ℝ) ^ m :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (commonParamDepth_le_m p m P0 delta B T₁ T₁)
          have hnn2 : 0 ≤ (2 : ℝ) ^ c₁.1 * (μ T₁ * μ T₁) := mul_nonneg (by positivity) hnn
          nlinarith
        · simp only [hEq, ↓reduceIte, add_zero]
          by_cases hμ0 : μ T₁ * μ T₂ = 0
          · rw [mul_assoc, hμ0, mul_zero, mul_zero]
          · have hμ1_ne : μ T₁ ≠ 0 := left_ne_zero_of_mul hμ0
            have hμ2_ne : μ T₂ ≠ 0 := right_ne_zero_of_mul hμ0
            have hr1 : T₁ ∈ repSet c₁ := by
              by_contra hnr; apply hμ1_ne; dsimp only [μ]
              rw [(Finset.mem_filter.mp hT₁).2]; simp only [hcm, hnr, ↓reduceIte]
            have hr2 : T₂ ∈ repSet c₁ := by
              by_contra hnr; apply hμ2_ne; dsimp only [μ]
              rw [(Finset.mem_filter.mp hT₂).2]; simp only [hcm, hnr, ↓reduceIte]
            have hne_ch : paramCellIdx p m P0 delta B (c₁.1 + 1) T₁ ≠
                          paramCellIdx p m P0 delta B (c₁.1 + 1) T₂ := by
              rcases Finset.mem_image.mp hr1 with ⟨ch₁, h1, rfl⟩
              rcases Finset.mem_image.mp hr2 with ⟨ch₂, h2, rfl⟩
              rw [hrep_img c₁ ch₁ h1, hrep_img c₁ ch₂ h2]
              intro heq_ch; exact hEq (congrArg (repMap c₁) heq_ch)
            have hr_le : commonParamDepth p m P0 delta B T₁ T₂ ≤ c₁.1 := by
              by_contra hgt; push Not at hgt
              exact hne_ch ((commonParamDepth_eq_iff p m P0 delta hdelta B T₁ T₂ (by omega) hclt).mp hgt)
            have hpow : (2 : ℝ) ^ (commonParamDepth p m P0 delta B T₁ T₂) ≤ (2 : ℝ) ^ c₁.1 :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr_le
            nlinarith
      have hdiag_le : ∀ T ∈ cls c₁, μ T ≤ mass c₁ / (N : ℝ) := by
        intro T hT
        dsimp only [μ]; rw [(Finset.mem_filter.mp hT).2]; simp only [hcm, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · exact div_nonneg hmass_nn hN_pos.le
      have hsum_sq : ∑ T ∈ cls c₁, μ T * μ T ≤ (mass c₁) ^ 2 / (N : ℝ) := by
        calc ∑ T ∈ cls c₁, μ T * μ T
            ≤ ∑ T ∈ cls c₁, (mass c₁ / (N : ℝ)) * μ T :=
              Finset.sum_le_sum (fun T hT =>
                mul_le_mul_of_nonneg_right (hdiag_le T hT) (hμ_prob.1 T (Finset.mem_filter.mp hT).1))
          _ = (mass c₁ / (N : ℝ)) * ∑ T ∈ cls c₁, μ T := (Finset.mul_sum _ _ _).symm
          _ = (mass c₁) ^ 2 / (N : ℝ) := by rw [hcls_sum_μ c₁ hc₁, sq]; ring
      have h2m_div : (2 : ℝ) ^ m / (N : ℝ) ≤ (2 : ℝ) ^ c₁.1 := by
        have hN_ge : (2 : ℝ) ^ (m + 1) ≤ (N : ℝ) := by exact_mod_cast le_of_lt hN_gt
        have h1 : (2 : ℝ) ^ m / (N : ℝ) ≤ (2 : ℝ) ^ m / (2 : ℝ) ^ (m + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hN_ge
        have h2 : (2 : ℝ) ^ m / (2 : ℝ) ^ (m + 1) = 1 / 2 := by rw [pow_succ]; field_simp
        have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ c₁.1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        linarith
      calc ∑ T₁ ∈ cls c₁, ∑ T₂ ∈ cls c₁,
              (2 : ℝ) ^ (commonParamDepth p m P0 delta B T₁ T₂) * μ T₁ * μ T₂
          ≤ ∑ T₁ ∈ cls c₁, ∑ T₂ ∈ cls c₁,
              ((2 : ℝ) ^ c₁.1 * (μ T₁ * μ T₂) +
                (if T₁ = T₂ then (2 : ℝ) ^ m * (μ T₁ * μ T₂) else 0)) :=
            Finset.sum_le_sum (fun T₁ hT₁ => Finset.sum_le_sum (fun T₂ hT₂ => hpt T₁ hT₁ T₂ hT₂))
        _ = (2 : ℝ) ^ c₁.1 * (mass c₁) ^ 2 + (2 : ℝ) ^ m * ∑ T₁ ∈ cls c₁, μ T₁ * μ T₁ := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            · have hpull : ∑ T₁ ∈ cls c₁, ∑ T₂ ∈ cls c₁, (2 : ℝ) ^ c₁.1 * (μ T₁ * μ T₂) =
                  (2 : ℝ) ^ c₁.1 * ((∑ T₁ ∈ cls c₁, μ T₁) * (∑ T₂ ∈ cls c₁, μ T₂)) := by
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun T₁ _ => ?_)
                rw [Finset.mul_sum, Finset.mul_sum]
              rw [hpull, hcls_sum_μ c₁ hc₁, sq]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun T₁ hT₁ => ?_)
              have hite : ∑ T₂ ∈ cls c₁, (if T₁ = T₂ then (2 : ℝ) ^ m * (μ T₁ * μ T₂) else 0) =
                  (2 : ℝ) ^ m * (μ T₁ * μ T₁) := by
                rw [Finset.sum_ite_eq (cls c₁) T₁]; simp only [hT₁, ↓reduceIte]
              rw [hite]
        _ ≤ (2 : ℝ) ^ c₁.1 * (mass c₁) ^ 2 + (2 : ℝ) ^ m * ((mass c₁) ^ 2 / (N : ℝ)) := by gcongr
        _ = ((2 : ℝ) ^ c₁.1 + (2 : ℝ) ^ m / (N : ℝ)) * (mass c₁) ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ c₁.1 + (2 : ℝ) ^ c₁.1) * (mass c₁) ^ 2 := by gcongr
        _ = 2 * ((2 : ℝ) ^ c₁.1 * (mass c₁) ^ 2) := by ring
  · -- Off-diagonal block c₁ ≠ c₂
    rcases Finset.mem_image.mp hc₁ with ⟨A, _, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨C, _, rfl⟩
    have hconst_r : ∀ T₁ ∈ cls (lk A), ∀ T₂ ∈ cls (lk C),
        commonParamDepth p m P0 delta B T₁ T₂ = commonParamDepth p m P0 delta B A C :=
      fun T₁ h1 T₂ h2 =>
        commonParamDepth_const_off p m P0 delta hdelta B F
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          (show lk T₁ ≠ lk T₂ by rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]; exact hceq)
    have hconst_r' : ∀ T₁ ∈ cls (lk A), ∀ T₂ ∈ cls (lk C),
        shortenedCommonDepth p m P0 delta B F T₁ T₂ = commonParamDepth p m P0 delta B A C := by
      intro T₁ h1 T₂ h2
      have hne : lk T₁ ≠ lk T₂ := by
        rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]; exact hceq
      rw [← (diff_leafKey_depth p m P0 delta hdelta B F hne).2, hconst_r T₁ h1 T₂ h2]
    have hLHS : ∑ T₁ ∈ cls (lk A), ∑ T₂ ∈ cls (lk C),
        (2 : ℝ) ^ (commonParamDepth p m P0 delta B T₁ T₂) * μ T₁ * μ T₂ =
        (2 : ℝ) ^ (commonParamDepth p m P0 delta B A C) * mass (lk A) * mass (lk C) := by
      have h1 : ∑ T₁ ∈ cls (lk A), ∑ T₂ ∈ cls (lk C),
            (2 : ℝ) ^ (commonParamDepth p m P0 delta B T₁ T₂) * μ T₁ * μ T₂ =
          ∑ T₁ ∈ cls (lk A), ∑ T₂ ∈ cls (lk C),
            (2 : ℝ) ^ (commonParamDepth p m P0 delta B A C) * μ T₁ * μ T₂ :=
        Finset.sum_congr rfl (fun T₁ h1 => Finset.sum_congr rfl (fun T₂ h2 => by
          rw [hconst_r T₁ h1 T₂ h2]))
      rw [h1]
      have hpull : ∑ T₁ ∈ cls (lk A), ∑ T₂ ∈ cls (lk C),
            (2 : ℝ) ^ (commonParamDepth p m P0 delta B A C) * μ T₁ * μ T₂ =
          (2 : ℝ) ^ (commonParamDepth p m P0 delta B A C) *
            (∑ T₁ ∈ cls (lk A), μ T₁) * (∑ T₂ ∈ cls (lk C), μ T₂) := by
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T₁ _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T₂ _ => by ring)
      rw [hpull, hcls_sum_μ _ hc₁, hcls_sum_μ _ hc₂]
    have hRHS : ∑ T₁ ∈ cls (lk A), ∑ T₂ ∈ cls (lk C),
        (2 : ℝ) ^ (shortenedCommonDepth p m P0 delta B F T₁ T₂) * μ' T₁ * μ' T₂ =
        (2 : ℝ) ^ (commonParamDepth p m P0 delta B A C) * mass (lk A) * mass (lk C) := by
      have h1 : ∑ T₁ ∈ cls (lk A), ∑ T₂ ∈ cls (lk C),
            (2 : ℝ) ^ (shortenedCommonDepth p m P0 delta B F T₁ T₂) * μ' T₁ * μ' T₂ =
          ∑ T₁ ∈ cls (lk A), ∑ T₂ ∈ cls (lk C),
            (2 : ℝ) ^ (commonParamDepth p m P0 delta B A C) * μ' T₁ * μ' T₂ :=
        Finset.sum_congr rfl (fun T₁ h1 => Finset.sum_congr rfl (fun T₂ h2 => by
          rw [hconst_r' T₁ h1 T₂ h2]))
      rw [h1]
      have hpull : ∑ T₁ ∈ cls (lk A), ∑ T₂ ∈ cls (lk C),
            (2 : ℝ) ^ (commonParamDepth p m P0 delta B A C) * μ' T₁ * μ' T₂ =
          (2 : ℝ) ^ (commonParamDepth p m P0 delta B A C) *
            (∑ T₁ ∈ cls (lk A), μ' T₁) * (∑ T₂ ∈ cls (lk C), μ' T₂) := by
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T₁ _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T₂ _ => by ring)
      rw [hpull]
    rw [hLHS, hRHS]
    have hnn : 0 ≤ (2 : ℝ) ^ (commonParamDepth p m P0 delta B A C) * mass (lk A) * mass (lk C) :=
      mul_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun T hT => hμ'.1 T (Finset.mem_filter.mp hT).1)))
        (Finset.sum_nonneg (fun T hT => hμ'.1 T (Finset.mem_filter.mp hT).1))
    linarith

theorem lem_4_2_lifting_proved
    (d : ℕ) [NeZero d] (p : ℝ) (m P0 : ℕ) (delta : ℝ) (hdelta : 0 < delta)
    (B : Block d) (_hBm : B.m = m)
    (F : Finset (IndexedCopy d)) (hF : F.Nonempty) (_hFB : ∀ T ∈ F, InBlock T B) :
    treeCapacity F (shortenedCommonDepth p m P0 delta B F) ≤
      2 * treeCapacity F (commonParamDepth p m P0 delta B) := by
  let r := commonParamDepth p m P0 delta B
  let r' := shortenedCommonDepth p m P0 delta B F
  let S_r : Set ℝ := {E : ℝ | ∃ μ : IndexedCopy d → ℝ, IsProbOn F μ ∧ E = treeEnergy F r μ}
  let S_r' : Set ℝ := {E : ℝ | ∃ μ : IndexedCopy d → ℝ, IsProbOn F μ ∧ E = treeEnergy F r' μ}
  obtain ⟨T₀, hT₀⟩ := hF
  have hdelta_prob : IsProbOn F (fun T => if T = T₀ then (1 : ℝ) else 0) := by
    refine ⟨fun T _ => by dsimp; split_ifs <;> norm_num, ?_⟩
    simp [hT₀]
  have hSr_ne : S_r.Nonempty := ⟨_, _, hdelta_prob, rfl⟩
  have hSr'_ne : S_r'.Nonempty := ⟨_, _, hdelta_prob, rfl⟩
  have hSr_lb : ∀ E ∈ S_r, (1 : ℝ) ≤ E := by rintro E ⟨μ, hμ, rfl⟩; exact treeEnergy_ge_one F r μ hμ
  have hSr'_lb : ∀ E ∈ S_r', (1 : ℝ) ≤ E := by rintro E ⟨μ, hμ, rfl⟩; exact treeEnergy_ge_one F r' μ hμ
  have hSr_bdd : BddBelow S_r := ⟨1, hSr_lb⟩
  have hsInf_r_pos : 0 < sInf S_r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_csInf hSr_ne hSr_lb)
  have hsInf_r'_pos : 0 < sInf S_r' := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_csInf hSr'_ne hSr'_lb)
  have hinf_le : sInf S_r ≤ 2 * sInf S_r' := by
    have hle_half : sInf S_r / 2 ≤ sInf S_r' := by
      refine le_csInf hSr'_ne ?_
      rintro E ⟨μ', hμ', rfl⟩
      obtain ⟨μ, hμ, hE⟩ := exists_lifted_prob p m P0 delta hdelta B F μ' hμ'
      have h1 : sInf S_r ≤ treeEnergy F r μ := csInf_le hSr_bdd ⟨μ, hμ, rfl⟩
      linarith
    linarith
  unfold treeCapacity
  change (sInf S_r')⁻¹ ≤ 2 * (sInf S_r)⁻¹
  rw [inv_le_iff_one_le_mul₀' hsInf_r'_pos]
  have h1 : sInf S_r' * (2 * (sInf S_r)⁻¹) = (2 * sInf S_r') / sInf S_r := by ring
  rw [h1, one_le_div hsInf_r_pos]
  exact hinf_le

end HaloDisproof
