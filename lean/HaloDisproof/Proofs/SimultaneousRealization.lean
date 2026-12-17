/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import HaloDisproof.Defs.Construction
public import HaloDisproof.Defs.Analysis
public import HaloDisproof.Proofs.Admissible
public import HaloDisproof.Proofs.UnionStage
public import HaloDisproof.Proofs.ProductStage

/-! # Proof of Theorem 3.2: Simultaneous Union `(U)` and Product `(P)` Realizations

Combines `union_stage_good_prob` (`< 1/4`), `product_stage_good_prob` (`< 1/4`), and
`prop_5_3_mesh_admissible_proved` by strong induction on `m ≥ 1` to produce a single
simultaneous sequence of deterministic stage realizations satisfying both `(U)` and `(P)`
together with cross-stage mesh refinement. -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open Finset
open scoped Classical

private lemma finProb_or_le {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) :
    finProb (fun ω => P ω ∨ Q ω) ≤ finProb P + finProb Q := by
  unfold finProb
  rw [← mul_add]
  gcongr
  norm_cast
  refine le_trans (Finset.card_le_card (s := @Finset.filter _ (fun ω => P ω ∨ Q ω) (Classical.decPred _) Finset.univ)
    (t := @Finset.filter _ P (Classical.decPred _) Finset.univ ∪
          @Finset.filter _ Q (Classical.decPred _) Finset.univ) ?_) (Finset.card_union_le _ _)
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
  exact hω

private lemma exists_good_stage
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (m : ℕ) (hm : 1 ≤ m)
    (prev : (i : ℕ) → 1 ≤ i → i < m → StageRealization d p i) :
    ∃ R : StageRealization d p m,
      StageSatisfiesU d p m (unionConst p) R ∧
      StageSatisfiesP d p m prev R ∧
      (∀ (i : ℕ) (hi1 : 1 ≤ i) (him : i < m),
        meshRho p m R.P0 1 ≤ meshRho p i (prev i hi1 him).P0 i) := by
  let deltaExp : ℕ := m + 9 + stageLambda m
  have hdelta : (512 * stageLambda m : ℝ) * (2 : ℝ) ^ (-(deltaExp : ℤ)) ≤ tau m := by
    unfold tau
    have hΛ_le : (stageLambda m : ℝ) ≤ (2 : ℝ) ^ (stageLambda m) := by
      exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    have h512 : (512 : ℝ) * (2 : ℝ) ^ (stageLambda m) = (2 : ℝ) ^ (9 + stageLambda m) := by
      rw [pow_add]; norm_num
    have hmul : (512 * stageLambda m : ℝ) ≤ (2 : ℝ) ^ (9 + stageLambda m) := by
      rw [← h512]; nlinarith
    have hpow_eq : (2 : ℝ) ^ (9 + stageLambda m) * (2 : ℝ) ^ (-(deltaExp : ℤ)) =
        (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; dsimp only [deltaExp]; push_cast; ring
    calc (512 * stageLambda m : ℝ) * (2 : ℝ) ^ (-(deltaExp : ℤ))
        ≤ (2 : ℝ) ^ (9 + stageLambda m) * (2 : ℝ) ^ (-(deltaExp : ℤ)) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (2 : ℝ) ^ (-(m : ℤ)) := hpow_eq
  -- Minimum earlier final mesh ρ_prev > 0
  have hρ_prev_ex : ∃ ρ_prev : ℝ, 0 < ρ_prev ∧
      ∀ (i : ℕ) (hi1 : 1 ≤ i) (him : i < m),
        ρ_prev ≤ meshRho p i (prev i hi1 him).P0 i := by
    by_cases hm1 : m = 1
    · exact ⟨1, one_pos, fun i hi1 him => by omega⟩
    · have hne : (Finset.Icc 1 (m - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      let f : ℕ → ℝ := fun i =>
        if hi : 1 ≤ i ∧ i < m then meshRho p i (prev i hi.1 hi.2).P0 i else 1
      refine ⟨(Finset.Icc 1 (m - 1)).inf' hne f, ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro i hi
        dsimp only [f]
        split_ifs
        · exact meshRho_pos p i _ i
        · exact one_pos
      · intro i hi1 him
        have hmem : i ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨hi1, by omega⟩
        have hle := Finset.inf'_le f hmem
        dsimp only [f] at hle
        simp only [hi1, him, and_self, ↓reduceDIte] at hle
        exact hle
  obtain ⟨ρ_prev, hρ_prev_pos, hρ_prev_le⟩ := hρ_prev_ex
  obtain ⟨P_min, hP_min⟩ := prop_5_3_mesh_admissible_proved d hd p hp m deltaExp hm ρ_prev hρ_prev_pos
  obtain ⟨hP0, hρ1_le, hskip_adm, hNU_adm, hper_k, hsum_tail⟩ := hP_min P_min le_rfl
  have hHk_adm : ∀ k ∈ Finset.Icc 1 m,
      (m : ℝ) * (stageLambda m : ℝ) ^ 2 / (2 * (wordsPerParent d p m P_min k : ℝ)) ≤ tau m :=
    fun k hk => (hper_k k hk).2.2.1
  have hper_k_P : ∀ k ∈ Finset.Icc 1 m,
      let ρ := meshRho p m P_min k
      let σ := meshRho p m P_min (k - 1)
      let δ := (2 : ℝ) ^ (-(deltaExp : ℤ))
      let ξ := δ * σ
      let β := betaLevel p m P_min k
      let Hk := wordsPerParent d p m P_min k
      let n := momentExp p
      4 * ρ < 3 * ξ / 2 ∧
      (n : ℝ) ^ 2 * (2 : ℝ) ^ (m * n) * (16 * ρ / ξ + 1 / (2 * (Hk : ℝ))) ≤
        epsLevel m k * β ^ d / 4 ∧
      discError d p m P_min k ≤ epsLevel m k * β ^ d / 8 :=
    fun k hk => ⟨(hper_k k hk).2.1, (hper_k k hk).2.2.2.1, (hper_k k hk).2.2.2.2⟩
  have hrefine : ∀ (i : ℕ) (hi1 : 1 ≤ i) (him : i < m),
      meshRho p m P_min 1 ≤ meshRho p i (prev i hi1 him).P0 i :=
    fun i hi1 him => le_trans hρ1_le (hρ_prev_le i hi1 him)
  let ζ : ℝ := min ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P_min m)
                   (tau m ^ conjExp p * meshRho p m P_min m / 8)
  have hζ_pos : 0 < ζ := by
    refine lt_min (mul_pos (by positivity) (meshRho_pos p m P_min m)) ?_
    have hτ_pos : 0 < tau m := by unfold tau; positivity
    have hρ_pos : 0 < meshRho p m P_min m := meshRho_pos p m P_min m
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hτ_pos _) hρ_pos) (by norm_num)
  have hprobU := union_stage_good_prob d hd p hp m hm P_min hP0 deltaExp hdelta
    hskip_adm hHk_adm hNU_adm ζ hζ_pos le_rfl
  have hprobP := product_stage_good_prob d hd p hp m hm prev P_min hP0 deltaExp hdelta
    ζ hζ_pos le_rfl hrefine hper_k_P hsum_tail
  let GoodU : StageSampleSpace d p m P_min → Prop := fun ω =>
    StageSatisfiesU d p m (unionConst p) ⟨P_min, hP0, deltaExp, hdelta, ζ, hζ_pos, le_rfl, ω⟩
  let GoodP : StageSampleSpace d p m P_min → Prop := fun ω =>
    StageSatisfiesP d p m prev ⟨P_min, hP0, deltaExp, hdelta, ζ, hζ_pos, le_rfl, ω⟩
  have hex_ω : ∃ ω : StageSampleSpace d p m P_min, GoodU ω ∧ GoodP ω := by
    by_contra hno
    push Not at hno
    have hall : ∀ ω, ¬ GoodU ω ∨ ¬ GoodP ω := fun ω => by
      by_cases hU : GoodU ω
      · exact Or.inr (hno ω hU)
      · exact Or.inl hU
    have hcard_pos : (0 : ℝ) < (Fintype.card (StageSampleSpace d p m P_min) : ℝ) := by
      have : Nonempty (StageSampleSpace d p m P_min) := ⟨fun _ _ => Equiv.refl _⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    have h1 : finProb (fun ω : StageSampleSpace d p m P_min => ¬ GoodU ω ∨ ¬ GoodP ω) = 1 := by
      unfold finProb
      have hfilt : @Finset.filter _ (fun ω : StageSampleSpace d p m P_min => ¬ GoodU ω ∨ ¬ GoodP ω)
          (Classical.decPred _) Finset.univ = Finset.univ := by
        ext ω; simp [hall ω]
      rw [hfilt, Finset.card_univ, inv_mul_cancel₀ hcard_pos.ne']
    have hle := finProb_or_le (fun ω => ¬ GoodU ω) (fun ω => ¬ GoodP ω)
    linarith
  obtain ⟨ω, hU, hP⟩ := hex_ω
  exact ⟨⟨P_min, hP0, deltaExp, hdelta, ζ, hζ_pos, le_rfl, ω⟩, hU, hP, hrefine⟩

/-- **Theorem 3.2 (Simultaneous Union `(U)` and Product `(P)` estimates, proved).** -/
theorem thm_3_2_product_estimate_proved
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p) :
    ∃ seq : (m : ℕ) → 1 ≤ m → StageRealization d p m,
      SatisfiesU d p seq ∧
      SatisfiesP d p seq ∧
      (∀ m₁ m₂ (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂), m₁ < m₂ →
        meshRho p m₂ (seq m₂ h₂).P0 1 ≤ meshRho p m₁ (seq m₁ h₁).P0 m₁) := by
  let step : ∀ (m : ℕ), (∀ i, i < m → 1 ≤ i → StageRealization d p i) →
      1 ≤ m → StageRealization d p m :=
    fun m ih hm =>
      Classical.choose (exists_good_stage d hd p hp m hm (fun i hi1 him => ih i him hi1))
  let build : (m : ℕ) → (hm : 1 ≤ m) → StageRealization d p m :=
    WellFounded.fix Nat.lt_wfRel.wf step
  have hbuild_spec : ∀ (m : ℕ) (hm : 1 ≤ m),
      StageSatisfiesU d p m (unionConst p) (build m hm) ∧
      StageSatisfiesP d p m (fun i hi1 _ => build i hi1) (build m hm) ∧
      (∀ (i : ℕ) (hi1 : 1 ≤ i) (him : i < m),
        meshRho p m (build m hm).P0 1 ≤ meshRho p i (build i hi1).P0 i) := by
    intro m hm
    have hunfold : build m hm =
        Classical.choose (exists_good_stage d hd p hp m hm (fun i hi1 _ => build i hi1)) :=
      congrFun (WellFounded.fix_eq Nat.lt_wfRel.wf step m) hm
    rw [hunfold]
    exact Classical.choose_spec (exists_good_stage d hd p hp m hm (fun i hi1 _ => build i hi1))
  refine ⟨build, ?_, ?_, ?_⟩
  · refine ⟨unionConst p, by unfold unionConst; linarith, ?_⟩
    intro m hm B hBm F hF hFB
    exact (hbuild_spec m hm).1 B hBm F hF hFB
  · exact satisfiesP_of_stageSatisfiesP d p build (fun m hm => (hbuild_spec m hm).2.1)
  · intro m₁ m₂ h₁ h₂ hlt
    exact (hbuild_spec m₂ h₂).2.2 m₁ h₁ hlt

end HaloDisproof
