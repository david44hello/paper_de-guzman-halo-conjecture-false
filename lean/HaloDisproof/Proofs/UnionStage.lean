/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import HaloDisproof.Defs.Construction
public import HaloDisproof.Defs.Analysis
public import HaloDisproof.Proofs.BFBlowupAndCoupling
public import HaloDisproof.Proofs.PermConc
public import HaloDisproof.Proofs.TreeSurvival
public import HaloDisproof.Proofs.Lifting
public import HaloDisproof.Proofs.Containment
public import HaloDisproof.Proofs.Admissible
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.L1
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Proof of Theorem 3.1 (Union Estimate `(U)`) and Stage Failure Probability `< 1/4`

Proves:
1. `union_stage_good_prob`: At stage `m ≥ 1` under the admissibility conditions of Proposition 5.3,
   the uniform failure probability over `ω : StageSampleSpace d p m P0` of the stage-`m` union
   estimate `(U)` (with universal constant `unionConst p = 256 * (10 + 6 * p) + 18`) is strictly
   less than `1 / 4`.
2. `thm_3_1_union_estimate_proved`: Existence of a sequence of deterministic stage realizations
   satisfying `SatisfiesU d p seq` (exact statement of `thm_3_1_union_estimate`). -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset
open scoped ENNReal NNReal Classical Pointwise

/-- Universal constant `C_U(p) = 256 (10 + 6 p) + 18` for the union estimate `(U)`. -/
def unionConst (p : ℝ) : ℝ := 256 * (10 + 6 * p) + 18

/-- Stage-`m` union estimate `(U)` for a single realization `R` with constant `C_p`. -/
def StageSatisfiesU (d : ℕ) [NeZero d] (p : ℝ) (m : ℕ) (C_p : ℝ)
    (R : StageRealization d p m) : Prop :=
  ∀ (B : Block d), B.m = m →
    ∀ (F : Finset (IndexedCopy d)), F.Nonempty → (∀ T ∈ F, InBlock T B) →
      volume (⋃ T ∈ F, T.T.apply '' R.Omega) ≤
        ENNReal.ofReal (C_p * B.D ^ d * familyCap p m R B F)

/-! ### Section 1: Measure Scaling, Capacity Invariance, and Finite Probability Helpers -/

/-- Canonical normalized box `[0, 3]^d ⊂ ℝ^d`. -/
private def box3 (d : ℕ) : Set (Euc d) :=
  Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 3)

private lemma measurableSet_box3 (d : ℕ) : MeasurableSet (box3 d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

private lemma volume_box3 (d : ℕ) :
    volume (box3 d) = ENNReal.ofReal ((3 : ℝ) ^ d) := by
  unfold box3
  change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ)))
    (Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 3)) = _
  rw [Measure.pi_pi]
  simp [Real.volume_Icc, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3)]

private lemma volume_homothety_image {d : ℕ} (T : Homothety d) (S : Set (Euc d)) :
    volume (T.apply '' S) = ENNReal.ofReal (T.L ^ d) * volume S := by
  have hEq : T.apply '' S = (fun x : Euc d => -T.b + x) ⁻¹' (T.L • S) := by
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

private lemma envelopeOmega_subset_unitCube {d : ℕ} [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) (ζ : ℝ) :
    envelopeOmega d p m P0 ω ζ ⊆ unitCube d := by
  have hR : ∀ (d' : ℕ) [NeZero d'] (ω' : StageSampleSpace d' p m P0),
      retainedR d' p m P0 ω' ⊆ unitCube d' := by
    intro d' _ ω' x hx
    rcases hx with ⟨hxQ, _⟩ | hxB
    · exact hxQ
    · exact hxB.1
  unfold envelopeOmega
  split_ifs with hd
  · subst hd
    intro x hx
    rcases hx with hxR | ⟨hxQ, _⟩
    · exact hR 2 ω hxR
    · exact hxQ
  · exact hR d ω

private lemma treeCapacity_image_eq {α β : Type*} [DecidableEq β] (F : Finset α) (f : α → β)
    (r : β → β → ℕ) :
    treeCapacity (F.image f) r = treeCapacity F (fun x y => r (f x) (f y)) := by
  unfold treeCapacity
  congr 1
  congr 1
  ext E
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨μ₂, hμ₂, rfl⟩
    let g : β → α := fun y =>
      if hy : y ∈ F.image f then Classical.choose (Finset.mem_image.mp hy)
      else (Classical.choice (by
        by_cases hne : (F.image f).Nonempty
        · rcases hne with ⟨y₀, hy₀⟩
          rcases Finset.mem_image.mp hy₀ with ⟨x₀, _, _⟩
          exact ⟨x₀⟩
        · exfalso
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          have h0 := hμ₂.2
          rw [hne, Finset.sum_empty] at h0
          norm_num at h0))
    have hg_mem : ∀ y ∈ F.image f, g y ∈ F := fun y hy => by
      dsimp only [g]; simp only [hy, ↓reduceDIte]
      exact (Classical.choose_spec (Finset.mem_image.mp hy)).1
    have hg_eq : ∀ y ∈ F.image f, f (g y) = y := fun y hy => by
      dsimp only [g]; simp only [hy, ↓reduceDIte]
      exact (Classical.choose_spec (Finset.mem_image.mp hy)).2
    have hg_inj : Set.InjOn g (F.image f) := by
      intro y₁ h1 y₂ h2 heq
      rw [← hg_eq y₁ h1, ← hg_eq y₂ h2, heq]
    let S : Finset α := (F.image f).image g
    have hS_sub : S ⊆ F := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      exact hg_mem y hy
    let μ₁ : α → ℝ := fun x => if x ∈ S then μ₂ (f x) else 0
    refine ⟨μ₁, ⟨?_, ?_⟩, ?_⟩
    · intro x _
      dsimp only [μ₁]
      split_ifs with hx
      · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rw [hg_eq y hy]
        exact hμ₂.1 y hy
      · exact le_rfl
    · rw [← Finset.sum_subset hS_sub (fun x _ hx => by dsimp only [μ₁]; simp [hx])]
      dsimp only [S]
      rw [Finset.sum_image hg_inj]
      have hcongr : ∑ y ∈ F.image f, μ₁ (g y) = ∑ y ∈ F.image f, μ₂ y := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have hmem : g y ∈ S := Finset.mem_image.mpr ⟨y, hy, rfl⟩
        dsimp only [μ₁]
        simp only [hmem, ↓reduceIte, hg_eq y hy]
      rw [hcongr, hμ₂.2]
    · unfold treeEnergy
      have hzero : ∀ x ∈ F, x ∉ S →
          ∑ w ∈ F, (2 : ℝ) ^ r (f x) (f w) * μ₁ x * μ₁ w = 0 := by
        intro x _ hx
        refine Finset.sum_eq_zero fun w _ => ?_
        dsimp only [μ₁]; simp [hx]
      rw [← Finset.sum_subset hS_sub hzero]
      have hinner : ∀ x ∈ S,
          ∑ w ∈ F, (2 : ℝ) ^ r (f x) (f w) * μ₁ x * μ₁ w =
          ∑ w ∈ S, (2 : ℝ) ^ r (f x) (f w) * μ₁ x * μ₁ w := by
        intro x _
        symm
        refine Finset.sum_subset hS_sub fun w _ hw => ?_
        dsimp only [μ₁]; simp [hw]
      rw [Finset.sum_congr rfl hinner]
      dsimp only [S]
      rw [Finset.sum_image hg_inj]
      refine Finset.sum_congr rfl fun y₁ hy₁ => ?_
      rw [Finset.sum_image hg_inj]
      refine Finset.sum_congr rfl fun y₂ hy₂ => ?_
      have h1 : g y₁ ∈ S := Finset.mem_image.mpr ⟨y₁, hy₁, rfl⟩
      have h2 : g y₂ ∈ S := Finset.mem_image.mpr ⟨y₂, hy₂, rfl⟩
      dsimp only [μ₁]
      simp only [h1, h2, ↓reduceIte, hg_eq y₁ hy₁, hg_eq y₂ hy₂]
  · rintro ⟨μ₁, hμ₁, rfl⟩
    let μ₂ : β → ℝ := fun y => ∑ x ∈ F.filter (fun x => f x = y), μ₁ x
    have hdisj : ((F.image f) : Set β).PairwiseDisjoint (fun y => F.filter (fun x => f x = y)) := by
      intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hunion : (F.image f).biUnion (fun y => F.filter (fun x => f x = y)) = F := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩⟩
    refine ⟨μ₂, ⟨?_, ?_⟩, ?_⟩
    · intro y _
      exact Finset.sum_nonneg fun x hx => hμ₁.1 x (Finset.mem_filter.mp hx).1
    · change ∑ y ∈ F.image f, ∑ x ∈ F.filter (fun x => f x = y), μ₁ x = 1
      rw [← Finset.sum_biUnion hdisj, hunion, hμ₁.2]
    · unfold treeEnergy
      symm
      conv_rhs => rw [← hunion]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      have hinner : ∀ x₁ ∈ F.filter (fun x => f x = y₁),
          ∑ x₂ ∈ (F.image f).biUnion (fun y => F.filter (fun x => f x = y)),
            (2 : ℝ) ^ r (f x₁) (f x₂) * μ₁ x₁ * μ₁ x₂ =
          ∑ y₂ ∈ F.image f, ∑ x₂ ∈ F.filter (fun x => f x = y₂),
            (2 : ℝ) ^ r (f x₁) (f x₂) * μ₁ x₁ * μ₁ x₂ :=
        fun x₁ _ => Finset.sum_biUnion hdisj
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      dsimp only [μ₂]
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ hx₂ => ?_
      rw [(Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hx₂).2]; ring

private lemma tau_le_treeCapacity {α : Type*} {F : Finset α} (hF : F.Nonempty)
    (r : α → α → ℕ) {m : ℕ} (hr : ∀ x ∈ F, ∀ y ∈ F, r x y ≤ m) :
    tau m ≤ treeCapacity F r := by
  let S : Set ℝ := {E : ℝ | ∃ μ : α → ℝ, IsProbOn F μ ∧ E = treeEnergy F r μ}
  obtain ⟨x₀, hx₀⟩ := hF
  have hδ : IsProbOn F (fun x => if x = x₀ then (1 : ℝ) else 0) := by
    refine ⟨fun x _ => by dsimp; split_ifs <;> norm_num, ?_⟩
    simp [hx₀]
  have hSne : S.Nonempty := ⟨_, _, hδ, rfl⟩
  have hSlb : ∀ E ∈ S, (1 : ℝ) ≤ E := by
    rintro E ⟨μ, hμ, rfl⟩; exact treeEnergy_ge_one F r μ hμ
  have hSpos : 0 < sInf S := lt_of_lt_of_le (by norm_num) (le_csInf hSne hSlb)
  have hE_le : treeEnergy F r (fun x => if x = x₀ then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ m := by
    unfold treeEnergy
    calc ∑ v ∈ F, ∑ w ∈ F, (2 : ℝ) ^ r v w * (if v = x₀ then (1 : ℝ) else 0) *
            (if w = x₀ then (1 : ℝ) else 0)
        ≤ ∑ v ∈ F, ∑ w ∈ F, (2 : ℝ) ^ m * (if v = x₀ then (1 : ℝ) else 0) *
            (if w = x₀ then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => ?_
          have hpow : (2 : ℝ) ^ r v w ≤ (2 : ℝ) ^ m :=
            pow_le_pow_right₀ (by norm_num) (hr v hv w hw)
          have hnn1 : 0 ≤ (if v = x₀ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          have hnn2 : 0 ≤ (if w = x₀ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          nlinarith [mul_nonneg hnn1 hnn2]
      _ = (2 : ℝ) ^ m := by
          have h1 : ∀ v ∈ F, ∑ w ∈ F, (2 : ℝ) ^ m * (if v = x₀ then (1 : ℝ) else 0) *
              (if w = x₀ then (1 : ℝ) else 0) =
              (2 : ℝ) ^ m * (if v = x₀ then (1 : ℝ) else 0) * 1 := fun v _ => by
            rw [← Finset.mul_sum]; simp [hx₀]
          rw [Finset.sum_congr rfl h1]
          simp [hx₀]
  have hInf_le : sInf S ≤ (2 : ℝ) ^ m := le_trans (csInf_le ⟨1, hSlb⟩ ⟨_, hδ, rfl⟩) hE_le
  unfold tau treeCapacity
  rw [zpow_neg, zpow_natCast]
  exact inv_anti₀ hSpos hInf_le

private lemma treeCapacity_nonneg {α : Type*} {F : Finset α} (hF : F.Nonempty)
    (r : α → α → ℕ) : 0 ≤ treeCapacity F r := by
  let S : Set ℝ := {E : ℝ | ∃ μ : α → ℝ, IsProbOn F μ ∧ E = treeEnergy F r μ}
  obtain ⟨x₀, hx₀⟩ := hF
  have hδ : IsProbOn F (fun x => if x = x₀ then (1 : ℝ) else 0) :=
    ⟨fun x _ => by dsimp; split_ifs <;> norm_num, by simp [hx₀]⟩
  have hSpos : 0 ≤ sInf S :=
    le_csInf ⟨_, _, hδ, rfl⟩ (fun E hE => by rcases hE with ⟨μ, hμ, rfl⟩; linarith [treeEnergy_ge_one F r μ hμ])
  unfold treeCapacity
  exact inv_nonneg.mpr hSpos

private lemma finProb_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    (h : ∀ ω, P ω → Q ω) : finProb P ≤ finProb Q := by
  unfold finProb
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast Finset.card_le_card (fun ω hω =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ω (Finset.mem_filter.mp hω).2⟩)

private lemma finProb_exists_le_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : ι → Ω → Prop) :
    finProb (fun ω => ∃ i : ι, P i ω) ≤ ∑ i : ι, finProb (P i) := by
  unfold finProb
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcard : (Finset.univ.filter (fun ω => ∃ i : ι, P i ω)).card ≤
      ∑ i : ι, (Finset.univ.filter (P i)).card := by
    calc (Finset.univ.filter (fun ω => ∃ i : ι, P i ω)).card
        ≤ (Finset.univ.biUnion (fun i : ι => Finset.univ.filter (P i))).card := by
          refine Finset.card_le_card fun ω hω => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hω ⊢
          exact hω
      _ ≤ ∑ i : ι, (Finset.univ.filter (P i)).card := Finset.card_biUnion_le
  have hcast : ((Finset.univ.filter (fun ω => ∃ i : ι, P i ω)).card : ℝ) ≤
      ((∑ i : ι, (Finset.univ.filter (P i)).card : ℕ) : ℝ) := Nat.cast_le.mpr hcard
  rw [Nat.cast_sum] at hcast
  convert hcast using 2
  congr 1; exact Finset.filter_congr_decidable _ _ _

private lemma finProb_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : β → Prop) : finProb (fun a => P (e a)) = finProb P := by
  unfold finProb
  rw [Fintype.card_congr e]
  congr 1
  norm_cast
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha
  · intro a₁ _ a₂ _ h; exact e.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨e.symm b, by simp [hb], e.apply_symm_apply b⟩

private lemma finExpect_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (Z : β → ℝ) : finExpect (fun a => Z (e a)) = finExpect Z := by
  unfold finExpect
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma finProb_eq_card_filter {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    finProb P = (Fintype.card Ω : ℝ)⁻¹ * ((Finset.univ.filter P).card : ℝ) := by
  unfold finProb
  congr 1; congr 1
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

private lemma finProb_eq_one_of_forall {Ω : Type*} [Fintype Ω] [Nonempty Ω] {P : Ω → Prop}
    (h : ∀ ω, P ω) : finProb P = 1 := by
  rw [finProb_eq_card_filter P]
  have hfilt : Finset.univ.filter P = Finset.univ := by ext ω; simp [h ω]
  rw [hfilt, Finset.card_univ]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

private lemma finProb_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    {instX : ∀ j, Fintype (X j)} {instPi : Fintype ((j : ι) → X j)}
    (P : (j : ι) → X j → Prop) :
    @finProb ((j : ι) → X j) instPi (fun x : (j : ι) → X j => ∀ j, P j (x j)) =
      ∏ j : ι, @finProb (X j) (instX j) (P j) := by
  have hPi : instPi = @Pi.instFintype ι X _ _ instX := Subsingleton.elim _ _
  subst hPi
  let _ : ∀ j, Fintype (X j) := instX
  rw [finProb_eq_card_filter (fun x : (j : ι) → X j => ∀ j, P j (x j))]
  have hR : ∏ j : ι, @finProb (X j) (instX j) (P j) =
      ∏ j : ι, ((@Fintype.card (X j) (instX j) : ℝ)⁻¹ *
        ((@Finset.filter (X j) (P j) (Classical.decPred _) (@Finset.univ (X j) (instX j))).card : ℝ)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    exact @finProb_eq_card_filter (X j) (instX j) (P j) (Classical.decPred _)
  rw [hR]
  have hEq : Finset.univ.filter (fun x : (j : ι) → X j => ∀ j, P j (x j)) =
      Fintype.piFinset (fun j => Finset.univ.filter (P j)) := by
    ext x; simp [Fintype.mem_piFinset]
  rw [hEq, Fintype.card_piFinset, Fintype.card_pi]
  push_cast
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]

private lemma finProb_comp_eq_sum {Ω Out : Type*} [Fintype Ω] [Fintype Out]
    (proj : Ω → Out) (G : Out → Prop) [DecidablePred G] :
    finProb (fun ω => G (proj ω)) =
      ∑ out : Out, if G out then finProb (fun ω => proj ω = out) else 0 := by
  rw [finProb_eq_card_filter (fun ω => G (proj ω))]
  have hR : ∑ out : Out, (if G out then finProb (fun ω => proj ω = out) else 0) =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ out ∈ Finset.univ.filter G,
        ((@Finset.filter Ω (fun ω => proj ω = out) (Classical.decPred _) Finset.univ).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun out _ => ?_
    exact @finProb_eq_card_filter Ω _ (fun ω => proj ω = out) (Classical.decPred _)
  rw [hR]
  congr 1
  norm_cast
  have hEq : Finset.univ.filter (fun ω => G (proj ω)) =
      (Finset.univ.filter G).biUnion
        (fun out => @Finset.filter Ω (fun ω => proj ω = out) (Classical.decPred _) Finset.univ) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => ⟨proj ω, h, rfl⟩, fun ⟨_, hG, heq⟩ => heq ▸ hG⟩
  rw [hEq, Finset.card_biUnion]
  intro o₁ _ o₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro ω h1 h2
  exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma tv_prod_le_sum :
    ∀ {M : ℕ} {A : Fin M → Type*} [∀ j, Fintype (A j)]
      (p q : (j : Fin M) → A j → ℝ),
      (∀ j a, 0 ≤ p j a) → (∀ j a, 0 ≤ q j a) →
      (∀ j, ∑ a : A j, p j a = 1) → (∀ j, ∑ a : A j, q j a = 1) →
      ∑ f : (j : Fin M) → A j, |∏ j, p j (f j) - ∏ j, q j (f j)| ≤
        ∑ j : Fin M, ∑ a : A j, |p j a - q j a|
  | 0, _, _, _, _, _, _, _, _ => by simp
  | M + 1, A, _, p, q, hp_nn, hq_nn, hp_sum, hq_sum => by
      let e : A 0 × ((j : Fin M) → A j.succ) ≃ ((j : Fin (M + 1)) → A j) :=
        Fin.consEquiv A
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hterm : ∀ (a : A 0) (f : (j : Fin M) → A j.succ),
          |∏ j : Fin (M + 1), p j (e (a, f) j) - ∏ j : Fin (M + 1), q j (e (a, f) j)| ≤
          |p 0 a - q 0 a| * (∏ j : Fin M, p j.succ (f j)) +
          q 0 a * |∏ j : Fin M, p j.succ (f j) - ∏ j : Fin M, q j.succ (f j)| := by
        intro a f
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
        have hdecomp : p 0 a * (∏ j : Fin M, p j.succ (f j)) -
            q 0 a * (∏ j : Fin M, q j.succ (f j)) =
            (p 0 a - q 0 a) * (∏ j : Fin M, p j.succ (f j)) +
            q 0 a * ((∏ j : Fin M, p j.succ (f j)) - (∏ j : Fin M, q j.succ (f j))) := by ring
        rw [hdecomp]
        have hp_prod_nn : 0 ≤ ∏ j : Fin M, p j.succ (f j) :=
          Finset.prod_nonneg fun j _ => hp_nn j.succ (f j)
        calc |(p 0 a - q 0 a) * (∏ j : Fin M, p j.succ (f j)) +
              q 0 a * ((∏ j : Fin M, p j.succ (f j)) - (∏ j : Fin M, q j.succ (f j)))|
            ≤ |(p 0 a - q 0 a) * (∏ j : Fin M, p j.succ (f j))| +
              |q 0 a * ((∏ j : Fin M, p j.succ (f j)) - (∏ j : Fin M, q j.succ (f j)))| :=
              abs_add_le _ _
          _ = |p 0 a - q 0 a| * (∏ j : Fin M, p j.succ (f j)) +
              q 0 a * |∏ j : Fin M, p j.succ (f j) - ∏ j : Fin M, q j.succ (f j)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hp_prod_nn, abs_of_nonneg (hq_nn 0 a)]
      have hprod_sum : ∑ f : (j : Fin M) → A j.succ, ∏ j : Fin M, p j.succ (f j) = 1 := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun j _ => hp_sum j.succ
      have ih := tv_prod_le_sum (fun j => p j.succ) (fun j => q j.succ)
        (fun j => hp_nn j.succ) (fun j => hq_nn j.succ)
        (fun j => hp_sum j.succ) (fun j => hq_sum j.succ)
      calc ∑ a : A 0, ∑ f : (j : Fin M) → A j.succ,
            |∏ j : Fin (M + 1), p j (e (a, f) j) - ∏ j : Fin (M + 1), q j (e (a, f) j)|
          ≤ ∑ a : A 0, ∑ f : (j : Fin M) → A j.succ,
              (|p 0 a - q 0 a| * (∏ j : Fin M, p j.succ (f j)) +
               q 0 a * |∏ j : Fin M, p j.succ (f j) - ∏ j : Fin M, q j.succ (f j)|) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun f _ => hterm a f
        _ = (∑ a : A 0, |p 0 a - q 0 a|) * (∑ f : (j : Fin M) → A j.succ, ∏ j : Fin M, p j.succ (f j)) +
            (∑ a : A 0, q 0 a) *
              (∑ f : (j : Fin M) → A j.succ, |∏ j : Fin M, p j.succ (f j) - ∏ j : Fin M, q j.succ (f j)|) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ a : A 0, |p 0 a - q 0 a|) +
            (∑ f : (j : Fin M) → A j.succ, |∏ j : Fin M, p j.succ (f j) - ∏ j : Fin M, q j.succ (f j)|) := by
            rw [hprod_sum, hq_sum 0, mul_one, one_mul]
        _ ≤ (∑ a : A 0, |p 0 a - q 0 a|) + ∑ j : Fin M, ∑ a : A j.succ, |p j.succ a - q j.succ a| := by
            linarith [ih]
        _ = ∑ j : Fin (M + 1), ∑ a : A j, |p j a - q j a| :=
            (Fin.sum_univ_succ (fun j : Fin (M + 1) => ∑ a : A j, |p j a - q j a|)).symm

private lemma tv_prod_le_sum_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (p q : (i : ι) → A i → ℝ)
    (hp_nn : ∀ i a, 0 ≤ p i a) (hq_nn : ∀ i a, 0 ≤ q i a)
    (hp_sum : ∀ i, ∑ a : A i, p i a = 1) (hq_sum : ∀ i, ∑ a : A i, q i a = 1) :
    ∑ f : (i : ι) → A i, |∏ i, p i (f i) - ∏ i, q i (f i)| ≤
      ∑ i : ι, ∑ a : A i, |p i a - q i a| := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ePi : ((j : Fin (Fintype.card ι)) → A (e j)) ≃ ((i : ι) → A i) :=
    (Equiv.piCongrLeft' (fun i => A i) e.symm).symm
  have hePi_apply : ∀ (g : (j : Fin (Fintype.card ι)) → A (e j)) (j : Fin (Fintype.card ι)),
      ePi g (e j) = g j := fun g j => by
    have h := congrFun (ePi.left_inv g) j
    simpa [ePi] using h
  have hL : ∑ f : (i : ι) → A i, |∏ i, p i (f i) - ∏ i, q i (f i)| =
      ∑ g : (j : Fin (Fintype.card ι)) → A (e j),
        |∏ j, p (e j) (g j) - ∏ j, q (e j) (g j)| := by
    rw [← Fintype.sum_equiv ePi _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1; congr 1
    · rw [← Fintype.prod_equiv e _ _ (fun _ => rfl)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hePi_apply g j]
    · rw [← Fintype.prod_equiv e _ _ (fun _ => rfl)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hePi_apply g j]
  have hR : ∑ i : ι, ∑ a : A i, |p i a - q i a| =
      ∑ j : Fin (Fintype.card ι), ∑ a : A (e j), |p (e j) a - q (e j) a| :=
    (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  rw [hL, hR]
  exact tv_prod_le_sum (fun j => p (e j)) (fun j => q (e j))
    (fun j => hp_nn (e j)) (fun j => hq_nn (e j))
    (fun j => hp_sum (e j)) (fun j => hq_sum (e j))

private lemma finProb_sub_le_tv {Out : Type*} [Fintype Out] (P Q : Out → ℝ)
    (hP_sum : ∑ x, P x = 1) (hQ_sum : ∑ x, Q x = 1) (G : Out → Prop) [DecidablePred G] :
    (∑ x : Out, if G x then P x else 0) - (∑ x : Out, if G x then Q x else 0) ≤
      (1 / 2 : ℝ) * ∑ x : Out, |P x - Q x| := by
  have h1 : (∑ x : Out, if G x then P x else 0) - (∑ x : Out, if G x then Q x else 0) =
      ∑ x : Out, if G x then P x - Q x else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  have h2 : ∑ x : Out, (if G x then P x - Q x else 0) ≤ ∑ x : Out, max (P x - Q x) 0 := by
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h3 : ∑ x : Out, (P x - Q x) = 0 := by
    rw [Finset.sum_sub_distrib, hP_sum, hQ_sum, sub_self]
  have h4 : ∑ x : Out, |P x - Q x| = 2 * ∑ x : Out, max (P x - Q x) 0 := by
    have hpt : ∀ x : Out, |P x - Q x| = 2 * max (P x - Q x) 0 - (P x - Q x) := by
      intro x
      rcases le_total 0 (P x - Q x) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · rw [abs_of_nonpos h, max_eq_right h]; ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h3, sub_zero]
  linarith

/-! ### Section 2: Block Normalization and Stopped Root Case -/

/-- Canonical normalized block `B₀ = (m, 1, 0)` in dimension `d`. -/
private def canonBlock (d m : ℕ) (hm : 1 ≤ m) : Block d :=
  ⟨m, hm, 0, fun _ => 0⟩

private lemma canonBlock_D (d m : ℕ) (hm : 1 ≤ m) : (canonBlock d m hm).D = 1 := by
  unfold canonBlock Block.D; norm_num

/-- Normalize an indexed copy `T` from block `B` into `canonBlock d m hm`. -/
private def normIdxCopy {d : ℕ} (B : Block d) (T : IndexedCopy d) : IndexedCopy d :=
  ⟨T.m, T.hm, normalizeCopy B T.T⟩

private lemma normIdxCopy_inBlock {d : ℕ} {m : ℕ} {hm : 1 ≤ m} {B : Block d} (hBm : B.m = m)
    {T : IndexedCopy d} (hTB : InBlock T B) :
    InBlock (normIdxCopy B T) (canonBlock d m hm) := by
  have hD_pos : 0 < B.D := by unfold Block.D; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hTB.1.trans hBm
  · rw [canonBlock_D]; dsimp only [normIdxCopy, normalizeCopy]
    rw [le_div_iff₀ hD_pos, one_mul]; exact hTB.2.1
  · rw [canonBlock_D]; dsimp only [normIdxCopy, normalizeCopy]
    rw [div_lt_iff₀ hD_pos]; linarith [hTB.2.2.1]
  · intro i
    rw [canonBlock_D]; dsimp only [normIdxCopy, normalizeCopy, canonBlock]
    simp only [Int.cast_zero, mul_zero, zero_add, mul_one]
    constructor
    · exact div_nonneg (by linarith [(hTB.2.2.2 i).1]) hD_pos.le
    · rw [div_lt_iff₀ hD_pos, one_mul]; linarith [(hTB.2.2.2 i).2]

private lemma paramCellIdx_normIdxCopy {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ)
    (hm : 1 ≤ m) (B : Block d) (k : ℕ) (T : IndexedCopy d) :
    paramCellIdx p m P0 delta (canonBlock d m hm) k (normIdxCopy B T) =
      paramCellIdx p m P0 delta B k T := by
  unfold paramCellIdx normIdxCopy normalizeCopy
  rw [canonBlock_D]
  simp [canonBlock]

private lemma commonParamDepth_normIdxCopy {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ)
    (hm : 1 ≤ m) (B : Block d) (T₁ T₂ : IndexedCopy d) :
    commonParamDepth p m P0 delta (canonBlock d m hm) (normIdxCopy B T₁) (normIdxCopy B T₂) =
      commonParamDepth p m P0 delta B T₁ T₂ := by
  unfold commonParamDepth
  simp only [paramCellIdx_normIdxCopy]

private lemma familyCap_normIdxCopy {d : ℕ} [NeZero d] (p : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (R : StageRealization d p m) (B : Block d) (F : Finset (IndexedCopy d)) :
    familyCap p m R (canonBlock d m hm) (F.image (normIdxCopy B)) =
      familyCap p m R B F := by
  unfold familyCap
  rw [treeCapacity_image_eq]
  congr 1; ext T₁ T₂
  exact commonParamDepth_normIdxCopy p m R.P0 R.delta hm B T₁ T₂

private lemma union_normIdxCopy_volume {d : ℕ} (B : Block d) (F : Finset (IndexedCopy d))
    (Ω : Set (Euc d)) :
    volume (⋃ T ∈ F, T.T.apply '' Ω) =
      ENNReal.ofReal (B.D ^ d) * volume (⋃ T' ∈ F.image (normIdxCopy B), T'.T.apply '' Ω) := by
  have hD_pos : 0 < B.D := by unfold Block.D; positivity
  let φ : Homothety d := ⟨fun i => B.D * (B.j i : ℝ), B.D, hD_pos⟩
  have hφ_comp : ∀ (T : IndexedCopy d) (w : Euc d),
      T.T.apply w = φ.apply ((normIdxCopy B T).T.apply w) := by
    intro T w; ext i
    simp only [Homothety.apply, φ, normIdxCopy, normalizeCopy]
    field_simp [hD_pos.ne']
    ring
  have hEq : (⋃ T ∈ F, T.T.apply '' Ω) =
      φ.apply '' (⋃ T' ∈ F.image (normIdxCopy B), T'.T.apply '' Ω) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨T, hTF, w, hw, rfl⟩
      exact ⟨(normIdxCopy B T).T.apply w, ⟨normIdxCopy B T, ⟨T, hTF, rfl⟩, w, hw, rfl⟩,
        (hφ_comp T w).symm⟩
    · rintro ⟨y, ⟨T', ⟨T, hTF, rfl⟩, w, hw, rfl⟩, rfl⟩
      exact ⟨T, hTF, w, hw, hφ_comp T w⟩
  rw [hEq, volume_homothety_image]

private lemma inBlock_canon_apply_subset_box3 {d : ℕ} [NeZero d] {m : ℕ} {hm : 1 ≤ m}
    {T : IndexedCopy d} (hT : InBlock T (canonBlock d m hm)) {S : Set (Euc d)}
    (hS : S ⊆ unitCube d) :
    T.T.apply '' S ⊆ box3 d := by
  rintro z ⟨w, hw, rfl⟩ i _
  have hwQ := hS hw i (Set.mem_univ i)
  have hD1 : (canonBlock d m hm).D = 1 := canonBlock_D d m hm
  have hL1 : 1 ≤ T.T.L := by have := hT.2.1; linarith
  have hL2 : T.T.L < 2 := by have := hT.2.2.1; linarith
  have hb0 : 0 ≤ T.T.b i := by have := (hT.2.2.2 i).1; simp [canonBlock] at this; exact this
  have hb1 : T.T.b i < 1 := by have := (hT.2.2.2 i).2; simp [canonBlock] at this; exact this
  simp only [Set.mem_Icc, Homothety.apply]
  constructor <;> nlinarith [hwQ.1, hwQ.2]

private lemma stopped_root_union_bound {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    (p : ℝ) (hp : 1 < p) (m : ℕ) (hm : 1 ≤ m) (R : StageRealization d p m)
    (F : Finset (IndexedCopy d)) (hF : F.Nonempty)
    (hFB : ∀ T ∈ F, InBlock T (canonBlock d m hm))
    (hstop : ∃ T ∈ F, stopDepth p m R.P0 R.delta (canonBlock d m hm) F T = 0) :
    volume (⋃ T ∈ F, T.T.apply '' R.Omega) ≤
      ENNReal.ofReal (unionConst p * familyCap p m R (canonBlock d m hm) F) := by
  let B₀ := canonBlock d m hm
  have hdelta_pos : 0 < R.delta := by unfold StageRealization.delta; positivity
  rcases hstop with ⟨T₀, _, hT₀_stop⟩
  have h0_cond : 2 ^ (m + 1) <
      ((F.filter (fun _ => True)).image (fun S => paramCellIdx p m R.P0 R.delta B₀ 1 S)).card := by
    unfold stopDepth at hT₀_stop
    split_ifs at hT₀_stop with hex
    · have hspec := (Nat.find_spec hex).2
      rw [hT₀_stop] at hspec
      simpa using hspec
    · omega
  have hall_stop : ∀ T, stopDepth p m R.P0 R.delta B₀ F T = 0 := by
    intro T
    unfold stopDepth
    have hex : ∃ j < m, 2 ^ (m + 1) <
        ((F.filter (fun S => j = 0 ∨ paramCellIdx p m R.P0 R.delta B₀ j S =
            paramCellIdx p m R.P0 R.delta B₀ j T)).image
          (fun S => paramCellIdx p m R.P0 R.delta B₀ (j + 1) S)).card :=
      ⟨0, by omega, by simpa using h0_cond⟩
    simp only [hex, ↓reduceDIte]
    exact Nat.le_zero.mp (Nat.find_min' hex ⟨by omega, by simpa using h0_cond⟩)
  have hshort_zero : ∀ T₁ T₂, shortenedCommonDepth p m R.P0 R.delta B₀ F T₁ T₂ = 0 := by
    intro T₁ T₂; unfold shortenedCommonDepth; simp [hall_stop]
  have hcap'_eq_one : treeCapacity F (shortenedCommonDepth p m R.P0 R.delta B₀ F) = 1 := by
    unfold treeCapacity
    have hE1 : ∀ μ, IsProbOn F μ → treeEnergy F (shortenedCommonDepth p m R.P0 R.delta B₀ F) μ = 1 := by
      intro μ hμ
      unfold treeEnergy
      simp only [hshort_zero, pow_zero, one_mul]
      have hpull : ∑ v ∈ F, ∑ w ∈ F, μ v * μ w = (∑ v ∈ F, μ v) * (∑ w ∈ F, μ w) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      rw [hpull, hμ.2, mul_one]
    have hSet : {E : ℝ | ∃ μ : IndexedCopy d → ℝ, IsProbOn F μ ∧
        E = treeEnergy F (shortenedCommonDepth p m R.P0 R.delta B₀ F) μ} = {1} := by
      ext E; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨μ, hμ, rfl⟩; exact hE1 μ hμ
      · rintro rfl
        obtain ⟨x₀, hx₀⟩ := hF
        have hprob : IsProbOn F (fun x => if x = x₀ then (1 : ℝ) else 0) :=
          ⟨fun x _ => by dsimp only; split_ifs <;> norm_num, by simp [hx₀]⟩
        exact ⟨_, hprob, (hE1 _ hprob).symm⟩
    rw [hSet, csInf_singleton, inv_one]
  have hlift := lem_4_2_lifting_proved d p m R.P0 R.delta hdelta_pos B₀ rfl F hF hFB
  rw [hcap'_eq_one] at hlift
  have hcap_ge : (1 / 2 : ℝ) ≤ familyCap p m R B₀ F := by
    unfold familyCap; linarith
  have hsub : (⋃ T ∈ F, T.T.apply '' R.Omega) ⊆ box3 d := by
    refine Set.iUnion₂_subset fun T hTF => ?_
    exact inBlock_canon_apply_subset_box3 (hFB T hTF) (envelopeOmega_subset_unitCube p m R.P0 R.ω R.zeta)
  calc volume (⋃ T ∈ F, T.T.apply '' R.Omega)
      ≤ volume (box3 d) := measure_mono hsub
    _ = ENNReal.ofReal ((3 : ℝ) ^ d) := volume_box3 d
    _ ≤ ENNReal.ofReal (unionConst p * familyCap p m R B₀ F) := by
        apply ENNReal.ofReal_le_ofReal
        have h3d : (3 : ℝ) ^ d ≤ 9 := by rcases hd with rfl | rfl <;> norm_num
        have hC : 18 ≤ unionConst p := by unfold unionConst; linarith
        nlinarith

/-! ### Section 3: Candidate Shortened Trees, `FiniteRootedTree`, and Counting `≤ countNU` -/

/-- Deterministic cell-parent map sending a depth-`k` (`k ≥ 2`) cell label to its depth-`(k-1)` parent. -/
private def cellParent {d : ℕ} (p : ℝ) (m P0 : ℕ)
    (v : ℕ × ((Fin d → ℤ) × ℤ)) : ℕ × ((Fin d → ℤ) × ℤ) :=
  let M : ℤ := (2 ^ subdivExp p m P0 v.1 : ℕ)
  (v.1 - 1, (fun i => v.2.1 i / M, v.2.2 / M))

private lemma cellParent_fst {d : ℕ} (p : ℝ) (m P0 : ℕ) (v : ℕ × ((Fin d → ℤ) × ℤ)) :
    (cellParent p m P0 v).1 = v.1 - 1 := rfl

private lemma floor_div_nat_eq' {x : ℝ} {M : ℕ} (hM : 0 < M) :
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

private lemma cellParent_paramCellIdx {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ)
    (B : Block d) {k : ℕ} (hk : 2 ≤ k) (T : IndexedCopy d) :
    cellParent p m P0 (k, paramCellIdx p m P0 delta B k T) =
      (k - 1, paramCellIdx p m P0 delta B (k - 1) T) := by
  set diff := subdivExp p m P0 k
  set M : ℕ := 2 ^ diff
  have hM_pos : 0 < M := by positivity
  have hratio : delta * meshRho p m P0 (k - 1) = (M : ℝ) * (delta * meshRho p m P0 k) := by
    have hexp : rhoExp p m P0 (k - 1) + diff = rhoExp p m P0 k :=
      Nat.add_sub_of_le (rhoExp_mono p m P0 (by omega))
    have h2 : meshRho p m P0 (k - 1) = (M : ℝ) * meshRho p m P0 k := by
      unfold meshRho
      have hMcast : (M : ℝ) = (2 : ℝ) ^ (diff : ℤ) := by simp [M]
      rw [hMcast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    rw [h2]; ring
  have hdiv : ∀ u : ℝ,
      ⌊u / (delta * meshRho p m P0 (k - 1))⌋ = ⌊u / (delta * meshRho p m P0 k)⌋ / (M : ℤ) := by
    intro u
    rw [hratio, mul_comm (M : ℝ), ← div_div, floor_div_nat_eq' hM_pos]
  unfold cellParent paramCellIdx
  simp only [Prod.mk.injEq, true_and]
  constructor
  · ext i; exact (hdiv _).symm
  · exact (hdiv _).symm

/-- Number of coordinate cells per axis at depth `k`: `M_k = (δ ρ_k)⁻¹ = 2^{deltaExp + rhoExp k}`. -/
private def cellCountAxis (p : ℝ) (m P0 deltaExp k : ℕ) : ℕ :=
  2 ^ (deltaExp + rhoExp p m P0 k)

private lemma cellCountAxis_mul_step (p : ℝ) (m P0 deltaExp k : ℕ) :
    (cellCountAxis p m P0 deltaExp k : ℝ) *
      ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 k) = 1 := by
  unfold cellCountAxis meshRho
  push_cast
  rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have : ((deltaExp + rhoExp p m P0 k : ℕ) : ℤ) + (-(deltaExp : ℤ) + -(rhoExp p m P0 k : ℤ)) = 0 := by
    push_cast; ring
  rw [this, zpow_zero]

private lemma cellCountAxis_pow_eq (d : ℕ) (p : ℝ) (m P0 deltaExp k : ℕ) :
    ((cellCountAxis p m P0 deltaExp k ^ (d + 1) : ℕ) : ℝ) =
      ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 k) ^ (-((d + 1 : ℕ) : ℤ)) := by
  have h1 : (cellCountAxis p m P0 deltaExp k : ℝ) =
      ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 k)⁻¹ :=
    eq_inv_of_mul_eq_one_left (cellCountAxis_mul_step p m P0 deltaExp k)
  rw [Nat.cast_pow, h1, inv_pow, ← zpow_natCast, ← zpow_neg]

/-- Valid depth-`k` cell labels `(k, idx)` in the normalized block `B₀`. -/
private def depthLabelSet (d : ℕ) (p : ℝ) (m P0 deltaExp k : ℕ) :
    Finset (ℕ × ((Fin d → ℤ) × ℤ)) :=
  let M : ℤ := (cellCountAxis p m P0 deltaExp k : ℤ)
  let coords : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Ico 0 M)
  (coords ×ˢ Finset.Ico 0 M).image (fun idx => (k, idx))

private lemma depthLabelSet_card (d : ℕ) (p : ℝ) (m P0 deltaExp k : ℕ) :
    (depthLabelSet d p m P0 deltaExp k).card = cellCountAxis p m P0 deltaExp k ^ (d + 1) := by
  unfold depthLabelSet
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    Finset.card_product, Fintype.card_piFinset]
  simp [Int.card_Ico, pow_succ]

/-- Full finite vertex label alphabet across depths `1 ≤ k ≤ m`. -/
private def labelAlpha (d : ℕ) (p : ℝ) (m P0 deltaExp : ℕ) :
    Finset (ℕ × ((Fin d → ℤ) × ℤ)) :=
  (Finset.Icc 1 m).biUnion (depthLabelSet d p m P0 deltaExp)

private lemma labelAlpha_card_cast (d : ℕ) (p : ℝ) (m P0 deltaExp : ℕ) :
    ((labelAlpha d p m P0 deltaExp).card : ℝ) =
      ∑ k ∈ Finset.Icc 1 m,
        ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 k) ^ (-((d + 1 : ℕ) : ℤ)) := by
  unfold labelAlpha
  rw [Finset.card_biUnion]
  · rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [depthLabelSet_card, cellCountAxis_pow_eq]
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

private lemma mem_labelAlpha_iff {d : ℕ} {p : ℝ} {m P0 deltaExp : ℕ}
    {v : ℕ × ((Fin d → ℤ) × ℤ)} :
    v ∈ labelAlpha d p m P0 deltaExp ↔
      1 ≤ v.1 ∧ v.1 ≤ m ∧
      (∀ i : Fin d, 0 ≤ v.2.1 i ∧ v.2.1 i < (cellCountAxis p m P0 deltaExp v.1 : ℤ)) ∧
      0 ≤ v.2.2 ∧ v.2.2 < (cellCountAxis p m P0 deltaExp v.1 : ℤ) := by
  unfold labelAlpha depthLabelSet
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_product,
    Fintype.mem_piFinset, Finset.mem_Ico]
  constructor
  · rintro ⟨k, ⟨hk1, hkm⟩, idx, ⟨h1, h2⟩, rfl⟩
    exact ⟨hk1, hkm, h1, h2⟩
  · rintro ⟨hk1, hkm, h1, h2⟩
    exact ⟨v.1, ⟨hk1, hkm⟩, v.2, ⟨h1, h2⟩, rfl⟩

private lemma paramCellIdx_mem_labelAlpha {d : ℕ} {p : ℝ} {m P0 deltaExp k : ℕ}
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {T : IndexedCopy d} (hT : InBlock T (canonBlock d m hm)) :
    (k, paramCellIdx p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) k T) ∈
      labelAlpha d p m P0 deltaExp := by
  rw [mem_labelAlpha_iff]
  have hD1 : (canonBlock d m hm).D = 1 := canonBlock_D d m hm
  set step := (2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 k
  have hM_mul : (cellCountAxis p m P0 deltaExp k : ℝ) * step = 1 :=
    cellCountAxis_mul_step p m P0 deltaExp k
  have hdiv_eq : ∀ u : ℝ, u / step = u * (cellCountAxis p m P0 deltaExp k : ℝ) := fun u => by
    have : step⁻¹ = (cellCountAxis p m P0 deltaExp k : ℝ) := by
      rw [eq_comm]; exact eq_inv_of_mul_eq_one_left hM_mul
    rw [div_eq_mul_inv, this]
  refine ⟨hk1, hkm, fun i => ?_, ?_⟩
  · dsimp only [paramCellIdx]
    rw [hD1]; simp only [canonBlock, Int.cast_zero, mul_zero, sub_zero, div_one]
    have hb0 : 0 ≤ T.T.b i := by have := (hT.2.2.2 i).1; simp [canonBlock] at this; exact this
    have hb1 : T.T.b i < 1 := by have := (hT.2.2.2 i).2; simp [canonBlock] at this; exact this
    rw [hdiv_eq]
    constructor
    · exact Int.floor_nonneg.mpr (by positivity)
    · rw [Int.floor_lt]; push_cast
      have hM_pos : (0 : ℝ) < (cellCountAxis p m P0 deltaExp k : ℝ) := by unfold cellCountAxis; positivity
      nlinarith
  · dsimp only [paramCellIdx]
    rw [hD1]; simp only [div_one]
    have hL1 : 1 ≤ T.T.L := by have := hT.2.1; linarith
    have hL2 : T.T.L < 2 := by have := hT.2.2.1; linarith
    rw [hdiv_eq]
    constructor
    · exact Int.floor_nonneg.mpr (mul_nonneg (by linarith) (by positivity))
    · rw [Int.floor_lt]; push_cast
      have hM_pos : (0 : ℝ) < (cellCountAxis p m P0 deltaExp k : ℝ) := by unfold cellCountAxis; positivity
      nlinarith

/-- A valid candidate shortened tree at stage `m`: a nonempty subset `V ⊆ labelAlpha` of size `≤ Λ`
closed under `cellParent` for depths `≥ 2`. -/
private structure ValidTree (d : ℕ) (p : ℝ) (m P0 deltaExp : ℕ) where
  V : Finset (ℕ × ((Fin d → ℤ) × ℤ))
  hV_ne : V.Nonempty
  hV_sub : V ⊆ labelAlpha d p m P0 deltaExp
  hV_card : V.card ≤ stageLambda m
  hV_closed : ∀ v ∈ V, 2 ≤ v.1 → cellParent p m P0 v ∈ V

private lemma ValidTree.ext {d : ℕ} {p : ℝ} {m P0 deltaExp : ℕ}
    {T₁ T₂ : ValidTree d p m P0 deltaExp} (h : T₁.V = T₂.V) : T₁ = T₂ := by
  cases T₁; cases T₂; simp only [mk.injEq]; exact h

private noncomputable instance {d : ℕ} {p : ℝ} {m P0 deltaExp : ℕ} :
    Fintype (ValidTree d p m P0 deltaExp) := by
  refine Fintype.ofInjective
    (fun T : ValidTree d p m P0 deltaExp =>
      (⟨T.V, Finset.mem_powerset.mpr T.hV_sub⟩ : (labelAlpha d p m P0 deltaExp).powerset)) ?_
  intro T₁ T₂ h
  exact ValidTree.ext (congrArg Subtype.val h)

private lemma card_validTree_le_countNU (d : ℕ) (p : ℝ) (m P0 deltaExp : ℕ) :
    (Fintype.card (ValidTree d p m P0 deltaExp) : ℝ) ≤ countNU d p m P0 deltaExp := by
  let α := {v // v ∈ labelAlpha d p m P0 deltaExp}
  let enc : ValidTree d p m P0 deltaExp → (Fin (stageLambda m) → Option α) := fun T i =>
    if hi : i.1 < T.V.card then
      let v := (T.V.equivFin.symm ⟨i.1, hi⟩)
      some ⟨v.1, T.hV_sub v.2⟩
    else
      none
  have henc_inj : Function.Injective enc := by
    intro T₁ T₂ heq
    apply ValidTree.ext
    ext v
    have hiff : ∀ T : ValidTree d p m P0 deltaExp,
        v ∈ T.V ↔ ∃ i : Fin (stageLambda m), (enc T i).map Subtype.val = some v := by
      intro T
      constructor
      · intro hv
        let idx := T.V.equivFin ⟨v, hv⟩
        have hlt : idx.1 < stageLambda m := lt_of_lt_of_le idx.2 T.hV_card
        refine ⟨⟨idx.1, hlt⟩, ?_⟩
        dsimp only [enc]
        simp only [idx.2, ↓reduceDIte, Fin.eta, Option.map_some]
        congr 1
        exact congrArg Subtype.val (Equiv.symm_apply_apply T.V.equivFin ⟨v, hv⟩)
      · rintro ⟨i, hi⟩
        dsimp only [enc] at hi
        split_ifs at hi with hlt
        · simp only [Option.map_some, Option.some.injEq] at hi
          rw [← hi]
          exact (T.V.equivFin.symm ⟨i.1, hlt⟩).2
        · simp at hi
    rw [hiff T₁, hiff T₂, heq]
  have hcard_nat : Fintype.card (ValidTree d p m P0 deltaExp) ≤
      (1 + (labelAlpha d p m P0 deltaExp).card) ^ (stageLambda m) := by
    have h1 := Fintype.card_le_of_injective enc henc_inj
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_coe, Fintype.card_fin] at h1
    simpa [add_comm] using h1
  have hcard_r : (Fintype.card (ValidTree d p m P0 deltaExp) : ℝ) ≤
      ((1 + (labelAlpha d p m P0 deltaExp).card : ℕ) : ℝ) ^ (stageLambda m) := by
    exact_mod_cast hcard_nat
  unfold countNU
  rw [← labelAlpha_card_cast d p m P0 deltaExp]
  refine le_trans hcard_r (pow_le_pow_left₀ (by positivity) ?_ (stageLambda m))
  push_cast; linarith

/-- Parent function on `Option {v // v ∈ T.V}`. -/
private def validTreeParent {d : ℕ} {p : ℝ} {m P0 deltaExp : ℕ}
    (T : ValidTree d p m P0 deltaExp) : Option {v // v ∈ T.V} → Option {v // v ∈ T.V}
  | none => none
  | some v => if h : 2 ≤ v.1.1 then some ⟨cellParent p m P0 v.1, T.hV_closed v.1 v.2 h⟩ else none

/-- Convert a `ValidTree` into a `FiniteRootedTree` (with `none` as root, `some v` as nonroot). -/
private def ValidTree.toTree {d : ℕ} {p : ℝ} {m P0 deltaExp : ℕ}
    (T : ValidTree d p m P0 deltaExp) : FiniteRootedTree where
  V := Option {v // v ∈ T.V}
  root := none
  depth := fun u => match u with | none => 0 | some v => v.1.1
  parent := validTreeParent T
  hdepth_root := rfl
  hparent_root := rfl
  hdepth_parent := by
    intro u hu
    cases u with
    | none => exact absurd rfl hu
    | some v =>
      have hv1 : 1 ≤ v.1.1 := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).1
      dsimp only [validTreeParent]
      split_ifs with h2
      · change (cellParent p m P0 v.1).1 + 1 = v.1.1
        rw [cellParent_fst]; omega
      · change 0 + 1 = v.1.1; omega
  leaves := Finset.univ.filter (fun u : Option {v // v ∈ T.V} =>
    u ≠ none ∧ ∀ w : Option {v // v ∈ T.V}, w ≠ none → validTreeParent T w ≠ u)
  hleaves_ne := by
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := Finset.exists_max_image T.V Prod.fst T.hV_ne
    refine ⟨some ⟨v₀, hv₀_mem⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, by simp, fun w hw heq => ?_⟩
    cases w with
    | none => exact hw rfl
    | some v =>
      dsimp only [validTreeParent] at heq
      split_ifs at heq with h2
      · simp only [Option.some.injEq, Subtype.mk.injEq] at heq
        have hle := hv₀_max v.1 v.2
        have hdepth := cellParent_fst p m P0 v.1
        rw [heq] at hdepth
        omega
  hleaves_no_child := by
    intro u hu w hw
    exact (Finset.mem_filter.mp hu).2.2 w hw

private lemma mem_toTree_leaves_iff {d : ℕ} {p : ℝ} {m P0 deltaExp : ℕ}
    (T : ValidTree d p m P0 deltaExp) (u : Option {v // v ∈ T.V}) :
    (u : T.toTree.V) ∈ T.toTree.leaves ↔
      u ≠ none ∧ ∀ w : Option {v // v ∈ T.V}, w ≠ none → validTreeParent T w ≠ u := by
  change u ∈ Finset.univ.filter (fun x : Option {v // v ∈ T.V} =>
    x ≠ none ∧ ∀ w : Option {v // v ∈ T.V}, w ≠ none → validTreeParent T w ≠ x) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma ValidTree.toTree_depth_le {d : ℕ} {p : ℝ} {m P0 deltaExp : ℕ}
    (T : ValidTree d p m P0 deltaExp) (u : T.toTree.V) :
    T.toTree.depth u ≤ m := by
  cases u with
  | none => exact Nat.zero_le m
  | some v => exact (mem_labelAlpha_iff.mp (T.hV_sub v.2)).2.1

/-- Representative homothety of a vertex in `T.V` inside `canonBlock d m hm`. -/
private def ValidTree.repOf {d : ℕ} {p : ℝ} {m P0 deltaExp : ℕ} (hm : 1 ≤ m)
    (v : ℕ × ((Fin d → ℤ) × ℤ)) : Homothety d :=
  paramCellRep p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) v.1 v.2

private lemma ValidTree.repOf_bounds {d : ℕ} {p : ℝ} {m P0 deltaExp : ℕ} (hm : 1 ≤ m)
    {v : ℕ × ((Fin d → ℤ) × ℤ)} (hv : v ∈ labelAlpha d p m P0 deltaExp) :
    let Tv := ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v
    1 ≤ Tv.L ∧ Tv.L < 2 ∧ ∀ j : Fin d, 0 ≤ Tv.b j ∧ Tv.b j < 1 := by
  have hmem := mem_labelAlpha_iff.mp hv
  set step := (2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 v.1
  have hstep_pos : 0 < step := by have := meshRho_pos p m P0 v.1; positivity
  have hM_mul : (cellCountAxis p m P0 deltaExp v.1 : ℝ) * step = 1 :=
    cellCountAxis_mul_step p m P0 deltaExp v.1
  have hD1 : (canonBlock d m hm).D = 1 := canonBlock_D d m hm
  dsimp only [ValidTree.repOf, paramCellRep]
  rw [hD1]
  have h2_nn : (0 : ℝ) ≤ (v.2.2 : ℝ) * step := mul_nonneg (by exact_mod_cast hmem.2.2.2.1) hstep_pos.le
  have h2_lt : (v.2.2 : ℝ) * step < 1 := by
    have hlt : (v.2.2 : ℝ) < (cellCountAxis p m P0 deltaExp v.1 : ℝ) := by exact_mod_cast hmem.2.2.2.2
    nlinarith
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [one_mul, max_eq_right h2_nn]; linarith
  · rw [one_mul, max_eq_right h2_nn]; linarith
  · simp only [canonBlock, Int.cast_zero, zero_add, one_mul]
    have h1_nn : (0 : ℝ) ≤ (v.2.1 j : ℝ) * step :=
      mul_nonneg (by exact_mod_cast (hmem.2.2.1 j).1) hstep_pos.le
    have h1_lt : (v.2.1 j : ℝ) * step < 1 := by
      have hlt : (v.2.1 j : ℝ) < (cellCountAxis p m P0 deltaExp v.1 : ℝ) := by
        exact_mod_cast (hmem.2.2.1 j).2
      nlinarith
    exact ⟨h1_nn, h1_lt⟩

/-- Representative list `(k, T_v)` of a `ValidTree`. -/
private def ValidTree.repsOf {d : ℕ} {p : ℝ} {m P0 deltaExp : ℕ} (hm : 1 ≤ m)
    (T : ValidTree d p m P0 deltaExp) : Finset (ℕ × Homothety d) :=
  T.V.image (fun v => (v.1, ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v))

/-- Depth-1 ancestor of a vertex in `T.toTree` (returns `none` for root). -/
private def ValidTree.depth1Anc {d : ℕ} {p : ℝ} {m P0 deltaExp : ℕ}
    (T : ValidTree d p m P0 deltaExp) (u : T.toTree.V) : T.toTree.V :=
  T.toTree.anc (T.toTree.depth u - 1) u

private lemma toTree_depth_anc {d : ℕ} {p : ℝ} {m P0 deltaExp : ℕ}
    (T : ValidTree d p m P0 deltaExp) (u : T.toTree.V) :
    ∀ k ≤ T.toTree.depth u, T.toTree.depth (T.toTree.anc k u) + k = T.toTree.depth u
  | 0, _ => by simp [FiniteRootedTree.anc]
  | k + 1, hk => by
      have ih := toTree_depth_anc T u k (Nat.le_of_succ_le hk)
      have hne : T.toTree.anc k u ≠ T.toTree.root := by
        intro heq; rw [heq, T.toTree.hdepth_root] at ih; omega
      have hp := T.toTree.hdepth_parent (T.toTree.anc k u) hne
      simp only [FiniteRootedTree.anc]
      omega

private lemma toTree_anc_add {d : ℕ} {p : ℝ} {m P0 deltaExp : ℕ}
    (T : ValidTree d p m P0 deltaExp) (j k : ℕ) (u : T.toTree.V) :
    T.toTree.anc (j + k) u = T.toTree.anc j (T.toTree.anc k u) := by
  induction j with
  | zero => simp [FiniteRootedTree.anc]
  | succ j ih => rw [Nat.succ_add, FiniteRootedTree.anc, ih, FiniteRootedTree.anc]

private lemma toTree_depth1Anc_eq_of_isAnc {d : ℕ} {p : ℝ} {m P0 deltaExp : ℕ}
    (T : ValidTree d p m P0 deltaExp) {u w : T.toTree.V}
    (hu : u ≠ T.toTree.root) (hanc : T.toTree.IsAnc u w) :
    T.depth1Anc u = T.depth1Anc w := by
  rcases hanc with ⟨k, hk, rfl⟩
  have hdu : 1 ≤ T.toTree.depth (T.toTree.anc k w) := by
    have := T.toTree.hdepth_parent (T.toTree.anc k w) hu; omega
  have hdw := toTree_depth_anc T w k hk
  unfold ValidTree.depth1Anc
  rw [← toTree_anc_add]
  congr 1; omega

/-- Skip predicate `skipV z u` on `T.toTree`: true iff `u = some v` has `v.1 ≤ a_i(z)` where `i` is
the depth-1 ancestor of `u`. -/
private def ValidTree.skipV {d : ℕ} [NeZero d] {p : ℝ} {m P0 deltaExp : ℕ} (hm : 1 ≤ m)
    (T : ValidTree d p m P0 deltaExp) (z : Euc d) (u : T.toTree.V) : Bool :=
  match u with
  | none => false
  | some v =>
    match T.depth1Anc (some v) with
    | none => false
    | some v1 =>
      decide (v.1.1 ≤ enlargedSkip p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ)))
        (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v1.1) z)

private lemma ValidTree.skipCount_le_enlargedSkip {d : ℕ} [NeZero d] {p : ℝ} {m P0 deltaExp : ℕ}
    (hm : 1 ≤ m) (T : ValidTree d p m P0 deltaExp) (z : Euc d) {w : T.toTree.V}
    (hw : w ∈ T.toTree.leaves) :
    ∃ v1 : {v // v ∈ T.V},
      T.depth1Anc w = some v1 ∧
      T.toTree.skipCount (T.skipV hm z) w ≤
        enlargedSkip p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ)))
          (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v1.1) z := by
  have hw_ne : w ≠ T.toTree.root := ((mem_toTree_leaves_iff T w).mp hw).1
  have hdw_pos : 1 ≤ T.toTree.depth w := by
    have := T.toTree.hdepth_parent w hw_ne; omega
  have hd1_depth : T.toTree.depth (T.depth1Anc w) = 1 := by
    have := toTree_depth_anc T w (T.toTree.depth w - 1) (Nat.sub_le _ _)
    unfold ValidTree.depth1Anc; omega
  cases hanc1 : T.depth1Anc w with
  | none =>
    rw [hanc1] at hd1_depth
    change 0 = 1 at hd1_depth; omega
  | some v1 =>
    refine ⟨v1, rfl, ?_⟩
    set a := enlargedSkip p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ)))
      (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v1.1) z
    unfold FiniteRootedTree.skipCount
    let S := Finset.univ.filter (fun u : T.toTree.V => u ≠ T.toTree.root ∧ T.toTree.IsAnc u w ∧ T.skipV hm z u = true)
    have hinj : Set.InjOn T.toTree.depth (S : Set T.toTree.V) := by
      intro u₁ h1 u₂ h2 hdeq
      rcases (Finset.mem_filter.mp h1).2.2.1 with ⟨k₁, hk₁, rfl⟩
      rcases (Finset.mem_filter.mp h2).2.2.1 with ⟨k₂, hk₂, rfl⟩
      have h1' := toTree_depth_anc T w k₁ hk₁
      have h2' := toTree_depth_anc T w k₂ hk₂
      have : k₁ = k₂ := by omega
      rw [this]
    have hsub : S.image T.toTree.depth ⊆ Finset.Icc 1 a := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
      rcases (Finset.mem_filter.mp hu).2 with ⟨hu_ne, hu_anc, hu_skip⟩
      cases u with
      | none => exact absurd rfl hu_ne
      | some v =>
        have h1 : 1 ≤ v.1.1 := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).1
        have hsame := toTree_depth1Anc_eq_of_isAnc T hu_ne hu_anc
        rw [hanc1] at hsame
        dsimp only [ValidTree.skipV] at hu_skip
        rw [hsame] at hu_skip
        simp only [decide_eq_true_eq] at hu_skip
        exact Finset.mem_Icc.mpr ⟨h1, hu_skip⟩
    calc S.card = (S.image T.toTree.depth).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 a).card := Finset.card_le_card hsub
      _ = a := by simp [Nat.card_Icc]

/-- Relaxed test survival event for a candidate tree `T` under `ω` at `z`. -/
private def ValidTree.TreeSurvives {d : ℕ} [NeZero d] {p : ℝ} {m P0 deltaExp : ℕ} (hm : 1 ≤ m)
    (T : ValidTree d p m P0 deltaExp) (ω : StageSampleSpace d p m P0) (z : Euc d) : Prop :=
  ∃ w ∈ T.toTree.leaves,
    ∀ u : T.toTree.V, u ≠ T.toTree.root → T.toTree.IsAnc u w → T.skipV hm z u = false →
      match u with
      | none => True
      | some v =>
        let Tv := ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v.1
        Tv.inv z ∈ unitCube d ∧
        bitAt d p m P0 ω ⟨v.1.1 - 1, by
          have := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).2.1
          have := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).1
          omega⟩ (Tv.inv z) = true

private def ValidTree.survSet {d : ℕ} [NeZero d] {p : ℝ} {m P0 deltaExp : ℕ} (hm : 1 ≤ m)
    (T : ValidTree d p m P0 deltaExp) (ω : StageSampleSpace d p m P0) : Set (Euc d) :=
  {z ∈ box3 d | T.TreeSurvives hm ω z}

private def ValidTree.Z_tree {d : ℕ} [NeZero d] {p : ℝ} {m P0 deltaExp : ℕ} (hm : 1 ≤ m)
    (T : ValidTree d p m P0 deltaExp) (ω : StageSampleSpace d p m P0) : ℝ :=
  (volume (T.survSet hm ω)).toReal

/-! #### Constructing `mkValidTree` from a non-stopped family `F` in `B₀` -/

private lemma stopDepth_eq_of_same_cell' {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (hdelta : 0 < delta)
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
  have hP_iff : ∀ j ≤ j₁, P₁ j ↔ P₂ j := fun j hj => by dsimp only [P₁, P₂]; rw [hpred j hj]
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
    exact ((Nat.find_eq_iff hex2).mpr ⟨hP2_j1, fun j hj h2 =>
      hmin1 j hj ((hP_iff j (le_of_lt hj)).mpr h2)⟩).symm
  · have hj1_eq : j₁ = m := by
      rw [hj₁_def]; unfold stopDepth
      change (if h : ∃ k, P₁ k then Nat.find h else m) = m
      simp only [hex1, ↓reduceDIte]
    have hno2 : ¬ ∃ k, P₂ k := by
      rintro ⟨k, hk⟩
      have hkm : k < j₁ := hj1_eq ▸ hk.1
      exact hmin1 k hkm ((hP_iff k (le_of_lt hkm)).mpr hk)
    rw [hj1_eq]; unfold stopDepth
    change m = (if h : ∃ k, P₂ k then Nat.find h else m)
    simp only [hno2, ↓reduceDIte]

private lemma sum_pow_le_stageLambda (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (2 ^ (m + 1)) ^ k ≤ stageLambda m := by
  set B := 2 ^ (m + 1)
  have hB : 2 ≤ B := by
    have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [B] using this
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), B ^ k ≤ (B + 1) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hBn : B ^ (n + 1) ≤ (B + 1) ^ n * B := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right B (Nat.pow_le_pow_left (Nat.le_succ B) n)
      have hmul : (B + 1) ^ (n + 1) = (B + 1) ^ n * B + (B + 1) ^ n := by
        rw [pow_succ]; ring
      omega
  have hsub : Finset.Icc 1 m ⊆ Finset.range (m + 1) := by
    intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  calc ∑ k ∈ Finset.Icc 1 m, B ^ k
      ≤ ∑ k ∈ Finset.range (m + 1), B ^ k := Finset.sum_le_sum_of_subset hsub
    _ ≤ (B + 1) ^ m := hgeom m
    _ ≤ (B + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Retained vertex set of a family `F` in `canonBlock d m hm`. -/
private def retainedVerts {d : ℕ} (p : ℝ) (m P0 deltaExp : ℕ) (hm : 1 ≤ m)
    (F : Finset (IndexedCopy d)) : Finset (ℕ × ((Fin d → ℤ) × ℤ)) :=
  F.biUnion (fun T =>
    (Finset.Icc 1 (stopDepth p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) F T)).image
      (fun k => (k, paramCellIdx p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) k T)))

/-- Build the `ValidTree` of retained vertices from a non-stopped family `F` in `B₀`. -/
private def mkValidTree {d : ℕ} (p : ℝ) (m P0 deltaExp : ℕ) (hm : 1 ≤ m)
    (F : Finset (IndexedCopy d)) (hF : F.Nonempty)
    (hFB : ∀ T ∈ F, InBlock T (canonBlock d m hm))
    (hnonstop : ∀ T ∈ F, 1 ≤ stopDepth p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) F T) :
    ValidTree d p m P0 deltaExp := by
  let δ : ℝ := (2 : ℝ) ^ (-(deltaExp : ℤ))
  let B₀ := canonBlock d m hm
  let V := retainedVerts p m P0 deltaExp hm F
  have hV_ne : V.Nonempty := by
    obtain ⟨T₀, hT₀⟩ := hF
    refine ⟨(1, paramCellIdx p m P0 δ B₀ 1 T₀), ?_⟩
    dsimp only [V, retainedVerts]; rw [Finset.mem_biUnion]
    exact ⟨T₀, hT₀, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hnonstop T₀ hT₀⟩, rfl⟩⟩
  have hV_sub : V ⊆ labelAlpha d p m P0 deltaExp := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨T, hTF, hvT⟩
    rcases Finset.mem_image.mp hvT with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    have hkm : k ≤ m := le_trans hk.2 (stopDepth_le_m p m P0 δ B₀ F T)
    exact paramCellIdx_mem_labelAlpha hm hk.1 hkm (hFB T hTF)
  have hV_closed : ∀ v ∈ V, 2 ≤ v.1 → cellParent p m P0 v ∈ V := by
    intro v hv h2
    rcases Finset.mem_biUnion.mp hv with ⟨T, hTF, hvT⟩
    rcases Finset.mem_image.mp hvT with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    dsimp only at h2
    rw [cellParent_paramCellIdx p m P0 δ B₀ h2 T]
    dsimp only [V, retainedVerts]; rw [Finset.mem_biUnion]
    exact ⟨T, hTF, Finset.mem_image.mpr ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩
  have hV_card : V.card ≤ stageLambda m := by
    let Vslice (k : ℕ) := V.filter (fun v => v.1 = k)
    have hslice_bound : ∀ k, 1 ≤ k → k ≤ m → (Vslice k).card ≤ (2 ^ (m + 1)) ^ k := by
      intro k hk1 hkm
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨T₀, hT₀⟩ := hF
          have hst : 1 ≤ stopDepth p m P0 δ B₀ F T₀ := hnonstop T₀ hT₀
          have hnot0 : ¬ (2 ^ (m + 1) <
              ((F.filter (fun S => 0 = 0 ∨ paramCellIdx p m P0 δ B₀ 0 S = paramCellIdx p m P0 δ B₀ 0 T₀)).image
                (fun S => paramCellIdx p m P0 δ B₀ 1 S)).card) := by
            intro hgt
            have hex : ∃ j < m, 2 ^ (m + 1) <
                ((F.filter (fun S => j = 0 ∨ paramCellIdx p m P0 δ B₀ j S = paramCellIdx p m P0 δ B₀ j T₀)).image
                  (fun S => paramCellIdx p m P0 δ B₀ (j + 1) S)).card :=
              ⟨0, by omega, hgt⟩
            have hfind0 : Nat.find hex = 0 := Nat.le_zero.mp (Nat.find_min' hex ⟨by omega, hgt⟩)
            have hst0 : stopDepth p m P0 δ B₀ F T₀ = 0 := by
              unfold stopDepth; simp only [hex, ↓reduceDIte, hfind0]
            omega
          have hsub1 : (Vslice 1).image Prod.snd ⊆ F.image (fun S => paramCellIdx p m P0 δ B₀ 1 S) := by
            intro idx hidx
            rcases Finset.mem_image.mp hidx with ⟨v, hv, rfl⟩
            rcases Finset.mem_filter.mp hv with ⟨hvV, hv1⟩
            rcases Finset.mem_biUnion.mp hvV with ⟨T, hTF, hvT⟩
            rcases Finset.mem_image.mp hvT with ⟨k', _, rfl⟩
            dsimp only at hv1; subst hv1
            exact Finset.mem_image.mpr ⟨T, hTF, rfl⟩
          have hinj1 : Set.InjOn Prod.snd (Vslice 1 : Set (ℕ × ((Fin d → ℤ) × ℤ))) := by
            intro v₁ h1 v₂ h2 heq
            exact Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq
          calc (Vslice 1).card = ((Vslice 1).image Prod.snd).card := (Finset.card_image_of_injOn hinj1).symm
            _ ≤ (F.image (fun S => paramCellIdx p m P0 δ B₀ 1 S)).card := Finset.card_le_card hsub1
            _ ≤ 2 ^ (m + 1) := by simpa using hnot0
            _ = (2 ^ (m + 1)) ^ 1 := (pow_one _).symm
        · have hk1' : 1 ≤ k := by omega
          have hkm' : k ≤ m := by omega
          have ih' := ih hk1' hkm'
          have hpart : Vslice (k + 1) ⊆
              (Vslice k).biUnion (fun u => (Vslice (k + 1)).filter (fun v => cellParent p m P0 v = u)) := by
            intro v hv
            rw [Finset.mem_biUnion]
            rcases Finset.mem_filter.mp hv with ⟨hvV, hvk⟩
            have hpar_mem : cellParent p m P0 v ∈ Vslice k := by
              rw [Finset.mem_filter]
              refine ⟨hV_closed v hvV (by omega), ?_⟩
              rw [cellParent_fst]; omega
            exact ⟨cellParent p m P0 v, hpar_mem, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
          have hdeg : ∀ u ∈ Vslice k,
              ((Vslice (k + 1)).filter (fun v => cellParent p m P0 v = u)).card ≤ 2 ^ (m + 1) := by
            intro u hu
            set ch := (Vslice (k + 1)).filter (fun v => cellParent p m P0 v = u)
            by_cases hne : ch.Nonempty
            · rcases hne with ⟨v₀, hv₀⟩
              have hv₀_filt := Finset.mem_filter.mp hv₀
              have hv₀_V := (Finset.mem_filter.mp hv₀_filt.1).1
              have hv₀_d := (Finset.mem_filter.mp hv₀_filt.1).2
              rcases Finset.mem_biUnion.mp hv₀_V with ⟨T₀, hT₀F, hv₀T⟩
              rcases Finset.mem_image.mp hv₀T with ⟨k', hk', rfl⟩
              dsimp only at hv₀_d; subst hv₀_d
              rw [Finset.mem_Icc] at hk'
              have hu_eq : u = (k, paramCellIdx p m P0 δ B₀ k T₀) := by
                rw [← hv₀_filt.2, cellParent_paramCellIdx p m P0 δ B₀ (by omega) T₀]; simp
              have hnotk : ¬ (2 ^ (m + 1) <
                  ((F.filter (fun S => k = 0 ∨ paramCellIdx p m P0 δ B₀ k S = paramCellIdx p m P0 δ B₀ k T₀)).image
                    (fun S => paramCellIdx p m P0 δ B₀ (k + 1) S)).card) := by
                intro hgt
                have hex : ∃ j < m, 2 ^ (m + 1) <
                    ((F.filter (fun S => j = 0 ∨ paramCellIdx p m P0 δ B₀ j S = paramCellIdx p m P0 δ B₀ j T₀)).image
                      (fun S => paramCellIdx p m P0 δ B₀ (j + 1) S)).card :=
                  ⟨k, by omega, hgt⟩
                have hfind_le : Nat.find hex ≤ k := Nat.find_min' hex ⟨by omega, hgt⟩
                have hst_le : stopDepth p m P0 δ B₀ F T₀ ≤ k := by
                  unfold stopDepth; simp only [hex, ↓reduceDIte]; exact hfind_le
                change 1 ≤ k + 1 ∧ k + 1 ≤ stopDepth p m P0 δ B₀ F T₀ at hk'
                omega
              have hsub_ch : ch.image Prod.snd ⊆
                  (F.filter (fun S => k = 0 ∨ paramCellIdx p m P0 δ B₀ k S = paramCellIdx p m P0 δ B₀ k T₀)).image
                    (fun S => paramCellIdx p m P0 δ B₀ (k + 1) S) := by
                intro idx hidx
                rcases Finset.mem_image.mp hidx with ⟨v, hv, rfl⟩
                have hv_f := Finset.mem_filter.mp hv
                have hv_V := (Finset.mem_filter.mp hv_f.1).1
                have hv_d := (Finset.mem_filter.mp hv_f.1).2
                rcases Finset.mem_biUnion.mp hv_V with ⟨S, hSF, hvS⟩
                rcases Finset.mem_image.mp hvS with ⟨k'', _, rfl⟩
                dsimp only at hv_d; subst hv_d
                have hpar := hv_f.2
                rw [cellParent_paramCellIdx p m P0 δ B₀ (by omega) S, hu_eq] at hpar
                have hidx_k : paramCellIdx p m P0 δ B₀ k S = paramCellIdx p m P0 δ B₀ k T₀ := by
                  simpa using (Prod.mk.inj hpar).2
                exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hSF, Or.inr hidx_k⟩, rfl⟩
              have hinj_ch : Set.InjOn Prod.snd (ch : Set (ℕ × ((Fin d → ℤ) × ℤ))) := by
                intro v₁ h1 v₂ h2 heq
                exact Prod.ext
                  ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.trans
                    (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.symm) heq
              calc ch.card = (ch.image Prod.snd).card := (Finset.card_image_of_injOn hinj_ch).symm
                _ ≤ _ := Finset.card_le_card hsub_ch
                _ ≤ 2 ^ (m + 1) := by omega
            · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
          calc (Vslice (k + 1)).card
              ≤ ((Vslice k).biUnion (fun u => (Vslice (k + 1)).filter (fun v => cellParent p m P0 v = u))).card :=
                Finset.card_le_card hpart
            _ ≤ ∑ u ∈ Vslice k, ((Vslice (k + 1)).filter (fun v => cellParent p m P0 v = u)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _u ∈ Vslice k, 2 ^ (m + 1) := Finset.sum_le_sum hdeg
            _ = (Vslice k).card * 2 ^ (m + 1) := by simp
            _ ≤ (2 ^ (m + 1)) ^ k * 2 ^ (m + 1) := Nat.mul_le_mul_right _ ih'
            _ = (2 ^ (m + 1)) ^ (k + 1) := (pow_succ _ _).symm
    have hV_eq : V = (Finset.Icc 1 m).biUnion Vslice := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Vslice, Finset.mem_filter]
      constructor
      · intro hv
        have hm' := mem_labelAlpha_iff.mp (hV_sub hv)
        exact ⟨v.1, ⟨hm'.1, hm'.2.1⟩, hv, rfl⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    calc V.card = ((Finset.Icc 1 m).biUnion Vslice).card := by rw [hV_eq]
      _ ≤ ∑ k ∈ Finset.Icc 1 m, (Vslice k).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.Icc 1 m, (2 ^ (m + 1)) ^ k :=
          Finset.sum_le_sum fun k hk => hslice_bound k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      _ ≤ stageLambda m := sum_pow_le_stageLambda m
  exact ⟨V, hV_ne, hV_sub, hV_card, hV_closed⟩

private lemma mkValidTree_V_eq {d : ℕ} (p : ℝ) (m P0 deltaExp : ℕ) (hm : 1 ≤ m)
    (F : Finset (IndexedCopy d)) (hF : F.Nonempty)
    (hFB : ∀ T ∈ F, InBlock T (canonBlock d m hm))
    (hnonstop : ∀ T ∈ F, 1 ≤ stopDepth p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) F T) :
    (mkValidTree p m P0 deltaExp hm F hF hFB hnonstop).V = retainedVerts p m P0 deltaExp hm F := rfl

private lemma mem_mkValidTree_V_of {d : ℕ} (p : ℝ) (m P0 deltaExp : ℕ) (hm : 1 ≤ m)
    (F : Finset (IndexedCopy d)) (hF : F.Nonempty)
    (hFB : ∀ T ∈ F, InBlock T (canonBlock d m hm))
    (hnonstop : ∀ T ∈ F, 1 ≤ stopDepth p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) F T)
    {T : IndexedCopy d} (hTF : T ∈ F)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ stopDepth p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) F T) :
    (k, paramCellIdx p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) k T) ∈
      (mkValidTree p m P0 deltaExp hm F hF hFB hnonstop).V := by
  rw [mkValidTree_V_eq, retainedVerts, Finset.mem_biUnion]
  exact ⟨T, hTF, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkr⟩, rfl⟩⟩

private lemma mkValidTree_anc_eq {d : ℕ} (p : ℝ) (m P0 deltaExp : ℕ) (hm : 1 ≤ m)
    (F : Finset (IndexedCopy d)) (hF : F.Nonempty)
    (hFB : ∀ T ∈ F, InBlock T (canonBlock d m hm))
    (hnonstop : ∀ T ∈ F, 1 ≤ stopDepth p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) F T)
    {T : IndexedCopy d} (hTF : T ∈ F)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ stopDepth p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) F T) :
    (mkValidTree p m P0 deltaExp hm F hF hFB hnonstop).toTree.anc
      (stopDepth p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) F T - k)
      (some ⟨(stopDepth p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) F T,
              paramCellIdx p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm)
                (stopDepth p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) F T) T),
        mem_mkValidTree_V_of p m P0 deltaExp hm F hF hFB hnonstop hTF (hnonstop T hTF) le_rfl⟩) =
      some ⟨(k, paramCellIdx p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) k T),
        mem_mkValidTree_V_of p m P0 deltaExp hm F hF hFB hnonstop hTF hk1 hkr⟩ := by
  let VT := mkValidTree p m P0 deltaExp hm F hF hFB hnonstop
  let δ : ℝ := (2 : ℝ) ^ (-(deltaExp : ℤ))
  let B₀ := canonBlock d m hm
  let r₀ := stopDepth p m P0 δ B₀ F T
  have hstep_gen : ∀ j k (hk1 : 1 ≤ k) (hkr : k ≤ r₀), r₀ - k = j →
      VT.toTree.anc j
        (some ⟨(r₀, paramCellIdx p m P0 δ B₀ r₀ T),
          mem_mkValidTree_V_of p m P0 deltaExp hm F hF hFB hnonstop hTF (hnonstop T hTF) le_rfl⟩) =
      some ⟨(k, paramCellIdx p m P0 δ B₀ k T),
        mem_mkValidTree_V_of p m P0 deltaExp hm F hF hFB hnonstop hTF hk1 hkr⟩ := by
    intro j
    induction j with
    | zero =>
      intro k hk1 hkr hsub
      have hkeq : k = r₀ := by omega
      subst hkeq; rfl
    | succ j ih =>
      intro k hk1 hkr hsub
      have hkp1 : k + 1 ≤ r₀ := by omega
      have hprev := ih (k + 1) (by omega) hkp1 (by omega)
      simp only [FiniteRootedTree.anc]
      rw [hprev]
      change validTreeParent VT (some ⟨(k + 1, paramCellIdx p m P0 δ B₀ (k + 1) T), _⟩) = _
      dsimp only [validTreeParent]
      have h2 : 2 ≤ k + 1 := by omega
      simp only [h2, ↓reduceDIte]
      congr 1; apply Subtype.ext
      change cellParent p m P0 (k + 1, paramCellIdx p m P0 δ B₀ (k + 1) T) = _
      rw [cellParent_paramCellIdx p m P0 δ B₀ (by omega) T]
      simp
  exact hstep_gen (r₀ - k) k hk1 hkr rfl

private lemma mkValidTree_leaves_and_cap {d : ℕ} (p : ℝ) (m P0 deltaExp : ℕ) (hm : 1 ≤ m)
    (F : Finset (IndexedCopy d)) (hF : F.Nonempty)
    (hFB : ∀ T ∈ F, InBlock T (canonBlock d m hm))
    (hnonstop : ∀ T ∈ F, 1 ≤ stopDepth p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (canonBlock d m hm) F T) :
    let VT := mkValidTree p m P0 deltaExp hm F hF hFB hnonstop
    let δ := (2 : ℝ) ^ (-(deltaExp : ℤ))
    let B₀ := canonBlock d m hm
    (∀ T (hTF : T ∈ F),
      some ⟨(stopDepth p m P0 δ B₀ F T, paramCellIdx p m P0 δ B₀ (stopDepth p m P0 δ B₀ F T) T),
        mem_mkValidTree_V_of p m P0 deltaExp hm F hF hFB hnonstop hTF (hnonstop T hTF) le_rfl⟩ ∈
          VT.toTree.leaves) ∧
    treeCapacity VT.toTree.leaves VT.toTree.commonDepth =
      treeCapacity F (shortenedCommonDepth p m P0 δ B₀ F) := by
  intro VT δ B₀
  have hdelta_pos : 0 < δ := by positivity
  let leafOf : IndexedCopy d → VT.toTree.V := fun T =>
    if hTF : T ∈ F then
      let r₀ := stopDepth p m P0 δ B₀ F T
      some ⟨(r₀, paramCellIdx p m P0 δ B₀ r₀ T),
        mem_mkValidTree_V_of p m P0 deltaExp hm F hF hFB hnonstop hTF (hnonstop T hTF) le_rfl⟩
    else none
  have hleafOf_mem : ∀ T ∈ F, leafOf T ∈ VT.toTree.leaves := by
    intro T hTF
    dsimp only [leafOf]; simp only [hTF, ↓reduceDIte]
    refine (mem_toTree_leaves_iff VT _).mpr ⟨by simp, fun w hw heq => ?_⟩
    cases w with
    | none => exact hw rfl
    | some v =>
      dsimp only [validTreeParent] at heq
      split_ifs at heq with h2
      · simp only [Option.some.injEq, Subtype.mk.injEq] at heq
        have hv_ret : v.1 ∈ retainedVerts p m P0 deltaExp hm F := v.2
        rcases Finset.mem_biUnion.mp hv_ret with ⟨S, hSF, hvS⟩
        rcases Finset.mem_image.mp hvS with ⟨k, hk, hv_eq⟩
        rw [Finset.mem_Icc] at hk
        rw [← hv_eq] at heq h2
        rw [cellParent_paramCellIdx p m P0 δ B₀ h2 S] at heq
        have h1 : k - 1 = stopDepth p m P0 δ B₀ F T := (Prod.mk.inj heq).1
        have h2' : paramCellIdx p m P0 δ B₀ (k - 1) S =
            paramCellIdx p m P0 δ B₀ (stopDepth p m P0 δ B₀ F T) T := (Prod.mk.inj heq).2
        rw [h1] at h2'
        have hst := stopDepth_eq_of_same_cell' p m P0 δ hdelta_pos B₀ F (Or.inr h2'.symm)
        change 1 ≤ k ∧ k ≤ stopDepth p m P0 δ B₀ F S at hk
        omega
  have hleaves_eq : VT.toTree.leaves = F.image leafOf := by
    ext u
    constructor
    · intro hu
      have hu_f := (mem_toTree_leaves_iff VT u).mp hu
      cases u with
      | none => exact absurd rfl hu_f.1
      | some v =>
        have hv_ret : v.1 ∈ retainedVerts p m P0 deltaExp hm F := v.2
        rcases Finset.mem_biUnion.mp hv_ret with ⟨T, hTF, hvT⟩
        rcases Finset.mem_image.mp hvT with ⟨k, hk, hv_eq⟩
        rw [Finset.mem_Icc] at hk
        change 1 ≤ k ∧ k ≤ stopDepth p m P0 δ B₀ F T at hk
        have hkeq : k = stopDepth p m P0 δ B₀ F T := by
          by_contra hne
          have hlt : k + 1 ≤ stopDepth p m P0 δ B₀ F T := by omega
          have hch_mem : (k + 1, paramCellIdx p m P0 δ B₀ (k + 1) T) ∈ VT.V :=
            mem_mkValidTree_V_of p m P0 deltaExp hm F hF hFB hnonstop hTF (by omega) hlt
          have hno := hu_f.2 (some ⟨(k + 1, paramCellIdx p m P0 δ B₀ (k + 1) T), hch_mem⟩) (by simp)
          apply hno
          dsimp only [validTreeParent]
          have h2 : 2 ≤ k + 1 := by omega
          simp only [h2, ↓reduceDIte]
          congr 1; apply Subtype.ext
          change cellParent p m P0 (k + 1, paramCellIdx p m P0 δ B₀ (k + 1) T) = v.1
          rw [cellParent_paramCellIdx p m P0 δ B₀ (by omega) T, ← hv_eq]
          simp only [Nat.add_sub_cancel]; rfl
        subst hkeq
        refine Finset.mem_image.mpr ⟨T, hTF, ?_⟩
        dsimp only [leafOf]; simp only [hTF, ↓reduceDIte]
        congr 1; apply Subtype.ext; exact hv_eq
    · intro hu
      rcases Finset.mem_image.mp hu with ⟨T, hTF, rfl⟩
      exact hleafOf_mem T hTF
  have hcd_eq : ∀ T₁ ∈ F, ∀ T₂ ∈ F,
      VT.toTree.commonDepth (leafOf T₁) (leafOf T₂) =
        shortenedCommonDepth p m P0 δ B₀ F T₁ T₂ := by
    intro T₁ h1 T₂ h2
    set r₁ := stopDepth p m P0 δ B₀ F T₁
    set r₂ := stopDepth p m P0 δ B₀ F T₂
    have hr₁_le : r₁ ≤ m := stopDepth_le_m p m P0 δ B₀ F T₁
    have hr₂_le : r₂ ≤ m := stopDepth_le_m p m P0 δ B₀ F T₂
    have hanc_char : ∀ (T : IndexedCopy d) (hTF : T ∈ F) (u : VT.toTree.V),
        VT.toTree.IsAnc u (leafOf T) ↔
          u = none ∨ ∃ (k : ℕ) (hk1 : 1 ≤ k) (hkr : k ≤ stopDepth p m P0 δ B₀ F T)
            (hm' : (k, paramCellIdx p m P0 δ B₀ k T) ∈ VT.V),
            u = some ⟨(k, paramCellIdx p m P0 δ B₀ k T), hm'⟩ := by
      intro T hTF u
      have hleaf_d : VT.toTree.depth (leafOf T) = stopDepth p m P0 δ B₀ F T := by
        dsimp only [leafOf]; simp only [hTF, ↓reduceDIte]; rfl
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [hleaf_d] at hj
        by_cases hj_eq : j = stopDepth p m P0 δ B₀ F T
        · left
          have hd0 : VT.toTree.depth (VT.toTree.anc j (leafOf T)) = 0 := by
            have := toTree_depth_anc VT (leafOf T) j (by omega); omega
          cases h : VT.toTree.anc j (leafOf T) with
          | none => rfl
          | some v =>
            rw [h] at hd0
            have := (mem_labelAlpha_iff.mp (VT.hV_sub v.2)).1
            change v.1.1 = 0 at hd0; omega
        · right
          set k := stopDepth p m P0 δ B₀ F T - j
          have hk1 : 1 ≤ k := by omega
          have hkr : k ≤ stopDepth p m P0 δ B₀ F T := by omega
          have hmem : (k, paramCellIdx p m P0 δ B₀ k T) ∈ VT.V :=
            mem_mkValidTree_V_of p m P0 deltaExp hm F hF hFB hnonstop hTF hk1 hkr
          refine ⟨k, hk1, hkr, hmem, ?_⟩
          have hanc := mkValidTree_anc_eq p m P0 deltaExp hm F hF hFB hnonstop hTF hk1 hkr
          have hj' : stopDepth p m P0 δ B₀ F T - k = j := by omega
          rw [hj'] at hanc
          dsimp only [leafOf]; simp only [hTF, ↓reduceDIte]; exact hanc
      · rintro (rfl | ⟨k, hk1, hkr, hm', rfl⟩)
        · refine ⟨stopDepth p m P0 δ B₀ F T, by rw [hleaf_d], ?_⟩
          have hd0 : VT.toTree.depth (VT.toTree.anc (stopDepth p m P0 δ B₀ F T) (leafOf T)) = 0 := by
            have := toTree_depth_anc VT (leafOf T) (stopDepth p m P0 δ B₀ F T) (by omega); omega
          cases h : VT.toTree.anc (stopDepth p m P0 δ B₀ F T) (leafOf T) with
          | none => rfl
          | some v =>
            rw [h] at hd0
            have := (mem_labelAlpha_iff.mp (VT.hV_sub v.2)).1
            change v.1.1 = 0 at hd0; omega
        · refine ⟨stopDepth p m P0 δ B₀ F T - k, by rw [hleaf_d]; omega, ?_⟩
          dsimp only [leafOf]; simp only [hTF, ↓reduceDIte]
          exact mkValidTree_anc_eq p m P0 deltaExp hm F hF hFB hnonstop hTF hk1 hkr
    apply le_antisymm
    · unfold FiniteRootedTree.commonDepth
      refine Finset.sup_le fun u hu => ?_
      rcases (Finset.mem_filter.mp hu).2 with ⟨ha1, ha2⟩
      rcases (hanc_char T₁ h1 u).mp ha1 with rfl | ⟨k₁, hk1, hkr1, hm1, rfl⟩
      · exact Nat.zero_le _
      · rcases (hanc_char T₂ h2 _).mp ha2 with hnone | ⟨k₂, _, hkr2, _, heq⟩
        · exact absurd hnone (Option.some_ne_none _)
        · have heq' : (k₁, paramCellIdx p m P0 δ B₀ k₁ T₁) = (k₂, paramCellIdx p m P0 δ B₀ k₂ T₂) :=
            congrArg Subtype.val (Option.some.inj heq)
          rcases Prod.mk.inj heq' with ⟨rfl, hcell⟩
          have hle_c : k₁ ≤ commonParamDepth p m P0 δ B₀ T₁ T₂ :=
            (commonParamDepth_eq_iff p m P0 δ hdelta_pos B₀ T₁ T₂ hk1 (le_trans hkr1 hr₁_le)).mpr hcell
          change k₁ ≤ shortenedCommonDepth p m P0 δ B₀ F T₁ T₂
          unfold shortenedCommonDepth
          exact le_min hle_c (le_min hkr1 hkr2)
    · set s := shortenedCommonDepth p m P0 δ B₀ F T₁ T₂
      by_cases hs0 : s = 0
      · omega
      · have hs1 : 1 ≤ s := by omega
        have hsc : s ≤ commonParamDepth p m P0 δ B₀ T₁ T₂ := min_le_left _ _
        have hsr1 : s ≤ r₁ := le_trans (min_le_right _ _) (min_le_left _ _)
        have hsr2 : s ≤ r₂ := le_trans (min_le_right _ _) (min_le_right _ _)
        have hcell := (commonParamDepth_eq_iff p m P0 δ hdelta_pos B₀ T₁ T₂ hs1 (le_trans hsr1 hr₁_le)).mp hsc
        have hm1 : (s, paramCellIdx p m P0 δ B₀ s T₁) ∈ VT.V :=
          mem_mkValidTree_V_of p m P0 deltaExp hm F hF hFB hnonstop h1 hs1 hsr1
        let u : VT.toTree.V := some ⟨(s, paramCellIdx p m P0 δ B₀ s T₁), hm1⟩
        have hu1 : VT.toTree.IsAnc u (leafOf T₁) :=
          (hanc_char T₁ h1 u).mpr (Or.inr ⟨s, hs1, hsr1, hm1, rfl⟩)
        have hu2 : VT.toTree.IsAnc u (leafOf T₂) := by
          have hm2 : (s, paramCellIdx p m P0 δ B₀ s T₂) ∈ VT.V := by rw [← hcell]; exact hm1
          refine (hanc_char T₂ h2 u).mpr (Or.inr ⟨s, hs1, hsr2, hm2, ?_⟩)
          have hsub_eq : (⟨(s, paramCellIdx p m P0 δ B₀ s T₁), hm1⟩ : {v // v ∈ VT.V}) =
              ⟨(s, paramCellIdx p m P0 δ B₀ s T₂), hm2⟩ := Subtype.ext (by simp [hcell])
          exact congrArg Option.some hsub_eq
        have hmem : u ∈ Finset.univ.filter (fun w => VT.toTree.IsAnc w (leafOf T₁) ∧ VT.toTree.IsAnc w (leafOf T₂)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, hu2⟩
        exact Finset.le_sup (f := VT.toTree.depth) hmem
  refine ⟨fun T hTF => ?_, ?_⟩
  · have h := hleafOf_mem T hTF
    dsimp only [leafOf] at h; simp only [hTF, ↓reduceDIte] at h
    exact h
  · rw [hleaves_eq]
    refine (treeCapacity_image_eq F leafOf VT.toTree.commonDepth).trans ?_
    unfold treeCapacity
    congr 1; congr 1; ext E
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun μ => and_congr_right fun _ => ?_
    unfold treeEnergy
    have hsum : ∑ v ∈ F, ∑ w ∈ F, (2 : ℝ) ^ VT.toTree.commonDepth (leafOf v) (leafOf w) * μ v * μ w =
        ∑ v ∈ F, ∑ w ∈ F, (2 : ℝ) ^ shortenedCommonDepth p m P0 δ B₀ F v w * μ v * μ w :=
      Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w hw => by rw [hcd_eq v hv w hw]
    rw [hsum]

private lemma mkValidTree_containment {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    (p : ℝ) (hp : 1 < p) (m : ℕ) (hm : 1 ≤ m) (R : StageRealization d p m)
    (F : Finset (IndexedCopy d)) (hF : F.Nonempty)
    (hFB : ∀ T ∈ F, InBlock T (canonBlock d m hm))
    (hnonstop : ∀ T ∈ F, 1 ≤ stopDepth p m R.P0 R.delta (canonBlock d m hm) F T) :
    let VT := mkValidTree p m R.P0 R.deltaExp hm F hF hFB hnonstop
    (⋃ T ∈ F, T.T.apply '' R.Omega) ⊆
      VT.survSet hm R.ω ∪ {z ∈ box3 d | InRemovedStrips p m R.P0 R.delta (VT.repsOf hm) z} := by
  intro VT z hz
  rcases Set.mem_iUnion₂.mp hz with ⟨T, hTF, hzT⟩
  have hz_box : z ∈ box3 d :=
    inBlock_canon_apply_subset_box3 (hFB T hTF) (envelopeOmega_subset_unitCube p m R.P0 R.ω R.zeta) hzT
  by_cases hstrip : InRemovedStrips p m R.P0 R.delta (VT.repsOf hm) z
  · exact Or.inr ⟨hz_box, hstrip⟩
  · left
    refine ⟨hz_box, ?_⟩
    have hreps : ∀ k, 1 ≤ k → k ≤ stopDepth p m R.P0 R.delta (canonBlock d m hm) F T →
        (k, paramCellRep p m R.P0 R.delta (canonBlock d m hm) k
          (paramCellIdx p m R.P0 R.delta (canonBlock d m hm) k T)) ∈ VT.repsOf hm := by
      intro k hk1 hkr
      exact Finset.mem_image.mpr ⟨(k, paramCellIdx p m R.P0 R.delta (canonBlock d m hm) k T),
        mem_mkValidTree_V_of p m R.P0 R.deltaExp hm F hF hFB hnonstop hTF hk1 hkr, rfl⟩
    have hpass := lem_4_3_containment_proved d hd p hp m hm R (canonBlock d m hm) rfl rfl (fun _ => rfl)
      F hF hFB T hTF (hnonstop T hTF) z hzT (VT.repsOf hm) hreps hstrip
    have hleaf := (mkValidTree_leaves_and_cap p m R.P0 R.deltaExp hm F hF hFB hnonstop).1 T hTF
    set r₀ := stopDepth p m R.P0 R.delta (canonBlock d m hm) F T
    let w : VT.toTree.V := some ⟨(r₀, paramCellIdx p m R.P0 R.delta (canonBlock d m hm) r₀ T),
      mem_mkValidTree_V_of p m R.P0 R.deltaExp hm F hF hFB hnonstop hTF (hnonstop T hTF) le_rfl⟩
    refine ⟨w, hleaf, ?_⟩
    intro u hu_ne hu_anc hu_skip
    rcases hu_anc with ⟨j, hj, rfl⟩
    have hdw : VT.toTree.depth w = r₀ := rfl
    rw [hdw] at hj
    have hj_lt : j < r₀ := by
      by_contra hge
      have hjeq : j = r₀ := by omega
      subst hjeq
      have hd0 : VT.toTree.depth (VT.toTree.anc r₀ w) = 0 := by
        have := toTree_depth_anc VT w r₀ le_rfl; omega
      cases h : VT.toTree.anc r₀ w with
      | none => exact hu_ne h
      | some v =>
        rw [h] at hd0
        have := (mem_labelAlpha_iff.mp (VT.hV_sub v.2)).1
        change v.1.1 = 0 at hd0; omega
    set k := r₀ - j
    have hk1 : 1 ≤ k := by omega
    have hkr : k ≤ r₀ := by omega
    have hkm : k ≤ m := le_trans hkr (stopDepth_le_m p m R.P0 R.delta (canonBlock d m hm) F T)
    have hanc_eq : VT.toTree.anc (r₀ - k) w =
        some ⟨(k, paramCellIdx p m R.P0 R.delta (canonBlock d m hm) k T),
          mem_mkValidTree_V_of p m R.P0 R.deltaExp hm F hF hFB hnonstop hTF hk1 hkr⟩ :=
      mkValidTree_anc_eq p m R.P0 R.deltaExp hm F hF hFB hnonstop hTF hk1 hkr
    have hj_sub : r₀ - k = j := by omega
    rw [hj_sub] at hanc_eq
    have hu_eq : VT.toTree.anc j w =
        some ⟨(k, paramCellIdx p m R.P0 R.delta (canonBlock d m hm) k T),
          mem_mkValidTree_V_of p m R.P0 R.deltaExp hm F hF hFB hnonstop hTF hk1 hkr⟩ := hanc_eq
    have hanc1_eq := mkValidTree_anc_eq p m R.P0 R.deltaExp hm F hF hFB hnonstop hTF le_rfl (hnonstop T hTF)
    have hd1 : VT.depth1Anc (VT.toTree.anc j w) =
        some ⟨(1, paramCellIdx p m R.P0 R.delta (canonBlock d m hm) 1 T),
          mem_mkValidTree_V_of p m R.P0 R.deltaExp hm F hF hFB hnonstop hTF le_rfl (hnonstop T hTF)⟩ := by
      rw [toTree_depth1Anc_eq_of_isAnc VT hu_ne ⟨j, by rw [hdw]; exact hj, rfl⟩]
      unfold ValidTree.depth1Anc
      exact hanc1_eq
    rw [hu_eq] at hu_skip hd1 ⊢
    dsimp only [ValidTree.skipV] at hu_skip
    rw [hd1] at hu_skip
    simp only [decide_eq_false_iff_not, not_le] at hu_skip
    exact hpass k hk1 hkr hkm hu_skip

/-! ### Section 4: Removed Strips Volume Bound (`≤ τ`) and Enlarged Skip Integral (`≤ 10 + 6 p`) -/

private lemma volume_coord_slice_box3 {d : ℕ} (hd : d = 1 ∨ d = 2) (j : Fin d) (S : Set ℝ) :
    volume {z ∈ box3 d | z j ∈ S} ≤ volume S * ENNReal.ofReal 3 := by
  have hsub : {z ∈ box3 d | z j ∈ S} ⊆
      Set.pi Set.univ (fun i : Fin d => if i = j then S else Set.Icc (0 : ℝ) 3) := by
    intro z ⟨hzB, hzS⟩ i _
    dsimp only
    split_ifs with hij
    · subst hij; exact hzS
    · exact hzB i (Set.mem_univ i)
  calc volume {z ∈ box3 d | z j ∈ S}
      ≤ volume (Set.pi Set.univ (fun i : Fin d => if i = j then S else Set.Icc (0 : ℝ) 3)) :=
        measure_mono hsub
    _ = ∏ i : Fin d, volume (if i = j then S else Set.Icc (0 : ℝ) 3) := by
        change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) _ = _
        rw [Measure.pi_pi]
    _ = volume S * ∏ i ∈ Finset.univ.erase j, volume (Set.Icc (0 : ℝ) 3) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ j := Finset.ne_of_mem_erase hi
        simp only [hne, ↓reduceIte]
    _ ≤ volume S * ENNReal.ofReal 3 := by
        gcongr
        rcases hd with rfl | rfl
        · fin_cases j; simp
        · fin_cases j <;> simp [Real.volume_Icc]

private lemma volume_removed_strips_le_tau {d : ℕ} (hd : d = 1 ∨ d = 2)
    (p : ℝ) (m P0 deltaExp : ℕ) (hm : 1 ≤ m) (hP0 : 2 ≤ P0)
    (hdelta : (512 * stageLambda m : ℝ) * (2 : ℝ) ^ (-(deltaExp : ℤ)) ≤ tau m)
    (T : ValidTree d p m P0 deltaExp) :
    volume {z ∈ box3 d | InRemovedStrips p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (T.repsOf hm) z} ≤
      ENNReal.ofReal (tau m) := by
  set δ : ℝ := (2 : ℝ) ^ (-(deltaExp : ℤ))
  have hδ_pos : 0 < δ := by positivity
  have hΛ_ge1 : (1 : ℝ) ≤ (stageLambda m : ℝ) := by
    unfold stageLambda
    exact_mod_cast Nat.one_le_pow (m + 1) (2 ^ (m + 1) + 1) (Nat.succ_pos _)
  have hτ_le1 : tau m ≤ 1 := by
    unfold tau; exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hδ_small : 12 * δ ≤ 1 := by nlinarith
  have hsub : {z ∈ box3 d | InRemovedStrips p m P0 δ (T.repsOf hm) z} ⊆
      ⋃ v ∈ T.V, ⋃ j : Fin d,
        {z ∈ box3 d | ∃ r : ℤ,
          |(ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v).inv z j -
              (r : ℝ) * meshRho p m P0 v.1| ≤ 6 * δ * meshRho p m P0 v.1} := by
    intro z ⟨hzB, kv, hkv, _, _, j, r, hr⟩
    rcases Finset.mem_image.mp hkv with ⟨v, hv, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨v, hv, Set.mem_iUnion.mpr ⟨j, hzB, r, hr⟩⟩
  have hper : ∀ v ∈ T.V, ∀ j : Fin d,
      volume {z ∈ box3 d | ∃ r : ℤ,
        |(ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v).inv z j -
            (r : ℝ) * meshRho p m P0 v.1| ≤ 6 * δ * meshRho p m P0 v.1} ≤
      ENNReal.ofReal (180 * δ) := by
    intro v hv j
    have hvA := T.hV_sub hv
    have hv1 : 1 ≤ v.1 := (mem_labelAlpha_iff.mp hvA).1
    set Tv := ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v
    have hTv := ValidTree.repOf_bounds (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm hvA
    set ρ := meshRho p m P0 v.1
    have hρ_pos : 0 < ρ := meshRho_pos p m P0 v.1
    have hρ_le : ρ ≤ 1 / 4 := by
      have hexp : 16 ≤ rhoExp p m P0 v.1 := by
        unfold rhoExp
        rw [ite_eq_right (by omega)]
        have h8 : 8 ≤ 8 ^ v.1 := by
          have := Nat.pow_le_pow_right (show 1 ≤ 8 by decide) hv1; simpa using this
        nlinarith
      calc ρ = (2 : ℝ) ^ (-(rhoExp p m P0 v.1 : ℤ)) := rfl
        _ ≤ (2 : ℝ) ^ (-(2 : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    set A : ℝ := -Tv.b j / Tv.L
    set B : ℝ := (3 - Tv.b j) / Tv.L
    set r_min : ℤ := ⌊A / ρ - 6 * δ⌋
    set r_max : ℤ := ⌈B / ρ + 6 * δ⌉
    let S1 : Set ℝ := ⋃ r ∈ Finset.Icc r_min r_max,
      Set.Icc (Tv.b j + Tv.L * ((r : ℝ) * ρ - 6 * δ * ρ))
              (Tv.b j + Tv.L * ((r : ℝ) * ρ + 6 * δ * ρ))
    have hsub1 : {z ∈ box3 d | ∃ r : ℤ, |Tv.inv z j - (r : ℝ) * ρ| ≤ 6 * δ * ρ} ⊆
        {z ∈ box3 d | z j ∈ S1} := by
      intro z ⟨hzB, r, hr⟩
      refine ⟨hzB, ?_⟩
      have hz0 : 0 ≤ z j := (hzB j (Set.mem_univ j)).1
      have hz3 : z j ≤ 3 := (hzB j (Set.mem_univ j)).2
      have hTvL : 0 < Tv.L := by linarith [hTv.1]
      have hu_lo : A ≤ Tv.inv z j := by
        unfold Homothety.inv A; exact div_le_div_of_nonneg_right (by linarith) hTvL.le
      have hu_hi : Tv.inv z j ≤ B := by
        unfold Homothety.inv B; exact div_le_div_of_nonneg_right (by linarith) hTvL.le
      have hr_abs := abs_le.mp hr
      have hr_lo : r_min ≤ r := by
        have h1 : A / ρ - 6 * δ ≤ (r : ℝ) := by
          rw [sub_le_iff_le_add, div_le_iff₀ hρ_pos]; linarith
        have h2 : (r_min : ℝ) ≤ (r : ℝ) := le_trans (Int.floor_le _) h1
        exact_mod_cast h2
      have hr_hi : r ≤ r_max := by
        have h1 : (r : ℝ) ≤ B / ρ + 6 * δ := by
          have hsub : (r : ℝ) - 6 * δ ≤ B / ρ := by
            rw [le_div_iff₀ hρ_pos]; linarith
          linarith
        have h2 : (r : ℝ) ≤ (r_max : ℝ) := le_trans h1 (Int.le_ceil _)
        exact_mod_cast h2
      refine Set.mem_iUnion₂.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr_lo, hr_hi⟩, ?_⟩
      unfold Homothety.inv at hr_abs
      have hlo' : (r : ℝ) * ρ - 6 * δ * ρ ≤ (z j - Tv.b j) / Tv.L := by linarith
      have hhi' : (z j - Tv.b j) / Tv.L ≤ (r : ℝ) * ρ + 6 * δ * ρ := by linarith
      rw [le_div_iff₀ hTvL] at hlo'
      rw [div_le_iff₀ hTvL] at hhi'
      exact ⟨by linarith, by linarith⟩
    have hS1_vol : volume S1 ≤ ENNReal.ofReal (60 * δ) := by
      calc volume S1
          ≤ ∑ r ∈ Finset.Icc r_min r_max,
              volume (Set.Icc (Tv.b j + Tv.L * ((r : ℝ) * ρ - 6 * δ * ρ))
                              (Tv.b j + Tv.L * ((r : ℝ) * ρ + 6 * δ * ρ))) :=
            measure_biUnion_finset_le _ _
        _ = ∑ _r ∈ Finset.Icc r_min r_max, ENNReal.ofReal (12 * δ * ρ * Tv.L) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Real.volume_Icc]; congr 1; ring
        _ = ((Finset.Icc r_min r_max).card : ℝ≥0∞) * ENNReal.ofReal (12 * δ * ρ * Tv.L) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal (((Finset.Icc r_min r_max).card : ℝ) * (12 * δ * ρ * Tv.L)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (60 * δ) := by
            apply ENNReal.ofReal_le_ofReal
            have hcard_le : ((Finset.Icc r_min r_max).card : ℝ) ≤ 3 / (Tv.L * ρ) + 4 := by
              have hTvL : 0 < Tv.L := by linarith [hTv.1]
              have hBA : B - A = 3 / Tv.L := by dsimp only [A, B]; ring
              have hmin : A / ρ - 6 * δ - 1 < (r_min : ℝ) := by
                have := Int.lt_floor_add_one (A / ρ - 6 * δ); linarith
              have hmax : (r_max : ℝ) < B / ρ + 6 * δ + 1 := Int.ceil_lt_add_one _
              have hdiv : (B - A) / ρ = 3 / (Tv.L * ρ) := by rw [hBA, div_div]
              have hsub_div : B / ρ - A / ρ = (B - A) / ρ := by ring
              by_cases hle : r_min ≤ r_max
              · rw [Int.card_Icc]
                have hnn : 0 ≤ r_max + 1 - r_min := by omega
                have hto : ((r_max + 1 - r_min).toNat : ℝ) = ((r_max + 1 - r_min : ℤ) : ℝ) := by
                  exact_mod_cast Int.toNat_of_nonneg hnn
                rw [hto]; push_cast; linarith
              · have h0 : (Finset.Icc r_min r_max).card = 0 := by
                  rw [Int.card_Icc]; omega
                rw [h0]; push_cast; positivity
            have hTvL : 0 < Tv.L := by linarith [hTv.1]
            have hprod_pos : 0 < 12 * δ * ρ * Tv.L := by positivity
            have hcancel : (3 / (Tv.L * ρ) + 4) * (12 * δ * ρ * Tv.L) =
                36 * δ + 48 * δ * ρ * Tv.L := by
              field_simp [hTvL.ne', hρ_pos.ne']; ring
            have h1 : ((Finset.Icc r_min r_max).card : ℝ) * (12 * δ * ρ * Tv.L) ≤
                36 * δ + 48 * δ * ρ * Tv.L := by
              rw [← hcancel]; exact mul_le_mul_of_nonneg_right hcard_le hprod_pos.le
            have h2 : 48 * δ * ρ * Tv.L ≤ 24 * δ := by
              have hρL : ρ * Tv.L ≤ 1 / 2 := by nlinarith [hTv.2.1, hρ_le]
              nlinarith
            linarith
    calc volume {z ∈ box3 d | ∃ r : ℤ, |Tv.inv z j - (r : ℝ) * ρ| ≤ 6 * δ * ρ}
        ≤ volume {z ∈ box3 d | z j ∈ S1} := measure_mono hsub1
      _ ≤ volume S1 * ENNReal.ofReal 3 := volume_coord_slice_box3 hd j S1
      _ ≤ ENNReal.ofReal (60 * δ) * ENNReal.ofReal 3 := by gcongr
      _ = ENNReal.ofReal (180 * δ) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc volume {z ∈ box3 d | InRemovedStrips p m P0 δ (T.repsOf hm) z}
      ≤ ∑ v ∈ T.V, ∑ j : Fin d, volume {z ∈ box3 d | ∃ r : ℤ,
          |(ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v).inv z j -
              (r : ℝ) * meshRho p m P0 v.1| ≤ 6 * δ * meshRho p m P0 v.1} := by
        refine le_trans (measure_mono hsub) (le_trans (measure_biUnion_finset_le _ _) ?_)
        refine Finset.sum_le_sum fun v _ => measure_iUnion_fintype_le _ _
    _ ≤ ∑ _v ∈ T.V, ∑ _j : Fin d, ENNReal.ofReal (180 * δ) :=
        Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun j _ => hper v hv j
    _ = ENNReal.ofReal ((T.V.card : ℝ) * (d : ℝ) * (180 * δ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ ENNReal.ofReal (tau m) := by
        apply ENNReal.ofReal_le_ofReal
        have hVc : (T.V.card : ℝ) ≤ (stageLambda m : ℝ) := by exact_mod_cast T.hV_card
        have hd2 : (d : ℝ) ≤ 2 := by rcases hd with rfl | rfl <;> norm_num
        have hprod : (T.V.card : ℝ) * (d : ℝ) ≤ 2 * (stageLambda m : ℝ) := by nlinarith
        nlinarith

/-- Band width `w_a = t_a - t_{a+1}` (`a < m`) and `w_m = t_m`. -/
private def bandWidth (p : ℝ) (m a : ℕ) : ℝ :=
  if a < m then bandPt p a - bandPt p (a + 1) else bandPt p m

private lemma sum_bandWidth_le_p {p : ℝ} (hp : 1 < p) (m : ℕ) :
    ∑ a ∈ Finset.range (m + 1), (2 : ℝ) ^ a * bandWidth p m a ≤ p := by
  have habel : ∑ a ∈ Finset.range (m + 1), (2 : ℝ) ^ a * bandWidth p m a =
      1 + ∑ a ∈ Finset.Icc 1 m, (2 : ℝ) ^ (a - 1) * bandPt p a := by
    have hsplit : ∀ n : ℕ,
        (∑ a ∈ Finset.range n, (2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1))) +
          (2 : ℝ) ^ n * bandPt p n =
        1 + ∑ a ∈ Finset.Icc 1 n, (2 : ℝ) ^ (a - 1) * bandPt p a := by
      intro n
      induction n with
      | zero => simp [bandPt, bandExp]
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
        simp only [Nat.add_sub_cancel]
        rw [hpow]
        linarith
    rw [Finset.sum_range_succ]
    have h1 : ∑ a ∈ Finset.range m, (2 : ℝ) ^ a * bandWidth p m a =
        ∑ a ∈ Finset.range m, (2 : ℝ) ^ a * (bandPt p a - bandPt p (a + 1)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha; unfold bandWidth; simp only [ha, ↓reduceIte]
    have h2 : bandWidth p m m = bandPt p m := by
      unfold bandWidth; simp only [lt_irrefl, ↓reduceIte]
    rw [h1, h2]
    exact hsplit m
  rw [habel]
  set x : ℝ := 1 / (p - 1)
  have hx_pos : 0 < x := div_pos one_pos (by linarith)
  set r : ℝ := (2 : ℝ) ^ (-x)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hterm : ∀ a ∈ Finset.Icc 1 m, (2 : ℝ) ^ (a - 1) * bandPt p a ≤ (1 / 2 : ℝ) * r ^ a := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hq_nn : 0 ≤ conjExp p := le_trans zero_le_one (conjExp_gt_one hp).le
    have hceil_le : (a : ℝ) * conjExp p ≤ (bandExp p a : ℝ) := by
      unfold bandExp
      have h0 : 0 ≤ ⌈(a : ℝ) * conjExp p⌉ := Int.ceil_nonneg (mul_nonneg (Nat.cast_nonneg _) hq_nn)
      have hto : ((⌈(a : ℝ) * conjExp p⌉.toNat : ℕ) : ℝ) = (⌈(a : ℝ) * conjExp p⌉ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h0
      rw [hto]; exact Int.le_ceil _
    have hta : bandPt p a ≤ (2 : ℝ) ^ (-((a : ℝ) * conjExp p)) := by
      unfold bandPt
      rw [← Real.rpow_intCast (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have hr_pow : r ^ a = (2 : ℝ) ^ ((a : ℝ) * (-x)) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    have h2a1 : (2 : ℝ) ^ (a - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ a := by
      have : (2 : ℝ) ^ a = 2 * (2 : ℝ) ^ (a - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ']
      linarith
    have hexp_eq : (a : ℝ) + -((a : ℝ) * conjExp p) = (a : ℝ) * (-x) := by
      unfold conjExp x
      have hp1 : p - 1 ≠ 0 := by linarith
      field_simp [hp1]; ring
    calc (2 : ℝ) ^ (a - 1) * bandPt p a
        ≤ (2 : ℝ) ^ (a - 1) * (2 : ℝ) ^ (-((a : ℝ) * conjExp p)) :=
          mul_le_mul_of_nonneg_left hta (by positivity)
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (a : ℝ) * (2 : ℝ) ^ (-((a : ℝ) * conjExp p))) := by
          rw [h2a1, Real.rpow_natCast]; ring
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ ((a : ℝ) + -((a : ℝ) * conjExp p)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = (1 / 2 : ℝ) * r ^ a := by rw [hexp_eq, hr_pow]
  have hgeom_sum : ∑ a ∈ Finset.Icc 1 m, r ^ a ≤ r / (1 - r) := by
    have hEq : ∑ a ∈ Finset.Icc 1 m, r ^ a = r * ∑ k ∈ Finset.range m, r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
      · intro a₁ h1 a₂ h2 heq
        rw [Finset.mem_Icc] at h1 h2; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a ha; rw [Finset.mem_Icc] at ha
        conv_lhs => rw [← Nat.sub_add_cancel ha.1, pow_succ']
    rw [hEq, geom_sum_eq hr_lt1.ne]
    have h1 : (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [h1, mul_div_assoc']
    have hrm_nn : 0 ≤ r ^ m := pow_nonneg hr_pos.le m
    exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)
  have hbound_p : (1 / 2 : ℝ) * (r / (1 - r)) ≤ p - 1 := by
    have hr_inv : r⁻¹ = (2 : ℝ) ^ x := by
      dsimp only [r]; rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
    have h2x_ge : 1 + x / 2 ≤ (2 : ℝ) ^ x := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hexp := Real.add_one_le_exp (Real.log 2 * x)
      nlinarith
    have hEq : (1 / 2 : ℝ) * (r / (1 - r)) = 1 / (2 * ((2 : ℝ) ^ x - 1)) := by
      have h1r : 1 - r ≠ 0 := by linarith
      have hr0 : r ≠ 0 := hr_pos.ne'
      have h2x1 : (2 : ℝ) ^ x - 1 = (1 - r) / r := by
        rw [← hr_inv]; field_simp [hr0]
      rw [h2x1]; field_simp [h1r, hr0]
    rw [hEq]
    have hx_eq : p - 1 = 1 / x := by dsimp only [x]; field_simp [show p - 1 ≠ 0 by linarith]
    rw [hx_eq]
    exact one_div_le_one_div_of_le hx_pos (by linarith)
  calc 1 + ∑ a ∈ Finset.Icc 1 m, (2 : ℝ) ^ (a - 1) * bandPt p a
      ≤ 1 + ∑ a ∈ Finset.Icc 1 m, (1 / 2 : ℝ) * r ^ a := by
        linarith [Finset.sum_le_sum hterm]
    _ = 1 + (1 / 2 : ℝ) * ∑ a ∈ Finset.Icc 1 m, r ^ a := by rw [← Finset.mul_sum]
    _ ≤ 1 + (1 / 2 : ℝ) * (r / (1 - r)) := by gcongr
    _ ≤ 1 + (p - 1) := by linarith
    _ = p := by ring

private lemma bandPt_succ_lt {p : ℝ} (hp : 1 < p) (a : ℕ) :
    bandPt p (a + 1) < bandPt p a := by
  unfold bandPt
  have hlt := bandExp_strictMono hp (show a < a + 1 by omega)
  exact zpow_lt_zpow_right₀ (by norm_num) (by omega)

private lemma closure_bandInterval_eq {p : ℝ} (hp : 1 < p) (m a : ℕ) :
    closure (bandInterval p m a) =
      if a < m then Set.Icc (bandPt p (a + 1)) (bandPt p a) else Set.Icc 0 (bandPt p m) := by
  unfold bandInterval
  split_ifs with hlt
  · exact closure_Ioo (bandPt_succ_lt hp a).ne
  · have hpos : (0 : ℝ) < bandPt p m := by unfold bandPt; positivity
    exact closure_Ioo hpos.ne

private lemma exists_mem_Icc_abs_le_iff {lo hi t r : ℝ} (hlohi : lo ≤ hi) (hr : 0 ≤ r) :
    (∃ x ∈ Set.Icc lo hi, |x - t| ≤ r) ↔ lo - r ≤ t ∧ t ≤ hi + r := by
  constructor
  · rintro ⟨x, ⟨hlo, hhi⟩, hdist⟩
    have := abs_le.mp hdist
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    refine ⟨max lo (min hi t), ⟨le_max_left _ _, max_le hlohi (min_le_left _ _)⟩, ?_⟩
    rw [abs_le]
    by_cases h1 : t ≤ lo
    · have hmin : min hi t = t := min_eq_right (le_trans h1 hlohi)
      rw [hmin, max_eq_left h1]; constructor <;> linarith
    · push Not at h1
      by_cases h2 : hi ≤ t
      · rw [min_eq_left h2, max_eq_right hlohi]; constructor <;> linarith
      · push Not at h2
        rw [min_eq_right h2.le, max_eq_right h1.le]; constructor <;> linarith

private lemma continuous_homothety_inv_coord {d : ℕ} (T : Homothety d) (j : Fin d) :
    Continuous (fun z : Euc d => T.inv z j) := by
  unfold Homothety.inv
  exact ((continuous_apply j : Continuous (fun z : Euc d => z j)).sub continuous_const).div_const T.L

private lemma measurableSet_band_enlarged {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p)
    (m P0 : ℕ) (delta : ℝ) (hdelta : 0 < delta) (Ti : Homothety d) (a : ℕ) :
    MeasurableSet {z : Euc d |
      ∃ x ∈ closure (bandInterval p m a), |x - Ti.inv z 0| ≤ 6 * delta * meshRho p m P0 1} := by
  rw [closure_bandInterval_eq hp m a]
  have hr : 0 ≤ 6 * delta * meshRho p m P0 1 := by have := meshRho_pos p m P0 1; positivity
  have hcont := continuous_homothety_inv_coord Ti 0
  split_ifs with hlt
  · have hle : bandPt p (a + 1) ≤ bandPt p a := (bandPt_succ_lt hp a).le
    have hEq : {z : Euc d | ∃ x ∈ Set.Icc (bandPt p (a + 1)) (bandPt p a),
          |x - Ti.inv z 0| ≤ 6 * delta * meshRho p m P0 1} =
        (fun z => Ti.inv z 0) ⁻¹' Set.Icc (bandPt p (a + 1) - 6 * delta * meshRho p m P0 1)
          (bandPt p a + 6 * delta * meshRho p m P0 1) := by
      ext z; exact exists_mem_Icc_abs_le_iff hle hr
    rw [hEq]
    exact measurableSet_Icc.preimage hcont.measurable
  · have hle : (0 : ℝ) ≤ bandPt p m := by unfold bandPt; positivity
    have hEq : {z : Euc d | ∃ x ∈ Set.Icc (0 : ℝ) (bandPt p m),
          |x - Ti.inv z 0| ≤ 6 * delta * meshRho p m P0 1} =
        (fun z => Ti.inv z 0) ⁻¹' Set.Icc (0 - 6 * delta * meshRho p m P0 1)
          (bandPt p m + 6 * delta * meshRho p m P0 1) := by
      ext z; exact exists_mem_Icc_abs_le_iff hle hr
    rw [hEq]
    exact measurableSet_Icc.preimage hcont.measurable

private lemma measurable_enlargedSkip {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p)
    (m P0 : ℕ) (delta : ℝ) (hdelta : 0 < delta) (Ti : Homothety d) :
    Measurable (fun z : Euc d => enlargedSkip p m P0 delta Ti z) := by
  unfold enlargedSkip
  have hrew : (fun z : Euc d => ((Finset.range (m + 1)).filter (fun a =>
      ∃ x ∈ closure (bandInterval p m a), |x - Ti.inv z 0| ≤ 6 * delta * meshRho p m P0 1)).sup id) =
      fun z => (Finset.range (m + 1)).sup (fun a =>
        if ∃ x ∈ closure (bandInterval p m a), |x - Ti.inv z 0| ≤ 6 * delta * meshRho p m P0 1 then a else 0) := by
    ext z
    apply le_antisymm
    · refine Finset.sup_le fun a ha => ?_
      rw [Finset.mem_filter] at ha
      have hle := Finset.le_sup (f := fun b =>
        if ∃ x ∈ closure (bandInterval p m b), |x - Ti.inv z 0| ≤ 6 * delta * meshRho p m P0 1 then b else 0) ha.1
      simpa [ha.2] using hle
    · refine Finset.sup_le fun a ha => ?_
      split_ifs with h
      · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨ha, h⟩)
      · exact Nat.zero_le _
  rw [hrew]
  refine Finset.induction_on (Finset.range (m + 1)) ?_ ?_
  · simp [measurable_const]
  · intro a s _ ih
    have hEq : (fun z => (insert a s).sup (fun b =>
        if ∃ x ∈ closure (bandInterval p m b), |x - Ti.inv z 0| ≤ 6 * delta * meshRho p m P0 1 then b else 0)) =
        fun z => max (if ∃ x ∈ closure (bandInterval p m a), |x - Ti.inv z 0| ≤ 6 * delta * meshRho p m P0 1 then a else 0)
          (s.sup (fun b =>
            if ∃ x ∈ closure (bandInterval p m b), |x - Ti.inv z 0| ≤ 6 * delta * meshRho p m P0 1 then b else 0)) := by
      ext z; simp [Finset.sup_insert]
    rw [hEq]
    exact (Measurable.ite (measurableSet_band_enlarged hp m P0 delta hdelta Ti a)
      measurable_const measurable_const).max ih

private lemma integral_enlargedSkip_le {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    (p : ℝ) (hp : 1 < p) (m P0 deltaExp : ℕ)
    (hskip_adm : 72 * (2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 1 *
      ∑ a ∈ Finset.range (m + 1), (2 : ℝ) ^ a ≤ 1)
    (Ti : Homothety d) (hTi_L : Ti.L < 2) :
    ∫ z in box3 d, (2 : ℝ) ^ (enlargedSkip p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) Ti z) ≤
      10 + 6 * p := by
  set δ : ℝ := (2 : ℝ) ^ (-(deltaExp : ℤ))
  have hδ_pos : 0 < δ := by positivity
  set ρ1 := meshRho p m P0 1
  have hρ1_pos : 0 < ρ1 := meshRho_pos p m P0 1
  let E : ℕ → Set (Euc d) := fun a =>
    {z ∈ box3 d | ∃ x ∈ closure (bandInterval p m a), |x - Ti.inv z 0| ≤ 6 * δ * ρ1}
  have hE_meas : ∀ a, MeasurableSet (E a) := fun a =>
    (measurableSet_box3 d).inter (measurableSet_band_enlarged hp m P0 δ hδ_pos Ti a)
  have hE_vol : ∀ a ∈ Finset.range (m + 1),
      (volume (E a)).toReal ≤ 6 * bandWidth p m a + 72 * δ * ρ1 := by
    intro a _
    let lo : ℝ := if a < m then bandPt p (a + 1) else 0
    let hi : ℝ := if a < m then bandPt p a else bandPt p m
    have hlohi : lo ≤ hi := by
      dsimp only [lo, hi]; split_ifs with hlt
      · exact (bandPt_succ_lt hp a).le
      · unfold bandPt; positivity
    have hw : hi - lo = bandWidth p m a := by
      dsimp only [lo, hi, bandWidth]; split_ifs <;> ring
    have hw_nn : 0 ≤ bandWidth p m a := by linarith
    have hsub : E a ⊆ {z ∈ box3 d | z 0 ∈ Set.Icc (Ti.b 0 + Ti.L * (lo - 6 * δ * ρ1))
        (Ti.b 0 + Ti.L * (hi + 6 * δ * ρ1))} := by
      intro z ⟨hzB, hx⟩
      refine ⟨hzB, ?_⟩
      rw [closure_bandInterval_eq hp m a] at hx
      have hiff : lo - 6 * δ * ρ1 ≤ Ti.inv z 0 ∧ Ti.inv z 0 ≤ hi + 6 * δ * ρ1 := by
        dsimp only [lo, hi]
        split_ifs at hx ⊢
        · exact (exists_mem_Icc_abs_le_iff (bandPt_succ_lt hp a).le (by positivity)).mp hx
        · exact (exists_mem_Icc_abs_le_iff (by unfold bandPt; positivity) (by positivity)).mp hx
      unfold Homothety.inv at hiff
      have h1 := (le_div_iff₀ Ti.hL).mp hiff.1
      have h2 := (div_le_iff₀ Ti.hL).mp hiff.2
      exact ⟨by linarith, by linarith⟩
    have hwidth_nn : 0 ≤ Ti.L * (hi - lo + 12 * δ * ρ1) :=
      mul_nonneg Ti.hL.le (by nlinarith [mul_pos hδ_pos hρ1_pos])
    have hvol_le : volume (E a) ≤ ENNReal.ofReal (6 * bandWidth p m a + 72 * δ * ρ1) := by
      calc volume (E a)
          ≤ volume {z ∈ box3 d | z 0 ∈ Set.Icc (Ti.b 0 + Ti.L * (lo - 6 * δ * ρ1))
              (Ti.b 0 + Ti.L * (hi + 6 * δ * ρ1))} := measure_mono hsub
        _ ≤ volume (Set.Icc (Ti.b 0 + Ti.L * (lo - 6 * δ * ρ1))
              (Ti.b 0 + Ti.L * (hi + 6 * δ * ρ1))) * ENNReal.ofReal 3 :=
            volume_coord_slice_box3 hd 0 _
        _ = ENNReal.ofReal ((Ti.L * (hi - lo + 12 * δ * ρ1)) * 3) := by
            rw [Real.volume_Icc,
              show Ti.b 0 + Ti.L * (hi + 6 * δ * ρ1) - (Ti.b 0 + Ti.L * (lo - 6 * δ * ρ1)) =
                Ti.L * (hi - lo + 12 * δ * ρ1) by ring,
              ← ENNReal.ofReal_mul hwidth_nn]
        _ ≤ ENNReal.ofReal (6 * bandWidth p m a + 72 * δ * ρ1) := by
            apply ENNReal.ofReal_le_ofReal
            rw [hw]
            have hsum_nn : 0 ≤ bandWidth p m a + 12 * δ * ρ1 := by nlinarith [mul_pos hδ_pos hρ1_pos]
            nlinarith [Ti.hL, hTi_L]
    calc (volume (E a)).toReal
        ≤ (ENNReal.ofReal (6 * bandWidth p m a + 72 * δ * ρ1)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
      _ = 6 * bandWidth p m a + 72 * δ * ρ1 :=
          ENNReal.toReal_ofReal (by nlinarith [mul_pos hδ_pos hρ1_pos])
  have hpw : ∀ z ∈ box3 d,
      (2 : ℝ) ^ (enlargedSkip p m P0 δ Ti z) ≤
        1 + ∑ a ∈ Finset.range (m + 1), (E a).indicator (fun _ => (2 : ℝ) ^ a) z := by
    intro z hzB
    set S := (Finset.range (m + 1)).filter (fun a =>
      ∃ x ∈ closure (bandInterval p m a), |x - Ti.inv z 0| ≤ 6 * δ * ρ1)
    by_cases hne : S.Nonempty
    · obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup S hne id
      have ha₀_r : a₀ ∈ Finset.range (m + 1) := (Finset.mem_filter.mp ha₀).1
      have hzEa₀ : z ∈ E a₀ := ⟨hzB, (Finset.mem_filter.mp ha₀).2⟩
      have hterm_le : (2 : ℝ) ^ a₀ ≤
          ∑ a ∈ Finset.range (m + 1), (E a).indicator (fun _ => (2 : ℝ) ^ a) z := by
        have hsing := Finset.single_le_sum
          (f := fun a => (E a).indicator (fun _ => (2 : ℝ) ^ a) z)
          (fun a _ => Set.indicator_nonneg (fun _ _ => by positivity) z) ha₀_r
        rwa [Set.indicator_of_mem hzEa₀] at hsing
      change (2 : ℝ) ^ (S.sup id) ≤ _
      rw [hsup]; dsimp only [id]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      change (2 : ℝ) ^ (S.sup id) ≤ _
      rw [hne, Finset.sup_empty]
      have hsum_nn : 0 ≤ ∑ a ∈ Finset.range (m + 1), (E a).indicator (fun _ => (2 : ℝ) ^ a) z :=
        Finset.sum_nonneg fun a _ => Set.indicator_nonneg (fun _ _ => by positivity) z
      change (2 : ℝ) ^ (0 : ℕ) ≤ _
      rw [pow_zero]; linarith
  have hfin : volume (box3 d) < ⊤ := by rw [volume_box3]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (box3 d)) := ⟨by simpa using hfin⟩
  have hint_lhs : IntegrableOn (fun z => (2 : ℝ) ^ (enlargedSkip p m P0 δ Ti z)) (box3 d) volume := by
    refine Integrable.of_bound
      ((measurable_const.pow (measurable_enlargedSkip hp m P0 δ hδ_pos Ti)).aestronglyMeasurable)
      ((2 : ℝ) ^ m) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine pow_le_pow_right₀ (by norm_num) ?_
    unfold enlargedSkip
    refine Finset.sup_le fun a ha => ?_
    have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1; dsimp only [id]; omega
  have hint_ind : ∀ a ∈ Finset.range (m + 1),
      IntegrableOn ((E a).indicator (fun _ => (2 : ℝ) ^ a)) (box3 d) volume := by
    intro a _
    exact (integrableOn_const (hs := hfin.ne)).indicator (hE_meas a)
  have hint_rhs : IntegrableOn (fun z => 1 + ∑ a ∈ Finset.range (m + 1),
      (E a).indicator (fun _ => (2 : ℝ) ^ a) z) (box3 d) volume :=
    (integrableOn_const (hs := hfin.ne)).add (integrable_finsetSum _ hint_ind)
  calc ∫ z in box3 d, (2 : ℝ) ^ (enlargedSkip p m P0 δ Ti z)
      ≤ ∫ z in box3 d, (1 + ∑ a ∈ Finset.range (m + 1), (E a).indicator (fun _ => (2 : ℝ) ^ a) z) :=
        setIntegral_mono_on hint_lhs hint_rhs (measurableSet_box3 d) hpw
    _ = (∫ _z in box3 d, (1 : ℝ)) +
        ∑ a ∈ Finset.range (m + 1), ∫ z in box3 d, (E a).indicator (fun _ => (2 : ℝ) ^ a) z := by
        rw [integral_add (integrableOn_const (hs := hfin.ne)) (integrable_finsetSum _ hint_ind),
          integral_finsetSum _ hint_ind]
    _ = (volume (box3 d)).toReal +
        ∑ a ∈ Finset.range (m + 1), (volume (E a)).toReal * (2 : ℝ) ^ a := by
        congr 1
        · simp [Measure.real]
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [setIntegral_indicator (hE_meas a), Set.inter_eq_self_of_subset_right (fun _ h => h.1)]
          simp [Measure.real]
    _ ≤ 9 + ∑ a ∈ Finset.range (m + 1), (6 * bandWidth p m a + 72 * δ * ρ1) * (2 : ℝ) ^ a := by
        apply add_le_add
        · rw [volume_box3, ENNReal.toReal_ofReal (by positivity)]
          rcases hd with rfl | rfl <;> norm_num
        · exact Finset.sum_le_sum fun a ha =>
            mul_le_mul_of_nonneg_right (hE_vol a ha) (by positivity)
    _ = 9 + 6 * (∑ a ∈ Finset.range (m + 1), (2 : ℝ) ^ a * bandWidth p m a) +
        72 * δ * ρ1 * (∑ a ∈ Finset.range (m + 1), (2 : ℝ) ^ a) := by
        have hsum : ∑ a ∈ Finset.range (m + 1), (6 * bandWidth p m a + 72 * δ * ρ1) * (2 : ℝ) ^ a =
            6 * (∑ a ∈ Finset.range (m + 1), (2 : ℝ) ^ a * bandWidth p m a) +
            72 * δ * ρ1 * (∑ a ∈ Finset.range (m + 1), (2 : ℝ) ^ a) := by
          simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          have hA : ∑ a ∈ Finset.range (m + 1), 6 * bandWidth p m a * (2 : ℝ) ^ a =
              ∑ a ∈ Finset.range (m + 1), 6 * ((2 : ℝ) ^ a * bandWidth p m a) :=
            Finset.sum_congr rfl fun a _ => by ring
          have hB : ∑ a ∈ Finset.range (m + 1), 72 * δ * ρ1 * (2 : ℝ) ^ a =
              ∑ a ∈ Finset.range (m + 1), 72 * δ * ρ1 * (2 : ℝ) ^ a := rfl
          rw [hA]
        linarith
    _ ≤ 9 + 6 * p + 1 := by
        linarith [sum_bandWidth_le_p hp m, hskip_adm]
    _ = 10 + 6 * p := by ring

/-! ### Section 5: Measurability, Word Coupling, and Expected Value via Lemmas 2.1 and 4.1 -/

private lemma measurable_floor : Measurable (Int.floor : ℝ → ℤ) := by
  refine measurable_to_countable' fun n => ?_
  have hEq : (Int.floor : ℝ → ℤ) ⁻¹' {n} = Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    ext x; simp
  rw [hEq]; exact measurableSet_Ico

private lemma measurable_gridCoord (e : ℕ) : Measurable (gridCoord e) := by
  unfold gridCoord
  exact (measurable_of_countable (fun z : ℤ => min z.toNat (2 ^ e - 1))).comp
    (measurable_floor.comp (measurable_id.mul measurable_const))

private lemma measurable_homothety_inv {d : ℕ} (T : Homothety d) :
    Measurable (fun z : Euc d => T.inv z) :=
  measurable_pi_iff.mpr fun j => (continuous_homothety_inv_coord T j).measurable

private lemma measurable_parentIdx {d : ℕ} [NeZero d] (p : ℝ) (m P0 k : ℕ) :
    Measurable (parentIdx d p m P0 k) := by
  unfold parentIdx
  dsimp only
  have hcoord : ∀ j : Fin d, Measurable (fun x : Euc d => gridCoord (rhoExp p m P0 (k - 1)) (x j)) :=
    fun j => (measurable_gridCoord _).comp (continuous_apply j : Continuous (fun x : Euc d => x j)).measurable
  by_cases hd1 : d = 1
  · simp only [hd1, ↓reduceDIte]
    have hEq : (fun x : Euc d => (⟨gridCoord (rhoExp p m P0 (k - 1)) (x 0), by
        have hpos : 0 < 2 ^ rhoExp p m P0 (k - 1) := by positivity
        have hlt : gridCoord (rhoExp p m P0 (k - 1)) (x 0) < 2 ^ rhoExp p m P0 (k - 1) := by
          unfold gridCoord; omega
        simpa [numParents, hd1] using hlt⟩ : Fin (numParents d p m P0 k))) =
      (fun n : ℕ => (⟨min n (2 ^ rhoExp p m P0 (k - 1) - 1), by
        have hpos : 0 < 2 ^ rhoExp p m P0 (k - 1) := by positivity
        have hlt : min n (2 ^ rhoExp p m P0 (k - 1) - 1) < 2 ^ rhoExp p m P0 (k - 1) := by omega
        simp [numParents, hd1]⟩ : Fin (numParents d p m P0 k))) ∘
      (fun x : Euc d => gridCoord (rhoExp p m P0 (k - 1)) (x 0)) := by
      ext x; dsimp only [Function.comp_apply]; unfold gridCoord; omega
    rw [hEq]
    exact (measurable_of_countable _).comp (hcoord 0)
  · simp only [hd1, ↓reduceDIte]
    by_cases h1d : 1 < d
    · simp only [h1d, ↓reduceDIte]
      exact (measurable_of_countable (fun ab : ℕ × ℕ =>
        (⟨(ab.1 * 2 ^ rhoExp p m P0 (k - 1) + ab.2) % numParents d p m P0 k,
          Nat.mod_lt _ (by unfold numParents; positivity)⟩ : Fin (numParents d p m P0 k)))).comp
        ((hcoord 0).prodMk (hcoord ⟨1, h1d⟩))
    · simp only [h1d, ↓reduceDIte]
      exact (measurable_of_countable (fun n : ℕ =>
        (⟨(n * 2 ^ rhoExp p m P0 (k - 1) + 0) % numParents d p m P0 k,
          Nat.mod_lt _ (by unfold numParents; positivity)⟩ : Fin (numParents d p m P0 k)))).comp
        (hcoord 0)

private lemma measurable_localWordAndPos {d : ℕ} [NeZero d] (p : ℝ) (m P0 k : ℕ) :
    Measurable (localWordAndPos d p m P0 k) := by
  unfold localWordAndPos
  dsimp only
  have hcoord : ∀ j : Fin d, Measurable (fun x : Euc d => gridCoord (rhoExp p m P0 k) (x j)) :=
    fun j => (measurable_gridCoord _).comp (continuous_apply j : Continuous (fun x : Euc d => x j)).measurable
  by_cases hd1 : d = 1
  · subst hd1
    simp only [↓reduceIte]
    exact (measurable_of_countable (fun n : ℕ =>
      let c0 := n % (2 ^ subdivExp p m P0 k)
      ((⟨(c0 / 4) % wordsPerParent 1 p m P0 k,
          Nat.mod_lt _ (by unfold wordsPerParent; positivity)⟩ : Fin (wordsPerParent 1 p m P0 k)),
       (⟨c0 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4)))).comp (hcoord 0)
  · simp only [hd1, ↓reduceIte]
    by_cases h1d : 1 < d
    · simp only [h1d, ↓reduceDIte]
      exact (measurable_of_countable (fun ab : ℕ × ℕ =>
        let s := subdivExp p m P0 k
        let c0 := ab.1 % (2 ^ s)
        let c1 := ab.2 % (2 ^ s)
        let w0 := c0 / 2
        let w1 := c1 / 2
        let half := 2 ^ (s - 1)
        ((⟨(w0 * half + w1) % wordsPerParent d p m P0 k,
            Nat.mod_lt _ (by unfold wordsPerParent; positivity)⟩ : Fin (wordsPerParent d p m P0 k)),
         (⟨2 * (c0 % 2) + (c1 % 2), by omega⟩ : Fin 4)))).comp
        ((hcoord 0).prodMk (hcoord ⟨1, h1d⟩))
    · simp only [h1d, ↓reduceDIte]
      exact (measurable_of_countable (fun n : ℕ =>
        let s := subdivExp p m P0 k
        let c0 := n % (2 ^ s)
        let w0 := c0 / 2
        let half := 2 ^ (s - 1)
        ((⟨(w0 * half + 0 / 2) % wordsPerParent d p m P0 k,
            Nat.mod_lt _ (by unfold wordsPerParent; positivity)⟩ : Fin (wordsPerParent d p m P0 k)),
         (⟨2 * (c0 % 2) + 0 % 2, by omega⟩ : Fin 4)))).comp (hcoord 0)

private lemma measurable_bitAt {d : ℕ} [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) (k : Fin m) :
    Measurable (fun x : Euc d => bitAt d p m P0 ω k x) := by
  have hpair : Measurable (fun x : Euc d =>
      (parentIdx d p m P0 (k.1 + 1) x, localWordAndPos d p m P0 (k.1 + 1) x)) :=
    (measurable_parentIdx p m P0 (k.1 + 1)).prodMk (measurable_localWordAndPos p m P0 (k.1 + 1))
  exact (measurable_of_countable (fun pwp :
      Fin (numParents d p m P0 (k.1 + 1)) × (Fin (wordsPerParent d p m P0 (k.1 + 1)) × Fin 4) =>
      (oddWordOfFin8 ⟨(ω k pwp.1 pwp.2.1).val % 8, Nat.mod_lt _ (by decide)⟩).1 pwp.2.2)).comp hpair

private lemma measurable_skipV {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p)
    {m P0 deltaExp : ℕ} (hm : 1 ≤ m) (T : ValidTree d p m P0 deltaExp) (u : T.toTree.V) :
    Measurable (fun z : Euc d => T.skipV hm z u) := by
  cases u with
  | none => exact measurable_const
  | some v =>
    unfold ValidTree.skipV
    dsimp only
    cases hanc : T.depth1Anc (some v) with
    | none => exact measurable_const
    | some v1 =>
      exact (measurable_of_countable (fun a : ℕ => decide (v.1.1 ≤ a))).comp
        (measurable_enlargedSkip hp m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) (by positivity)
          (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v1.1))

private lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

private lemma measurableSet_survSet {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p)
    {m P0 deltaExp : ℕ} (hm : 1 ≤ m) (T : ValidTree d p m P0 deltaExp)
    (ω : StageSampleSpace d p m P0) :
    MeasurableSet (T.survSet hm ω) := by
  have hEq : T.survSet hm ω = box3 d ∩ ⋃ w ∈ T.toTree.leaves, ⋂ u : T.toTree.V,
      if u ≠ T.toTree.root ∧ T.toTree.IsAnc u w then
        {z : Euc d | T.skipV hm z u ≠ false} ∪
          match u with
          | none => Set.univ
          | some v =>
            let Tv := ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v.1
            {z : Euc d | Tv.inv z ∈ unitCube d} ∩
            {z : Euc d | bitAt d p m P0 ω ⟨v.1.1 - 1, by
              have := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).2.1
              have := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).1; omega⟩ (Tv.inv z) = true}
      else Set.univ := by
    ext z
    simp only [ValidTree.survSet, ValidTree.TreeSurvives, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iUnion, Set.mem_iInter, exists_prop]
    refine and_congr_right fun _ => exists_congr fun w => and_congr_right fun _ =>
      forall_congr' fun u => ?_
    split_ifs with h
    · simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hsurv
        by_cases hsf : T.skipV hm z u = false
        · right
          have hs := hsurv h.1 h.2 hsf
          cases u with
          | none => trivial
          | some v => exact hs
        · left; exact hsf
      · intro hor _ _ hsf
        rcases hor with hne | hok
        · exact absurd hsf hne
        · cases u with
          | none => trivial
          | some v => exact hok
    · simp only [Set.mem_univ, iff_true]
      intro h1 h2; exact absurd ⟨h1, h2⟩ h
  rw [hEq]
  refine (measurableSet_box3 d).inter
    (MeasurableSet.biUnion (Finset.countable_toSet T.toTree.leaves) fun w _ =>
      MeasurableSet.iInter fun u => ?_)
  split_ifs with h
  · refine MeasurableSet.union
      (((measurable_skipV hp hm T u) (measurableSet_singleton false)).compl) ?_
    cases u with
    | none => exact MeasurableSet.univ
    | some v =>
      let Tv := ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v.1
      refine MeasurableSet.inter ((measurableSet_unitCube d).preimage (measurable_homothety_inv Tv)) ?_
      exact ((measurable_bitAt p m P0 ω _).comp (measurable_homothety_inv Tv))
        (measurableSet_singleton true)
  · exact MeasurableSet.univ

/-! #### Independent odd-parity word depth spaces and finite bit properties -/

/-- Extract bit `pos` of odd-parity word `i : Fin 8`. -/
private def oddWordBit (i : Fin 8) (pos : Fin 4) : Bool := (oddWordOfFin8 i).1 pos

private lemma oddWordBit_card_true (pos : Fin 4) :
    (Finset.univ.filter (fun i : Fin 8 => oddWordBit i pos = true)).card = 4 := by
  revert pos; decide

private lemma oddWordBit_comp_eq (i : Fin 8) (pos : Fin 4) :
    oddWordBit ⟨(i.1 + 4) % 8, Nat.mod_lt _ (by decide)⟩ pos = !(oddWordBit i pos) := by
  revert i pos; decide

private lemma oddWordBit_card_pair (p₁ p₂ : Fin 4) (hne : p₁ ≠ p₂) :
    (Finset.univ.filter (fun i : Fin 8 =>
      oddWordBit i p₁ = true ∧ oddWordBit i p₂ = true)).card = 2 := by
  revert p₁ p₂ hne; decide

private lemma finProb_eval_single {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]
    (a : α) (Q : β → Prop) :
    finProb (fun f : α → β => Q (f a)) = finProb Q := by
  let e : (β × ({x : α // x ≠ a} → β)) ≃ (α → β) :=
    { toFun := fun p x => if h : x = a then p.1 else p.2 ⟨x, h⟩
      invFun := fun f => (f a, fun x => f x.1)
      left_inv := fun ⟨y, g⟩ => by
        ext
        · simp
        · rename_i x; simp [x.2]
      right_inv := fun f => by
        ext x; by_cases h : x = a <;> simp [h] }
  rw [← finProb_equiv e]
  have hpred : (fun p : β × ({x : α // x ≠ a} → β) => Q (e p a)) = fun p => Q p.1 := by
    ext ⟨y, g⟩; simp [e]
  rw [hpred]
  unfold finProb
  have hfilt : (Finset.univ.filter (fun p : β × ({x : α // x ≠ a} → β) => Q p.1)) =
      (Finset.univ.filter Q) ×ˢ (Finset.univ : Finset ({x : α // x ≠ a} → β)) := by
    ext ⟨y, g⟩; simp
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_prod]
  push_cast
  have hne : (Fintype.card ({x : α // x ≠ a} → β) : ℝ) ≠ 0 := by
    have hpos : 0 < Fintype.card ({x : α // x ≠ a} → β) := Fintype.card_pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  field_simp [hne]

private lemma finProb_eval_pair {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]
    {a b : α} (hab : a ≠ b) (Q₁ Q₂ : β → Prop) :
    finProb (fun f : α → β => Q₁ (f a) ∧ Q₂ (f b)) = finProb Q₁ * finProb Q₂ := by
  let Rest := {x : α // x ≠ a ∧ x ≠ b}
  let e : ((β × β) × (Rest → β)) ≃ (α → β) :=
    { toFun := fun p x =>
        if ha : x = a then p.1.1
        else if hb : x = b then p.1.2
        else p.2 ⟨x, ha, hb⟩
      invFun := fun f => ((f a, f b), fun x => f x.1)
      left_inv := fun ⟨⟨y₁, y₂⟩, g⟩ => by
        ext
        · simp
        · simp [hab.symm]
        · rename_i x; simp [x.2.1, x.2.2]
      right_inv := fun f => by
        ext x
        by_cases ha : x = a
        · simp [ha]
        · by_cases hb : x = b
          · subst hb; simp [hab.symm]
          · simp [ha, hb] }
  rw [← finProb_equiv e]
  have hpred : (fun p : (β × β) × (Rest → β) => Q₁ (e p a) ∧ Q₂ (e p b)) =
      fun p => Q₁ p.1.1 ∧ Q₂ p.1.2 := by
    ext ⟨⟨y₁, y₂⟩, g⟩; simp [e, hab.symm]
  rw [hpred, finProb_eq_card_filter, finProb_eq_card_filter Q₁, finProb_eq_card_filter Q₂]
  have hfilt : Finset.univ.filter (fun p : (β × β) × (Rest → β) => Q₁ p.1.1 ∧ Q₂ p.1.2) =
      ((Finset.univ.filter Q₁) ×ˢ (Finset.univ.filter Q₂)) ×ˢ (Finset.univ : Finset (Rest → β)) := by
    ext ⟨⟨y₁, y₂⟩, g⟩; simp
  rw [hfilt, Finset.card_product, Finset.card_product, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod]
  push_cast
  have hne : (Fintype.card (Rest → β) : ℝ) ≠ 0 := by
    have hpos : 0 < Fintype.card (Rest → β) := Fintype.card_pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  field_simp [hne]

/-- Independent uniform odd-word space at depth `k : Fin m`. -/
private abbrev IndDepthSpace (d : ℕ) (p : ℝ) (m P0 : ℕ) (k : Fin m) : Type :=
  (Fin (numParents d p m P0 (k.1 + 1)) × Fin (wordsPerParent d p m P0 (k.1 + 1))) → Fin 8

/-- Coupled independent-word bit function at `(z, k, ωk, u)`. -/
private def bitInd {d : ℕ} [NeZero d] {p : ℝ} {m P0 deltaExp : ℕ} (hm : 1 ≤ m)
    (T : ValidTree d p m P0 deltaExp) (z : Euc d) (k : Fin m)
    (ωk : IndDepthSpace d p m P0 k) (u : T.toTree.V) : Bool :=
  match u with
  | none => false
  | some v =>
    let x := (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v.1).inv z
    let pid := parentIdx d p m P0 (k.1 + 1) x
    let wp := localWordAndPos d p m P0 (k.1 + 1) x
    oddWordBit (ωk (pid, wp.1)) wp.2

private lemma measurable_bitInd {d : ℕ} [NeZero d] {p : ℝ} {m P0 deltaExp : ℕ} (hm : 1 ≤ m)
    (T : ValidTree d p m P0 deltaExp) (k : Fin m) (ωk : IndDepthSpace d p m P0 k) (u : T.toTree.V) :
    Measurable (fun z : Euc d => bitInd hm T z k ωk u) := by
  cases u with
  | none => exact measurable_const
  | some v =>
    let Tv := ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v.1
    have hpair : Measurable (fun z : Euc d =>
        (parentIdx d p m P0 (k.1 + 1) (Tv.inv z), localWordAndPos d p m P0 (k.1 + 1) (Tv.inv z))) :=
      ((measurable_parentIdx p m P0 (k.1 + 1)).comp (measurable_homothety_inv Tv)).prodMk
        ((measurable_localWordAndPos p m P0 (k.1 + 1)).comp (measurable_homothety_inv Tv))
    exact (measurable_of_countable (fun pwp :
        Fin (numParents d p m P0 (k.1 + 1)) × (Fin (wordsPerParent d p m P0 (k.1 + 1)) × Fin 4) =>
        oddWordBit (ωk (pwp.1, pwp.2.1)) pwp.2.2)).comp hpair

private lemma bitInd_fair {d : ℕ} [NeZero d] {p : ℝ} {m P0 deltaExp : ℕ} (hm : 1 ≤ m)
    (T : ValidTree d p m P0 deltaExp) (z : Euc d) (k : Fin m) (u : T.toTree.V)
    (hdu : T.toTree.depth u = k.1 + 1) :
    finProb (fun ωk : IndDepthSpace d p m P0 k => bitInd hm T z k ωk u = true) = 1 / 2 := by
  cases u with
  | none => change 0 = k.1 + 1 at hdu; omega
  | some v =>
    let x := (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v.1).inv z
    let pid := parentIdx d p m P0 (k.1 + 1) x
    let wp := localWordAndPos d p m P0 (k.1 + 1) x
    refine (finProb_eval_single (pid, wp.1) (fun i : Fin 8 => oddWordBit i wp.2 = true)).trans ?_
    rw [finProb_eq_card_filter, Fintype.card_fin, oddWordBit_card_true wp.2]
    norm_num

private lemma bitInd_comp {d : ℕ} [NeZero d] {p : ℝ} {m P0 deltaExp : ℕ} (hm : 1 ≤ m)
    (T : ValidTree d p m P0 deltaExp) (z : Euc d) (k : Fin m) :
    ∃ inv : Equiv.Perm (IndDepthSpace d p m P0 k),
      ∀ ωk u, T.toTree.depth u = k.1 + 1 →
        bitInd hm T z k (inv ωk) u = !(bitInd hm T z k ωk u) := by
  let flip8 : Equiv.Perm (Fin 8) :=
    { toFun := fun i => ⟨(i.1 + 4) % 8, Nat.mod_lt _ (by decide)⟩
      invFun := fun i => ⟨(i.1 + 4) % 8, Nat.mod_lt _ (by decide)⟩
      left_inv := fun i => by ext; dsimp only; omega
      right_inv := fun i => by ext; dsimp only; omega }
  refine ⟨{ toFun := fun ωk a => flip8 (ωk a)
            invFun := fun ωk a => flip8 (ωk a)
            left_inv := fun ωk => by ext a; exact congrArg Fin.val (flip8.left_inv (ωk a))
            right_inv := fun ωk => by ext a; exact congrArg Fin.val (flip8.right_inv (ωk a)) }, ?_⟩
  intro ωk u hdu
  cases u with
  | none => change 0 = k.1 + 1 at hdu; omega
  | some v =>
    unfold bitInd
    exact oddWordBit_comp_eq _ _

private lemma bitInd_pair {d : ℕ} [NeZero d] {p : ℝ} {m P0 deltaExp : ℕ} (hm : 1 ≤ m)
    (T : ValidTree d p m P0 deltaExp) (z : Euc d) (k : Fin m) (u₁ u₂ : T.toTree.V)
    (h1 : T.toTree.depth u₁ = k.1 + 1) (h2 : T.toTree.depth u₂ = k.1 + 1) :
    (∀ ωk : IndDepthSpace d p m P0 k, bitInd hm T z k ωk u₁ = bitInd hm T z k ωk u₂) ∨
    finProb (fun ωk : IndDepthSpace d p m P0 k =>
      bitInd hm T z k ωk u₁ = true ∧ bitInd hm T z k ωk u₂ = true) = 1 / 4 := by
  cases u₁ with
  | none => change 0 = k.1 + 1 at h1; omega
  | some v₁ =>
    cases u₂ with
    | none => change 0 = k.1 + 1 at h2; omega
    | some v₂ =>
      let x₁ := (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v₁.1).inv z
      let x₂ := (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v₂.1).inv z
      let a₁ := (parentIdx d p m P0 (k.1 + 1) x₁, (localWordAndPos d p m P0 (k.1 + 1) x₁).1)
      let a₂ := (parentIdx d p m P0 (k.1 + 1) x₂, (localWordAndPos d p m P0 (k.1 + 1) x₂).1)
      let p₁ := (localWordAndPos d p m P0 (k.1 + 1) x₁).2
      let p₂ := (localWordAndPos d p m P0 (k.1 + 1) x₂).2
      by_cases ha : a₁ = a₂
      · by_cases hp : p₁ = p₂
        · left; intro ωk
          change oddWordBit (ωk a₁) p₁ = oddWordBit (ωk a₂) p₂
          rw [ha, hp]
        · right
          have hpred : (fun ωk : IndDepthSpace d p m P0 k =>
              bitInd hm T z k ωk (some v₁) = true ∧ bitInd hm T z k ωk (some v₂) = true) =
              fun ωk => oddWordBit (ωk a₁) p₁ = true ∧ oddWordBit (ωk a₁) p₂ = true := by
            ext ωk
            change (oddWordBit (ωk a₁) p₁ = true ∧ oddWordBit (ωk a₂) p₂ = true) ↔ _
            rw [ha]
          rw [hpred]
          refine (finProb_eval_single a₁
            (fun i : Fin 8 => oddWordBit i p₁ = true ∧ oddWordBit i p₂ = true)).trans ?_
          rw [finProb_eq_card_filter, Fintype.card_fin, oddWordBit_card_pair p₁ p₂ hp]
          norm_num
      · right
        refine (finProb_eval_pair ha
          (fun i : Fin 8 => oddWordBit i p₁ = true)
          (fun i : Fin 8 => oddWordBit i p₂ = true)).trans ?_
        rw [finProb_eq_card_filter, finProb_eq_card_filter, Fintype.card_fin,
          oddWordBit_card_true p₁, oddWordBit_card_true p₂]
        norm_num

private lemma subdivExp_ge_fourteen {p : ℝ} {m P0 k : ℕ} (hP0 : 2 ≤ P0) (hk : 1 ≤ k) :
    14 ≤ subdivExp p m P0 k := by
  unfold subdivExp rhoExp
  rw [ite_eq_right (by omega : k ≠ 0)]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp; omega
  · rw [ite_eq_right (by omega : k - 1 ≠ 0)]
    have h8 : 8 ^ k = 8 * 8 ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have h1 : 1 ≤ 8 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    have hsub : bandExp p m + P0 * (8 * 8 ^ (k - 1)) - (bandExp p m + P0 * 8 ^ (k - 1)) =
        7 * P0 * 8 ^ (k - 1) := by
      have : P0 * (8 * 8 ^ (k - 1)) = P0 * 8 ^ (k - 1) + 7 * P0 * 8 ^ (k - 1) := by ring
      omega
    rw [h8, hsub]; nlinarith

private lemma eight_dvd_wordsPerParent {d : ℕ} (hd : d = 1 ∨ d = 2)
    (p : ℝ) {m P0 k : ℕ} (hP0 : 2 ≤ P0) (hk : 1 ≤ k) :
    8 ∣ wordsPerParent d p m P0 k := by
  unfold wordsPerParent
  have hd1 : 1 ≤ d := by rcases hd with rfl | rfl <;> omega
  have h14 := subdivExp_ge_fourteen (p := p) (m := m) hP0 hk
  have h14d : 14 ≤ d * subdivExp p m P0 k := le_trans h14 (Nat.le_mul_of_pos_left _ hd1)
  have hge3 : 3 ≤ d * subdivExp p m P0 k - 2 := by omega
  have hEq : 2 ^ (d * subdivExp p m P0 k - 2) = 8 * 2 ^ (d * subdivExp p m P0 k - 2 - 3) := by
    have : d * subdivExp p m P0 k - 2 = 3 + (d * subdivExp p m P0 k - 2 - 3) := by omega
    conv_lhs => rw [this, pow_add]; norm_num
  exact ⟨2 ^ (d * subdivExp p m P0 k - 2 - 3), hEq⟩

private lemma stageLambda_le_wordsPerParent {d : ℕ} {p : ℝ} {m P0 k : ℕ}
    (hm : 1 ≤ m)
    (hHk : (m : ℝ) * (stageLambda m : ℝ) ^ 2 / (2 * (wordsPerParent d p m P0 k : ℝ)) ≤ tau m) :
    stageLambda m ≤ wordsPerParent d p m P0 k := by
  have hH_pos : (0 : ℝ) < (wordsPerParent d p m P0 k : ℝ) := by unfold wordsPerParent; positivity
  have hτ_le : tau m ≤ 1 / 2 := by
    unfold tau
    calc (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-(1 : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hΛ1 : (1 : ℝ) ≤ (stageLambda m : ℝ) := by
    unfold stageLambda; exact_mod_cast Nat.one_le_pow (m + 1) (2 ^ (m + 1) + 1) (Nat.succ_pos _)
  have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (wordsPerParent d p m P0 k : ℝ))).mp
    (le_trans hHk hτ_le)
  have h2 : (stageLambda m : ℝ) ≤ (wordsPerParent d p m P0 k : ℝ) := by nlinarith
  exact_mod_cast h2

/-- Flattened parent-slot index `(k, pid)` across all depths `k : Fin m`. -/
private abbrev SlotIdx (d : ℕ) (p : ℝ) (m P0 : ℕ) : Type :=
  Σ k : Fin m, Fin (numParents d p m P0 (k.1 + 1))

private lemma finProb_ind_proj {H N_req : ℕ} (pos : Fin N_req ↪ Fin H)
    (w : Fin N_req → Fin 8) :
    finProb (fun f : Fin H → Fin 8 => ∀ i : Fin N_req, f (pos i) = w i) = ((8 : ℝ) ^ N_req)⁻¹ := by
  let S : Finset (Fin H) := Finset.univ.image pos
  let e : ((Fin N_req → Fin 8) × ({x : Fin H // x ∉ S} → Fin 8)) ≃ (Fin H → Fin 8) :=
    { toFun := fun p x =>
        if hx : x ∈ S then
          p.1 (Classical.choose (Finset.mem_image.mp hx))
        else p.2 ⟨x, hx⟩
      invFun := fun f => (fun i => f (pos i), fun x => f x.1)
      left_inv := fun ⟨g, h⟩ => by
        ext i
        · have hmem : pos i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          dsimp only; simp only [hmem, ↓reduceDIte]
          have hch := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          have hci : Classical.choose (Finset.mem_image.mp hmem) = i := pos.injective hch
          rw [hci]
        · dsimp only; simp only [i.2, ↓reduceDIte]
      right_inv := fun f => by
        ext x
        by_cases hx : x ∈ S
        · dsimp only; simp only [hx, ↓reduceDIte]
          have hch := (Classical.choose_spec (Finset.mem_image.mp hx)).2
          rw [hch]
        · dsimp only; simp only [hx, ↓reduceDIte] }
  rw [← finProb_equiv e]
  have hpred : (fun p : (Fin N_req → Fin 8) × ({x : Fin H // x ∉ S} → Fin 8) =>
      ∀ i : Fin N_req, e p (pos i) = w i) = fun p => p.1 = w := by
    ext ⟨g, h⟩
    constructor
    · intro hg; ext i
      have hmem : pos i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hi := hg i
      change (if hx : pos i ∈ S then g (Classical.choose (Finset.mem_image.mp hx)) else h ⟨pos i, hx⟩) = w i at hi
      simp only [hmem, ↓reduceDIte] at hi
      have hch := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
      have hci : Classical.choose (Finset.mem_image.mp hmem) = i := pos.injective hch
      rw [hci] at hi; exact congrArg Fin.val hi
    · rintro rfl i
      have hmem : pos i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      change (if hx : pos i ∈ S then g (Classical.choose (Finset.mem_image.mp hx)) else h ⟨pos i, hx⟩) = g i
      simp only [hmem, ↓reduceDIte]
      have hch := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
      have hci : Classical.choose (Finset.mem_image.mp hmem) = i := pos.injective hch
      rw [hci]
  rw [hpred, finProb_eq_card_filter]
  have hfilt : Finset.univ.filter (fun p : (Fin N_req → Fin 8) × ({x : Fin H // x ∉ S} → Fin 8) => p.1 = w) =
      ({w} : Finset (Fin N_req → Fin 8)) ×ˢ (Finset.univ : Finset ({x : Fin H // x ∉ S} → Fin 8)) := by
    ext ⟨g, h⟩; simp [eq_comm]
  rw [hfilt, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  have hne : (Fintype.card ({x : Fin H // x ∉ S} → Fin 8) : ℝ) ≠ 0 := by
    have hpos : 0 < Fintype.card ({x : Fin H // x ∉ S} → Fin 8) := Fintype.card_pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  field_simp [hne]

/-- Pointwise word-coupling bound at fixed `z`: actual tree survival probability is bounded by
independent-word survival probability plus `τ = 2^{-m}`. -/
private lemma coupling_survival_le {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    (p : ℝ) (m P0 deltaExp : ℕ) (hm : 1 ≤ m) (hP0 : 2 ≤ P0)
    (hHk_adm : ∀ k ∈ Finset.Icc 1 m,
      (m : ℝ) * (stageLambda m : ℝ) ^ 2 / (2 * (wordsPerParent d p m P0 k : ℝ)) ≤ tau m)
    (T : ValidTree d p m P0 deltaExp) (z : Euc d) :
    finProb (fun ω : StageSampleSpace d p m P0 => T.TreeSurvives hm ω z) ≤
      finProb (fun ω' : (k : Fin m) → IndDepthSpace d p m P0 k =>
        ∃ w ∈ T.toTree.leaves, ∀ u : T.toTree.V, u ≠ T.toTree.root → T.toTree.IsAnc u w →
          T.skipV hm z u = false →
            ∃ hk : T.toTree.depth u - 1 < m,
              bitInd hm T z ⟨T.toTree.depth u - 1, hk⟩ (ω' ⟨T.toTree.depth u - 1, hk⟩) u = true) +
      tau m := by
  -- Index directly by SlotIdx = Σ k : Fin m, Fin (numParents ... (k.1 + 1)) (zero casts!)
  let Idx := SlotIdx d p m P0
  let H : Idx → ℕ := fun s => wordsPerParent d p m P0 (s.1.1 + 1)
  let QSet : (s : Idx) → Finset (Fin (H s)) := fun s =>
    (T.V.filter (fun v => v.1 = s.1.1 + 1 ∧
      parentIdx d p m P0 (s.1.1 + 1)
        ((ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v).inv z) = s.2)).image
      (fun v => (localWordAndPos d p m P0 (s.1.1 + 1)
        ((ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v).inv z)).1)
  let N_req : Idx → ℕ := fun s => (QSet s).card
  let pos : (s : Idx) → Fin (N_req s) ↪ Fin (H s) := fun s =>
    ((QSet s).equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  let Out := (s : Idx) → (Fin (N_req s) → Fin 8)
  -- Recover the bit of a vertex v ∈ T.V from an outcome `out : Out`
  let bitOfOut : Out → T.toTree.V → Bool := fun out u =>
    match u with
    | none => false
    | some v =>
      let hk : v.1.1 - 1 < m := by
        have h1 := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).1
        have h2 := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).2.1; omega
      let k : Fin m := ⟨v.1.1 - 1, hk⟩
      let x := (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v.1).inv z
      let pid := parentIdx d p m P0 (k.1 + 1) x
      let wp := localWordAndPos d p m P0 (k.1 + 1) x
      let s : Idx := ⟨k, pid⟩
      have hwid_mem : wp.1 ∈ QSet s := by
        dsimp only [QSet, s]
        rw [Finset.mem_image]
        refine ⟨v.1, Finset.mem_filter.mpr ⟨v.2, ?_, rfl⟩, rfl⟩
        have h1 := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).1
        dsimp only [k]; omega
      let idx : Fin (N_req s) := (QSet s).equivFin ⟨wp.1, hwid_mem⟩
      oddWordBit (out s idx) wp.2
  let G : Out → Prop := fun out =>
    ∃ w ∈ T.toTree.leaves, ∀ u : T.toTree.V, u ≠ T.toTree.root → T.toTree.IsAnc u w →
      T.skipV hm z u = false → bitOfOut out u = true
  -- Clean currying equivalences (zero dependent casts!)
  let eActual : ((s : Idx) → Equiv.Perm (Fin (H s))) ≃ StageSampleSpace d p m P0 :=
    { toFun := fun π k pid => π ⟨k, pid⟩
      invFun := fun ω s => ω s.1 s.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eInd : ((s : Idx) → (Fin (H s) → Fin 8)) ≃ ((k : Fin m) → IndDepthSpace d p m P0 k) :=
    { toFun := fun f k pw => f ⟨k, pw.1⟩ pw.2
      invFun := fun ω' s w => ω' s.1 (s.2, w)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let projA : ((s : Idx) → Equiv.Perm (Fin (H s))) → Out := fun π s i =>
    ⟨(π s (pos s i)).val % 8, Nat.mod_lt _ (by decide)⟩
  let projI : ((s : Idx) → (Fin (H s) → Fin 8)) → Out := fun f s i => f s (pos s i)
  have hbitA : ∀ (π : (s : Idx) → Equiv.Perm (Fin (H s))) (v : {v // v ∈ T.V}),
      let hk : v.1.1 - 1 < m := by
        have h1 := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).1
        have h2 := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).2.1; omega
      bitAt d p m P0 (eActual π) ⟨v.1.1 - 1, hk⟩
        ((ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v.1).inv z) =
      bitOfOut (projA π) (some v) := by
    intro π v hk
    set k : Fin m := ⟨v.1.1 - 1, hk⟩
    set x := (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v.1).inv z
    set pid := parentIdx d p m P0 (k.1 + 1) x
    set wp := localWordAndPos d p m P0 (k.1 + 1) x
    set s : Idx := ⟨k, pid⟩
    have hpos_val : ∀ (hmem : wp.1 ∈ QSet s),
        pos s ((QSet s).equivFin ⟨wp.1, hmem⟩) = wp.1 := fun hmem =>
      congrArg Subtype.val ((QSet s).equivFin.symm_apply_apply ⟨wp.1, hmem⟩)
    change (oddWordOfFin8 ⟨(π s wp.1).val % 8, _⟩).1 wp.2 =
      (oddWordOfFin8 ⟨(π s (pos s ((QSet s).equivFin ⟨wp.1, _⟩))).val % 8, _⟩).1 wp.2
    rw [hpos_val]
  have hbitI : ∀ (f : (s : Idx) → (Fin (H s) → Fin 8)) (v : {v // v ∈ T.V}),
      let hk : v.1.1 - 1 < m := by
        have h1 := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).1
        have h2 := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).2.1; omega
      bitInd hm T z ⟨v.1.1 - 1, hk⟩ (eInd f ⟨v.1.1 - 1, hk⟩) (some v) =
      bitOfOut (projI f) (some v) := by
    intro f v hk
    set k : Fin m := ⟨v.1.1 - 1, hk⟩
    set x := (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v.1).inv z
    set pid := parentIdx d p m P0 (k.1 + 1) x
    set wp := localWordAndPos d p m P0 (k.1 + 1) x
    set s : Idx := ⟨k, pid⟩
    have hpos_val : ∀ (hmem : wp.1 ∈ QSet s),
        pos s ((QSet s).equivFin ⟨wp.1, hmem⟩) = wp.1 := fun hmem =>
      congrArg Subtype.val ((QSet s).equivFin.symm_apply_apply ⟨wp.1, hmem⟩)
    change oddWordBit (f s wp.1) wp.2 = oddWordBit (f s (pos s ((QSet s).equivFin ⟨wp.1, _⟩))) wp.2
    rw [hpos_val]
  have hactual_imp : ∀ π, T.TreeSurvives hm (eActual π) z → G (projA π) := by
    rintro π ⟨w, hw, hsurv⟩
    refine ⟨w, hw, fun u hu_ne hu_anc hu_skip => ?_⟩
    have hs := hsurv u hu_ne hu_anc hu_skip
    cases u with
    | none => exact absurd rfl hu_ne
    | some v => rw [← hbitA π v]; exact hs.2
  have hind_iff : ∀ f,
      (∃ w ∈ T.toTree.leaves, ∀ u : T.toTree.V, u ≠ T.toTree.root → T.toTree.IsAnc u w →
        T.skipV hm z u = false →
          ∃ hk : T.toTree.depth u - 1 < m,
            bitInd hm T z ⟨T.toTree.depth u - 1, hk⟩ (eInd f ⟨T.toTree.depth u - 1, hk⟩) u = true) ↔
      G (projI f) := by
    intro f
    refine exists_congr fun w => and_congr_right fun _ => forall_congr' fun u =>
      imp_congr_right fun hu_ne => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    cases u with
    | none => exact absurd rfl hu_ne
    | some v =>
      have hk : v.1.1 - 1 < m := by
        have h1 := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).1
        have h2 := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).2.1; omega
      constructor
      · rintro ⟨_, hb⟩
        change bitInd hm T z ⟨v.1.1 - 1, hk⟩ (eInd f ⟨v.1.1 - 1, hk⟩) (some v) = true at hb
        rw [← hbitI f v]; exact hb
      · intro hb
        refine ⟨hk, ?_⟩
        change bitInd hm T z ⟨v.1.1 - 1, hk⟩ (eInd f ⟨v.1.1 - 1, hk⟩) (some v) = true
        rw [hbitI f v]; exact hb
  -- Product laws on Out
  let pSlot : (s : Idx) → (Fin (N_req s) → Fin 8) → ℝ := fun s w =>
    finProb (fun π : Equiv.Perm (Fin (H s)) => ∀ i, (π (pos s i)).val % 8 = (w i).val)
  let qSlot : (s : Idx) → (Fin (N_req s) → Fin 8) → ℝ := fun s _ => ((8 : ℝ) ^ (N_req s))⁻¹
  have hPA : ∀ out : Out, finProb (fun π => projA π = out) = ∏ s : Idx, pSlot s (out s) := by
    intro out
    have hEq : (fun π => projA π = out) =
        fun π => ∀ s : Idx, ∀ i : Fin (N_req s), (π s (pos s i)).val % 8 = (out s i).val := by
      ext π
      constructor
      · intro h s i; exact congrArg Fin.val (congrFun (congrFun h s) i)
      · intro h; ext s i; exact h s i
    rw [hEq]
    dsimp only [pSlot]
    exact finProb_pi (X := fun s => Equiv.Perm (Fin (H s)))
      (fun s (π : Equiv.Perm (Fin (H s))) => ∀ i, (π (pos s i)).val % 8 = (out s i).val)
  have hPI : ∀ out : Out, finProb (fun f => projI f = out) = ∏ s : Idx, qSlot s (out s) := by
    intro out
    have hEq : (fun f => projI f = out) =
        fun f => ∀ s : Idx, ∀ i : Fin (N_req s), f s (pos s i) = out s i := by
      ext f
      constructor
      · intro h s i; exact congrFun (congrFun h s) i
      · intro h; ext s i; exact congrArg Fin.val (h s i)
    rw [hEq]
    refine (finProb_pi (X := fun s => Fin (H s) → Fin 8) (instX := fun _ => inferInstance)
      (fun s (f : Fin (H s) → Fin 8) => ∀ i, f (pos s i) = out s i)).trans ?_
    refine Finset.prod_congr rfl fun s _ => finProb_ind_proj (pos s) (out s)
  have hp_nn : ∀ s w, 0 ≤ pSlot s w := fun s w => by unfold pSlot finProb; positivity
  have hq_nn : ∀ s w, 0 ≤ qSlot s w := fun s w => by unfold qSlot; positivity
  have hp_sum : ∀ s, ∑ w : Fin (N_req s) → Fin 8, pSlot s w = 1 := by
    intro s
    have h := finProb_comp_eq_sum (fun π : Equiv.Perm (Fin (H s)) =>
      (fun i : Fin (N_req s) => (⟨(π (pos s i)).val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8)))
      (fun _ => True)
    rw [finProb_eq_one_of_forall (fun _ => trivial)] at h
    rw [h]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [↓reduceIte]
    unfold pSlot
    congr 1; ext π
    constructor
    · intro hi; ext i; exact hi i
    · intro heq i; exact congrArg Fin.val (congrFun heq i)
  have hq_sum : ∀ s, ∑ w : Fin (N_req s) → Fin 8, qSlot s w = 1 := by
    intro s
    unfold qSlot
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have hPA_sum : ∑ out : Out, ∏ s : Idx, pSlot s (out s) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun s _ => hp_sum s
  have hPI_sum : ∑ out : Out, ∏ s : Idx, qSlot s (out s) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun s _ => hq_sum s
  -- Bound ∑ pid, N_req ⟨k, pid⟩ ≤ Λ for each depth k
  have hsum_pid_le : ∀ k : Fin m,
      ∑ pid : Fin (numParents d p m P0 (k.1 + 1)), N_req ⟨k, pid⟩ ≤ stageLambda m := by
    intro k
    let S_k := (Finset.univ : Finset (Fin (numParents d p m P0 (k.1 + 1)))).biUnion
      (fun pid => T.V.filter (fun v => v.1 = k.1 + 1 ∧
        parentIdx d p m P0 (k.1 + 1)
          ((ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v).inv z) = pid))
    have hdisj : ((Finset.univ : Finset (Fin (numParents d p m P0 (k.1 + 1)))) : Set _).PairwiseDisjoint
        (fun pid => T.V.filter (fun v => v.1 = k.1 + 1 ∧
          parentIdx d p m P0 (k.1 + 1)
            ((ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v).inv z) = pid)) := by
      intro p₁ _ p₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro v h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    calc ∑ pid, N_req ⟨k, pid⟩
        ≤ ∑ pid, (T.V.filter (fun v => v.1 = k.1 + 1 ∧
            parentIdx d p m P0 (k.1 + 1)
              ((ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v).inv z) = pid)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = S_k.card := (Finset.card_biUnion hdisj).symm
      _ ≤ T.V.card := Finset.card_le_card (by
          intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨_, _, hv'⟩; exact (Finset.mem_filter.mp hv').1)
      _ ≤ stageLambda m := T.hV_card
  -- Apply Lemma 2.1 slot-by-slot
  have hslot_tv : ∀ s : Idx,
      (1 / 2 : ℝ) * ∑ w : Fin (N_req s) → Fin 8, |pSlot s w - qSlot s w| ≤
        ((N_req s : ℝ) ^ 2) / (2 * (H s : ℝ)) := by
    intro s
    have hH_pos : 0 < H s := by unfold H wordsPerParent; positivity
    have hH_div : 8 ∣ H s := eight_dvd_wordsPerParent hd p hP0 (by omega)
    have hN_le_Λ : N_req s ≤ stageLambda m := by
      have hsing := Finset.single_le_sum (f := fun pid => N_req ⟨s.1, pid⟩)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ s.2)
      exact le_trans hsing (hsum_pid_le s.1)
    have hΛ_le_H : stageLambda m ≤ H s :=
      stageLambda_le_wordsPerParent hm
        (hHk_adm (s.1.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, s.1.2⟩))
    have h21 := lem_2_1_word_coupling_proved (H s) (N_req s) hH_pos hH_div
      (le_trans hN_le_Λ hΛ_le_H) (pos s)
    refine le_trans h21 ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hN_nn : (0 : ℝ) ≤ (N_req s : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Sum over all slots s : Idx ≤ tau m
  have htot_tv : (1 / 2 : ℝ) * ∑ s : Idx, ∑ w : Fin (N_req s) → Fin 8, |pSlot s w - qSlot s w| ≤
      tau m := by
    rw [Finset.mul_sum]
    calc ∑ s : Idx, (1 / 2 : ℝ) * ∑ w : Fin (N_req s) → Fin 8, |pSlot s w - qSlot s w|
        ≤ ∑ s : Idx, ((N_req s : ℝ) ^ 2) / (2 * (H s : ℝ)) :=
          Finset.sum_le_sum fun s _ => hslot_tv s
      _ = ∑ k : Fin m, ∑ pid : Fin (numParents d p m P0 (k.1 + 1)),
            ((N_req ⟨k, pid⟩ : ℝ) ^ 2) / (2 * (wordsPerParent d p m P0 (k.1 + 1) : ℝ)) :=
          Fintype.sum_sigma _
      _ ≤ ∑ k : Fin m, (stageLambda m : ℝ) ^ 2 / (2 * (wordsPerParent d p m P0 (k.1 + 1) : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ (by unfold wordsPerParent; positivity)
          have hsq : ∑ pid : Fin (numParents d p m P0 (k.1 + 1)), (N_req ⟨k, pid⟩ : ℝ) ^ 2 ≤
              (∑ pid : Fin (numParents d p m P0 (k.1 + 1)), (N_req ⟨k, pid⟩ : ℝ)) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_le_sum fun pid _ => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun pid => (N_req ⟨k, pid⟩ : ℝ))
                (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ pid))
              (Nat.cast_nonneg _)
          have hsum_le : ∑ pid : Fin (numParents d p m P0 (k.1 + 1)), (N_req ⟨k, pid⟩ : ℝ) ≤
              (stageLambda m : ℝ) := by
            rw [← Nat.cast_sum]; exact_mod_cast hsum_pid_le k
          have hsum_nn : 0 ≤ ∑ pid : Fin (numParents d p m P0 (k.1 + 1)), (N_req ⟨k, pid⟩ : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          exact le_trans hsq (pow_le_pow_left₀ hsum_nn hsum_le 2)
      _ ≤ ∑ _k : Fin m, tau m / (m : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk_adm := hHk_adm (k.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, k.2⟩)
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          rw [le_div_iff₀ hm_pos]
          have hEq : (stageLambda m : ℝ) ^ 2 / (2 * (wordsPerParent d p m P0 (k.1 + 1) : ℝ)) * (m : ℝ) =
              (m : ℝ) * (stageLambda m : ℝ) ^ 2 / (2 * (wordsPerParent d p m P0 (k.1 + 1) : ℝ)) := by ring
          linarith
      _ = tau m := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hm_ne : (m : ℝ) ≠ 0 := by positivity
          field_simp [hm_ne]
  -- Assemble final inequality
  have hA_le : finProb (fun ω : StageSampleSpace d p m P0 => T.TreeSurvives hm ω z) ≤
      ∑ out : Out, if G out then ∏ s : Idx, pSlot s (out s) else 0 := by
    rw [← finProb_equiv eActual]
    calc finProb (fun π => T.TreeSurvives hm (eActual π) z)
        ≤ finProb (fun π => G (projA π)) := finProb_mono hactual_imp
      _ = ∑ out : Out, if G out then finProb (fun π => projA π = out) else 0 :=
          finProb_comp_eq_sum projA G
      _ = ∑ out : Out, if G out then ∏ s : Idx, pSlot s (out s) else 0 := by
          refine Finset.sum_congr rfl fun out _ => ?_
          split_ifs <;> simp [hPA out]
  have hI_eq : finProb (fun ω' : (k : Fin m) → IndDepthSpace d p m P0 k =>
      ∃ w ∈ T.toTree.leaves, ∀ u : T.toTree.V, u ≠ T.toTree.root → T.toTree.IsAnc u w →
        T.skipV hm z u = false →
          ∃ hk : T.toTree.depth u - 1 < m,
            bitInd hm T z ⟨T.toTree.depth u - 1, hk⟩ (ω' ⟨T.toTree.depth u - 1, hk⟩) u = true) =
      ∑ out : Out, if G out then ∏ s : Idx, qSlot s (out s) else 0 := by
    rw [← finProb_equiv eInd]
    have hcongr : finProb (fun f => ∃ w ∈ T.toTree.leaves, ∀ u : T.toTree.V, u ≠ T.toTree.root →
        T.toTree.IsAnc u w → T.skipV hm z u = false →
          ∃ hk : T.toTree.depth u - 1 < m,
            bitInd hm T z ⟨T.toTree.depth u - 1, hk⟩ (eInd f ⟨T.toTree.depth u - 1, hk⟩) u = true) =
        finProb (fun f => G (projI f)) := by
      congr 1; ext f; exact hind_iff f
    rw [hcongr, finProb_comp_eq_sum projI G]
    refine Finset.sum_congr rfl fun out _ => ?_
    split_ifs <;> simp [hPI out]
  have hdiff := finProb_sub_le_tv (fun out : Out => ∏ s, pSlot s (out s))
    (fun out : Out => ∏ s, qSlot s (out s)) hPA_sum hPI_sum G
  have hprod := tv_prod_le_sum_fintype pSlot qSlot hp_nn hq_nn hp_sum hq_sum
  have hhalf : (1 / 2 : ℝ) * ∑ x : Out, |∏ s, pSlot s (x s) - ∏ s, qSlot s (x s)| ≤ tau m := by
    calc (1 / 2 : ℝ) * ∑ x : Out, |∏ s, pSlot s (x s) - ∏ s, qSlot s (x s)|
        ≤ (1 / 2 : ℝ) * ∑ s : Idx, ∑ w : Fin (N_req s) → Fin 8, |pSlot s w - qSlot s w| :=
          mul_le_mul_of_nonneg_left (by convert hprod using 1) (by norm_num)
      _ ≤ tau m := htot_tv
  calc finProb (fun ω : StageSampleSpace d p m P0 => T.TreeSurvives hm ω z)
      ≤ ∑ out : Out, if G out then ∏ s : Idx, pSlot s (out s) else 0 := hA_le
    _ ≤ (∑ out : Out, if G out then ∏ s : Idx, qSlot s (out s) else 0) +
          (1 / 2 : ℝ) * ∑ x : Out, |∏ s, pSlot s (x s) - ∏ s, qSlot s (x s)| := by
        have h1 := sub_le_iff_le_add'.mp hdiff
        convert h1 using 1
    _ ≤ (∑ out : Out, if G out then ∏ s : Idx, qSlot s (out s) else 0) + tau m :=
        add_le_add_right hhalf _
    _ = finProb (fun ω' : (k : Fin m) → IndDepthSpace d p m P0 k =>
          ∃ w ∈ T.toTree.leaves, ∀ u : T.toTree.V, u ≠ T.toTree.root → T.toTree.IsAnc u w →
            T.skipV hm z u = false →
              ∃ hk : T.toTree.depth u - 1 < m,
                bitInd hm T z ⟨T.toTree.depth u - 1, hk⟩ (ω' ⟨T.toTree.depth u - 1, hk⟩) u = true) +
        tau m := by rw [hI_eq]

/-- Expected value bound on `Z_tree` for a fixed candidate tree `T` via Lemmas 2.1 and 4.1. -/
private lemma finExpect_Z_tree_le {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    (p : ℝ) (hp : 1 < p) (m P0 deltaExp : ℕ) (hm : 1 ≤ m) (hP0 : 2 ≤ P0)
    (hskip_adm : 72 * (2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 1 *
      ∑ a ∈ Finset.range (m + 1), (2 : ℝ) ^ a ≤ 1)
    (hHk_adm : ∀ k ∈ Finset.Icc 1 m,
      (m : ℝ) * (stageLambda m : ℝ) ^ 2 / (2 * (wordsPerParent d p m P0 k : ℝ)) ≤ tau m)
    (T : ValidTree d p m P0 deltaExp) :
    finExpect (T.Z_tree hm) ≤
      128 * treeCapacity T.toTree.leaves T.toTree.commonDepth * (10 + 6 * p) + 9 * tau m := by
  let ν : Measure (Euc d) := (volume : Measure (Euc d)).restrict (box3 d)
  have hfin : volume (box3 d) < ⊤ := by rw [volume_box3]; exact ENNReal.ofReal_lt_top
  have hIsFin : IsFiniteMeasure ν := ⟨by simpa [ν] using hfin⟩
  -- Rewrite finExpect (Z_tree) as ∫ z ∂ν, finProb (TreeSurvives · z)
  have hind_int : ∀ ω : StageSampleSpace d p m P0,
      Integrable (fun z : Euc d => (T.survSet hm ω).indicator (fun _ => (1 : ℝ)) z) ν := fun ω =>
    (integrable_const (1 : ℝ)).indicator (measurableSet_survSet hp hm T ω)
  have hZ_eq_int : ∀ ω : StageSampleSpace d p m P0,
      T.Z_tree hm ω = ∫ z, (T.survSet hm ω).indicator (fun _ => (1 : ℝ)) z ∂ν := by
    intro ω
    rw [integral_indicator (measurableSet_survSet hp hm T ω), setIntegral_const, smul_eq_mul, mul_one]
    change (volume (T.survSet hm ω)).toReal = (ν (T.survSet hm ω)).toReal
    rw [Measure.restrict_apply (measurableSet_survSet hp hm T ω),
      Set.inter_eq_self_of_subset_left (fun _ h => h.1)]
  have hE_eq_int : finExpect (T.Z_tree hm) =
      ∫ z, finProb (fun ω : StageSampleSpace d p m P0 => T.TreeSurvives hm ω z) ∂ν := by
    unfold finExpect
    simp_rw [hZ_eq_int]
    rw [← integral_finsetSum Finset.univ (fun ω _ => hind_int ω), ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_box3 d) fun z hzB => ?_
    unfold finProb
    congr 1
    have hsum_eq : ∑ ω : StageSampleSpace d p m P0, (T.survSet hm ω).indicator (fun _ => (1 : ℝ)) z =
        ∑ ω : StageSampleSpace d p m P0, if T.TreeSurvives hm ω z then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hs : T.TreeSurvives hm ω z
      · have hzS : z ∈ T.survSet hm ω := ⟨hzB, hs⟩
        simp [Set.indicator_of_mem hzS, hs]
      · have hzS : z ∉ T.survSet hm ω := fun h => hs h.2
        simp [Set.indicator_of_notMem hzS, hs]
    rw [hsum_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Define actual and coupled survival probability functions
  let pAct : Euc d → ℝ := fun z =>
    finProb (fun ω : StageSampleSpace d p m P0 => T.TreeSurvives hm ω z)
  let pInd : Euc d → ℝ := fun z =>
    finProb (fun ω' : (k : Fin m) → IndDepthSpace d p m P0 k =>
      ∃ w ∈ T.toTree.leaves, ∀ u : T.toTree.V, u ≠ T.toTree.root → T.toTree.IsAnc u w →
        T.skipV hm z u = false →
          ∃ hk : T.toTree.depth u - 1 < m,
            bitInd hm T z ⟨T.toTree.depth u - 1, hk⟩ (ω' ⟨T.toTree.depth u - 1, hk⟩) u = true)
  have hpAct_int : Integrable pAct ν := by
    have hEq : ∀ᵐ z ∂ν, pAct z = (Fintype.card (StageSampleSpace d p m P0) : ℝ)⁻¹ *
        ∑ ω : StageSampleSpace d p m P0, (T.survSet hm ω).indicator (fun _ => (1 : ℝ)) z := by
      rw [ae_restrict_iff' (measurableSet_box3 d)]
      refine Filter.Eventually.of_forall fun z hzB => ?_
      unfold pAct finProb; congr 1
      have hsum_eq : ∑ ω : StageSampleSpace d p m P0, (T.survSet hm ω).indicator (fun _ => (1 : ℝ)) z =
          ∑ ω : StageSampleSpace d p m P0, if T.TreeSurvives hm ω z then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hs : T.TreeSurvives hm ω z
        · simp [Set.indicator_of_mem (show z ∈ T.survSet hm ω from ⟨hzB, hs⟩), hs]
        · simp [Set.indicator_of_notMem (show z ∉ T.survSet hm ω from fun h => hs h.2), hs]
      rw [hsum_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ((integrable_finsetSum Finset.univ (fun ω _ => hind_int ω)).const_mul _).congr
      (hEq.mono fun _ h => h.symm)
  have hpInd_meas : Measurable pInd := by
    have hrew : pInd = fun z => (Fintype.card ((k : Fin m) → IndDepthSpace d p m P0 k) : ℝ)⁻¹ *
        ∑ ω' : (k : Fin m) → IndDepthSpace d p m P0 k,
          if ∃ w ∈ T.toTree.leaves, ∀ u : T.toTree.V, u ≠ T.toTree.root → T.toTree.IsAnc u w →
            T.skipV hm z u = false →
              ∃ hk : T.toTree.depth u - 1 < m,
                bitInd hm T z ⟨T.toTree.depth u - 1, hk⟩ (ω' ⟨T.toTree.depth u - 1, hk⟩) u = true
          then (1 : ℝ) else 0 := by
      ext z; unfold pInd; rw [finProb_eq_card_filter]; congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hrew]
    refine (Finset.measurable_sum Finset.univ fun ω' _ => ?_).const_mul _
    refine Measurable.ite ?_ measurable_const measurable_const
    have hset : {z : Euc d | ∃ w ∈ T.toTree.leaves, ∀ u : T.toTree.V, u ≠ T.toTree.root →
          T.toTree.IsAnc u w → T.skipV hm z u = false →
            ∃ hk : T.toTree.depth u - 1 < m,
              bitInd hm T z ⟨T.toTree.depth u - 1, hk⟩ (ω' ⟨T.toTree.depth u - 1, hk⟩) u = true} =
        ⋃ w ∈ T.toTree.leaves, ⋂ u : T.toTree.V,
          if h : u ≠ T.toTree.root ∧ T.toTree.IsAnc u w then
            {z : Euc d | T.skipV hm z u ≠ false} ∪
              {z : Euc d | bitInd hm T z ⟨T.toTree.depth u - 1, by
                have := T.toTree_depth_le u; have := T.toTree.hdepth_parent u h.1; omega⟩
                (ω' ⟨T.toTree.depth u - 1, by
                  have := T.toTree_depth_le u; have := T.toTree.hdepth_parent u h.1; omega⟩) u = true}
          else Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
      refine exists_congr fun w => and_congr_right fun _ => forall_congr' fun u => ?_
      split_ifs with h
      · simp only [Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · intro hsurv
          by_cases hsf : T.skipV hm z u = false
          · right; obtain ⟨_, hb⟩ := hsurv h.1 h.2 hsf; exact hb
          · left; exact hsf
        · intro hor _ _ hsf
          rcases hor with hne | hb
          · exact absurd hsf hne
          · exact ⟨by have := T.toTree_depth_le u; have := T.toTree.hdepth_parent u h.1; omega, hb⟩
      · simp only [Set.mem_univ, iff_true]
        intro h1 h2; exact absurd ⟨h1, h2⟩ h
    rw [hset]
    refine MeasurableSet.biUnion (Finset.countable_toSet T.toTree.leaves) fun w _ =>
      MeasurableSet.iInter fun u => ?_
    split_ifs with h
    · exact (((measurable_skipV hp hm T u) (measurableSet_singleton false)).compl).union
        ((measurable_bitInd hm T _ _ u) (measurableSet_singleton true))
    · exact MeasurableSet.univ
  have hpInd_int : Integrable pInd ν := by
    refine Integrable.of_bound hpInd_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
    have hnn : 0 ≤ pInd z := by unfold pInd finProb; positivity
    have hle1 : pInd z ≤ 1 := by
      unfold pInd finProb
      have hcard_pos : (0 : ℝ) < (Fintype.card ((k : Fin m) → IndDepthSpace d p m P0 k) : ℝ) := by
        exact_mod_cast Fintype.card_pos
      rw [← div_eq_inv_mul, div_le_one hcard_pos]
      exact_mod_cast Finset.card_filter_le _ _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle1
  -- Apply Lemma 4.1 on ν
  have h41 := lem_4_1_tree_survival_proved ν T.toTree m T.toTree_depth_le
    (IndDepthSpace d p m P0) (T.skipV hm) (measurable_skipV hp hm T)
    (bitInd hm T) (measurable_bitInd hm T)
    (bitInd_fair hm T) (bitInd_comp hm T) (bitInd_pair hm T)
  -- Bound sup' over leaves by 10 + 6 p
  have hsup_le : Finset.sup' T.toTree.leaves T.toTree.hleaves_ne
      (fun w => ∫ z, (2 : ℝ) ^ (T.toTree.skipCount (T.skipV hm z) w) ∂ν) ≤ 10 + 6 * p := by
    refine Finset.sup'_le _ _ fun w hw => ?_
    -- Extract the fixed depth-1 ancestor v1 of w
    have hw_ne : w ≠ T.toTree.root := ((mem_toTree_leaves_iff T w).mp hw).1
    have hdw_pos : 1 ≤ T.toTree.depth w := by have := T.toTree.hdepth_parent w hw_ne; omega
    have hd1_depth : T.toTree.depth (T.depth1Anc w) = 1 := by
      have := toTree_depth_anc T w (T.toTree.depth w - 1) (Nat.sub_le _ _)
      unfold ValidTree.depth1Anc; omega
    cases hanc1 : T.depth1Anc w with
    | none => rw [hanc1] at hd1_depth; change 0 = 1 at hd1_depth; omega
    | some v1 =>
      let Ti := ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v1.1
      have hTi_L : Ti.L < 2 :=
        (ValidTree.repOf_bounds (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm (T.hV_sub v1.2)).2.1
      have hpw : ∀ z : Euc d,
          (2 : ℝ) ^ (T.toTree.skipCount (T.skipV hm z) w) ≤
            (2 : ℝ) ^ (enlargedSkip p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) Ti z) := by
        intro z
        obtain ⟨v1', hv1', hle⟩ := T.skipCount_le_enlargedSkip hm z hw
        rw [hanc1] at hv1'
        have hv1eq : v1' = v1 := Option.some.inj hv1'.symm
        subst hv1eq
        exact pow_le_pow_right₀ (by norm_num) hle
      have hint_l : Integrable (fun z => (2 : ℝ) ^ (T.toTree.skipCount (T.skipV hm z) w)) ν := by
        have hmeas : Measurable (fun z => T.toTree.skipCount (T.skipV hm z) w) := by
          unfold FiniteRootedTree.skipCount
          have hrew : (fun z => (Finset.univ.filter (fun u : T.toTree.V =>
              u ≠ T.toTree.root ∧ T.toTree.IsAnc u w ∧ T.skipV hm z u = true)).card) =
              fun z => ∑ u : T.toTree.V,
                if u ≠ T.toTree.root ∧ T.toTree.IsAnc u w ∧ T.skipV hm z u = true then (1 : ℕ) else 0 := by
            ext z; simp
          rw [hrew]
          refine Finset.measurable_sum Finset.univ fun u _ => ?_
          refine Measurable.ite ?_ measurable_const measurable_const
          by_cases h1 : u ≠ T.toTree.root ∧ T.toTree.IsAnc u w
          · have hEq : {z : Euc d | u ≠ T.toTree.root ∧ T.toTree.IsAnc u w ∧ T.skipV hm z u = true} =
                {z : Euc d | T.skipV hm z u = true} := by ext z; simp [h1]
            rw [hEq]; exact (measurable_skipV hp hm T u) (measurableSet_singleton true)
          · have hEq : {z : Euc d | u ≠ T.toTree.root ∧ T.toTree.IsAnc u w ∧ T.skipV hm z u = true} = ∅ := by
              ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨h_ne, h_anc, _⟩; exact h1 ⟨h_ne, h_anc⟩
            rw [hEq]; exact MeasurableSet.empty
        refine Integrable.of_bound ((measurable_const.pow hmeas).aestronglyMeasurable)
          ((2 : ℝ) ^ (Fintype.card T.toTree.V)) (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)
      have hint_r : Integrable (fun z => (2 : ℝ) ^ (enlargedSkip p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) Ti z)) ν := by
        refine Integrable.of_bound
          ((measurable_const.pow (measurable_enlargedSkip hp m P0 _ (by positivity) Ti)).aestronglyMeasurable)
          ((2 : ℝ) ^ m) (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine pow_le_pow_right₀ (by norm_num) ?_
        unfold enlargedSkip
        refine Finset.sup_le fun a ha => ?_
        have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1; dsimp only [id]; omega
      calc ∫ z, (2 : ℝ) ^ (T.toTree.skipCount (T.skipV hm z) w) ∂ν
          ≤ ∫ z, (2 : ℝ) ^ (enlargedSkip p m P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) Ti z) ∂ν :=
            integral_mono hint_l hint_r hpw
        _ ≤ 10 + 6 * p := integral_enlargedSkip_le hd p hp m P0 deltaExp hskip_adm Ti hTi_L
  -- Combine coupling + Lemma 4.1 + volume(box3 d) ≤ 9
  have hν_vol : (volume (box3 d)).toReal ≤ 9 := by
    rw [volume_box3, ENNReal.toReal_ofReal (by positivity)]
    rcases hd with rfl | rfl <;> norm_num
  have hcap_nn : 0 ≤ treeCapacity T.toTree.leaves T.toTree.commonDepth :=
    treeCapacity_nonneg T.toTree.hleaves_ne _
  calc finExpect (T.Z_tree hm)
      = ∫ z, pAct z ∂ν := hE_eq_int
    _ ≤ ∫ z, (pInd z + tau m) ∂ν :=
        integral_mono hpAct_int (hpInd_int.add (integrable_const _))
          (fun z => coupling_survival_le hd p m P0 deltaExp hm hP0 hHk_adm T z)
    _ = (∫ z, pInd z ∂ν) + (volume (box3 d)).toReal * tau m := by
        rw [integral_add hpInd_int (integrable_const _)]
        congr 1; simp [ν, Measure.real]
    _ ≤ 128 * treeCapacity T.toTree.leaves T.toTree.commonDepth *
          Finset.sup' T.toTree.leaves T.toTree.hleaves_ne
            (fun w => ∫ z, (2 : ℝ) ^ (T.toTree.skipCount (T.skipV hm z) w) ∂ν) +
        (volume (box3 d)).toReal * tau m := by linarith [h41]
    _ ≤ 128 * treeCapacity T.toTree.leaves T.toTree.commonDepth * (10 + 6 * p) + 9 * tau m := by
        have hτ_nn : 0 ≤ tau m := by unfold tau; positivity
        nlinarith

/-! ### Section 6: Bounded Differences and Concentration via Lemma 3.3 -/

private lemma gridCoord_div_pow_eq (p : ℝ) (m P0 k1 : ℕ) (hk1 : 1 ≤ k1)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    gridCoord (rhoExp p m P0 (k1 - 1)) x =
      gridCoord (rhoExp p m P0 k1) x / 2 ^ subdivExp p m P0 k1 := by
  set ep := rhoExp p m P0 (k1 - 1)
  set ek := rhoExp p m P0 k1
  set s := subdivExp p m P0 k1
  have hmono : ep ≤ ek := rhoExp_mono p m P0 (by omega)
  have hpow_eq : (2 : ℝ) ^ ek = (2 : ℝ) ^ ep * ((2 ^ s : ℕ) : ℝ) := by
    have hs_add : ep + s = ek := Nat.add_sub_of_le hmono
    push_cast; rw [← pow_add, hs_add]
  have hfl : ∀ e : ℕ, gridCoord e x = Int.toNat ⌊x * (2 : ℝ) ^ e⌋ := fun e => by
    unfold gridCoord
    have hlt : ⌊x * (2 : ℝ) ^ e⌋ < (2 ^ e : ℕ) := by
      rw [Int.floor_lt]; push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ e by positivity]
    have hnn : 0 ≤ ⌊x * (2 : ℝ) ^ e⌋ := Int.floor_nonneg.mpr (by positivity)
    omega
  rw [hfl ep, hfl ek]
  have hdiv_real : x * (2 : ℝ) ^ ep = (x * (2 : ℝ) ^ ek) / ((2 ^ s : ℕ) : ℝ) := by
    rw [hpow_eq, mul_div_assoc]; field_simp
  rw [hdiv_real, floor_div_nat_eq' (by positivity : 0 < 2 ^ s)]
  have hnn : 0 ≤ ⌊x * (2 : ℝ) ^ ek⌋ := Int.floor_nonneg.mpr (by positivity)
  have hcast : ⌊x * (2 : ℝ) ^ ek⌋ = (⌊x * (2 : ℝ) ^ ek⌋.toNat : ℤ) :=
    (Int.toNat_of_nonneg hnn).symm
  conv_lhs => rw [hcast]
  rw [← Int.natCast_ediv, Int.toNat_natCast]

private lemma mem_Icc_of_gridCoord_eq (p : ℝ) (m P0 k1 : ℕ)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {q : ℕ}
    (hq : gridCoord (rhoExp p m P0 k1) x = q) :
    x ∈ Set.Icc ((q : ℝ) * meshRho p m P0 k1) (((q : ℝ) + 1) * meshRho p m P0 k1) := by
  set ek := rhoExp p m P0 k1
  have hfl : gridCoord ek x = Int.toNat ⌊x * (2 : ℝ) ^ ek⌋ := by
    unfold gridCoord
    have hlt : ⌊x * (2 : ℝ) ^ ek⌋ < (2 ^ ek : ℕ) := by
      rw [Int.floor_lt]; push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ ek by positivity]
    have hnn : 0 ≤ ⌊x * (2 : ℝ) ^ ek⌋ := Int.floor_nonneg.mpr (by positivity)
    omega
  rw [hfl] at hq
  have hnn : 0 ≤ ⌊x * (2 : ℝ) ^ ek⌋ := Int.floor_nonneg.mpr (by positivity)
  have hfl_eq : (⌊x * (2 : ℝ) ^ ek⌋ : ℝ) = (q : ℝ) := by
    have : ⌊x * (2 : ℝ) ^ ek⌋ = (q : ℤ) := by omega
    exact_mod_cast this
  have hlo : (q : ℝ) ≤ x * (2 : ℝ) ^ ek := by rw [← hfl_eq]; exact Int.floor_le _
  have hhi : x * (2 : ℝ) ^ ek < (q : ℝ) + 1 := by rw [← hfl_eq]; exact Int.lt_floor_add_one _
  have hρ : meshRho p m P0 k1 = ((2 : ℝ) ^ ek)⁻¹ := by unfold meshRho; rw [zpow_neg, zpow_natCast]
  rw [hρ, ← div_eq_mul_inv, ← div_eq_mul_inv]
  exact ⟨(div_le_iff₀ (by positivity)).mpr hlo, (le_div_iff₀ (by positivity)).mpr hhi.le⟩

private lemma volume_word_cell_le {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    (p : ℝ) (m P0 k1 : ℕ) (hk1 : 1 ≤ k1) (hP0 : 2 ≤ P0)
    (pid : Fin (numParents d p m P0 k1)) (w : Fin (wordsPerParent d p m P0 k1)) :
    volume {u ∈ unitCube d |
      parentIdx d p m P0 k1 u = pid ∧ (localWordAndPos d p m P0 k1 u).1 = w} ≤
      ENNReal.ofReal (4 * (meshRho p m P0 k1) ^ d) := by
  set ep := rhoExp p m P0 (k1 - 1)
  set ek := rhoExp p m P0 k1
  set s := subdivExp p m P0 k1
  set ρ := meshRho p m P0 k1
  have hs14 : 14 ≤ s := subdivExp_ge_fourteen hP0 hk1
  have hρ_pos : 0 < ρ := meshRho_pos p m P0 k1
  rcases hd with rfl | rfl
  · -- d = 1
    let box (r : ℕ) : Set (Euc 1) :=
      Set.pi Set.univ (fun _ : Fin 1 =>
        Set.Icc (((pid.1 * 2 ^ s + 4 * w.1 + r : ℕ) : ℝ) * ρ)
                ((((pid.1 * 2 ^ s + 4 * w.1 + r : ℕ) : ℝ) + 1) * ρ))
    have hsub : {u ∈ unitCube 1 |
        parentIdx 1 p m P0 k1 u = pid ∧ (localWordAndPos 1 p m P0 k1 u).1 = w} ⊆
        ⋃ r ∈ Finset.range 4, box r := by
      intro u ⟨huQ, hpid, hw⟩
      have hu0 := huQ 0 (Set.mem_univ 0)
      have hdiv := gridCoord_div_pow_eq p m P0 k1 hk1 hu0.1 hu0.2
      have hpid_val : gridCoord ep (u 0) = pid.1 := by
        have := congrArg Fin.val hpid
        unfold parentIdx at this; simpa using this
      have hc0_lt : gridCoord ek (u 0) % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
      have hw_lt : (gridCoord ek (u 0) % 2 ^ s) / 4 < wordsPerParent 1 p m P0 k1 := by
        unfold wordsPerParent; simp only [one_mul]
        change (gridCoord ek (u 0) % 2 ^ s) / 4 < 2 ^ (s - 2)
        have h2s : 2 ^ s = 2 ^ (s - 2) * 4 := by
          have : s = (s - 2) + 2 := by omega
          conv_lhs => rw [this, pow_add]; norm_num
        rw [h2s] at hc0_lt; omega
      have hw_val : (gridCoord ek (u 0) % 2 ^ s) / 4 = w.1 := by
        have := congrArg Fin.val hw
        unfold localWordAndPos at this; simp only [↓reduceIte] at this
        rwa [Nat.mod_eq_of_lt hw_lt] at this
      let r := (gridCoord ek (u 0) % 2 ^ s) % 4
      have hr4 : r < 4 := Nat.mod_lt _ (by decide)
      have hq : gridCoord ek (u 0) = pid.1 * 2 ^ s + 4 * w.1 + r := by
        have h1 : gridCoord ek (u 0) = (gridCoord ek (u 0) / 2 ^ s) * 2 ^ s + gridCoord ek (u 0) % 2 ^ s := by
          have := Nat.div_add_mod (gridCoord ek (u 0)) (2 ^ s); linarith
        have h2 : gridCoord ek (u 0) % 2 ^ s = 4 * ((gridCoord ek (u 0) % 2 ^ s) / 4) + r :=
          (Nat.div_add_mod _ 4).symm
        rw [← hdiv, hpid_val] at h1
        rw [hw_val] at h2
        omega
      refine Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr hr4, ?_⟩
      intro i _; fin_cases i
      exact mem_Icc_of_gridCoord_eq p m P0 k1 hu0.1 hu0.2 hq
    calc volume {u ∈ unitCube 1 |
            parentIdx 1 p m P0 k1 u = pid ∧ (localWordAndPos 1 p m P0 k1 u).1 = w}
        ≤ volume (⋃ r ∈ Finset.range 4, box r) := measure_mono hsub
      _ ≤ ∑ r ∈ Finset.range 4, volume (box r) := measure_biUnion_finset_le _ _
      _ = ∑ _r ∈ Finset.range 4, ENNReal.ofReal ρ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [box]
          change (Measure.pi (fun _ : Fin 1 => (volume : Measure ℝ))) _ = _
          rw [Measure.pi_pi]
          simp [Real.volume_Icc]
          congr 1; ring
      _ = ENNReal.ofReal (4 * ρ ^ 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_one,
            ENNReal.ofReal_mul (by norm_num)]
          simp
  · -- d = 2
    let M := 2 ^ ep
    let half := 2 ^ (s - 1)
    let p0 := pid.1 / M
    let p1 := pid.1 % M
    let w0 := w.1 / half
    let w1 := w.1 % half
    let box (r : ℕ × ℕ) : Set (Euc 2) :=
      Set.pi Set.univ (fun i : Fin 2 =>
        if i = 0 then
          Set.Icc (((p0 * 2 ^ s + 2 * w0 + r.1 : ℕ) : ℝ) * ρ)
                  ((((p0 * 2 ^ s + 2 * w0 + r.1 : ℕ) : ℝ) + 1) * ρ)
        else
          Set.Icc (((p1 * 2 ^ s + 2 * w1 + r.2 : ℕ) : ℝ) * ρ)
                  ((((p1 * 2 ^ s + 2 * w1 + r.2 : ℕ) : ℝ) + 1) * ρ))
    have hsub : {u ∈ unitCube 2 |
        parentIdx 2 p m P0 k1 u = pid ∧ (localWordAndPos 2 p m P0 k1 u).1 = w} ⊆
        ⋃ r ∈ (Finset.range 2 ×ˢ Finset.range 2), box r := by
      intro u ⟨huQ, hpid, hw⟩
      have hu0 := huQ 0 (Set.mem_univ 0)
      have hu1 := huQ 1 (Set.mem_univ 1)
      have hdiv0 := gridCoord_div_pow_eq p m P0 k1 hk1 hu0.1 hu0.2
      have hdiv1 := gridCoord_div_pow_eq p m P0 k1 hk1 hu1.1 hu1.2
      have hi0_lt : gridCoord ep (u 0) < M := by
        unfold gridCoord M
        exact lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (by positivity) one_pos)
      have hi1_lt : gridCoord ep (u 1) < M := by
        unfold gridCoord M
        exact lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (by positivity) one_pos)
      have hpid_lt : gridCoord ep (u 0) * M + gridCoord ep (u 1) < numParents 2 p m P0 k1 := by
        unfold numParents; change _ < M ^ 2; rw [sq]; nlinarith
      have hpid_eq : gridCoord ep (u 0) * M + gridCoord ep (u 1) = pid.1 := by
        have := congrArg Fin.val hpid
        unfold parentIdx at this
        simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte, show (1 : ℕ) < 2 by decide] at this
        change (gridCoord ep (u 0) * M + gridCoord ep (u 1)) % numParents 2 p m P0 k1 = pid.1 at this
        rwa [Nat.mod_eq_of_lt hpid_lt] at this
      have hp0_eq : gridCoord ep (u 0) = p0 := by
        dsimp only [p0]
        rw [← hpid_eq, mul_comm (gridCoord ep (u 0)) M, Nat.mul_add_div (by positivity : 0 < M),
          Nat.div_eq_of_lt hi1_lt, add_zero]
      have hp1_eq : gridCoord ep (u 1) = p1 := by
        dsimp only [p1]
        rw [← hpid_eq, mul_comm (gridCoord ep (u 0)) M, Nat.mul_add_mod, Nat.mod_eq_of_lt hi1_lt]
      set c0 := gridCoord ek (u 0) % 2 ^ s
      set c1 := gridCoord ek (u 1) % 2 ^ s
      have hc0_lt : c0 < 2 ^ s := Nat.mod_lt _ (by positivity)
      have hc1_lt : c1 < 2 ^ s := Nat.mod_lt _ (by positivity)
      have h2s : 2 ^ s = 2 * half := by
        dsimp only [half]; conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ s by omega), pow_succ']
      have hw0_lt : c0 / 2 < half := by rw [h2s] at hc0_lt; omega
      have hw1_lt : c1 / 2 < half := by rw [h2s] at hc1_lt; omega
      have hH_eq : wordsPerParent 2 p m P0 k1 = half * half := by
        unfold wordsPerParent; dsimp only [half]
        rw [← pow_add]; congr 1; omega
      have hw_lt : (c0 / 2) * half + (c1 / 2) < wordsPerParent 2 p m P0 k1 := by
        rw [hH_eq]; nlinarith
      have hw_eq : (c0 / 2) * half + (c1 / 2) = w.1 := by
        have := congrArg Fin.val hw
        unfold localWordAndPos at this
        simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, show (1 : ℕ) < 2 by decide, ↓reduceDIte] at this
        change ((c0 / 2) * half + (c1 / 2)) % wordsPerParent 2 p m P0 k1 = w.1 at this
        rwa [Nat.mod_eq_of_lt hw_lt] at this
      have hw0_eq : c0 / 2 = w0 := by
        dsimp only [w0]
        rw [← hw_eq, mul_comm (c0 / 2) half, Nat.mul_add_div (by positivity : 0 < half),
          Nat.div_eq_of_lt hw1_lt, add_zero]
      have hw1_eq : c1 / 2 = w1 := by
        dsimp only [w1]
        rw [← hw_eq, mul_comm (c0 / 2) half, Nat.mul_add_mod, Nat.mod_eq_of_lt hw1_lt]
      let r0 := c0 % 2
      let r1 := c1 % 2
      have hq0 : gridCoord ek (u 0) = p0 * 2 ^ s + 2 * w0 + r0 := by
        have h1 : gridCoord ek (u 0) = (gridCoord ek (u 0) / 2 ^ s) * 2 ^ s + c0 := by
          have := Nat.div_add_mod (gridCoord ek (u 0)) (2 ^ s)
          rw [mul_comm] at this; exact this.symm
        have h2 : c0 = 2 * (c0 / 2) + r0 := (Nat.div_add_mod c0 2).symm
        change gridCoord ep (u 0) = gridCoord ek (u 0) / 2 ^ s at hdiv0
        rw [← hdiv0, hp0_eq] at h1; rw [hw0_eq] at h2; omega
      have hq1 : gridCoord ek (u 1) = p1 * 2 ^ s + 2 * w1 + r1 := by
        have h1 : gridCoord ek (u 1) = (gridCoord ek (u 1) / 2 ^ s) * 2 ^ s + c1 := by
          have := Nat.div_add_mod (gridCoord ek (u 1)) (2 ^ s)
          rw [mul_comm] at this; exact this.symm
        have h2 : c1 = 2 * (c1 / 2) + r1 := (Nat.div_add_mod c1 2).symm
        change gridCoord ep (u 1) = gridCoord ek (u 1) / 2 ^ s at hdiv1
        rw [← hdiv1, hp1_eq] at h1; rw [hw1_eq] at h2; omega
      refine Set.mem_iUnion₂.mpr ⟨(r0, r1), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
         Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩, ?_⟩
      intro i _; fin_cases i
      · exact mem_Icc_of_gridCoord_eq p m P0 k1 hu0.1 hu0.2 hq0
      · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
        exact mem_Icc_of_gridCoord_eq p m P0 k1 hu1.1 hu1.2 hq1
    calc volume {u ∈ unitCube 2 |
            parentIdx 2 p m P0 k1 u = pid ∧ (localWordAndPos 2 p m P0 k1 u).1 = w}
        ≤ volume (⋃ r ∈ (Finset.range 2 ×ˢ Finset.range 2), box r) := measure_mono hsub
      _ ≤ ∑ r ∈ (Finset.range 2 ×ˢ Finset.range 2), volume (box r) := measure_biUnion_finset_le _ _
      _ = ∑ _r ∈ (Finset.range 2 ×ˢ Finset.range 2), ENNReal.ofReal (ρ ^ 2) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [box]
          change (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))) _ = _
          rw [Measure.pi_pi, Fin.prod_univ_two]
          simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Real.volume_Icc]
          rw [← ENNReal.ofReal_mul (by linarith)]
          congr 1; ring
      _ = ENNReal.ofReal (4 * ρ ^ 2) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (by norm_num)]
          norm_num

private lemma abs_toReal_volume_sub_le {d : ℕ} {A B : Set (Euc d)}
    (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤) :
    |(volume A).toReal - (volume B).toReal| ≤ (volume ((A \ B) ∪ (B \ A))).toReal := by
  have hAB : (volume A).toReal - (volume B).toReal ≤ (volume ((A \ B) ∪ (B \ A))).toReal := by
    have h1 : volume A ≤ volume B + volume ((A \ B) ∪ (B \ A)) := by
      calc volume A ≤ volume (B ∪ ((A \ B) ∪ (B \ A))) :=
            measure_mono fun x hx => by by_cases h : x ∈ B; exact Or.inl h; exact Or.inr (Or.inl ⟨hx, h⟩)
        _ ≤ volume B + volume ((A \ B) ∪ (B \ A)) := measure_union_le _ _
    have hfin : volume ((A \ B) ∪ (B \ A)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA, hB⟩)
        (le_trans (measure_union_le _ _) (add_le_add (measure_mono Set.sdiff_subset) (measure_mono Set.sdiff_subset)))
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB, hfin⟩) h1
    rw [ENNReal.toReal_add hB hfin] at h2; linarith
  have hBA : (volume B).toReal - (volume A).toReal ≤ (volume ((A \ B) ∪ (B \ A))).toReal := by
    have h1 : volume B ≤ volume A + volume ((A \ B) ∪ (B \ A)) := by
      calc volume B ≤ volume (A ∪ ((A \ B) ∪ (B \ A))) :=
            measure_mono fun x hx => by by_cases h : x ∈ A; exact Or.inl h; exact Or.inr (Or.inr ⟨hx, h⟩)
        _ ≤ volume A + volume ((A \ B) ∪ (B \ A)) := measure_union_le _ _
    have hfin : volume ((A \ B) ∪ (B \ A)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA, hB⟩)
        (le_trans (measure_union_le _ _) (add_le_add (measure_mono Set.sdiff_subset) (measure_mono Set.sdiff_subset)))
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA, hfin⟩) h1
    rw [ENNReal.toReal_add hA hfin] at h2; linarith
  exact abs_le.mpr ⟨by linarith, hAB⟩

/-- Concentration bound for `Z_tree` of a fixed candidate tree `T` via Lemma 3.3. -/
private lemma conc_Z_tree {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    (p : ℝ) (m P0 deltaExp : ℕ) (hm : 1 ≤ m) (hP0 : 2 ≤ P0)
    (T : ValidTree d p m P0 deltaExp) :
    finProb (fun ω : StageSampleSpace d p m P0 => tau m ≤ |T.Z_tree hm ω - finExpect (T.Z_tree hm)|) ≤
      2 * Real.exp (-(tau m) ^ 2 /
        (128 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d)) := by
  let Idx := SlotIdx d p m P0
  let M := Fintype.card Idx
  let eIdx : Fin M ≃ Idx := (Fintype.equivFin Idx).symm
  let N : Fin M → ℕ := fun j => wordsPerParent d p m P0 ((eIdx j).1.1 + 1)
  let b : Fin M → ℝ := fun j =>
    32 * (stageLambda m : ℝ) * (meshRho p m P0 ((eIdx j).1.1 + 1)) ^ d
  have hb_nn : ∀ j, 0 ≤ b j := fun j => by
    unfold b; have := meshRho_pos p m P0 ((eIdx j).1.1 + 1); positivity
  let eFlat : ((j : Fin M) → Equiv.Perm (Fin (N j))) ≃
      ((s : Idx) → Equiv.Perm (Fin (wordsPerParent d p m P0 (s.1.1 + 1)))) :=
    (Equiv.piCongrLeft' (fun s : Idx => Equiv.Perm (Fin (wordsPerParent d p m P0 (s.1.1 + 1)))) eIdx.symm).symm
  let eCurry : ((s : Idx) → Equiv.Perm (Fin (wordsPerParent d p m P0 (s.1.1 + 1)))) ≃
      StageSampleSpace d p m P0 :=
    { toFun := fun f k pid => f ⟨k, pid⟩
      invFun := fun ω s => ω s.1 s.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eActual : ((j : Fin M) → Equiv.Perm (Fin (N j))) ≃ StageSampleSpace d p m P0 :=
    eFlat.trans eCurry
  have hω_eval : ∀ (π₁ : (i : Fin M) → Equiv.Perm (Fin (N i))) (i : Fin M),
      eActual π₁ (eIdx i).1 (eIdx i).2 = π₁ i := fun π₁ i => by
    exact congrFun (eActual.left_inv π₁) i
  let Z : ((j : Fin M) → Equiv.Perm (Fin (N j))) → ℝ := fun π => T.Z_tree hm (eActual π)
  -- Bounded differences under any single transposition at slot j = ⟨k, pid⟩
  have hdiff : ∀ (π : (j : Fin M) → Equiv.Perm (Fin (N j))) (j : Fin M) (x y : Fin (N j)),
      |Z (Function.update π j (π j * Equiv.swap x y)) - Z π| ≤ b j := by
    intro π j x y
    set ω := eActual π
    set ω' := eActual (Function.update π j (π j * Equiv.swap x y))
    have hω_ne : ∀ (s : Idx), s ≠ eIdx j → ω' s.1 s.2 = ω s.1 s.2 := by
      intro s hs
      have hi : eIdx.symm s ≠ j := fun h => hs (by rw [← h, eIdx.apply_symm_apply])
      have he := eIdx.apply_symm_apply s
      generalize eIdx.symm s = i at he hi
      subst he
      dsimp only [ω', ω]
      rw [hω_eval _ i, hω_eval _ i, Function.update_of_ne hi]
    have hω_self_eq : ∀ (w : Fin (N j)), w ≠ x → w ≠ y →
        ω' (eIdx j).1 (eIdx j).2 w = ω (eIdx j).1 (eIdx j).2 w := by
      intro w hwx hwy
      dsimp only [ω', ω]
      rw [hω_eval _ j, hω_eval _ j, Function.update_self, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hwx hwy]
    set k1 := (eIdx j).1.1 + 1
    let Changed : Set (Euc d) :=
      {u ∈ unitCube d | parentIdx d p m P0 k1 u = (eIdx j).2 ∧ (localWordAndPos d p m P0 k1 u).1 = x} ∪
      {u ∈ unitCube d | parentIdx d p m P0 k1 u = (eIdx j).2 ∧ (localWordAndPos d p m P0 k1 u).1 = y}
    have hbit_self : ∀ (u : Euc d), u ∈ unitCube d → u ∉ Changed →
        ∀ (kv : Fin m), (⟨kv, parentIdx d p m P0 (kv.1 + 1) u⟩ : Idx) = eIdx j →
        bitAt d p m P0 ω' kv u = bitAt d p m P0 ω kv u := by
      intro u huQ huNot kv hslot
      have hkv : kv = (eIdx j).1 := congrArg Sigma.fst hslot
      subst hkv
      have hpid : parentIdx d p m P0 ((eIdx j).1.1 + 1) u = (eIdx j).2 :=
        eq_of_heq (Sigma.mk.inj hslot).2
      have hne_x : (localWordAndPos d p m P0 ((eIdx j).1.1 + 1) u).1 ≠ x := fun h =>
        huNot (Or.inl ⟨huQ, hpid, h⟩)
      have hne_y : (localWordAndPos d p m P0 ((eIdx j).1.1 + 1) u).1 ≠ y := fun h =>
        huNot (Or.inr ⟨huQ, hpid, h⟩)
      have hval : ω' (eIdx j).1 (parentIdx d p m P0 ((eIdx j).1.1 + 1) u)
            (localWordAndPos d p m P0 ((eIdx j).1.1 + 1) u).1 =
          ω (eIdx j).1 (parentIdx d p m P0 ((eIdx j).1.1 + 1) u)
            (localWordAndPos d p m P0 ((eIdx j).1.1 + 1) u).1 := by
        rw [hpid]
        exact hω_self_eq _ hne_x hne_y
      unfold bitAt
      simp only [hval]
    -- If z lies outside ⋃ v ∈ T.V, repOf(v) '' Changed, then bitAt agrees for all v ∈ T.V
    have hbit_eq_off : ∀ z : Euc d,
        (∀ v ∈ T.V, z ∉ (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v).apply '' Changed) →
        (T.TreeSurvives hm ω' z ↔ T.TreeSurvives hm ω z) := by
      intro z hoff
      have hbit_v : ∀ (v : {v // v ∈ T.V}),
          let Tv := ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v.1
          let hk : v.1.1 - 1 < m := by
            have := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).1
            have := (mem_labelAlpha_iff.mp (T.hV_sub v.2)).2.1; omega
          Tv.inv z ∈ unitCube d →
          bitAt d p m P0 ω' ⟨v.1.1 - 1, hk⟩ (Tv.inv z) =
            bitAt d p m P0 ω ⟨v.1.1 - 1, hk⟩ (Tv.inv z) := by
        intro v Tv hk hQ
        set kv : Fin m := ⟨v.1.1 - 1, hk⟩
        by_cases hslot : (⟨kv, parentIdx d p m P0 (kv.1 + 1) (Tv.inv z)⟩ : Idx) = eIdx j
        · have huNot : Tv.inv z ∉ Changed := by
            intro hmem
            apply hoff v.1 v.2 ⟨Tv.inv z, hmem, ?_⟩
            ext i; unfold Homothety.apply Homothety.inv
            have hL0 : Tv.L ≠ 0 := Tv.hL.ne'; field_simp [hL0]; ring
          exact hbit_self (Tv.inv z) hQ huNot kv hslot
        · have hslot_eq := hω_ne ⟨kv, parentIdx d p m P0 (kv.1 + 1) (Tv.inv z)⟩ hslot
          dsimp only at hslot_eq
          unfold bitAt
          simp only [hslot_eq]
      unfold ValidTree.TreeSurvives
      refine exists_congr fun w => and_congr_right fun _ => forall_congr' fun u =>
        imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
      cases u with
      | none => exact Iff.rfl
      | some v =>
        refine and_congr_right fun hQ => ?_
        rw [hbit_v v hQ]
    -- Symmetric difference of survSet is covered by ⋃ v ∈ T.V, repOf(v) '' Changed
    have hsymm_sub : (T.survSet hm ω' \ T.survSet hm ω) ∪ (T.survSet hm ω \ T.survSet hm ω') ⊆
        ⋃ v ∈ T.V, (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v).apply '' Changed := by
      intro z hz
      by_contra hnot
      have hoff : ∀ v ∈ T.V, z ∉ (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v).apply '' Changed :=
        fun v hv hz' => hnot (Set.mem_iUnion₂.mpr ⟨v, hv, hz'⟩)
      have hiff := hbit_eq_off z hoff
      rcases hz with ⟨⟨hzB, h1⟩, h2⟩ | ⟨⟨hzB, h1⟩, h2⟩
      · exact h2 ⟨hzB, hiff.mp h1⟩
      · exact h2 ⟨hzB, hiff.mpr h1⟩
    have hCh_vol : volume Changed ≤ ENNReal.ofReal (8 * (meshRho p m P0 k1) ^ d) := by
      calc volume Changed
          ≤ volume {u ∈ unitCube d | parentIdx d p m P0 k1 u = (eIdx j).2 ∧ (localWordAndPos d p m P0 k1 u).1 = x} +
            volume {u ∈ unitCube d | parentIdx d p m P0 k1 u = (eIdx j).2 ∧ (localWordAndPos d p m P0 k1 u).1 = y} :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (4 * (meshRho p m P0 k1) ^ d) + ENNReal.ofReal (4 * (meshRho p m P0 k1) ^ d) :=
            add_le_add (volume_word_cell_le hd p m P0 k1 (by omega) hP0 (eIdx j).2 x)
              (volume_word_cell_le hd p m P0 k1 (by omega) hP0 (eIdx j).2 y)
        _ = ENNReal.ofReal (8 * (meshRho p m P0 k1) ^ d) := by
            have hnn : 0 ≤ 4 * (meshRho p m P0 k1) ^ d := by have := meshRho_pos p m P0 k1; positivity
            rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring
    have htot_vol : volume ((T.survSet hm ω' \ T.survSet hm ω) ∪ (T.survSet hm ω \ T.survSet hm ω')) ≤
        ENNReal.ofReal (b j) := by
      calc volume ((T.survSet hm ω' \ T.survSet hm ω) ∪ (T.survSet hm ω \ T.survSet hm ω'))
          ≤ ∑ v ∈ T.V, volume ((ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v).apply '' Changed) :=
            le_trans (measure_mono hsymm_sub) (measure_biUnion_finset_le _ _)
        _ ≤ ∑ _v ∈ T.V, ENNReal.ofReal (32 * (meshRho p m P0 k1) ^ d) := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [volume_homothety_image]
            have hTvL : (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v).L < 2 :=
              (ValidTree.repOf_bounds hm (T.hV_sub hv)).2.1
            have hTvL_pos : 0 < (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v).L :=
              (ValidTree.repOf hm v).hL
            have hLd : (ValidTree.repOf (p := p) (m := m) (P0 := P0) (deltaExp := deltaExp) hm v).L ^ d ≤ 4 := by
              rcases hd with rfl | rfl <;> nlinarith
            calc ENNReal.ofReal ((ValidTree.repOf hm v).L ^ d) * volume Changed
                ≤ ENNReal.ofReal 4 * ENNReal.ofReal (8 * (meshRho p m P0 k1) ^ d) :=
                  mul_le_mul' (ENNReal.ofReal_le_ofReal hLd) hCh_vol
              _ = ENNReal.ofReal (32 * (meshRho p m P0 k1) ^ d) := by
                  rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
        _ = ENNReal.ofReal ((T.V.card : ℝ) * (32 * (meshRho p m P0 k1) ^ d)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (b j) := by
            apply ENNReal.ofReal_le_ofReal
            have hVc : (T.V.card : ℝ) ≤ (stageLambda m : ℝ) := by exact_mod_cast T.hV_card
            have hρ_nn : 0 ≤ (meshRho p m P0 k1) ^ d := by have := meshRho_pos p m P0 k1; positivity
            dsimp only [b]; nlinarith
    have hfinA : volume (T.survSet hm ω') ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [volume_box3]; exact ENNReal.ofReal_ne_top)
        (measure_mono (fun _ h => h.1))
    have hfinB : volume (T.survSet hm ω) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [volume_box3]; exact ENNReal.ofReal_ne_top)
        (measure_mono (fun _ h => h.1))
    calc |Z (Function.update π j (π j * Equiv.swap x y)) - Z π|
        ≤ (volume ((T.survSet hm ω' \ T.survSet hm ω) ∪ (T.survSet hm ω \ T.survSet hm ω'))).toReal :=
          abs_toReal_volume_sub_le hfinA hfinB
      _ ≤ (ENNReal.ofReal (b j)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_vol
      _ = b j := ENNReal.toReal_ofReal (hb_nn j)
  -- Compute variance budget Σ = ∑ j, N j * (b j)^2
  have hSigma_eq : ∑ j : Fin M, (N j : ℝ) * (b j) ^ 2 =
      ∑ k : Fin m, 256 * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 (k.1 + 1)) ^ d := by
    have h1 : ∑ j : Fin M, (N j : ℝ) * (b j) ^ 2 =
        ∑ x : Idx, (wordsPerParent d p m P0 (x.1.1 + 1) : ℝ) *
          (32 * (stageLambda m : ℝ) * (meshRho p m P0 (x.1.1 + 1)) ^ d) ^ 2 :=
      Fintype.sum_equiv eIdx _ _ (fun _ => rfl)
    rw [h1, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hprod_quarter :
        (numParents d p m P0 (k.1 + 1) : ℝ) * (wordsPerParent d p m P0 (k.1 + 1) : ℝ) *
          (meshRho p m P0 (k.1 + 1)) ^ d = 1 / 4 := by
      set ek := rhoExp p m P0 (k.1 + 1)
      set ep := rhoExp p m P0 k.1
      set s := subdivExp p m P0 (k.1 + 1)
      have hmono : ep ≤ ek := rhoExp_mono p m P0 (by omega)
      have hs_eq : ek = ep + s := by
        dsimp only [s, subdivExp]; simp only [Nat.add_sub_cancel]; omega
      have hd1 : 1 ≤ d := by rcases hd with rfl | rfl <;> omega
      have hs14 : 14 ≤ s := subdivExp_ge_fourteen hP0 (by omega)
      have hds2 : 2 ≤ d * s := by nlinarith
      unfold numParents wordsPerParent meshRho
      simp only [Nat.add_sub_cancel]
      have h1' : (((2 ^ ep) ^ d : ℕ) : ℝ) = (2 : ℝ) ^ ((d * ep : ℕ) : ℤ) := by
        rw [zpow_natCast, ← pow_mul, mul_comm]; push_cast; rfl
      have h2' : ((2 ^ (d * s - 2) : ℕ) : ℝ) = (2 : ℝ) ^ ((d * s - 2 : ℕ) : ℤ) := by
        rw [zpow_natCast]; push_cast; rfl
      have h3' : ((2 : ℝ) ^ (-(ek : ℤ))) ^ d = (2 : ℝ) ^ (-((d * ek : ℕ) : ℤ)) := by
        rw [← zpow_natCast ((2 : ℝ) ^ _), ← zpow_mul]; congr 1; push_cast; ring
      rw [h1', h2', h3', ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : ((d * ep : ℕ) : ℤ) + ((d * s - 2 : ℕ) : ℤ) + -((d * ek : ℕ) : ℤ) = -2 := by
        have hdek : d * ek = d * ep + d * s := by rw [hs_eq, mul_add]
        omega
      rw [hexp]; norm_num
    calc (numParents d p m P0 (k.1 + 1) : ℝ) *
          ((wordsPerParent d p m P0 (k.1 + 1) : ℝ) *
            (32 * (stageLambda m : ℝ) * (meshRho p m P0 (k.1 + 1)) ^ d) ^ 2)
        = ((numParents d p m P0 (k.1 + 1) : ℝ) * (wordsPerParent d p m P0 (k.1 + 1) : ℝ) *
            (meshRho p m P0 (k.1 + 1)) ^ d) *
          (1024 * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 (k.1 + 1)) ^ d) := by ring
      _ = (1 / 4 : ℝ) * (1024 * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 (k.1 + 1)) ^ d) := by
          rw [hprod_quarter]
      _ = 256 * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 (k.1 + 1)) ^ d := by ring
  have hSigma_pos : 0 < ∑ j : Fin M, (N j : ℝ) * (b j) ^ 2 := by
    rw [hSigma_eq]
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    refine Finset.sum_pos (fun k _ => ?_) hne
    have hΛ : (0 : ℝ) < (stageLambda m : ℝ) := by unfold stageLambda; positivity
    have hρ : 0 < meshRho p m P0 (k.1 + 1) := meshRho_pos p m P0 (k.1 + 1)
    positivity
  have hSigma_le : ∑ j : Fin M, (N j : ℝ) * (b j) ^ 2 ≤
      256 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d := by
    rw [hSigma_eq]
    calc ∑ k : Fin m, 256 * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 (k.1 + 1)) ^ d
        ≤ ∑ _k : Fin m, 256 * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hρ_le := meshRho_antitone p m P0 (show 1 ≤ k.1 + 1 by omega)
          have hρ_nn := (meshRho_pos p m P0 (k.1 + 1)).le
          gcongr
      _ = 256 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hconc := lem_3_3_perm_conc_proved N b hb_nn Z hdiff (tau m) (by unfold tau; positivity) hSigma_pos
  have hEqProb : finProb (fun ω : StageSampleSpace d p m P0 =>
        tau m ≤ |T.Z_tree hm ω - finExpect (T.Z_tree hm)|) =
      finProb (fun π => tau m ≤ |Z π - finExpect Z|) := by
    rw [← finProb_equiv eActual, ← finExpect_equiv eActual]
  rw [hEqProb]
  refine le_trans hconc ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hnum_nn : 0 ≤ 2 * (tau m) ^ 2 := by positivity
  have hdiv := div_le_div_of_nonneg_left hnum_nn hSigma_pos hSigma_le
  have hEqExp : -(2 * (tau m) ^ 2 / (256 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d)) =
      -(tau m) ^ 2 / (128 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d) := by ring
  have hneg : -2 * (tau m) ^ 2 / ∑ j : Fin M, (N j : ℝ) * (b j) ^ 2 =
      -(2 * (tau m) ^ 2 / ∑ j : Fin M, (N j : ℝ) * (b j) ^ 2) := by ring
  linarith

/-! ### Section 7: Stage Failure Probability `< 1/4` and Theorem 3.1 -/

/-- **Stage-`m` union estimate failure probability `< 1 / 4`.**
Under the admissibility inequalities of Proposition 5.3, the uniform failure probability over
`ω : StageSampleSpace d p m P0` of the stage-`m` union estimate `(U)` with universal constant
`unionConst p = 256 (10 + 6 p) + 18` is strictly less than `1 / 4`. -/
theorem union_stage_good_prob
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2)
    (p : ℝ) (hp : 1 < p)
    (m : ℕ) (hm : 1 ≤ m)
    (P0 : ℕ) (hP0 : 2 ≤ P0)
    (deltaExp : ℕ)
    (hdelta : (512 * stageLambda m : ℝ) * (2 : ℝ) ^ (-(deltaExp : ℤ)) ≤ tau m)
    (hskip_adm : 72 * (2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 1 *
      ∑ a ∈ Finset.range (m + 1), (2 : ℝ) ^ a ≤ 1)
    (hHk_adm : ∀ k ∈ Finset.Icc 1 m,
      (m : ℝ) * (stageLambda m : ℝ) ^ 2 / (2 * (wordsPerParent d p m P0 k : ℝ)) ≤ tau m)
    (hNU_adm : 2 * countNU d p m P0 deltaExp *
      Real.exp (-(tau m) ^ 2 /
        (128 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d)) < 1 / 4)
    (ζ : ℝ) (hζ_pos : 0 < ζ)
    (hζ_le : ζ ≤ min ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 m)
                      (tau m ^ conjExp p * meshRho p m P0 m / 8)) :
    finProb (fun ω : StageSampleSpace d p m P0 =>
      ¬ StageSatisfiesU d p m (unionConst p)
          ⟨P0, hP0, deltaExp, hdelta, ζ, hζ_pos, hζ_le, ω⟩) < 1 / 4 := by
  let BadTree : ValidTree d p m P0 deltaExp → StageSampleSpace d p m P0 → Prop :=
    fun T ω => tau m ≤ |T.Z_tree hm ω - finExpect (T.Z_tree hm)|
  -- Show that whenever ¬ ∃ T, BadTree T ω, StageSatisfiesU holds
  have hgood_imp : ∀ ω : StageSampleSpace d p m P0,
      ¬ (∃ T : ValidTree d p m P0 deltaExp, BadTree T ω) →
      StageSatisfiesU d p m (unionConst p) ⟨P0, hP0, deltaExp, hdelta, ζ, hζ_pos, hζ_le, ω⟩ := by
    intro ω hnotBad B hBm F hF hFB
    let R : StageRealization d p m := ⟨P0, hP0, deltaExp, hdelta, ζ, hζ_pos, hζ_le, ω⟩
    let B₀ := canonBlock d m hm
    let F₀ := F.image (normIdxCopy B)
    have hF₀_ne : F₀.Nonempty := hF.image _
    have hF₀B : ∀ T ∈ F₀, InBlock T B₀ := by
      intro T hT; rcases Finset.mem_image.mp hT with ⟨S, hSF, rfl⟩
      exact normIdxCopy_inBlock hBm (hFB S hSF)
    have hcap_eq : familyCap p m R B₀ F₀ = familyCap p m R B F :=
      familyCap_normIdxCopy p m hm R B F
    have hvol_eq : volume (⋃ T ∈ F, T.T.apply '' R.Omega) =
        ENNReal.ofReal (B.D ^ d) * volume (⋃ T' ∈ F₀, T'.T.apply '' R.Omega) :=
      union_normIdxCopy_volume B F R.Omega
    -- Reduce to canonical normalized block B₀
    have hnorm_bound : volume (⋃ T' ∈ F₀, T'.T.apply '' R.Omega) ≤
        ENNReal.ofReal (unionConst p * familyCap p m R B₀ F₀) := by
      by_cases hstop : ∃ T ∈ F₀, stopDepth p m R.P0 R.delta B₀ F₀ T = 0
      · exact stopped_root_union_bound hd p hp m hm R F₀ hF₀_ne hF₀B hstop
      · push Not at hstop
        have hnonstop : ∀ T ∈ F₀, 1 ≤ stopDepth p m R.P0 R.delta B₀ F₀ T :=
          fun T hTF => Nat.one_le_iff_ne_zero.mpr (hstop T hTF)
        let VT := mkValidTree p m R.P0 R.deltaExp hm F₀ hF₀_ne hF₀B hnonstop
        have hcont := mkValidTree_containment hd p hp m hm R F₀ hF₀_ne hF₀B hnonstop
        have hstrips := volume_removed_strips_le_tau hd p m R.P0 R.deltaExp hm hP0 hdelta VT
        have hE := finExpect_Z_tree_le hd p hp m R.P0 R.deltaExp hm hP0 hskip_adm hHk_adm VT
        have hcapVT := (mkValidTree_leaves_and_cap p m R.P0 R.deltaExp hm F₀ hF₀_ne hF₀B hnonstop).2
        have hdelta_pos : 0 < R.delta := by unfold StageRealization.delta; positivity
        have hlift := lem_4_2_lifting_proved d p m R.P0 R.delta hdelta_pos B₀ rfl F₀ hF₀_ne hF₀B
        have hτ_le_cap : tau m ≤ familyCap p m R B₀ F₀ :=
          tau_le_treeCapacity hF₀_ne _ (fun T₁ _ T₂ _ => commonParamDepth_le_m p m R.P0 R.delta B₀ T₁ T₂)
        have hnotBad_VT : |VT.Z_tree hm ω - finExpect (VT.Z_tree hm)| < tau m := by
          by_contra hge; push Not at hge; exact hnotBad ⟨VT, hge⟩
        have hZ_lt : VT.Z_tree hm ω < finExpect (VT.Z_tree hm) + tau m := by
          linarith [(abs_lt.mp hnotBad_VT).2]
        have hcap_le : treeCapacity VT.toTree.leaves VT.toTree.commonDepth ≤ 2 * familyCap p m R B₀ F₀ := by
          rw [hcapVT]; exact hlift
        have hZ_bound : VT.Z_tree hm ω + tau m ≤ unionConst p * familyCap p m R B₀ F₀ := by
          have hp_pos : 0 < 10 + 6 * p := by linarith
          have hτ_pos : 0 < tau m := by unfold tau; positivity
          have h128 : 128 * treeCapacity VT.toTree.leaves VT.toTree.commonDepth * (10 + 6 * p) ≤
              256 * (10 + 6 * p) * familyCap p m R B₀ F₀ := by nlinarith
          have hexp : unionConst p * familyCap p m R B₀ F₀ =
              256 * (10 + 6 * p) * familyCap p m R B₀ F₀ + 18 * familyCap p m R B₀ F₀ := by
            unfold unionConst; ring
          linarith
        have hsurv_fin : volume (VT.survSet hm ω) ≠ ⊤ :=
          ne_top_of_le_ne_top (by rw [volume_box3]; exact ENNReal.ofReal_ne_top)
            (measure_mono (fun _ h => h.1))
        calc volume (⋃ T' ∈ F₀, T'.T.apply '' R.Omega)
            ≤ volume (VT.survSet hm ω) +
              volume {z ∈ box3 d | InRemovedStrips p m R.P0 R.delta (VT.repsOf hm) z} :=
              le_trans (measure_mono hcont) (measure_union_le _ _)
          _ ≤ ENNReal.ofReal (VT.Z_tree hm ω) + ENNReal.ofReal (tau m) := by
              rw [show ENNReal.ofReal (VT.Z_tree hm ω) = volume (VT.survSet hm ω) from
                ENNReal.ofReal_toReal hsurv_fin]
              exact add_le_add_right hstrips _
          _ = ENNReal.ofReal (VT.Z_tree hm ω + tau m) :=
              (ENNReal.ofReal_add ENNReal.toReal_nonneg (by unfold tau; positivity)).symm
          _ ≤ ENNReal.ofReal (unionConst p * familyCap p m R B₀ F₀) :=
              ENNReal.ofReal_le_ofReal hZ_bound
    have hD_nn : 0 ≤ B.D ^ d := by unfold Block.D; positivity
    have hcap_nn : 0 ≤ familyCap p m R B F := treeCapacity_nonneg hF _
    have hC_nn : 0 ≤ unionConst p := by unfold unionConst; linarith
    calc volume (⋃ T ∈ F, T.T.apply '' R.Omega)
        = ENNReal.ofReal (B.D ^ d) * volume (⋃ T' ∈ F₀, T'.T.apply '' R.Omega) := hvol_eq
      _ ≤ ENNReal.ofReal (B.D ^ d) * ENNReal.ofReal (unionConst p * familyCap p m R B₀ F₀) := by
          gcongr
      _ = ENNReal.ofReal (unionConst p * B.D ^ d * familyCap p m R B F) := by
          rw [hcap_eq, ← ENNReal.ofReal_mul hD_nn]; congr 1; ring
  -- Union bound over all valid candidate trees
  have hmono : finProb (fun ω : StageSampleSpace d p m P0 =>
      ¬ StageSatisfiesU d p m (unionConst p)
          ⟨P0, hP0, deltaExp, hdelta, ζ, hζ_pos, hζ_le, ω⟩) ≤
      finProb (fun ω : StageSampleSpace d p m P0 => ∃ T : ValidTree d p m P0 deltaExp, BadTree T ω) :=
    finProb_mono fun ω hnotU => by
      by_contra hnotBad; exact hnotU (hgood_imp ω hnotBad)
  calc finProb (fun ω : StageSampleSpace d p m P0 =>
        ¬ StageSatisfiesU d p m (unionConst p)
            ⟨P0, hP0, deltaExp, hdelta, ζ, hζ_pos, hζ_le, ω⟩)
      ≤ finProb (fun ω => ∃ T : ValidTree d p m P0 deltaExp, BadTree T ω) := hmono
    _ ≤ ∑ T : ValidTree d p m P0 deltaExp, finProb (BadTree T) := finProb_exists_le_sum BadTree
    _ ≤ ∑ _T : ValidTree d p m P0 deltaExp,
          2 * Real.exp (-(tau m) ^ 2 /
            (128 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d)) :=
        Finset.sum_le_sum fun T _ => conc_Z_tree hd p m P0 deltaExp hm hP0 T
    _ = (Fintype.card (ValidTree d p m P0 deltaExp) : ℝ) *
          (2 * Real.exp (-(tau m) ^ 2 /
            (128 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ countNU d p m P0 deltaExp *
          (2 * Real.exp (-(tau m) ^ 2 /
            (128 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d))) :=
        mul_le_mul_of_nonneg_right (card_validTree_le_countNU d p m P0 deltaExp) (by positivity)
    _ = 2 * countNU d p m P0 deltaExp *
          Real.exp (-(tau m) ^ 2 /
            (128 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d)) := by ring
    _ < 1 / 4 := hNU_adm

/-- **Theorem 3.1 (Union estimate `(U)`, proved).**
For `d ∈ {1, 2}` and `1 < p < ∞`, there exists a sequence of deterministic stage realizations
satisfying the uniform union estimate `(U)`. -/
theorem thm_3_1_union_estimate_proved
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p) :
    ∃ seq : (m : ℕ) → 1 ≤ m → StageRealization d p m,
      SatisfiesU d p seq := by
  have hex : ∀ (m : ℕ) (hm : 1 ≤ m),
      ∃ R : StageRealization d p m, StageSatisfiesU d p m (unionConst p) R := by
    intro m hm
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
    obtain ⟨P_min, hP_min⟩ := prop_5_3_mesh_admissible_proved d hd p hp m deltaExp hm 1 one_pos
    obtain ⟨hP0, _, hskip_adm, hNU_adm, hper_k, _⟩ := hP_min P_min le_rfl
    have hHk_adm : ∀ k ∈ Finset.Icc 1 m,
        (m : ℝ) * (stageLambda m : ℝ) ^ 2 / (2 * (wordsPerParent d p m P_min k : ℝ)) ≤ tau m :=
      fun k hk => (hper_k k hk).2.2.1
    let ζ : ℝ := min ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P_min m)
                     (tau m ^ conjExp p * meshRho p m P_min m / 8)
    have hζ_pos : 0 < ζ := by
      refine lt_min (mul_pos (by positivity) (meshRho_pos p m P_min m)) ?_
      have hτ_pos : 0 < tau m := by unfold tau; positivity
      have hρ_pos : 0 < meshRho p m P_min m := meshRho_pos p m P_min m
      exact div_pos (mul_pos (Real.rpow_pos_of_pos hτ_pos _) hρ_pos) (by norm_num)
    have hprob := union_stage_good_prob d hd p hp m hm P_min hP0 deltaExp hdelta
      hskip_adm hHk_adm hNU_adm ζ hζ_pos le_rfl
    -- Since finProb (¬ Good) < 1/4 < 1, some ω satisfies Good
    have hex_ω : ∃ ω : StageSampleSpace d p m P_min,
        StageSatisfiesU d p m (unionConst p) ⟨P_min, hP0, deltaExp, hdelta, ζ, hζ_pos, le_rfl, ω⟩ := by
      by_contra hno; push Not at hno
      have : Nonempty (StageSampleSpace d p m P_min) := ⟨fun _ _ => Equiv.refl _⟩
      have hall : finProb (fun ω : StageSampleSpace d p m P_min =>
          ¬ StageSatisfiesU d p m (unionConst p)
              ⟨P_min, hP0, deltaExp, hdelta, ζ, hζ_pos, le_rfl, ω⟩) = 1 :=
        finProb_eq_one_of_forall hno
      linarith
    obtain ⟨ω, hω⟩ := hex_ω
    exact ⟨⟨P_min, hP0, deltaExp, hdelta, ζ, hζ_pos, le_rfl, ω⟩, hω⟩
  refine ⟨fun m hm => Classical.choose (hex m hm), unionConst p, by unfold unionConst; linarith, ?_⟩
  intro m hm B hBm F hF hFB
  exact Classical.choose_spec (hex m hm) B hBm F hF hFB

end HaloDisproof
