/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import HaloDisproof.Defs.Construction
public import HaloDisproof.Defs.Analysis
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact

/-! # Proof of Lemma 4.1: Tree Survival Lemma `(S)`

Self-contained proof of `lem_4_1_tree_survival_proved`:
1. Combinatorial lemmas on `FiniteRootedTree` (ancestry, common depth, tested-ancestor telescoping).
2. Existence of energy minimizers on the finite probability simplex and positivity of `treeCapacity`.
3. Step 2 (potential bound `P_σ(v) ≤ 1 / κ_σ` for all leaves `v` and capacity integration over
   finitely many skip patterns `σ : T.V → Bool`).
4. Step 1a (recursive conductance `gVal T σ u`, explicit modified-energy witness, and
   `gVal T σ T.root ≤ 2 κ_σ` when `κ_σ ≤ 1/2`).
5. Step 1b–1c (single-step supermartingale bound for `ψ(x) = 1 - (1 - 32 x)_+^2` via
   complementation symmetry and nonnegative pairwise covariances, depth-by-depth induction, and
   pointwise survival bound `≤ 128 κ_z`).
6. Measure-theoretic assembly over `(S, ν)`. -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Finset
open scoped ENNReal NNReal Classical

/-! ### Section 1: Combinatorics of `FiniteRootedTree` -/

private lemma anc_add (T : FiniteRootedTree) (j k : ℕ) (v : T.V) :
    T.anc (j + k) v = T.anc j (T.anc k v) := by
  induction j with
  | zero => simp [FiniteRootedTree.anc]
  | succ j ih =>
    rw [Nat.succ_add, FiniteRootedTree.anc, ih, FiniteRootedTree.anc]

private lemma anc_succ_right (T : FiniteRootedTree) (k : ℕ) (v : T.V) :
    T.anc (k + 1) v = T.anc k (T.parent v) := by
  simpa [FiniteRootedTree.anc] using anc_add T k 1 v

private lemma depth_eq_zero_iff (T : FiniteRootedTree) (v : T.V) :
    T.depth v = 0 ↔ v = T.root := by
  constructor
  · intro h
    by_contra hne
    have hp := T.hdepth_parent v hne
    omega
  · rintro rfl
    exact T.hdepth_root

private lemma depth_pos_of_ne_root (T : FiniteRootedTree) {v : T.V} (hv : v ≠ T.root) :
    1 ≤ T.depth v := by
  have hp := T.hdepth_parent v hv
  omega

private lemma depth_anc (T : FiniteRootedTree) (v : T.V) (k : ℕ) (hk : k ≤ T.depth v) :
    T.depth (T.anc k v) + k = T.depth v := by
  induction k with
  | zero => simp [FiniteRootedTree.anc]
  | succ k ih =>
    have hk' : k ≤ T.depth v := Nat.le_of_succ_le hk
    have hprev := ih hk'
    have hne : T.anc k v ≠ T.root := by
      intro heq
      rw [heq, T.hdepth_root] at hprev
      omega
    have hp := T.hdepth_parent (T.anc k v) hne
    simp only [FiniteRootedTree.anc]
    omega

private lemma anc_depth (T : FiniteRootedTree) (v : T.V) :
    T.anc (T.depth v) v = T.root := by
  rw [← depth_eq_zero_iff]
  have h := depth_anc T v (T.depth v) le_rfl
  omega

private lemma isAnc_refl (T : FiniteRootedTree) (v : T.V) : T.IsAnc v v :=
  ⟨0, Nat.zero_le _, rfl⟩

private lemma isAnc_root (T : FiniteRootedTree) (v : T.V) : T.IsAnc T.root v :=
  ⟨T.depth v, le_rfl, anc_depth T v⟩

private lemma isAnc_depth_le (T : FiniteRootedTree) {u v : T.V} (h : T.IsAnc u v) :
    T.depth u ≤ T.depth v := by
  rcases h with ⟨k, hk, rfl⟩
  have hd := depth_anc T v k hk
  omega

private lemma isAnc_eq_anc (T : FiniteRootedTree) {u v : T.V} (h : T.IsAnc u v) :
    u = T.anc (T.depth v - T.depth u) v := by
  rcases h with ⟨k, hk, rfl⟩
  have hd := depth_anc T v k hk
  have : T.depth v - T.depth (T.anc k v) = k := by omega
  rw [this]

private lemma isAnc_same_depth_eq (T : FiniteRootedTree) {u₁ u₂ v : T.V}
    (h1 : T.IsAnc u₁ v) (h2 : T.IsAnc u₂ v) (hd : T.depth u₁ = T.depth u₂) :
    u₁ = u₂ := by
  rw [isAnc_eq_anc T h1, isAnc_eq_anc T h2, hd]

private lemma isAnc_antisymm (T : FiniteRootedTree) {u v : T.V}
    (h1 : T.IsAnc u v) (h2 : T.IsAnc v u) : u = v := by
  have hd1 := isAnc_depth_le T h1
  have hd2 := isAnc_depth_le T h2
  have heq := isAnc_eq_anc T h1
  have h0 : T.depth v - T.depth u = 0 := by omega
  rw [h0, FiniteRootedTree.anc] at heq
  exact heq

private lemma isAnc_trans (T : FiniteRootedTree) {u v w : T.V}
    (h1 : T.IsAnc u v) (h2 : T.IsAnc v w) : T.IsAnc u w := by
  rcases h1 with ⟨k1, hk1, rfl⟩
  rcases h2 with ⟨k2, hk2, rfl⟩
  have hd1 := depth_anc T (T.anc k2 w) k1 hk1
  have hd2 := depth_anc T w k2 hk2
  refine ⟨k1 + k2, by omega, ?_⟩
  rw [anc_add]

private lemma isAnc_total (T : FiniteRootedTree) {u₁ u₂ v : T.V}
    (h1 : T.IsAnc u₁ v) (h2 : T.IsAnc u₂ v) :
    T.IsAnc u₁ u₂ ∨ T.IsAnc u₂ u₁ := by
  have hd1 := isAnc_depth_le T h1
  have hd2 := isAnc_depth_le T h2
  rcases le_total (T.depth u₁) (T.depth u₂) with hle | hle
  · left
    refine ⟨T.depth u₂ - T.depth u₁, by omega, ?_⟩
    calc
      T.anc (T.depth u₂ - T.depth u₁) u₂
          = T.anc (T.depth u₂ - T.depth u₁) (T.anc (T.depth v - T.depth u₂) v) := by
            rw [← isAnc_eq_anc T h2]
      _ = T.anc (T.depth v - T.depth u₁) v := by rw [← anc_add]; congr 1; omega
      _ = u₁ := (isAnc_eq_anc T h1).symm
  · right
    refine ⟨T.depth u₁ - T.depth u₂, by omega, ?_⟩
    calc
      T.anc (T.depth u₁ - T.depth u₂) u₁
          = T.anc (T.depth u₁ - T.depth u₂) (T.anc (T.depth v - T.depth u₁) v) := by
            rw [← isAnc_eq_anc T h1]
      _ = T.anc (T.depth v - T.depth u₂) v := by rw [← anc_add]; congr 1; omega
      _ = u₂ := (isAnc_eq_anc T h2).symm

private lemma isAnc_of_depth_le (T : FiniteRootedTree) {u₁ u₂ v : T.V}
    (h1 : T.IsAnc u₁ v) (h2 : T.IsAnc u₂ v) (hle : T.depth u₁ ≤ T.depth u₂) :
    T.IsAnc u₁ u₂ := by
  rcases isAnc_total T h1 h2 with h | h
  · exact h
  · have hge := isAnc_depth_le T h
    have heq := isAnc_same_depth_eq T h1 h2 (le_antisymm hle hge)
    rw [heq]; exact isAnc_refl T u₂

private lemma isAnc_parent (T : FiniteRootedTree) {v : T.V} (hv : v ≠ T.root) :
    T.IsAnc (T.parent v) v :=
  ⟨1, depth_pos_of_ne_root T hv, rfl⟩

private lemma isAnc_iff_eq_or_isAnc_parent (T : FiniteRootedTree) {u v : T.V} :
    T.IsAnc u v ↔ u = v ∨ (v ≠ T.root ∧ T.IsAnc u (T.parent v)) := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    cases k with
    | zero => left; rfl
    | succ k =>
      right
      have hv : v ≠ T.root := by
        intro hr
        rw [hr, T.hdepth_root] at hk
        omega
      have hp := T.hdepth_parent v hv
      refine ⟨hv, k, by omega, ?_⟩
      exact (anc_succ_right T k v).symm
  · rintro (rfl | ⟨hv, h⟩)
    · exact isAnc_refl T u
    · exact isAnc_trans T h (isAnc_parent T hv)

private lemma isAnc_iff_eq_or_exists_child (T : FiniteRootedTree) {u v : T.V} :
    T.IsAnc u v ↔ u = v ∨ ∃ c : T.V, c ≠ T.root ∧ T.parent c = u ∧ T.IsAnc c v := by
  constructor
  · intro h
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have hd := isAnc_depth_le T h
      have hlt : T.depth u < T.depth v := by
        by_contra hge
        exact huv (isAnc_same_depth_eq T h (isAnc_refl T v) (by omega))
      set k := T.depth v - T.depth u
      have hk1 : 1 ≤ k := by omega
      let c := T.anc (k - 1) v
      have hc_anc : T.IsAnc c v := ⟨k - 1, by omega, rfl⟩
      have hc_depth : T.depth c = T.depth u + 1 := by
        have := depth_anc T v (k - 1) (by omega)
        dsimp only [c]
        omega
      have hc_ne : c ≠ T.root := by
        intro hr
        rw [hr, T.hdepth_root] at hc_depth
        omega
      have hc_par : T.parent c = u := by
        have : T.parent c = T.anc k v := by
          show T.anc ((k - 1) + 1) v = T.anc k v
          congr 1; omega
        rw [this]
        exact (isAnc_eq_anc T h).symm
      exact ⟨c, hc_ne, hc_par, hc_anc⟩
  · rintro (rfl | ⟨c, hc_ne, rfl, hcv⟩)
    · exact isAnc_refl T u
    · exact isAnc_trans T (isAnc_parent T hc_ne) hcv

private lemma child_isAnc_unique (T : FiniteRootedTree) {u c₁ c₂ v : T.V}
    (hc₁ : c₁ ≠ T.root) (hp₁ : T.parent c₁ = u) (ha₁ : T.IsAnc c₁ v)
    (hc₂ : c₂ ≠ T.root) (hp₂ : T.parent c₂ = u) (ha₂ : T.IsAnc c₂ v) :
    c₁ = c₂ := by
  have hd₁ := T.hdepth_parent c₁ hc₁
  have hd₂ := T.hdepth_parent c₂ hc₂
  rw [hp₁] at hd₁
  rw [hp₂] at hd₂
  exact isAnc_same_depth_eq T ha₁ ha₂ (by omega)

/-- Common ancestors of `v` and `w`. -/
private def commonAnc (T : FiniteRootedTree) (v w : T.V) : Finset T.V :=
  Finset.univ.filter (fun u => T.IsAnc u v ∧ T.IsAnc u w)

/-- Tested nonroot ancestors of `v` under skip rule `σ`. -/
private def testedAnc (T : FiniteRootedTree) (σ : T.V → Bool) (v : T.V) : Finset T.V :=
  Finset.univ.filter (fun u => u ≠ T.root ∧ T.IsAnc u v ∧ σ u = false)

/-- Tested common nonroot ancestors of `v` and `w` under skip rule `σ`. -/
private def testedCommon (T : FiniteRootedTree) (σ : T.V → Bool) (v w : T.V) : Finset T.V :=
  Finset.univ.filter (fun u => u ≠ T.root ∧ T.IsAnc u v ∧ T.IsAnc u w ∧ σ u = false)

/-- Number `b(v,w)` of tested common nonroot ancestors of `v` and `w`. -/
private def testedCommonCount (T : FiniteRootedTree) (σ : T.V → Bool) (v w : T.V) : ℕ :=
  (testedCommon T σ v w).card

/-- Number `b_u` of tested nonroot ancestors of `u`. -/
private def testedCount (T : FiniteRootedTree) (σ : T.V → Bool) (u : T.V) : ℕ :=
  (testedAnc T σ u).card

private lemma testedCommon_symm (T : FiniteRootedTree) (σ : T.V → Bool) (v w : T.V) :
    testedCommon T σ v w = testedCommon T σ w v := by
  ext u; simp only [testedCommon, mem_filter, mem_univ, true_and]; tauto

private lemma testedCommonCount_symm (T : FiniteRootedTree) (σ : T.V → Bool) (v w : T.V) :
    testedCommonCount T σ v w = testedCommonCount T σ w v := by
  simp [testedCommonCount, testedCommon_symm]

private lemma commonAnc_nonempty (T : FiniteRootedTree) (v w : T.V) :
    (commonAnc T v w).Nonempty :=
  ⟨T.root, by simp [commonAnc, isAnc_root]⟩

private lemma commonDepth_eq_card_nonroot (T : FiniteRootedTree) (v w : T.V) :
    T.commonDepth v w = ((commonAnc T v w).filter (fun u => u ≠ T.root)).card := by
  have hne := commonAnc_nonempty T v w
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image (commonAnc T v w) T.depth hne
  have hsup : T.commonDepth v w = T.depth a := by
    apply le_antisymm
    · exact Finset.sup_le fun u hu => ha_max u hu
    · exact Finset.le_sup (f := T.depth) ha_mem
  rw [hsup]
  have ha_v : T.IsAnc a v := (mem_filter.mp ha_mem).2.1
  have ha_w : T.IsAnc a w := (mem_filter.mp ha_mem).2.2
  -- Biject `{u ∈ commonAnc v w | u ≠ root}` with `Icc 1 (depth a)` via `T.depth`.
  have hcard :
      ((commonAnc T v w).filter (fun u => u ≠ T.root)).card =
        (Finset.Icc 1 (T.depth a)).card := by
    refine Finset.card_bij (fun u _ => T.depth u) ?_ ?_ ?_
    · intro u hu
      rw [mem_filter] at hu
      rw [mem_Icc]
      exact ⟨depth_pos_of_ne_root T hu.2, ha_max u hu.1⟩
    · intro u₁ hu₁ u₂ hu₂ hd
      rw [mem_filter] at hu₁ hu₂
      exact isAnc_same_depth_eq T (mem_filter.mp hu₁.1).2.1 (mem_filter.mp hu₂.1).2.1 hd
    · intro d hd
      rw [mem_Icc] at hd
      let u := T.anc (T.depth a - d) a
      have hu_anc_a : T.IsAnc u a := ⟨T.depth a - d, by omega, rfl⟩
      have hu_depth : T.depth u = d := by
        have := depth_anc T a (T.depth a - d) (by omega)
        dsimp only [u]
        omega
      have hu_ne : u ≠ T.root := by
        intro hr
        rw [hr, T.hdepth_root] at hu_depth
        omega
      refine ⟨u, ?_, hu_depth⟩
      rw [mem_filter]
      refine ⟨?_, hu_ne⟩
      rw [commonAnc, mem_filter]
      exact ⟨mem_univ _, isAnc_trans T hu_anc_a ha_v, isAnc_trans T hu_anc_a ha_w⟩
  rw [hcard, Nat.card_Icc]
  omega

private lemma commonDepth_le_testedCommonCount_add_skipCount
    (T : FiniteRootedTree) (σ : T.V → Bool) (v w : T.V) :
    T.commonDepth v w ≤ testedCommonCount T σ v w + T.skipCount σ v := by
  rw [commonDepth_eq_card_nonroot]
  unfold testedCommonCount testedCommon FiniteRootedTree.skipCount
  calc
    ((commonAnc T v w).filter (fun u => u ≠ T.root)).card
        ≤ (Finset.univ.filter (fun u => u ≠ T.root ∧ T.IsAnc u v ∧ T.IsAnc u w ∧ σ u = false) ∪
           Finset.univ.filter (fun u => u ≠ T.root ∧ T.IsAnc u v ∧ σ u = true)).card := by
      apply Finset.card_le_card
      intro u hu
      simp only [commonAnc, mem_filter, mem_univ, true_and, mem_union] at hu ⊢
      cases hσ : σ u
      · left; exact ⟨hu.2, hu.1.1, hu.1.2, rfl⟩
      · right; exact ⟨hu.2, hu.1.1, rfl⟩
    _ ≤ _ := Finset.card_union_le _ _

private lemma sum_two_pow_range (m : ℕ) :
    1 + ∑ i ∈ Finset.range m, (2 : ℝ) ^ i = (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]
    ring

private lemma two_pow_testedCommonCount_eq (T : FiniteRootedTree) (σ : T.V → Bool) (v w : T.V) :
    (2 : ℝ) ^ (testedCommonCount T σ v w) =
      1 + ∑ u ∈ testedCommon T σ v w, (2 : ℝ) ^ (testedCount T σ u - 1) := by
  rw [← sum_two_pow_range (testedCommonCount T σ v w)]
  congr 1
  unfold testedCommonCount
  set S := testedCommon T σ v w
  -- For each `u ∈ S`, `testedAnc T σ u` is `{x ∈ S | depth x ≤ depth u}`.
  have hsub : ∀ u ∈ S, testedAnc T σ u = S.filter (fun x => T.depth x ≤ T.depth u) := by
    intro u hu
    ext x
    simp only [testedAnc, S, testedCommon, mem_filter, mem_univ, true_and] at hu ⊢
    constructor
    · rintro ⟨hx_ne, hx_u, hx_f⟩
      exact ⟨⟨hx_ne, isAnc_trans T hx_u hu.2.1, isAnc_trans T hx_u hu.2.2.1, hx_f⟩,
        isAnc_depth_le T hx_u⟩
    · rintro ⟨⟨hx_ne, hx_v, _, hx_f⟩, hle⟩
      exact ⟨hx_ne, isAnc_of_depth_le T hx_v hu.2.1 hle, hx_f⟩
  -- Map `u ∈ S` to its rank `testedCount T σ u - 1 ∈ range S.card`.
  symm
  refine Finset.sum_bij (fun u _ => testedCount T σ u - 1) ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_range]
    have hmem : u ∈ testedAnc T σ u := by
      simp only [testedAnc, mem_filter, mem_univ, true_and]
      simp only [S, testedCommon, mem_filter, mem_univ, true_and] at hu
      exact ⟨hu.1, isAnc_refl T u, hu.2.2.2⟩
    have hpos : 1 ≤ testedCount T σ u := Finset.card_pos.mpr ⟨u, hmem⟩
    have hle : testedCount T σ u ≤ S.card := by
      unfold testedCount
      rw [hsub u hu]
      exact Finset.card_filter_le S _
    omega
  · intro u₁ hu₁ u₂ hu₂ heq
    have hmem1 : u₁ ∈ testedAnc T σ u₁ := by
      simp only [testedAnc, mem_filter, mem_univ, true_and]
      simp only [S, testedCommon, mem_filter, mem_univ, true_and] at hu₁
      exact ⟨hu₁.1, isAnc_refl T u₁, hu₁.2.2.2⟩
    have hmem2 : u₂ ∈ testedAnc T σ u₂ := by
      simp only [testedAnc, mem_filter, mem_univ, true_and]
      simp only [S, testedCommon, mem_filter, mem_univ, true_and] at hu₂
      exact ⟨hu₂.1, isAnc_refl T u₂, hu₂.2.2.2⟩
    have hpos1 : 1 ≤ testedCount T σ u₁ := Finset.card_pos.mpr ⟨u₁, hmem1⟩
    have hpos2 : 1 ≤ testedCount T σ u₂ := Finset.card_pos.mpr ⟨u₂, hmem2⟩
    have hcard_eq : (testedAnc T σ u₁).card = (testedAnc T σ u₂).card := by
      unfold testedCount at heq hpos1 hpos2; omega
    have hu₁v : T.IsAnc u₁ v := (mem_filter.mp hu₁).2.2.1
    have hu₂v : T.IsAnc u₂ v := (mem_filter.mp hu₂).2.2.1
    rcases le_total (T.depth u₁) (T.depth u₂) with hle | hle
    · have hss : testedAnc T σ u₁ ⊆ testedAnc T σ u₂ := by
        rw [hsub u₁ hu₁, hsub u₂ hu₂]
        intro x hx; rw [mem_filter] at hx ⊢
        exact ⟨hx.1, le_trans hx.2 hle⟩
      have heqset := Finset.eq_of_subset_of_card_le hss (le_of_eq hcard_eq.symm)
      have hu₂_in : u₂ ∈ testedAnc T σ u₁ := heqset ▸ hmem2
      have hge : T.depth u₂ ≤ T.depth u₁ := by
        rw [hsub u₁ hu₁, mem_filter] at hu₂_in; exact hu₂_in.2
      exact isAnc_same_depth_eq T hu₁v hu₂v (le_antisymm hle hge)
    · have hss : testedAnc T σ u₂ ⊆ testedAnc T σ u₁ := by
        rw [hsub u₁ hu₁, hsub u₂ hu₂]
        intro x hx; rw [mem_filter] at hx ⊢
        exact ⟨hx.1, le_trans hx.2 hle⟩
      have heqset := Finset.eq_of_subset_of_card_le hss (le_of_eq hcard_eq)
      have hu₁_in : u₁ ∈ testedAnc T σ u₂ := heqset ▸ hmem1
      have hge : T.depth u₁ ≤ T.depth u₂ := by
        rw [hsub u₂ hu₂, mem_filter] at hu₁_in; exact hu₁_in.2
      exact isAnc_same_depth_eq T hu₁v hu₂v (le_antisymm hge hle)
  · -- Surjectivity: map into `range S.card` is injective on a Finset of the same cardinality.
    intro i hi
    -- Prove by direct witness using `Finset.image` cardinality = `S.card`.
    have hinj : Set.InjOn (fun u => testedCount T σ u - 1) (S : Set T.V) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' : u₁ ∈ S := hu₁
      have hu₂' : u₂ ∈ S := hu₂
      have hmem1 : u₁ ∈ testedAnc T σ u₁ := by
        simp only [testedAnc, mem_filter, mem_univ, true_and]
        simp only [S, testedCommon, mem_filter, mem_univ, true_and] at hu₁'
        exact ⟨hu₁'.1, isAnc_refl T u₁, hu₁'.2.2.2⟩
      have hmem2 : u₂ ∈ testedAnc T σ u₂ := by
        simp only [testedAnc, mem_filter, mem_univ, true_and]
        simp only [S, testedCommon, mem_filter, mem_univ, true_and] at hu₂'
        exact ⟨hu₂'.1, isAnc_refl T u₂, hu₂'.2.2.2⟩
      have hpos1 : 1 ≤ testedCount T σ u₁ := Finset.card_pos.mpr ⟨u₁, hmem1⟩
      have hpos2 : 1 ≤ testedCount T σ u₂ := Finset.card_pos.mpr ⟨u₂, hmem2⟩
      have hcard_eq : (testedAnc T σ u₁).card = (testedAnc T σ u₂).card := by
        dsimp only at heq
        unfold testedCount at heq hpos1 hpos2; omega
      have hu₁v : T.IsAnc u₁ v := (mem_filter.mp hu₁').2.2.1
      have hu₂v : T.IsAnc u₂ v := (mem_filter.mp hu₂').2.2.1
      rcases le_total (T.depth u₁) (T.depth u₂) with hle | hle
      · have hss : testedAnc T σ u₁ ⊆ testedAnc T σ u₂ := by
          rw [hsub u₁ hu₁', hsub u₂ hu₂']
          intro x hx; rw [mem_filter] at hx ⊢; exact ⟨hx.1, le_trans hx.2 hle⟩
        have heqset := Finset.eq_of_subset_of_card_le hss (le_of_eq hcard_eq.symm)
        have hu₂_in : u₂ ∈ testedAnc T σ u₁ := heqset ▸ hmem2
        rw [hsub u₁ hu₁', mem_filter] at hu₂_in
        exact isAnc_same_depth_eq T hu₁v hu₂v (le_antisymm hle hu₂_in.2)
      · have hss : testedAnc T σ u₂ ⊆ testedAnc T σ u₁ := by
          rw [hsub u₁ hu₁', hsub u₂ hu₂']
          intro x hx; rw [mem_filter] at hx ⊢; exact ⟨hx.1, le_trans hx.2 hle⟩
        have heqset := Finset.eq_of_subset_of_card_le hss (le_of_eq hcard_eq)
        have hu₁_in : u₁ ∈ testedAnc T σ u₂ := heqset ▸ hmem1
        rw [hsub u₂ hu₂', mem_filter] at hu₁_in
        exact isAnc_same_depth_eq T hu₁v hu₂v (le_antisymm hu₁_in.2 hle)
    have himg_sub : S.image (fun u => testedCount T σ u - 1) ⊆ Finset.range S.card := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      rw [mem_range]
      have hmem : u ∈ testedAnc T σ u := by
        simp only [testedAnc, mem_filter, mem_univ, true_and]
        simp only [S, testedCommon, mem_filter, mem_univ, true_and] at hu
        exact ⟨hu.1, isAnc_refl T u, hu.2.2.2⟩
      have hpos : 1 ≤ testedCount T σ u := Finset.card_pos.mpr ⟨u, hmem⟩
      have hle : testedCount T σ u ≤ S.card := by
        unfold testedCount; rw [hsub u hu]; exact Finset.card_filter_le S _
      omega
    have himg_eq : S.image (fun u => testedCount T σ u - 1) = Finset.range S.card := by
      refine Finset.eq_of_subset_of_card_le himg_sub ?_
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have : i ∈ S.image (fun u => testedCount T σ u - 1) := himg_eq ▸ hi
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp this
    exact ⟨u, hu, rfl⟩
  · intro u _; rfl

private lemma treeEnergy_tested_eq (T : FiniteRootedTree) (σ : T.V → Bool)
    (μ : T.V → ℝ) (hμ_sum : ∑ v ∈ T.leaves, μ v = 1) :
    treeEnergy T.leaves (testedCommonCount T σ) μ =
      1 + ∑ u ∈ Finset.univ.filter (fun u => u ≠ T.root ∧ σ u = false),
            (2 : ℝ) ^ (testedCount T σ u - 1) *
              (∑ v ∈ T.leaves.filter (T.IsAnc u), μ v) ^ 2 := by
  unfold treeEnergy
  have h1 :
      ∑ v ∈ T.leaves, ∑ w ∈ T.leaves, (2 : ℝ) ^ (testedCommonCount T σ v w) * μ v * μ w =
        (∑ v ∈ T.leaves, ∑ w ∈ T.leaves, μ v * μ w) +
        ∑ v ∈ T.leaves, ∑ w ∈ T.leaves,
          (∑ u ∈ testedCommon T σ v w, (2 : ℝ) ^ (testedCount T σ u - 1)) * μ v * μ w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [two_pow_testedCommonCount_eq]
    ring
  rw [h1]
  have hprod : ∑ v ∈ T.leaves, ∑ w ∈ T.leaves, μ v * μ w = 1 := by
    rw [← Finset.sum_mul_sum, hμ_sum, mul_one]
  rw [hprod]
  congr 1
  -- Swap the sum over `u` to the outside.
  have hterm : ∀ v w : T.V,
      (∑ u ∈ testedCommon T σ v w, (2 : ℝ) ^ (testedCount T σ u - 1)) * μ v * μ w =
        ∑ u ∈ Finset.univ.filter (fun u => u ≠ T.root ∧ σ u = false),
          if T.IsAnc u v ∧ T.IsAnc u w then
            (2 : ℝ) ^ (testedCount T σ u - 1) * μ v * μ w
          else 0 := by
    intro v w
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun u _ => rfl
    ext u
    simp only [testedCommon, mem_filter, mem_univ, true_and]
    tauto
  simp_rw [hterm]
  trans ∑ v ∈ T.leaves, ∑ u ∈ Finset.univ.filter (fun u => u ≠ T.root ∧ σ u = false),
      ∑ w ∈ T.leaves,
        if T.IsAnc u v ∧ T.IsAnc u w then
          (2 : ℝ) ^ (testedCount T σ u - 1) * μ v * μ w
        else 0
  · refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : T.IsAnc u v
    · simp only [hv, true_and, ↓reduceIte]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> ring
    · simp only [hv, false_and, ↓reduceIte, Finset.sum_const_zero]

/-! ### Section 2: Simplex Minimizers and Capacity Properties -/

private lemma one_le_treeEnergy {α : Type*} (F : Finset α) (r : α → α → ℕ)
    (μ : α → ℝ) (hμ : IsProbOn F μ) :
    1 ≤ treeEnergy F r μ := by
  unfold treeEnergy
  calc
    (1 : ℝ) = (∑ v ∈ F, μ v) * (∑ w ∈ F, μ w) := by rw [hμ.2, mul_one]
    _ = ∑ v ∈ F, ∑ w ∈ F, μ v * μ w := Finset.sum_mul_sum _ _ _ _
    _ ≤ ∑ v ∈ F, ∑ w ∈ F, (2 : ℝ) ^ (r v w) * μ v * μ w := by
      refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => ?_
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (r v w) := one_le_pow₀ (by norm_num)
      have hvw : 0 ≤ μ v * μ w := mul_nonneg (hμ.1 v hv) (hμ.1 w hw)
      nlinarith

private lemma exists_energy_minimizer {α : Type*} [DecidableEq α]
    (F : Finset α) (hF : F.Nonempty) (r : α → α → ℕ) :
    ∃ μ : α → ℝ,
      IsProbOn F μ ∧
      (∀ x, x ∉ F → μ x = 0) ∧
      (∀ μ' : α → ℝ, IsProbOn F μ' → treeEnergy F r μ ≤ treeEnergy F r μ') := by
  let S_simp : Set ({x // x ∈ F} → ℝ) :=
    {f | (∀ x, 0 ≤ f x) ∧ ∑ x : {x // x ∈ F}, f x = 1}
  have hS_closed : IsClosed S_simp := by
    have h1 : IsClosed {f : {x // x ∈ F} → ℝ | ∀ x, 0 ≤ f x} := by
      have heq : {f : {x // x ∈ F} → ℝ | ∀ x, 0 ≤ f x} =
          ⋂ x : {x // x ∈ F}, {f : {x // x ∈ F} → ℝ | 0 ≤ f x} := by
        ext f; simp
      rw [heq]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {f : {x // x ∈ F} → ℝ | ∑ x : {x // x ∈ F}, f x = 1} :=
      isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const
    exact h1.inter h2
  have hS_bdd : Bornology.IsBounded S_simp := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : {x // x ∈ F} → ℝ)]
    refine ⟨1, fun f hf => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.1 x)]
    have hle : f x ≤ ∑ y : {y // y ∈ F}, f y :=
      Finset.single_le_sum (fun y _ => hf.1 y) (Finset.mem_univ x)
    linarith [hf.2]
  have hS_compact : IsCompact S_simp :=
    Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hS_ne : S_simp.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hF
    refine ⟨fun x => if x = ⟨x₀, hx₀⟩ then 1 else 0, ?_, ?_⟩
    · intro x; dsimp only; split_ifs <;> norm_num
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let Efn : ({x // x ∈ F} → ℝ) → ℝ :=
    fun f => ∑ v : {x // x ∈ F}, ∑ w : {x // x ∈ F}, (2 : ℝ) ^ (r v.1 w.1) * f v * f w
  have hE_cont : Continuous Efn := by
    refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun w _ => ?_
    exact (continuous_const.mul (continuous_apply v)).mul (continuous_apply w)
  obtain ⟨f₀, hf₀_mem, hf₀_min⟩ := hS_compact.exists_isMinOn hS_ne hE_cont.continuousOn
  let μ₀ : α → ℝ := fun x => if hx : x ∈ F then f₀ ⟨x, hx⟩ else 0
  have hμ₀_prob : IsProbOn F μ₀ := by
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [μ₀, hx, ↓reduceDIte]; exact hf₀_mem.1 ⟨x, hx⟩
    · rw [← Finset.sum_attach F μ₀]
      simpa [μ₀] using hf₀_mem.2
  have hE_eq : ∀ f : {x // x ∈ F} → ℝ,
      Efn f = treeEnergy F r (fun x => if hx : x ∈ F then f ⟨x, hx⟩ else 0) := by
    intro f
    unfold Efn treeEnergy
    rw [← Finset.sum_attach F]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_attach F]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [v.2, w.2]
  refine ⟨μ₀, hμ₀_prob, fun x hx => by simp [μ₀, hx], fun μ' hμ' => ?_⟩
  let f' : {x // x ∈ F} → ℝ := fun x => μ' x.1
  have hf'_mem : f' ∈ S_simp := by
    refine ⟨fun x => hμ'.1 x.1 x.2, ?_⟩
    simpa [f'] using (Finset.sum_attach F μ').trans hμ'.2
  have hle : Efn f₀ ≤ Efn f' := hf₀_min hf'_mem
  rw [hE_eq f₀] at hle
  have hE' : Efn f' = treeEnergy F r μ' := by
    unfold Efn treeEnergy
    rw [← Finset.sum_attach F]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_attach F]
    rfl
  rw [hE'] at hle
  exact hle

private lemma treeCapacity_eq_inv_of_minimizer {α : Type*}
    (F : Finset α) (r : α → α → ℕ) (μ : α → ℝ)
    (hμ : IsProbOn F μ) (hmin : ∀ μ', IsProbOn F μ' → treeEnergy F r μ ≤ treeEnergy F r μ') :
    treeCapacity F r = (treeEnergy F r μ)⁻¹ := by
  unfold treeCapacity
  congr 1
  apply le_antisymm
  · refine csInf_le ⟨1, ?_⟩ ⟨μ, hμ, rfl⟩
    rintro E ⟨μ', hμ', rfl⟩
    exact one_le_treeEnergy F r μ' hμ'
  · refine le_csInf ⟨treeEnergy F r μ, μ, hμ, rfl⟩ ?_
    rintro E ⟨μ', hμ', rfl⟩
    exact hmin μ' hμ'

private lemma treeCapacity_pos {α : Type*} [DecidableEq α]
    (F : Finset α) (hF : F.Nonempty) (r : α → α → ℕ) :
    0 < treeCapacity F r := by
  obtain ⟨μ, hμ, _, hmin⟩ := exists_energy_minimizer F hF r
  rw [treeCapacity_eq_inv_of_minimizer F r μ hμ hmin]
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_treeEnergy F r μ hμ))

private lemma inv_treeCapacity_le {α : Type*} [DecidableEq α]
    (F : Finset α) (hF : F.Nonempty) (r : α → α → ℕ) (μ : α → ℝ) (hμ : IsProbOn F μ) :
    (treeCapacity F r)⁻¹ ≤ treeEnergy F r μ := by
  obtain ⟨μ₀, hμ₀, _, hmin⟩ := exists_energy_minimizer F hF r
  rw [treeCapacity_eq_inv_of_minimizer F r μ₀ hμ₀ hmin, inv_inv]
  exact hmin μ hμ

/-! ### Section 3: Step 2 — Potential Bound and Finite Capacity Integration -/

private lemma potential_le_energy_min (T : FiniteRootedTree) (σ : T.V → Bool)
    (μ : T.V → ℝ) (hμ : IsProbOn T.leaves μ)
    (hmin : ∀ μ', IsProbOn T.leaves μ' →
      treeEnergy T.leaves (testedCommonCount T σ) μ ≤
        treeEnergy T.leaves (testedCommonCount T σ) μ') :
    ∀ v ∈ T.leaves,
      ∑ w ∈ T.leaves, (2 : ℝ) ^ (testedCommonCount T σ v w) * μ w ≤
        treeEnergy T.leaves (testedCommonCount T σ) μ := by
  let b := testedCommonCount T σ
  let P : T.V → ℝ := fun v => ∑ w ∈ T.leaves, (2 : ℝ) ^ (b v w) * μ w
  have hb_symm : ∀ x y, b x y = b y x := testedCommonCount_symm T σ
  -- Step 1: First-variation inequality: if `μ w > 0`, then `P w ≤ P v` for all `v ∈ T.leaves`.
  have hvar : ∀ v ∈ T.leaves, ∀ w ∈ T.leaves, 0 < μ w → P w ≤ P v := by
    intro v hv w hw hμw
    by_cases hvw : v = w
    · rw [hvw]
    · by_contra hlt
      push Not at hlt
      let C : ℝ := (2 : ℝ) ^ (b v v) + (2 : ℝ) ^ (b w w) - 2 * (2 : ℝ) ^ (b v w)
      let ε : ℝ := P w - P v
      have hε : 0 < ε := sub_pos.mpr hlt
      let t : ℝ := min (μ w) (ε / (|C| + 1))
      have ht_pos : 0 < t := lt_min hμw (div_pos hε (by positivity))
      have ht_le_w : t ≤ μ w := min_le_left _ _
      have ht_le_eps : t ≤ ε / (|C| + 1) := min_le_right _ _
      let δ : T.V → ℝ := fun x => (if x = v then 1 else 0) - (if x = w then 1 else 0)
      let μt : T.V → ℝ := fun x => μ x + t * δ x
      have hμt_prob : IsProbOn T.leaves μt := by
        refine ⟨fun x hx => ?_, ?_⟩
        · simp only [μt, δ]
          by_cases hxv : x = v
          · subst hxv
            simp only [↓reduceIte, hvw, sub_zero, mul_one]
            linarith [hμ.1 x hx]
          · by_cases hxw : x = w
            · subst hxw
              simp only [hxv, ↓reduceIte, zero_sub, mul_neg, mul_one]
              linarith
            · simp only [hxv, hxw, ↓reduceIte, sub_self, mul_zero, add_zero]
              exact hμ.1 x hx
        · simp only [μt, Finset.sum_add_distrib, ← Finset.mul_sum, hμ.2]
          have hδ_sum : ∑ x ∈ T.leaves, δ x = 0 := by
            simp only [δ, Finset.sum_sub_distrib, Finset.sum_ite_eq', hv, hw, ↓reduceIte, sub_self]
          rw [hδ_sum, mul_zero, add_zero]
      have hdiff_nn : 0 ≤ treeEnergy T.leaves b μt - treeEnergy T.leaves b μ :=
        sub_nonneg.mpr (hmin μt hμt_prob)
      have hexpand :
          treeEnergy T.leaves b μt - treeEnergy T.leaves b μ =
            2 * t * (P v - P w) + t ^ 2 * C := by
        unfold treeEnergy
        have h1 :
            ∑ x ∈ T.leaves, ∑ y ∈ T.leaves, (2 : ℝ) ^ (b x y) * μt x * μt y -
              ∑ x ∈ T.leaves, ∑ y ∈ T.leaves, (2 : ℝ) ^ (b x y) * μ x * μ y =
            t * (∑ x ∈ T.leaves, ∑ y ∈ T.leaves, (2 : ℝ) ^ (b x y) * δ x * μ y) +
            t * (∑ x ∈ T.leaves, ∑ y ∈ T.leaves, (2 : ℝ) ^ (b x y) * μ x * δ y) +
            t ^ 2 * (∑ x ∈ T.leaves, ∑ y ∈ T.leaves, (2 : ℝ) ^ (b x y) * δ x * δ y) := by
          simp only [μt, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          ring
        rw [h1]
        have hlin1 :
            ∑ x ∈ T.leaves, ∑ y ∈ T.leaves, (2 : ℝ) ^ (b x y) * δ x * μ y = P v - P w := by
          have : ∀ x, ∑ y ∈ T.leaves, (2 : ℝ) ^ (b x y) * δ x * μ y = δ x * P x := by
            intro x; simp only [P, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          simp only [this, δ, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', hv, hw, ↓reduceIte]
        have hlin2 :
            ∑ x ∈ T.leaves, ∑ y ∈ T.leaves, (2 : ℝ) ^ (b x y) * μ x * δ y = P v - P w := by
          rw [Finset.sum_comm]
          have : ∑ y ∈ T.leaves, ∑ x ∈ T.leaves, (2 : ℝ) ^ (b x y) * μ x * δ y =
              ∑ y ∈ T.leaves, ∑ x ∈ T.leaves, (2 : ℝ) ^ (b y x) * δ y * μ x := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
            rw [hb_symm x y]; ring
          rw [this, hlin1]
        have hquad :
            ∑ x ∈ T.leaves, ∑ y ∈ T.leaves, (2 : ℝ) ^ (b x y) * δ x * δ y = C := by
          have hinner : ∀ x,
              ∑ y ∈ T.leaves, (2 : ℝ) ^ (b x y) * δ x * δ y =
                δ x * ((2 : ℝ) ^ (b x v) - (2 : ℝ) ^ (b x w)) := by
            intro x
            have : ∀ y, (2 : ℝ) ^ (b x y) * δ x * δ y = δ x * ((2 : ℝ) ^ (b x y) * δ y) := by
              intro y; ring
            simp_rw [this, ← Finset.mul_sum]
            congr 1
            simp only [δ, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
              Finset.sum_ite_eq', hv, hw, ↓reduceIte]
          simp only [hinner, δ, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', hv, hw, ↓reduceIte]
          simp only [C, hb_symm w v]; ring
        rw [hlin1, hlin2, hquad]
        ring
      rw [hexpand] at hdiff_nn
      have hdiv : 0 ≤ 2 * (P v - P w) + t * C := by nlinarith
      have htC : t * C ≤ t * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) ht_pos.le
      have hbound : t * |C| < ε := by
        have h1 : t * |C| ≤ (ε / (|C| + 1)) * |C| :=
          mul_le_mul_of_nonneg_right ht_le_eps (abs_nonneg C)
        have h2 : (ε / (|C| + 1)) * |C| < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < |C| + 1)]
          nlinarith
        exact lt_of_le_of_lt h1 h2
      linarith
  -- Step 2: Hence `P w = treeEnergy` for every `w ∈ T.leaves` with `0 < μ w`.
  have hsupp_eq : ∀ w ∈ T.leaves, 0 < μ w →
      P w = treeEnergy T.leaves b μ := by
    intro w hw hμw
    have hconst : ∀ y ∈ T.leaves, 0 < μ y → P y = P w := fun y hy hμy =>
      le_antisymm (hvar w hw y hy hμy) (hvar y hy w hw hμw)
    have hE : treeEnergy T.leaves b μ = ∑ y ∈ T.leaves, μ y * P y := by
      unfold treeEnergy
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [P, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hE]
    have hsum : ∑ y ∈ T.leaves, μ y * P y = ∑ y ∈ T.leaves, μ y * P w := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rcases eq_or_lt_of_le (hμ.1 y hy) with h0 | hpos
      · simp [← h0]
      · rw [hconst y hy hpos]
    rw [hsum, ← Finset.sum_mul, hμ.2, one_mul]
  -- Step 3: For every `v ∈ T.leaves`, pick the deepest positive-mass ancestor `u` of `v`
  -- and a leaf `w ∈ supp(μ)` below `u`, giving `P v ≤ P w = treeEnergy`.
  intro v hv
  let S_anc : Finset T.V :=
    Finset.univ.filter (fun u => T.IsAnc u v ∧ 0 < ∑ y ∈ T.leaves.filter (T.IsAnc u), μ y)
  have hroot_mem : T.root ∈ S_anc := by
    simp only [S_anc, mem_filter, mem_univ, true_and]
    refine ⟨isAnc_root T v, ?_⟩
    have hfilt : T.leaves.filter (T.IsAnc T.root) = T.leaves :=
      Finset.filter_true_of_mem fun y _ => isAnc_root T y
    rw [hfilt, hμ.2]
    norm_num
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image S_anc T.depth ⟨T.root, hroot_mem⟩
  have hu_anc_v : T.IsAnc u v := (mem_filter.mp hu_mem).2.1
  have hu_pos : 0 < ∑ y ∈ T.leaves.filter (T.IsAnc u), μ y := (mem_filter.mp hu_mem).2.2
  have hex_w : ∃ w ∈ T.leaves.filter (T.IsAnc u), 0 < μ w := by
    by_contra hno
    push Not at hno
    have hle : ∑ y ∈ T.leaves.filter (T.IsAnc u), μ y ≤ 0 :=
      Finset.sum_nonpos fun y hy => hno y hy
    linarith
  obtain ⟨w, hw_filt, hμw⟩ := hex_w
  rw [mem_filter] at hw_filt
  rcases hw_filt with ⟨hw_leaf, hu_anc_w⟩
  calc
    P v ≤ P w := by
      refine Finset.sum_le_sum fun y hy => ?_
      rcases eq_or_lt_of_le (hμ.1 y hy) with h0 | hμy
      · simp [← h0]
      · refine mul_le_mul_of_nonneg_right ?_ hμy.le
        have hb_le : b v y ≤ b w y := by
          apply Finset.card_le_card
          intro x hx
          simp only [testedCommon, mem_filter, mem_univ, true_and] at hx ⊢
          rcases hx with ⟨hx_ne, hx_v, hx_y, hx_f⟩
          refine ⟨hx_ne, ?_, hx_y, hx_f⟩
          rcases isAnc_total T hx_v hu_anc_v with hxu | hux
          · exact isAnc_trans T hxu hu_anc_w
          · -- Show `x ∈ S_anc`, hence `depth x ≤ depth u`, so `x = u`.
            have hx_in_S : x ∈ S_anc := by
              simp only [S_anc, mem_filter, mem_univ, true_and]
              refine ⟨hx_v, ?_⟩
              have hy_in : y ∈ T.leaves.filter (T.IsAnc x) := mem_filter.mpr ⟨hy, hx_y⟩
              exact lt_of_lt_of_le hμy
                (Finset.single_le_sum (fun z hz => hμ.1 z (mem_filter.mp hz).1) hy_in)
            have hle := hu_max x hx_in_S
            have hge := isAnc_depth_le T hux
            have hxu_eq : x = u := isAnc_same_depth_eq T hx_v hu_anc_v (le_antisymm hle hge)
            rw [hxu_eq]
            exact hu_anc_w
        exact pow_le_pow_right₀ (by norm_num) hb_le
    _ = treeEnergy T.leaves b μ := hsupp_eq w hw_leaf hμw

private lemma capacity_integration_finite (T : FiniteRootedTree)
    (α : (T.V → Bool) → ℝ) (hα : ∀ σ, 0 ≤ α σ) :
    ∑ σ : T.V → Bool, α σ * treeCapacity T.leaves (testedCommonCount T σ) ≤
      treeCapacity T.leaves T.commonDepth *
        Finset.sup' T.leaves T.hleaves_ne
          (fun v => ∑ σ : T.V → Bool, α σ * (2 : ℝ) ^ (T.skipCount σ v)) := by
  let L := T.leaves
  let κ : (T.V → Bool) → ℝ := fun σ => treeCapacity L (testedCommonCount T σ)
  have hκ_pos : ∀ σ, 0 < κ σ := fun σ => treeCapacity_pos L T.hleaves_ne _
  -- Choose a minimizer `μ_σ` for each skip configuration `σ`.
  choose μ hμ_prob _ hμ_min using fun σ =>
    exists_energy_minimizer L T.hleaves_ne (testedCommonCount T σ)
  have hκ_eq : ∀ σ, κ σ = (treeEnergy L (testedCommonCount T σ) (μ σ))⁻¹ :=
    fun σ => treeCapacity_eq_inv_of_minimizer L (testedCommonCount T σ) (μ σ) (hμ_prob σ) (hμ_min σ)
  have hpot : ∀ σ, ∀ v ∈ L,
      κ σ * ∑ w ∈ L, (2 : ℝ) ^ (testedCommonCount T σ v w) * μ σ w ≤ 1 := by
    intro σ v hv
    have hE_pos : 0 < treeEnergy L (testedCommonCount T σ) (μ σ) :=
      lt_of_lt_of_le zero_lt_one (one_le_treeEnergy L _ (μ σ) (hμ_prob σ))
    rw [hκ_eq σ]
    calc
      (treeEnergy L (testedCommonCount T σ) (μ σ))⁻¹ *
          ∑ w ∈ L, (2 : ℝ) ^ (testedCommonCount T σ v w) * μ σ w
          ≤ (treeEnergy L (testedCommonCount T σ) (μ σ))⁻¹ *
              treeEnergy L (testedCommonCount T σ) (μ σ) :=
        mul_le_mul_of_nonneg_left
          (potential_le_energy_min T σ (μ σ) (hμ_prob σ) (hμ_min σ) v hv)
          (inv_nonneg.mpr hE_pos.le)
      _ = 1 := inv_mul_cancel₀ hE_pos.ne'
  -- Define finite measure `νL` on `L`.
  let νL : T.V → ℝ := fun w => ∑ σ : T.V → Bool, α σ * κ σ * μ σ w
  have hνL_nn : ∀ w ∈ L, 0 ≤ νL w := fun w hw =>
    Finset.sum_nonneg fun σ _ =>
      mul_nonneg (mul_nonneg (hα σ) (hκ_pos σ).le) ((hμ_prob σ).1 w hw)
  let M : ℝ := ∑ w ∈ L, νL w
  have hM_eq : M = ∑ σ : T.V → Bool, α σ * κ σ := by
    simp only [M, νL]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum, (hμ_prob σ).2, mul_one]
  have hM_nn : 0 ≤ M := by
    rw [hM_eq]; exact Finset.sum_nonneg fun σ _ => mul_nonneg (hα σ) (hκ_pos σ).le
  let Smax : ℝ := Finset.sup' L T.hleaves_ne
    (fun v => ∑ σ : T.V → Bool, α σ * (2 : ℝ) ^ (T.skipCount σ v))
  have hSmax_nn : 0 ≤ Smax := by
    obtain ⟨v₀, hv₀⟩ := T.hleaves_ne
    exact le_trans
      (Finset.sum_nonneg fun σ _ => mul_nonneg (hα σ) (by positivity))
      (Finset.le_sup' (f := fun v => ∑ σ : T.V → Bool, α σ * (2 : ℝ) ^ (T.skipCount σ v)) hv₀)
  -- Pointwise potential bound for `νL`.
  have hνL_pot : ∀ v ∈ L, ∑ w ∈ L, (2 : ℝ) ^ (T.commonDepth v w) * νL w ≤ Smax := by
    intro v hv
    calc
      ∑ w ∈ L, (2 : ℝ) ^ (T.commonDepth v w) * νL w
          = ∑ σ : T.V → Bool, α σ * κ σ *
              ∑ w ∈ L, (2 : ℝ) ^ (T.commonDepth v w) * μ σ w := by
        simp only [νL, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        refine Finset.sum_congr rfl fun w _ => by ring
      _ ≤ ∑ σ : T.V → Bool, α σ * κ σ *
              ∑ w ∈ L, (2 : ℝ) ^ (testedCommonCount T σ v w + T.skipCount σ v) * μ σ w := by
        refine Finset.sum_le_sum fun σ _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw =>
            mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num)
                (commonDepth_le_testedCommonCount_add_skipCount T σ v w))
              ((hμ_prob σ).1 w hw))
            (mul_nonneg (hα σ) (hκ_pos σ).le)
      _ = ∑ σ : T.V → Bool, (α σ * (2 : ℝ) ^ (T.skipCount σ v)) *
              (κ σ * ∑ w ∈ L, (2 : ℝ) ^ (testedCommonCount T σ v w) * μ σ w) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [pow_add]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      _ ≤ ∑ σ : T.V → Bool, (α σ * (2 : ℝ) ^ (T.skipCount σ v)) * 1 := by
        refine Finset.sum_le_sum fun σ _ =>
          mul_le_mul_of_nonneg_left (hpot σ v hv)
            (mul_nonneg (hα σ) (by positivity))
      _ = ∑ σ : T.V → Bool, α σ * (2 : ℝ) ^ (T.skipCount σ v) := by
        simp
      _ ≤ Smax :=
        Finset.le_sup' (f := fun v => ∑ σ : T.V → Bool, α σ * (2 : ℝ) ^ (T.skipCount σ v)) hv
  -- Integrate against `νL`.
  have hE_le : treeEnergy L T.commonDepth νL ≤ M * Smax := by
    unfold treeEnergy
    calc
      ∑ v ∈ L, ∑ w ∈ L, (2 : ℝ) ^ (T.commonDepth v w) * νL v * νL w
          = ∑ v ∈ L, νL v * ∑ w ∈ L, (2 : ℝ) ^ (T.commonDepth v w) * νL w := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      _ ≤ ∑ v ∈ L, νL v * Smax :=
        Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hνL_pot v hv) (hνL_nn v hv)
      _ = M * Smax := by rw [← Finset.sum_mul]
  rw [← hM_eq]
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · rw [← hM0]
    exact mul_nonneg (treeCapacity_pos L T.hleaves_ne T.commonDepth).le hSmax_nn
  · let μn : T.V → ℝ := fun w => νL w / M
    have hμn_prob : IsProbOn L μn := by
      refine ⟨fun w hw => div_nonneg (hνL_nn w hw) hMpos.le, ?_⟩
      simp only [μn, ← Finset.sum_div]
      exact div_self hMpos.ne'
    have hcap_le := inv_treeCapacity_le L T.hleaves_ne T.commonDepth μn hμn_prob
    have hE_scale : treeEnergy L T.commonDepth μn = treeEnergy L T.commonDepth νL / M ^ 2 := by
      unfold treeEnergy
      simp only [μn, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [hE_scale] at hcap_le
    have hcap_pos : 0 < treeCapacity L T.commonDepth :=
      treeCapacity_pos L T.hleaves_ne T.commonDepth
    have h1 : M ^ 2 * (treeCapacity L T.commonDepth)⁻¹ ≤ M * Smax := by
      calc
        M ^ 2 * (treeCapacity L T.commonDepth)⁻¹
            ≤ M ^ 2 * (treeEnergy L T.commonDepth νL / M ^ 2) :=
          mul_le_mul_of_nonneg_left hcap_le (sq_nonneg M)
        _ = treeEnergy L T.commonDepth νL := by
          field_simp [hMpos.ne']
        _ ≤ M * Smax := hE_le
    have h2 : M * (treeCapacity L T.commonDepth)⁻¹ ≤ Smax := by nlinarith
    calc
      M = (treeCapacity L T.commonDepth) * (M * (treeCapacity L T.commonDepth)⁻¹) := by
        field_simp [hcap_pos.ne']
      _ ≤ treeCapacity L T.commonDepth * Smax :=
        mul_le_mul_of_nonneg_left h2 hcap_pos.le

/-! ### Section 4: Step 1a — Conductance Recursion `gVal` and `gVal root ≤ 2 κ_σ` -/

/-- `u` has at least one descendant in `T.leaves`. -/
private def hasLeaf (T : FiniteRootedTree) (u : T.V) : Prop :=
  ∃ v ∈ T.leaves, T.IsAnc u v

/-- Maximum depth of any vertex in `T`. -/
private def maxDepth (T : FiniteRootedTree) : ℕ :=
  Finset.univ.sup T.depth

private lemma depth_le_maxDepth (T : FiniteRootedTree) (u : T.V) :
    T.depth u ≤ maxDepth T :=
  Finset.le_sup (f := T.depth) (Finset.mem_univ u)

/-- Active children of `u`: nonroot children that lead to at least one leaf in `T.leaves`. -/
private def activeChildren (T : FiniteRootedTree) (u : T.V) : Finset T.V :=
  Finset.univ.filter (fun c => c ≠ T.root ∧ T.parent c = u ∧ hasLeaf T c)

/-- Leaves of `T` in the subtree rooted at `u`. -/
private def leavesBelow (T : FiniteRootedTree) (u : T.V) : Finset T.V :=
  T.leaves.filter (T.IsAnc u)

private lemma hasLeaf_root (T : FiniteRootedTree) : hasLeaf T T.root := by
  obtain ⟨v, hv⟩ := T.hleaves_ne
  exact ⟨v, hv, isAnc_root T v⟩

private lemma activeChildren_nonempty (T : FiniteRootedTree) {u : T.V}
    (hu : hasLeaf T u) (hnl : u ∉ T.leaves) :
    (activeChildren T u).Nonempty := by
  rcases hu with ⟨v, hv_leaf, huv⟩
  rcases (isAnc_iff_eq_or_exists_child T).mp huv with rfl | ⟨c, hc_ne, hc_par, hcv⟩
  · exact absurd hv_leaf hnl
  · exact ⟨c, mem_filter.mpr ⟨mem_univ _, hc_ne, hc_par, v, hv_leaf, hcv⟩⟩

private lemma activeChild_depth_lt (T : FiniteRootedTree) {u c : T.V}
    (hc : c ∈ activeChildren T u) :
    maxDepth T - T.depth c < maxDepth T - T.depth u := by
  rw [activeChildren, mem_filter] at hc
  have hp := T.hdepth_parent c hc.2.1
  rw [hc.2.2.1] at hp
  have hle := depth_le_maxDepth T c
  omega

/-- Recursive conductance `g(u)` from leaves up to root. -/
private def gVal (T : FiniteRootedTree) (σ : T.V → Bool) (u : T.V) : ℝ :=
  if u ∈ T.leaves then 1
  else
    ∑ c ∈ activeChildren T u,
      if _ : maxDepth T - T.depth c < maxDepth T - T.depth u then
        if σ c = true then gVal T σ c
        else gVal T σ c / (2 + gVal T σ c)
      else 0
termination_by maxDepth T - T.depth u

private lemma gVal_of_mem_leaves (T : FiniteRootedTree) (σ : T.V → Bool)
    {u : T.V} (hu : u ∈ T.leaves) : gVal T σ u = 1 := by
  rw [gVal]; simp [hu]

private lemma gVal_of_not_mem_leaves (T : FiniteRootedTree) (σ : T.V → Bool)
    {u : T.V} (hu : u ∉ T.leaves) :
    gVal T σ u =
      ∑ c ∈ activeChildren T u,
        if σ c = true then gVal T σ c else gVal T σ c / (2 + gVal T σ c) := by
  rw [gVal]
  simp only [hu, ↓reduceIte]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp [activeChild_depth_lt T hc]

private lemma gVal_of_not_hasLeaf (T : FiniteRootedTree) (σ : T.V → Bool)
    {u : T.V} (hu : ¬ hasLeaf T u) : gVal T σ u = 0 := by
  have hnl : u ∉ T.leaves := fun h => hu ⟨u, h, isAnc_refl T u⟩
  rw [gVal_of_not_mem_leaves T σ hnl]
  have hempty : activeChildren T u = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [activeChildren, mem_filter] at hc
    rcases hc.2.2.2 with ⟨v, hv, hcv⟩
    exact hu ⟨v, hv, isAnc_trans T (hc.2.2.1 ▸ isAnc_parent T hc.2.1) hcv⟩
  rw [hempty, Finset.sum_empty]

private lemma gVal_pos_of_hasLeaf (T : FiniteRootedTree) (σ : T.V → Bool) :
    ∀ n : ℕ, ∀ u : T.V, maxDepth T - T.depth u = n → hasLeaf T u → 0 < gVal T σ u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hu
    by_cases hl : u ∈ T.leaves
    · rw [gVal_of_mem_leaves T σ hl]; norm_num
    · rw [gVal_of_not_mem_leaves T σ hl]
      have hne := activeChildren_nonempty T hu hl
      refine Finset.sum_pos (fun c hc => ?_) hne
      have hlt : maxDepth T - T.depth c < n := hn ▸ activeChild_depth_lt T hc
      have hc_hl : hasLeaf T c := (mem_filter.mp hc).2.2.2
      have hpos := ih (maxDepth T - T.depth c) hlt c rfl hc_hl
      split_ifs
      · exact hpos
      · positivity

private lemma gVal_nonneg (T : FiniteRootedTree) (σ : T.V → Bool) (u : T.V) :
    0 ≤ gVal T σ u := by
  by_cases hu : hasLeaf T u
  · exact (gVal_pos_of_hasLeaf T σ _ u rfl hu).le
  · rw [gVal_of_not_hasLeaf T σ hu]

/-- Number of tested vertices strictly below `u` on the path from `u` to `x`. -/
private def testedRelCount (T : FiniteRootedTree) (σ : T.V → Bool) (u x : T.V) : ℕ :=
  (Finset.univ.filter (fun y => y ≠ u ∧ T.IsAnc u y ∧ T.IsAnc y x ∧ σ y = false)).card

/-- Modified energy on the subtree rooted at `u` (counting tests strictly below `u`,
plus terminal leaf penalty `∑_{v ∈ L_u} 2^{b_rel(u,v)} μ(v)^2`). -/
private def modEnergy (T : FiniteRootedTree) (σ : T.V → Bool) (u : T.V) (μ : T.V → ℝ) : ℝ :=
  (∑ x ∈ Finset.univ.filter (fun x => x ≠ u ∧ T.IsAnc u x ∧ σ x = false),
      (2 : ℝ) ^ (testedRelCount T σ u x - 1) *
        (∑ v ∈ (leavesBelow T u).filter (T.IsAnc x), μ v) ^ 2) +
  ∑ v ∈ leavesBelow T u, (2 : ℝ) ^ (testedRelCount T σ u v) * (μ v) ^ 2

private lemma testedRelCount_root (T : FiniteRootedTree) (σ : T.V → Bool) (x : T.V) :
    testedRelCount T σ T.root x = testedCount T σ x := by
  unfold testedRelCount testedCount testedAnc
  congr 1; ext y
  simp [isAnc_root]

private lemma testedRelCount_of_child (T : FiniteRootedTree) (σ : T.V → Bool)
    {u c x : T.V} (hc_ne : c ≠ T.root) (hc_par : T.parent c = u) (hcx : T.IsAnc c x) :
    testedRelCount T σ u x =
      testedRelCount T σ c x + if σ c = false then 1 else 0 := by
  unfold testedRelCount
  have hu_anc_c : T.IsAnc u c := hc_par ▸ isAnc_parent T hc_ne
  have hset :
      Finset.univ.filter (fun y => y ≠ u ∧ T.IsAnc u y ∧ T.IsAnc y x ∧ σ y = false) =
        Finset.univ.filter (fun y => y ≠ c ∧ T.IsAnc c y ∧ T.IsAnc y x ∧ σ y = false) ∪
          (if σ c = false then {c} else ∅) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨hyu, huy, hyx, hyf⟩
      by_cases hyc : y = c
      · right; subst hyc; simp [hyf]
      · left
        refine ⟨hyc, ?_, hyx, hyf⟩
        rcases (isAnc_iff_eq_or_exists_child T).mp huy with rfl | ⟨c', hc'_ne, hc'_par, hc'_y⟩
        · exact absurd rfl hyu
        · have hc_eq : c' = c :=
            child_isAnc_unique T hc'_ne hc'_par (isAnc_trans T hc'_y hyx) hc_ne hc_par hcx
          exact hc_eq ▸ hc'_y
    · rintro (⟨hyc, hcy, hyx, hyf⟩ | hmem)
      · refine ⟨?_, isAnc_trans T hu_anc_c hcy, hyx, hyf⟩
        intro hyu
        have huc : T.IsAnc c u := hyu ▸ hcy
        have heq := isAnc_antisymm T hu_anc_c huc
        exact hyc (hyu.trans heq)
      · split_ifs at hmem with hσc
        · rw [mem_singleton] at hmem
          have hcu : c ≠ u := by
            intro heq
            have hp := T.hdepth_parent c hc_ne
            rw [hc_par, heq] at hp
            omega
          rw [hmem]
          exact ⟨hcu, hu_anc_c, hcx, hσc⟩
        · simp at hmem
  rw [hset]
  split_ifs with hσc
  · rw [Finset.card_union_of_disjoint]
    · simp
    · simp only [Finset.disjoint_singleton_right, mem_filter, mem_univ, true_and]
      intro h; exact h.1 rfl
  · simp

private lemma testedRelCount_pos_of_tested (T : FiniteRootedTree) (σ : T.V → Bool)
    {u x : T.V} (hxu : x ≠ u) (hux : T.IsAnc u x) (hσ : σ x = false) :
    1 ≤ testedRelCount T σ u x := by
  unfold testedRelCount
  refine Finset.card_pos.mpr ⟨x, ?_⟩
  simp [hxu, hux, isAnc_refl, hσ]

private lemma exists_modEnergy_witness (T : FiniteRootedTree) (σ : T.V → Bool) :
    ∀ n : ℕ, ∀ u : T.V, maxDepth T - T.depth u = n → hasLeaf T u →
      ∃ μ : T.V → ℝ,
        IsProbOn (leavesBelow T u) μ ∧
        (∀ v, v ∉ leavesBelow T u → μ v = 0) ∧
        modEnergy T σ u μ = (gVal T σ u)⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hu
    by_cases hl : u ∈ T.leaves
    · -- Base case: `u` is a leaf.
      have hLu : leavesBelow T u = {u} := by
        ext v
        simp only [leavesBelow, mem_filter, mem_singleton]
        constructor
        · rintro ⟨_, huv⟩
          rcases (isAnc_iff_eq_or_exists_child T).mp huv with huv' | ⟨c, hc_ne, hc_par, _⟩
          · exact huv'.symm
          · exact absurd hc_par (T.hleaves_no_child u hl c hc_ne)
        · intro hvu
          rw [hvu]
          exact ⟨hl, isAnc_refl T u⟩
      refine ⟨fun v => if v = u then 1 else 0, ?_, ?_, ?_⟩
      · refine ⟨fun v _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
        rw [hLu]; simp
      · intro v hv
        rw [hLu, mem_singleton] at hv
        simp [hv]
      · rw [gVal_of_mem_leaves T σ hl, inv_one]
        unfold modEnergy
        have hempty : Finset.univ.filter (fun x => x ≠ u ∧ T.IsAnc u x ∧ σ x = false) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx
          rcases (isAnc_iff_eq_or_exists_child T).mp hx.2.1 with rfl | ⟨c, hc_ne, hc_par, _⟩
          · exact hx.1 rfl
          · exact absurd hc_par (T.hleaves_no_child u hl c hc_ne)
        have hrel0 : testedRelCount T σ u u = 0 := by
          unfold testedRelCount
          have h0 : Finset.univ.filter (fun y => y ≠ u ∧ T.IsAnc u y ∧ T.IsAnc y u ∧ σ y = false) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro y hy
            simp only [mem_filter, mem_univ, true_and] at hy
            exact hy.1 (isAnc_antisymm T hy.2.2.1 hy.2.1)
          rw [h0, Finset.card_empty]
        rw [hempty, Finset.sum_empty, zero_add, hLu, Finset.sum_singleton, hrel0]
        simp
    · -- Inductive step: `u ∉ T.leaves`, `hasLeaf T u`.
      have hgu_pos : 0 < gVal T σ u := gVal_pos_of_hasLeaf T σ n u hn hu
      have hch_ih : ∀ c ∈ activeChildren T u,
          ∃ μc : T.V → ℝ,
            IsProbOn (leavesBelow T c) μc ∧
            (∀ v, v ∉ leavesBelow T c → μc v = 0) ∧
            modEnergy T σ c μc = (gVal T σ c)⁻¹ := by
        intro c hc
        exact ih (maxDepth T - T.depth c) (hn ▸ activeChild_depth_lt T hc) c rfl
          (mem_filter.mp hc).2.2.2
      choose μc hμc_prob hμc_zero hμc_mod using hch_ih
      -- Define child weights `q c = w c / gVal u`.
      let w : T.V → ℝ := fun c =>
        if σ c = true then gVal T σ c else gVal T σ c / (2 + gVal T σ c)
      have hsum_w : ∑ c ∈ activeChildren T u, w c = gVal T σ u :=
        (gVal_of_not_mem_leaves T σ hl).symm
      let q : T.V → ℝ := fun c => w c / gVal T σ u
      have hq_nn : ∀ c ∈ activeChildren T u, 0 ≤ q c := by
        intro c hc
        have hgc : 0 ≤ gVal T σ c := gVal_nonneg T σ c
        have hw : 0 ≤ w c := by
          simp only [w]; split_ifs <;> positivity
        exact div_nonneg hw hgu_pos.le
      -- Disjoint partition `leavesBelow T u = ⨆ c ∈ activeChildren T u, leavesBelow T c`.
      have hdisj : Set.PairwiseDisjoint (activeChildren T u : Set T.V) (leavesBelow T) := by
        intro c₁ hc₁ c₂ hc₂ hne
        show Disjoint (leavesBelow T c₁) (leavesBelow T c₂)
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        rw [Finset.mem_coe, activeChildren, mem_filter] at hc₁ hc₂
        rw [leavesBelow, mem_filter] at hv₁ hv₂
        exact hne (child_isAnc_unique T hc₁.2.1 hc₁.2.2.1 hv₁.2 hc₂.2.1 hc₂.2.2.1 hv₂.2)
      have hbiUnion : (activeChildren T u).biUnion (leavesBelow T) = leavesBelow T u := by
        ext v
        simp only [Finset.mem_biUnion, leavesBelow, activeChildren, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨c, ⟨hc_ne, hc_par, _⟩, hv_leaf, hcv⟩
          exact ⟨hv_leaf, isAnc_trans T (hc_par ▸ isAnc_parent T hc_ne) hcv⟩
        · rintro ⟨hv_leaf, huv⟩
          rcases (isAnc_iff_eq_or_exists_child T).mp huv with rfl | ⟨c, hc_ne, hc_par, hcv⟩
          · exact absurd hv_leaf hl
          · exact ⟨c, ⟨hc_ne, hc_par, v, hv_leaf, hcv⟩, hv_leaf, hcv⟩
      -- Construct `μ` by combining `q c * μc c`.
      let μ : T.V → ℝ := fun v =>
        ∑ c ∈ (activeChildren T u).attach, q c.1 * μc c.1 c.2 v
      have hμ_on_child : ∀ c (hc : c ∈ activeChildren T u), ∀ v ∈ leavesBelow T c,
          μ v = q c * μc c hc v := by
        intro c hc v hv
        simp only [μ]
        rw [Finset.sum_eq_single ⟨c, hc⟩]
        · intro c' _ hne
          have hv_not : v ∉ leavesBelow T c'.1 := by
            have hd := hdisj c'.2 hc (fun heq => hne (Subtype.ext heq))
            exact Finset.disjoint_right.mp hd hv
          rw [hμc_zero c'.1 c'.2 v hv_not, mul_zero]
        · intro h; exact absurd (Finset.mem_attach _ ⟨c, hc⟩) h
      have hμ_zero_out : ∀ v, v ∉ leavesBelow T u → μ v = 0 := by
        intro v hv
        simp only [μ]
        refine Finset.sum_eq_zero fun c _ => ?_
        have hv' : v ∉ leavesBelow T c.1 := by
          intro hmem
          exact hv (hbiUnion ▸ Finset.mem_biUnion.mpr ⟨c.1, c.2, hmem⟩)
        rw [hμc_zero c.1 c.2 v hv', mul_zero]
      have hμ_prob : IsProbOn (leavesBelow T u) μ := by
        refine ⟨fun v hv => ?_, ?_⟩
        · rw [← hbiUnion, Finset.mem_biUnion] at hv
          rcases hv with ⟨c, hc, hvc⟩
          rw [hμ_on_child c hc v hvc]
          exact mul_nonneg (hq_nn c hc) ((hμc_prob c hc).1 v hvc)
        · rw [← hbiUnion, Finset.sum_biUnion hdisj]
          calc
            ∑ c ∈ activeChildren T u, ∑ v ∈ leavesBelow T c, μ v
                = ∑ c ∈ activeChildren T u, q c := by
              refine Finset.sum_congr rfl fun c hc => ?_
              have h1 : ∑ v ∈ leavesBelow T c, μ v = ∑ v ∈ leavesBelow T c, q c * μc c hc v :=
                Finset.sum_congr rfl fun v hv => hμ_on_child c hc v hv
              rw [h1, ← Finset.mul_sum, (hμc_prob c hc).2, mul_one]
            _ = 1 := by
              simp only [q, ← Finset.sum_div, hsum_w]
              exact div_self hgu_pos.ne'
      -- Evaluate `modEnergy T σ u μ` by splitting over `c ∈ activeChildren T u`.
      -- Helper: for any `c ∈ activeChildren u` and `x` with `IsAnc c x`, mass under `x` is `q c * mass_c x`.
      have hmass_child : ∀ c (hc : c ∈ activeChildren T u) (x : T.V), T.IsAnc c x →
          ∑ v ∈ (leavesBelow T u).filter (T.IsAnc x), μ v =
            q c * ∑ v ∈ (leavesBelow T c).filter (T.IsAnc x), μc c hc v := by
        intro c hc x hcx
        have hfilt_eq :
            (leavesBelow T u).filter (T.IsAnc x) = (leavesBelow T c).filter (T.IsAnc x) := by
          ext v
          simp only [leavesBelow, mem_filter]
          constructor
          · rintro ⟨⟨hvl, _⟩, hxv⟩
            exact ⟨⟨hvl, isAnc_trans T hcx hxv⟩, hxv⟩
          · rintro ⟨⟨hvl, _⟩, hxv⟩
            have hc' := (mem_filter.mp hc).2
            exact ⟨⟨hvl, isAnc_trans T (hc'.2.1 ▸ isAnc_parent T hc'.1) (isAnc_trans T hcx hxv)⟩, hxv⟩
        rw [hfilt_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => hμ_on_child c hc v (mem_filter.mp hv).1
      -- Helper: any `x` with `x ≠ u ∧ IsAnc u x` either lies below a unique `c ∈ activeChildren u`,
      -- or has `(leavesBelow T u).filter (IsAnc x) = ∅`.
      let T_all := Finset.univ.filter (fun x => x ≠ u ∧ T.IsAnc u x ∧ σ x = false)
      let T_ch : T.V → Finset T.V := fun c =>
        Finset.univ.filter (fun x => T.IsAnc c x ∧ σ x = false)
      have hT_disj : Set.PairwiseDisjoint (activeChildren T u : Set T.V) T_ch := by
        intro c₁ hc₁ c₂ hc₂ hne
        show Disjoint (T_ch c₁) (T_ch c₂)
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_coe, activeChildren, mem_filter] at hc₁ hc₂
        simp only [T_ch, mem_filter, mem_univ, true_and] at hx₁ hx₂
        exact hne (child_isAnc_unique T hc₁.2.1 hc₁.2.2.1 hx₁.1 hc₂.2.1 hc₂.2.2.1 hx₂.1)
      have hT_sub : (activeChildren T u).biUnion T_ch ⊆ T_all := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨c, hc, hxc⟩
        rw [activeChildren, mem_filter] at hc
        simp only [T_ch, T_all, mem_filter, mem_univ, true_and] at hxc ⊢
        have hu_c : T.IsAnc u c := hc.2.2.1 ▸ isAnc_parent T hc.2.1
        have hux := isAnc_trans T hu_c hxc.1
        have hxu : x ≠ u := by
          intro rfl
          have heq := isAnc_antisymm T hu_c hxc.1
          have hp := T.hdepth_parent c hc.2.1
          rw [hc.2.2.1, ← heq] at hp
          omega
        exact ⟨hxu, hux, hxc.2⟩
      have hT_sum :
          ∑ x ∈ T_all, (2 : ℝ) ^ (testedRelCount T σ u x - 1) *
              (∑ v ∈ (leavesBelow T u).filter (T.IsAnc x), μ v) ^ 2 =
            ∑ c ∈ activeChildren T u,
              ∑ x ∈ T_ch c, (2 : ℝ) ^ (testedRelCount T σ u x - 1) *
                (∑ v ∈ (leavesBelow T u).filter (T.IsAnc x), μ v) ^ 2 := by
        rw [← Finset.sum_biUnion hT_disj]
        symm
        refine Finset.sum_subset hT_sub fun x hx hnot => ?_
        -- If `x ∈ T_all` is not in any `T_ch c`, then `(leavesBelow T u).filter (IsAnc x) = ∅`.
        have hempty : (leavesBelow T u).filter (T.IsAnc x) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          rw [mem_filter] at hv
          have hx' := (mem_filter.mp hx).2
          rcases (isAnc_iff_eq_or_exists_child T).mp hx'.2.1 with rfl | ⟨c, hc_ne, hc_par, hcx⟩
          · exact hx'.1 rfl
          · have hc_act : c ∈ activeChildren T u := by
              rw [activeChildren, mem_filter]
              exact ⟨mem_univ _, hc_ne, hc_par, v, (mem_filter.mp hv.1).1, isAnc_trans T hcx hv.2⟩
            exact hnot (Finset.mem_biUnion.mpr
              ⟨c, hc_act, mem_filter.mpr ⟨mem_univ _, hcx, hx'.2.2⟩⟩)
        rw [hempty, Finset.sum_empty, zero_pow two_ne_zero, mul_zero]
      have hL_sum :
          ∑ v ∈ leavesBelow T u, (2 : ℝ) ^ (testedRelCount T σ u v) * (μ v) ^ 2 =
            ∑ c ∈ activeChildren T u,
              ∑ v ∈ leavesBelow T c, (2 : ℝ) ^ (testedRelCount T σ u v) * (μ v) ^ 2 := by
        rw [← hbiUnion, Finset.sum_biUnion hdisj]
      have hmod_eq : modEnergy T σ u μ = (gVal T σ u)⁻¹ := by
        unfold modEnergy
        rw [hT_sum, hL_sum, ← Finset.sum_add_distrib]
        have hper_child : ∀ c ∈ activeChildren T u,
            (∑ x ∈ T_ch c, (2 : ℝ) ^ (testedRelCount T σ u x - 1) *
                (∑ v ∈ (leavesBelow T u).filter (T.IsAnc x), μ v) ^ 2) +
              (∑ v ∈ leavesBelow T c, (2 : ℝ) ^ (testedRelCount T σ u v) * (μ v) ^ 2) =
            w c / (gVal T σ u) ^ 2 := by
          intro c hc
          have hc_info := (mem_filter.mp hc).2
          have hc_ne : c ≠ T.root := hc_info.1
          have hc_par : T.parent c = u := hc_info.2.1
          have hgc_pos : 0 < gVal T σ c :=
            gVal_pos_of_hasLeaf T σ _ c rfl hc_info.2.2
          cases hσc : σ c
          · -- Case `σ c = false` (child `c` is tested).
            have hTch_split :
                T_ch c = insert c (Finset.univ.filter (fun x => x ≠ c ∧ T.IsAnc c x ∧ σ x = false)) := by
              ext x
              simp only [T_ch, mem_insert, mem_filter, mem_univ, true_and]
              constructor
              · rintro ⟨hcx, hxf⟩
                by_cases hxc : x = c
                · left; exact hxc
                · right; exact ⟨hxc, hcx, hxf⟩
              · rintro (hxc | ⟨_, hcx, hxf⟩)
                · rw [hxc]; exact ⟨isAnc_refl T c, hσc⟩
                · exact ⟨hcx, hxf⟩
            have hc_not_in : c ∉ Finset.univ.filter (fun x => x ≠ c ∧ T.IsAnc c x ∧ σ x = false) := by
              simp
            rw [hTch_split, Finset.sum_insert hc_not_in]
            -- Term at `x = c`:
            have hc_term :
                (2 : ℝ) ^ (testedRelCount T σ u c - 1) *
                  (∑ v ∈ (leavesBelow T u).filter (T.IsAnc c), μ v) ^ 2 = (q c) ^ 2 := by
              have hrc : testedRelCount T σ u c = 1 := by
                rw [testedRelCount_of_child T σ hc_ne hc_par (isAnc_refl T c)]
                simp only [hσc, ↓reduceIte]
                have h0 : testedRelCount T σ c c = 0 := by
                  unfold testedRelCount
                  have he : Finset.univ.filter (fun y => y ≠ c ∧ T.IsAnc c y ∧ T.IsAnc y c ∧ σ y = false) = ∅ := by
                    rw [Finset.eq_empty_iff_forall_notMem]
                    intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
                    exact hy.1 (isAnc_antisymm T hy.2.2.1 hy.2.1)
                  rw [he, Finset.card_empty]
                rw [h0]
              rw [hrc, Nat.sub_self, pow_zero, one_mul, hmass_child c hc c (isAnc_refl T c)]
              have hfilt : (leavesBelow T c).filter (T.IsAnc c) = leavesBelow T c :=
                Finset.filter_true_of_mem fun v hv => (mem_filter.mp hv).2
              rw [hfilt, (hμc_prob c hc).2, mul_one]
            -- Terms strictly below `c`:
            have hdeep_T :
                ∑ x ∈ Finset.univ.filter (fun x => x ≠ c ∧ T.IsAnc c x ∧ σ x = false),
                    (2 : ℝ) ^ (testedRelCount T σ u x - 1) *
                      (∑ v ∈ (leavesBelow T u).filter (T.IsAnc x), μ v) ^ 2 =
                  2 * (q c) ^ 2 *
                    ∑ x ∈ Finset.univ.filter (fun x => x ≠ c ∧ T.IsAnc c x ∧ σ x = false),
                      (2 : ℝ) ^ (testedRelCount T σ c x - 1) *
                        (∑ v ∈ (leavesBelow T c).filter (T.IsAnc x), μc c hc v) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x hx => ?_
              simp only [mem_filter, mem_univ, true_and] at hx
              rw [testedRelCount_of_child T σ hc_ne hc_par hx.2.1]
              simp only [hσc, ↓reduceIte]
              have hpos := testedRelCount_pos_of_tested T σ hx.1 hx.2.1 hx.2.2
              have hsub : testedRelCount T σ c x + 1 - 1 = (testedRelCount T σ c x - 1) + 1 := by omega
              rw [hsub, pow_succ, hmass_child c hc x hx.2.1]
              ring
            have hdeep_L :
                ∑ v ∈ leavesBelow T c, (2 : ℝ) ^ (testedRelCount T σ u v) * (μ v) ^ 2 =
                  2 * (q c) ^ 2 *
                    ∑ v ∈ leavesBelow T c, (2 : ℝ) ^ (testedRelCount T σ c v) * (μc c hc v) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [testedRelCount_of_child T σ hc_ne hc_par (mem_filter.mp hv).2]
              simp only [hσc, ↓reduceIte]
              rw [pow_succ, hμ_on_child c hc v hv]
              ring
            rw [hc_term, hdeep_T, hdeep_L]
            have hcombine :
                (q c) ^ 2 +
                  2 * (q c) ^ 2 *
                    (∑ x ∈ Finset.univ.filter (fun x => x ≠ c ∧ T.IsAnc c x ∧ σ x = false),
                      (2 : ℝ) ^ (testedRelCount T σ c x - 1) *
                        (∑ v ∈ (leavesBelow T c).filter (T.IsAnc x), μc c hc v) ^ 2) +
                  2 * (q c) ^ 2 *
                    (∑ v ∈ leavesBelow T c, (2 : ℝ) ^ (testedRelCount T σ c v) * (μc c hc v) ^ 2) =
                  (q c) ^ 2 * (1 + 2 * modEnergy T σ c (μc c hc)) := by
              unfold modEnergy; ring
            rw [hcombine, hμc_mod c hc]
            simp only [q, w, hσc, Bool.false_eq_true, ↓reduceIte]
            have hden : (2 : ℝ) + gVal T σ c ≠ 0 := by linarith
            field_simp [hgc_pos.ne', hgu_pos.ne', hden]
            ring
          · -- Case `σ c = true` (child `c` is skipped).
            have hTch_eq :
                T_ch c = Finset.univ.filter (fun x => x ≠ c ∧ T.IsAnc c x ∧ σ x = false) := by
              ext x
              simp only [T_ch, mem_filter, mem_univ, true_and]
              constructor
              · rintro ⟨hcx, hxf⟩
                refine ⟨?_, hcx, hxf⟩
                intro rfl; rw [hσc] at hxf; exact Bool.noConfusion hxf
              · rintro ⟨_, hcx, hxf⟩; exact ⟨hcx, hxf⟩
            rw [hTch_eq]
            have hdeep_T :
                ∑ x ∈ Finset.univ.filter (fun x => x ≠ c ∧ T.IsAnc c x ∧ σ x = false),
                    (2 : ℝ) ^ (testedRelCount T σ u x - 1) *
                      (∑ v ∈ (leavesBelow T u).filter (T.IsAnc x), μ v) ^ 2 =
                  (q c) ^ 2 *
                    ∑ x ∈ Finset.univ.filter (fun x => x ≠ c ∧ T.IsAnc c x ∧ σ x = false),
                      (2 : ℝ) ^ (testedRelCount T σ c x - 1) *
                        (∑ v ∈ (leavesBelow T c).filter (T.IsAnc x), μc c hc v) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x hx => ?_
              simp only [mem_filter, mem_univ, true_and] at hx
              rw [testedRelCount_of_child T σ hc_ne hc_par hx.2.1]
              simp only [hσc, Bool.true_eq_false, ↓reduceIte, add_zero]
              rw [hmass_child c hc x hx.2.1]
              ring
            have hdeep_L :
                ∑ v ∈ leavesBelow T c, (2 : ℝ) ^ (testedRelCount T σ u v) * (μ v) ^ 2 =
                  (q c) ^ 2 *
                    ∑ v ∈ leavesBelow T c, (2 : ℝ) ^ (testedRelCount T σ c v) * (μc c hc v) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [testedRelCount_of_child T σ hc_ne hc_par (mem_filter.mp hv).2]
              simp only [hσc, Bool.true_eq_false, ↓reduceIte, add_zero]
              rw [hμ_on_child c hc v hv]
              ring
            rw [hdeep_T, hdeep_L, ← mul_add]
            change (q c) ^ 2 * modEnergy T σ c (μc c hc) = w c / (gVal T σ u) ^ 2
            rw [hμc_mod c hc]
            simp only [q, w, hσc, ↓reduceIte]
            field_simp [hgc_pos.ne', hgu_pos.ne']
        rw [Finset.sum_congr rfl hper_child, ← Finset.sum_div, hsum_w]
        field_simp [hgu_pos.ne']
      exact ⟨μ, hμ_prob, hμ_zero_out, hmod_eq⟩

private lemma gVal_root_le_two_mul_capacity (T : FiniteRootedTree) (σ : T.V → Bool)
    (hκ : treeCapacity T.leaves (testedCommonCount T σ) ≤ 1 / 2) :
    gVal T σ T.root ≤ 2 * treeCapacity T.leaves (testedCommonCount T σ) := by
  obtain ⟨μ, hμ_prob, _, hmod⟩ :=
    exists_modEnergy_witness T σ (maxDepth T - T.depth T.root) T.root rfl (hasLeaf_root T)
  have hLroot : leavesBelow T T.root = T.leaves :=
    Finset.filter_true_of_mem fun v _ => isAnc_root T v
  rw [hLroot] at hμ_prob
  have hE_le : treeEnergy T.leaves (testedCommonCount T σ) μ - 1 ≤ (gVal T σ T.root)⁻¹ := by
    rw [treeEnergy_tested_eq T σ μ hμ_prob.2, ← hmod]
    unfold modEnergy
    rw [hLroot]
    have hterm_nn : 0 ≤ ∑ v ∈ T.leaves, (2 : ℝ) ^ (testedRelCount T σ T.root v) * (μ v) ^ 2 :=
      Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (sq_nonneg _)
    have hmain :
        ∑ u ∈ Finset.univ.filter (fun u => u ≠ T.root ∧ σ u = false),
            (2 : ℝ) ^ (testedCount T σ u - 1) *
              (∑ v ∈ T.leaves.filter (T.IsAnc u), μ v) ^ 2 =
        ∑ x ∈ Finset.univ.filter (fun x => x ≠ T.root ∧ T.IsAnc T.root x ∧ σ x = false),
            (2 : ℝ) ^ (testedRelCount T σ T.root x - 1) *
              (∑ v ∈ T.leaves.filter (T.IsAnc x), μ v) ^ 2 := by
      refine Finset.sum_congr ?_ fun x _ => ?_
      · ext x; simp [isAnc_root]
      · rw [testedRelCount_root]
    linarith
  have hcap_pos : 0 < treeCapacity T.leaves (testedCommonCount T σ) :=
    treeCapacity_pos T.leaves T.hleaves_ne _
  have hg_pos : 0 < gVal T σ T.root :=
    gVal_pos_of_hasLeaf T σ _ T.root rfl (hasLeaf_root T)
  have hinv_le : (treeCapacity T.leaves (testedCommonCount T σ))⁻¹ ≤
      treeEnergy T.leaves (testedCommonCount T σ) μ :=
    inv_treeCapacity_le T.leaves T.hleaves_ne _ μ hμ_prob
  have htwo_le : 2 ≤ (treeCapacity T.leaves (testedCommonCount T σ))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hcap_pos]
    linarith
  have hhalf : (2 * treeCapacity T.leaves (testedCommonCount T σ))⁻¹ ≤ (gVal T σ T.root)⁻¹ := by
    have : (2 * treeCapacity T.leaves (testedCommonCount T σ))⁻¹ =
        (1 / 2) * (treeCapacity T.leaves (testedCommonCount T σ))⁻¹ := by
      rw [mul_inv, one_div]
    linarith
  exact (inv_le_inv₀ (mul_pos (by norm_num) hcap_pos) hg_pos).mp hhalf

/-! ### Section 5: Step 1b — Single-Step Supermartingale Inequality -/

private def psi (x : ℝ) : ℝ :=
  1 - (max 0 (1 - 32 * x)) ^ 2

private lemma psi_le_one (x : ℝ) : psi x ≤ 1 := by
  unfold psi
  nlinarith [sq_nonneg (max (0 : ℝ) (1 - 32 * x))]

private lemma psi_le_64_mul {x : ℝ} (hx : 0 ≤ x) : psi x ≤ 64 * x := by
  unfold psi
  rcases le_total (1 - 32 * x) 0 with h | h
  · rw [max_eq_left h]; linarith
  · rw [max_eq_right h]; nlinarith

private lemma psi_eq_one_of_ge {x : ℝ} (hx : 1 / 32 ≤ x) : psi x = 1 := by
  unfold psi
  have : 1 - 32 * x ≤ 0 := by linarith
  rw [max_eq_left this]; norm_num

private lemma psi_eq_sub_eta (x : ℝ) :
    psi x = 1 - 1024 * (max 0 (1 / 32 - x)) ^ 2 := by
  unfold psi
  have h : max (0 : ℝ) (1 - 32 * x) = 32 * max 0 (1 / 32 - x) := by
    rcases le_total (1 / 32 - x) 0 with hle | hle
    · have hle' : 1 - 32 * x ≤ 0 := by linarith
      rw [max_eq_left hle, max_eq_left hle', mul_zero]
    · have hle' : 0 ≤ 1 - 32 * x := by linarith
      rw [max_eq_right hle, max_eq_right hle']; ring
  rw [h]; ring

private lemma eta_symm_avg_ge {d : ℝ} (hd : 0 < d) (z : ℝ) :
    ((max 0 (d - z)) ^ 2 + (max 0 (d + z)) ^ 2) / 2 ≥ d ^ 2 + (1 / 2) * z ^ 2 := by
  rcases le_total (d - z) 0 with h1 | h1 <;> rcases le_total (d + z) 0 with h2 | h2
  · linarith
  · rw [max_eq_left h1, max_eq_right h2]; nlinarith
  · rw [max_eq_right h1, max_eq_left h2]; nlinarith
  · rw [max_eq_right h1, max_eq_right h2]; nlinarith

private lemma eta_shift_le {a₀ y Δ : ℝ} (ha₀ : 0 ≤ a₀) (hy : 0 ≤ y) (hΔ : 0 ≤ Δ) :
    (max 0 (a₀ - y + Δ)) ^ 2 - (max 0 (a₀ - y)) ^ 2 ≤ 2 * (a₀ + Δ) * Δ := by
  set u := max (0 : ℝ) (a₀ - y)
  set v := max (0 : ℝ) (a₀ - y + Δ)
  have hu0 : 0 ≤ u := le_max_left _ _
  have huv : u ≤ v := max_le_max_left 0 (by linarith)
  have hv_le : v ≤ a₀ + Δ := max_le (by linarith) (by linarith)
  have hdiff : v - u ≤ Δ := by
    have h1 : v ≤ u + Δ := max_le (by linarith) (by linarith [le_max_right (0 : ℝ) (a₀ - y)])
    linarith
  have hsum : v + u ≤ 2 * (a₀ + Δ) := by linarith
  have hmul : (v + u) * (v - u) ≤ 2 * (a₀ + Δ) * Δ :=
    mul_le_mul hsum hdiff (sub_nonneg.mpr huv) (by linarith)
  linarith [show v ^ 2 - u ^ 2 = (v + u) * (v - u) by ring]

private lemma finExpect_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    finExpect (fun _ : Ω => c) = c := by
  unfold finExpect
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hpos]

private lemma finExpect_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    finExpect (fun ω => f ω + g ω) = finExpect f + finExpect g := by
  unfold finExpect
  rw [Finset.sum_add_distrib, mul_add]

private lemma finExpect_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    finExpect (fun ω => f ω - g ω) = finExpect f - finExpect g := by
  unfold finExpect
  rw [Finset.sum_sub_distrib, mul_sub]

private lemma finExpect_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    finExpect (fun ω => c * f ω) = c * finExpect f := by
  unfold finExpect
  rw [← Finset.mul_sum]; ring

private lemma finExpect_sum {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (f : ι → Ω → ℝ) :
    finExpect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, finExpect (f i) := by
  unfold finExpect
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma finExpect_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    finExpect f ≤ finExpect g := by
  unfold finExpect
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

private lemma finExpect_indicator_eq_finProb {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) [DecidablePred P] :
    finExpect (fun ω => if P ω then (1 : ℝ) else 0) = finProb P := by
  unfold finExpect finProb
  congr 1
  rw [Finset.sum_boole]
  congr 2
  ext x; simp

private lemma finProb_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    finProb P ≤ 1 := by
  calc
    finProb P = finExpect (fun ω => if P ω then (1 : ℝ) else 0) :=
      (finExpect_indicator_eq_finProb P).symm
    _ ≤ finExpect (fun _ : Ω => (1 : ℝ)) :=
      finExpect_mono fun ω => by split_ifs <;> norm_num
    _ = 1 := finExpect_const 1

private lemma finProb_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    0 ≤ finProb P := by
  unfold finProb; positivity

private lemma finExpect_comp_perm {Ω : Type*} [Fintype Ω] (e : Equiv.Perm Ω) (f : Ω → ℝ) :
    finExpect (fun ω => f (e ω)) = finExpect f := by
  unfold finExpect
  congr 1
  exact Equiv.sum_comp e f

private lemma psi_step_le {Ωk α : Type*} [Fintype Ωk] [Nonempty Ωk]
    (I : Finset α) (g : α → ℝ) (hg : ∀ i ∈ I, 0 ≤ g i)
    (base : ℝ) (hbase : 0 ≤ base)
    (B : Ωk → α → Bool)
    (hfair : ∀ i ∈ I, finProb (fun ω => B ω i = true) = 1 / 2)
    (hcomp : ∃ inv : Equiv.Perm Ωk, ∀ ω, ∀ i ∈ I, B (inv ω) i = !(B ω i))
    (hpair : ∀ i ∈ I, ∀ j ∈ I,
      (∀ ω, B ω i = B ω j) ∨ finProb (fun ω => B ω i = true ∧ B ω j = true) = 1 / 4) :
    finExpect (fun ω => psi (base + ∑ i ∈ I, if B ω i = true then g i else 0)) ≤
      psi (base + ∑ i ∈ I, g i / (2 + g i)) := by
  set X : ℝ := base + ∑ i ∈ I, g i / (2 + g i)
  let Y : Ωk → ℝ := fun ω => base + ∑ i ∈ I, if B ω i = true then g i else 0
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω =>
    add_nonneg hbase (Finset.sum_nonneg fun i hi => by split_ifs; exact hg i hi; rfl)
  -- Case 1: `X ≥ 1/32` is trivial since `psi ≤ 1`.
  rcases le_or_gt (1 / 32 : ℝ) X with hX_ge | hX_lt
  · rw [psi_eq_one_of_ge hX_ge, ← finExpect_const (Ω := Ωk) 1]
    exact finExpect_mono fun ω => psi_le_one (Y ω)
  -- Case 2: `X < 1/32`.
  have ha₀_pos : (0 : ℝ) < 1 / 32 := by norm_num
  let η : ℝ → ℝ := fun x => (max 0 (1 / 32 - x)) ^ 2
  -- Reduce to `η X ≤ finExpect (η ∘ Y)`.
  suffices hη : (1 / 32 - X) ^ 2 ≤ finExpect (fun ω => η (Y ω)) by
    simp only [psi_eq_sub_eta]
    rw [finExpect_sub, finExpect_const, finExpect_const_mul]
    have hX_max : max (0 : ℝ) (1 / 32 - X) = 1 / 32 - X := max_eq_right (by linarith)
    change 1 - 1024 * finExpect (fun ω => η (Y ω)) ≤ 1 - 1024 * (max 0 (1 / 32 - X)) ^ 2
    rw [hX_max]
    linarith
  -- Compute mean increment `Δ` and show `0 ≤ Δ ≤ X`.
  let Δ : ℝ := ∑ i ∈ I, g i ^ 2 / (2 * (2 + g i))
  have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg fun i hi => by
    have := hg i hi; positivity
  have hΔ_le_X : Δ ≤ X := by
    have hsum_le : ∑ i ∈ I, g i ^ 2 / (2 * (2 + g i)) ≤ ∑ i ∈ I, g i / (2 + g i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hgi : 0 ≤ g i := hg i hi
      have hterm_le : g i / (2 + g i) < 1 / 32 := by
        have h1 : g i / (2 + g i) ≤ ∑ j ∈ I, g j / (2 + g j) :=
          Finset.single_le_sum (f := fun j => g j / (2 + g j))
            (fun j hj => by have := hg j hj; positivity) hi
        linarith
      have hgi_lt2 : g i ≤ 2 := by
        have hden : 0 < 2 + g i := by linarith
        have h2 : g i < (1 / 32 : ℝ) * (2 + g i) := (div_lt_iff₀ hden).mp hterm_le
        linarith
      have hden : 0 < 2 * (2 + g i) := by linarith
      rw [div_le_div_iff₀ hden (by linarith : (0 : ℝ) < 2 + g i)]
      nlinarith
    linarith
  -- Centered fluctuation `Z ω = Y ω - (X + Δ)`.
  let ind : α → Ωk → ℝ := fun i ω => if B ω i = true then 1 else 0
  let Z : Ωk → ℝ := fun ω => ∑ i ∈ I, g i * (ind i ω - 1 / 2)
  have hY_eq : ∀ ω, Y ω - Δ = X + Z ω := by
    intro ω
    have hdiff :
        Y ω - (X + Δ) = ∑ i ∈ I, g i * (ind i ω - 1 / 2) := by
      simp only [Y, X, Δ, ind]
      have hcancel :
          base + (∑ i ∈ I, if B ω i = true then g i else 0) -
            (base + (∑ i ∈ I, g i / (2 + g i)) + ∑ i ∈ I, g i ^ 2 / (2 * (2 + g i))) =
          ∑ i ∈ I, ((if B ω i = true then g i else 0) -
            (g i / (2 + g i) + g i ^ 2 / (2 * (2 + g i)))) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
      rw [hcancel]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hden : (2 : ℝ) + g i ≠ 0 := by linarith [hg i hi]
      have hhalf : g i / (2 + g i) + g i ^ 2 / (2 * (2 + g i)) = g i / 2 := by
        field_simp [hden]
      rw [hhalf]
      split_ifs <;> ring
    linarith
  -- Variance lower bound: `Δ ≤ finExpect (Z^2)`.
  have hvar_ge : Δ ≤ finExpect (fun ω => (Z ω) ^ 2) := by
    have hZ2 : ∀ ω, (Z ω) ^ 2 =
        ∑ i ∈ I, ∑ j ∈ I, g i * g j * ((ind i ω - 1 / 2) * (ind j ω - 1 / 2)) := by
      intro ω
      simp only [Z, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hZ2]
    rw [finExpect_sum]
    have hinner : ∀ i ∈ I,
        finExpect (fun ω => ∑ j ∈ I, g i * g j * ((ind i ω - 1 / 2) * (ind j ω - 1 / 2))) =
          ∑ j ∈ I, g i * g j *
            (finProb (fun ω => B ω i = true ∧ B ω j = true) - 1 / 4) := by
      intro i hi
      rw [finExpect_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [finExpect_const_mul]
      congr 1
      have hexp : ∀ ω,
          (ind i ω - 1 / 2) * (ind j ω - 1 / 2) =
            (if B ω i = true ∧ B ω j = true then (1 : ℝ) else 0) -
            (1 / 2) * ind i ω - (1 / 2) * ind j ω + 1 / 4 := by
        intro ω; simp only [ind]
        cases B ω i <;> cases B ω j <;> norm_num
      simp_rw [hexp]
      rw [finExpect_add, finExpect_sub, finExpect_sub,
        finExpect_indicator_eq_finProb,
        finExpect_const_mul, finExpect_const_mul,
        finExpect_indicator_eq_finProb, finExpect_indicator_eq_finProb,
        finExpect_const, hfair i hi, hfair j hj]
      ring
    rw [Finset.sum_congr rfl hinner]
    calc
      Δ ≤ ∑ i ∈ I, (1 / 4 : ℝ) * (g i) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hgi := hg i hi
        have hden : (0 : ℝ) < 2 * (2 + g i) := by linarith
        rw [div_le_iff₀ hden]
        nlinarith
      _ ≤ ∑ i ∈ I, ∑ j ∈ I, g i * g j *
            (finProb (fun ω => B ω i = true ∧ B ω j = true) - 1 / 4) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hdiag :
            g i * g i * (finProb (fun ω => B ω i = true ∧ B ω i = true) - 1 / 4) =
              (1 / 4 : ℝ) * (g i) ^ 2 := by
          have : (fun ω : Ωk => B ω i = true ∧ B ω i = true) = (fun ω => B ω i = true) := by
            ext ω; simp
          rw [this, hfair i hi]; ring
        rw [← hdiag]
        refine Finset.single_le_sum
          (f := fun j => g i * g j * (finProb (fun ω => B ω i = true ∧ B ω j = true) - 1 / 4))
          (fun j hj => ?_) hi
        have hcov : 0 ≤ finProb (fun ω => B ω i = true ∧ B ω j = true) - 1 / 4 := by
          rcases hpair i hi j hj with heq | hind
          · have : (fun ω : Ωk => B ω i = true ∧ B ω j = true) = (fun ω => B ω i = true) := by
              ext ω; rw [heq ω]; simp
            rw [this, hfair i hi]; norm_num
          · rw [hind]; norm_num
        exact mul_nonneg (mul_nonneg (hg i hi) (hg j hj)) hcov
  -- Complementation symmetry: `Z (inv ω) = - Z ω`.
  obtain ⟨inv, hinv⟩ := hcomp
  have hZ_neg : ∀ ω, Z (inv ω) = - Z ω := by
    intro ω
    simp only [Z, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [ind, hinv ω i hi]
    cases B ω i <;> norm_num
  -- Symmetrized lower bound for `η (Y ω - Δ)`.
  have hsymm_lb : (1 / 32 - X) ^ 2 + (1 / 2) * finExpect (fun ω => (Z ω) ^ 2) ≤
      finExpect (fun ω => η (Y ω - Δ)) := by
    have h1 : finExpect (fun ω => η (Y ω - Δ)) = finExpect (fun ω => η (X + Z ω)) := by
      congr 1; ext ω; rw [hY_eq ω]
    have h2 : finExpect (fun ω => η (X + Z ω)) = finExpect (fun ω => η (X - Z ω)) := by
      rw [← finExpect_comp_perm inv (fun ω => η (X + Z ω))]
      congr 1; ext ω; rw [hZ_neg ω, sub_eq_add_neg]
    have h3 : finExpect (fun ω => η (X + Z ω)) =
        finExpect (fun ω => (η (X + Z ω) + η (X - Z ω)) / 2) := by
      have : ∀ ω, (η (X + Z ω) + η (X - Z ω)) / 2 =
          (1 / 2) * (η (X + Z ω) + η (X - Z ω)) := fun ω => by ring
      simp_rw [this]
      rw [finExpect_const_mul, finExpect_add, ← h2]
      ring
    rw [h1, h3]
    calc
      (1 / 32 - X) ^ 2 + (1 / 2) * finExpect (fun ω => (Z ω) ^ 2)
          = finExpect (fun ω => (1 / 32 - X) ^ 2 + (1 / 2) * (Z ω) ^ 2) := by
        rw [finExpect_add, finExpect_const, finExpect_const_mul]
      _ ≤ finExpect (fun ω => (η (X + Z ω) + η (X - Z ω)) / 2) := by
        refine finExpect_mono fun ω => ?_
        have hsub1 : (1 / 32 : ℝ) - (X + Z ω) = (1 / 32 - X) - Z ω := by ring
        have hsub2 : (1 / 32 : ℝ) - (X - Z ω) = (1 / 32 - X) + Z ω := by ring
        simp only [η, hsub1, hsub2]
        exact eta_symm_avg_ge (by linarith : (0 : ℝ) < 1 / 32 - X) (Z ω)
  -- Remove the shift `Δ`.
  have hshift : finExpect (fun ω => η (Y ω - Δ)) - finExpect (fun ω => η (Y ω)) ≤
      2 * (1 / 32 + Δ) * Δ := by
    rw [← finExpect_sub, ← finExpect_const (Ω := Ωk) (2 * (1 / 32 + Δ) * Δ)]
    refine finExpect_mono fun ω => ?_
    have : (1 / 32 : ℝ) - (Y ω - Δ) = 1 / 32 - Y ω + Δ := by ring
    simp only [η, this]
    exact eta_shift_le ha₀_pos.le (hY_nn ω) hΔ_nn
  -- Final arithmetic: `2 (1/32 + Δ) Δ ≤ (1/8) Δ ≤ (1/2) Var`.
  have hfinal : 2 * (1 / 32 + Δ) * Δ ≤ (1 / 2) * finExpect (fun ω => (Z ω) ^ 2) := by
    have h1 : 2 * (1 / 32 + Δ) * Δ ≤ (1 / 8) * Δ := by nlinarith
    linarith
  linarith only [hsymm_lb, hshift, hfinal]

/-! ### Section 6: Step 1c — Depth-by-Depth Induction & Pointwise Bound -/

private lemma finExpect_update_coord {D : ℕ} {Ω : Fin D → Type}
    [∀ k, Fintype (Ω k)] [∀ k, Nonempty (Ω k)]
    (k : Fin D) (F : ((j : Fin D) → Ω j) → ℝ) :
    finExpect F = finExpect (fun ω => finExpect (fun x : Ω k => F (Function.update ω k x))) := by
  let φ : Equiv.Perm (((j : Fin D) → Ω j) × Ω k) :=
    { toFun := fun p => (Function.update p.1 k p.2, p.1 k)
      invFun := fun p => (Function.update p.1 k p.2, p.1 k)
      left_inv := fun ⟨ω, x⟩ => by
        simp only [Prod.mk.injEq]
        exact ⟨by rw [Function.update_idem, Function.update_eq_self], Function.update_self k x ω⟩
      right_inv := fun ⟨ω, x⟩ => by
        simp only [Prod.mk.injEq]
        exact ⟨by rw [Function.update_idem, Function.update_eq_self], Function.update_self k x ω⟩ }
  have hsum :
      ∑ ω : (j : Fin D) → Ω j, ∑ x : Ω k, F (Function.update ω k x) =
        (Fintype.card (Ω k) : ℝ) * ∑ ω : (j : Fin D) → Ω j, F ω := by
    rw [← Fintype.sum_prod_type']
    have h1 :
        ∑ p : ((j : Fin D) → Ω j) × Ω k, F (Function.update p.1 k p.2) =
          ∑ p : ((j : Fin D) → Ω j) × Ω k, F p.1 :=
      Equiv.sum_comp φ (fun p => F p.1)
    rw [h1, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  unfold finExpect
  rw [← Finset.mul_sum, hsum]
  have hcard_k : (Fintype.card (Ω k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard_k]

/-- Survival predicate for a vertex `u` along its root-to-`u` path under skip rule `σ` and bits `bit`. -/
private def vertexSurvives (T : FiniteRootedTree) (D : ℕ)
    (Ω : Fin D → Type) (σ : T.V → Bool)
    (bit : (k : Fin D) → Ω k → T.V → Bool)
    (ω : (k : Fin D) → Ω k) (u : T.V) : Prop :=
  ∀ a : T.V, a ≠ T.root → T.IsAnc a u → σ a = false →
    ∃ hk : T.depth a - 1 < D, bit ⟨T.depth a - 1, hk⟩ (ω ⟨T.depth a - 1, hk⟩) a = true

/-- Vertices live at depth `d` (`0 ≤ d ≤ D`): live vertices at depth `d` plus live leaves at `< d`. -/
private def liveAt (T : FiniteRootedTree) (D : ℕ)
    (Ω : Fin D → Type) (σ : T.V → Bool)
    (bit : (k : Fin D) → Ω k → T.V → Bool)
    (d : ℕ) (ω : (k : Fin D) → Ω k) : Finset T.V :=
  Finset.univ.filter (fun u =>
    ((T.depth u = d) ∨ (T.depth u < d ∧ u ∈ T.leaves)) ∧
    vertexSurvives T D Ω σ bit ω u)

/-- Sum of `gVal` over live vertices at depth `d`. -/
private def liveSum (T : FiniteRootedTree) (D : ℕ)
    (Ω : Fin D → Type) (σ : T.V → Bool)
    (bit : (k : Fin D) → Ω k → T.V → Bool)
    (d : ℕ) (ω : (k : Fin D) → Ω k) : ℝ :=
  ∑ u ∈ liveAt T D Ω σ bit d ω, gVal T σ u

private lemma vertexSurvives_update_of_depth_le (T : FiniteRootedTree) (D : ℕ)
    (Ω : Fin D → Type) (σ : T.V → Bool)
    (bit : (k : Fin D) → Ω k → T.V → Bool)
    (k : Fin D) (ω : (j : Fin D) → Ω j) (x : Ω k) {u : T.V} (hu : T.depth u ≤ k.1) :
    vertexSurvives T D Ω σ bit (Function.update ω k x) u ↔
      vertexSurvives T D Ω σ bit ω u := by
  unfold vertexSurvives
  refine forall_congr' fun a => forall_congr' fun ha_ne => forall_congr' fun ha_anc =>
    forall_congr' fun _ => exists_congr fun hk => ?_
  have hd_a : T.depth a ≤ k.1 := le_trans (isAnc_depth_le T ha_anc) hu
  have hpos_a : 1 ≤ T.depth a := depth_pos_of_ne_root T ha_ne
  have hne_k : (⟨T.depth a - 1, hk⟩ : Fin D) ≠ k := by
    intro heq
    have : T.depth a - 1 = k.1 := congrArg Fin.val heq
    omega
  rw [Function.update_of_ne hne_k]

private lemma vertexSurvives_child_iff (T : FiniteRootedTree) (D : ℕ)
    (Ω : Fin D → Type) (σ : T.V → Bool)
    (bit : (k : Fin D) → Ω k → T.V → Bool)
    (k : Fin D) (ω : (j : Fin D) → Ω j) {c : T.V} (hc_depth : T.depth c = k.1 + 1) :
    vertexSurvives T D Ω σ bit ω c ↔
      vertexSurvives T D Ω σ bit ω (T.parent c) ∧
        (σ c = false → bit k (ω k) c = true) := by
  have hc_ne : c ≠ T.root := by
    intro hr; rw [hr, T.hdepth_root] at hc_depth; omega
  have hdep : ∀ (k₁ k₂ : Fin D), k₁ = k₂ → bit k₁ (ω k₁) = bit k₂ (ω k₂) := by
    rintro k₁ _ rfl; rfl
  constructor
  · intro hs
    refine ⟨fun a ha_ne ha_par ha_f => hs a ha_ne (isAnc_trans T ha_par (isAnc_parent T hc_ne)) ha_f,
      fun hσc => ?_⟩
    obtain ⟨hk, hbit⟩ := hs c hc_ne (isAnc_refl T c) hσc
    have hkeq : (⟨T.depth c - 1, hk⟩ : Fin D) = k := Fin.ext (by dsimp; omega)
    rw [← congrFun (hdep _ _ hkeq) c]
    exact hbit
  · rintro ⟨hpar, hself⟩ a ha_ne ha_c ha_f
    rcases (isAnc_iff_eq_or_isAnc_parent T).mp ha_c with rfl | ⟨_, ha_p⟩
    · refine ⟨by omega, ?_⟩
      have hkeq : (⟨T.depth a - 1, by omega⟩ : Fin D) = k := Fin.ext (by dsimp; omega)
      rw [congrFun (hdep _ _ hkeq) a]
      exact hself ha_f
    · exact hpar a ha_ne ha_p ha_f

private lemma liveSum_step_le (T : FiniteRootedTree) (D : ℕ)
    (Ω : Fin D → Type) [∀ k, Fintype (Ω k)] [∀ k, Nonempty (Ω k)]
    (σ : T.V → Bool)
    (bit : (k : Fin D) → Ω k → T.V → Bool)
    (hfair : ∀ k v, T.depth v = k.1 + 1 →
      finProb (fun ω : Ω k => bit k ω v = true) = 1 / 2)
    (hcomp : ∀ k : Fin D, ∃ inv : Equiv.Perm (Ω k),
      ∀ ω v, T.depth v = k.1 + 1 → bit k (inv ω) v = !(bit k ω v))
    (hpair : ∀ k u v, T.depth u = k.1 + 1 → T.depth v = k.1 + 1 →
      (∀ ω : Ω k, bit k ω u = bit k ω v) ∨
      finProb (fun ω : Ω k => bit k ω u = true ∧ bit k ω v = true) = 1 / 4)
    (k : Fin D) :
    finExpect (fun ω => psi (liveSum T D Ω σ bit (k.1 + 1) ω)) ≤
      finExpect (fun ω => psi (liveSum T D Ω σ bit k.1 ω)) := by
  rw [finExpect_update_coord k]
  refine finExpect_mono fun ω => ?_
  -- Partition `liveAt k.1 ω` into leaves (`L_leaf`) and internal vertices (`L_int`).
  let L_cur := liveAt T D Ω σ bit k.1 ω
  let L_leaf := L_cur.filter (fun u => u ∈ T.leaves)
  let L_int := L_cur.filter (fun u => u ∉ T.leaves)
  let C_all := Finset.univ.filter (fun c => c ≠ T.root ∧ T.parent c ∈ L_int ∧ hasLeaf T c)
  let C_skip := C_all.filter (fun c => σ c = true)
  let C_test := C_all.filter (fun c => σ c = false)
  let base : ℝ := (∑ u ∈ L_leaf, gVal T σ u) + ∑ c ∈ C_skip, gVal T σ c
  have hbase_nn : 0 ≤ base :=
    add_nonneg (Finset.sum_nonneg fun u _ => gVal_nonneg T σ u)
      (Finset.sum_nonneg fun c _ => gVal_nonneg T σ c)
  -- Every `u ∈ L_int` has `T.depth u = k.1`.
  have hLint_depth : ∀ u ∈ L_int, T.depth u = k.1 := by
    intro u hu
    simp only [L_int, L_cur, liveAt, mem_filter, mem_univ, true_and] at hu
    rcases hu.1.1 with hd | ⟨_, hl⟩
    · exact hd
    · exact absurd hl hu.2
  -- Every `c ∈ C_all` has `T.depth c = k.1 + 1`.
  have hCall_depth : ∀ c ∈ C_all, T.depth c = k.1 + 1 := by
    intro c hc
    simp only [C_all, mem_filter, mem_univ, true_and] at hc
    have hp := T.hdepth_parent c hc.1
    rw [hLint_depth (T.parent c) hc.2.1] at hp
    omega
  -- Express `liveSum k.1 ω` in terms of `base` and `C_test`.
  have hX_eq : liveSum T D Ω σ bit k.1 ω =
      base + ∑ c ∈ C_test, gVal T σ c / (2 + gVal T σ c) := by
    unfold liveSum
    have hsplit_cur :
        ∑ u ∈ L_cur, gVal T σ u = (∑ u ∈ L_leaf, gVal T σ u) + ∑ u ∈ L_int, gVal T σ u :=
      (Finset.sum_filter_add_sum_filter_not L_cur (fun u => u ∈ T.leaves) (gVal T σ)).symm
    rw [hsplit_cur]
    have hdisj_ch : Set.PairwiseDisjoint (L_int : Set T.V) (activeChildren T) := by
      intro u₁ _ u₂ _ hne
      show Disjoint (activeChildren T u₁) (activeChildren T u₂)
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rw [activeChildren, mem_filter] at hc₁ hc₂
      exact hne (hc₁.2.2.1.symm.trans hc₂.2.2.1)
    have hbiU : L_int.biUnion (activeChildren T) = C_all := by
      ext c
      simp only [Finset.mem_biUnion, activeChildren, C_all, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨u, hu, hc_ne, rfl, hc_hl⟩; exact ⟨hc_ne, hu, hc_hl⟩
      · rintro ⟨hc_ne, hpar, hc_hl⟩; exact ⟨T.parent c, hpar, hc_ne, rfl, hc_hl⟩
    have hLint_sum :
        ∑ u ∈ L_int, gVal T σ u =
          (∑ c ∈ C_skip, gVal T σ c) + ∑ c ∈ C_test, gVal T σ c / (2 + gVal T σ c) := by
      have h1 : ∑ u ∈ L_int, gVal T σ u =
          ∑ u ∈ L_int, ∑ c ∈ activeChildren T u,
            if σ c = true then gVal T σ c else gVal T σ c / (2 + gVal T σ c) :=
        Finset.sum_congr rfl fun u hu => gVal_of_not_mem_leaves T σ (mem_filter.mp hu).2
      rw [h1, ← Finset.sum_biUnion hdisj_ch, hbiU]
      rw [← Finset.sum_filter_add_sum_filter_not C_all (fun c => σ c = true)]
      congr 1
      · exact Finset.sum_congr rfl fun c hc => by simp [(mem_filter.mp hc).2]
      · have hCtest_eq : C_all.filter (fun c => ¬ σ c = true) = C_test := by
          ext c; simp [C_test]
        rw [hCtest_eq]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hsf : σ c = false := (mem_filter.mp hc).2
        simp [hsf]
    rw [hLint_sum]
    simp only [base]; ring
  -- Express `liveSum (k.1 + 1) (Function.update ω k x)` in terms of `base` and `C_test`.
  have hY_eq : ∀ x : Ω k,
      liveSum T D Ω σ bit (k.1 + 1) (Function.update ω k x) =
        base + ∑ c ∈ C_test, if bit k x c = true then gVal T σ c else 0 := by
    intro x
    unfold liveSum
    let ω' := Function.update ω k x
    -- Filter `liveAt (k.1 + 1) ω'` to vertices with `hasLeaf` (since others have `gVal = 0`).
    have hdrop :
        ∑ u ∈ liveAt T D Ω σ bit (k.1 + 1) ω', gVal T σ u =
          ∑ u ∈ (liveAt T D Ω σ bit (k.1 + 1) ω').filter (hasLeaf T), gVal T σ u := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hnot => ?_
      rw [mem_filter] at hnot
      exact gVal_of_not_hasLeaf T σ (fun h => hnot ⟨by assumption, h⟩)
    rw [hdrop]
    -- The active live vertices at `k.1 + 1` are the disjoint union of `L_leaf`, `C_skip`, and
    -- `C_test.filter (fun c => bit k x c = true)`.
    let C_pass := C_test.filter (fun c => bit k x c = true)
    have hset_eq :
        (liveAt T D Ω σ bit (k.1 + 1) ω').filter (hasLeaf T) =
          L_leaf ∪ (C_skip ∪ C_pass) := by
      ext v
      simp only [liveAt, L_leaf, L_cur, L_int, C_skip, C_pass, C_test, C_all,
        mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hd | ⟨hlt, hvl⟩, hsurv⟩, hhl⟩
        · -- `T.depth v = k.1 + 1`: `v` must be in `C_skip` or `C_pass`.
          right
          have hv_ne : v ≠ T.root := by intro rfl; rw [T.hdepth_root] at hd; omega
          have hp_depth : T.depth (T.parent v) = k.1 := by
            have := T.hdepth_parent v hv_ne; omega
          have hp_nl : T.parent v ∉ T.leaves := fun hl => T.hleaves_no_child _ hl v hv_ne rfl
          rw [vertexSurvives_child_iff T D Ω σ bit k ω' hd] at hsurv
          rw [vertexSurvives_update_of_depth_le T D Ω σ bit k ω x hp_depth.le] at hsurv
          have hbit_self : σ v = false → bit k x v = true := by
            simpa [ω', Function.update_self] using hsurv.2
          have hp_Lint : ((T.depth (T.parent v) = k.1 ∨
              T.depth (T.parent v) < k.1 ∧ T.parent v ∈ T.leaves) ∧
              vertexSurvives T D Ω σ bit ω (T.parent v)) ∧ T.parent v ∉ T.leaves :=
            ⟨⟨Or.inl hp_depth, hsurv.1⟩, hp_nl⟩
          cases hσv : σ v
          · right; exact ⟨⟨⟨hv_ne, hp_Lint, hhl⟩, rfl⟩, hbit_self hσv⟩
          · left; exact ⟨⟨hv_ne, hp_Lint, hhl⟩, rfl⟩
        · -- `T.depth v < k.1 + 1 ∧ v ∈ T.leaves`: `v ∈ L_leaf`.
          left
          have hv_le : T.depth v ≤ k.1 := by omega
          rw [vertexSurvives_update_of_depth_le T D Ω σ bit k ω x hv_le] at hsurv
          have hcase : T.depth v = k.1 ∨ T.depth v < k.1 ∧ v ∈ T.leaves := by
            rcases eq_or_lt_of_le hv_le with h | h
            · exact Or.inl h
            · exact Or.inr ⟨h, hvl⟩
          exact ⟨⟨hcase, hsurv⟩, hvl⟩
      · rintro (⟨⟨hcase, hsurv⟩, hvl⟩ | (⟨⟨hv_ne, hp_Lint, hhl⟩, hσv⟩ |
          ⟨⟨⟨hv_ne, hp_Lint, hhl⟩, hσv⟩, hbit⟩))
        · have hv_le : T.depth v ≤ k.1 := by
            rcases hcase with h | ⟨h, _⟩ <;> omega
          rw [← vertexSurvives_update_of_depth_le T D Ω σ bit k ω x hv_le] at hsurv
          exact ⟨⟨Or.inr ⟨by omega, hvl⟩, hsurv⟩, v, hvl, isAnc_refl T v⟩
        · have hp_depth : T.depth (T.parent v) = k.1 := by
            rcases hp_Lint.1.1 with h | ⟨_, hl⟩
            · exact h
            · exact absurd hl hp_Lint.2
          have hv_depth : T.depth v = k.1 + 1 := by
            have := T.hdepth_parent v hv_ne; omega
          have hsurv : vertexSurvives T D Ω σ bit ω' v := by
            rw [vertexSurvives_child_iff T D Ω σ bit k ω' hv_depth]
            refine ⟨(vertexSurvives_update_of_depth_le T D Ω σ bit k ω x hp_depth.le).mpr
              hp_Lint.1.2, ?_⟩
            intro hfalse; rw [hσv] at hfalse; exact Bool.noConfusion hfalse
          exact ⟨⟨Or.inl hv_depth, hsurv⟩, hhl⟩
        · have hp_depth : T.depth (T.parent v) = k.1 := by
            rcases hp_Lint.1.1 with h | ⟨_, hl⟩
            · exact h
            · exact absurd hl hp_Lint.2
          have hv_depth : T.depth v = k.1 + 1 := by
            have := T.hdepth_parent v hv_ne; omega
          have hsurv : vertexSurvives T D Ω σ bit ω' v := by
            rw [vertexSurvives_child_iff T D Ω σ bit k ω' hv_depth]
            refine ⟨(vertexSurvives_update_of_depth_le T D Ω σ bit k ω x hp_depth.le).mpr
              hp_Lint.1.2, ?_⟩
            intro _; simpa [ω', Function.update_self] using hbit
          exact ⟨⟨Or.inl hv_depth, hsurv⟩, hhl⟩
    have hdisj1 : Disjoint L_leaf (C_skip ∪ C_pass) := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have hv_le : T.depth v ≤ k.1 := by
        simp only [L_leaf, L_cur, liveAt, mem_filter, mem_univ, true_and] at hv₁
        rcases hv₁.1.1 with h | ⟨h, _⟩ <;> omega
      have hv_eq : T.depth v = k.1 + 1 := by
        rw [mem_union] at hv₂
        rcases hv₂ with h | h
        · exact hCall_depth v (mem_filter.mp h).1
        · exact hCall_depth v (mem_filter.mp (mem_filter.mp h).1).1
      omega
    have hdisj2 : Disjoint C_skip C_pass := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 : σ v = true := (mem_filter.mp hv₁).2
      have h2 : σ v = false := (mem_filter.mp (mem_filter.mp hv₂).1).2
      rw [h1] at h2; exact Bool.noConfusion h2
    rw [hset_eq, Finset.sum_union hdisj1, Finset.sum_union hdisj2, ← add_assoc]
    simp only [base, C_pass, Finset.sum_filter]
  -- Apply the one-step supermartingale lemma `psi_step_le`!
  rw [hX_eq]
  simp_rw [hY_eq]
  refine psi_step_le C_test (gVal T σ) (fun c _ => gVal_nonneg T σ c) base hbase_nn
    (fun x c => bit k x c) ?_ ?_ ?_
  · intro c hc
    exact hfair k c (hCall_depth c (mem_filter.mp hc).1)
  · obtain ⟨inv, hinv⟩ := hcomp k
    exact ⟨inv, fun x c hc => hinv x c (hCall_depth c (mem_filter.mp hc).1)⟩
  · intro c₁ hc₁ c₂ hc₂
    exact hpair k c₁ c₂ (hCall_depth c₁ (mem_filter.mp hc₁).1) (hCall_depth c₂ (mem_filter.mp hc₂).1)

private lemma pointwise_survival_le (T : FiniteRootedTree)
    (D : ℕ) (hD : ∀ v : T.V, T.depth v ≤ D)
    (Ω : Fin D → Type) [∀ k, Fintype (Ω k)] [∀ k, Nonempty (Ω k)]
    (σ : T.V → Bool)
    (bit : (k : Fin D) → Ω k → T.V → Bool)
    (hfair : ∀ k v, T.depth v = k.1 + 1 →
      finProb (fun ω : Ω k => bit k ω v = true) = 1 / 2)
    (hcomp : ∀ k : Fin D, ∃ inv : Equiv.Perm (Ω k),
      ∀ ω v, T.depth v = k.1 + 1 → bit k (inv ω) v = !(bit k ω v))
    (hpair : ∀ k u v, T.depth u = k.1 + 1 → T.depth v = k.1 + 1 →
      (∀ ω : Ω k, bit k ω u = bit k ω v) ∨
      finProb (fun ω : Ω k => bit k ω u = true ∧ bit k ω v = true) = 1 / 4) :
    finProb (fun ω : (k : Fin D) → Ω k =>
      ∃ v ∈ T.leaves, vertexSurvives T D Ω σ bit ω v) ≤
      128 * treeCapacity T.leaves (testedCommonCount T σ) := by
  let κ := treeCapacity T.leaves (testedCommonCount T σ)
  rcases le_or_gt κ (1 / 2 : ℝ) with hκ_le | hκ_gt
  · -- Case `κ ≤ 1/2`: use supermartingale bound `≤ ψ(g(root)) ≤ 64 g(root) ≤ 128 κ`.
    have hstep : ∀ d ≤ D,
        finExpect (fun ω => psi (liveSum T D Ω σ bit d ω)) ≤ psi (gVal T σ T.root) := by
      intro d hd
      induction d with
      | zero =>
        have h0 : ∀ ω, liveSum T D Ω σ bit 0 ω = gVal T σ T.root := by
          intro ω
          unfold liveSum
          have hset : liveAt T D Ω σ bit 0 ω = {T.root} := by
            ext u
            simp only [liveAt, mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · rintro ⟨hd0 | ⟨hlt, _⟩, _⟩
              · exact (depth_eq_zero_iff T u).mp hd0
              · omega
            · rintro rfl
              refine ⟨Or.inl T.hdepth_root, fun a ha_ne ha_r _ => ?_⟩
              have hd_a := isAnc_depth_le T ha_r
              rw [T.hdepth_root] at hd_a
              exact absurd ((depth_eq_zero_iff T a).mp (Nat.eq_zero_of_le_zero hd_a)) ha_ne
          rw [hset, Finset.sum_singleton]
        simp_rw [h0]
        rw [finExpect_const]
      | succ d ih =>
        have hd' : d < D := Nat.lt_of_succ_le hd
        calc
          finExpect (fun ω => psi (liveSum T D Ω σ bit (d + 1) ω))
              ≤ finExpect (fun ω => psi (liveSum T D Ω σ bit d ω)) :=
            liveSum_step_le T D Ω σ bit hfair hcomp hpair ⟨d, hd'⟩
          _ ≤ psi (gVal T σ T.root) := ih (Nat.le_of_succ_le hd)
    -- At depth `D`, `liveSum D ω ≥ 1` whenever some leaf survives, so `indicator ≤ psi (liveSum D ω)`.
    have hfinal_ind : ∀ ω,
        (if ∃ v ∈ T.leaves, vertexSurvives T D Ω σ bit ω v then (1 : ℝ) else 0) ≤
          psi (liveSum T D Ω σ bit D ω) := by
      intro ω
      split_ifs with hex
      · rcases hex with ⟨v, hv_leaf, hv_surv⟩
        have hv_in : v ∈ liveAt T D Ω σ bit D ω := by
          simp only [liveAt, mem_filter, mem_univ, true_and]
          refine ⟨?_, hv_surv⟩
          rcases eq_or_lt_of_le (hD v) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, hv_leaf⟩
        have hge1 : 1 ≤ liveSum T D Ω σ bit D ω := by
          unfold liveSum
          rw [← gVal_of_mem_leaves T σ hv_leaf]
          exact Finset.single_le_sum (fun u _ => gVal_nonneg T σ u) hv_in
        rw [psi_eq_one_of_ge (by linarith)]
      · -- When no leaf survives, `liveSum D ω = 0`, so `psi = 0`.
        have h0 : liveSum T D Ω σ bit D ω = 0 := by
          unfold liveSum
          refine Finset.sum_eq_zero fun u hu => ?_
          simp only [liveAt, mem_filter, mem_univ, true_and] at hu
          rcases hu.1 with hdD | ⟨_, hul⟩
          · by_cases hul : u ∈ T.leaves
            · exact absurd ⟨u, hul, hu.2⟩ hex
            · refine gVal_of_not_hasLeaf T σ ?_
              rintro ⟨v, hvl, huv⟩
              have hle1 := isAnc_depth_le T huv
              have hle2 := hD v
              have heq := isAnc_same_depth_eq T huv (isAnc_refl T v) (by omega)
              exact hul (heq ▸ hvl)
          · exact absurd ⟨u, hul, hu.2⟩ hex
        rw [h0]; norm_num [psi]
    calc
      finProb (fun ω : (k : Fin D) → Ω k => ∃ v ∈ T.leaves, vertexSurvives T D Ω σ bit ω v)
          = finExpect (fun ω => if ∃ v ∈ T.leaves, vertexSurvives T D Ω σ bit ω v then (1 : ℝ) else 0) :=
        (finExpect_indicator_eq_finProb _).symm
      _ ≤ finExpect (fun ω => psi (liveSum T D Ω σ bit D ω)) := finExpect_mono hfinal_ind
      _ ≤ psi (gVal T σ T.root) := hstep D le_rfl
      _ ≤ 64 * gVal T σ T.root := psi_le_64_mul (gVal_nonneg T σ T.root)
      _ ≤ 64 * (2 * κ) := by
        linarith [gVal_root_le_two_mul_capacity T σ hκ_le]
      _ = 128 * κ := by ring
  · -- Case `κ > 1/2`: survival probability is trivially `≤ 1 < 64 < 128 κ`.
    have hle1 := finProb_le_one (fun ω : (k : Fin D) → Ω k =>
      ∃ v ∈ T.leaves, vertexSurvives T D Ω σ bit ω v)
    linarith

/-! ### Section 7: Measure-Theoretic Assembly (`lem_4_1_tree_survival_proved`) -/

private lemma measurable_skip_fiber {S : Type*} [MeasurableSpace S]
    (T : FiniteRootedTree) (skip : S → T.V → Bool)
    (hskip_meas : ∀ v : T.V, Measurable (fun z => skip z v))
    (σ : T.V → Bool) :
    MeasurableSet {z : S | skip z = σ} := by
  have heq : {z : S | skip z = σ} = ⋂ v : T.V, (fun z => skip z v) ⁻¹' {σ v} := by
    ext z
    simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun v => hskip_meas v (measurableSet_singleton (σ v))

private lemma integral_comp_skip {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsFiniteMeasure ν]
    (T : FiniteRootedTree) (skip : S → T.V → Bool)
    (hskip_meas : ∀ v : T.V, Measurable (fun z => skip z v))
    (F : (T.V → Bool) → ℝ) :
    Integrable (fun z => F (skip z)) ν ∧
      ∫ z, F (skip z) ∂ν = ∑ σ : T.V → Bool, (ν {z : S | skip z = σ}).toReal * F σ := by
  have hdecomp : (fun z => F (skip z)) =
      fun z => ∑ σ : T.V → Bool, ({w : S | skip w = σ}).indicator (fun _ => F σ) z := by
    ext z
    rw [Finset.sum_eq_single (skip z)]
    · simp
    · intro σ _ hne
      rw [Set.indicator_of_notMem]
      simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hint_each : ∀ σ : T.V → Bool,
      Integrable (({w : S | skip w = σ}).indicator (fun _ => F σ)) ν := fun σ =>
    (integrable_const (F σ)).indicator (measurable_skip_fiber T skip hskip_meas σ)
  refine ⟨?_, ?_⟩
  · rw [hdecomp]
    exact integrable_finsetSum Finset.univ fun σ _ => hint_each σ
  · rw [hdecomp, integral_finsetSum Finset.univ fun σ _ => hint_each σ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_indicator (measurable_skip_fiber T skip hskip_meas σ),
      setIntegral_const, smul_eq_mul, Measure.real]

/-- **Lemma 4.1 (Tree survival lemma `(S)`, proved).** -/
theorem lem_4_1_tree_survival_proved
    {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsFiniteMeasure ν]
    (T : FiniteRootedTree)
    (D : ℕ) (hD : ∀ v : T.V, T.depth v ≤ D)
    (Ω : Fin D → Type) [∀ k, Fintype (Ω k)] [∀ k, Nonempty (Ω k)]
    (skip : S → T.V → Bool)
    (hskip_meas : ∀ v : T.V, Measurable (fun z => skip z v))
    (bit : S → (k : Fin D) → Ω k → T.V → Bool)
    (hbit_meas : ∀ k ω v, Measurable (fun z => bit z k ω v))
    (hfair : ∀ z k v, T.depth v = k.1 + 1 →
      finProb (fun ω : Ω k => bit z k ω v = true) = 1 / 2)
    (hcomp : ∀ z (k : Fin D), ∃ inv : Equiv.Perm (Ω k),
      ∀ ω v, T.depth v = k.1 + 1 → bit z k (inv ω) v = !(bit z k ω v))
    (hpair : ∀ z k u v, T.depth u = k.1 + 1 → T.depth v = k.1 + 1 →
      (∀ ω : Ω k, bit z k ω u = bit z k ω v) ∨
      finProb (fun ω : Ω k => bit z k ω u = true ∧ bit z k ω v = true) = 1 / 4) :
    ∫ z,
      finProb (fun ω : (k : Fin D) → Ω k =>
        ∃ v ∈ T.leaves, ∀ u : T.V, u ≠ T.root → T.IsAnc u v → skip z u = false →
          ∃ hk : T.depth u - 1 < D, bit z ⟨T.depth u - 1, hk⟩ (ω ⟨T.depth u - 1, hk⟩) u = true)
      ∂ν ≤
      128 * treeCapacity T.leaves T.commonDepth *
        Finset.sup' T.leaves T.hleaves_ne (fun v => ∫ z, (2 : ℝ) ^ (T.skipCount (skip z) v) ∂ν) := by
  let p_surv : S → ℝ := fun z =>
    finProb (fun ω : (k : Fin D) → Ω k =>
      ∃ v ∈ T.leaves, vertexSurvives T D Ω (skip z) (bit z) ω v)
  -- Measurability and integrability of `p_surv`.
  have hp_meas : Measurable p_surv := by
    have hrew : p_surv = fun z =>
        (Fintype.card ((k : Fin D) → Ω k) : ℝ)⁻¹ *
          ∑ ω : (k : Fin D) → Ω k,
            if ∃ v ∈ T.leaves, vertexSurvives T D Ω (skip z) (bit z) ω v then (1 : ℝ) else 0 := by
      ext z
      change finProb _ = _
      rw [← finExpect_indicator_eq_finProb]
      rfl
    rw [hrew]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun ω _ => ?_)
    refine Measurable.ite ?_ measurable_const measurable_const
    have hset :
        {z : S | ∃ v ∈ T.leaves, vertexSurvives T D Ω (skip z) (bit z) ω v} =
          ⋃ v ∈ T.leaves, ⋂ u : T.V,
            if h : u ≠ T.root ∧ T.IsAnc u v then
              {z : S | skip z u ≠ false} ∪
                {z : S | bit z ⟨T.depth u - 1, by
                  have h1 := depth_pos_of_ne_root T h.1
                  have h2 := hD u
                  omega⟩ (ω ⟨T.depth u - 1, by
                  have h1 := depth_pos_of_ne_root T h.1
                  have h2 := hD u
                  omega⟩) u = true}
            else Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop, vertexSurvives]
      refine exists_congr fun v => and_congr_right fun _ => forall_congr' fun u => ?_
      split_ifs with h
      · simp only [Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · intro hsurv
          by_cases hsf : skip z u = false
          · right
            obtain ⟨hk, hb⟩ := hsurv h.1 h.2 hsf
            exact hb
          · left; exact hsf
        · intro hor _ _ hsf
          rcases hor with hne | hb
          · exact absurd hsf hne
          · exact ⟨by have := depth_pos_of_ne_root T h.1; have := hD u; omega, hb⟩
      · simp only [Set.mem_univ, iff_true]
        intro hne hanc
        exact absurd ⟨hne, hanc⟩ h
    rw [hset]
    refine MeasurableSet.biUnion (Finset.countable_toSet T.leaves) fun v _ =>
      MeasurableSet.iInter fun u => ?_
    split_ifs with h
    · refine MeasurableSet.union ?_ ?_
      · exact (hskip_meas u (measurableSet_singleton false)).compl
      · exact hbit_meas _ _ u (measurableSet_singleton true)
    · exact MeasurableSet.univ
  have hp_int : Integrable p_surv ν := by
    refine Integrable.of_bound hp_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (finProb_nonneg _)]
    exact finProb_le_one _
  -- Pointwise Step 1 bound: `p_surv z ≤ 128 * κ (skip z)`.
  let κ : (T.V → Bool) → ℝ := fun σ => treeCapacity T.leaves (testedCommonCount T σ)
  have hpw : ∀ z : S, p_surv z ≤ 128 * κ (skip z) := fun z =>
    pointwise_survival_le T D hD Ω (skip z) (bit z) (hfair z) (hcomp z) (hpair z)
  obtain ⟨hκ_int, hκ_eval⟩ :=
    integral_comp_skip ν T skip hskip_meas (fun σ => 128 * κ σ)
  -- Assemble Step 1 + Step 2.
  let α : (T.V → Bool) → ℝ := fun σ => (ν {z : S | skip z = σ}).toReal
  have hα_nn : ∀ σ, 0 ≤ α σ := fun _ => ENNReal.toReal_nonneg
  have hstep1 : ∫ z, p_surv z ∂ν ≤ 128 * ∑ σ : T.V → Bool, α σ * κ σ := by
    calc
      ∫ z, p_surv z ∂ν ≤ ∫ z, 128 * κ (skip z) ∂ν :=
        integral_mono hp_int hκ_int hpw
      _ = ∑ σ : T.V → Bool, α σ * (128 * κ σ) := hκ_eval
      _ = 128 * ∑ σ : T.V → Bool, α σ * κ σ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
  have hstep2 := capacity_integration_finite T α hα_nn
  have hrhs_eq :
      Finset.sup' T.leaves T.hleaves_ne
        (fun v => ∑ σ : T.V → Bool, α σ * (2 : ℝ) ^ (T.skipCount σ v)) =
      Finset.sup' T.leaves T.hleaves_ne
        (fun v => ∫ z, (2 : ℝ) ^ (T.skipCount (skip z) v) ∂ν) := by
    refine Finset.sup'_congr T.hleaves_ne rfl fun v _ => ?_
    exact (integral_comp_skip ν T skip hskip_meas (fun σ => (2 : ℝ) ^ (T.skipCount σ v))).2.symm
  calc
    ∫ z, p_surv z ∂ν ≤ 128 * ∑ σ : T.V → Bool, α σ * κ σ := hstep1
    _ ≤ 128 * (treeCapacity T.leaves T.commonDepth *
          Finset.sup' T.leaves T.hleaves_ne
            (fun v => ∑ σ : T.V → Bool, α σ * (2 : ℝ) ^ (T.skipCount σ v))) :=
      mul_le_mul_of_nonneg_left hstep2 (by norm_num)
    _ = 128 * treeCapacity T.leaves T.commonDepth *
          Finset.sup' T.leaves T.hleaves_ne
            (fun v => ∫ z, (2 : ℝ) ^ (T.skipCount (skip z) v) ∂ν) := by
      rw [hrhs_eq, mul_assoc]

end HaloDisproof
