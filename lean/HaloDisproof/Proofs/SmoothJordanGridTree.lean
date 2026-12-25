/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Data.Int.Interval

/-! # Triadic Grid Approximation and Embedded Spanning Tree in `ℤ²`

Given a bounded connected open planar set `Ω ⊂ ℝ²`, a point `x₀ ∈ Ω`, and `ε > 0`, constructs:
- a triadic scale `h = 3^{-m} > 0`,
- a finite 4-connected vertex set `S : Finset (ℤ × ℤ)` with `(0, 0) ∈ S`,
- an embedded spanning tree `IsGridTree S E` on `S`,
such that every closed grid square `gridCell h x₀ v` (`v ∈ S`) lies inside `Ω` and
`volume (Ω \ ⋃ v ∈ S, gridCell h x₀ v) < ENNReal.ofReal (ε / 6)`. -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset Filter Topology
open scoped ENNReal NNReal Classical

/-- The four cardinal unit steps on `ℤ²`: `0 = E`, `1 = N`, `2 = W`, `3 = S`. -/
def gridStep (v : ℤ × ℤ) (d : Fin 4) : ℤ × ℤ :=
  match d with
  | ⟨0, _⟩ => (v.1 + 1, v.2)
  | ⟨1, _⟩ => (v.1, v.2 + 1)
  | ⟨2, _⟩ => (v.1 - 1, v.2)
  | ⟨3, _⟩ => (v.1, v.2 - 1)

lemma gridStep_opp (v : ℤ × ℤ) (d : Fin 4) : gridStep (gridStep v d) (d + 2) = v := by
  fin_cases d <;> simp [gridStep]

lemma gridStep_ne (v : ℤ × ℤ) (d : Fin 4) : gridStep v d ≠ v := by
  fin_cases d <;> intro h <;> simp [gridStep, Prod.ext_iff] at h

lemma gridStep_inj (v : ℤ × ℤ) : Function.Injective (gridStep v) := by
  intro d₁ d₂ h
  fin_cases d₁ <;> fin_cases d₂ <;> simp [gridStep] at h ⊢ <;> omega

lemma gridStep_left_inj (d : Fin 4) : Function.Injective (fun v => gridStep v d) := by
  intro u v h
  have := congrArg (fun w => gridStep w (d + 2)) h
  simpa [gridStep_opp] using this

/-- Inductive characterization of a finite rooted spanning tree embedded in `ℤ²` with root `(0, 0)`
and symmetric directed edge indicator `E : (ℤ × ℤ) → Fin 4 → Bool`. -/
inductive IsGridTree : Finset (ℤ × ℤ) → ((ℤ × ℤ) → Fin 4 → Bool) → Prop where
  | single :
      IsGridTree {(0, 0)} (fun _ _ => false)
  | attach {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool}
      (hT : IsGridTree S E) (u : ℤ × ℤ) (d : Fin 4)
      (hu : u ∈ S) (hw : gridStep u d ∉ S) :
      IsGridTree (insert (gridStep u d) S)
        (fun v dir =>
          if (v = u ∧ dir = d) ∨ (v = gridStep u d ∧ dir = d + 2)
          then true else E v dir)

lemma IsGridTree.root_mem {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool}
    (hT : IsGridTree S E) : (0, 0) ∈ S := by
  induction hT with
  | single => simp
  | attach _ _ _ _ _ ih => exact Finset.mem_insert_of_mem ih

lemma IsGridTree.edge_mem {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool}
    (hT : IsGridTree S E) {v : ℤ × ℤ} {d : Fin 4} (he : E v d = true) :
    v ∈ S ∧ gridStep v d ∈ S := by
  induction hT with
  | single => simp at he
  | attach hT' u d₀ hu hw ih =>
    dsimp only at he
    split_ifs at he with hcond
    · rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self _ _⟩
      · rw [gridStep_opp]
        exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu⟩
    · rcases ih he with ⟨hv, hvd⟩
      exact ⟨Finset.mem_insert_of_mem hv, Finset.mem_insert_of_mem hvd⟩

lemma IsGridTree.edge_symm {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool}
    (hT : IsGridTree S E) (v : ℤ × ℤ) (d : Fin 4) :
    E (gridStep v d) (d + 2) = E v d := by
  induction hT with
  | single => rfl
  | attach hT' u d₀ hu hw ih =>
    dsimp only
    have hiff :
        ((gridStep v d = u ∧ d + 2 = d₀) ∨ (gridStep v d = gridStep u d₀ ∧ d + 2 = d₀ + 2)) ↔
        ((v = u ∧ d = d₀) ∨ (v = gridStep u d₀ ∧ d = d₀ + 2)) := by
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · right
          have hd : d = d₀ + 2 := by fin_cases d <;> fin_cases d₀ <;> simp_all
          subst hd
          have hv : v = gridStep u d₀ := by
            calc v = gridStep (gridStep v (d₀ + 2)) ((d₀ + 2) + 2) := (gridStep_opp _ _).symm
              _ = gridStep u d₀ := by
                rw [h1]
                have hd2 : (d₀ + 2 : Fin 4) + 2 = d₀ := by fin_cases d₀ <;> decide
                rw [hd2]
          exact ⟨hv, rfl⟩
        · left
          have hd : d = d₀ := by fin_cases d <;> fin_cases d₀ <;> simp_all
          subst hd
          exact ⟨gridStep_left_inj d h1, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inr ⟨rfl, rfl⟩
        · left
          refine ⟨?_, ?_⟩
          · exact gridStep_opp u d₀
          · fin_cases d₀ <;> decide
    by_cases h : (v = u ∧ d = d₀) ∨ (v = gridStep u d₀ ∧ d = d₀ + 2)
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, ih]

/-- Center of cell `v ∈ ℤ²` in the grid of mesh `h` shifted by `x₀`. -/
def gridCenter (h : ℝ) (x₀ : Euc 2) (v : ℤ × ℤ) : Euc 2 :=
  fun i => if i = 0 then x₀ 0 + h * (v.1 : ℝ) else x₀ 1 + h * (v.2 : ℝ)

/-- Closed grid square of side `h` centered at `gridCenter h x₀ v`. -/
def gridCell (h : ℝ) (x₀ : Euc 2) (v : ℤ × ℤ) : Set (Euc 2) :=
  Metric.closedBall (gridCenter h x₀ v) (h / 2)

lemma mem_gridCell_iff {h : ℝ} (hh : 0 < h) (x₀ : Euc 2) (v : ℤ × ℤ) (z : Euc 2) :
    z ∈ gridCell h x₀ v ↔
      |z 0 - (x₀ 0 + h * (v.1 : ℝ))| ≤ h / 2 ∧ |z 1 - (x₀ 1 + h * (v.2 : ℝ))| ≤ h / 2 := by
  unfold gridCell gridCenter
  rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
  constructor
  · intro H
    refine ⟨?_, ?_⟩
    · simpa [Real.dist_eq] using H 0
    · simpa [Real.dist_eq] using H 1
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · simpa [Real.dist_eq] using h0
    · simpa [Real.dist_eq] using h1

lemma isClosed_gridCell (h : ℝ) (x₀ : Euc 2) (v : ℤ × ℤ) : IsClosed (gridCell h x₀ v) :=
  Metric.isClosed_closedBall

lemma gridCenter_mem_gridCell {h : ℝ} (hh : 0 < h) (x₀ : Euc 2) (v : ℤ × ℤ) :
    gridCenter h x₀ v ∈ gridCell h x₀ v :=
  Metric.mem_closedBall_self (by positivity)

lemma exists_mem_gridCell {h : ℝ} (hh : 0 < h) (x₀ z : Euc 2) :
    ∃ v : ℤ × ℤ, z ∈ gridCell h x₀ v := by
  let a : ℤ := ⌊(z 0 - x₀ 0) / h + 1 / 2⌋
  let b : ℤ := ⌊(z 1 - x₀ 1) / h + 1 / 2⌋
  refine ⟨(a, b), (mem_gridCell_iff hh x₀ (a, b) z).mpr ⟨?_, ?_⟩⟩
  · have ha1 : (a : ℝ) ≤ (z 0 - x₀ 0) / h + 1 / 2 := Int.floor_le _
    have ha2 : (z 0 - x₀ 0) / h + 1 / 2 < (a : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (a : ℝ) * h ≤ (z 0 - x₀ 0) + h / 2 := by
      have := mul_le_mul_of_nonneg_right ha1 hh.le
      field_simp at this ⊢; linarith
    have h2 : (z 0 - x₀ 0) + h / 2 < ((a : ℝ) + 1) * h := by
      have := mul_lt_mul_of_pos_right ha2 hh
      field_simp at this ⊢; linarith
    rw [abs_le]; constructor <;> linarith
  · have hb1 : (b : ℝ) ≤ (z 1 - x₀ 1) / h + 1 / 2 := Int.floor_le _
    have hb2 : (z 1 - x₀ 1) / h + 1 / 2 < (b : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (b : ℝ) * h ≤ (z 1 - x₀ 1) + h / 2 := by
      have := mul_le_mul_of_nonneg_right hb1 hh.le
      field_simp at this ⊢; linarith
    have h2 : (z 1 - x₀ 1) + h / 2 < ((b : ℝ) + 1) * h := by
      have := mul_lt_mul_of_pos_right hb2 hh
      field_simp at this ⊢; linarith
    rw [abs_le]; constructor <;> linarith

lemma gridCell_subset_closedBall_of_mem {h : ℝ} (_hh : 0 < h) (x₀ z : Euc 2) (v : ℤ × ℤ)
    (hz : z ∈ gridCell h x₀ v) :
    gridCell h x₀ v ⊆ Metric.closedBall z h := by
  intro y hy
  rw [Metric.mem_closedBall]
  calc dist y z ≤ dist y (gridCenter h x₀ v) + dist (gridCenter h x₀ v) z := dist_triangle _ _ _
    _ = dist y (gridCenter h x₀ v) + dist z (gridCenter h x₀ v) := by rw [dist_comm z]
    _ ≤ h / 2 + h / 2 := add_le_add (Metric.mem_closedBall.mp hy) (Metric.mem_closedBall.mp hz)
    _ = h := by ring

/-- Triadic mesh scale `h_n = 3^{-n}`. -/
def triMesh (n : ℕ) : ℝ := (3 : ℝ) ^ (-(n : ℤ))

lemma triMesh_pos (n : ℕ) : 0 < triMesh n := by
  unfold triMesh; positivity

lemma triMesh_succ (n : ℕ) : triMesh n = 3 * triMesh (n + 1) := by
  unfold triMesh
  rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  norm_num; ring

lemma triMesh_tendsto_zero : Tendsto triMesh atTop (𝓝 0) := by
  have h1 : (fun n : ℕ => ((1 / 3 : ℝ) ^ n)) = triMesh := by
    ext n; unfold triMesh
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [← h1]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- One triadic refinement splits a closed cell into 9 centered subcells `3 v + (i, j)` with `i, j ∈ {-1, 0, 1}`. -/
lemma gridCell_tri_subdiv (n : ℕ) (x₀ : Euc 2) (v : ℤ × ℤ) :
    gridCell (triMesh n) x₀ v =
      ⋃ i ∈ ({-1, 0, 1} : Finset ℤ), ⋃ j ∈ ({-1, 0, 1} : Finset ℤ),
        gridCell (triMesh (n + 1)) x₀ (3 * v.1 + i, 3 * v.2 + j) := by
  have hpos := triMesh_pos (n + 1)
  have hpos0 := triMesh_pos n
  have h3 := triMesh_succ n
  ext z
  simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton]
  rw [mem_gridCell_iff hpos0]
  constructor
  · rintro ⟨hx, hy⟩
    have split1 : ∀ (t : ℝ) (a : ℤ), |t - (3 * triMesh (n + 1)) * (a : ℝ)| ≤ 3 * triMesh (n + 1) / 2 →
        ∃ i : ℤ, (i = -1 ∨ i = 0 ∨ i = 1) ∧ |t - triMesh (n + 1) * ((3 * a + i : ℤ) : ℝ)| ≤ triMesh (n + 1) / 2 := by
      intro t a ht
      rw [abs_le] at ht
      by_cases hlow : t - 3 * triMesh (n + 1) * (a : ℝ) ≤ -triMesh (n + 1) / 2
      · refine ⟨-1, Or.inl rfl, ?_⟩
        rw [abs_le]; push_cast; constructor <;> linarith
      · by_cases hmid : t - 3 * triMesh (n + 1) * (a : ℝ) ≤ triMesh (n + 1) / 2
        · refine ⟨0, Or.inr (Or.inl rfl), ?_⟩
          rw [abs_le]; push_cast; constructor <;> linarith
        · refine ⟨1, Or.inr (Or.inr rfl), ?_⟩
          rw [abs_le]; push_cast; constructor <;> linarith
    have hx' : |(z 0 - x₀ 0) - 3 * triMesh (n + 1) * (v.1 : ℝ)| ≤ 3 * triMesh (n + 1) / 2 := by
      rw [← h3]; simpa [sub_add_eq_sub_sub] using hx
    have hy' : |(z 1 - x₀ 1) - 3 * triMesh (n + 1) * (v.2 : ℝ)| ≤ 3 * triMesh (n + 1) / 2 := by
      rw [← h3]; simpa [sub_add_eq_sub_sub] using hy
    rcases split1 (z 0 - x₀ 0) v.1 hx' with ⟨i, hi, hxi⟩
    rcases split1 (z 1 - x₀ 1) v.2 hy' with ⟨j, hj, hyj⟩
    refine ⟨i, hi, j, hj, (mem_gridCell_iff hpos _ _ _).mpr ⟨?_, ?_⟩⟩
    · simpa [sub_add_eq_sub_sub] using hxi
    · simpa [sub_add_eq_sub_sub] using hyj
  · rintro ⟨i, hi, j, hj, hz⟩
    rw [mem_gridCell_iff hpos] at hz
    rcases hz with ⟨hxi, hyj⟩
    rw [abs_le] at hxi hyj
    rw [h3, abs_le, abs_le]
    have hi_le : |(i : ℝ)| ≤ 1 := by rcases hi with rfl | rfl | rfl <;> norm_num
    have hj_le : |(j : ℝ)| ≤ 1 := by rcases hj with rfl | rfl | rfl <;> norm_num
    rw [abs_le] at hi_le hj_le
    push_cast at hxi hyj
    constructor
    · constructor <;> nlinarith
    · constructor <;> nlinarith

lemma gridCenter_tri_scale (n k : ℕ) (x₀ : Euc 2) (v : ℤ × ℤ) :
    gridCenter (triMesh (n + k)) x₀ ((3 : ℤ) ^ k * v.1, (3 : ℤ) ^ k * v.2) =
      gridCenter (triMesh n) x₀ v := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : triMesh (n + k) = 3 * triMesh (n + (k + 1)) := by
      simpa [Nat.add_assoc] using triMesh_succ (n + k)
    ext i
    have ih_i := congrFun ih i
    simp only [gridCenter] at ih_i ⊢
    split_ifs at ih_i ⊢ <;> {
      rw [← ih_i, hstep]
      push_cast
      ring
    }

/-- Finite set of all level-`n` grid cells contained in a bounded set `Ω`. -/
def cellsIn (Ω : Set (Euc 2)) (x₀ : Euc 2) (n : ℕ) (hΩ_bdd : Bornology.IsBounded Ω) :
    Finset (ℤ × ℤ) :=
  let R : ℝ := Classical.choose (hΩ_bdd.subset_closedBall x₀)
  let M : ℤ := ⌈max R 0 / triMesh n⌉ + 1
  (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).filter (fun v => gridCell (triMesh n) x₀ v ⊆ Ω)

lemma mem_cellsIn_iff (Ω : Set (Euc 2)) (x₀ : Euc 2) (n : ℕ) (hΩ_bdd : Bornology.IsBounded Ω)
    (v : ℤ × ℤ) :
    v ∈ cellsIn Ω x₀ n hΩ_bdd ↔ gridCell (triMesh n) x₀ v ⊆ Ω := by
  unfold cellsIn
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hsub
  set R : ℝ := Classical.choose (hΩ_bdd.subset_closedBall x₀)
  have hR : Ω ⊆ Metric.closedBall x₀ R := Classical.choose_spec (hΩ_bdd.subset_closedBall x₀)
  have hpos := triMesh_pos n
  have hc_mem : gridCenter (triMesh n) x₀ v ∈ Metric.closedBall x₀ R :=
    hR (hsub (gridCenter_mem_gridCell hpos x₀ v))
  rw [Metric.mem_closedBall] at hc_mem
  have hR_nn : 0 ≤ max R 0 := le_max_right R 0
  have hc_dist : dist (gridCenter (triMesh n) x₀ v) x₀ ≤ max R 0 :=
    le_trans hc_mem (le_max_left R 0)
  rw [dist_pi_le_iff hR_nn] at hc_dist
  have h0 : |triMesh n * (v.1 : ℝ)| ≤ max R 0 := by
    have := hc_dist 0
    simpa [gridCenter, Real.dist_eq] using this
  have h1 : |triMesh n * (v.2 : ℝ)| ≤ max R 0 := by
    have := hc_dist 1
    simpa [gridCenter, Real.dist_eq] using this
  have hdiv : ∀ a : ℤ, |triMesh n * (a : ℝ)| ≤ max R 0 →
      -(⌈max R 0 / triMesh n⌉ + 1) ≤ a ∧ a ≤ ⌈max R 0 / triMesh n⌉ + 1 := by
    intro a ha
    rw [abs_mul, abs_of_pos hpos] at ha
    have ha' : |(a : ℝ)| ≤ max R 0 / triMesh n := (le_div_iff₀' hpos).mpr ha
    have hceil : max R 0 / triMesh n ≤ (⌈max R 0 / triMesh n⌉ : ℝ) := Int.le_ceil _
    have habs : |(a : ℝ)| ≤ (⌈max R 0 / triMesh n⌉ + 1 : ℤ) := by
      push_cast; linarith
    rw [abs_le] at habs
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  exact ⟨hdiv v.1 h0, hdiv v.2 h1⟩

/-- 4-connectivity reachability inside a finite set `S ⊆ ℤ²`. -/
def GridReach (S : Finset (ℤ × ℤ)) : (ℤ × ℤ) → (ℤ × ℤ) → Prop :=
  Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ d : Fin 4, b = gridStep a d)

lemma gridReach_symm {S : Finset (ℤ × ℤ)} {u v : ℤ × ℤ} (h : GridReach S u v) :
    GridReach S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨ha, hb, d, rfl⟩
    exact Relation.ReflTransGen.head ⟨hb, ha, d + 2, (gridStep_opp _ _).symm⟩ ih

lemma gridReach_subtile_step {Ω : Set (Euc 2)} {x₀ : Euc 2} {n : ℕ}
    {hΩ_bdd : Bornology.IsBounded Ω} {v : ℤ × ℤ}
    (hv : v ∈ cellsIn Ω x₀ n hΩ_bdd) (i j : ℤ)
    (hi : i ∈ ({-1, 0, 1} : Finset ℤ)) (hj : j ∈ ({-1, 0, 1} : Finset ℤ)) :
    GridReach (cellsIn Ω x₀ (n + 1) hΩ_bdd) (3 * v.1, 3 * v.2) (3 * v.1 + i, 3 * v.2 + j) := by
  have hmem : ∀ a b : ℤ, a ∈ ({-1, 0, 1} : Finset ℤ) → b ∈ ({-1, 0, 1} : Finset ℤ) →
      (3 * v.1 + a, 3 * v.2 + b) ∈ cellsIn Ω x₀ (n + 1) hΩ_bdd := by
    intro a b ha hb
    rw [mem_cellsIn_iff]
    intro z hz
    apply (mem_cellsIn_iff _ _ _ _ _).mp hv
    rw [gridCell_tri_subdiv]
    exact Set.mem_biUnion ha (Set.mem_biUnion hb hz)
  have h00 : (3 * v.1, 3 * v.2) ∈ cellsIn Ω x₀ (n + 1) hΩ_bdd := by
    simpa using hmem 0 0 (by simp) (by simp)
  have h1 : GridReach (cellsIn Ω x₀ (n + 1) hΩ_bdd) (3 * v.1, 3 * v.2) (3 * v.1 + i, 3 * v.2) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Relation.ReflTransGen.single ⟨h00, by simpa using hmem (-1) 0 (by simp) (by simp),
        2, by simp [gridStep]; omega⟩
    · simp; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨h00, by simpa using hmem 1 0 (by simp) (by simp),
        0, by simp [gridStep]⟩
  have hi0 : (3 * v.1 + i, 3 * v.2) ∈ cellsIn Ω x₀ (n + 1) hΩ_bdd := by
    simpa using hmem i 0 hi (by simp)
  have h2 : GridReach (cellsIn Ω x₀ (n + 1) hΩ_bdd) (3 * v.1 + i, 3 * v.2) (3 * v.1 + i, 3 * v.2 + j) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact Relation.ReflTransGen.single ⟨hi0, hmem i (-1) hi (by simp),
        3, by simp [gridStep]; omega⟩
    · simp; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨hi0, hmem i 1 hi (by simp),
        1, by simp [gridStep]⟩
  exact h1.trans h2

/-- Any finite 4-connected subset `S ⊆ ℤ²` containing `(0, 0)` admits an embedded spanning tree. -/
lemma exists_isGridTree_of_connected (S : Finset (ℤ × ℤ))
    (h0 : (0, 0) ∈ S)
    (hconn : ∀ v ∈ S, GridReach S (0, 0) v) :
    ∃ E : (ℤ × ℤ) → Fin 4 → Bool, IsGridTree S E := by
  suffices hbuild : ∀ (k : ℕ) (A : Finset (ℤ × ℤ)) (E : (ℤ × ℤ) → Fin 4 → Bool),
      IsGridTree A E → A ⊆ S → (S \ A).card = k →
      ∃ E' : (ℤ × ℤ) → Fin 4 → Bool, IsGridTree S E' by
    exact hbuild (S \ {(0, 0)}).card {(0, 0)} (fun _ _ => false)
      IsGridTree.single (Finset.singleton_subset_iff.mpr h0) rfl
  intro k
  induction k with
  | zero =>
    intro A E hT hAS hcard
    have hSA : S ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    have hEq : A = S := Finset.Subset.antisymm hAS hSA
    exact ⟨E, hEq ▸ hT⟩
  | succ k ih =>
    intro A E hT hAS hcard
    have hne : (S \ A).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨target, htarget⟩
    have htargetS : target ∈ S := (Finset.mem_sdiff.mp htarget).1
    have htargetA : target ∉ A := (Finset.mem_sdiff.mp htarget).2
    -- Walk along the `GridReach` path from `(0, 0) ∈ A` to `target ∉ A` to find a crossing edge.
    have hcross : ∀ {x y : ℤ × ℤ}, GridReach S x y → x ∈ A → y ∉ A →
        ∃ u ∈ A, ∃ d : Fin 4, gridStep u d ∈ S ∧ gridStep u d ∉ A := by
      intro x y hxy hx hy
      induction hxy with
      | refl => exact absurd hx hy
      | @tail b c hxb hbc ih_path =>
        by_cases hbA : b ∈ A
        · rcases hbc with ⟨_, hcS, d, rfl⟩
          exact ⟨b, hbA, d, hcS, hy⟩
        · exact ih_path hbA
    rcases hcross (hconn target htargetS) hT.root_mem htargetA with ⟨u, huA, d, hwS, hwA⟩
    let A' := insert (gridStep u d) A
    let E' := fun v dir =>
      if (v = u ∧ dir = d) ∨ (v = gridStep u d ∧ dir = d + 2) then true else E v dir
    have hT' : IsGridTree A' E' := IsGridTree.attach hT u d huA hwA
    have hA'S : A' ⊆ S := Finset.insert_subset hwS hAS
    have hcard' : (S \ A').card = k := by
      have hdiff : S \ A' = (S \ A).erase (gridStep u d) := by
        ext x; simp [A', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        tauto
      rw [hdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hwS, hwA⟩), hcard]
      simp
    exact ih A' E' hT' hA'S hcard'

/-- Main theorem of Step 1: every bounded connected open set `Ω ⊂ ℝ²` with `x₀ ∈ Ω` and `ε > 0`
admits a triadic grid scale `h > 0` and an embedded spanning tree `IsGridTree S E` whose closed
grid squares lie inside `Ω` and cover `Ω` up to measure strictly less than `ε / 6`. -/
theorem exists_gridTree_approx
    (Ω : Set (Euc 2)) (x₀ : Euc 2) (ε : ℝ)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_conn : IsConnected Ω) (hx₀ : x₀ ∈ Ω) (hε : 0 < ε) :
    ∃ (h : ℝ) (S : Finset (ℤ × ℤ)) (E : (ℤ × ℤ) → Fin 4 → Bool),
      0 < h ∧
      IsGridTree S E ∧
      (∀ v ∈ S, gridCell h x₀ v ⊆ Ω) ∧
      volume (Ω \ ⋃ v ∈ S, gridCell h x₀ v) < ENNReal.ofReal (ε / 6) := by
  -- Step 1: Exhaust `Ω` by triadic closed grid-cell unions `U n`.
  let U : ℕ → Set (Euc 2) := fun n =>
    ⋃ v ∈ cellsIn Ω x₀ n hΩ_bdd, gridCell (triMesh n) x₀ v
  have hU_sub : ∀ n, U n ⊆ Ω := by
    intro n z hz
    simp only [U, Set.mem_iUnion] at hz
    rcases hz with ⟨v, hv, hzv⟩
    exact (mem_cellsIn_iff Ω x₀ n hΩ_bdd v).mp hv hzv
  have hU_mono : Monotone U := by
    refine monotone_nat_of_le_succ fun n z hz => ?_
    simp only [U, Set.mem_iUnion] at hz ⊢
    rcases hz with ⟨v, hv, hzv⟩
    rw [gridCell_tri_subdiv] at hzv
    simp only [Set.mem_iUnion] at hzv
    rcases hzv with ⟨i, hi, j, hj, hzij⟩
    refine ⟨(3 * v.1 + i, 3 * v.2 + j), ?_, hzij⟩
    rw [mem_cellsIn_iff]
    intro y hy
    apply (mem_cellsIn_iff Ω x₀ n hΩ_bdd v).mp hv
    rw [gridCell_tri_subdiv]
    exact Set.mem_biUnion hi (Set.mem_biUnion hj hy)
  have hU_iUnion : (⋃ n, U n) = Ω := by
    apply Set.Subset.antisymm (Set.iUnion_subset hU_sub)
    intro z hz
    rcases Metric.isOpen_iff.mp hΩ_open z hz with ⟨ρ, hρ_pos, hball⟩
    rcases (Metric.tendsto_atTop.mp triMesh_tendsto_zero (ρ / 2) (half_pos hρ_pos)) with ⟨n, hn⟩
    have hhn : triMesh n < ρ / 2 := by
      have := hn n le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (triMesh_pos n)] at this
      exact this
    rcases exists_mem_gridCell (triMesh_pos n) x₀ z with ⟨v, hzv⟩
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_biUnion ?_ hzv⟩
    rw [Finset.mem_coe, mem_cellsIn_iff]
    intro y hy
    have hyd : dist y z ≤ triMesh n :=
      Metric.mem_closedBall.mp (gridCell_subset_closedBall_of_mem (triMesh_pos n) x₀ z v hzv hy)
    exact hball (Metric.mem_ball.mpr (by linarith))
  -- Step 2: By continuity from above of finite Lebesgue measure, pick `n₀` with loss `< ε / 6`.
  have hΩ_fin : volume Ω ≠ ⊤ := by
    rcases hΩ_bdd.subset_closedBall x₀ with ⟨R, hR⟩
    exact ne_top_of_le_ne_top (measure_closedBall_lt_top.ne) (measure_mono hR)
  have hDiff_tendsto : Tendsto (fun n => volume (Ω \ U n)) atTop (𝓝 0) := by
    have hanti : Antitone (fun n => Ω \ U n) := fun m n hmn =>
      Set.sdiff_subset_sdiff_right (hU_mono hmn)
    have hmeas : ∀ n, NullMeasurableSet (Ω \ U n) volume := fun n =>
      (hΩ_open.measurableSet.diff
        (Finset.measurableSet_biUnion _ fun v _ => (isClosed_gridCell _ _ _).measurableSet)).nullMeasurableSet
    have hfin0 : volume (Ω \ U 0) ≠ ⊤ := ne_top_of_le_ne_top hΩ_fin (measure_mono Set.sdiff_subset)
    have hinter : (⋂ n, (Ω \ U n)) = ∅ := by
      ext z; simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_forall]
      by_cases hz : z ∈ Ω
      · have hzU : z ∈ ⋃ n, U n := hU_iUnion.symm ▸ hz
        rcases Set.mem_iUnion.mp hzU with ⟨n, hzn⟩
        exact ⟨n, fun h => h.2 hzn⟩
      · exact ⟨0, fun h => hz h.1⟩
    have ht := MeasureTheory.tendsto_measure_iInter_atTop hmeas hanti ⟨0, hfin0⟩
    rwa [hinter, measure_empty] at ht
  -- Also ensure `(0, 0) ∈ cellsIn Ω x₀ n₀`.
  rcases Metric.isOpen_iff.mp hΩ_open x₀ hx₀ with ⟨ρ₀, hρ₀_pos, hball₀⟩
  rcases (Metric.tendsto_atTop.mp triMesh_tendsto_zero (ρ₀ / 2) (half_pos hρ₀_pos)) with ⟨n_root, hn_root⟩
  have hEpsPos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 6) := ENNReal.ofReal_pos.mpr (by positivity)
  have hev : ∀ᶠ n in atTop, volume (Ω \ U n) < ENNReal.ofReal (ε / 6) :=
    hDiff_tendsto.eventually (Iio_mem_nhds hEpsPos)
  rcases Filter.eventually_atTop.mp hev with ⟨n_vol, hn_vol⟩
  let n₀ := max n_root n_vol
  have hn₀_vol : volume (Ω \ U n₀) < ENNReal.ofReal (ε / 6) := hn_vol n₀ (le_max_right _ _)
  let S₀ := cellsIn Ω x₀ n₀ hΩ_bdd
  -- Step 3: Connect every cell center of `S₀` to `x₀` by a path inside `Ω`.
  have hΩ_pconn : IsPathConnected Ω := hΩ_open.isConnected_iff_isPathConnected.mp hΩ_conn
  have hpath : ∀ v ∈ S₀, ∃ p : Path x₀ (gridCenter (triMesh n₀) x₀ v), ∀ t, p t ∈ Ω := by
    intro v hv
    have hv_mem : gridCenter (triMesh n₀) x₀ v ∈ Ω :=
      (mem_cellsIn_iff Ω x₀ n₀ hΩ_bdd v).mp hv (gridCenter_mem_gridCell (triMesh_pos n₀) x₀ v)
    rcases hΩ_pconn.joinedIn x₀ hx₀ (gridCenter (triMesh n₀) x₀ v) hv_mem with ⟨p, hp⟩
    exact ⟨p, hp⟩
  let pathOf : (v : ℤ × ℤ) → Path x₀ (gridCenter (triMesh n₀) x₀ v) := fun v =>
    if hv : v ∈ S₀ then Classical.choose (hpath v hv)
    else
      { toFun := fun t => (1 - (t : ℝ)) • x₀ + (t : ℝ) • gridCenter (triMesh n₀) x₀ v
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
  have hpath_mem : ∀ v (hv : v ∈ S₀) (t : unitInterval), pathOf v t ∈ Ω := by
    intro v hv t
    dsimp only [pathOf]
    rw [dite_eq_left hv]
    exact Classical.choose_spec (hpath v hv) t
  -- Compact union of all paths inside open `Ω` has a positive clearance `ρ_path > 0`.
  let K : Set (Euc 2) := ⋃ v ∈ S₀, Set.range (pathOf v)
  have hK_compact : IsCompact K :=
    S₀.isCompact_biUnion fun v _ => isCompact_range (pathOf v).continuous
  have hK_sub : K ⊆ Ω := by
    intro z hz
    simp only [K, Set.mem_iUnion, Set.mem_range] at hz
    rcases hz with ⟨v, hv, t, rfl⟩
    exact hpath_mem v hv t
  have hclear : ∃ ρ > 0, ∀ z ∈ K, Metric.closedBall z ρ ⊆ Ω := by
    let rad : Euc 2 → ℝ := fun z =>
      if hz : z ∈ Ω then Classical.choose (Metric.isOpen_iff.mp hΩ_open z hz) / 2 else 1
    have hrad_pos : ∀ z, 0 < rad z := by
      intro z; dsimp only [rad]; split_ifs with hz
      · exact half_pos (Classical.choose_spec (Metric.isOpen_iff.mp hΩ_open z hz)).1
      · exact zero_lt_one
    have hcov : K ⊆ ⋃ z ∈ K, Metric.ball z (rad z) := fun z hz =>
      Set.mem_biUnion hz (Metric.mem_ball_self (hrad_pos z))
    rcases hK_compact.elim_finite_subcover_image
      (fun z _ => Metric.isOpen_ball) hcov with ⟨F, hFK, hF_fin, hF_cov⟩
    by_cases hFe : F = ∅
    · refine ⟨1, zero_lt_one, fun z hz => ?_⟩
      have := hF_cov hz; rw [hFe] at this; simp at this
    · have hF_ne : hF_fin.toFinset.Nonempty := by
        rw [Set.Finite.toFinset_nonempty]
        exact Set.nonempty_iff_ne_empty.mpr hFe
      let ρ := (hF_fin.toFinset.inf' hF_ne rad) / 2
      have hρ_pos : 0 < ρ := by
        apply half_pos
        rw [Finset.lt_inf'_iff]
        intro z _; exact hrad_pos z
      refine ⟨ρ, hρ_pos, fun z hz y hy => ?_⟩
      have hzF := hF_cov hz
      simp only [Set.mem_iUnion] at hzF
      rcases hzF with ⟨c, hcF, hzc⟩
      have hcΩ : c ∈ Ω := hK_sub (hFK hcF)
      have hc_spec := Classical.choose_spec (Metric.isOpen_iff.mp hΩ_open c hcΩ)
      have hρ_le : ρ < rad c := by
        have h1 : hF_fin.toFinset.inf' hF_ne rad ≤ rad c :=
          Finset.inf'_le rad (hF_fin.mem_toFinset.mpr hcF)
        have h2 : 0 < rad c := hrad_pos c
        dsimp only [ρ]; linarith
      have hrad_eq : rad c = Classical.choose (Metric.isOpen_iff.mp hΩ_open c hcΩ) / 2 := by
        dsimp only [rad]; rw [dite_eq_left hcΩ]
      have hdist_yc : dist y c < Classical.choose (Metric.isOpen_iff.mp hΩ_open c hcΩ) := by
        calc dist y c ≤ dist y z + dist z c := dist_triangle _ _ _
          _ ≤ ρ + rad c :=
              add_le_add (Metric.mem_closedBall.mp hy) (le_of_lt (Metric.mem_ball.mp hzc))
          _ < Classical.choose (Metric.isOpen_iff.mp hΩ_open c hcΩ) := by linarith
      exact hc_spec.2 (Metric.mem_ball.mpr hdist_yc)
  rcases hclear with ⟨ρ_path, hρ_path_pos, hρ_path_sub⟩
  -- Step 4: Refine to level `m = n₀ + k` with `triMesh m < min (ρ₀ / 2) ρ_path`.
  rcases (Metric.tendsto_atTop.mp triMesh_tendsto_zero (min (ρ₀ / 2) ρ_path)
      (lt_min (half_pos hρ₀_pos) hρ_path_pos)) with ⟨m_min, hm_min⟩
  let k : ℕ := m_min
  let m : ℕ := n₀ + k
  have hm_lt : triMesh m < min (ρ₀ / 2) ρ_path := by
    have := hm_min m (Nat.le_add_left m_min n₀)
    rw [Real.dist_eq, sub_zero, abs_of_pos (triMesh_pos m)] at this
    exact this
  have hm_lt_root : triMesh m < ρ₀ / 2 := lt_of_lt_of_le hm_lt (min_le_left _ _)
  have hm_lt_path : triMesh m < ρ_path := lt_of_lt_of_le hm_lt (min_le_right _ _)
  let S_all := cellsIn Ω x₀ m hΩ_bdd
  have hroot_all : (0, 0) ∈ S_all := by
    rw [mem_cellsIn_iff]
    intro y hy
    apply hball₀
    rw [Metric.mem_ball]
    have h0 : gridCenter (triMesh m) x₀ (0, 0) = x₀ := by
      ext i; fin_cases i <;> simp [gridCenter]
    rw [gridCell, h0, Metric.mem_closedBall] at hy
    linarith
  -- Step 5: Take the 4-connected component `S` of `(0, 0)` in `S_all`.
  let S : Finset (ℤ × ℤ) := S_all.filter (fun v => GridReach S_all (0, 0) v)
  have hroot_S : (0, 0) ∈ S := Finset.mem_filter.mpr ⟨hroot_all, Relation.ReflTransGen.refl⟩
  have hS_conn : ∀ v ∈ S, GridReach S (0, 0) v := by
    intro v hv
    have hreach : GridReach S_all (0, 0) v := (Finset.mem_filter.mp hv).2
    -- Every intermediate vertex on the path from `(0, 0)` is also in `S`.
    suffices ∀ {a b : ℤ × ℤ}, GridReach S_all a b → GridReach S_all (0, 0) a → GridReach S a b from
      this hreach Relation.ReflTransGen.refl
    intro a b hab
    induction hab with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail b c h_ab h_bc ih_p =>
      intro ha
      have h0b : GridReach S_all (0, 0) b := ha.trans h_ab
      have h0c : GridReach S_all (0, 0) c := h0b.tail h_bc
      rcases h_bc with ⟨hb_all, hc_all, d, rfl⟩
      exact (ih_p ha).tail ⟨Finset.mem_filter.mpr ⟨hb_all, h0b⟩,
        Finset.mem_filter.mpr ⟨hc_all, h0c⟩, d, rfl⟩
  -- Step 6: Show every cell of `S₀` is covered by `S` (using path connectedness + corner bridge!).
  have hcenter_in_S : ∀ u ∈ S₀, ((3 : ℤ) ^ k * u.1, (3 : ℤ) ^ k * u.2) ∈ S := by
    intro u hu
    let A : Set (Euc 2) := ⋃ v ∈ S, gridCell (triMesh m) x₀ v
    let B : Set (Euc 2) := ⋃ v ∈ (S_all \ S), gridCell (triMesh m) x₀ v
    have hA_closed : IsClosed A :=
      S.finite_toSet.isClosed_biUnion fun v _ => isClosed_gridCell _ _ _
    have hB_closed : IsClosed B :=
      (S_all \ S).finite_toSet.isClosed_biUnion fun v _ => isClosed_gridCell _ _ _
    let p := pathOf u
    have hp_sub_K : Set.range p ⊆ K := by
      intro z hz; exact Set.mem_biUnion hu hz
    -- Every point of `range p` lies in `A ∪ B`.
    have hp_cov : Set.range p ⊆ A ∪ B := by
      rintro z ⟨t, rfl⟩
      rcases exists_mem_gridCell (triMesh_pos m) x₀ (p t) with ⟨v, hv⟩
      have hv_all : v ∈ S_all := by
        rw [mem_cellsIn_iff]
        intro y hy
        have h1 := gridCell_subset_closedBall_of_mem (triMesh_pos m) x₀ (p t) v hv hy
        have h2 : y ∈ Metric.closedBall (p t) ρ_path :=
          Metric.closedBall_subset_closedBall hm_lt_path.le h1
        exact hρ_path_sub (p t) (hp_sub_K ⟨t, rfl⟩) h2
      by_cases hvS : v ∈ S
      · exact Or.inl (Set.mem_biUnion hvS hv)
      · exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hv_all, hvS⟩) hv)
    -- `A` and `B` are disjoint on `range p`!
    have hp_disj : Set.range p ∩ (A ∩ B) = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hzp, hzA, hzB⟩
      simp only [A, B, Set.mem_iUnion] at hzA hzB
      rcases hzA with ⟨v₁, hv₁S, hzv₁⟩
      rcases hzB with ⟨v₂, hv₂B, hzv₂⟩
      have hv₁_all : v₁ ∈ S_all := (Finset.mem_filter.mp hv₁S).1
      have hv₁_r : GridReach S_all (0, 0) v₁ := (Finset.mem_filter.mp hv₁S).2
      have hv₂_all : v₂ ∈ S_all := (Finset.mem_sdiff.mp hv₂B).1
      have hv₂_notS : v₂ ∉ S := (Finset.mem_sdiff.mp hv₂B).2
      -- Since `z ∈ gridCell v₁ ∩ gridCell v₂`, `|v₁.1 - v₂.1| ≤ 1` and `|v₁.2 - v₂.2| ≤ 1`.
      have hpos := triMesh_pos m
      rcases (mem_gridCell_iff hpos x₀ v₁ z).mp hzv₁ with ⟨hx1, hy1⟩
      rcases (mem_gridCell_iff hpos x₀ v₂ z).mp hzv₂ with ⟨hx2, hy2⟩
      have hdx : |((v₂.1 - v₁.1 : ℤ) : ℝ)| ≤ 1 := by
        have hmul : triMesh m * |((v₂.1 - v₁.1 : ℤ) : ℝ)| ≤ triMesh m := by
          calc triMesh m * |((v₂.1 - v₁.1 : ℤ) : ℝ)|
              = |triMesh m * ((v₂.1 - v₁.1 : ℤ) : ℝ)| := by rw [abs_mul, abs_of_pos hpos]
            _ = |(z 0 - (x₀ 0 + triMesh m * v₁.1)) - (z 0 - (x₀ 0 + triMesh m * v₂.1))| := by
                congr 1; push_cast; ring
            _ ≤ |z 0 - (x₀ 0 + triMesh m * v₁.1)| + |z 0 - (x₀ 0 + triMesh m * v₂.1)| := abs_sub _ _
            _ ≤ triMesh m / 2 + triMesh m / 2 := add_le_add hx1 hx2
            _ = triMesh m := by ring
        nlinarith
      have hdy : |((v₂.2 - v₁.2 : ℤ) : ℝ)| ≤ 1 := by
        have hmul : triMesh m * |((v₂.2 - v₁.2 : ℤ) : ℝ)| ≤ triMesh m := by
          calc triMesh m * |((v₂.2 - v₁.2 : ℤ) : ℝ)|
              = |triMesh m * ((v₂.2 - v₁.2 : ℤ) : ℝ)| := by rw [abs_mul, abs_of_pos hpos]
            _ = |(z 1 - (x₀ 1 + triMesh m * v₁.2)) - (z 1 - (x₀ 1 + triMesh m * v₂.2))| := by
                congr 1; push_cast; ring
            _ ≤ |z 1 - (x₀ 1 + triMesh m * v₁.2)| + |z 1 - (x₀ 1 + triMesh m * v₂.2)| := abs_sub _ _
            _ ≤ triMesh m / 2 + triMesh m / 2 := add_le_add hy1 hy2
            _ = triMesh m := by ring
        nlinarith
      have hdxZ : v₂.1 - v₁.1 = -1 ∨ v₂.1 - v₁.1 = 0 ∨ v₂.1 - v₁.1 = 1 := by
        rw [abs_le] at hdx
        have h1 : (-1 : ℤ) ≤ v₂.1 - v₁.1 := by exact_mod_cast hdx.1
        have h2 : v₂.1 - v₁.1 ≤ (1 : ℤ) := by exact_mod_cast hdx.2
        omega
      have hdyZ : v₂.2 - v₁.2 = -1 ∨ v₂.2 - v₁.2 = 0 ∨ v₂.2 - v₁.2 = 1 := by
        rw [abs_le] at hdy
        have h1 : (-1 : ℤ) ≤ v₂.2 - v₁.2 := by exact_mod_cast hdy.1
        have h2 : v₂.2 - v₁.2 ≤ (1 : ℤ) := by exact_mod_cast hdy.2
        omega
      -- Intermediate corner cell `v₃ = (v₂.1, v₁.2)` also contains `z ∈ K`, hence `v₃ ∈ S_all`!
      let v₃ : ℤ × ℤ := (v₂.1, v₁.2)
      have hzv₃ : z ∈ gridCell (triMesh m) x₀ v₃ :=
        (mem_gridCell_iff hpos x₀ v₃ z).mpr ⟨hx2, hy1⟩
      have hv₃_all : v₃ ∈ S_all := by
        rw [mem_cellsIn_iff]
        intro y hy
        exact hρ_path_sub z (hp_sub_K hzp)
          (Metric.closedBall_subset_closedBall hm_lt_path.le
            (gridCell_subset_closedBall_of_mem hpos x₀ z v₃ hzv₃ hy))
      have hr13 : GridReach S_all v₁ v₃ := by
        rcases hdxZ with h | h | h
        · exact Relation.ReflTransGen.single ⟨hv₁_all, hv₃_all, 2, by
            dsimp only [v₃, gridStep]; exact Prod.ext (by omega) rfl⟩
        · have heq : v₁ = v₃ := Prod.ext (by dsimp only [v₃]; omega) rfl
          rw [heq]; exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨hv₁_all, hv₃_all, 0, by
            dsimp only [v₃, gridStep]; exact Prod.ext (by omega) rfl⟩
      have hr32 : GridReach S_all v₃ v₂ := by
        rcases hdyZ with h | h | h
        · exact Relation.ReflTransGen.single ⟨hv₃_all, hv₂_all, 3, by
            dsimp only [v₃, gridStep]; exact Prod.ext rfl (by omega)⟩
        · have heq : v₃ = v₂ := Prod.ext rfl (by dsimp only [v₃]; omega)
          rw [heq]; exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨hv₃_all, hv₂_all, 1, by
            dsimp only [v₃, gridStep]; exact Prod.ext rfl (by omega)⟩
      exact hv₂_notS (Finset.mem_filter.mpr ⟨hv₂_all, (hv₁_r.trans hr13).trans hr32⟩)
    -- By connectedness of `range p`, since `x₀ ∈ range p ∩ A`, we get `range p ⊆ A`!
    have hp_conn : IsPreconnected (Set.range p) := by
      simpa [Set.image_univ] using isPreconnected_univ.image p p.continuous.continuousOn
    have hx₀_A : x₀ ∈ Set.range p ∩ A := by
      refine ⟨⟨0, p.source⟩, Set.mem_biUnion hroot_S ?_⟩
      have h0 : gridCenter (triMesh m) x₀ (0, 0) = x₀ := by
        ext i; fin_cases i <;> simp [gridCenter]
      have hmpos := triMesh_pos m
      simpa [gridCell, h0] using Metric.mem_closedBall_self (x := x₀) (by positivity : 0 ≤ triMesh m / 2)
    have hB_empty : (Set.range p ∩ B) = ∅ := by
      have hsub := isPreconnected_iff_subset_of_disjoint_closed.mp hp_conn A B hA_closed hB_closed hp_cov
        hp_disj
      rcases hsub with hsubA | hsubB
      · ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hzp, hzB⟩
        have : z ∈ Set.range p ∩ (A ∩ B) := ⟨hzp, hsubA hzp, hzB⟩
        rw [hp_disj] at this; exact this
      · exfalso
        have : x₀ ∈ Set.range p ∩ (A ∩ B) := ⟨hx₀_A.1, hx₀_A.2, hsubB hx₀_A.1⟩
        rw [hp_disj] at this; exact this
    have hend_mem : gridCenter (triMesh n₀) x₀ u ∈ Set.range p := ⟨1, p.target⟩
    have hend_A : gridCenter (triMesh n₀) x₀ u ∈ A := by
      rcases hp_cov hend_mem with hA | hB
      · exact hA
      · exfalso
        have : gridCenter (triMesh n₀) x₀ u ∈ Set.range p ∩ B := ⟨hend_mem, hB⟩
        rw [hB_empty] at this; exact this
    -- Now `gridCenter (triMesh n₀) x₀ u = gridCenter (triMesh m) x₀ (3^k * u.1, 3^k * u.2)`!
    let cu : ℤ × ℤ := ((3 : ℤ) ^ k * u.1, (3 : ℤ) ^ k * u.2)
    have hcu_center : gridCenter (triMesh m) x₀ cu = gridCenter (triMesh n₀) x₀ u :=
      gridCenter_tri_scale n₀ k x₀ u
    have hcu_all : cu ∈ S_all := by
      rw [mem_cellsIn_iff]
      intro y hy
      have h1 := gridCell_subset_closedBall_of_mem (triMesh_pos m) x₀
        (gridCenter (triMesh m) x₀ cu) cu (gridCenter_mem_gridCell (triMesh_pos m) x₀ cu) hy
      rw [hcu_center] at h1
      exact hρ_path_sub _ (hp_sub_K hend_mem) (Metric.closedBall_subset_closedBall hm_lt_path.le h1)
    by_contra hcu_notS
    have hend_B : gridCenter (triMesh n₀) x₀ u ∈ B := by
      refine Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hcu_all, hcu_notS⟩) ?_
      rw [← hcu_center]
      exact gridCenter_mem_gridCell (triMesh_pos m) x₀ cu
    have : gridCenter (triMesh n₀) x₀ u ∈ Set.range p ∩ B := ⟨hend_mem, hend_B⟩
    rw [hB_empty] at this; exact this
  -- Step 7: Show `U n₀ ⊆ ⋃ v ∈ S, gridCell (triMesh m) x₀ v`.
  have hsubtile_reach : ∀ (j : ℕ) (u : ℤ × ℤ), u ∈ cellsIn Ω x₀ n₀ hΩ_bdd →
      ∀ z ∈ gridCell (triMesh n₀) x₀ u,
        ∃ v ∈ cellsIn Ω x₀ (n₀ + j) hΩ_bdd,
          z ∈ gridCell (triMesh (n₀ + j)) x₀ v ∧
          GridReach (cellsIn Ω x₀ (n₀ + j) hΩ_bdd) ((3 : ℤ) ^ j * u.1, (3 : ℤ) ^ j * u.2) v := by
    intro j
    induction j with
    | zero =>
      intro u hu z hz
      refine ⟨u, hu, hz, ?_⟩
      simp only [pow_zero, one_mul, Prod.mk.eta]
      exact Relation.ReflTransGen.refl
    | succ j ih =>
      intro u hu z hz
      rcases ih u hu z hz with ⟨v, hv, hzv, hreach⟩
      rw [gridCell_tri_subdiv] at hzv
      simp only [Set.mem_iUnion] at hzv
      rcases hzv with ⟨a, ha, b, hb, hzab⟩
      have hreach_lift : ∀ {w₁ w₂ : ℤ × ℤ},
          GridReach (cellsIn Ω x₀ (n₀ + j) hΩ_bdd) w₁ w₂ →
          GridReach (cellsIn Ω x₀ (n₀ + j + 1) hΩ_bdd) (3 * w₁.1, 3 * w₁.2) (3 * w₂.1, 3 * w₂.2) := by
        intro w₁ w₂ hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y h_xy h_step ih_r =>
          rcases h_step with ⟨hx, hy, d, rfl⟩
          -- Bridge `(3*x.1, 3*x.2)` to `(3*(gridStep x d).1, 3*(gridStep x d).2)` in 3 steps!
          have hmemX := fun i₁ i₂ (hi₁ : i₁ ∈ ({-1, 0, 1} : Finset ℤ)) (hi₂ : i₂ ∈ ({-1, 0, 1} : Finset ℤ)) =>
            (mem_cellsIn_iff Ω x₀ (n₀ + j + 1) hΩ_bdd (3 * x.1 + i₁, 3 * x.2 + i₂)).mpr fun q hq =>
              (mem_cellsIn_iff Ω x₀ (n₀ + j) hΩ_bdd x).mp hx
                (by rw [gridCell_tri_subdiv]; exact Set.mem_biUnion hi₁ (Set.mem_biUnion hi₂ hq))
          have hmemY := fun i₁ i₂ (hi₁ : i₁ ∈ ({-1, 0, 1} : Finset ℤ)) (hi₂ : i₂ ∈ ({-1, 0, 1} : Finset ℤ)) =>
            (mem_cellsIn_iff Ω x₀ (n₀ + j + 1) hΩ_bdd (3 * (gridStep x d).1 + i₁, 3 * (gridStep x d).2 + i₂)).mpr fun q hq =>
              (mem_cellsIn_iff Ω x₀ (n₀ + j) hΩ_bdd (gridStep x d)).mp hy
                (by rw [gridCell_tri_subdiv]; exact Set.mem_biUnion hi₁ (Set.mem_biUnion hi₂ hq))
          have hstep3 : GridReach (cellsIn Ω x₀ (n₀ + j + 1) hΩ_bdd)
              (3 * x.1, 3 * x.2) (3 * (gridStep x d).1, 3 * (gridStep x d).2) := by
            fin_cases d
            · -- East: `(3x₁, 3x₂) → (3x₁+1, 3x₂) → (3x₁+2, 3x₂) = (3(x₁+1)-1, 3x₂) → (3(x₁+1), 3x₂)`
              have s1 : GridReach (cellsIn Ω x₀ (n₀ + j + 1) hΩ_bdd)
                  (3 * x.1, 3 * x.2) (3 * x.1 + 1, 3 * x.2) := by
                simpa using gridReach_subtile_step hx 1 0 (by simp) (by simp)
              have s2 : GridReach (cellsIn Ω x₀ (n₀ + j + 1) hΩ_bdd)
                  (3 * x.1 + 1, 3 * x.2) (3 * (x.1 + 1) + (-1), 3 * x.2) :=
                Relation.ReflTransGen.single ⟨by simpa using hmemX 1 0 (by simp) (by simp),
                  by simpa [gridStep] using hmemY (-1) 0 (by simp) (by simp),
                  0, by simp [gridStep]; omega⟩
              have s3 : GridReach (cellsIn Ω x₀ (n₀ + j + 1) hΩ_bdd)
                  (3 * (x.1 + 1) + (-1), 3 * x.2) (3 * (x.1 + 1), 3 * x.2) :=
                gridReach_symm (by simpa [gridStep] using gridReach_subtile_step hy (-1) 0 (by simp) (by simp))
              exact (s1.trans s2).trans s3
            · -- North
              have s1 : GridReach (cellsIn Ω x₀ (n₀ + j + 1) hΩ_bdd)
                  (3 * x.1, 3 * x.2) (3 * x.1, 3 * x.2 + 1) := by
                simpa using gridReach_subtile_step hx 0 1 (by simp) (by simp)
              have s2 : GridReach (cellsIn Ω x₀ (n₀ + j + 1) hΩ_bdd)
                  (3 * x.1, 3 * x.2 + 1) (3 * x.1, 3 * (x.2 + 1) + (-1)) :=
                Relation.ReflTransGen.single ⟨by simpa using hmemX 0 1 (by simp) (by simp),
                  by simpa [gridStep] using hmemY 0 (-1) (by simp) (by simp),
                  1, by simp [gridStep]; omega⟩
              have s3 : GridReach (cellsIn Ω x₀ (n₀ + j + 1) hΩ_bdd)
                  (3 * x.1, 3 * (x.2 + 1) + (-1)) (3 * x.1, 3 * (x.2 + 1)) :=
                gridReach_symm (by simpa [gridStep] using gridReach_subtile_step hy 0 (-1) (by simp) (by simp))
              exact (s1.trans s2).trans s3
            · -- West
              have s1 : GridReach (cellsIn Ω x₀ (n₀ + j + 1) hΩ_bdd)
                  (3 * x.1, 3 * x.2) (3 * x.1 + (-1), 3 * x.2) := by
                simpa using gridReach_subtile_step hx (-1) 0 (by simp) (by simp)
              have s2 : GridReach (cellsIn Ω x₀ (n₀ + j + 1) hΩ_bdd)
                  (3 * x.1 + (-1), 3 * x.2) (3 * (x.1 - 1) + 1, 3 * x.2) :=
                Relation.ReflTransGen.single ⟨by simpa using hmemX (-1) 0 (by simp) (by simp),
                  by simpa [gridStep] using hmemY 1 0 (by simp) (by simp),
                  2, by simp [gridStep]; omega⟩
              have s3 : GridReach (cellsIn Ω x₀ (n₀ + j + 1) hΩ_bdd)
                  (3 * (x.1 - 1) + 1, 3 * x.2) (3 * (x.1 - 1), 3 * x.2) :=
                gridReach_symm (by simpa [gridStep] using gridReach_subtile_step hy 1 0 (by simp) (by simp))
              exact (s1.trans s2).trans s3
            · -- South
              have s1 : GridReach (cellsIn Ω x₀ (n₀ + j + 1) hΩ_bdd)
                  (3 * x.1, 3 * x.2) (3 * x.1, 3 * x.2 + (-1)) := by
                simpa using gridReach_subtile_step hx 0 (-1) (by simp) (by simp)
              have s2 : GridReach (cellsIn Ω x₀ (n₀ + j + 1) hΩ_bdd)
                  (3 * x.1, 3 * x.2 + (-1)) (3 * x.1, 3 * (x.2 - 1) + 1) :=
                Relation.ReflTransGen.single ⟨by simpa using hmemX 0 (-1) (by simp) (by simp),
                  by simpa [gridStep] using hmemY 0 1 (by simp) (by simp),
                  3, by simp [gridStep]; omega⟩
              have s3 : GridReach (cellsIn Ω x₀ (n₀ + j + 1) hΩ_bdd)
                  (3 * x.1, 3 * (x.2 - 1) + 1) (3 * x.1, 3 * (x.2 - 1)) :=
                gridReach_symm (by simpa [gridStep] using gridReach_subtile_step hy 0 1 (by simp) (by simp))
              exact (s1.trans s2).trans s3
          exact ih_r.trans hstep3
      have hnew_mem : (3 * v.1 + a, 3 * v.2 + b) ∈ cellsIn Ω x₀ (n₀ + (j + 1)) hΩ_bdd := by
        rw [mem_cellsIn_iff]
        intro q hq
        apply (mem_cellsIn_iff Ω x₀ (n₀ + j) hΩ_bdd v).mp hv
        rw [gridCell_tri_subdiv]
        exact Set.mem_biUnion ha (Set.mem_biUnion hb hq)
      have hpow : ((3 : ℤ) ^ (j + 1) * u.1, (3 : ℤ) ^ (j + 1) * u.2) =
          (3 * ((3 : ℤ) ^ j * u.1), 3 * ((3 : ℤ) ^ j * u.2)) := by
        ext <;> ring
      refine ⟨(3 * v.1 + a, 3 * v.2 + b), hnew_mem, hzab, ?_⟩
      rw [hpow]
      exact (hreach_lift hreach).trans (gridReach_subtile_step hv a b ha hb)
  have hU₀_sub_S : U n₀ ⊆ ⋃ v ∈ S, gridCell (triMesh m) x₀ v := by
    intro z hz
    simp only [U, Set.mem_iUnion] at hz
    rcases hz with ⟨u, hu, hzu⟩
    rcases hsubtile_reach k u hu z hzu with ⟨v, hv_all, hzv, hreach_u⟩
    have hcu_r : GridReach S_all (0, 0) ((3 : ℤ) ^ k * u.1, (3 : ℤ) ^ k * u.2) :=
      (Finset.mem_filter.mp (hcenter_in_S u hu)).2
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv_all, hcu_r.trans hreach_u⟩
    exact Set.mem_biUnion hvS hzv
  -- Step 8: Extract an embedded spanning tree `IsGridTree S E` and conclude.
  rcases exists_isGridTree_of_connected S hroot_S hS_conn with ⟨E, hT⟩
  refine ⟨triMesh m, S, E, triMesh_pos m, hT, ?_, ?_⟩
  · intro v hv
    exact (mem_cellsIn_iff Ω x₀ m hΩ_bdd v).mp (Finset.mem_filter.mp hv).1
  · exact lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_right hU₀_sub_S)) hn₀_vol

end HaloDisproof
