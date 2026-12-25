/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Proofs.SmoothJordanGridTree
public import HaloDisproof.Proofs.SmoothJordanCurve
public import HaloDisproof.Proofs.SmoothJordanTour
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Proof of `SmoothJordanApproxProp` (Proposition 8.1, Steps 1--2)

Defines the explicit rounded tree-of-squares-and-bridges open domain `unitV` in unit grid
coordinates, proves `frontier unitV = Set.range γ_unit` for the `C¹` regular injective periodic
boundary curve from `SmoothJordanTour`, rescales and translates to `(x₀, h)` from
`SmoothJordanGridTree`, bounds the lost volume `< ε / 2`, and applies
`exists_collar_of_c1_periodic` to prove `smooth_jordan_approx_proved : SmoothJordanApproxProp`. -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset Filter Topology
open scoped ENNReal NNReal Classical

/-! ### Part 1: Explicit Open Domain `unitV` and Local Properties -/

/-- Closed unit grid square centered at `v ∈ ℤ²`. -/
def unitCell (v : ℤ × ℤ) : Set (Euc 2) :=
  { z : Euc 2 | |z 0 - (v.1 : ℝ)| ≤ 1 / 2 ∧ |z 1 - (v.2 : ℝ)| ≤ 1 / 2 }

/-- Open rounded square core inside cell `v`: Euclidean `r`-neighborhood of `[-(a-r), a-r]²`. -/
def coreOpen (P : RoundedParams) (v : ℤ × ℤ) : Set (Euc 2) :=
  { z : Euc 2 |
    (max (|z 0 - (v.1 : ℝ)| - (P.a - P.r)) 0) ^ 2 +
    (max (|z 1 - (v.2 : ℝ)| - (P.a - P.r)) 0) ^ 2 < P.r ^ 2 }

/-- Auxiliary bridge-flank distance function `q(x) = dist(x, [a + r, 1 - a - r])`. -/
def bridgeQ (P : RoundedParams) (x : ℝ) : ℝ :=
  max (max (P.a + P.r - x) (x - (1 - P.a - P.r))) 0

/-- Open flared bridge (with all 4 concave quarter-circle fillets) along tree edge `(v, d)`. -/
def bridgeOpen (P : RoundedParams) (v : ℤ × ℤ) (d : Fin 4) : Set (Euc 2) :=
  { z : Euc 2 |
    P.a - P.r < localX v d z ∧ localX v d z < 1 - P.a + P.r ∧
    |localY v d z| < P.w + P.r ∧
    P.r ^ 2 < (bridgeQ P (localX v d z)) ^ 2 + (P.w + P.r - |localY v d z|) ^ 2 }

/-- The open rounded tree-of-squares-and-bridges domain in unit grid coordinates. -/
def unitV (P : RoundedParams) (S : Finset (ℤ × ℤ)) (E : (ℤ × ℤ) → Fin 4 → Bool) : Set (Euc 2) :=
  (⋃ v ∈ S, coreOpen P v) ∪ (⋃ v ∈ S, ⋃ (d : Fin 4) (_ : E v d = true), bridgeOpen P v d)

lemma isOpen_coreOpen (P : RoundedParams) (v : ℤ × ℤ) : IsOpen (coreOpen P v) := by
  unfold coreOpen
  have hcont : Continuous (fun z : Euc 2 =>
      (max (|z 0 - (v.1 : ℝ)| - (P.a - P.r)) 0) ^ 2 +
      (max (|z 1 - (v.2 : ℝ)| - (P.a - P.r)) 0) ^ 2) := by
    have h0 : Continuous (fun z : Euc 2 => z 0) := continuous_apply 0
    have h1 : Continuous (fun z : Euc 2 => z 1) := continuous_apply 1
    fun_prop
  exact isOpen_lt hcont continuous_const

lemma continuous_localX (v : ℤ × ℤ) (d : Fin 4) : Continuous (localX v d) := by
  have h0 : Continuous (fun z : Euc 2 => z 0) := continuous_apply 0
  have h1 : Continuous (fun z : Euc 2 => z 1) := continuous_apply 1
  unfold localX
  fin_cases d <;> fun_prop

lemma continuous_localY (v : ℤ × ℤ) (d : Fin 4) : Continuous (localY v d) := by
  have h0 : Continuous (fun z : Euc 2 => z 0) := continuous_apply 0
  have h1 : Continuous (fun z : Euc 2 => z 1) := continuous_apply 1
  unfold localY
  fin_cases d <;> fun_prop

lemma isOpen_bridgeOpen (P : RoundedParams) (v : ℤ × ℤ) (d : Fin 4) : IsOpen (bridgeOpen P v d) := by
  have hx := continuous_localX v d
  have hy := continuous_localY v d
  have hq : Continuous (fun z : Euc 2 =>
      (bridgeQ P (localX v d z)) ^ 2 + (P.w + P.r - |localY v d z|) ^ 2) := by
    unfold bridgeQ; fun_prop
  unfold bridgeOpen
  exact (isOpen_lt continuous_const hx).inter
    ((isOpen_lt hx continuous_const).inter
      ((isOpen_lt hy.abs continuous_const).inter (isOpen_lt continuous_const hq)))

lemma isOpen_unitV (P : RoundedParams) (S : Finset (ℤ × ℤ)) (E : (ℤ × ℤ) → Fin 4 → Bool) :
    IsOpen (unitV P S E) := by
  unfold unitV
  refine (isOpen_biUnion fun v _ => isOpen_coreOpen P v).union ?_
  refine isOpen_biUnion fun v _ => isOpen_iUnion fun d => isOpen_iUnion fun _ => isOpen_bridgeOpen P v d

lemma coreOpen_rot_iff (P : RoundedParams) (v : ℤ × ℤ) (d : Fin 4) (z : Euc 2) :
    z ∈ coreOpen P v ↔
      (max (|localX v d z| - (P.a - P.r)) 0) ^ 2 +
      (max (|localY v d z| - (P.a - P.r)) 0) ^ 2 < P.r ^ 2 := by
  unfold coreOpen
  fin_cases d <;> simp [localX, localY, abs_sub_comm, add_comm]

lemma bridgeOpen_symm (P : RoundedParams) (v : ℤ × ℤ) (d : Fin 4) :
    bridgeOpen P (gridStep v d) (d + 2) = bridgeOpen P v d := by
  ext z
  have hrelX : localX (gridStep v d) (d + 2) z = 1 - localX v d z := by
    fin_cases d <;> dsimp [localX, gridStep] <;> push_cast <;> ring
  have hrelY : localY (gridStep v d) (d + 2) z = -localY v d z := by
    fin_cases d <;> dsimp [localY, gridStep] <;> ring
  simp only [bridgeOpen, bridgeQ, Set.mem_ofPred_eq]
  rw [hrelX, hrelY, abs_neg]
  have hmax : max (P.a + P.r - (1 - localX v d z)) (1 - localX v d z - (1 - P.a - P.r)) =
      max (P.a + P.r - localX v d z) (localX v d z - (1 - P.a - P.r)) := by
    rw [max_comm]
    congr 1 <;> ring
  rw [hmax]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, h3, h4⟩

lemma coreOpen_subset_box (P : RoundedParams) (v : ℤ × ℤ) {z : Euc 2} (hz : z ∈ coreOpen P v) :
    |z 0 - (v.1 : ℝ)| < P.a ∧ |z 1 - (v.2 : ℝ)| < P.a := by
  simp only [coreOpen, Set.mem_ofPred_eq] at hz
  have hnn0 : 0 ≤ max (|z 0 - (v.1 : ℝ)| - (P.a - P.r)) 0 := le_max_right _ _
  have hnn1 : 0 ≤ max (|z 1 - (v.2 : ℝ)| - (P.a - P.r)) 0 := le_max_right _ _
  have hsq0 : (max (|z 0 - (v.1 : ℝ)| - (P.a - P.r)) 0) ^ 2 < P.r ^ 2 := by
    nlinarith [sq_nonneg (max (|z 1 - (v.2 : ℝ)| - (P.a - P.r)) 0)]
  have hsq1 : (max (|z 1 - (v.2 : ℝ)| - (P.a - P.r)) 0) ^ 2 < P.r ^ 2 := by
    nlinarith [sq_nonneg (max (|z 0 - (v.1 : ℝ)| - (P.a - P.r)) 0)]
  have hm0 : max (|z 0 - (v.1 : ℝ)| - (P.a - P.r)) 0 < P.r := by nlinarith [P.hr_pos]
  have hm1 : max (|z 1 - (v.2 : ℝ)| - (P.a - P.r)) 0 < P.r := by nlinarith [P.hr_pos]
  exact ⟨by linarith [le_max_left (|z 0 - (v.1 : ℝ)| - (P.a - P.r)) 0],
         by linarith [le_max_left (|z 1 - (v.2 : ℝ)| - (P.a - P.r)) 0]⟩

lemma inner_box_subset_coreOpen (P : RoundedParams) (v : ℤ × ℤ) {z : Euc 2}
    (hx : |z 0 - (v.1 : ℝ)| < P.a - P.r) (hy : |z 1 - (v.2 : ℝ)| < P.a - P.r) :
    z ∈ coreOpen P v := by
  simp only [coreOpen, Set.mem_ofPred_eq]
  rw [max_eq_right (sub_nonpos.mpr hx.le), max_eq_right (sub_nonpos.mpr hy.le)]
  simpa using pow_pos P.hr_pos 2

lemma coreOpen_subset_unitCell (P : RoundedParams) (v : ℤ × ℤ) : coreOpen P v ⊆ unitCell v := by
  intro z hz
  rcases coreOpen_subset_box P v hz with ⟨h0, h1⟩
  exact ⟨by linarith [P.ha_lt_half], by linarith [P.ha_lt_half]⟩

private lemma mem_unitCell_of_local (v : ℤ × ℤ) (d : Fin 4) {z : Euc 2}
    (hx : |localX v d z| ≤ 1 / 2) (hy : |localY v d z| ≤ 1 / 2) :
    z ∈ unitCell v := by
  fin_cases d <;> simp only [unitCell, Set.mem_ofPred_eq, localX, localY] at hx hy ⊢
  · exact ⟨hx, hy⟩
  · exact ⟨by rwa [abs_neg] at hy, hx⟩
  · exact ⟨by rwa [abs_neg] at hx, by rwa [abs_neg] at hy⟩
  · exact ⟨hy, by rwa [abs_neg] at hx⟩

lemma bridgeOpen_subset_unitCells (P : RoundedParams) (v : ℤ × ℤ) (d : Fin 4) :
    bridgeOpen P v d ⊆ unitCell v ∪ unitCell (gridStep v d) := by
  intro z hz
  rcases hz with ⟨hx1, hx2, hy, _⟩
  by_cases hhalf : localX v d z ≤ 1 / 2
  · left
    have hxabs : |localX v d z| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [P.har_pos]
    have hyabs : |localY v d z| ≤ 1 / 2 := by linarith [P.hwr_lt_ar, P.ha_lt_half]
    exact mem_unitCell_of_local v d hxabs hyabs
  · right
    have hrelX : localX (gridStep v d) (d + 2) z = 1 - localX v d z := by
      fin_cases d <;> dsimp [localX, gridStep] <;> push_cast <;> ring
    have hrelY : localY (gridStep v d) (d + 2) z = -localY v d z := by
      fin_cases d <;> dsimp [localY, gridStep] <;> ring
    have hxabs : |localX (gridStep v d) (d + 2) z| ≤ 1 / 2 := by
      rw [hrelX, abs_le]; constructor <;> linarith [P.har_pos]
    have hyabs : |localY (gridStep v d) (d + 2) z| ≤ 1 / 2 := by
      rw [hrelY, abs_neg]; linarith [P.hwr_lt_ar, P.ha_lt_half]
    exact mem_unitCell_of_local (gridStep v d) (d + 2) hxabs hyabs

lemma unitV_subset_cells (P : RoundedParams) {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool}
    (hT : IsGridTree S E) :
    unitV P S E ⊆ ⋃ v ∈ S, unitCell v := by
  intro z hz
  rcases hz with hzC | hzB
  · simp only [Set.mem_iUnion] at hzC ⊢
    rcases hzC with ⟨v, hv, hzv⟩
    exact ⟨v, hv, coreOpen_subset_unitCell P v hzv⟩
  · simp only [Set.mem_iUnion] at hzB ⊢
    rcases hzB with ⟨v, hv, d, hE, hzv⟩
    rcases bridgeOpen_subset_unitCells P v d hzv with h1 | h2
    · exact ⟨v, hv, h1⟩
    · exact ⟨gridStep v d, (hT.edge_mem hE).2, h2⟩

lemma isClosed_unitCell (v : ℤ × ℤ) : IsClosed (unitCell v) := by
  unfold unitCell
  have h0 : Continuous (fun z : Euc 2 => |z 0 - (v.1 : ℝ)|) := (continuous_apply 0 |>.sub continuous_const).abs
  have h1 : Continuous (fun z : Euc 2 => |z 1 - (v.2 : ℝ)|) := (continuous_apply 1 |>.sub continuous_const).abs
  exact (isClosed_le h0 continuous_const).inter (isClosed_le h1 continuous_const)

lemma closure_unitV_subset_cells (P : RoundedParams) {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool}
    (hT : IsGridTree S E) :
    closure (unitV P S E) ⊆ ⋃ v ∈ S, unitCell v :=
  closure_minimal (unitV_subset_cells P hT) (S.finite_toSet.isClosed_biUnion fun v _ => isClosed_unitCell v)

lemma closure_coreOpen_subset (P : RoundedParams) (v : ℤ × ℤ) :
    closure (coreOpen P v) ⊆
      { z : Euc 2 |
        (max (|z 0 - (v.1 : ℝ)| - (P.a - P.r)) 0) ^ 2 +
        (max (|z 1 - (v.2 : ℝ)| - (P.a - P.r)) 0) ^ 2 ≤ P.r ^ 2 } := by
  refine closure_minimal (fun z hz => le_of_lt (show _ < P.r ^ 2 from hz)) ?_
  have h0 : Continuous (fun z : Euc 2 => z 0) := continuous_apply 0
  have h1 : Continuous (fun z : Euc 2 => z 1) := continuous_apply 1
  exact isClosed_le (by fun_prop) continuous_const

lemma closure_bridgeOpen_subset (P : RoundedParams) (v : ℤ × ℤ) (d : Fin 4) :
    closure (bridgeOpen P v d) ⊆
      { z : Euc 2 |
        P.a - P.r ≤ localX v d z ∧ localX v d z ≤ 1 - P.a + P.r ∧
        |localY v d z| ≤ P.w + P.r ∧
        P.r ^ 2 ≤ (bridgeQ P (localX v d z)) ^ 2 + (P.w + P.r - |localY v d z|) ^ 2 } := by
  refine closure_minimal (fun z ⟨h1, h2, h3, h4⟩ => ⟨h1.le, h2.le, h3.le, h4.le⟩) ?_
  have hx := continuous_localX v d
  have hy := continuous_localY v d
  have hq : Continuous (fun z : Euc 2 =>
      (bridgeQ P (localX v d z)) ^ 2 + (P.w + P.r - |localY v d z|) ^ 2) := by
    unfold bridgeQ; fun_prop
  exact (isClosed_le continuous_const hx).inter
    ((isClosed_le hx continuous_const).inter
      ((isClosed_le hy.abs continuous_const).inter (isClosed_le continuous_const hq)))

/-! ### Part 2: Exact Frontier Characterization `frontier (unitV P S E) = ⋃ active tags` -/

/-- Helper: every point in `coreOpen P v'` or `bridgeOpen P v' d'` has strict local bounds.
This makes proving `z ∉ unitV P S E` for every boundary tag completely systematic. -/
private lemma not_mem_coreOpen_of_other_cell (P : RoundedParams) {v v' : ℤ × ℤ} {z : Euc 2}
    (hne : v ≠ v') (hv : |z 0 - (v.1 : ℝ)| < 1 / 2 ∧ |z 1 - (v.2 : ℝ)| < 1 / 2) :
    z ∉ coreOpen P v' := by
  intro hz
  rcases coreOpen_subset_box P v' hz with ⟨h0, h1⟩
  exact hne (unique_cell_of_strict_interior hv
    ⟨lt_trans h0 P.ha_lt_half, lt_trans h1 P.ha_lt_half⟩)

private lemma bridgeOpen_strict_cell_or_mid (P : RoundedParams) (v : ℤ × ℤ) (d : Fin 4)
    {z : Euc 2} (hz : z ∈ bridgeOpen P v d)
    {u : ℤ × ℤ} (hu : |z 0 - (u.1 : ℝ)| < 1 / 2 ∧ |z 1 - (u.2 : ℝ)| < 1 / 2) :
    u = v ∨ u = gridStep v d := by
  rcases hz with ⟨hx1, hx2, hy, _⟩
  by_cases hlt : localX v d z < 1 / 2
  · left
    have hv : |z 0 - (v.1 : ℝ)| < 1 / 2 ∧ |z 1 - (v.2 : ℝ)| < 1 / 2 :=
      abs_sub_cellOrigin_lt_of_local (d := d)
        (by rw [abs_lt]; constructor <;> linarith [P.har_pos])
        (by linarith [P.hwr_lt_ar, P.ha_lt_half])
    exact unique_cell_of_strict_interior hu hv
  · by_cases hgt : 1 / 2 < localX v d z
    · right
      have hrelX : localX (gridStep v d) (d + 2) z = 1 - localX v d z := by
        fin_cases d <;> simp [localX, gridStep] <;> ring
      have hrelY : localY (gridStep v d) (d + 2) z = -localY v d z := by
        fin_cases d <;> simp [localY, gridStep]
      have hv : |z 0 - ((gridStep v d).1 : ℝ)| < 1 / 2 ∧ |z 1 - ((gridStep v d).2 : ℝ)| < 1 / 2 :=
        abs_sub_cellOrigin_lt_of_local (d := d + 2)
          (by rw [hrelX, abs_lt]; constructor <;> linarith [P.har_pos])
          (by rw [hrelY, abs_neg]; linarith [P.hwr_lt_ar, P.ha_lt_half])
      exact unique_cell_of_strict_interior hu hv
    · exfalso
      have heq : localX v d z = 1 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hno : ∀ (x : ℝ) (a b : ℤ),
          (x - (a : ℝ) = 1 / 2 ∨ x - (a : ℝ) = -(1 / 2)) → |x - (b : ℝ)| < 1 / 2 → False := by
        intro x a b hh hlt'
        rw [abs_lt] at hlt'
        rcases hh with h | h
        · have h1 : (0 : ℤ) < a - b + 1 := by exact_mod_cast (show (0 : ℝ) < ((a - b + 1 : ℤ) : ℝ) by push_cast; linarith)
          have h2 : a - b + 1 < (1 : ℤ) := by exact_mod_cast (show ((a - b + 1 : ℤ) : ℝ) < (1 : ℝ) by push_cast; linarith)
          omega
        · have h1 : (0 : ℤ) < a - b := by exact_mod_cast (show (0 : ℝ) < ((a - b : ℤ) : ℝ) by push_cast; linarith)
          have h2 : a - b < (1 : ℤ) := by exact_mod_cast (show ((a - b : ℤ) : ℝ) < (1 : ℝ) by push_cast; linarith)
          omega
      fin_cases d <;> simp [localX] at heq
      · exact hno (z 0) v.1 u.1 (Or.inl (by linarith)) hu.1
      · exact hno (z 1) v.2 u.2 (Or.inl (by linarith)) hu.2
      · exact hno (z 0) v.1 u.1 (Or.inr (by linarith)) hu.1
      · exact hno (z 1) v.2 u.2 (Or.inr (by linarith)) hu.2

private lemma mem_closure_unitV_of_ray (P : RoundedParams)
    {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool} {z dir : Euc 2}
    (hdir : ‖dir‖ ≤ 1)
    (hray : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → z + ε • dir ∈ unitV P S E) :
    z ∈ closure (unitV P S E) := by
  rcases hray with ⟨ε₀, hε₀, hray⟩
  rw [Metric.mem_closure_iff]
  intro ρ hρ
  let ε : ℝ := min (ρ / 2) (ε₀ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hρ) (half_pos hε₀)
  refine ⟨z + ε • dir, hray ε hε_pos (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₀)), ?_⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
  calc ε * ‖dir‖ ≤ ε * 1 := mul_le_mul_of_nonneg_left hdir hε_pos.le
    _ = ε := mul_one _
    _ ≤ ρ / 2 := min_le_left _ _
    _ < ρ := half_lt_self hρ

private lemma norm_rot2_le_one (d : Fin 4) (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ‖rot2 d x y‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; fin_cases d <;> fin_cases i <;> simp [rot2, mkEuc2, Real.norm_eq_abs] <;> assumption

private lemma not_mem_bridge_of_strict_cell (P : RoundedParams)
    {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool} (hT : IsGridTree S E)
    {u : ℤ × ℤ} {z : Euc 2}
    (hu : |z 0 - (u.1 : ℝ)| < 1 / 2 ∧ |z 1 - (u.2 : ℝ)| < 1 / 2)
    (hloc : ∀ (d' : Fin 4), E u d' = true → z ∉ bridgeOpen P u d') :
    ∀ v' ∈ S, ∀ d' : Fin 4, E v' d' = true → z ∉ bridgeOpen P v' d' := by
  intro v' _ d' hE' hzB
  rcases bridgeOpen_strict_cell_or_mid P v' d' hzB hu with rfl | rfl
  · exact hloc d' hE' hzB
  · rw [← bridgeOpen_symm] at hzB
    have hEopp : E (gridStep v' d') (d' + 2) = true := by rw [hT.edge_symm, hE']
    exact hloc (d' + 2) hEopp hzB

private lemma active_side_mem_closure_and_not_core (P : RoundedParams)
    {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool} {v : ℤ × ℤ} {d : Fin 4} {z : Euc 2}
    (hvS : v ∈ S)
    (hu : |z 0 - (v.1 : ℝ)| < 1 / 2 ∧ |z 1 - (v.2 : ℝ)| < 1 / 2)
    (hx : localX v d z = P.a) (hy1 : -(P.a - P.r) ≤ localY v d z) (hy2 : localY v d z < P.a - P.r) :
    z ∈ closure (unitV P S E) ∧ z ∉ ⋃ v' ∈ S, coreOpen P v' := by
  refine ⟨?_, ?_⟩
  · apply mem_closure_unitV_of_ray P (norm_rot2_le_one d (-1) 0 (by norm_num) (by norm_num))
    refine ⟨P.r, P.hr_pos, fun ε hε hεr => Or.inl (Set.mem_biUnion hvS ?_)⟩
    rw [coreOpen_rot_iff P v d]
    have hx' : localX v d (z + ε • rot2 d (-1) 0) = P.a - ε := by
      fin_cases d <;> simp [localX, rot2, mkEuc2] at hx ⊢ <;> linarith
    have hy' : localY v d (z + ε • rot2 d (-1) 0) = localY v d z := by
      fin_cases d <;> simp [localY, rot2, mkEuc2]
    have hmy : max (|localY v d z| - (P.a - P.r)) 0 = 0 :=
      max_eq_right (by rw [sub_nonpos, abs_le]; constructor <;> linarith)
    rw [hx', hy', abs_of_pos (by linarith [P.har_pos]), hmy, zero_pow (by norm_num), add_zero]
    have hnn : 0 ≤ max (P.a - ε - (P.a - P.r)) 0 := le_max_right _ _
    have hlt : max (P.a - ε - (P.a - P.r)) 0 < P.r := max_lt (by linarith) P.hr_pos
    nlinarith
  · intro hzC
    simp only [Set.mem_iUnion] at hzC
    rcases hzC with ⟨v', _, hzv'⟩
    by_cases heq : v = v'
    · subst heq; rw [coreOpen_rot_iff P v d] at hzv'
      rw [hx, abs_of_pos P.ha_pos] at hzv'
      have h1 : P.r ≤ max (P.a - (P.a - P.r)) 0 := by
        have : P.a - (P.a - P.r) = P.r := by ring
        rw [this]; exact le_max_left _ _
      nlinarith [P.hr_pos, sq_nonneg (max (|localY v d z| - (P.a - P.r)) 0)]
    · exact not_mem_coreOpen_of_other_cell P heq hu hzv'

private lemma active_fullSide_mem_frontier (P : RoundedParams)
    {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool} (hT : IsGridTree S E)
    (v : ℤ × ℤ) (d : Fin 4) (hact : IsActiveTag S E (.fullSide v d)) {s : ℝ}
    (hs : s ∈ Set.Ico 0 (tagToPiece P (.fullSide v d)).len) :
    (tagToPiece P (.fullSide v d)).pos s ∈ frontier (unitV P S E) := by
  rw [frontier, (isOpen_unitV P S E).interior_eq]
  have hb := tag_mem_bounds P (.fullSide v d) hs
  have hu := tag_in_strict_cell P (.fullSide v d) hs (by intro _ _ h; cases h)
  dsimp only [ownerCell] at hu
  generalize (tagToPiece P (.fullSide v d)).pos s = z at hb hu ⊢
  rcases active_side_mem_closure_and_not_core P hact.1 hu hb.1 hb.2.1 hb.2.2 with ⟨hcl, hnotC⟩
  refine ⟨hcl, fun h => h.elim hnotC fun hzB => ?_⟩
  simp only [Set.mem_iUnion] at hzB
  rcases hzB with ⟨v', hv', d', hE', hzv'⟩
  have hwr := P.hwr_lt_ar
  have har := P.har_pos
  have hr := P.hr_pos
  have hw := P.hw_pos
  refine not_mem_bridge_of_strict_cell P hT hu (fun d'' hE'' hB => ?_) v' hv' d' hE' hzv'
  by_cases hd : d = d''
  · subst hd; rw [hact.2] at hE''; exact Bool.false_ne_true hE''
  · rcases hB with ⟨hx1, _, hy, _⟩
    rw [abs_lt] at hy
    fin_cases d <;> fin_cases d'' <;> simp [localX, localY] at hb hx1 hy hd <;> linarith

private lemma active_lowerSide_mem_frontier (P : RoundedParams)
    {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool} (hT : IsGridTree S E)
    (v : ℤ × ℤ) (d : Fin 4) (hact : IsActiveTag S E (.lowerSide v d)) {s : ℝ}
    (hs : s ∈ Set.Ico 0 (tagToPiece P (.lowerSide v d)).len) :
    (tagToPiece P (.lowerSide v d)).pos s ∈ frontier (unitV P S E) := by
  rw [frontier, (isOpen_unitV P S E).interior_eq]
  have hb := tag_mem_bounds P (.lowerSide v d) hs
  have hu := tag_in_strict_cell P (.lowerSide v d) hs (by intro _ _ h; cases h)
  dsimp only [ownerCell] at hu
  generalize (tagToPiece P (.lowerSide v d)).pos s = z at hb hu ⊢
  have hwr := P.hwr_lt_ar
  have hr := P.hr_pos
  have hw := P.hw_pos
  rcases active_side_mem_closure_and_not_core P hact.1 hu hb.1 hb.2.1 (by linarith [hb.2.2]) with ⟨hcl, hnotC⟩
  refine ⟨hcl, fun h => h.elim hnotC fun hzB => ?_⟩
  simp only [Set.mem_iUnion] at hzB
  rcases hzB with ⟨v', hv', d', hE', hzv'⟩
  refine not_mem_bridge_of_strict_cell P hT hu (fun d'' _ hB => ?_) v' hv' d' hE' hzv'
  rcases hB with ⟨hx1, _, hy, _⟩
  rw [abs_lt] at hy
  fin_cases d <;> fin_cases d'' <;> simp [localX, localY] at hb hx1 hy <;> linarith

private lemma active_upperSide_mem_frontier (P : RoundedParams)
    {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool} (hT : IsGridTree S E)
    (v : ℤ × ℤ) (d : Fin 4) (hact : IsActiveTag S E (.upperSide v d)) {s : ℝ}
    (hs : s ∈ Set.Ico 0 (tagToPiece P (.upperSide v d)).len) :
    (tagToPiece P (.upperSide v d)).pos s ∈ frontier (unitV P S E) := by
  rw [frontier, (isOpen_unitV P S E).interior_eq]
  have hb := tag_mem_bounds P (.upperSide v d) hs
  have hu := tag_in_strict_cell P (.upperSide v d) hs (by intro _ _ h; cases h)
  dsimp only [ownerCell] at hu
  generalize (tagToPiece P (.upperSide v d)).pos s = z at hb hu ⊢
  have hwr := P.hwr_lt_ar
  have hr := P.hr_pos
  have hw := P.hw_pos
  rcases active_side_mem_closure_and_not_core P hact.1 hu hb.1 (by linarith [hb.2.1]) hb.2.2 with ⟨hcl, hnotC⟩
  refine ⟨hcl, fun h => h.elim hnotC fun hzB => ?_⟩
  simp only [Set.mem_iUnion] at hzB
  rcases hzB with ⟨v', hv', d', hE', hzv'⟩
  refine not_mem_bridge_of_strict_cell P hT hu (fun d'' _ hB => ?_) v' hv' d' hE' hzv'
  rcases hB with ⟨hx1, _, hy, _⟩
  rw [abs_lt] at hy
  fin_cases d <;> fin_cases d'' <;> simp [localX, localY] at hb hx1 hy <;> linarith

private lemma active_convexArc_mem_frontier (P : RoundedParams)
    {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool} (hT : IsGridTree S E)
    (v : ℤ × ℤ) (d : Fin 4) (hact : IsActiveTag S E (.convexArc v d)) {s : ℝ}
    (hs : s ∈ Set.Ico 0 (tagToPiece P (.convexArc v d)).len) :
    (tagToPiece P (.convexArc v d)).pos s ∈ frontier (unitV P S E) := by
  rw [frontier, (isOpen_unitV P S E).interior_eq]
  have hb := tag_mem_bounds P (.convexArc v d) hs
  have hu := tag_in_strict_cell P (.convexArc v d) hs (by intro _ _ h; cases h)
  dsimp only [ownerCell] at hu
  generalize (tagToPiece P (.convexArc v d)).pos s = z at hb hu ⊢
  have hvS : v ∈ S := hact
  have hwr := P.hwr_lt_ar
  have hr := P.hr_pos
  have hw := P.hw_pos
  refine ⟨?_, ?_⟩
  · apply mem_closure_unitV_of_ray P (norm_rot2_le_one d (-1) (-1) (by norm_num) (by norm_num))
    refine ⟨P.a - P.r, P.har_pos, fun ε hε hεar => Or.inl (Set.mem_biUnion hvS ?_)⟩
    rw [coreOpen_rot_iff P v d]
    have hx : localX v d (z + ε • rot2 d (-1) (-1)) = localX v d z - ε := by
      fin_cases d <;> simp [localX, rot2, mkEuc2] <;> ring
    have hy : localY v d (z + ε • rot2 d (-1) (-1)) = localY v d z - ε := by
      fin_cases d <;> simp [localY, rot2, mkEuc2] <;> ring
    rw [hx, hy, abs_of_pos (by linarith [hb.1]), abs_of_pos (by linarith [hb.2.2.1])]
    have hmx : max (localX v d z - ε - (P.a - P.r)) 0 < localX v d z - (P.a - P.r) :=
      max_lt (by linarith) (by linarith [hb.1])
    have hmy : max (localY v d z - ε - (P.a - P.r)) 0 ≤ localY v d z - (P.a - P.r) :=
      max_le (by linarith) (by linarith [hb.2.2.1])
    have hmx_nn : 0 ≤ max (localX v d z - ε - (P.a - P.r)) 0 := le_max_right _ _
    have hmy_nn : 0 ≤ max (localY v d z - ε - (P.a - P.r)) 0 := le_max_right _ _
    nlinarith [hb.2.2.2.2]
  · rintro (hzC | hzB)
    · simp only [Set.mem_iUnion] at hzC
      rcases hzC with ⟨v', _, hzv'⟩
      by_cases heq : v = v'
      · subst heq; rw [coreOpen_rot_iff P v d] at hzv'
        rw [abs_of_pos (by linarith [hb.1, P.har_pos]),
            abs_of_pos (by linarith [hb.2.2.1, P.har_pos]),
            max_eq_left (by linarith [hb.1]),
            max_eq_left (by linarith [hb.2.2.1])] at hzv'
        linarith [hb.2.2.2.2]
      · exact not_mem_coreOpen_of_other_cell P heq hu hzv'
    · simp only [Set.mem_iUnion] at hzB
      rcases hzB with ⟨v', hv', d', hE', hzv'⟩
      refine not_mem_bridge_of_strict_cell P hT hu (fun d'' _ hB => ?_) v' hv' d' hE' hzv'
      rcases hB with ⟨hx1, _, hy, _⟩
      rw [abs_lt] at hy
      fin_cases d <;> fin_cases d'' <;> simp [localX, localY] at hb hx1 hy <;> linarith

private lemma active_concaveArc1_mem_frontier (P : RoundedParams)
    {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool} (hT : IsGridTree S E)
    (v : ℤ × ℤ) (d : Fin 4) (hact : IsActiveTag S E (.concaveArc1 v d)) {s : ℝ}
    (hs : s ∈ Set.Ico 0 (tagToPiece P (.concaveArc1 v d)).len) :
    (tagToPiece P (.concaveArc1 v d)).pos s ∈ frontier (unitV P S E) := by
  rw [frontier, (isOpen_unitV P S E).interior_eq]
  have hb := tag_mem_bounds P (.concaveArc1 v d) hs
  dsimp only at hb
  have hu := tag_in_strict_cell P (.concaveArc1 v d) hs (by intro _ _ h; cases h)
  dsimp only [ownerCell] at hu
  generalize (tagToPiece P (.concaveArc1 v d)).pos s = z at hb hu ⊢
  have hvS : v ∈ S := hact.1
  have hE : E v d = true := hact.2
  have hr := P.hr_pos
  have hw := P.hw_pos
  have hwr := P.hwr_lt_ar
  have har := P.har_lt_half
  refine ⟨?_, ?_⟩
  · apply mem_closure_unitV_of_ray P (norm_rot2_le_one d (-1) 1 (by norm_num) (by norm_num))
    refine ⟨min P.r P.w, lt_min hr hw, fun ε hε hεm => Or.inr (Set.mem_biUnion hvS
      (Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hE, ?_⟩⟩))⟩
    have hεr : ε < P.r := lt_of_lt_of_le hεm (min_le_left _ _)
    have hεw : ε < P.w := lt_of_lt_of_le hεm (min_le_right _ _)
    have hx : localX v d (z + ε • rot2 d (-1) 1) = localX v d z - ε := by
      fin_cases d <;> simp [localX, rot2, mkEuc2] <;> ring
    have hy : localY v d (z + ε • rot2 d (-1) 1) = localY v d z + ε := by
      fin_cases d <;> simp [localY, rot2, mkEuc2] <;> ring
    simp only [bridgeOpen, bridgeQ, Set.mem_ofPred_eq]
    rw [hx, hy]
    have hy_neg : localY v d z + ε < 0 := by linarith [hb.2.2.2.1]
    rw [abs_of_neg hy_neg]
    have hq_ge : P.a + P.r - (localX v d z - ε) ≤
        max (max (P.a + P.r - (localX v d z - ε)) (localX v d z - ε - (1 - P.a - P.r))) 0 :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hq_pos : 0 < P.a + P.r - (localX v d z - ε) := by linarith [hb.2.1]
    have hy_pos : 0 < P.w + P.r - -(localY v d z + ε) := by linarith [hb.2.2.1]
    refine ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2.1], ?_⟩
    have hq_sq : (P.a + P.r - (localX v d z - ε)) ^ 2 ≤
        max (max (P.a + P.r - (localX v d z - ε)) (localX v d z - ε - (1 - P.a - P.r))) 0 ^ 2 := by
      nlinarith
    nlinarith [hb.2.1, hb.2.2.1, hb.2.2.2.2]
  · rintro (hzC | hzB)
    · simp only [Set.mem_iUnion] at hzC
      rcases hzC with ⟨v', _, hzv'⟩
      by_cases heq : v = v'
      · subst heq; rw [coreOpen_rot_iff P v d] at hzv'
        rw [abs_of_pos (by linarith [hb.1, P.ha_pos])] at hzv'
        have h1 : P.r ≤ max (localX v d z - (P.a - P.r)) 0 :=
          le_trans (by linarith [hb.1]) (le_max_left _ _)
        nlinarith [sq_nonneg (max (|localY v d z| - (P.a - P.r)) 0)]
      · exact not_mem_coreOpen_of_other_cell P heq hu hzv'
    · simp only [Set.mem_iUnion] at hzB
      rcases hzB with ⟨v', hv', d', hE', hzv'⟩
      refine not_mem_bridge_of_strict_cell P hT hu (fun d'' _ hB => ?_) v' hv' d' hE' hzv'
      by_cases hd : d = d''
      · subst hd
        rcases hB with ⟨_, _, _, hq_lt⟩
        unfold bridgeQ at hq_lt
        have hinner : max (P.a + P.r - localX v d z) (localX v d z - (1 - P.a - P.r)) =
            P.a + P.r - localX v d z := max_eq_left (by linarith [hb.2.1, har])
        have hq_eq : max (max (P.a + P.r - localX v d z) (localX v d z - (1 - P.a - P.r))) 0 =
            P.a + P.r - localX v d z := by
          rw [hinner, max_eq_left (by linarith [hb.2.1])]
        rw [hq_eq, abs_of_neg (by linarith [hb.2.2.2.1])] at hq_lt
        nlinarith [hb.2.2.2.2]
      · rcases hB with ⟨hx1, _, hy, _⟩
        rw [abs_lt] at hy
        fin_cases d <;> fin_cases d'' <;> simp [localX, localY] at hb hx1 hy hd <;> linarith

private lemma active_concaveArc2_mem_frontier (P : RoundedParams)
    {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool} (hT : IsGridTree S E)
    (v : ℤ × ℤ) (d : Fin 4) (hact : IsActiveTag S E (.concaveArc2 v d)) {s : ℝ}
    (hs : s ∈ Set.Ico 0 (tagToPiece P (.concaveArc2 v d)).len) :
    (tagToPiece P (.concaveArc2 v d)).pos s ∈ frontier (unitV P S E) := by
  rw [frontier, (isOpen_unitV P S E).interior_eq]
  have hb := tag_mem_bounds P (.concaveArc2 v d) hs
  dsimp only at hb
  have hu := tag_in_strict_cell P (.concaveArc2 v d) hs (by intro _ _ h; cases h)
  dsimp only [ownerCell] at hu
  generalize (tagToPiece P (.concaveArc2 v d)).pos s = z at hb hu ⊢
  have hvS : v ∈ S := hact.1
  have hE : E v d = true := hact.2
  have hr := P.hr_pos
  have hw := P.hw_pos
  have hwr := P.hwr_lt_ar
  have har := P.har_lt_half
  have hn := concaveArc2_in_neighbor P v d hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
  dsimp only at hn
  refine ⟨?_, ?_⟩
  · apply mem_closure_unitV_of_ray P (norm_rot2_le_one d 1 1 (by norm_num) (by norm_num))
    refine ⟨min P.r P.w, lt_min hr hw, fun ε hε hεm => Or.inr (Set.mem_biUnion hvS
      (Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hE, ?_⟩⟩))⟩
    have hεr : ε < P.r := lt_of_lt_of_le hεm (min_le_left _ _)
    have hεw : ε < P.w := lt_of_lt_of_le hεm (min_le_right _ _)
    have hx : localX v d (z + ε • rot2 d 1 1) = localX v d z + ε := by
      fin_cases d <;> simp [localX, rot2, mkEuc2] <;> ring
    have hy : localY v d (z + ε • rot2 d 1 1) = localY v d z + ε := by
      fin_cases d <;> simp [localY, rot2, mkEuc2] <;> ring
    simp only [bridgeOpen, bridgeQ, Set.mem_ofPred_eq]
    rw [hx, hy]
    have hy_neg : localY v d z + ε < 0 := by linarith [hb.2.2.2.1]
    rw [abs_of_neg hy_neg]
    have hq_ge : localX v d z + ε - (1 - P.a - P.r) ≤
        max (max (P.a + P.r - (localX v d z + ε)) (localX v d z + ε - (1 - P.a - P.r))) 0 :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hq_pos : 0 < localX v d z + ε - (1 - P.a - P.r) := by linarith [hb.1]
    have hy_pos : 0 < P.w + P.r - -(localY v d z + ε) := by linarith [hb.2.2.1]
    refine ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2.1], ?_⟩
    have hq_sq : (localX v d z + ε - (1 - P.a - P.r)) ^ 2 ≤
        max (max (P.a + P.r - (localX v d z + ε)) (localX v d z + ε - (1 - P.a - P.r))) 0 ^ 2 := by
      nlinarith
    nlinarith [hb.1, hb.2.2.1, hb.2.2.2.2]
  · rintro (hzC | hzB)
    · simp only [Set.mem_iUnion] at hzC
      rcases hzC with ⟨v', _, hzv'⟩
      by_cases heq : gridStep v d = v'
      · subst heq; rw [coreOpen_rot_iff P (gridStep v d) (d + 2)] at hzv'
        rw [abs_of_pos (by linarith [hn.1, P.ha_pos])] at hzv'
        have h1 : P.r ≤ max (localX (gridStep v d) (d + 2) z - (P.a - P.r)) 0 :=
          le_trans (by linarith [hn.1]) (le_max_left _ _)
        nlinarith [sq_nonneg (max (|localY (gridStep v d) (d + 2) z| - (P.a - P.r)) 0)]
      · exact not_mem_coreOpen_of_other_cell P heq hu hzv'
    · simp only [Set.mem_iUnion] at hzB
      rcases hzB with ⟨v', hv', d', hE', hzv'⟩
      refine not_mem_bridge_of_strict_cell P hT hu (fun d'' _ hB => ?_) v' hv' d' hE' hzv'
      by_cases hd : d + 2 = d''
      · subst hd
        rw [bridgeOpen_symm] at hB
        rcases hB with ⟨_, _, _, hq_lt⟩
        unfold bridgeQ at hq_lt
        have hinner : max (P.a + P.r - localX v d z) (localX v d z - (1 - P.a - P.r)) =
            localX v d z - (1 - P.a - P.r) := max_eq_right (by linarith [hb.1, har])
        have hq_eq : max (max (P.a + P.r - localX v d z) (localX v d z - (1 - P.a - P.r))) 0 =
            localX v d z - (1 - P.a - P.r) := by
          rw [hinner, max_eq_left (by linarith [hb.1])]
        rw [hq_eq, abs_of_neg (by linarith [hb.2.2.2.1])] at hq_lt
        nlinarith [hb.2.2.2.2]
      · rcases hB with ⟨hx1, _, hy, _⟩
        rw [abs_lt] at hy
        let u := gridStep v d
        change P.a < localX u (d + 2) z ∧ localX u (d + 2) z ≤ P.a + P.r ∧
          P.w ≤ localY u (d + 2) z ∧ localY u (d + 2) z < P.w + P.r at hn
        change P.a - P.r < localX u d'' z at hx1
        change -(P.w + P.r) < localY u d'' z ∧ localY u d'' z < P.w + P.r at hy
        generalize hd2 : d + 2 = d₀ at hn hd
        fin_cases d₀ <;> fin_cases d'' <;> simp [localX, localY] at hn hx1 hy hd <;> linarith

private lemma active_bridgeSeg_mem_frontier (P : RoundedParams)
    {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool}
    (v : ℤ × ℤ) (d : Fin 4) (hact : IsActiveTag S E (.bridgeSeg v d)) {s : ℝ}
    (hs : s ∈ Set.Ico 0 (tagToPiece P (.bridgeSeg v d)).len) :
    (tagToPiece P (.bridgeSeg v d)).pos s ∈ frontier (unitV P S E) := by
  rw [frontier, (isOpen_unitV P S E).interior_eq]
  have hb := tag_mem_bounds P (.bridgeSeg v d) hs
  generalize (tagToPiece P (.bridgeSeg v d)).pos s = z at hb ⊢
  have hvS : v ∈ S := hact.1
  have hE : E v d = true := hact.2
  have hr := P.hr_pos
  have hw := P.hw_pos
  have hwr := P.hwr_lt_ar
  have har := P.har_lt_half
  have ha := P.ha_lt_half
  refine ⟨?_, ?_⟩
  · apply mem_closure_unitV_of_ray P (norm_rot2_le_one d 0 1 (by norm_num) (by norm_num))
    refine ⟨P.w, hw, fun ε hε hεw => Or.inr (Set.mem_biUnion hvS
      (Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hE, ?_⟩⟩))⟩
    have hx : localX v d (z + ε • rot2 d 0 1) = localX v d z := by
      fin_cases d <;> simp [localX, rot2, mkEuc2]
    have hy : localY v d (z + ε • rot2 d 0 1) = -P.w + ε := by
      fin_cases d <;> simp [localY, rot2, mkEuc2] at hb ⊢ <;> linarith [hb.2.2]
    simp only [bridgeOpen, Set.mem_ofPred_eq]
    rw [hx, hy, abs_of_neg (by linarith)]
    refine ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith, ?_⟩
    have h1 : P.r < P.w + P.r - -(-P.w + ε) := by linarith
    nlinarith [sq_nonneg (bridgeQ P (localX v d z))]
  · rintro (hzC | hzB)
    · simp only [Set.mem_iUnion] at hzC
      rcases hzC with ⟨v', _, hzv'⟩
      rcases coreOpen_subset_box P v' hzv' with ⟨h0, h1⟩
      have hno_int : ∀ (x : ℝ) (k m : ℤ),
          (k : ℝ) + P.a + P.r ≤ x → x ≤ (k : ℝ) + 1 - P.a - P.r → |x - (m : ℝ)| < P.a → False := by
        intro x k m hx1 hx2 hlt
        rw [abs_lt] at hlt
        have h1 : (k : ℤ) < m := by exact_mod_cast (show (k : ℝ) < (m : ℝ) by linarith)
        have h2 : m < k + 1 := by exact_mod_cast (show (m : ℝ) < ((k + 1 : ℤ) : ℝ) by push_cast; linarith)
        omega
      fin_cases d <;> simp [localX, localY] at hb
      · exact hno_int (z 0) v.1 v'.1 (by linarith [hb.1]) (by linarith [hb.2.1]) h0
      · exact hno_int (z 1) v.2 v'.2 (by linarith [hb.1]) (by linarith [hb.2.1]) h1
      · exact hno_int (z 0) (v.1 - 1) v'.1 (by push_cast; linarith [hb.2.1]) (by push_cast; linarith [hb.1]) h0
      · exact hno_int (z 1) (v.2 - 1) v'.2 (by push_cast; linarith [hb.2.1]) (by push_cast; linarith [hb.1]) h1
    · simp only [Set.mem_iUnion] at hzB
      rcases hzB with ⟨v', _, d', _, hzv'⟩
      by_cases hsame : (v' = v ∧ d' = d) ∨ (v' = gridStep v d ∧ d' = d + 2)
      · have hzB' : z ∈ bridgeOpen P v d := by
          rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hzv'
          · rwa [bridgeOpen_symm] at hzv'
        rcases hzB' with ⟨_, _, _, hq_lt⟩
        unfold bridgeQ at hq_lt
        have hq0 : max (max (P.a + P.r - localX v d z) (localX v d z - (1 - P.a - P.r))) 0 = 0 :=
          max_eq_right (max_le (by linarith [hb.1]) (by linarith [hb.2.1]))
        rw [hq0, hb.2.2, abs_neg, abs_of_pos hw] at hq_lt
        nlinarith
      · rcases hzv' with ⟨hx1', hx2', hy', _⟩
        rw [abs_lt] at hy'
        have hno_perp : ∀ (x : ℝ) (k m : ℤ),
            (k : ℝ) + P.a + P.r ≤ x → x ≤ (k : ℝ) + 1 - P.a - P.r →
            -(P.w + P.r) < x - (m : ℝ) → x - (m : ℝ) < P.w + P.r → False := by
          intro x k m h1 h2 h3 h4
          have hi1 : k < m := by exact_mod_cast (show (k : ℝ) < (m : ℝ) by linarith)
          have hi2 : m < k + 1 := by exact_mod_cast (show (m : ℝ) < ((k + 1 : ℤ) : ℝ) by push_cast; linarith)
          omega
        have hsame_k : ∀ (x : ℝ) (k₁ k₂ : ℤ),
            (k₁ : ℝ) + P.a + P.r ≤ x → x ≤ (k₁ : ℝ) + 1 - P.a - P.r →
            (k₂ : ℝ) + P.a - P.r < x → x < (k₂ : ℝ) + 1 - P.a + P.r → k₁ = k₂ := by
          intro x k₁ k₂ h1 h2 h3 h4
          have hi1 : k₁ < k₂ + 1 := by exact_mod_cast (show (k₁ : ℝ) < ((k₂ + 1 : ℤ) : ℝ) by push_cast; linarith)
          have hi2 : k₂ < k₁ + 1 := by exact_mod_cast (show (k₂ : ℝ) < ((k₁ + 1 : ℤ) : ℝ) by push_cast; linarith)
          omega
        have hsame_m : ∀ (m₁ m₂ : ℤ),
            |((m₁ : ℝ) - P.w) - (m₂ : ℝ)| < P.w + P.r → m₁ = m₂ := by
          intro m₁ m₂ h
          rw [abs_lt] at h
          have hi1 : m₁ < m₂ + 1 := by exact_mod_cast (show (m₁ : ℝ) < ((m₂ + 1 : ℤ) : ℝ) by push_cast; linarith)
          have hi2 : m₂ < m₁ + 1 := by exact_mod_cast (show (m₂ : ℝ) < ((m₁ + 1 : ℤ) : ℝ) by push_cast; linarith)
          omega
        have hsame_m' : ∀ (m₁ m₂ : ℤ),
            |((m₁ : ℝ) + P.w) - (m₂ : ℝ)| < P.w + P.r → m₁ = m₂ := by
          intro m₁ m₂ h
          rw [abs_lt] at h
          have hi1 : m₁ < m₂ + 1 := by exact_mod_cast (show (m₁ : ℝ) < ((m₂ + 1 : ℤ) : ℝ) by push_cast; linarith)
          have hi2 : m₂ < m₁ + 1 := by exact_mod_cast (show (m₂ : ℝ) < ((m₁ + 1 : ℤ) : ℝ) by push_cast; linarith)
          omega
        fin_cases d <;> fin_cases d' <;> simp [localX, localY] at hb hx1' hx2' hy'
        · have h1 := hsame_k (z 0) v.1 v'.1 (by linarith [hb.1]) (by linarith [hb.2.1]) (by linarith) (by linarith)
          have h2 := hsame_m v.2 v'.2 (by rw [abs_lt]; constructor <;> linarith [hb.2.2])
          exact hsame (Or.inl ⟨Prod.ext h1.symm h2.symm, rfl⟩)
        · exact hno_perp (z 0) v.1 v'.1 (by linarith [hb.1]) (by linarith [hb.2.1]) (by linarith) (by linarith)
        · have h1 := hsame_k (z 0) v.1 (v'.1 - 1) (by linarith [hb.1]) (by linarith [hb.2.1]) (by push_cast; linarith) (by push_cast; linarith)
          have h2 := hsame_m v.2 v'.2 (by rw [abs_lt]; constructor <;> linarith [hb.2.2])
          exact hsame (Or.inr ⟨Prod.ext (by simp [gridStep]; omega) (by simp [gridStep]; omega), by decide⟩)
        · exact hno_perp (z 0) v.1 v'.1 (by linarith [hb.1]) (by linarith [hb.2.1]) (by linarith) (by linarith)
        · exact hno_perp (z 1) v.2 v'.2 (by linarith [hb.1]) (by linarith [hb.2.1]) (by linarith) (by linarith)
        · have h1 := hsame_k (z 1) v.2 v'.2 (by linarith [hb.1]) (by linarith [hb.2.1]) (by linarith) (by linarith)
          have h2 := hsame_m' v.1 v'.1 (by rw [abs_lt]; constructor <;> linarith [hb.2.2])
          exact hsame (Or.inl ⟨Prod.ext h2.symm h1.symm, rfl⟩)
        · exact hno_perp (z 1) v.2 v'.2 (by linarith [hb.1]) (by linarith [hb.2.1]) (by linarith) (by linarith)
        · have h1 := hsame_k (z 1) v.2 (v'.2 - 1) (by linarith [hb.1]) (by linarith [hb.2.1]) (by push_cast; linarith) (by push_cast; linarith)
          have h2 := hsame_m' v.1 v'.1 (by rw [abs_lt]; constructor <;> linarith [hb.2.2])
          exact hsame (Or.inr ⟨Prod.ext (by simp [gridStep]; omega) (by simp [gridStep]; omega), by decide⟩)
        · have h1 := hsame_k (z 0) (v.1 - 1) v'.1 (by push_cast; linarith [hb.2.1]) (by push_cast; linarith [hb.1]) (by linarith) (by linarith)
          have h2 := hsame_m' v.2 v'.2 (by rw [abs_lt]; constructor <;> linarith [hb.2.2])
          exact hsame (Or.inr ⟨Prod.ext (by simp [gridStep]; omega) (by simp [gridStep]; omega), by decide⟩)
        · exact hno_perp (z 0) (v.1 - 1) v'.1 (by push_cast; linarith [hb.2.1]) (by push_cast; linarith [hb.1]) (by linarith) (by linarith)
        · have h1 := hsame_k (z 0) (v.1 - 1) (v'.1 - 1) (by push_cast; linarith [hb.2.1]) (by push_cast; linarith [hb.1]) (by push_cast; linarith) (by push_cast; linarith)
          have h2 := hsame_m' v.2 v'.2 (by rw [abs_lt]; constructor <;> linarith [hb.2.2])
          exact hsame (Or.inl ⟨Prod.ext (by omega) h2.symm, rfl⟩)
        · exact hno_perp (z 0) (v.1 - 1) v'.1 (by push_cast; linarith [hb.2.1]) (by push_cast; linarith [hb.1]) (by linarith) (by linarith)
        · exact hno_perp (z 1) (v.2 - 1) v'.2 (by push_cast; linarith [hb.2.1]) (by push_cast; linarith [hb.1]) (by linarith) (by linarith)
        · have h1 := hsame_k (z 1) (v.2 - 1) v'.2 (by push_cast; linarith [hb.2.1]) (by push_cast; linarith [hb.1]) (by linarith) (by linarith)
          have h2 := hsame_m v.1 v'.1 (by rw [abs_lt]; constructor <;> linarith [hb.2.2])
          exact hsame (Or.inr ⟨Prod.ext (by simp [gridStep]; omega) (by simp [gridStep]; omega), by decide⟩)
        · exact hno_perp (z 1) (v.2 - 1) v'.2 (by push_cast; linarith [hb.2.1]) (by push_cast; linarith [hb.1]) (by linarith) (by linarith)
        · have h1 := hsame_k (z 1) (v.2 - 1) (v'.2 - 1) (by push_cast; linarith [hb.2.1]) (by push_cast; linarith [hb.1]) (by push_cast; linarith) (by push_cast; linarith)
          have h2 := hsame_m v.1 v'.1 (by rw [abs_lt]; constructor <;> linarith [hb.2.2])
          exact hsame (Or.inl ⟨Prod.ext h2.symm (by omega), rfl⟩)

/-- Every point on an active boundary piece lies in `frontier (unitV P S E)`. -/
lemma active_tag_subset_frontier (P : RoundedParams)
    {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool} (hT : IsGridTree S E)
    (t : PieceTag) (hact : IsActiveTag S E t) {s : ℝ}
    (hs : s ∈ Set.Ico 0 (tagToPiece P t).len) :
    (tagToPiece P t).pos s ∈ frontier (unitV P S E) := by
  cases t with
  | fullSide v d => exact active_fullSide_mem_frontier P hT v d hact hs
  | lowerSide v d => exact active_lowerSide_mem_frontier P hT v d hact hs
  | upperSide v d => exact active_upperSide_mem_frontier P hT v d hact hs
  | convexArc v d => exact active_convexArc_mem_frontier P hT v d hact hs
  | concaveArc1 v d => exact active_concaveArc1_mem_frontier P hT v d hact hs
  | concaveArc2 v d => exact active_concaveArc2_mem_frontier P hT v d hact hs
  | bridgeSeg v d => exact active_bridgeSeg_mem_frontier P v d hact hs

/-- Helper: given `u, w ≥ 0` with `u > 0` and `u² + w² = r²` (`r > 0`), there exists `s ∈ [0, π r / 2)`
with `r * cos(s/r) = u` and `r * sin(s/r) = w`. -/
private lemma exists_quarter_arc_param {r u w : ℝ} (hr : 0 < r)
    (hu : 0 < u) (hw : 0 ≤ w) (hsq : u ^ 2 + w ^ 2 = r ^ 2) :
    ∃ s ∈ Set.Ico 0 (Real.pi * r / 2),
      r * Real.cos (s / r) = u ∧ r * Real.sin (s / r) = w := by
  have hw_lt : w < r := by nlinarith
  have hdiv_nn : 0 ≤ w / r := div_nonneg hw hr.le
  have hdiv_lt : w / r < 1 := (div_lt_one hr).mpr hw_lt
  let θ := Real.arcsin (w / r)
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr hdiv_nn
  have hθlt : θ < Real.pi / 2 := by
    have hle : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      have hsin : Real.sin θ = w / r := Real.sin_arcsin (by linarith) hdiv_lt.le
      rw [h, Real.sin_pi_div_two] at hsin
      linarith
  refine ⟨r * θ, ⟨mul_nonneg hr.le hθ0, by nlinarith⟩, ?_, ?_⟩
  · have hdiv : r * θ / r = θ := mul_div_cancel_left₀ θ hr.ne'
    rw [hdiv]
    have hsin : Real.sin θ = w / r := Real.sin_arcsin (by linarith) hdiv_lt.le
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθlt.le⟩
    have hcos_sq : (r * Real.cos θ) ^ 2 = u ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq θ
      rw [hsin] at h1
      have h2 : (r * Real.cos θ) ^ 2 = r ^ 2 * (Real.cos θ) ^ 2 := by ring
      have h3 : r ^ 2 * (1 - (w / r) ^ 2) = r ^ 2 - w ^ 2 := by field_simp [hr.ne']
      nlinarith
    nlinarith [mul_nonneg hr.le hcos_nn]
  · have hdiv : r * θ / r = θ := mul_div_cancel_left₀ θ hr.ne'
    rw [hdiv, Real.sin_arcsin (by linarith) hdiv_lt.le]
    exact mul_div_cancel₀ w hr.ne'

/-- Every point of `frontier (unitV P S E)` lies on some active boundary piece! -/
lemma frontier_subset_active_tags (P : RoundedParams)
    {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool} (hT : IsGridTree S E) :
    frontier (unitV P S E) ⊆
      ⋃ (t : PieceTag) (_ : IsActiveTag S E t),
        (tagToPiece P t).pos '' Set.Ico 0 (tagToPiece P t).len := by
  intro z hz
  rw [frontier, (isOpen_unitV P S E).interior_eq] at hz
  rcases hz with ⟨hz_cl, hz_not⟩
  have hr := P.hr_pos
  have hw := P.hw_pos
  have hwr := P.hwr_lt_ar
  have har := P.har_lt_half
  -- Distribute `closure` over the finite union defining `unitV`!
  have hcl_union : closure (unitV P S E) =
      (⋃ v ∈ S, closure (coreOpen P v)) ∪
      (⋃ v ∈ S, ⋃ (d : Fin 4) (_ : E v d = true), closure (bridgeOpen P v d)) := by
    unfold unitV
    rw [closure_union]
    congr 1
    · exact S.closure_biUnion (fun v => coreOpen P v)
    · rw [S.closure_biUnion]
      refine Set.iUnion₂_congr fun v _ => ?_
      rw [closure_iUnion_of_finite]
      refine Set.iUnion_congr fun d => ?_
      by_cases hE : E v d = true
      · simp [hE]
      · simp [hE]
  rw [hcl_union] at hz_cl
  -- Helper: hit an active tag `t` with explicit parameter `s`.
  have hit : ∀ (t : PieceTag), IsActiveTag S E t →
      ∀ s ∈ Set.Ico 0 (tagToPiece P t).len, (tagToPiece P t).pos s = z →
      z ∈ ⋃ (t' : PieceTag) (_ : IsActiveTag S E t'),
        (tagToPiece P t').pos '' Set.Ico 0 (tagToPiece P t').len := by
    intro t hact s hs hEq
    exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨hact, s, hs, hEq⟩⟩
  rcases hz_cl with hzC | hzB
  · -- Case 1: `z ∈ closure (coreOpen P v) \ unitV` for some `v ∈ S`.
    simp only [Set.mem_iUnion] at hzC
    rcases hzC with ⟨v, hvS, hzv⟩
    have hnot_core : z ∉ coreOpen P v := fun h => hz_not (Or.inl (Set.mem_biUnion hvS h))
    have hle := closure_coreOpen_subset P v hzv
    have hge : P.r ^ 2 ≤ (max (|z 0 - (v.1 : ℝ)| - (P.a - P.r)) 0) ^ 2 +
        (max (|z 1 - (v.2 : ℝ)| - (P.a - P.r)) 0) ^ 2 := not_lt.mp hnot_core
    have heq_sq : (max (|z 0 - (v.1 : ℝ)| - (P.a - P.r)) 0) ^ 2 +
        (max (|z 1 - (v.2 : ℝ)| - (P.a - P.r)) 0) ^ 2 = P.r ^ 2 := le_antisymm hle hge
    -- Split by whether BOTH `|dx|, |dy| ≥ a - r` (convex corner) or ONE is `< a - r` (flat side).
    by_cases hboth : P.a - P.r ≤ |z 0 - (v.1 : ℝ)| ∧ P.a - P.r ≤ |z 1 - (v.2 : ℝ)|
    · -- Choose the quadrant `d : Fin 4` so `localX v d z ≥ a - r` and `localY v d z ≥ a - r`!
      have hquad : ∃ d : Fin 4, P.a - P.r ≤ localX v d z ∧ P.a - P.r ≤ localY v d z := by
        by_cases hx : 0 ≤ z 0 - (v.1 : ℝ) <;> by_cases hy : 0 ≤ z 1 - (v.2 : ℝ)
        · exact ⟨0, by simp only [localX]; rw [abs_of_nonneg hx] at hboth; linarith [hboth.1],
                    by simp only [localY]; rw [abs_of_nonneg hy] at hboth; linarith [hboth.2]⟩
        · exact ⟨3, by simp only [localX]; rw [abs_of_neg (lt_of_not_ge hy)] at hboth; linarith [hboth.2],
                    by simp only [localY]; rw [abs_of_nonneg hx] at hboth; linarith [hboth.1]⟩
        · exact ⟨1, by simp only [localX]; rw [abs_of_nonneg hy] at hboth; linarith [hboth.2],
                    by simp only [localY]; rw [abs_of_neg (lt_of_not_ge hx)] at hboth; linarith [hboth.1]⟩
        · exact ⟨2, by simp only [localX]; rw [abs_of_neg (lt_of_not_ge hx)] at hboth; linarith [hboth.1],
                    by simp only [localY]; rw [abs_of_neg (lt_of_not_ge hy)] at hboth; linarith [hboth.2]⟩
      rcases hquad with ⟨d, hx_ge, hy_ge⟩
      have hsq_d : (localX v d z - (P.a - P.r)) ^ 2 + (localY v d z - (P.a - P.r)) ^ 2 = P.r ^ 2 := by
        have hperm : (max (|localX v d z| - (P.a - P.r)) 0) ^ 2 +
            (max (|localY v d z| - (P.a - P.r)) 0) ^ 2 = P.r ^ 2 := by
          fin_cases d <;> simpa [localX, localY, abs_sub_comm, add_comm] using heq_sq
        rw [abs_of_pos (by linarith [P.har_pos]), abs_of_pos (by linarith [P.har_pos]),
            max_eq_left (by linarith), max_eq_left (by linarith)] at hperm
        exact hperm
      by_cases hx_gt : P.a - P.r < localX v d z
      · -- Strict interior / start of `convexArc v d`!
        rcases exists_quarter_arc_param hr (sub_pos.mpr hx_gt) (sub_nonneg.mpr hy_ge) hsq_d with
          ⟨s, hs, hcos, hsin⟩
        apply hit (.convexArc v d) hvS s hs
        conv_rhs => rw [← localXY_spec v d z]
        simp only [tagToPiece, mkConvexArcPiece]
        congr 1; congr 1 <;> linarith
      · -- Corner endpoint `localX v d z = a - r`, `localY v d z = a`: that is `s = 0` of side `(v, d + 1)`!
        have hx_eq : localX v d z = P.a - P.r := le_antisymm (not_lt.mp hx_gt) hx_ge
        have hy_eq : localY v d z = P.a := by
          rw [hx_eq, sub_self, zero_pow (by norm_num), zero_add] at hsq_d
          nlinarith
        have hpt : cellOrigin v + rot2 (d + 1) P.a (-(P.a - P.r)) = z := by
          rw [rot2_succ, neg_neg, ← hx_eq, ← hy_eq, localXY_spec]
        by_cases hE1 : E v (d + 1) = true
        · exact hit (.lowerSide v (d + 1)) ⟨hvS, hE1⟩ 0 ⟨le_rfl, P.hseg_half_pos⟩
            (by simpa [tagToPiece, mkLinePiece] using hpt)
        · exact hit (.fullSide v (d + 1)) ⟨hvS, Bool.eq_false_iff.mpr hE1⟩ 0 ⟨le_rfl, P.hseg_full_pos⟩
            (by simpa [tagToPiece, mkLinePiece] using hpt)
    · -- Flat side: one coordinate has `|·| < a - r`, so the other has `|·| = a`!
      have hside : ∃ d : Fin 4, localX v d z = P.a ∧ |localY v d z| < P.a - P.r := by
        have hlt_or : |z 0 - (v.1 : ℝ)| < P.a - P.r ∨ |z 1 - (v.2 : ℝ)| < P.a - P.r := by
          by_contra h; push Not at h; exact hboth h
        rcases hlt_or with h0lt | h1lt
        · have hm0 : max (|z 0 - (v.1 : ℝ)| - (P.a - P.r)) 0 = 0 := max_eq_right (by linarith)
          rw [hm0, zero_pow (by norm_num), zero_add] at heq_sq
          have h1eq : |z 1 - (v.2 : ℝ)| = P.a := by
            have hnn : 0 ≤ max (|z 1 - (v.2 : ℝ)| - (P.a - P.r)) 0 := le_max_right _ _
            have hm : max (|z 1 - (v.2 : ℝ)| - (P.a - P.r)) 0 = P.r := by nlinarith
            have hge1 : P.a - P.r ≤ |z 1 - (v.2 : ℝ)| := by
              by_contra hc; rw [max_eq_right (by linarith)] at hm; linarith
            rw [max_eq_left (by linarith)] at hm; linarith
          rcases eq_or_eq_neg_of_abs_eq h1eq with hpos | hneg
          · exact ⟨1, by simpa [localX] using hpos, by simpa [localY, abs_sub_comm] using h0lt⟩
          · exact ⟨3, by simp [localX]; linarith, by simpa [localY] using h0lt⟩
        · have hm1 : max (|z 1 - (v.2 : ℝ)| - (P.a - P.r)) 0 = 0 := max_eq_right (by linarith)
          rw [hm1, zero_pow (by norm_num), add_zero] at heq_sq
          have h0eq : |z 0 - (v.1 : ℝ)| = P.a := by
            have hnn : 0 ≤ max (|z 0 - (v.1 : ℝ)| - (P.a - P.r)) 0 := le_max_right _ _
            have hm : max (|z 0 - (v.1 : ℝ)| - (P.a - P.r)) 0 = P.r := by nlinarith
            have hge0 : P.a - P.r ≤ |z 0 - (v.1 : ℝ)| := by
              by_contra hc; rw [max_eq_right (by linarith)] at hm; linarith
            rw [max_eq_left (by linarith)] at hm; linarith
          rcases eq_or_eq_neg_of_abs_eq h0eq with hpos | hneg
          · exact ⟨0, by simpa [localX] using hpos, by simpa [localY] using h1lt⟩
          · exact ⟨2, by simp [localX]; linarith, by simpa [localY, abs_sub_comm] using h1lt⟩
      rcases hside with ⟨d, hx_eq, hy_lt⟩
      rw [abs_lt] at hy_lt
      by_cases hE : E v d = true
      · -- Since `E v d = true` and `z ∉ bridgeOpen P v d`, we MUST have `|localY v d z| ≥ w + r`!
        have hnotB : z ∉ bridgeOpen P v d := fun h =>
          hz_not (Or.inr (Set.mem_biUnion hvS (Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hE, h⟩⟩)))
        have hy_ge_wr : P.w + P.r ≤ |localY v d z| := by
          by_contra hlt
          push Not at hlt
          apply hnotB
          simp only [bridgeOpen, bridgeQ, Set.mem_ofPred_eq]
          rw [hx_eq]
          have hinner : max (P.a + P.r - P.a) (P.a - (1 - P.a - P.r)) = P.r := by
            have : P.a + P.r - P.a = P.r := by ring
            rw [this]; exact max_eq_left (by linarith [P.har_lt_half])
          have hq : max (max (P.a + P.r - P.a) (P.a - (1 - P.a - P.r))) 0 = P.r := by
            rw [hinner, max_eq_left hr.le]
          rw [hq]
          refine ⟨by linarith, by linarith [P.ha_lt_half], hlt, ?_⟩
          have hpos : 0 < P.w + P.r - |localY v d z| := by linarith
          nlinarith
        by_cases hy_neg : localY v d z ≤ -(P.w + P.r)
        · by_cases hy_lt' : localY v d z < -(P.w + P.r)
          · apply hit (.lowerSide v d) ⟨hvS, hE⟩ (localY v d z + (P.a - P.r))
              ⟨by linarith [hy_lt.1], by dsimp only [tagToPiece, mkLinePiece]; linarith⟩
            conv_rhs => rw [← localXY_spec v d z]
            simp only [tagToPiece, mkLinePiece, hx_eq]; congr 1; congr 1 <;> ring
          · have hy_eq : localY v d z = -(P.w + P.r) := le_antisymm hy_neg (not_lt.mp hy_lt')
            apply hit (.concaveArc1 v d) ⟨hvS, hE⟩ 0 ⟨le_rfl, P.harc_pos⟩
            conv_rhs => rw [← localXY_spec v d z]
            simp only [tagToPiece, mkConcaveArc1Piece, zero_div, Real.cos_zero, Real.sin_zero,
              mul_one, mul_zero, add_zero, hx_eq, hy_eq]
            congr 1; congr 1; ring
        · have hy_ge : P.w + P.r ≤ localY v d z := by
            rw [le_abs] at hy_ge_wr
            rcases hy_ge_wr with h | h
            · exact h
            · linarith
          apply hit (.upperSide v d) ⟨hvS, hE⟩ (localY v d z - (P.w + P.r))
            ⟨by linarith, by dsimp only [tagToPiece, mkLinePiece]; linarith [hy_lt.2]⟩
          conv_rhs => rw [← localXY_spec v d z]
          simp only [tagToPiece, mkLinePiece, hx_eq]; congr 1; congr 1 <;> ring
      · -- `E v d = false`: on `fullSide v d`!
        apply hit (.fullSide v d) ⟨hvS, Bool.eq_false_iff.mpr hE⟩ (localY v d z + (P.a - P.r))
          ⟨by linarith [hy_lt.1], by dsimp only [tagToPiece, mkLinePiece]; linarith [hy_lt.2]⟩
        conv_rhs => rw [← localXY_spec v d z]
        simp only [tagToPiece, mkLinePiece, hx_eq]; congr 1; congr 1 <;> ring
  · -- Case 2: `z ∈ closure (bridgeOpen P v d) \ unitV` for some `v ∈ S, E v d = true`.
    simp only [Set.mem_iUnion] at hzB
    rcases hzB with ⟨v, hvS, d, hE, hzv⟩
    -- Symmetry reduction: WLOG `localY v d z ≤ 0` (otherwise swap `(v, d)` with `(gridStep v d, d + 2)`!).
    have hreduce : ∀ (v₀ : ℤ × ℤ) (d₀ : Fin 4), v₀ ∈ S → E v₀ d₀ = true →
        z ∈ closure (bridgeOpen P v₀ d₀) → localY v₀ d₀ z ≤ 0 →
        z ∈ ⋃ (t' : PieceTag) (_ : IsActiveTag S E t'),
          (tagToPiece P t').pos '' Set.Ico 0 (tagToPiece P t').len := by
      intro v₀ d₀ hv₀ hE₀ hcl₀ hy_le0
      have hu₀ : gridStep v₀ d₀ ∈ S := (hT.edge_mem hE₀).2
      have hE₀_opp : E (gridStep v₀ d₀) (d₀ + 2) = true := by rw [hT.edge_symm, hE₀]
      have hcl_b := closure_bridgeOpen_subset P v₀ d₀ hcl₀
      rcases hcl_b with ⟨hx1, hx2, hy_abs, hq_ge⟩
      have hnot_v₀ : z ∉ coreOpen P v₀ := fun h => hz_not (Or.inl (Set.mem_biUnion hv₀ h))
      have hnot_u₀ : z ∉ coreOpen P (gridStep v₀ d₀) := fun h => hz_not (Or.inl (Set.mem_biUnion hu₀ h))
      have hnot_B₀ : z ∉ bridgeOpen P v₀ d₀ := fun h =>
        hz_not (Or.inr (Set.mem_biUnion hv₀ (Set.mem_iUnion.mpr ⟨d₀, Set.mem_iUnion.mpr ⟨hE₀, h⟩⟩)))
      -- Since `z ∉ coreOpen P v₀` and `|localY| ≤ w + r < a - r`, we MUST have `localX ≥ a`!
      have hx_ge_a : P.a ≤ localX v₀ d₀ z := by
        by_contra hlt
        push Not at hlt
        apply hnot_v₀
        have hmy : max (|localY v₀ d₀ z| - (P.a - P.r)) 0 = 0 := max_eq_right (by linarith [hwr])
        rw [coreOpen_rot_iff P v₀ d₀, abs_of_pos (by linarith [P.har_pos]),
            hmy, zero_pow (by norm_num), add_zero]
        have hnn : 0 ≤ max (localX v₀ d₀ z - (P.a - P.r)) 0 := le_max_right _ _
        have hm : max (localX v₀ d₀ z - (P.a - P.r)) 0 < P.r := max_lt (by linarith) hr
        nlinarith
      -- Symmetrically, since `z ∉ coreOpen P (gridStep v₀ d₀)`, we MUST have `localX ≤ 1 - a`!
      have hx_le_1a : localX v₀ d₀ z ≤ 1 - P.a := by
        by_contra hgt
        push Not at hgt
        apply hnot_u₀
        rw [coreOpen_rot_iff P (gridStep v₀ d₀) (d₀ + 2)]
        have hrelX : localX (gridStep v₀ d₀) (d₀ + 2) z = 1 - localX v₀ d₀ z := by
          fin_cases d₀ <;> simp [localX, gridStep] <;> ring
        have hrelY : localY (gridStep v₀ d₀) (d₀ + 2) z = -localY v₀ d₀ z := by
          fin_cases d₀ <;> simp [localY, gridStep]
        have hmy : max (|localY v₀ d₀ z| - (P.a - P.r)) 0 = 0 := max_eq_right (by linarith [hwr])
        rw [hrelX, hrelY, abs_neg, abs_of_pos (by linarith [P.har_pos]),
            hmy, zero_pow (by norm_num), add_zero]
        have hnn : 0 ≤ max (1 - localX v₀ d₀ z - (P.a - P.r)) 0 := le_max_right _ _
        have hm : max (1 - localX v₀ d₀ z - (P.a - P.r)) 0 < P.r := max_lt (by linarith) hr
        nlinarith
      -- Therefore `q(x)² + (w + r + y)² = r²`!
      have hq_eq : (bridgeQ P (localX v₀ d₀ z)) ^ 2 + (P.w + P.r - |localY v₀ d₀ z|) ^ 2 = P.r ^ 2 := by
        apply le_antisymm _ hq_ge
        by_cases hylt : |localY v₀ d₀ z| < P.w + P.r
        · exact not_lt.mp fun hgt => hnot_B₀ ⟨by linarith, by linarith, hylt, hgt⟩
        · have hy_eq : |localY v₀ d₀ z| = P.w + P.r := le_antisymm hy_abs (not_lt.mp hylt)
          rw [hy_eq, sub_self, zero_pow (by norm_num), add_zero]
          have hqb : bridgeQ P (localX v₀ d₀ z) ≤ P.r := by
            unfold bridgeQ
            exact max_le (max_le (by linarith) (by linarith)) hr.le
          have hqnn : 0 ≤ bridgeQ P (localX v₀ d₀ z) := le_max_right _ _
          nlinarith
      rw [abs_of_nonpos hy_le0] at hy_abs hq_eq
      -- Split into the 3 x-intervals: `[a, a+r)`, `[a+r, 1-a-r)`, `[1-a-r, 1-a]`.
      by_cases hx_left : localX v₀ d₀ z < P.a + P.r
      · -- `concaveArc1 v₀ d₀`: `(a + r - x)² + (w + r + y)² = r²`, `a + r - x > 0`, `w + r + y ≥ 0`!
        have hqv : bridgeQ P (localX v₀ d₀ z) = P.a + P.r - localX v₀ d₀ z := by
          unfold bridgeQ
          have hinner : max (P.a + P.r - localX v₀ d₀ z) (localX v₀ d₀ z - (1 - P.a - P.r)) =
              P.a + P.r - localX v₀ d₀ z := max_eq_left (by linarith)
          rw [hinner, max_eq_left (by linarith)]
        rw [hqv] at hq_eq
        rcases exists_quarter_arc_param hr (by linarith : 0 < P.a + P.r - localX v₀ d₀ z)
            (by linarith : 0 ≤ P.w + P.r + localY v₀ d₀ z) (by linarith : _ ^ 2 + _ ^ 2 = P.r ^ 2) with
          ⟨s, hs, hcos, hsin⟩
        apply hit (.concaveArc1 v₀ d₀) ⟨hv₀, hE₀⟩ s hs
        conv_rhs => rw [← localXY_spec v₀ d₀ z]
        simp only [tagToPiece, mkConcaveArc1Piece]
        congr 1; congr 1 <;> linarith
      · by_cases hx_mid : localX v₀ d₀ z < 1 - P.a - P.r
        · -- `bridgeSeg v₀ d₀`: `bridgeQ = 0`, so `w + r + y = r`, i.e., `y = -w`!
          have hqv : bridgeQ P (localX v₀ d₀ z) = 0 := by
            unfold bridgeQ
            exact max_eq_right (max_le (by linarith) (by linarith))
          rw [hqv, zero_pow (by norm_num), zero_add] at hq_eq
          have hy_eq : localY v₀ d₀ z = -P.w := by nlinarith
          apply hit (.bridgeSeg v₀ d₀) ⟨hv₀, hE₀⟩ (localX v₀ d₀ z - (P.a + P.r))
            ⟨by linarith, by dsimp only [tagToPiece, mkLinePiece]; linarith⟩
          conv_rhs => rw [← localXY_spec v₀ d₀ z]
          simp only [tagToPiece, mkLinePiece, hy_eq]; congr 1; congr 1 <;> ring
        · -- `x ∈ [1 - a - r, 1 - a]`: either `x < 1 - a` (`concaveArc2 v₀ d₀`) or `x = 1 - a` (`s = 0` of `upperSide u₀ (d₀ + 2)`)!
          have hqv : bridgeQ P (localX v₀ d₀ z) = localX v₀ d₀ z - (1 - P.a - P.r) := by
            unfold bridgeQ
            have hinner : max (P.a + P.r - localX v₀ d₀ z) (localX v₀ d₀ z - (1 - P.a - P.r)) =
                localX v₀ d₀ z - (1 - P.a - P.r) := max_eq_right (by linarith)
            rw [hinner, max_eq_left (by linarith)]
          rw [hqv] at hq_eq
          by_cases hx_end : localX v₀ d₀ z < 1 - P.a
          · have hu_pos : 0 < P.w + P.r + localY v₀ d₀ z := by
              by_contra hle; push Not at hle
              have h0 : P.w + P.r + localY v₀ d₀ z = 0 := le_antisymm hle (by linarith)
              nlinarith
            rcases exists_quarter_arc_param hr hu_pos (by linarith : 0 ≤ localX v₀ d₀ z - (1 - P.a - P.r))
                (by linarith : _ ^ 2 + _ ^ 2 = P.r ^ 2) with
              ⟨s, hs, hcos, hsin⟩
            apply hit (.concaveArc2 v₀ d₀) ⟨hv₀, hE₀⟩ s hs
            conv_rhs => rw [← localXY_spec v₀ d₀ z]
            simp only [tagToPiece, mkConcaveArc2Piece]
            congr 1; congr 1 <;> linarith
          · -- `x = 1 - a`, `y = -(w + r)` -> `s = 0` of `upperSide (gridStep v₀ d₀) (d₀ + 2)`!
            have hx_eq : localX v₀ d₀ z = 1 - P.a := le_antisymm hx_le_1a (not_lt.mp hx_end)
            have hy_eq : localY v₀ d₀ z = -(P.w + P.r) := by
              rw [hx_eq] at hq_eq; nlinarith
            apply hit (.upperSide (gridStep v₀ d₀) (d₀ + 2)) ⟨hu₀, hE₀_opp⟩ 0 ⟨le_rfl, P.hseg_half_pos⟩
            conv_rhs => rw [← localXY_spec v₀ d₀ z, hx_eq, hy_eq]
            simp only [tagToPiece, mkLinePiece, zero_mul, add_zero]
            rw [cellOrigin_gridStep, add_assoc, rot2_add2, ← rot2_add]
            congr 2; ring
    by_cases hy0 : localY v d z ≤ 0
    · exact hreduce v d hvS hE hzv hy0
    · have huS : gridStep v d ∈ S := (hT.edge_mem hE).2
      have hEopp : E (gridStep v d) (d + 2) = true := by rw [hT.edge_symm, hE]
      have hrelY : localY (gridStep v d) (d + 2) z = -localY v d z := by
        fin_cases d <;> simp [localY, gridStep]
      rw [← bridgeOpen_symm P v d] at hzv
      exact hreduce (gridStep v d) (d + 2) huS hEopp hzv (by rw [hrelY]; linarith)

theorem frontier_unitV_eq (P : RoundedParams)
    {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool} (hT : IsGridTree S E) :
    frontier (unitV P S E) =
      ⋃ (t : PieceTag) (_ : IsActiveTag S E t),
        (tagToPiece P t).pos '' Set.Ico 0 (tagToPiece P t).len := by
  apply Set.Subset.antisymm (frontier_subset_active_tags P hT)
  intro z hz
  simp only [Set.mem_iUnion, Set.mem_image] at hz
  rcases hz with ⟨t, hact, s, hs, rfl⟩
  exact active_tag_subset_frontier P hT t hact hs

/-! ### Part 3: Scaling, Volume Bound, and Full Proof of `SmoothJordanApproxProp` -/

/-- Volume of `Set.pi Set.univ (fun i => Icc (c i - L) (c i + L))` in `Euc 2` is `(2 L)²`. -/
private lemma volume_closed_square (c : Euc 2) {L : ℝ} (hL : 0 ≤ L) :
    volume { z : Euc 2 | |z 0 - c 0| ≤ L ∧ |z 1 - c 1| ≤ L } = ENNReal.ofReal ((2 * L) ^ 2) := by
  have heq : { z : Euc 2 | |z 0 - c 0| ≤ L ∧ |z 1 - c 1| ≤ L } =
      Set.pi Set.univ (fun i : Fin 2 => Set.Icc (c i - L) (c i + L)) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
    constructor
    · rintro ⟨h0, h1⟩ i; fin_cases i
      · change c 0 - L ≤ z 0 ∧ z 0 ≤ c 0 + L; exact ⟨by linarith, by linarith⟩
      · change c 1 - L ≤ z 1 ∧ z 1 ≤ c 1 + L; exact ⟨by linarith, by linarith⟩
    · intro h
      have h0 := h 0; have h1 := h 1
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [heq]
  change (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))) _ = _
  rw [Measure.pi_pi, Fin.prod_univ_two]
  simp only [Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

private lemma volume_open_square (c : Euc 2) {L : ℝ} (hL : 0 ≤ L) :
    volume { z : Euc 2 | |z 0 - c 0| < L ∧ |z 1 - c 1| < L } = ENNReal.ofReal ((2 * L) ^ 2) := by
  have heq : { z : Euc 2 | |z 0 - c 0| < L ∧ |z 1 - c 1| < L } =
      Set.pi Set.univ (fun i : Fin 2 => Set.Ioo (c i - L) (c i + L)) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioo, abs_lt]
    constructor
    · rintro ⟨h0, h1⟩ i; fin_cases i
      · change c 0 - L < z 0 ∧ z 0 < c 0 + L; exact ⟨by linarith, by linarith⟩
      · change c 1 - L < z 1 ∧ z 1 < c 1 + L; exact ⟨by linarith, by linarith⟩
    · intro h
      have h0 := h 0; have h1 := h 1
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [heq]
  change (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))) _ = _
  rw [Measure.pi_pi, Fin.prod_univ_two]
  simp only [Real.volume_Ioo]
  rw [← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

/-- Smooth `C^1` Jordan domain approximation of a bounded connected open planar set (Steps 1--2
of Proposition 8.1: spanning-tree square-and-bridge polygon + smooth corner rounding). -/
def SmoothJordanApproxProp : Prop :=
  ∀ (Ω : Set (Euc 2)) (x₀ : Euc 2) (ε : ℝ),
    IsOpen Ω → Bornology.IsBounded Ω → IsConnected Ω → x₀ ∈ Ω → 0 < ε →
    ∃ (V : Set (Euc 2)) (γ : ℝ → Euc 2) (η₀ : ℝ),
      IsOpen V ∧ Bornology.IsBounded V ∧ x₀ ∈ V ∧ closure V ⊆ Ω ∧
      volume (Ω \ V) < ENNReal.ofReal (ε / 2) ∧
      ContDiff ℝ 1 γ ∧
      (∀ t, γ (t + 2 * Real.pi) = γ t) ∧
      (∀ t, deriv γ t ≠ 0) ∧
      Function.Injective (fun t : Set.Ico (0 : ℝ) (2 * Real.pi) => γ t) ∧
      frontier V = Set.range γ ∧
      0 < η₀ ∧
      (∀ z, (∃ t, dist z (γ t) ≤ η₀) → z ∈ Ω ∧ z ≠ x₀) ∧
      volume {z | ∃ t, dist z (γ t) ≤ η₀} < ENNReal.ofReal (ε / 2)

/-- **Main Theorem (Steps 1--2 of Proposition 8.1):** Every bounded connected open planar set `Ω`
with `x₀ ∈ Ω` and `ε > 0` admits a `C¹` regular Jordan domain approximation `(V, γ, η₀)` inside
`Ω` satisfying all requirements of `SmoothJordanApproxProp`. -/
theorem smooth_jordan_approx_proved : SmoothJordanApproxProp := by
  intro Ω x₀ ε hΩ_open hΩ_bdd hΩ_conn hx₀ hε
  -- Step 1: Extract triadic grid scale `h > 0` and spanning tree `IsGridTree S E`.
  rcases exists_gridTree_approx Ω x₀ ε hΩ_open hΩ_bdd hΩ_conn hx₀ hε with
    ⟨h, S, E, hh_pos, hT, hS_sub, hS_vol⟩
  have hS_card_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(0, 0), hT.root_mem⟩)
  -- Step 2: Choose shrink parameter `δ` small enough that cell-shrinking loses `< ε / 6`.
  let δ : ℝ := min (1 / 20) (ε / (60 * (S.card : ℝ) * h ^ 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 20 := min_le_left _ _
  have hδ_vol : δ ≤ ε / (60 * (S.card : ℝ) * h ^ 2) := min_le_right _ _
  let P : RoundedParams :=
    { a := 1 / 2 - δ
      w := 1 / 8
      r := δ / 4
      hr_pos := by linarith
      hw_pos := by norm_num
      hwr_lt_ar := by linarith
      har_lt_half := by linarith }
  -- Step 3: Build the unit-grid domain `V₀ = unitV P S E` and its boundary curve `γ₀`.
  let V₀ : Set (Euc 2) := unitV P S E
  rcases exists_unit_boundary_curve P hT with ⟨γ₀, hγ₀_c1, hγ₀_per, hγ₀_reg, hγ₀_inj, hγ₀_range⟩
  have hfr₀ : frontier V₀ = Set.range γ₀ := by
    rw [hγ₀_range]; exact frontier_unitV_eq P hT
  -- Step 4: Scale by `h` and translate by `x₀` via the affine homeomorphism `Φ z = x₀ + h • z`.
  let Φ : Euc 2 ≃ₜ Euc 2 :=
    (Homeomorph.smulOfNeZero h hh_pos.ne').trans (Homeomorph.addLeft x₀)
  have hΦ_apply : ∀ z : Euc 2, Φ z = x₀ + h • z := fun _ => rfl
  let V : Set (Euc 2) := Φ '' V₀
  let γ : ℝ → Euc 2 := fun t => Φ (γ₀ t)
  have hV_open : IsOpen V := Φ.isOpenMap V₀ (isOpen_unitV P S E)
  have hΦ_cell : ∀ v : ℤ × ℤ, Φ '' unitCell v = gridCell h x₀ v := by
    intro v
    ext y
    constructor
    · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
      rw [mem_gridCell_iff hh_pos]
      simp only [hΦ_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h0 : x₀ 0 + h * z 0 - (x₀ 0 + h * (v.1 : ℝ)) = h * (z 0 - (v.1 : ℝ)) := by ring
      have h1 : x₀ 1 + h * z 1 - (x₀ 1 + h * (v.2 : ℝ)) = h * (z 1 - (v.2 : ℝ)) := by ring
      rw [h0, h1, abs_mul, abs_mul, abs_of_pos hh_pos]
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hy
      rw [mem_gridCell_iff hh_pos] at hy
      refine ⟨h⁻¹ • (y - x₀), ⟨?_, ?_⟩, ?_⟩
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have h0 : h⁻¹ * (y 0 - x₀ 0) - (v.1 : ℝ) = h⁻¹ * (y 0 - (x₀ 0 + h * (v.1 : ℝ))) := by
          field_simp [hh_pos.ne']; ring
        rw [h0, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
        have := mul_le_mul_of_nonneg_left hy.1 (inv_pos.mpr hh_pos).le
        field_simp [hh_pos.ne'] at this ⊢; linarith
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have h1 : h⁻¹ * (y 1 - x₀ 1) - (v.2 : ℝ) = h⁻¹ * (y 1 - (x₀ 1 + h * (v.2 : ℝ))) := by
          field_simp [hh_pos.ne']; ring
        rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
        have := mul_le_mul_of_nonneg_left hy.2 (inv_pos.mpr hh_pos).le
        field_simp [hh_pos.ne'] at this ⊢; linarith
      · simp [hΦ_apply, smul_smul, mul_inv_cancel₀ hh_pos.ne']
  have hcl_V : closure V ⊆ Ω := by
    rw [show closure V = Φ '' closure V₀ from (Φ.image_closure V₀).symm]
    rintro y ⟨z, hz, rfl⟩
    have hz_cells := closure_unitV_subset_cells P hT hz
    simp only [Set.mem_iUnion] at hz_cells
    rcases hz_cells with ⟨v, hvS, hzv⟩
    exact hS_sub v hvS (hΦ_cell v ▸ ⟨z, hzv, rfl⟩)
  have hV_bdd : Bornology.IsBounded V :=
    hΩ_bdd.subset (Set.Subset.trans subset_closure hcl_V)
  have hx₀_V : x₀ ∈ V := by
    refine ⟨0, Or.inl (Set.mem_biUnion hT.root_mem ?_), by simp [hΦ_apply]⟩
    apply inner_box_subset_coreOpen P (0, 0) <;> simp [P.har_pos]
  have hfr_V : frontier V = Set.range γ := by
    have h1 : frontier V = Φ '' frontier V₀ := by
      rw [frontier, frontier, show closure V = Φ '' closure V₀ from (Φ.image_closure V₀).symm,
          hV_open.interior_eq, (isOpen_unitV P S E).interior_eq]
      exact (Set.image_sdiff Φ.injective _ _).symm
    rw [h1, hfr₀, ← Set.range_comp]
    rfl
  -- Step 5: Verify `γ` properties (`ContDiff ℝ 1`, periodic, regular, injective on `[0, 2π)`).
  have hγ_c1 : ContDiff ℝ 1 γ := by
    change ContDiff ℝ 1 (fun t => x₀ + h • γ₀ t)
    exact contDiff_const.add (hγ₀_c1.const_smul h)
  have hγ_per : ∀ t, γ (t + 2 * Real.pi) = γ t := fun t => by
    simp only [γ, hγ₀_per]
  have hγ_reg : ∀ t, deriv γ t ≠ 0 := by
    intro t
    have hd0 : HasDerivAt γ₀ (deriv γ₀ t) t :=
      ((contDiff_one_iff_deriv.mp hγ₀_c1).1 t).hasDerivAt
    have hd : HasDerivAt γ (h • deriv γ₀ t) t := by
      simpa [γ, hΦ_apply] using (hd0.const_smul h).const_add x₀
    rw [hd.deriv]
    exact smul_ne_zero hh_pos.ne' (hγ₀_reg t)
  have hγ_inj : Function.Injective (fun t : Set.Ico (0 : ℝ) (2 * Real.pi) => γ t) := by
    intro t₁ t₂ hEq
    exact hγ₀_inj (Φ.injective hEq)
  -- Step 6: Volume bound `volume (Ω \ V) < ENNReal.ofReal (ε / 2)`.
  have hcell_loss : ∀ v ∈ S, volume (gridCell h x₀ v \ V) ≤ ENNReal.ofReal (5 * δ * h ^ 2) := by
    intro v hvS
    let innerBox : Set (Euc 2) :=
      { z : Euc 2 | |z 0 - gridCenter h x₀ v 0| < (P.a - P.r) * h ∧
                    |z 1 - gridCenter h x₀ v 1| < (P.a - P.r) * h }
    have hinner_sub_V : innerBox ⊆ V := by
      intro y hy
      refine ⟨h⁻¹ • (y - x₀), Or.inl (Set.mem_biUnion hvS ?_), by
        simp [hΦ_apply, smul_smul, mul_inv_cancel₀ hh_pos.ne']⟩
      apply inner_box_subset_coreOpen P v
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have h0 : h⁻¹ * (y 0 - x₀ 0) - (v.1 : ℝ) = h⁻¹ * (y 0 - gridCenter h x₀ v 0) := by
          simp [gridCenter]; field_simp [hh_pos.ne']; ring
        rw [h0, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
        have := mul_lt_mul_of_pos_left hy.1 (inv_pos.mpr hh_pos)
        field_simp [hh_pos.ne'] at this ⊢; linarith
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have h1 : h⁻¹ * (y 1 - x₀ 1) - (v.2 : ℝ) = h⁻¹ * (y 1 - gridCenter h x₀ v 1) := by
          simp [gridCenter]; field_simp [hh_pos.ne']; ring
        rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
        have := mul_lt_mul_of_pos_left hy.2 (inv_pos.mpr hh_pos)
        field_simp [hh_pos.ne'] at this ⊢; linarith
    have hinner_sub_cell : innerBox ⊆ gridCell h x₀ v := by
      intro y hy
      rw [mem_gridCell_iff hh_pos]
      have hle : (P.a - P.r) * h ≤ h / 2 := by nlinarith [P.ha_lt_half, P.hr_pos]
      exact ⟨le_trans hy.1.le hle, le_trans hy.2.le hle⟩
    have hinner_meas : MeasurableSet innerBox := by
      have h0 : Continuous (fun z : Euc 2 => |z 0 - gridCenter h x₀ v 0|) :=
        ((continuous_apply 0).sub continuous_const).abs
      have h1 : Continuous (fun z : Euc 2 => |z 1 - gridCenter h x₀ v 1|) :=
        ((continuous_apply 1).sub continuous_const).abs
      exact ((isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)).measurableSet
    have hcell_eq : gridCell h x₀ v =
        { z : Euc 2 | |z 0 - gridCenter h x₀ v 0| ≤ h / 2 ∧ |z 1 - gridCenter h x₀ v 1| ≤ h / 2 } := by
      ext y; rw [mem_gridCell_iff hh_pos]; rfl
    have hvol_cell : volume (gridCell h x₀ v) = ENNReal.ofReal (h ^ 2) := by
      rw [hcell_eq, volume_closed_square _ (by positivity)]
      congr 1; ring
    have hvol_inner : volume innerBox = ENNReal.ofReal ((2 * (P.a - P.r) * h) ^ 2) := by
      simpa [innerBox, mul_assoc] using volume_open_square (gridCenter h x₀ v) (mul_nonneg P.har_pos.le hh_pos.le)
    have hinner_fin : volume innerBox ≠ ⊤ := by rw [hvol_inner]; exact ENNReal.ofReal_ne_top
    calc volume (gridCell h x₀ v \ V)
        ≤ volume (gridCell h x₀ v \ innerBox) := measure_mono (Set.sdiff_subset_sdiff_right hinner_sub_V)
      _ = volume (gridCell h x₀ v) - volume innerBox := measure_sdiff hinner_sub_cell hinner_meas.nullMeasurableSet hinner_fin
      _ = ENNReal.ofReal (h ^ 2) - ENNReal.ofReal ((2 * (P.a - P.r) * h) ^ 2) := by rw [hvol_cell, hvol_inner]
      _ = ENNReal.ofReal (h ^ 2 - (2 * (P.a - P.r) * h) ^ 2) := (ENNReal.ofReal_sub _ (by positivity)).symm
      _ ≤ ENNReal.ofReal (5 * δ * h ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have har_eq : 2 * (P.a - P.r) = 1 - (5 / 2) * δ := by dsimp only [P]; ring
          rw [show 2 * (P.a - P.r) * h = (1 - (5 / 2) * δ) * h by rw [har_eq]]
          nlinarith [sq_nonneg δ, sq_nonneg h]
  have hcells_diff_V : volume ((⋃ v ∈ S, gridCell h x₀ v) \ V) < ENNReal.ofReal (ε / 6) := by
    have hsub : (⋃ v ∈ S, gridCell h x₀ v) \ V ⊆ ⋃ v ∈ S, (gridCell h x₀ v \ V) := by
      intro y ⟨hyU, hyV⟩
      simp only [Set.mem_iUnion] at hyU ⊢
      rcases hyU with ⟨v, hvS, hyv⟩
      exact ⟨v, hvS, hyv, hyV⟩
    calc volume ((⋃ v ∈ S, gridCell h x₀ v) \ V)
        ≤ volume (⋃ v ∈ S, (gridCell h x₀ v \ V)) := measure_mono hsub
      _ ≤ ∑ v ∈ S, volume (gridCell h x₀ v \ V) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ S, ENNReal.ofReal (5 * δ * h ^ 2) := Finset.sum_le_sum fun v hv => hcell_loss v hv
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (5 * δ * h ^ 2) := by simp
      _ = ENNReal.ofReal ((S.card : ℝ) * (5 * δ * h ^ 2)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ < ENNReal.ofReal (ε / 6) := by
          apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          have h1 : (S.card : ℝ) * (5 * δ * h ^ 2) ≤
              (S.card : ℝ) * (5 * (ε / (60 * (S.card : ℝ) * h ^ 2)) * h ^ 2) := by
            have hnn : 0 ≤ (S.card : ℝ) * 5 * h ^ 2 := by positivity
            nlinarith
          have h2 : (S.card : ℝ) * (5 * (ε / (60 * (S.card : ℝ) * h ^ 2)) * h ^ 2) = ε / 12 := by
            field_simp [hS_card_pos.ne', hh_pos.ne']; ring
          linarith
  have hV_vol : volume (Ω \ V) < ENNReal.ofReal (ε / 2) := by
    have hsplit : Ω \ V ⊆ (Ω \ ⋃ v ∈ S, gridCell h x₀ v) ∪ ((⋃ v ∈ S, gridCell h x₀ v) \ V) := by
      intro y ⟨hyΩ, hyV⟩
      by_cases hyU : y ∈ ⋃ v ∈ S, gridCell h x₀ v
      · exact Or.inr ⟨hyU, hyV⟩
      · exact Or.inl ⟨hyΩ, hyU⟩
    calc volume (Ω \ V)
        ≤ volume ((Ω \ ⋃ v ∈ S, gridCell h x₀ v) ∪ ((⋃ v ∈ S, gridCell h x₀ v) \ V)) := measure_mono hsplit
      _ ≤ volume (Ω \ ⋃ v ∈ S, gridCell h x₀ v) + volume ((⋃ v ∈ S, gridCell h x₀ v) \ V) :=
          measure_union_le _ _
      _ < ENNReal.ofReal (ε / 6) + ENNReal.ofReal (ε / 6) := ENNReal.add_lt_add hS_vol hcells_diff_V
      _ = ENNReal.ofReal (ε / 3) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal (by linarith)
  -- Step 7: Construct the collar radius `η₀ > 0` via `exists_collar_of_c1_periodic`!
  have hγ_sub_Ω : Set.range γ ⊆ Ω := by
    rw [← hfr_V]
    exact Set.Subset.trans frontier_subset_closure hcl_V
  have hx₀_not_range : x₀ ∉ Set.range γ := by
    rw [← hfr_V, frontier, hV_open.interior_eq]
    intro h; exact h.2 hx₀_V
  rcases exists_collar_of_c1_periodic Ω x₀ γ ε hΩ_open hε hγ_c1 hγ_per hγ_sub_Ω hx₀_not_range with
    ⟨η₀, hη₀_pos, hN_sub, hN_vol⟩
  exact ⟨V, γ, η₀, hV_open, hV_bdd, hx₀_V, hcl_V, hV_vol,
    hγ_c1, hγ_per, hγ_reg, hγ_inj, hfr_V, hη₀_pos, hN_sub, hN_vol⟩

end HaloDisproof
