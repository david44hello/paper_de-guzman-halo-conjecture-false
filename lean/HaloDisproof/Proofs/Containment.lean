/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import HaloDisproof.Defs.Construction
public import HaloDisproof.Defs.Analysis
public import HaloDisproof.Proofs.Lifting

/-! # Proof of Lemma 4.3 (Containment off the Removed Strips)

Pure Mathlib proof that every point `z ∈ T(Ω_m)` in normalized block coordinates lying outside
the removed `6 δ ρ_k`-strips passes the relaxed test along the branch of `T'` containing `T`. -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open Set Finset
open scoped Classical

/-! ### Basic band and grid helpers -/

lemma conjExp_gt_one {p : ℝ} (hp : 1 < p) : 1 < conjExp p := by
  unfold conjExp
  rw [one_lt_div (by linarith)]
  linarith

lemma bandExp_mono {p : ℝ} (hp : 1 < p) {a b : ℕ} (h : a ≤ b) :
    bandExp p a ≤ bandExp p b := by
  unfold bandExp
  have hq : 0 ≤ conjExp p := le_trans zero_le_one (conjExp_gt_one hp).le
  have hmul : (a : ℝ) * conjExp p ≤ (b : ℝ) * conjExp p :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) hq
  have hceil : ⌈(a : ℝ) * conjExp p⌉ ≤ ⌈(b : ℝ) * conjExp p⌉ := Int.ceil_le_ceil hmul
  omega

lemma bandExp_strictMono {p : ℝ} (hp : 1 < p) {a b : ℕ} (h : a < b) :
    bandExp p a < bandExp p b := by
  unfold bandExp
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hab : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h
  have h1 : (a : ℝ) * conjExp p + 1 < (b : ℝ) * conjExp p := by nlinarith
  have h2 : (⌈(a : ℝ) * conjExp p⌉ : ℝ) < (a : ℝ) * conjExp p + 1 := Int.ceil_lt_add_one _
  have h3 : (b : ℝ) * conjExp p ≤ (⌈(b : ℝ) * conjExp p⌉ : ℝ) := Int.le_ceil _
  have hlt : ⌈(a : ℝ) * conjExp p⌉ < ⌈(b : ℝ) * conjExp p⌉ := by exact_mod_cast (lt_of_lt_of_le (lt_trans h2 h1) h3)
  have h0 : 0 ≤ ⌈(a : ℝ) * conjExp p⌉ := by
    have : (0 : ℝ) ≤ (a : ℝ) * conjExp p := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    exact Int.ceil_nonneg this
  omega

lemma bandInterval_disjoint {p : ℝ} (hp : 1 < p) (m : ℕ) {a b : ℕ}
    (ha : a ≤ m) (hb : b ≤ m) (hne : a ≠ b) :
    Disjoint (bandInterval p m a) (bandInterval p m b) := by
  have hanti : ∀ {i j : ℕ}, i < j → bandPt p j < bandPt p i := by
    intro i j hij
    unfold bandPt
    have hlt := bandExp_strictMono hp hij
    exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hle : ∀ {i j : ℕ}, i ≤ j → bandPt p j ≤ bandPt p i := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hanti hlt).le
  wlog hlt : a < b generalizing a b
  · exact (this hb ha hne.symm (by omega)).symm
  rw [Set.disjoint_left]
  intro x hxa hxb
  unfold bandInterval at hxa hxb
  have ha_lt : a < m := by omega
  simp only [ha_lt, ↓reduceIte, Set.mem_Ioo] at hxa
  by_cases hbm : b < m
  · simp only [hbm, ↓reduceIte, Set.mem_Ioo] at hxb
    have := hle (show a + 1 ≤ b by omega)
    linarith
  · simp only [hbm, ↓reduceIte, Set.mem_Ioo] at hxb
    have := hle (show a + 1 ≤ m by omega)
    linarith

lemma meshRho_antitone (p : ℝ) (m P0 : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    meshRho p m P0 k₂ ≤ meshRho p m P0 k₁ := by
  unfold meshRho
  have hexp := rhoExp_mono p m P0 h
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

lemma meshRho_divides (p : ℝ) (m P0 : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (r : ℤ) :
    ∃ r' : ℤ, (r : ℝ) * meshRho p m P0 k₁ = (r' : ℝ) * meshRho p m P0 k₂ := by
  set diff := rhoExp p m P0 k₂ - rhoExp p m P0 k₁
  refine ⟨r * (2 ^ diff : ℕ), ?_⟩
  unfold meshRho
  have hadd : rhoExp p m P0 k₁ + diff = rhoExp p m P0 k₂ :=
    Nat.add_sub_of_le (rhoExp_mono p m P0 h)
  push_cast
  rw [mul_assoc, ← zpow_natCast (2 : ℝ) diff, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2; omega

/-- If `0 < densityF ... r x`, then `x` lies in some band `a ≤ m` and `bitAt ... ⟨k - 1, _⟩ x = true`
for every `k` with `a < k ≤ r` (`r ≤ m`). -/
lemma densityF_pos_spec {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m P0 : ℕ}
    {ω : StageSampleSpace d p m P0} :
    ∀ {r : ℕ} (hrm : r ≤ m) {x : Euc d}, 0 < densityF d p m P0 ω r x →
      ∃ (a : ℕ), a ≤ m ∧ x ∈ bandSet d p m a ∧
        ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkr : k ≤ r), a < k →
          bitAt d p m P0 ω ⟨k - 1, by omega⟩ x = true
  | 0, _, x, hpos => by
      unfold densityF profileW at hpos
      by_cases hex : ∃ a ≤ m, x ∈ bandSet d p m a
      · refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk1 hkr _ => by omega⟩
      · simp only [hex, ↓reduceDIte, lt_self_iff_false] at hpos
  | r + 1, hr, x, hpos => by
      have hrm : r < m := by omega
      unfold densityF at hpos
      simp only [hrm, ↓reduceDIte] at hpos
      by_cases hex : ∃ a ≤ m, x ∈ bandSet d p m a
      · simp only [hex, ↓reduceDIte] at hpos
        set a := Nat.find hex
        have ha_spec : a ≤ m ∧ x ∈ bandSet d p m a := Nat.find_spec hex
        by_cases hskip : r + 1 ≤ a
        · simp only [hskip, ↓reduceIte] at hpos
          obtain ⟨a', ha'm, ha'x, hbits⟩ := densityF_pos_spec hp (by omega : r ≤ m) hpos
          have ha_eq : a' = a := by
            by_contra hne
            exact Set.disjoint_left.mp (bandInterval_disjoint hp m ha'm ha_spec.1 hne) ha'x.2 ha_spec.2.2
          subst ha_eq
          refine ⟨a, ha'm, ha'x, fun k hk1 hkr hak => ?_⟩
          have hkr' : k ≤ r := by omega
          exact hbits k hk1 hkr' hak
        · simp only [hskip, ↓reduceIte] at hpos
          by_cases hbit : bitAt d p m P0 ω ⟨r, hrm⟩ x = true
          · simp only [hbit, ↓reduceIte] at hpos
            have hprev : 0 < densityF d p m P0 ω r x := by linarith
            obtain ⟨a', ha'm, ha'x, hbits⟩ := densityF_pos_spec hp (by omega : r ≤ m) hprev
            have ha_eq : a' = a := by
              by_contra hne
              exact Set.disjoint_left.mp (bandInterval_disjoint hp m ha'm ha_spec.1 hne) ha'x.2 ha_spec.2.2
            subst ha_eq
            refine ⟨a, ha'm, ha'x, fun k hk1 hkr hak => ?_⟩
            rcases eq_or_lt_of_le hkr with rfl | hlt
            · exact hbit
            · exact hbits k hk1 (by omega) hak
          · have hbf : bitAt d p m P0 ω ⟨r, hrm⟩ x = false := Bool.eq_false_iff.mpr hbit
            simp [hbf] at hpos
      · simp only [hex, ↓reduceDIte, lt_self_iff_false] at hpos

/-- Displacement bound `(11)` (`eq:rep-disp`): in a normalized block (`D = 1, j = 0`),
for `w ∈ unitCube d`, `|w j - (T_v k)⁻¹(T w) j| ≤ 4 δ ρ_k`. -/
lemma rep_displacement_le {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (hdelta : 0 < delta)
    (B : Block d) (hBD : B.D_exp = 0) (hBj : ∀ i, B.j i = 0)
    (T : IndexedCopy d) (hTB : InBlock T B) (k : ℕ)
    (w : Euc d) (hw : w ∈ unitCube d) (j : Fin d) :
    let Tv := paramCellRep p m P0 delta B k (paramCellIdx p m P0 delta B k T)
    |w j - Tv.inv (T.T.apply w) j| ≤ 4 * delta * meshRho p m P0 k := by
  intro Tv
  have hBD1 : B.D = 1 := by unfold Block.D; rw [hBD]; norm_num
  have hL1 : 1 ≤ T.T.L := by have := hTB.2.1; linarith
  have hL2 : T.T.L < 2 := by have := hTB.2.2.1; linarith
  have hb0 : 0 ≤ T.T.b j := by have := (hTB.2.2.2 j).1; rw [hBD1, hBj j] at this; simp at this; linarith
  have hb1 : T.T.b j < 1 := by have := (hTB.2.2.2 j).2; rw [hBD1, hBj j] at this; simp at this; linarith
  set step := delta * meshRho p m P0 k
  have hstep_pos : 0 < step := mul_pos hdelta (meshRho_pos p m P0 k)
  have hTvb : Tv.b j = (⌊T.T.b j / step⌋ : ℝ) * step := by
    dsimp only [Tv, paramCellRep, paramCellIdx]
    rw [hBD1, hBj j]; simp [step]
  have hTvL : Tv.L = 1 + (⌊(T.T.L - 1) / step⌋ : ℝ) * step := by
    dsimp only [Tv, paramCellRep, paramCellIdx]
    rw [hBD1]; simp only [div_one, one_mul]
    have hfl_nn : (0 : ℝ) ≤ (⌊(T.T.L - 1) / step⌋ : ℝ) * step := by
      have h1 : (0 : ℝ) ≤ (T.T.L - 1) / step := div_nonneg (by linarith) hstep_pos.le
      have h2 : (0 : ℤ) ≤ ⌊(T.T.L - 1) / step⌋ := Int.floor_nonneg.mpr h1
      exact mul_nonneg (by exact_mod_cast h2) hstep_pos.le
    rw [max_eq_right hfl_nn]
  have hb_diff : 0 ≤ T.T.b j - Tv.b j ∧ T.T.b j - Tv.b j ≤ step := by
    rw [hTvb]
    have h1 := (le_div_iff₀ hstep_pos).mp (Int.floor_le (T.T.b j / step))
    have h2 := (div_lt_iff₀ hstep_pos).mp (Int.lt_floor_add_one (T.T.b j / step))
    constructor <;> linarith
  have hL_diff : 0 ≤ T.T.L - Tv.L ∧ T.T.L - Tv.L ≤ step := by
    rw [hTvL]
    have h1 := (le_div_iff₀ hstep_pos).mp (Int.floor_le ((T.T.L - 1) / step))
    have h2 := (div_lt_iff₀ hstep_pos).mp (Int.lt_floor_add_one ((T.T.L - 1) / step))
    constructor <;> linarith
  have hTvL_ge1 : 1 ≤ Tv.L := by
    rw [hTvL]
    have h1 : (0 : ℝ) ≤ (T.T.L - 1) / step := div_nonneg (by linarith) hstep_pos.le
    have h2 : (0 : ℤ) ≤ ⌊(T.T.L - 1) / step⌋ := Int.floor_nonneg.mpr h1
    have h3 : (0 : ℝ) ≤ (⌊(T.T.L - 1) / step⌋ : ℝ) * step :=
      mul_nonneg (by exact_mod_cast h2) hstep_pos.le
    linarith
  have hw0 : 0 < w j := (hw j (Set.mem_univ j)).1
  have hw1 : w j < 1 := (hw j (Set.mem_univ j)).2
  have hTvb_nn : 0 ≤ Tv.b j := by
    rw [hTvb]
    have h2 : (0 : ℤ) ≤ ⌊T.T.b j / step⌋ := Int.floor_nonneg.mpr (div_nonneg hb0 hstep_pos.le)
    exact mul_nonneg (by exact_mod_cast h2) hstep_pos.le
  set zj := T.T.apply w j
  have hzj_eq : zj = T.T.b j + T.T.L * w j := rfl
  have hzj_sub : 0 ≤ zj - Tv.b j ∧ zj - Tv.b j ≤ 3 := by
    constructor
    · nlinarith
    · nlinarith
  have hident : w j - Tv.inv (T.T.apply w) j =
      (Tv.b j - T.T.b j) / T.T.L + ((Tv.L - T.T.L) / (T.T.L * Tv.L)) * (zj - Tv.b j) := by
    unfold Homothety.inv
    have hTL : T.T.L ≠ 0 := by linarith
    have hTvL0 : Tv.L ≠ 0 := by linarith
    change w j - (zj - Tv.b j) / Tv.L = _
    rw [hzj_eq]
    field_simp [hTL, hTvL0]
    ring
  rw [hident]
  have h1 : |(Tv.b j - T.T.b j) / T.T.L| ≤ step := by
    rw [abs_div, abs_of_pos (by linarith : 0 < T.T.L), div_le_iff₀ (by linarith : 0 < T.T.L)]
    rw [abs_le]; constructor <;> nlinarith
  have h2 : |((Tv.L - T.T.L) / (T.T.L * Tv.L)) * (zj - Tv.b j)| ≤ 3 * step := by
    rw [abs_mul, abs_div, abs_of_pos (by nlinarith : 0 < T.T.L * Tv.L), abs_of_nonneg hzj_sub.1]
    have hfrac : |Tv.L - T.T.L| / (T.T.L * Tv.L) ≤ step := by
      have hprod_ge1 : 1 ≤ T.T.L * Tv.L := by nlinarith
      rw [div_le_iff₀ (by linarith : 0 < T.T.L * Tv.L), abs_le]
      constructor <;> nlinarith
    nlinarith
  calc |(Tv.b j - T.T.b j) / T.T.L + ((Tv.L - T.T.L) / (T.T.L * Tv.L)) * (zj - Tv.b j)|
      ≤ |(Tv.b j - T.T.b j) / T.T.L| + |((Tv.L - T.T.L) / (T.T.L * Tv.L)) * (zj - Tv.b j)| :=
        abs_add_le _ _
    _ ≤ step + 3 * step := add_le_add h1 h2
    _ = 4 * delta * meshRho p m P0 k := by dsimp only [step]; ring

/-- If `u ∈ (0, 1)`, `|u - v| ≤ 6 δ ρ_k`, and `v` is strictly more than `6 δ ρ_k` away from
every integer multiple of `ρ_k`, then `v ∈ (0, 1)` and `⌊u · 2^e⌋ = ⌊v · 2^e⌋` for every
`e ≤ rhoExp p m P0 k`. -/
private lemma same_gridCoord_of_off_strips (p : ℝ) (m P0 k : ℕ) (delta : ℝ)
    {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hdist : |u - v| ≤ 6 * delta * meshRho p m P0 k)
    (hstrip : ∀ r : ℤ, 6 * delta * meshRho p m P0 k < |v - (r : ℝ) * meshRho p m P0 k|) :
    (0 < v ∧ v < 1) ∧
    ∀ k' ≤ k, gridCoord (rhoExp p m P0 k') v = gridCoord (rhoExp p m P0 k') u := by
  set ρ := meshRho p m P0 k
  have hρ_pos : 0 < ρ := meshRho_pos p m P0 k
  -- No integer multiple of ρ lies between u and v (inclusive)
  have hno_cross : ∀ r : ℤ, (u < (r : ℝ) * ρ ↔ v < (r : ℝ) * ρ) ∧ ((r : ℝ) * ρ < u ↔ (r : ℝ) * ρ < v) := by
    intro r
    have hvr := hstrip r
    have huv := abs_le.mp hdist
    have hneq : v ≠ (r : ℝ) * ρ := by
      intro heq; rw [heq, sub_self, abs_zero] at hvr
      have : 0 ≤ |u - v| := abs_nonneg _; linarith
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hvr' : 6 * delta * ρ < (r : ℝ) * ρ - v := by
        rw [abs_of_neg (by linarith)] at hvr; linarith
      have hu_lt : u < (r : ℝ) * ρ := by linarith
      exact ⟨⟨fun _ => hlt, fun _ => hu_lt⟩, ⟨fun h => absurd h (not_lt.mpr hu_lt.le), fun h => absurd h (not_lt.mpr hlt.le)⟩⟩
    · have hvr' : 6 * delta * ρ < v - (r : ℝ) * ρ := by
        rw [abs_of_pos (by linarith)] at hvr; linarith
      have hu_gt : (r : ℝ) * ρ < u := by linarith
      exact ⟨⟨fun h => absurd h (not_lt.mpr hu_gt.le), fun h => absurd h (not_lt.mpr hgt.le)⟩, ⟨fun _ => hgt, fun _ => hu_gt⟩⟩
  -- Deduce 0 < v < 1 using r = 0 and r = 2^{rhoExp k}
  have hv0 : 0 < v := by
    have h0 := (hno_cross 0).2.mp (by simpa using hu0)
    simpa using h0
  have hv1 : v < 1 := by
    set R : ℤ := ((2 ^ rhoExp p m P0 k : ℕ) : ℤ)
    have hR1 : (R : ℝ) * ρ = 1 := by
      dsimp only [R, ρ]; unfold meshRho
      push_cast; rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
    have h1 := (hno_cross R).1.mp (by rw [hR1]; exact hu1)
    rwa [hR1] at h1
  refine ⟨⟨hv0, hv1⟩, fun k' hk' => ?_⟩
  -- Same floor at depth k' ≤ k
  set e := rhoExp p m P0 k'
  have hfl_eq : ⌊v * (2 : ℝ) ^ e⌋ = ⌊u * (2 : ℝ) ^ e⌋ := by
    apply le_antisymm
    · rw [Int.le_floor]
      by_contra hlt; push Not at hlt
      have hfl_le : (⌊v * (2 : ℝ) ^ e⌋ : ℝ) ≤ v * (2 : ℝ) ^ e := Int.floor_le _
      have hr : ∃ r' : ℤ, (⌊v * (2 : ℝ) ^ e⌋ : ℝ) * meshRho p m P0 k' = (r' : ℝ) * ρ :=
        meshRho_divides p m P0 hk' ⌊v * (2 : ℝ) ^ e⌋
      rcases hr with ⟨r', hr'⟩
      have hρ'_eq : meshRho p m P0 k' = ((2 : ℝ) ^ e)⁻¹ := by
        unfold meshRho; rw [zpow_neg, zpow_natCast]
      have hu_lt : u < (r' : ℝ) * ρ := by
        rw [← hr', hρ'_eq, ← div_eq_mul_inv, lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ e)]
        exact hlt
      have hv_lt := (hno_cross r').1.mp hu_lt
      rw [← hr', hρ'_eq, ← div_eq_mul_inv, lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ e)] at hv_lt
      linarith
    · rw [Int.le_floor]
      by_contra hlt; push Not at hlt
      have hfl_le : (⌊u * (2 : ℝ) ^ e⌋ : ℝ) ≤ u * (2 : ℝ) ^ e := Int.floor_le _
      have hr : ∃ r' : ℤ, (⌊u * (2 : ℝ) ^ e⌋ : ℝ) * meshRho p m P0 k' = (r' : ℝ) * ρ :=
        meshRho_divides p m P0 hk' ⌊u * (2 : ℝ) ^ e⌋
      rcases hr with ⟨r', hr'⟩
      have hρ'_eq : meshRho p m P0 k' = ((2 : ℝ) ^ e)⁻¹ := by
        unfold meshRho; rw [zpow_neg, zpow_natCast]
      have hv_lt : v < (r' : ℝ) * ρ := by
        rw [← hr', hρ'_eq, ← div_eq_mul_inv, lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ e)]
        exact hlt
      have hu_lt := (hno_cross r').1.mpr hv_lt
      rw [← hr', hρ'_eq, ← div_eq_mul_inv, lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ e)] at hu_lt
      linarith
  unfold gridCoord
  rw [hfl_eq]

/-- If `u` and `v` have the same `gridCoord` at depths `k - 1` and `k` (`1 ≤ k ≤ m`),
then `bitAt` agrees on `u` and `v` at `⟨k - 1, _⟩`. -/
private lemma bitAt_eq_of_same_gridCoord {d : ℕ} [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {u v : Euc d}
    (h1 : ∀ j : Fin d, gridCoord (rhoExp p m P0 (k - 1)) (v j) = gridCoord (rhoExp p m P0 (k - 1)) (u j))
    (h2 : ∀ j : Fin d, gridCoord (rhoExp p m P0 k) (v j) = gridCoord (rhoExp p m P0 k) (u j)) :
    bitAt d p m P0 ω ⟨k - 1, by omega⟩ v = bitAt d p m P0 ω ⟨k - 1, by omega⟩ u := by
  have hk_eq : k - 1 + 1 = k := by omega
  have hpid : parentIdx d p m P0 (k - 1 + 1) v = parentIdx d p m P0 (k - 1 + 1) u := by
    rw [hk_eq]
    unfold parentIdx
    dsimp only
    by_cases hd1 : d = 1
    · simp only [hd1, ↓reduceDIte, h1 0]
    · simp only [hd1, ↓reduceDIte]
      by_cases h1d : 1 < d
      · simp only [h1d, ↓reduceDIte, h1 0, h1 ⟨1, h1d⟩]
      · simp only [h1d, ↓reduceDIte, h1 0]
  have hwp : localWordAndPos d p m P0 (k - 1 + 1) v = localWordAndPos d p m P0 (k - 1 + 1) u := by
    rw [hk_eq]
    unfold localWordAndPos
    dsimp only
    by_cases hd1 : d = 1
    · simp only [hd1, ↓reduceIte, h2 0]
    · simp only [hd1, ↓reduceIte]
      by_cases h1d : 1 < d
      · simp only [h1d, ↓reduceDIte, h2 0, h2 ⟨1, h1d⟩]
      · simp only [h1d, ↓reduceDIte, h2 0]
  unfold bitAt
  simp only [hpid, hwp]

/-- If two points `u, w' ∈ unitCube 2` share the same depth-`r` grid cube (`r ≤ m`) and `u` is
off depth-`r` grid lines with `0 < densityF ... r u`, then `0 < densityF ... r w'` and `w'`
lies in the exact same band as `u`. -/
private lemma densityF_eq_on_same_cube {p : ℝ} (hp : 1 < p) {m P0 : ℕ}
    (ω : StageSampleSpace 2 p m P0) {r : ℕ} (hrm : r ≤ m)
    {u w' : Euc 2} (hu : u ∈ unitCube 2) (hw' : w' ∈ unitCube 2)
    (hgc : ∀ k' ≤ r, ∀ j : Fin 2, gridCoord (rhoExp p m P0 k') (w' j) = gridCoord (rhoExp p m P0 k') (u j))
    (hoff_u : OffGridLines 2 p m P0 r u)
    (hoff_w' : OffGridLines 2 p m P0 r w') :
    densityF 2 p m P0 ω r w' = densityF 2 p m P0 ω r u := by
  -- First show u and w' belong to the exact same band a ≤ m (since ρ_0 = t_m divides every t_a!)
  have hsame_band : ∀ a ≤ m, w' ∈ bandSet 2 p m a ↔ u ∈ bandSet 2 p m a := by
    intro a ham
    have hpt_div : ∀ b ≤ m, ∃ q : ℕ, bandPt p b = (q : ℝ) * meshRho p m P0 0 := by
      intro b hbm
      refine ⟨2 ^ (bandExp p m - bandExp p b), ?_⟩
      unfold bandPt meshRho rhoExp
      simp only [↓reduceIte]
      have hle := bandExp_mono hp hbm
      push_cast; rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    have hside : ∀ b ≤ m, (bandPt p b < w' 0 ↔ bandPt p b < u 0) ∧ (w' 0 < bandPt p b ↔ u 0 < bandPt p b) := by
      intro b hbm
      obtain ⟨q, hq⟩ := hpt_div b hbm
      have hgc0 := hgc 0 (Nat.zero_le r) 0
      set e0 := rhoExp p m P0 0
      have hρ0 : meshRho p m P0 0 = ((2 : ℝ) ^ e0)⁻¹ := by unfold meshRho; rw [zpow_neg, zpow_natCast]
      have hq_eq : bandPt p b * (2 : ℝ) ^ e0 = (q : ℝ) := by
        rw [hq, hρ0, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      have hfl_u : gridCoord e0 (u 0) = Int.toNat ⌊u 0 * (2 : ℝ) ^ e0⌋ := by
        unfold gridCoord
        have hu1 : u 0 < 1 := (hu 0 (Set.mem_univ 0)).2
        have hlt : ⌊u 0 * (2 : ℝ) ^ e0⌋ < (2 ^ e0 : ℕ) := by
          rw [Int.floor_lt]; push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ e0 by positivity]
        have hnn : 0 ≤ ⌊u 0 * (2 : ℝ) ^ e0⌋ := Int.floor_nonneg.mpr (mul_nonneg (hu 0 (Set.mem_univ 0)).1.le (by positivity))
        omega
      have hfl_w' : gridCoord e0 (w' 0) = Int.toNat ⌊w' 0 * (2 : ℝ) ^ e0⌋ := by
        unfold gridCoord
        have hw1 : w' 0 < 1 := (hw' 0 (Set.mem_univ 0)).2
        have hlt : ⌊w' 0 * (2 : ℝ) ^ e0⌋ < (2 ^ e0 : ℕ) := by
          rw [Int.floor_lt]; push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ e0 by positivity]
        have hnn : 0 ≤ ⌊w' 0 * (2 : ℝ) ^ e0⌋ := Int.floor_nonneg.mpr (mul_nonneg (hw' 0 (Set.mem_univ 0)).1.le (by positivity))
        omega
      have hfl_eq : ⌊w' 0 * (2 : ℝ) ^ e0⌋ = ⌊u 0 * (2 : ℝ) ^ e0⌋ := by
        have hnn_u : 0 ≤ ⌊u 0 * (2 : ℝ) ^ e0⌋ := Int.floor_nonneg.mpr (mul_nonneg (hu 0 (Set.mem_univ 0)).1.le (by positivity))
        have hnn_w' : 0 ≤ ⌊w' 0 * (2 : ℝ) ^ e0⌋ := Int.floor_nonneg.mpr (mul_nonneg (hw' 0 (Set.mem_univ 0)).1.le (by positivity))
        omega
      have hne_u : u 0 ≠ bandPt p b := by
        obtain ⟨r', hr'⟩ := meshRho_divides p m P0 (Nat.zero_le r) (q : ℤ)
        rw [hq]; intro heq; exact hoff_u 0 r' (by rw [heq, ← hr']; push_cast; rfl)
      have hne_w' : w' 0 ≠ bandPt p b := by
        obtain ⟨r', hr'⟩ := meshRho_divides p m P0 (Nat.zero_le r) (q : ℤ)
        rw [hq]; intro heq; exact hoff_w' 0 r' (by rw [heq, ← hr']; push_cast; rfl)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ e0 := by positivity
      have hlt_iff : ∀ x : ℝ, x < bandPt p b ↔ ⌊x * (2 : ℝ) ^ e0⌋ < (q : ℤ) := fun x => by
        rw [Int.floor_lt, Int.cast_natCast, ← hq_eq]
        exact ⟨fun h => mul_lt_mul_of_pos_right h h2pos, fun h => lt_of_mul_lt_mul_right h h2pos.le⟩
      have hgt_iff : ∀ x : ℝ, x ≠ bandPt p b → (bandPt p b < x ↔ (q : ℤ) ≤ ⌊x * (2 : ℝ) ^ e0⌋) := by
        intro x hne
        rw [Int.le_floor, Int.cast_natCast, ← hq_eq]
        constructor
        · intro h; exact mul_le_mul_of_nonneg_right h.le h2pos.le
        · intro h; exact lt_of_le_of_ne (le_of_mul_le_mul_right h h2pos) hne.symm
      exact ⟨by rw [hgt_iff (w' 0) hne_w', hgt_iff (u 0) hne_u, hfl_eq],
             by rw [hlt_iff (w' 0), hlt_iff (u 0), hfl_eq]⟩
    simp only [bandSet, Set.mem_ofPred_eq, hu, hw', true_and]
    unfold bandInterval
    split_ifs with hlt
    · simp only [Set.mem_Ioo, (hside (a + 1) (by omega)).1, (hside a ham).2]
    · simp only [Set.mem_Ioo, (hw' 0 (Set.mem_univ 0)).1, (hu 0 (Set.mem_univ 0)).1, true_and,
        (hside m le_rfl).2]
  -- Induction on k ≤ r for densityF
  suffices ∀ k ≤ r, densityF 2 p m P0 ω k w' = densityF 2 p m P0 ω k u from this r le_rfl
  intro k hkr
  induction k with
  | zero =>
      unfold densityF profileW
      have hex_iff : (∃ a ≤ m, w' ∈ bandSet 2 p m a) ↔ (∃ a ≤ m, u ∈ bandSet 2 p m a) :=
        exists_congr (fun a => and_congr_right (fun ham => hsame_band a ham))
      by_cases hex : ∃ a ≤ m, u ∈ bandSet 2 p m a
      · have hex' : ∃ a ≤ m, w' ∈ bandSet 2 p m a := hex_iff.mpr hex
        simp only [hex, hex', ↓reduceDIte]
        congr 1
        exact Nat.find_congr' (fun {a} => and_congr_right (fun ham => hsame_band a ham))
      · have hex' : ¬ ∃ a ≤ m, w' ∈ bandSet 2 p m a := fun h => hex (hex_iff.mp h)
        simp only [hex, hex', ↓reduceDIte]
  | succ k ih =>
      have hkm : k < m := by omega
      unfold densityF
      simp only [hkm, ↓reduceDIte]
      have hex_iff : (∃ a ≤ m, w' ∈ bandSet 2 p m a) ↔ (∃ a ≤ m, u ∈ bandSet 2 p m a) :=
        exists_congr (fun a => and_congr_right (fun ham => hsame_band a ham))
      by_cases hex : ∃ a ≤ m, u ∈ bandSet 2 p m a
      · have hex' : ∃ a ≤ m, w' ∈ bandSet 2 p m a := hex_iff.mpr hex
        simp only [hex, hex', ↓reduceDIte]
        have hfind : Nat.find hex' = Nat.find hex :=
          Nat.find_congr' (fun {a} => and_congr_right (fun ham => hsame_band a ham))
        rw [hfind, ih (by omega)]
        have hbit : bitAt 2 p m P0 ω ⟨k, hkm⟩ w' = bitAt 2 p m P0 ω ⟨k, hkm⟩ u := by
          have := bitAt_eq_of_same_gridCoord p m P0 ω (k + 1) (by omega) (by omega)
            (hgc k (by omega)) (hgc (k + 1) hkr)
          simpa using this
        rw [hbit]
      · have hex' : ¬ ∃ a ≤ m, w' ∈ bandSet 2 p m a := fun h => hex (hex_iff.mp h)
        simp only [hex, hex', ↓reduceDIte]

/-- Core passage from a witness point `u ∈ unitCube d` within `6 δ ρ_k` of `(T_v k)⁻¹ z`
that passes all actual tests through `r₀` to `PassesRelaxedBranch`. -/
private lemma passesRelaxed_of_witness {d : ℕ} [NeZero d] {p : ℝ} (_hp : 1 < p)
    {m : ℕ} {R : StageRealization d p m} {B : Block d}
    {T : IndexedCopy d} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (hr₀_le : r₀ ≤ m)
    {z : Euc d} {reps : Finset (ℕ × Homothety d)}
    (hreps : ∀ k, 1 ≤ k → k ≤ r₀ →
      (k, paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)) ∈ reps)
    (hstrip : ¬ InRemovedStrips p m R.P0 R.delta reps z)
    {u : Euc d} (hu : u ∈ unitCube d)
    (hdist : ∀ k, 1 ≤ k → k ≤ r₀ → ∀ j : Fin d,
      |u j - (paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)).inv z j| ≤
        6 * R.delta * meshRho p m R.P0 k)
    (ha_witness : ∃ a ≤ m, u ∈ bandSet d p m a ∧
      ∀ k (hk1 : 1 ≤ k) (hkr : k ≤ r₀), a < k →
        bitAt d p m R.P0 R.ω ⟨k - 1, by omega⟩ u = true) :
    PassesRelaxedBranch p m R.P0 R.delta R.ω r₀
      (fun k => paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)) z := by
  rcases ha_witness with ⟨a, ham, hua, hbits⟩
  -- First show a ≤ enlargedSkip at depth 1
  have ha_le : a ≤ enlargedSkip p m R.P0 R.delta
      (paramCellRep p m R.P0 R.delta B 1 (paramCellIdx p m R.P0 R.delta B 1 T)) z := by
    unfold enlargedSkip
    have hmem : a ∈ (Finset.range (m + 1)).filter (fun b =>
        ∃ x ∈ closure (bandInterval p m b),
          |x - (paramCellRep p m R.P0 R.delta B 1 (paramCellIdx p m R.P0 R.delta B 1 T)).inv z 0| ≤
            6 * R.delta * meshRho p m R.P0 1) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, u 0, subset_closure hua.2, hdist 1 le_rfl hr₀ 0⟩
    exact Finset.le_sup (f := id) hmem
  intro k hk1 hkr hkm hgt
  have hstrip_k : ∀ (j : Fin d) (r : ℤ),
      6 * R.delta * meshRho p m R.P0 k <
        |(paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)).inv z j -
          (r : ℝ) * meshRho p m R.P0 k| := by
    intro j r
    by_contra hle; push Not at hle
    exact hstrip ⟨(k, paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)),
      hreps k hk1 hkr, hk1, hkm, j, r, hle⟩
  have hsame : ∀ j : Fin d,
      (0 < (paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)).inv z j ∧
       (paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)).inv z j < 1) ∧
      ∀ k' ≤ k, gridCoord (rhoExp p m R.P0 k')
          ((paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)).inv z j) =
        gridCoord (rhoExp p m R.P0 k') (u j) :=
    fun j => same_gridCoord_of_off_strips p m R.P0 k R.delta
      (hu j (Set.mem_univ j)).1 (hu j (Set.mem_univ j)).2
      (hdist k hk1 hkr j) (hstrip_k j)
  refine ⟨fun j _ => (hsame j).1, ?_⟩
  rw [bitAt_eq_of_same_gridCoord p m R.P0 R.ω k hk1 hkm
    (fun j => (hsame j).2 (k - 1) (by omega)) (fun j => (hsame j).2 k le_rfl)]
  have hgt' : enlargedSkip p m R.P0 R.delta
      (paramCellRep p m R.P0 R.delta B 1 (paramCellIdx p m R.P0 R.delta B 1 T)) z < k := hgt
  exact hbits k hk1 hkr (by omega)

/-! ### Main Theorem: Lemma 4.3 (Containment off the Removed Strips) -/

theorem lem_4_3_containment_proved
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (m : ℕ) (hm : 1 ≤ m) (R : StageRealization d p m)
    (B : Block d) (hBm : B.m = m) (hBD : B.D_exp = 0) (hBj : ∀ i, B.j i = 0)
    (F : Finset (IndexedCopy d)) (_hF : F.Nonempty) (hFB : ∀ T ∈ F, InBlock T B)
    (T : IndexedCopy d) (hTF : T ∈ F)
    (hr₀ : 1 ≤ stopDepth p m R.P0 R.delta B F T)
    (z : Euc d) (hz : z ∈ T.T.apply '' R.Omega)
    (reps : Finset (ℕ × Homothety d))
    (hreps : ∀ k, 1 ≤ k → k ≤ stopDepth p m R.P0 R.delta B F T →
      (k, paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)) ∈ reps)
    (hstrip : ¬ InRemovedStrips p m R.P0 R.delta reps z) :
    PassesRelaxedBranch p m R.P0 R.delta R.ω (stopDepth p m R.P0 R.delta B F T)
      (fun k => paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)) z := by
  set r₀ := stopDepth p m R.P0 R.delta B F T
  have hr₀_le : r₀ ≤ m := stopDepth_le_m p m R.P0 R.delta B F T
  have hdelta_pos : 0 < R.delta := by unfold StageRealization.delta; positivity
  have hTB : InBlock T B := hFB T hTF
  rcases hz with ⟨w, hwΩ, rfl⟩
  -- Helper: R_m membership directly gives PassesRelaxedBranch
  have hcase_R : w ∈ R.Rset →
      PassesRelaxedBranch p m R.P0 R.delta R.ω r₀
        (fun k => paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)) (T.T.apply w) := by
    intro hwR
    have hwQ : w ∈ unitCube d := by
      rcases hwR with ⟨hwQ, _⟩ | hwlast
      · exact hwQ
      · exact hwlast.1
    have hdisp : ∀ k, 1 ≤ k → k ≤ r₀ → ∀ j : Fin d,
        |w j - (paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)).inv (T.T.apply w) j| ≤
          6 * R.delta * meshRho p m R.P0 k := by
      intro k _ _ j
      have h4 := rep_displacement_le p m R.P0 R.delta hdelta_pos B hBD hBj T hTB k w hwQ j
      have hρ := meshRho_pos p m R.P0 k
      linarith [mul_pos hdelta_pos hρ]
    rcases hwR with ⟨_, _, hFpos⟩ | hwlast
    · obtain ⟨a, ham, hua, hbits⟩ := densityF_pos_spec hp le_rfl hFpos
      exact passesRelaxed_of_witness hp hr₀ hr₀_le hreps hstrip hwQ hdisp
        ⟨a, ham, hua, fun k hk1 hkr hak => hbits k hk1 (le_trans hkr hr₀_le) hak⟩
    · exact passesRelaxed_of_witness hp hr₀ hr₀_le hreps hstrip hwQ hdisp
        ⟨m, le_rfl, hwlast, fun k _ hkr hak => by omega⟩
  -- Split on d = 1 vs d = 2
  rcases hd with rfl | rfl
  · -- d = 1: Ω_m = R_m
    have hwR : w ∈ R.Rset := by
      unfold StageRealization.Omega envelopeOmega at hwΩ
      simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceDIte] at hwΩ
      exact hwΩ
    exact hcase_R hwR
  · -- d = 2: Ω_m = R_m ∪ {dist_∞(·, Γ) < ζ}
    have hwΩ' : w ∈ R.Rset ∨ (w ∈ unitCube 2 ∧ ∃ y ∈ planarSkeleton p m R.P0 R.ω, dist w y < R.zeta) := by
      unfold StageRealization.Omega envelopeOmega at hwΩ
      simp only [↓reduceDIte, Set.mem_union, Set.mem_ofPred_eq] at hwΩ
      exact hwΩ
    rcases hwΩ' with hwR | ⟨hwQ, y, hyΓ, hwy⟩
    · exact hcase_R hwR
    · -- w ∈ Ω_m \ R_m, dist w y < ζ ≤ δ ρ_m
      have hζ_le : R.zeta ≤ R.delta * meshRho p m R.P0 m := le_trans R.hzeta_le (min_le_left _ _)
      have hwy_le : dist w y < R.delta * meshRho p m R.P0 m := lt_of_lt_of_le hwy hζ_le
      rcases hyΓ with ⟨hy_box, ⟨c0, r0_int, hy0⟩ | ⟨j_st, hj1, hjm, ⟨cj, rj, hyj⟩, u, huQ, hoff_u, hFu_pos, hy_in_cube⟩⟩
      · -- j = 0: initial ρ_0-grid line contradicts hstrip at k = 1
        exfalso
        obtain ⟨r1, hr1⟩ := meshRho_divides p m R.P0 (show 0 ≤ 1 by omega) r0_int
        have hdisp1 := rep_displacement_le p m R.P0 R.delta hdelta_pos B hBD hBj T hTB 1 w hwQ c0
        have hdist_c0 : |w c0 - y c0| ≤ R.delta * meshRho p m R.P0 m :=
          le_trans (by simpa [Real.dist_eq] using dist_le_pi_dist w y c0) hwy_le.le
        have hρm_le : meshRho p m R.P0 m ≤ meshRho p m R.P0 1 := meshRho_antitone p m R.P0 hm
        have hclose : |(paramCellRep p m R.P0 R.delta B 1 (paramCellIdx p m R.P0 R.delta B 1 T)).inv
              (T.T.apply w) c0 - (r1 : ℝ) * meshRho p m R.P0 1| ≤
            6 * R.delta * meshRho p m R.P0 1 := by
          rw [← hr1, ← hy0]
          have htri : |(paramCellRep p m R.P0 R.delta B 1 (paramCellIdx p m R.P0 R.delta B 1 T)).inv
                (T.T.apply w) c0 - y c0| ≤
              |w c0 - (paramCellRep p m R.P0 R.delta B 1 (paramCellIdx p m R.P0 R.delta B 1 T)).inv
                (T.T.apply w) c0| + |w c0 - y c0| := by
            have := abs_sub_le ((paramCellRep p m R.P0 R.delta B 1 (paramCellIdx p m R.P0 R.delta B 1 T)).inv
                (T.T.apply w) c0) (w c0) (y c0)
            rw [abs_sub_comm _ (w c0)] at this; exact this
          nlinarith [mul_pos hdelta_pos (meshRho_pos p m R.P0 1)]
        exact hstrip ⟨(1, paramCellRep p m R.P0 R.delta B 1 (paramCellIdx p m R.P0 R.delta B 1 T)),
          hreps 1 le_rfl hr₀, le_rfl, hm, c0, r1, hclose⟩
      · -- Depth j_st ≥ 1 segment inside closed depth-(j_st - 1) retained parent of u
        by_cases hj_le : j_st ≤ r₀
        · -- j_st ≤ r₀: contradicts hstrip at k = j_st
          exfalso
          have hdispj := rep_displacement_le p m R.P0 R.delta hdelta_pos B hBD hBj T hTB j_st w hwQ cj
          have hdist_cj : |w cj - y cj| ≤ R.delta * meshRho p m R.P0 m :=
            le_trans (by simpa [Real.dist_eq] using dist_le_pi_dist w y cj) hwy_le.le
          have hρm_le : meshRho p m R.P0 m ≤ meshRho p m R.P0 j_st := meshRho_antitone p m R.P0 hjm
          have hclose : |(paramCellRep p m R.P0 R.delta B j_st (paramCellIdx p m R.P0 R.delta B j_st T)).inv
                (T.T.apply w) cj - (rj : ℝ) * meshRho p m R.P0 j_st| ≤
              6 * R.delta * meshRho p m R.P0 j_st := by
            rw [← hyj]
            have htri := abs_sub_le ((paramCellRep p m R.P0 R.delta B j_st (paramCellIdx p m R.P0 R.delta B j_st T)).inv
                (T.T.apply w) cj) (w cj) (y cj)
            rw [abs_sub_comm _ (w cj)] at htri
            nlinarith [mul_pos hdelta_pos (meshRho_pos p m R.P0 j_st)]
          exact hstrip ⟨(j_st, paramCellRep p m R.P0 R.delta B j_st (paramCellIdx p m R.P0 R.delta B j_st T)),
            hreps j_st hj1 hj_le, hj1, hjm, cj, rj, hclose⟩
        · -- j_st > r₀: pick w' strictly inside the open depth-(j_st - 1) cube of u with dist w' y < ζ
          have hr₀_lt : r₀ ≤ j_st - 1 := by omega
          set ρp := meshRho p m R.P0 (j_st - 1)
          have hρp_pos : 0 < ρp := meshRho_pos p m R.P0 (j_st - 1)
          set θ : ℝ := min (1 / 2) (R.zeta / (2 * ρp))
          have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos R.hzeta_pos (by positivity))
          have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
          -- Center of depth-(j_st - 1) cube containing u
          let center : Euc 2 := fun j =>
            ((gridCoord (rhoExp p m R.P0 (j_st - 1)) (u j) : ℝ) + 1 / 2) * ρp
          let w' : Euc 2 := fun j => (1 - θ) * y j + θ * center j
          -- Verify w' lies strictly inside the open depth-(j_st - 1) cube of u
          have hw'_in_cube : ∀ j : Fin 2,
              (gridCoord (rhoExp p m R.P0 (j_st - 1)) (u j) : ℝ) * ρp < w' j ∧
              w' j < ((gridCoord (rhoExp p m R.P0 (j_st - 1)) (u j) : ℝ) + 1) * ρp := by
            intro j
            have hyj_bounds := hy_in_cube j
            dsimp only [w', center]
            constructor <;> nlinarith
          have hw'Q : w' ∈ unitCube 2 := by
            intro j _
            have hgc_lt : gridCoord (rhoExp p m R.P0 (j_st - 1)) (u j) < 2 ^ rhoExp p m R.P0 (j_st - 1) := by
              unfold gridCoord
              have hpos : 0 < 2 ^ rhoExp p m R.P0 (j_st - 1) := by positivity
              omega
            have h1_eq : ((2 ^ rhoExp p m R.P0 (j_st - 1) : ℕ) : ℝ) * ρp = 1 := by
              dsimp only [ρp]; unfold meshRho
              push_cast; rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
            have hup : ((gridCoord (rhoExp p m R.P0 (j_st - 1)) (u j) : ℝ) + 1) * ρp ≤ 1 := by
              have hle : ((gridCoord (rhoExp p m R.P0 (j_st - 1)) (u j) : ℝ) + 1) ≤
                  ((2 ^ rhoExp p m R.P0 (j_st - 1) : ℕ) : ℝ) := by exact_mod_cast hgc_lt
              calc _ ≤ ((2 ^ rhoExp p m R.P0 (j_st - 1) : ℕ) : ℝ) * ρp :=
                    mul_le_mul_of_nonneg_right hle hρp_pos.le
                _ = 1 := h1_eq
            have hlo : (0 : ℝ) ≤ (gridCoord (rhoExp p m R.P0 (j_st - 1)) (u j) : ℝ) * ρp := by positivity
            exact ⟨lt_of_le_of_lt hlo (hw'_in_cube j).1, lt_of_lt_of_le (hw'_in_cube j).2 hup⟩
          have hoff_w' : OffGridLines 2 p m R.P0 (j_st - 1) w' := by
            intro j r heq
            have h1 := (hw'_in_cube j).1
            have h2 := (hw'_in_cube j).2
            rw [heq] at h1 h2
            have hlt1 : (gridCoord (rhoExp p m R.P0 (j_st - 1)) (u j) : ℝ) < (r : ℝ) :=
              lt_of_mul_lt_mul_right h1 hρp_pos.le
            have hlt2 : (r : ℝ) < (gridCoord (rhoExp p m R.P0 (j_st - 1)) (u j) : ℝ) + 1 :=
              lt_of_mul_lt_mul_right h2 hρp_pos.le
            have hz1 : (gridCoord (rhoExp p m R.P0 (j_st - 1)) (u j) : ℤ) < r := by exact_mod_cast hlt1
            have hz2 : r < (gridCoord (rhoExp p m R.P0 (j_st - 1)) (u j) : ℤ) + 1 := by exact_mod_cast hlt2
            omega
          -- w' and u share the same gridCoord at every depth k' ≤ j_st - 1
          have hgc_w' : ∀ k' ≤ j_st - 1, ∀ j : Fin 2,
              gridCoord (rhoExp p m R.P0 k') (w' j) = gridCoord (rhoExp p m R.P0 k') (u j) := by
            -- First show equality at depth j_st - 1, then project down by power-of-2 division
            have htop : ∀ j : Fin 2,
                gridCoord (rhoExp p m R.P0 (j_st - 1)) (w' j) =
                gridCoord (rhoExp p m R.P0 (j_st - 1)) (u j) := by
              intro j
              set ep := rhoExp p m R.P0 (j_st - 1)
              have hρp_inv : ρp = ((2 : ℝ) ^ ep)⁻¹ := by dsimp only [ρp]; unfold meshRho; rw [zpow_neg, zpow_natCast]
              have h1 := (hw'_in_cube j).1
              have h2 := (hw'_in_cube j).2
              rw [hρp_inv, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)] at h1
              rw [hρp_inv, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)] at h2
              have hfl : ⌊w' j * (2 : ℝ) ^ ep⌋ = (gridCoord ep (u j) : ℤ) := by
                rw [Int.floor_eq_iff]; push_cast; exact ⟨h1.le, h2⟩
              unfold gridCoord
              rw [hfl, Int.toNat_natCast]
              have hlt : gridCoord ep (u j) ≤ 2 ^ ep - 1 := Nat.min_le_right _ _
              exact Nat.min_eq_left hlt
            intro k' hk' j
            set ep := rhoExp p m R.P0 (j_st - 1)
            set ek' := rhoExp p m R.P0 k'
            set diff := ep - ek'
            have hmono : ek' ≤ ep := rhoExp_mono p m R.P0 hk'
            have hpow_eq : (2 : ℝ) ^ ep = (2 : ℝ) ^ ek' * ((2 ^ diff : ℕ) : ℝ) := by
              push_cast; rw [← pow_add, Nat.add_sub_of_le hmono]
            have hdiv_fl : ∀ x : ℝ, 0 < x → x < 1 →
                gridCoord ek' x = gridCoord ep x / 2 ^ diff := by
              intro x hx0 hx1
              have hfl1 : gridCoord ek' x = Int.toNat ⌊x * (2 : ℝ) ^ ek'⌋ := by
                unfold gridCoord
                have hlt : ⌊x * (2 : ℝ) ^ ek'⌋ < (2 ^ ek' : ℕ) := by
                  rw [Int.floor_lt]; push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ ek' by positivity]
                have hnn : 0 ≤ ⌊x * (2 : ℝ) ^ ek'⌋ := Int.floor_nonneg.mpr (by positivity)
                omega
              have hfl2 : gridCoord ep x = Int.toNat ⌊x * (2 : ℝ) ^ ep⌋ := by
                unfold gridCoord
                have hlt : ⌊x * (2 : ℝ) ^ ep⌋ < (2 ^ ep : ℕ) := by
                  rw [Int.floor_lt]; push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ ep by positivity]
                have hnn : 0 ≤ ⌊x * (2 : ℝ) ^ ep⌋ := Int.floor_nonneg.mpr (by positivity)
                omega
              rw [hfl1, hfl2]
              have hM_pos : 0 < 2 ^ diff := by positivity
              have hdiv_real : x * (2 : ℝ) ^ ek' = (x * (2 : ℝ) ^ ep) / ((2 ^ diff : ℕ) : ℝ) := by
                rw [hpow_eq, mul_div_assoc]; field_simp
              have hM_z : (0 : ℤ) < (2 ^ diff : ℕ) := by exact_mod_cast hM_pos
              have hfloor_div : ⌊x * (2 : ℝ) ^ ek'⌋ = ⌊x * (2 : ℝ) ^ ep⌋ / ((2 ^ diff : ℕ) : ℤ) := by
                rw [hdiv_real, Int.floor_eq_iff]
                have h1z : (⌊x * (2 : ℝ) ^ ep⌋ / (2 ^ diff : ℕ)) * (2 ^ diff : ℕ) ≤ ⌊x * (2 : ℝ) ^ ep⌋ := by
                  have hq := Int.mul_ediv_add_emod ⌊x * (2 : ℝ) ^ ep⌋ (2 ^ diff : ℕ)
                  have hr := Int.emod_nonneg ⌊x * (2 : ℝ) ^ ep⌋ hM_z.ne'
                  linarith
                have h2z : ⌊x * (2 : ℝ) ^ ep⌋ + 1 ≤ (⌊x * (2 : ℝ) ^ ep⌋ / (2 ^ diff : ℕ) + 1) * (2 ^ diff : ℕ) := by
                  have hq := Int.mul_ediv_add_emod ⌊x * (2 : ℝ) ^ ep⌋ (2 ^ diff : ℕ)
                  have hr := Int.emod_lt_of_pos ⌊x * (2 : ℝ) ^ ep⌋ hM_z
                  linarith
                have h1r : ((⌊x * (2 : ℝ) ^ ep⌋ / (2 ^ diff : ℕ) : ℤ) : ℝ) * ((2 ^ diff : ℕ) : ℝ) ≤ (⌊x * (2 : ℝ) ^ ep⌋ : ℝ) := by
                  exact_mod_cast h1z
                have h2r : (⌊x * (2 : ℝ) ^ ep⌋ : ℝ) + 1 ≤ (((⌊x * (2 : ℝ) ^ ep⌋ / (2 ^ diff : ℕ) : ℤ) : ℝ) + 1) * ((2 ^ diff : ℕ) : ℝ) := by
                  exact_mod_cast h2z
                have hfl := Int.floor_le (x * (2 : ℝ) ^ ep)
                have hlt := Int.lt_floor_add_one (x * (2 : ℝ) ^ ep)
                constructor
                · rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ diff : ℕ) : ℝ))]; linarith
                · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((2 ^ diff : ℕ) : ℝ))]; linarith
              rw [hfloor_div]
              have hnn : 0 ≤ ⌊x * (2 : ℝ) ^ ep⌋ := Int.floor_nonneg.mpr (by positivity)
              have hto : (⌊x * (2 : ℝ) ^ ep⌋ / ((2 ^ diff : ℕ) : ℤ)).toNat =
                  ⌊x * (2 : ℝ) ^ ep⌋.toNat / 2 ^ diff := by
                have hcast : ⌊x * (2 : ℝ) ^ ep⌋ = (⌊x * (2 : ℝ) ^ ep⌋.toNat : ℤ) :=
                  (Int.toNat_of_nonneg hnn).symm
                conv_lhs => rw [hcast]
                rw [← Int.natCast_ediv, Int.toNat_natCast]
              exact hto
            rw [hdiv_fl (w' j) (hw'Q j (Set.mem_univ j)).1 (hw'Q j (Set.mem_univ j)).2,
              hdiv_fl (u j) (huQ j (Set.mem_univ j)).1 (huQ j (Set.mem_univ j)).2, htop j]
          have hFw'_pos : 0 < densityF 2 p m R.P0 R.ω (j_st - 1) w' := by
            rw [densityF_eq_on_same_cube hp R.ω (by omega : j_st - 1 ≤ m) huQ hw'Q hgc_w' hoff_u hoff_w']
            exact hFu_pos
          -- Distance |w' j - (T_v k)⁻¹(T w) j| ≤ 6 δ ρ_k for all 1 ≤ k ≤ r₀
          have hdist_w' : ∀ k, 1 ≤ k → k ≤ r₀ → ∀ j : Fin 2,
              |w' j - (paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)).inv
                (T.T.apply w) j| ≤ 6 * R.delta * meshRho p m R.P0 k := by
            intro k hk1 hkr j
            have hdisp := rep_displacement_le p m R.P0 R.delta hdelta_pos B hBD hBj T hTB k w hwQ j
            have hwy_j : |w j - y j| ≤ R.delta * meshRho p m R.P0 m :=
              le_trans (by simpa [Real.dist_eq] using dist_le_pi_dist w y j) hwy_le.le
            have hw'y_j : |w' j - y j| ≤ R.delta * meshRho p m R.P0 m := by
              have hdiff_eq : w' j - y j = θ * (center j - y j) := by dsimp only [w']; ring
              rw [hdiff_eq, abs_mul, abs_of_pos hθ_pos]
              have hcy : |center j - y j| ≤ ρp := by
                have hyj_b := hy_in_cube j
                dsimp only [center]; rw [abs_le]; constructor <;> nlinarith
              have hθ_le : θ ≤ R.zeta / (2 * ρp) := min_le_right _ _
              calc θ * |center j - y j| ≤ (R.zeta / (2 * ρp)) * ρp :=
                    mul_le_mul hθ_le hcy (abs_nonneg _) (div_nonneg R.hzeta_pos.le (by positivity))
                _ = R.zeta / 2 := by field_simp [hρp_pos.ne']
                _ ≤ R.delta * meshRho p m R.P0 m := by linarith [R.hzeta_pos]
            have hρm_le : meshRho p m R.P0 m ≤ meshRho p m R.P0 k :=
              meshRho_antitone p m R.P0 (le_trans hkr hr₀_le)
            have htri1 := abs_sub_le (w' j) (y j) (w j)
            rw [abs_sub_comm (y j) (w j)] at htri1
            have htri2 := abs_sub_le (w' j) (w j)
              ((paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)).inv (T.T.apply w) j)
            nlinarith [mul_pos hdelta_pos (meshRho_pos p m R.P0 k)]
          obtain ⟨a, ham, haw', hbits⟩ := densityF_pos_spec hp (by omega : j_st - 1 ≤ m) hFw'_pos
          exact passesRelaxed_of_witness hp hr₀ hr₀_le hreps hstrip hw'Q hdist_w'
            ⟨a, ham, haw', fun k hk1 hkr hak => hbits k hk1 (le_trans hkr hr₀_lt) hak⟩

end HaloDisproof
