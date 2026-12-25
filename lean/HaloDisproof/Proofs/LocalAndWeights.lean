/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import HaloDisproof.Defs.Construction
public import HaloDisproof.Defs.Analysis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Coarse-Grid Localization (Lemma 6.1) and Block Weights (Lemma 7.1)

Proves:
- Basic arithmetic, band/tile geometry, homothety measure-scaling, dyadic cell partition,
  odd-parity word positivity, exact parent balance, and `R_m` / `Ω_m` volume bounds.
- `lem_6_1_local_proved`: Lemma 6.1 (coarse-grid localization `(L)`, constant `112^d`).
- `lem_7_1_weights_proved`: Lemma 7.1 (weight selection and close-pair bound `(W)`). -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset
open scoped ENNReal NNReal Classical Pointwise

namespace LocalWeights

/-! ### 1. Basic Arithmetic & Exponent Helpers -/

lemma conjExp_gt_one {p : ℝ} (hp : 1 < p) : 1 < conjExp p := by
  unfold conjExp
  have hp1 : 0 < p - 1 := by linarith
  rw [one_lt_div hp1]
  linarith

lemma conjExp_pos {p : ℝ} (hp : 1 < p) : 0 < conjExp p :=
  lt_trans zero_lt_one (conjExp_gt_one hp)

lemma inv_p_add_inv_q {p : ℝ} (hp : 1 < p) : 1 / p + 1 / conjExp p = 1 := by
  unfold conjExp
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp
  ring

lemma p_mul_q_sub_one {p : ℝ} (hp : 1 < p) : p * (conjExp p - 1) = conjExp p := by
  unfold conjExp
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp
  ring

lemma momentExp_gt_conjExp {p : ℝ} (_hp : 1 < p) : conjExp p < (momentExp p : ℝ) := by
  unfold momentExp
  have h1 : max (conjExp p) 2 < (Nat.floor (max (conjExp p) 2) : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : conjExp p ≤ max (conjExp p) 2 := le_max_left _ _
  push_cast
  linarith

lemma momentExp_ge_three (p : ℝ) : 3 ≤ momentExp p := by
  unfold momentExp
  have h2 : (2 : ℕ) ≤ Nat.floor (max (conjExp p) 2) := by
    rw [Nat.le_floor_iff (le_trans (by norm_num) (le_max_right _ _))]
    exact le_max_right _ _
  omega

lemma momentExp_pos (p : ℝ) : 0 < momentExp p := by
  have := momentExp_ge_three p; omega

lemma tau_pos (m : ℕ) : 0 < tau m := by
  unfold tau; positivity

lemma tau_le_half {m : ℕ} (hm : 1 ≤ m) : tau m ≤ 1 / 2 := by
  unfold tau
  have h1 : (-(m : ℤ)) ≤ -1 := by omega
  calc (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) h1
    _ = 1 / 2 := by norm_num

lemma bandExp_zero (p : ℝ) : bandExp p 0 = 0 := by
  unfold bandExp; simp

lemma bandPt_zero (p : ℝ) : bandPt p 0 = 1 := by
  unfold bandPt; simp [bandExp_zero]

lemma bandExp_cast_ge {p : ℝ} (hp : 1 < p) (a : ℕ) :
    (a : ℝ) * conjExp p ≤ (bandExp p a : ℝ) := by
  unfold bandExp
  have hnn : 0 ≤ (a : ℝ) * conjExp p := by positivity [conjExp_pos hp]
  have hceil_nn : (0 : ℤ) ≤ ⌈(a : ℝ) * conjExp p⌉ := Int.ceil_nonneg hnn
  have hcast : (Int.toNat ⌈(a : ℝ) * conjExp p⌉ : ℝ) = (⌈(a : ℝ) * conjExp p⌉ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hceil_nn
  rw [hcast]
  exact Int.le_ceil _

lemma bandExp_cast_lt {p : ℝ} (hp : 1 < p) (a : ℕ) :
    (bandExp p a : ℝ) < (a : ℝ) * conjExp p + 1 := by
  unfold bandExp
  have hnn : 0 ≤ (a : ℝ) * conjExp p := by positivity [conjExp_pos hp]
  have hceil_nn : (0 : ℤ) ≤ ⌈(a : ℝ) * conjExp p⌉ := Int.ceil_nonneg hnn
  have hcast : (Int.toNat ⌈(a : ℝ) * conjExp p⌉ : ℝ) = (⌈(a : ℝ) * conjExp p⌉ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hceil_nn
  rw [hcast]
  exact Int.ceil_lt_add_one _

lemma bandExp_strictMono {p : ℝ} (hp : 1 < p) : StrictMono (bandExp p) := by
  intro a b hab
  have hq := conjExp_gt_one hp
  have hlt : (bandExp p a : ℝ) < (bandExp p b : ℝ) := by
    have h1 := bandExp_cast_lt hp a
    have h2 := bandExp_cast_ge hp b
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    nlinarith
  exact_mod_cast hlt

lemma bandExp_mono {p : ℝ} (hp : 1 < p) : Monotone (bandExp p) :=
  (bandExp_strictMono hp).monotone

lemma bandExp_one_ge_two {p : ℝ} (hp : 1 < p) : 2 ≤ bandExp p 1 := by
  have h1 : conjExp p ≤ (bandExp p 1 : ℝ) := by simpa using bandExp_cast_ge hp 1
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hgt : (1 : ℕ) < bandExp p 1 := by exact_mod_cast lt_of_lt_of_le hq h1
  omega

lemma bandExp_succ_le {p : ℝ} (hp : 1 < p) (a : ℕ) :
    bandExp p (a + 1) ≤ bandExp p a + bandExp p 1 := by
  have h1 : ((a + 1 : ℕ) : ℝ) * conjExp p ≤ (bandExp p a : ℝ) + (bandExp p 1 : ℝ) := by
    have ha := bandExp_cast_ge hp a
    have h1' : conjExp p ≤ (bandExp p 1 : ℝ) := by simpa using bandExp_cast_ge hp 1
    push_cast; linarith
  have hceil : ⌈((a + 1 : ℕ) : ℝ) * conjExp p⌉ ≤ ((bandExp p a + bandExp p 1 : ℕ) : ℤ) := by
    rw [Int.ceil_le]
    push_cast at h1 ⊢
    exact h1
  have h1 : Int.toNat ⌈((a + 1 : ℕ) : ℝ) * conjExp p⌉ ≤
      Int.toNat ((bandExp p a + bandExp p 1 : ℕ) : ℤ) := Int.toNat_le_toNat hceil
  simpa only [bandExp, Int.toNat_natCast] using h1

lemma bandPt_pos (p : ℝ) (a : ℕ) : 0 < bandPt p a := by
  unfold bandPt; positivity

lemma bandPt_le_one (p : ℝ) (a : ℕ) : bandPt p a ≤ 1 := by
  unfold bandPt
  calc (2 : ℝ) ^ (-(bandExp p a : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = 1 := by norm_num

lemma bandPt_strictAnti {p : ℝ} (hp : 1 < p) : StrictAnti (bandPt p) := by
  intro a b hab
  unfold bandPt
  apply zpow_lt_zpow_right₀ (by norm_num)
  have := bandExp_strictMono hp hab
  omega

lemma bandPt_antitone {p : ℝ} (hp : 1 < p) : Antitone (bandPt p) :=
  (bandPt_strictAnti hp).antitone

lemma bandPt_succ_le_half {p : ℝ} (hp : 1 < p) (a : ℕ) :
    bandPt p (a + 1) ≤ bandPt p a / 2 := by
  unfold bandPt
  have hlt : bandExp p a + 1 ≤ bandExp p (a + 1) := bandExp_strictMono hp (Nat.lt_succ_self a)
  rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  apply zpow_le_zpow_right₀ (by norm_num)
  omega

lemma bandPt_ge_pow_succ {p : ℝ} (hp : 1 < p) (a : ℕ) :
    bandPt p 1 * bandPt p a ≤ bandPt p (a + 1) := by
  unfold bandPt
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  apply zpow_le_zpow_right₀ (by norm_num)
  have := bandExp_succ_le hp a
  omega

lemma bandPt_le_rpow {p : ℝ} (hp : 1 < p) (a : ℕ) :
    bandPt p a ≤ (2 : ℝ) ^ (-((a : ℝ) * conjExp p)) := by
  unfold bandPt
  rw [← Real.rpow_intCast (2 : ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := bandExp_cast_ge hp a
  push_cast; linarith

lemma bandPt_ge_half_rpow {p : ℝ} (hp : 1 < p) (a : ℕ) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-((a : ℝ) * conjExp p)) ≤ bandPt p a := by
  unfold bandPt
  rw [← Real.rpow_intCast (2 : ℝ)]
  have h1 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
  rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := bandExp_cast_lt hp a
  push_cast; linarith

lemma rhoExp_zero (p : ℝ) (m P0 : ℕ) : rhoExp p m P0 0 = bandExp p m := by
  unfold rhoExp; simp

lemma rhoExp_succ (p : ℝ) (m P0 k : ℕ) :
    rhoExp p m P0 (k + 1) = bandExp p m + P0 * 8 ^ (k + 1) := by
  unfold rhoExp; simp

lemma rhoExp_mono (p : ℝ) (m P0 : ℕ) : Monotone (rhoExp p m P0) := by
  intro a b hab
  unfold rhoExp
  split_ifs with ha hb hb
  · exact le_rfl
  · omega
  · omega
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hab)) _

lemma meshRho_pos (p : ℝ) (m P0 k : ℕ) : 0 < meshRho p m P0 k := by
  unfold meshRho; positivity

lemma meshRho_antitone (p : ℝ) (m P0 : ℕ) : Antitone (meshRho p m P0) := by
  intro a b hab
  unfold meshRho
  apply zpow_le_zpow_right₀ (by norm_num)
  have := rhoExp_mono p m P0 hab
  omega

lemma subdivExp_ge_eight_mul_P0 {p : ℝ} {m P0 k : ℕ} (hk : 1 ≤ k) :
    8 * P0 ≤ subdivExp p m P0 k := by
  unfold subdivExp
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      simp only [Nat.add_sub_cancel, rhoExp_succ, rhoExp_zero, Nat.add_sub_cancel_left]
      omega
    | succ k'' =>
      simp only [Nat.add_sub_cancel, rhoExp_succ]
      have hpow : 8 ^ (k'' + 1) ≥ 8 := by
        calc 8 = 8 ^ 1 := by norm_num
          _ ≤ 8 ^ (k'' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hdiff : P0 * 8 ^ (k'' + 2) - P0 * 8 ^ (k'' + 1) = P0 * (7 * 8 ^ (k'' + 1)) := by
        have : 8 ^ (k'' + 2) = 8 * 8 ^ (k'' + 1) := by ring
        rw [this]
        have : P0 * (8 * 8 ^ (k'' + 1)) = P0 * (7 * 8 ^ (k'' + 1)) + P0 * 8 ^ (k'' + 1) := by ring
        omega
      have : bandExp p m + P0 * 8 ^ (k'' + 2) - (bandExp p m + P0 * 8 ^ (k'' + 1)) =
          P0 * 8 ^ (k'' + 2) - P0 * 8 ^ (k'' + 1) := by omega
      rw [this, hdiff]
      nlinarith

lemma subdivExp_ge_eight {p : ℝ} {m P0 k : ℕ} (hP0 : 1 ≤ P0) (hk : 1 ≤ k) :
    8 ≤ subdivExp p m P0 k := by
  have := subdivExp_ge_eight_mul_P0 (p := p) (m := m) (P0 := P0) hk
  omega

lemma meshRho_step_1024 {p : ℝ} {m P0 k : ℕ} (hP0 : 2 ≤ P0) (hk : 1 ≤ k) :
    1024 * meshRho p m P0 k ≤ meshRho p m P0 (k - 1) := by
  have hs : 16 ≤ subdivExp p m P0 k := by
    have := subdivExp_ge_eight_mul_P0 (p := p) (m := m) (P0 := P0) hk
    omega
  have hle : rhoExp p m P0 (k - 1) ≤ rhoExp p m P0 k := rhoExp_mono p m P0 (Nat.sub_le k 1)
  have hsub : rhoExp p m P0 (k - 1) + 10 ≤ rhoExp p m P0 k := by
    unfold subdivExp at hs; omega
  unfold meshRho
  have h1024 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℤ) := by norm_num
  rw [h1024, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  apply zpow_le_zpow_right₀ (by norm_num)
  omega

lemma wordsPerParent_dvd_eight {d : ℕ} (hd : d = 1 ∨ d = 2) {p : ℝ} {m P0 k : ℕ}
    (hP0 : 1 ≤ P0) (hk : 1 ≤ k) :
    8 ∣ wordsPerParent d p m P0 k := by
  unfold wordsPerParent
  have hs := subdivExp_ge_eight (p := p) (m := m) hP0 hk
  have hexp : 3 ≤ d * subdivExp p m P0 k - 2 := by
    rcases hd with rfl | rfl <;> omega
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  rw [h8]
  exact Nat.pow_dvd_pow 2 hexp

lemma tileSide_pos {d : ℕ} {p : ℝ} (hp : 1 < p) (m a : ℕ) :
    0 < tileSide d p m a := by
  unfold tileSide
  split_ifs with hd ha ha
  · have := bandPt_strictAnti hp (Nat.lt_succ_self a); linarith
  · exact bandPt_pos p m
  · exact bandPt_pos p (a + 1)
  · exact bandPt_pos p m

lemma tileSide_ge_rho0 {d : ℕ} {p : ℝ} (hp : 1 < p) {m a : ℕ} (_ham : a ≤ m) :
    bandPt p m ≤ tileSide d p m a := by
  unfold tileSide
  split_ifs with hd ha ha
  · have h1 := bandPt_succ_le_half hp a
    have h2 : bandPt p m ≤ bandPt p (a + 1) := bandPt_antitone hp (by omega)
    linarith
  · exact le_rfl
  · exact bandPt_antitone hp (by omega)
  · exact le_rfl

lemma tileSide_le_one {d : ℕ} {p : ℝ} (_hp : 1 < p) (m a : ℕ) :
    tileSide d p m a ≤ 1 := by
  unfold tileSide
  split_ifs with hd ha ha
  · linarith [bandPt_le_one p a, bandPt_pos p (a + 1)]
  · exact bandPt_le_one p m
  · exact bandPt_le_one p (a + 1)
  · exact bandPt_le_one p m

/-! ### 2. Homothety & Axis-Parallel Cube Measure Helpers -/

@[simp]
lemma homothety_apply_inv {d : ℕ} (T : Homothety d) (z : Euc d) :
    T.apply (T.inv z) = z := by
  ext i
  simp only [Homothety.apply, Homothety.inv]
  have hL : T.L ≠ 0 := ne_of_gt T.hL
  field_simp
  ring

@[simp]
lemma homothety_inv_apply {d : ℕ} (T : Homothety d) (x : Euc d) :
    T.inv (T.apply x) = x := by
  ext i
  simp only [Homothety.apply, Homothety.inv]
  have hL : T.L ≠ 0 := ne_of_gt T.hL
  field_simp
  ring

lemma homothety_apply_injective {d : ℕ} (T : Homothety d) : Function.Injective T.apply :=
  Function.LeftInverse.injective (homothety_inv_apply T)

lemma homothety_inv_preimage_eq_image {d : ℕ} (T : Homothety d) (s : Set (Euc d)) :
    T.inv ⁻¹' s = T.apply '' s := by
  ext z
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · intro hz; exact ⟨T.inv z, hz, homothety_apply_inv T z⟩
  · rintro ⟨x, hx, rfl⟩; simpa [homothety_inv_apply T] using hx

lemma homothety_apply_preimage_eq_image_inv {d : ℕ} (T : Homothety d) (s : Set (Euc d)) :
    T.apply ⁻¹' s = T.inv '' s := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · intro hx; exact ⟨T.apply x, hx, homothety_inv_apply T x⟩
  · rintro ⟨z, hz, rfl⟩; simpa [homothety_apply_inv T] using hz

lemma homothety_continuous_apply {d : ℕ} (T : Homothety d) : Continuous T.apply := by
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_const.mul (_root_.continuous_apply i))

lemma homothety_continuous_inv {d : ℕ} (T : Homothety d) : Continuous T.inv := by
  apply continuous_pi
  intro i
  have h1 : Continuous (fun x : Euc d => x i - T.b i) :=
    (_root_.continuous_apply i).sub continuous_const
  exact h1.div_const T.L

lemma homothety_measurable_apply {d : ℕ} (T : Homothety d) : Measurable T.apply :=
  (homothety_continuous_apply T).measurable

lemma homothety_measurable_inv {d : ℕ} (T : Homothety d) : Measurable T.inv :=
  (homothety_continuous_inv T).measurable

lemma homothety_isOpenMap_apply {d : ℕ} (T : Homothety d) : IsOpenMap T.apply := by
  intro U hU
  rw [← homothety_inv_preimage_eq_image T]
  exact hU.preimage (homothety_continuous_inv T)

lemma homothety_measurableSet_image {d : ℕ} (T : Homothety d) {s : Set (Euc d)}
    (hs : MeasurableSet s) : MeasurableSet (T.apply '' s) := by
  rw [← homothety_inv_preimage_eq_image T]
  exact hs.preimage (homothety_measurable_inv T)

lemma volume_homothety_image {d : ℕ} (T : Homothety d) (s : Set (Euc d)) :
    volume (T.apply '' s) = ENNReal.ofReal (T.L ^ d) * volume s := by
  have hcomp : T.apply = (fun y : Euc d => T.b + y) ∘ (fun x : Euc d => T.L • x) := by
    ext x i; simp [Homothety.apply]
  have hadd : ∀ t : Set (Euc d), volume ((fun y : Euc d => T.b + y) '' t) = volume t := by
    intro t
    have hpre : (fun y : Euc d => T.b + y) '' t = (fun y : Euc d => -T.b + y) ⁻¹' t := by
      ext z; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hz; exact ⟨-T.b + z, hz, by abel⟩
    rw [hpre, MeasureTheory.measure_preimage_add]
  rw [hcomp, Set.image_comp, hadd]
  change volume (T.L • s) = ENNReal.ofReal (T.L ^ d) * volume s
  rw [Measure.addHaar_smul_of_nonneg volume (le_of_lt T.hL)]
  simp [Fintype.card_fin]

lemma map_inv_volume {d : ℕ} (T : Homothety d) :
    Measure.map T.inv (volume : Measure (Euc d)) =
      ENNReal.ofReal (T.L ^ d) • (volume : Measure (Euc d)) := by
  ext s hs
  rw [Measure.map_apply (homothety_measurable_inv T) hs, homothety_inv_preimage_eq_image T,
      volume_homothety_image, Measure.smul_apply, smul_eq_mul]

lemma lintegral_homothety_image_meas {d : ℕ} (T : Homothety d) {s : Set (Euc d)}
    (hs : MeasurableSet s) {g : Euc d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in T.apply '' s, g (T.inv z) ∂volume =
      ENNReal.ofReal (T.L ^ d) * ∫⁻ x in s, g x ∂volume := by
  have hs' : MeasurableSet (T.apply '' s) := homothety_measurableSet_image T hs
  have h1 : ∫⁻ z in T.apply '' s, g (T.inv z) ∂volume =
      ∫⁻ z, (s.indicator g) (T.inv z) ∂volume := by
    rw [← lintegral_indicator hs']
    congr 1; ext z
    by_cases hz : z ∈ T.apply '' s
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (by rwa [← homothety_inv_preimage_eq_image T] at hz)]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (by rwa [← homothety_inv_preimage_eq_image T] at hz)]
  rw [h1, ← lintegral_map (hg.indicator hs) (homothety_measurable_inv T), map_inv_volume,
      lintegral_smul_measure, smul_eq_mul, lintegral_indicator hs]

lemma volume_axisBox {d : ℕ} (a b : Euc d) (_hab : ∀ j, a j ≤ b j) :
    volume (axisBox a b) = ∏ j : Fin d, ENNReal.ofReal (b j - a j) := by
  unfold axisBox
  rw [MeasureTheory.volume_pi_pi]
  congr 1; ext j
  rw [Real.volume_Ioo]

lemma volume_axisCube {d : ℕ} (c : Euc d) {s : ℝ} (hs : 0 ≤ s) :
    volume (axisCube c s) = ENNReal.ofReal (s ^ d) := by
  unfold axisCube
  rw [MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ioo, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ENNReal.ofReal_pow hs]

lemma volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  have h : unitCube d = axisCube (fun _ => (0 : ℝ)) 1 := by
    ext x; simp [unitCube, axisCube]
  rw [h, volume_axisCube _ zero_le_one]
  simp

lemma isOpen_axisBox {d : ℕ} (a b : Euc d) : IsOpen (axisBox a b) := by
  unfold axisBox
  exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

lemma isOpen_axisCube {d : ℕ} (c : Euc d) (s : ℝ) : IsOpen (axisCube c s) :=
  isOpen_axisBox c (fun j => c j + s)

lemma isOpen_unitCube (d : ℕ) : IsOpen (unitCube d) := by
  have h : unitCube d = axisCube (fun _ => (0 : ℝ)) 1 := by
    ext x; simp [unitCube, axisCube]
  rw [h]; exact isOpen_axisCube _ _

lemma homothety_image_axisCube {d : ℕ} (T : Homothety d) (c : Euc d) (s : ℝ) :
    T.apply '' axisCube c s = axisCube (T.apply c) (T.L * s) := by
  ext z
  rw [← homothety_inv_preimage_eq_image T]
  simp only [Set.mem_preimage, axisCube, Set.mem_univ_pi, Set.mem_Ioo, Homothety.inv,
    Homothety.apply]
  constructor
  · intro h i
    have hi := h i
    have hL := T.hL
    constructor
    · have := (lt_div_iff₀ hL).mp hi.1; linarith
    · have := (div_lt_iff₀ hL).mp hi.2; linarith
  · intro h i
    have hi := h i
    have hL := T.hL
    constructor
    · rw [lt_div_iff₀ hL]; linarith
    · rw [div_lt_iff₀ hL]; linarith

lemma tile_toSet_eq_axisCube {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ}
    (t : Tile d p m) (hd : d = 1 ∨ d = 2) (hp : 1 < p) :
    let s := tileSide d p m t.a.1
    let low : Euc d :=
      if d = 1 then
        fun _ => if t.a.1 < m then bandPt p (t.a.1 + 1) else 0
      else
        fun j => (if j.1 = 0 then (t.ix.1 : ℝ) else (t.iy.1 : ℝ)) * s
    t.toSet = axisCube low s := by
  intro s low
  ext x
  unfold Tile.toSet
  rcases hd with rfl | rfl
  · simp only [↓reduceIte, bandSet, unitCube, axisCube, Set.mem_ofPred_eq, Set.mem_univ_pi,
      Set.mem_Ioo, low, s, tileSide]
    constructor
    · rintro ⟨hx, hband⟩ j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      by_cases ha : t.a.1 < m
      · simp only [bandInterval, ha, ↓reduceIte, Set.mem_Ioo] at hband ⊢
        exact ⟨hband.1, by linarith [hband.2]⟩
      · simp only [bandInterval, ha, ↓reduceIte, Set.mem_Ioo] at hband ⊢
        exact ⟨hband.1, by linarith [hband.2]⟩
    · intro h
      have h0 := h 0
      by_cases ha : t.a.1 < m
      · simp only [ha, ↓reduceIte] at h0
        refine ⟨fun j => ?_, ?_⟩
        · have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          exact ⟨lt_trans (bandPt_pos p (t.a.1 + 1)) h0.1,
            lt_of_lt_of_le (by linarith [h0.2]) (bandPt_le_one p t.a.1)⟩
        · simp only [bandInterval, ha, ↓reduceIte, Set.mem_Ioo]
          exact ⟨h0.1, by linarith [h0.2]⟩
      · simp only [ha, ↓reduceIte] at h0
        refine ⟨fun j => ?_, ?_⟩
        · have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          exact ⟨h0.1, lt_of_lt_of_le (by linarith [h0.2]) (bandPt_le_one p m)⟩
        · simp only [bandInterval, ha, ↓reduceIte, Set.mem_Ioo]
          exact ⟨h0.1, by linarith [h0.2]⟩
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte, unitCube, axisCube, Set.mem_ofPred_eq,
      Set.mem_univ_pi, Set.mem_Ioo, low, s]
    have hval := t.hvalid
    simp only [TileValid, OfNat.ofNat_ne_one, ↓reduceIte] at hval
    have hs_pos : 0 < tileSide 2 p m t.a.1 := tileSide_pos hp m t.a.1
    constructor
    · rintro ⟨_, hx0_lo, hx0_hi, hrest⟩ j
      fin_cases j
      · simpa [add_mul, one_mul] using And.intro hx0_lo hx0_hi
      · have h1 := hrest 1 Nat.one_ne_zero
        simpa [add_mul, one_mul] using h1
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h10 : (1 : Fin 2).1 ≠ 0 := Nat.one_ne_zero
      simp only [Fin.val_zero, ↓reduceIte, h10] at h0 h1
      refine ⟨fun j => ?_, h0.1, by linarith [h0.2], fun j hj => ?_⟩
      · fin_cases j
        · refine ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hs_pos)) h0.1,
            lt_of_lt_of_le h0.2 ?_⟩
          by_cases ha : t.a.1 < m
          · simp only [ha, ↓reduceIte] at hval
            have hle := le_trans hval.1.2 (bandPt_le_one p t.a.1)
            change (t.ix.1 : ℝ) * tileSide 2 p m t.a.1 + tileSide 2 p m t.a.1 ≤ 1
            linarith
          · simp only [ha, ↓reduceIte] at hval
            change (t.ix.1 : ℝ) * tileSide 2 p m t.a.1 + tileSide 2 p m t.a.1 ≤ 1
            rw [hval.1]; simp only [Nat.cast_zero, zero_mul, zero_add]
            exact tileSide_le_one hp m t.a.1
        · exact ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hs_pos)) h1.1,
            lt_of_lt_of_le h1.2 (by
              change (t.iy.1 : ℝ) * tileSide 2 p m t.a.1 + tileSide 2 p m t.a.1 ≤ 1
              linarith [hval.2])⟩
      · have hj1 : j = 1 := by fin_cases j <;> simp_all
        subst hj1
        exact ⟨h1.1, by linarith [h1.2]⟩

lemma tile_image_eq_axisCube {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ}
    (t : Tile d p m) (hd : d = 1 ∨ d = 2) (hp : 1 < p) (T : Homothety d) :
    let low : Euc d :=
      if d = 1 then
        fun _ => T.b 0 + T.L * (if t.a.1 < m then bandPt p (t.a.1 + 1) else 0)
      else
        fun j => T.b j + T.L * ((if j.1 = 0 then (t.ix.1 : ℝ) else (t.iy.1 : ℝ)) * tileSide d p m t.a.1)
    t.image T = axisCube low (t.scaledSide T) := by
  intro low
  unfold Tile.image Tile.scaledSide
  rw [tile_toSet_eq_axisCube t hd hp, homothety_image_axisCube]
  congr 1
  ext j
  rcases hd with rfl | rfl
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj; simp [Homothety.apply, low]
  · simp [Homothety.apply, low]

lemma tile_toSet_subset_bandSet {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ}
    (t : Tile d p m) (hd : d = 1 ∨ d = 2) (_hp : 1 < p) :
    t.toSet ⊆ bandSet d p m t.a.1 := by
  rcases hd with rfl | rfl
  · simp [Tile.toSet]
  · intro x hx
    simp only [Tile.toSet, OfNat.ofNat_ne_one, ↓reduceIte, Set.mem_ofPred_eq] at hx
    refine ⟨hx.1, ?_⟩
    have hval := t.hvalid
    simp only [TileValid, OfNat.ofNat_ne_one, ↓reduceIte] at hval
    by_cases ha : t.a.1 < m
    · simp only [bandInterval, ha, ↓reduceIte, Set.mem_Ioo] at hval ⊢
      exact ⟨lt_of_le_of_lt hval.1.1 hx.2.1, lt_of_lt_of_le hx.2.2.1 hval.1.2⟩
    · simp only [bandInterval, ha, ↓reduceIte, Set.mem_Ioo] at hval ⊢
      have h0 : t.ix.1 = 0 := hval.1
      rw [h0] at hx
      simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, tileSide, OfNat.ofNat_ne_one,
        ha, ↓reduceIte] at hx
      exact ⟨hx.2.1, hx.2.2.1⟩

lemma tile_toSet_subset_unitCube {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ}
    (t : Tile d p m) (hd : d = 1 ∨ d = 2) (hp : 1 < p) :
    t.toSet ⊆ unitCube d :=
  fun _ hx => (tile_toSet_subset_bandSet t hd hp hx).1

/-! ### 3. Dyadic Cells, Grid Hyperplanes, and Exact Parent Balance -/

/-- Open dyadic cell at scale `2^{-e}` with lower integer corner `idx : Fin d → ℕ`. -/
def dyadicCell (d e : ℕ) (idx : Fin d → ℕ) : Set (Euc d) :=
  axisCube (fun j => (idx j : ℝ) * (2 : ℝ) ^ (-(e : ℤ))) ((2 : ℝ) ^ (-(e : ℤ)))

lemma isOpen_dyadicCell (d e : ℕ) (idx : Fin d → ℕ) : IsOpen (dyadicCell d e idx) :=
  isOpen_axisCube _ _

lemma volume_dyadicCell (d e : ℕ) (idx : Fin d → ℕ) :
    volume (dyadicCell d e idx) = ENNReal.ofReal (((2 : ℝ) ^ (-(e : ℤ))) ^ d) :=
  volume_axisCube _ (by positivity)

lemma dyadicCell_nonempty (d e : ℕ) (idx : Fin d → ℕ) :
    (dyadicCell d e idx).Nonempty := by
  refine ⟨fun j => ((idx j : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(e : ℤ)), ?_⟩
  simp only [dyadicCell, axisCube, Set.mem_univ_pi, Set.mem_Ioo]
  intro j
  have : (0 : ℝ) < (2 : ℝ) ^ (-(e : ℤ)) := by positivity
  constructor <;> nlinarith

lemma dyadicCell_subset_unitCube {d e : ℕ} {idx : Fin d → ℕ}
    (hidx : ∀ j, idx j < 2 ^ e) : dyadicCell d e idx ⊆ unitCube d := by
  intro x hx
  simp only [dyadicCell, axisCube, unitCube, Set.mem_univ_pi, Set.mem_Ioo] at hx ⊢
  intro j
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(e : ℤ)) := by positivity
  have hj := hx j
  have hle : ((idx j : ℝ) + 1) ≤ (2 : ℝ) ^ e := by
    exact_mod_cast Nat.succ_le_of_lt (hidx j)
  constructor
  · have hnn : (0 : ℝ) ≤ (idx j : ℝ) * (2 : ℝ) ^ (-(e : ℤ)) := by positivity
    linarith [hj.1]
  · calc x j < (idx j : ℝ) * (2 : ℝ) ^ (-(e : ℤ)) + (2 : ℝ) ^ (-(e : ℤ)) := hj.2
      _ = ((idx j : ℝ) + 1) * (2 : ℝ) ^ (-(e : ℤ)) := by ring
      _ ≤ (2 : ℝ) ^ e * (2 : ℝ) ^ (-(e : ℤ)) := by gcongr
      _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp

lemma gridCoord_eq_of_mem_dyadicCell {d e : ℕ} {idx : Fin d → ℕ}
    (hidx : ∀ j, idx j < 2 ^ e) {x : Euc d} (hx : x ∈ dyadicCell d e idx) (j : Fin d) :
    gridCoord e (x j) = idx j := by
  simp only [dyadicCell, axisCube, Set.mem_univ_pi, Set.mem_Ioo] at hx
  have hj := hx j
  have hpow : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hinv : (2 : ℝ) ^ (-(e : ℤ)) * (2 : ℝ) ^ e = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
  have hlo : (idx j : ℝ) < x j * (2 : ℝ) ^ e := by
    have := mul_lt_mul_of_pos_right hj.1 hpow
    rwa [mul_assoc, hinv, mul_one] at this
  have hhi : x j * (2 : ℝ) ^ e < (idx j : ℝ) + 1 := by
    have := mul_lt_mul_of_pos_right hj.2 hpow
    rwa [add_mul, mul_assoc, hinv, mul_one] at this
  have hfl : ⌊x j * (2 : ℝ) ^ e⌋ = (idx j : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨le_of_lt hlo, by exact_mod_cast hhi⟩
  unfold gridCoord
  rw [hfl]
  simp only [Int.toNat_natCast]
  exact Nat.min_eq_left (by have := hidx j; omega)

lemma pairwise_disjoint_dyadicCell (d e : ℕ) :
    Pairwise (fun idx₁ idx₂ : Fin d → Fin (2 ^ e) =>
      Disjoint (dyadicCell d e (fun j => (idx₁ j).1)) (dyadicCell d e (fun j => (idx₂ j).1))) := by
  intro idx₁ idx₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have heq : idx₁ = idx₂ := by
    ext j
    have h1 := gridCoord_eq_of_mem_dyadicCell (fun k => (idx₁ k).2) hx₁ j
    have h2 := gridCoord_eq_of_mem_dyadicCell (fun k => (idx₂ k).2) hx₂ j
    omega
  exact hne heq

lemma measurableSet_bandInterval (p : ℝ) (m a : ℕ) : MeasurableSet (bandInterval p m a) := by
  unfold bandInterval; split_ifs <;> exact measurableSet_Ioo

lemma measurableSet_bandSet {d : ℕ} [NeZero d] (p : ℝ) (m a : ℕ) :
    MeasurableSet (bandSet d p m a) :=
  (isOpen_unitCube d).measurableSet.inter ((measurable_pi_apply 0) (measurableSet_bandInterval p m a))

lemma ae_eq_of_subset_diff_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U S : Set α} (hsub : U ⊆ S) (hnull : μ (S \ U) = 0) :
    U =ᵐ[μ] S :=
  ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hnull⟩

lemma volume_coord_eq_const {d : ℕ} (j : Fin d) (c : ℝ) :
    volume {x : Euc d | x j = c} = 0 := by
  have hsub : {x : Euc d | x j = c} =
      Set.pi Set.univ (fun i : Fin d => if i = j then {c} else Set.univ) := by
    ext x; simp
  rw [hsub, MeasureTheory.volume_pi_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp

lemma volume_not_offGridLines (d : ℕ) (p : ℝ) (m P0 k : ℕ) :
    volume {x : Euc d | ¬ OffGridLines d p m P0 k x} = 0 := by
  have hsub : {x : Euc d | ¬ OffGridLines d p m P0 k x} =
      ⋃ (j : Fin d) (r : ℤ), {x : Euc d | x j = (r : ℝ) * meshRho p m P0 k} := by
    ext x; simp [OffGridLines]
  rw [hsub]
  exact measure_iUnion_null fun j => measure_iUnion_null fun r => volume_coord_eq_const j _

lemma mem_dyadicCell_of_offGrid {d : ℕ} (e : ℕ) {x : Euc d} (hx : x ∈ unitCube d)
    (hoff : ∀ (j : Fin d) (r : ℤ), x j ≠ (r : ℝ) * (2 : ℝ) ^ (-(e : ℤ))) :
    ∃ idx : Fin d → Fin (2 ^ e), x ∈ dyadicCell d e (fun j => (idx j).1) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hinv : (2 : ℝ) ^ (-(e : ℤ)) * (2 : ℝ) ^ e = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
  have hlt : ∀ j : Fin d, gridCoord e (x j) < 2 ^ e := by
    intro j; unfold gridCoord; have : 0 < 2 ^ e := Nat.two_pow_pos e; omega
  refine ⟨fun j => ⟨gridCoord e (x j), hlt j⟩, ?_⟩
  simp only [dyadicCell, axisCube, Set.mem_univ_pi, Set.mem_Ioo]
  intro j
  have hxj := hx j (Set.mem_univ j)
  simp only [Set.mem_Ioo] at hxj
  have hnn : 0 ≤ x j * (2 : ℝ) ^ e := mul_nonneg (le_of_lt hxj.1) (le_of_lt hpow)
  have htop : x j * (2 : ℝ) ^ e < (2 ^ e : ℕ) := by
    push_cast; nlinarith [hxj.2]
  have hfl_nn : 0 ≤ ⌊x j * (2 : ℝ) ^ e⌋ := Int.floor_nonneg.mpr hnn
  have hfl_lt : ⌊x j * (2 : ℝ) ^ e⌋ < (2 ^ e : ℕ) := Int.floor_lt.mpr htop
  have hgc : (gridCoord e (x j) : ℝ) = (⌊x j * (2 : ℝ) ^ e⌋ : ℝ) := by
    unfold gridCoord
    have htonat_lt : Int.toNat ⌊x j * (2 : ℝ) ^ e⌋ < 2 ^ e := by omega
    rw [Nat.min_eq_left (by omega)]
    exact_mod_cast Int.toNat_of_nonneg hfl_nn
  rw [hgc]
  have hle1 : (⌊x j * (2 : ℝ) ^ e⌋ : ℝ) ≤ x j * (2 : ℝ) ^ e := Int.floor_le _
  have hlt2 : x j * (2 : ℝ) ^ e < (⌊x j * (2 : ℝ) ^ e⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hne := hoff j ⌊x j * (2 : ℝ) ^ e⌋
  have hmul1 : (⌊x j * (2 : ℝ) ^ e⌋ : ℝ) * (2 : ℝ) ^ (-(e : ℤ)) ≤ x j := by
    have := mul_le_mul_of_nonneg_right hle1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(e : ℤ)))
    rwa [mul_assoc, mul_comm ((2 : ℝ) ^ e), hinv, mul_one] at this
  have hmul2 : x j < (⌊x j * (2 : ℝ) ^ e⌋ : ℝ) * (2 : ℝ) ^ (-(e : ℤ)) + (2 : ℝ) ^ (-(e : ℤ)) := by
    have := mul_lt_mul_of_pos_right hlt2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(e : ℤ)))
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ e), hinv, mul_one, add_mul, one_mul] at this
    exact this
  exact ⟨lt_of_le_of_ne hmul1 hne.symm, hmul2⟩

lemma dyadicCell_subcell_subset {d e₁ e₂ : ℕ} (he : e₁ ≤ e₂) (pidx : Fin d → ℕ)
    (c : Fin d → Fin (2 ^ (e₂ - e₁))) :
    dyadicCell d e₂ (fun j => pidx j * 2 ^ (e₂ - e₁) + (c j).1) ⊆ dyadicCell d e₁ pidx := by
  intro x hx
  simp only [dyadicCell, axisCube, Set.mem_univ_pi, Set.mem_Ioo] at hx ⊢
  intro j
  have hs_eq : e₁ + (e₂ - e₁) = e₂ := Nat.add_sub_cancel' he
  have hpow_eq : (2 : ℝ) ^ (-(e₁ : ℤ)) = (2 ^ (e₂ - e₁) : ℕ) * (2 : ℝ) ^ (-(e₂ : ℤ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  have hj := hx j
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(e₂ : ℤ)) := by positivity
  have hcle : ((c j).1 : ℝ) + 1 ≤ (2 ^ (e₂ - e₁) : ℕ) := by
    exact_mod_cast Nat.succ_le_of_lt (c j).2
  constructor
  · calc (pidx j : ℝ) * (2 : ℝ) ^ (-(e₁ : ℤ))
        = (pidx j : ℝ) * ((2 ^ (e₂ - e₁) : ℕ) * (2 : ℝ) ^ (-(e₂ : ℤ))) := by rw [hpow_eq]
      _ ≤ ((pidx j * 2 ^ (e₂ - e₁) + (c j).1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(e₂ : ℤ)) := by
          push_cast; nlinarith
      _ < x j := hj.1
  · calc x j < ((pidx j * 2 ^ (e₂ - e₁) + (c j).1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(e₂ : ℤ)) +
          (2 : ℝ) ^ (-(e₂ : ℤ)) := hj.2
      _ = ((pidx j : ℝ) * (2 ^ (e₂ - e₁) : ℕ) + (((c j).1 : ℝ) + 1)) * (2 : ℝ) ^ (-(e₂ : ℤ)) := by
          push_cast; ring
      _ ≤ ((pidx j : ℝ) * (2 ^ (e₂ - e₁) : ℕ) + (2 ^ (e₂ - e₁) : ℕ)) * (2 : ℝ) ^ (-(e₂ : ℤ)) := by
          gcongr
      _ = (pidx j : ℝ) * (2 : ℝ) ^ (-(e₁ : ℤ)) + (2 : ℝ) ^ (-(e₁ : ℤ)) := by
          rw [hpow_eq]; ring

lemma dyadicCell_subdivide_ae {d e₁ e₂ : ℕ} (he : e₁ ≤ e₂) (pidx : Fin d → ℕ)
    (hpidx : ∀ j, pidx j < 2 ^ e₁) :
    let s := e₂ - e₁
    volume (dyadicCell d e₁ pidx \
      ⋃ (c : Fin d → Fin (2 ^ s)),
        dyadicCell d e₂ (fun j => pidx j * 2 ^ s + (c j).1)) = 0 := by
  intro s
  have hsub : dyadicCell d e₁ pidx \
      ⋃ (c : Fin d → Fin (2 ^ s)),
        dyadicCell d e₂ (fun j => pidx j * 2 ^ s + (c j).1) ⊆
      ⋃ (j : Fin d) (r : ℤ), {x : Euc d | x j = (r : ℝ) * (2 : ℝ) ^ (-(e₂ : ℤ))} := by
    intro x ⟨hx, hnot⟩
    by_contra hoff
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hoff
    obtain ⟨idx, hidx⟩ := mem_dyadicCell_of_offGrid e₂ (dyadicCell_subset_unitCube hpidx hx) hoff
    have hdiv : ∀ j, (idx j).1 / 2 ^ s = pidx j := by
      intro j
      have hx1 := hx j (Set.mem_univ j)
      have hx2 := hidx j (Set.mem_univ j)
      simp only [Set.mem_Ioo] at hx1 hx2
      have hs_eq : e₁ + s = e₂ := Nat.add_sub_cancel' he
      have hpow_eq : (2 : ℝ) ^ (-(e₁ : ℤ)) = (2 ^ s : ℕ) * (2 : ℝ) ^ (-(e₂ : ℤ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(e₂ : ℤ)) := by positivity
      have hlo : (pidx j * 2 ^ s : ℝ) < ((idx j).1 : ℝ) + 1 := by
        have h1 : (pidx j : ℝ) * ((2 ^ s : ℕ) * (2 : ℝ) ^ (-(e₂ : ℤ))) <
            (((idx j).1 : ℝ) + 1) * (2 : ℝ) ^ (-(e₂ : ℤ)) := by
          calc (pidx j : ℝ) * ((2 ^ s : ℕ) * (2 : ℝ) ^ (-(e₂ : ℤ)))
              = (pidx j : ℝ) * (2 : ℝ) ^ (-(e₁ : ℤ)) := by rw [← hpow_eq]
            _ < x j := hx1.1
            _ < ((idx j).1 : ℝ) * (2 : ℝ) ^ (-(e₂ : ℤ)) + (2 : ℝ) ^ (-(e₂ : ℤ)) := hx2.2
            _ = (((idx j).1 : ℝ) + 1) * (2 : ℝ) ^ (-(e₂ : ℤ)) := by ring
        rw [← mul_assoc] at h1
        have := lt_of_mul_lt_mul_right h1 (le_of_lt hpos2)
        push_cast at this ⊢; exact this
      have hhi : ((idx j).1 : ℝ) < ((pidx j + 1) * 2 ^ s : ℝ) := by
        have h2 : ((idx j).1 : ℝ) * (2 : ℝ) ^ (-(e₂ : ℤ)) <
            ((pidx j + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) * (2 : ℝ) ^ (-(e₂ : ℤ))) := by
          calc ((idx j).1 : ℝ) * (2 : ℝ) ^ (-(e₂ : ℤ))
              < x j := hx2.1
            _ < (pidx j : ℝ) * (2 : ℝ) ^ (-(e₁ : ℤ)) + (2 : ℝ) ^ (-(e₁ : ℤ)) := hx1.2
            _ = ((pidx j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(e₁ : ℤ)) := by push_cast; ring
            _ = ((pidx j + 1 : ℕ) : ℝ) * ((2 ^ s : ℕ) * (2 : ℝ) ^ (-(e₂ : ℤ))) := by rw [hpow_eq]
        rw [← mul_assoc] at h2
        have := lt_of_mul_lt_mul_right h2 (le_of_lt hpos2)
        push_cast at this ⊢; exact this
      have hloN : pidx j * 2 ^ s ≤ (idx j).1 := by
        have : pidx j * 2 ^ s < (idx j).1 + 1 := by exact_mod_cast hlo
        omega
      have hhiN : (idx j).1 < (pidx j + 1) * 2 ^ s := by exact_mod_cast hhi
      have hpos_s : 0 < 2 ^ s := by positivity
      have h1 : pidx j ≤ (idx j).1 / 2 ^ s := (Nat.le_div_iff_mul_le hpos_s).mpr hloN
      have h2 : (idx j).1 / 2 ^ s < pidx j + 1 := (Nat.div_lt_iff_lt_mul hpos_s).mpr hhiN
      omega
    apply hnot
    refine Set.mem_iUnion.mpr ⟨fun j => ⟨(idx j).1 % 2 ^ s, Nat.mod_lt _ (by positivity)⟩, ?_⟩
    convert hidx using 2
    ext j
    have hq := hdiv j
    have := Nat.div_add_mod (idx j).1 (2 ^ s)
    rw [hq, Nat.mul_comm] at this
    exact this
  exact measure_mono_null hsub (measure_iUnion_null fun j => measure_iUnion_null fun r => volume_coord_eq_const j _)

lemma band_of_dyadicCell_rho0 {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m : ℕ}
    (idx : Fin d → ℕ) (hidx : ∀ j, idx j < 2 ^ bandExp p m) :
    ∃ a ≤ m, dyadicCell d (bandExp p m) idx ⊆ bandSet d p m a := by
  have hmult : ∀ a ≤ m, ∃ N : ℕ, bandPt p a = (N : ℝ) * bandPt p m := by
    intro a ham
    refine ⟨2 ^ (bandExp p m - bandExp p a), ?_⟩
    unfold bandPt
    have hle : bandExp p a ≤ bandExp p m := bandExp_mono hp ham
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  by_cases h0 : idx 0 = 0
  · refine ⟨m, le_rfl, fun x hx => ⟨dyadicCell_subset_unitCube hidx hx, ?_⟩⟩
    simp only [bandInterval, lt_irrefl, ↓reduceIte, Set.mem_Ioo]
    have hx0 := hx 0 (Set.mem_univ 0)
    simp only [Set.mem_Ioo, h0, Nat.cast_zero, zero_mul, zero_add] at hx0
    simpa [bandPt] using hx0
  · have hge_tm : bandPt p m ≤ (idx 0 : ℝ) * bandPt p m := by
      have h1 : (1 : ℝ) ≤ (idx 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      nlinarith [bandPt_pos p m]
    have hS : (Finset.filter (fun a => (idx 0 : ℝ) * bandPt p m < bandPt p a)
        (Finset.range (m + 1))).Nonempty := by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), ?_⟩⟩
      rw [bandPt_zero]
      have hlt : (idx 0 : ℝ) < (2 : ℝ) ^ bandExp p m := by exact_mod_cast hidx 0
      have hinv : (2 : ℝ) ^ bandExp p m * bandPt p m = 1 := by
        unfold bandPt; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
      nlinarith [bandPt_pos p m]
    let a := (Finset.filter (fun a => (idx 0 : ℝ) * bandPt p m < bandPt p a)
      (Finset.range (m + 1))).max' hS
    have ha_mem := Finset.max'_mem _ hS
    rw [Finset.mem_filter, Finset.mem_range] at ha_mem
    have hlt_a : (idx 0 : ℝ) * bandPt p m < bandPt p a := ha_mem.2
    have ham : a ≤ m := by omega
    have ham_lt : a < m := by
      by_contra hge
      have ha_eq : a = m := by omega
      rw [ha_eq] at hlt_a
      linarith
    have hge_next : bandPt p (a + 1) ≤ (idx 0 : ℝ) * bandPt p m := by
      by_contra hlt
      push Not at hlt
      have hmem' : a + 1 ∈ Finset.filter (fun a => (idx 0 : ℝ) * bandPt p m < bandPt p a)
          (Finset.range (m + 1)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩
      have := Finset.le_max' _ _ hmem'
      omega
    refine ⟨a, ham, fun x hx => ⟨dyadicCell_subset_unitCube hidx hx, ?_⟩⟩
    simp only [bandInterval, ham_lt, ↓reduceIte, Set.mem_Ioo]
    have hx0 := hx 0 (Set.mem_univ 0)
    simp only [Set.mem_Ioo] at hx0
    obtain ⟨Na, hNa⟩ := hmult a ham
    have hidx_lt_Na : idx 0 < Na := by
      rw [hNa] at hlt_a
      exact_mod_cast lt_of_mul_lt_mul_right hlt_a (le_of_lt (bandPt_pos p m))
    have hidx1_le_Na : ((idx 0 : ℝ) + 1) ≤ (Na : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hidx_lt_Na
    constructor
    · exact lt_of_le_of_lt hge_next (by simpa [bandPt] using hx0.1)
    · calc x 0 < (idx 0 : ℝ) * (2 : ℝ) ^ (-(bandExp p m : ℤ)) + (2 : ℝ) ^ (-(bandExp p m : ℤ)) := hx0.2
        _ = ((idx 0 : ℝ) + 1) * bandPt p m := by unfold bandPt; ring
        _ ≤ (Na : ℝ) * bandPt p m := mul_le_mul_of_nonneg_right hidx1_le_Na (le_of_lt (bandPt_pos p m))
        _ = bandPt p a := hNa.symm

lemma bandSet_disjoint {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m a b : ℕ}
    (ha : a ≤ m) (hb : b ≤ m) (hab : a ≠ b) :
    Disjoint (bandSet d p m a) (bandSet d p m b) := by
  wlog hlt : a < b generalizing a b
  · exact (this hb ha hab.symm (by omega)).symm
  rw [Set.disjoint_left]
  intro x hxa hxb
  have hxa0 := hxa.2
  have hxb0 := hxb.2
  have ham : a < m := by omega
  simp only [bandInterval, ham, ↓reduceIte, Set.mem_Ioo] at hxa0
  have hle : bandPt p b ≤ bandPt p (a + 1) := bandPt_antitone hp (by omega)
  by_cases hbm : b < m
  · simp only [bandInterval, hbm, ↓reduceIte, Set.mem_Ioo] at hxb0; linarith
  · have hbe : b = m := by omega
    subst hbe
    simp only [bandInterval, lt_irrefl, ↓reduceIte, Set.mem_Ioo] at hxb0; linarith

lemma nat_find_bandSet {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m a : ℕ}
    (ha : a ≤ m) {x : Euc d} (hx : x ∈ bandSet d p m a)
    (h : ∃ b ≤ m, x ∈ bandSet d p m b) :
    Nat.find h = a := by
  have hspec := Nat.find_spec h
  by_contra hne
  exact Set.disjoint_left.mp (bandSet_disjoint hp hspec.1 ha hne) hspec.2 hx

lemma densityF_nonneg {d : ℕ} [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) (k : ℕ) (x : Euc d) :
    0 ≤ densityF d p m P0 ω k x := by
  induction k with
  | zero =>
    unfold densityF profileW
    split_ifs <;> positivity
  | succ k ih =>
    unfold densityF
    split_ifs <;> linarith

lemma densityF_on_band_le {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m P0 : ℕ}
    (ω : StageSampleSpace d p m P0) {a : ℕ} (ha : a ≤ m) {x : Euc d}
    (hx : x ∈ bandSet d p m a) :
    ∀ k ≤ a, densityF d p m P0 ω k x = (2 : ℝ) ^ a := by
  intro k hka
  induction k with
  | zero =>
    unfold densityF profileW
    have hex : ∃ b ≤ m, x ∈ bandSet d p m b := ⟨a, ha, hx⟩
    simp only [hex, ↓reduceDIte, nat_find_bandSet hp ha hx hex]
  | succ k ih =>
    unfold densityF
    have hkm : k < m := by omega
    have hex : ∃ b ≤ m, x ∈ bandSet d p m b := ⟨a, ha, hx⟩
    simp only [hkm, hex, ↓reduceDIte, nat_find_bandSet hp ha hx hex, hka, ↓reduceIte]
    exact ih (by omega)

lemma densityF_zero_or_pow {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m P0 : ℕ}
    (ω : StageSampleSpace d p m P0) {a : ℕ} (ha : a ≤ m) {x : Euc d}
    (hx : x ∈ bandSet d p m a) :
    ∀ k ≤ m, densityF d p m P0 ω k x = 0 ∨ densityF d p m P0 ω k x = (2 : ℝ) ^ max a k := by
  intro k hkm
  induction k with
  | zero =>
    right
    simpa using densityF_on_band_le hp ω ha hx 0 (Nat.zero_le a)
  | succ k ih =>
    by_cases hka : k + 1 ≤ a
    · right
      have hmax : max a (k + 1) = a := Nat.max_eq_left hka
      rw [hmax]
      exact densityF_on_band_le hp ω ha hx (k + 1) hka
    · have hkm' : k < m := by omega
      have hmax_k : max a k = k := Nat.max_eq_right (by omega)
      have hmax_k1 : max a (k + 1) = k + 1 := Nat.max_eq_right (by omega)
      unfold densityF
      have hex : ∃ b ≤ m, x ∈ bandSet d p m b := ⟨a, ha, hx⟩
      simp only [hkm', hex, ↓reduceDIte, nat_find_bandSet hp ha hx hex, hka, ↓reduceIte]
      split_ifs
      · rcases ih (by omega) with h0 | hpow
        · left; simp [h0]
        · right; rw [hpow, hmax_k, hmax_k1, pow_succ']
      · left; rfl

lemma densityF_pos_iff_eq_pow {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m P0 : ℕ}
    (ω : StageSampleSpace d p m P0) {a : ℕ} (ha : a ≤ m) {x : Euc d}
    (hx : x ∈ bandSet d p m a) {k : ℕ} (hkm : k ≤ m) :
    0 < densityF d p m P0 ω k x ↔ densityF d p m P0 ω k x = (2 : ℝ) ^ max a k := by
  rcases densityF_zero_or_pow hp ω ha hx k hkm with h0 | hpow
  · rw [h0]
    constructor
    · intro h; linarith
    · intro h
      have : (0 : ℝ) < (2 : ℝ) ^ max a k := by positivity
      linarith
  · rw [hpow]
    exact ⟨fun _ => rfl, fun _ => by positivity⟩

lemma densityF_const_on_dyadicCell {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m P0 : ℕ}
    (ω : StageSampleSpace d p m P0) :
    ∀ (k : ℕ), k ≤ m →
    ∀ (idx : Fin d → ℕ), (∀ j, idx j < 2 ^ rhoExp p m P0 k) →
    ∃ v : ℝ, ∀ x ∈ dyadicCell d (rhoExp p m P0 k) idx,
      densityF d p m P0 ω k x = v := by
  intro k hk
  induction k with
  | zero =>
    intro idx hidx
    rw [rhoExp_zero] at hidx ⊢
    obtain ⟨a, ham, hsub⟩ := band_of_dyadicCell_rho0 hp idx hidx
    refine ⟨(2 : ℝ) ^ a, fun x hx => ?_⟩
    exact densityF_on_band_le hp ω ham (hsub hx) 0 (Nat.zero_le a)
  | succ k ih =>
    intro idx hidx
    have hkm : k ≤ m := by omega
    have hle : rhoExp p m P0 k ≤ rhoExp p m P0 (k + 1) := rhoExp_mono p m P0 (Nat.le_succ k)
    let s := rhoExp p m P0 (k + 1) - rhoExp p m P0 k
    let pidx : Fin d → ℕ := fun j => idx j / 2 ^ s
    have hpidx : ∀ j, pidx j < 2 ^ rhoExp p m P0 k := by
      intro j
      have hs_eq : rhoExp p m P0 k + s = rhoExp p m P0 (k + 1) := Nat.add_sub_cancel' hle
      have hpow : 2 ^ rhoExp p m P0 (k + 1) = 2 ^ rhoExp p m P0 k * 2 ^ s := by
        rw [← pow_add, hs_eq]
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow]; exact hidx j)
    have hsub_par : dyadicCell d (rhoExp p m P0 (k + 1)) idx ⊆
        dyadicCell d (rhoExp p m P0 k) pidx := by
      have hEq : idx = fun j => pidx j * 2 ^ s + (idx j % 2 ^ s) := by
        ext j; simp only [pidx]
        linarith [Nat.div_add_mod (idx j) (2 ^ s), Nat.mul_comm (2 ^ s) (idx j / 2 ^ s)]
      have hc := dyadicCell_subcell_subset (d := d) hle pidx
        (fun j => ⟨idx j % 2 ^ s, Nat.mod_lt _ (by positivity)⟩)
      simpa [← hEq, s] using hc
    have hle0 : rhoExp p m P0 0 ≤ rhoExp p m P0 (k + 1) := rhoExp_mono p m P0 (Nat.zero_le _)
    let s0 := rhoExp p m P0 (k + 1) - rhoExp p m P0 0
    let idx0 : Fin d → ℕ := fun j => idx j / 2 ^ s0
    have hidx0 : ∀ j, idx0 j < 2 ^ bandExp p m := by
      intro j
      have hs0 : bandExp p m + s0 = rhoExp p m P0 (k + 1) := by
        rw [← rhoExp_zero p m P0]; exact Nat.add_sub_cancel' hle0
      have hpow : 2 ^ rhoExp p m P0 (k + 1) = 2 ^ bandExp p m * 2 ^ s0 := by
        rw [← pow_add, hs0]
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow]; exact hidx j)
    have hsub0 : dyadicCell d (rhoExp p m P0 (k + 1)) idx ⊆ dyadicCell d (bandExp p m) idx0 := by
      have hEq : idx = fun j => idx0 j * 2 ^ s0 + (idx j % 2 ^ s0) := by
        ext j; simp only [idx0]
        linarith [Nat.div_add_mod (idx j) (2 ^ s0), Nat.mul_comm (2 ^ s0) (idx j / 2 ^ s0)]
      have hc := dyadicCell_subcell_subset (d := d) hle0 idx0
        (fun j => ⟨idx j % 2 ^ s0, Nat.mod_lt _ (by positivity)⟩)
      rw [← hEq] at hc
      simpa only [rhoExp_zero] using hc
    obtain ⟨a, ham, hband⟩ := band_of_dyadicCell_rho0 hp idx0 hidx0
    obtain ⟨v_prev, hv_prev⟩ := ih hkm pidx hpidx
    obtain ⟨x_ref, hx_ref⟩ := dyadicCell_nonempty d (rhoExp p m P0 (k + 1)) idx
    have hk_lt : k < m := by omega
    have hbit_const : ∀ x ∈ dyadicCell d (rhoExp p m P0 (k + 1)) idx,
        bitAt d p m P0 ω ⟨k, hk_lt⟩ x = bitAt d p m P0 ω ⟨k, hk_lt⟩ x_ref := by
      intro x hx
      unfold bitAt parentIdx localWordAndPos
      have hgc_k : ∀ j, gridCoord (rhoExp p m P0 k) (x j) =
          gridCoord (rhoExp p m P0 k) (x_ref j) := by
        intro j
        rw [gridCoord_eq_of_mem_dyadicCell hpidx (hsub_par hx) j,
            gridCoord_eq_of_mem_dyadicCell hpidx (hsub_par hx_ref) j]
      have hgc_k1 : ∀ j, gridCoord (rhoExp p m P0 (k + 1)) (x j) =
          gridCoord (rhoExp p m P0 (k + 1)) (x_ref j) := by
        intro j
        rw [gridCoord_eq_of_mem_dyadicCell hidx hx j,
            gridCoord_eq_of_mem_dyadicCell hidx hx_ref j]
      simp [hgc_k, hgc_k1]
    refine ⟨densityF d p m P0 ω (k + 1) x_ref, fun x hx => ?_⟩
    unfold densityF
    have hmem_x : x ∈ bandSet d p m a := hband (hsub0 hx)
    have hmem_r : x_ref ∈ bandSet d p m a := hband (hsub0 hx_ref)
    have hex_x : ∃ b ≤ m, x ∈ bandSet d p m b := ⟨a, ham, hmem_x⟩
    have hex_r : ∃ b ≤ m, x_ref ∈ bandSet d p m b := ⟨a, ham, hmem_r⟩
    simp only [hk_lt, hex_x, hex_r, ↓reduceDIte]
    rw [nat_find_bandSet hp ham hmem_x hex_x, nat_find_bandSet hp ham hmem_r hex_r,
        hbit_const x hx, hv_prev x (hsub_par hx), hv_prev x_ref (hsub_par hx_ref)]

lemma measurable_densityF {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m P0 : ℕ}
    (ω : StageSampleSpace d p m P0) (k : ℕ) (_hk : k ≤ m) :
    Measurable (densityF d p m P0 ω k) := by
  have hband_meas : ∀ a, MeasurableSet (bandSet d p m a) := measurableSet_bandSet p m
  have hW_meas : Measurable (profileW d p m) := by
    have hEq : profileW d p m =
        fun x => ∑ a ∈ Finset.range (m + 1), (bandSet d p m a).indicator (fun _ => (2 : ℝ) ^ a) x := by
      ext x
      unfold profileW
      by_cases h : ∃ a ≤ m, x ∈ bandSet d p m a
      · simp only [h, ↓reduceDIte]
        have ha : Nat.find h ≤ m := (Nat.find_spec h).1
        have hmem : x ∈ bandSet d p m (Nat.find h) := (Nat.find_spec h).2
        rw [Finset.sum_eq_single (Nat.find h)]
        · rw [Set.indicator_of_mem hmem]
        · intro b hb hne
          rw [Set.indicator_of_notMem]
          intro hbm
          exact Set.disjoint_left.mp (bandSet_disjoint hp (Finset.mem_range_succ_iff.mp hb) ha hne)
            hbm hmem
        · intro hnot; exact absurd (Finset.mem_range_succ_iff.mpr ha) hnot
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_zero]
        intro b hb
        rw [Set.indicator_of_notMem]
        intro hbm
        exact h ⟨b, Finset.mem_range_succ_iff.mp hb, hbm⟩
    rw [hEq]
    exact Finset.measurable_sum _ fun a _ => measurable_const.indicator (hband_meas a)
  have hgc_meas : ∀ e, Measurable (fun t : ℝ => gridCoord e t) := fun e => by
    unfold gridCoord
    have hfl : Measurable (fun t : ℝ => ⌊t * (2 : ℝ) ^ e⌋) :=
      Int.floor_mono.measurable.comp (measurable_id.mul_const _)
    exact ((measurable_of_countable Int.toNat).comp hfl).min measurable_const
  have hbit_meas : ∀ (j : Fin m), Measurable (fun x : Euc d => bitAt d p m P0 ω j x) := fun j => by
    have hcoord : ∀ (e : ℕ) (i : Fin d), Measurable (fun x : Euc d => gridCoord e (x i)) :=
      fun e i => (hgc_meas e).comp (measurable_pi_apply i)
    let proj : Euc d → (Fin d → ℕ) × (Fin d → ℕ) :=
      fun x => (fun i => gridCoord (rhoExp p m P0 (j.1 + 1 - 1)) (x i),
                fun i => gridCoord (rhoExp p m P0 (j.1 + 1)) (x i))
    have hproj1 : Measurable (fun x : Euc d => fun i : Fin d =>
        gridCoord (rhoExp p m P0 (j.1 + 1 - 1)) (x i)) :=
      measurable_pi_iff.mpr (fun i => hcoord (rhoExp p m P0 (j.1 + 1 - 1)) i)
    have hproj2 : Measurable (fun x : Euc d => fun i : Fin d =>
        gridCoord (rhoExp p m P0 (j.1 + 1)) (x i)) :=
      measurable_pi_iff.mpr (fun i => hcoord (rhoExp p m P0 (j.1 + 1)) i)
    have hproj : Measurable proj := hproj1.prodMk hproj2
    let f_bit : (Fin d → ℕ) × (Fin d → ℕ) → Bool := fun p_in =>
      let pid : Fin (numParents d p m P0 (j.1 + 1)) :=
        let e := rhoExp p m P0 (j.1 + 1 - 1)
        let M := 2 ^ e
        if hd : d = 1 then
          ⟨min (p_in.1 0) (M - 1), by
            have hpos : 0 < M := Nat.two_pow_pos e
            calc min (p_in.1 0) (M - 1) < M := by omega
              _ = numParents d p m P0 (j.1 + 1) := by simp [numParents, hd, M, e]⟩
        else
          let i0 := p_in.1 0
          let i1 := if h1 : 1 < d then p_in.1 ⟨1, h1⟩ else 0
          ⟨(i0 * M + i1) % numParents d p m P0 (j.1 + 1),
            Nat.mod_lt _ (by unfold numParents; positivity)⟩
      let wp : Fin (wordsPerParent d p m P0 (j.1 + 1)) × Fin 4 :=
        let s := subdivExp p m P0 (j.1 + 1)
        let c0 := p_in.2 0 % (2 ^ s)
        if d = 1 then
          (⟨(c0 / 4) % wordsPerParent d p m P0 (j.1 + 1),
            Nat.mod_lt _ (by unfold wordsPerParent; positivity)⟩,
           ⟨c0 % 4, Nat.mod_lt _ (by decide)⟩)
        else
          let c1 := if h1 : 1 < d then p_in.2 ⟨1, h1⟩ % (2 ^ s) else 0
          let w0 := c0 / 2
          let w1 := c1 / 2
          let half := 2 ^ (s - 1)
          (⟨(w0 * half + w1) % wordsPerParent d p m P0 (j.1 + 1),
            Nat.mod_lt _ (by unfold wordsPerParent; positivity)⟩,
           ⟨2 * (c0 % 2) + (c1 % 2), by omega⟩)
      (oddWordOfFin8 ⟨(ω j pid wp.1).val % 8, Nat.mod_lt _ (by decide)⟩).1 wp.2
    have hfac : (fun x : Euc d => bitAt d p m P0 ω j x) = f_bit ∘ proj := by
      ext x
      have hmin : min (gridCoord (rhoExp p m P0 (j.1 + 1 - 1)) (x 0))
          (2 ^ rhoExp p m P0 (j.1 + 1 - 1) - 1) =
          gridCoord (rhoExp p m P0 (j.1 + 1 - 1)) (x 0) := by
        unfold gridCoord; omega
      simp only [Function.comp_apply, bitAt, f_bit, proj, parentIdx, localWordAndPos]
      by_cases hd : d = 1
      · simp only [hd, ↓reduceDIte, ↓reduceIte, hmin]
      · simp only [hd, ↓reduceDIte, ↓reduceIte]
    rw [hfac]
    exact (measurable_of_countable f_bit).comp hproj
  clear _hk
  induction k with
  | zero => exact hW_meas
  | succ k ih =>
    have hEq : densityF d p m P0 ω (k + 1) = fun x =>
        if hk : k < m then
          ∑ a ∈ Finset.range (m + 1), (bandSet d p m a).indicator
            (fun y => if k + 1 ≤ a then densityF d p m P0 ω k y
              else if bitAt d p m P0 ω ⟨k, hk⟩ y then 2 * densityF d p m P0 ω k y else 0) x
        else densityF d p m P0 ω k x := by
      ext x
      by_cases hk : k < m
      · simp only [hk, ↓reduceDIte]
        rw [densityF]
        simp only [hk, ↓reduceDIte]
        by_cases h : ∃ a ≤ m, x ∈ bandSet d p m a
        · simp only [h, ↓reduceDIte]
          have ha : Nat.find h ≤ m := (Nat.find_spec h).1
          have hmem : x ∈ bandSet d p m (Nat.find h) := (Nat.find_spec h).2
          rw [Finset.sum_eq_single (Nat.find h)]
          · rw [Set.indicator_of_mem hmem]
          · intro b hb hne
            rw [Set.indicator_of_notMem]
            intro hbm
            exact Set.disjoint_left.mp
              (bandSet_disjoint hp (Finset.mem_range_succ_iff.mp hb) ha hne) hbm hmem
          · intro hnot; exact absurd (Finset.mem_range_succ_iff.mpr ha) hnot
        · simp only [h, ↓reduceDIte]
          rw [Finset.sum_eq_zero]
          intro b hb
          rw [Set.indicator_of_notMem]
          intro hbm
          exact h ⟨b, Finset.mem_range_succ_iff.mp hb, hbm⟩
      · simp only [hk, ↓reduceDIte]
        rw [densityF]
        simp only [hk, ↓reduceDIte]
    rw [hEq]
    by_cases hk : k < m
    · simp only [hk, ↓reduceDIte]
      refine Finset.measurable_sum _ fun a _ => Measurable.indicator ?_ (hband_meas a)
      by_cases hka : k + 1 ≤ a
      · simp only [hka, ↓reduceIte]; exact ih
      · simp only [hka, ↓reduceIte]
        exact Measurable.ite (measurableSet_eq_fun (hbit_meas ⟨k, hk⟩) measurable_const)
          (measurable_const.mul ih) measurable_const
    · simp only [hk, ↓reduceDIte]; exact ih

/-! ### 4. Odd-Parity Word Positivity & Exact Parent Balance -/

lemma oddWord_has_true (r : Fin 8) :
    ∃ pos : Fin 4, (oddWordOfFin8 r).1 pos = true := by
  fin_cases r
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

lemma oddWord_sum_true_nat :
    ∑ r : Fin 8, ∑ pos : Fin 4, (if (oddWordOfFin8 r).1 pos then (2 : ℕ) else 0) = 32 := by
  decide

lemma oddWord_sum_true :
    ∑ r : Fin 8, ∑ pos : Fin 4, (if (oddWordOfFin8 r).1 pos then (2 : ℝ≥0∞) else 0) = 32 := by
  have h := congrArg (Nat.cast (R := ℝ≥0∞)) oddWord_sum_true_nat
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero] using h

/-- Exact count of `true` bits across a balanced permutation of `H` words (`8 ∣ H`). -/
lemma perm_balanced_bit_sum {H : ℕ} (hH : 8 ∣ H) (π : Equiv.Perm (Fin H)) :
    ∑ wid : Fin H, ∑ pos : Fin 4,
      (if (oddWordOfFin8 ⟨(π wid).val % 8, Nat.mod_lt _ (by decide)⟩).1 pos then (2 : ℝ≥0∞) else 0) =
    (4 * H : ℕ) := by
  rw [Equiv.sum_comp π (fun x : Fin H =>
    ∑ pos : Fin 4, (if (oddWordOfFin8 ⟨x.val % 8, Nat.mod_lt _ (by decide)⟩).1 pos then (2 : ℝ≥0∞) else 0))]
  rcases hH with ⟨q, rfl⟩
  let e : Fin 8 × Fin q ≃ Fin (8 * q) :=
    { toFun := fun ⟨r, j⟩ => ⟨8 * j.1 + r.1, by omega⟩
      invFun := fun x => (⟨x.1 % 8, Nat.mod_lt _ (by decide)⟩,
        ⟨x.1 / 8, Nat.div_lt_of_lt_mul (by linarith [x.2])⟩)
      left_inv := fun ⟨r, j⟩ => by
        ext
        · simp only [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_eq_of_lt r.2]
        · show (8 * j.1 + r.1) / 8 = j.1
          have hr : r.1 < 8 := r.2; omega
      right_inv := fun x => by
        ext; simp; exact Nat.div_add_mod x.1 8 }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ (r : Fin 8) (j : Fin q),
      (⟨(e (r, j)).val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = r := fun r j => by
    ext; simp [e, Nat.add_mod, Nat.mod_eq_of_lt r.2]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have h1 : ∀ j : Fin q,
      ∑ r : Fin 8, ∑ pos : Fin 4, (if (oddWordOfFin8 r).1 pos then (2 : ℝ≥0∞) else 0) = 32 :=
    fun _ => oddWord_sum_true
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul : (q : ℝ≥0∞) * 32 = ((4 * (8 * q) : ℕ) : ℝ≥0∞) := by
    have : 4 * (8 * q) = q * 32 := by ring
    rw [this, Nat.cast_mul]; rfl
  exact hmul

/-- Bijection between `(wid, pos) : Fin H_k × Fin 4` and local subcell offset `Fin d → Fin (2^s)`
inside a depth-`(k-1)` parent cell for `d ∈ {1, 2}`. -/
def wordPosToOffset (d : ℕ) [NeZero d] (p : ℝ) (m P0 k : ℕ)
    (wp : Fin (wordsPerParent d p m P0 k) × Fin 4) :
    Fin d → Fin (2 ^ subdivExp p m P0 k) :=
  let s := subdivExp p m P0 k
  if hd : d = 1 then
    fun _ => ⟨(4 * wp.1.1 + wp.2.1) % (2 ^ s), Nat.mod_lt _ (by positivity)⟩
  else
    let half := 2 ^ (s - 1)
    let w0 := wp.1.1 / half
    let w1 := wp.1.1 % half
    fun j =>
      if j.1 = 0 then ⟨(2 * w0 + wp.2.1 / 2) % (2 ^ s), Nat.mod_lt _ (by positivity)⟩
      else ⟨(2 * w1 + wp.2.1 % 2) % (2 ^ s), Nat.mod_lt _ (by positivity)⟩

lemma wordPosToOffset_bijective {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} {m P0 k : ℕ} (hP0 : 1 ≤ P0) (hk : 1 ≤ k) :
    Function.Bijective (wordPosToOffset d p m P0 k) := by
  have hs : 8 ≤ subdivExp p m P0 k := subdivExp_ge_eight hP0 hk
  set s := subdivExp p m P0 k
  -- Use finite cardinality + injectivity!
  have hcard : Fintype.card (Fin (wordsPerParent d p m P0 k) × Fin 4) =
      Fintype.card (Fin d → Fin (2 ^ s)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    simp only [Fintype.card_fin, wordsPerParent]
    rcases hd with rfl | rfl
    · simp only [one_mul, pow_one]
      have : 2 ^ (s - 2) * 4 = 2 ^ ((s - 2) + 2) := by rw [pow_add]; norm_num
      change 2 ^ (s - 2) * 4 = 2 ^ s
      rw [this, Nat.sub_add_cancel (by omega)]
    · have : 2 ^ (2 * s - 2) * 4 = 2 ^ ((2 * s - 2) + 2) := by rw [pow_add]; norm_num
      change 2 ^ (2 * s - 2) * 4 = (2 ^ s) ^ 2
      rw [this, Nat.sub_add_cancel (by omega), pow_mul', pow_two]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro wp₁ wp₂ heq
  rcases hd with rfl | rfl
  · have h0 := congrFun heq 0
    simp only [wordPosToOffset, ↓reduceDIte, Fin.mk.injEq] at h0
    have hlt1 : 4 * wp₁.1.1 + wp₁.2.1 < 2 ^ s := by
      have hw : wp₁.1.1 < 2 ^ (s - 2) := by simpa [wordsPerParent] using wp₁.1.2
      have hp' : wp₁.2.1 < 4 := wp₁.2.2
      have hpow : 4 * 2 ^ (s - 2) = 2 ^ s := by
        have : 4 = 2 ^ 2 := by norm_num
        rw [this, ← pow_add, Nat.add_sub_cancel' (by omega)]
      omega
    have hlt2 : 4 * wp₂.1.1 + wp₂.2.1 < 2 ^ s := by
      have hw : wp₂.1.1 < 2 ^ (s - 2) := by simpa [wordsPerParent] using wp₂.1.2
      have hp' : wp₂.2.1 < 4 := wp₂.2.2
      have hpow : 4 * 2 ^ (s - 2) = 2 ^ s := by
        have : 4 = 2 ^ 2 := by norm_num
        rw [this, ← pow_add, Nat.add_sub_cancel' (by omega)]
      omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h0
    ext
    · have := wp₁.2.2; have := wp₂.2.2; omega
    · have := wp₁.2.2; have := wp₂.2.2; omega
  · have h0 := congrArg Fin.val (congrFun heq 0)
    have h1 := congrArg Fin.val (congrFun heq 1)
    simp only [wordPosToOffset, OfNat.ofNat_ne_one, ↓reduceDIte, Fin.val_zero, ↓reduceIte,
      Fin.val_one, show (1 : ℕ) ≠ 0 by decide] at h0 h1
    set half := 2 ^ (s - 1)
    have hhalf_sq : half * half = wordsPerParent 2 p m P0 k := by
      unfold wordsPerParent
      simp only [half, ← pow_add]
      congr 1; omega
    have h2half : 2 * half = 2 ^ s := by
      calc 2 * half = 2 ^ 1 * 2 ^ (s - 1) := by simp [half]
        _ = 2 ^ (1 + (s - 1)) := (pow_add 2 1 (s - 1)).symm
        _ = 2 ^ s := by rw [Nat.add_sub_cancel' (by omega)]
    have hw0_1 : wp₁.1.1 / half < half := by
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [hhalf_sq]; exact wp₁.1.2)
    have hw0_2 : wp₂.1.1 / half < half := by
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [hhalf_sq]; exact wp₂.1.2)
    have hw1_1 : wp₁.1.1 % half < half := Nat.mod_lt _ (by positivity)
    have hw1_2 : wp₂.1.1 % half < half := Nat.mod_lt _ (by positivity)
    have hlt0_1 : 2 * (wp₁.1.1 / half) + wp₁.2.1 / 2 < 2 ^ s := by
      have := wp₁.2.2; omega
    have hlt0_2 : 2 * (wp₂.1.1 / half) + wp₂.2.1 / 2 < 2 ^ s := by
      have := wp₂.2.2; omega
    have hlt1_1 : 2 * (wp₁.1.1 % half) + wp₁.2.1 % 2 < 2 ^ s := by
      have := wp₁.2.2; omega
    have hlt1_2 : 2 * (wp₂.1.1 % half) + wp₂.2.1 % 2 < 2 ^ s := by
      have := wp₂.2.2; omega
    change (2 * (wp₁.1.1 / half) + wp₁.2.1 / 2) % 2 ^ s =
        (2 * (wp₂.1.1 / half) + wp₂.2.1 / 2) % 2 ^ s at h0
    change (2 * (wp₁.1.1 % half) + wp₁.2.1 % 2) % 2 ^ s =
        (2 * (wp₂.1.1 % half) + wp₂.2.1 % 2) % 2 ^ s at h1
    rw [Nat.mod_eq_of_lt hlt0_1, Nat.mod_eq_of_lt hlt0_2] at h0
    rw [Nat.mod_eq_of_lt hlt1_1, Nat.mod_eq_of_lt hlt1_2] at h1
    ext
    · have hq : wp₁.1.1 / half = wp₂.1.1 / half := by omega
      have hr : wp₁.1.1 % half = wp₂.1.1 % half := by omega
      have e1 := Nat.div_add_mod wp₁.1.1 half
      have e2 := Nat.div_add_mod wp₂.1.1 half
      nlinarith
    · have hq : wp₁.2.1 / 2 = wp₂.2.1 / 2 := by omega
      have hr : wp₁.2.1 % 2 = wp₂.2.1 % 2 := by omega
      have e1 := Nat.div_add_mod wp₁.2.1 2
      have e2 := Nat.div_add_mod wp₂.2.1 2
      omega

/-- On the child cell given by `wordPosToOffset`, `localWordAndPos` recovers `(wid, pos)`. -/
lemma localWordAndPos_of_wordPosToOffset {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} {m P0 k : ℕ} (hP0 : 1 ≤ P0) (hk : 1 ≤ k)
    (pidx : Fin d → ℕ) (hpidx : ∀ j, pidx j < 2 ^ rhoExp p m P0 (k - 1))
    (wp : Fin (wordsPerParent d p m P0 k) × Fin 4)
    {x : Euc d}
    (hx : x ∈ dyadicCell d (rhoExp p m P0 k)
      (fun j => pidx j * 2 ^ subdivExp p m P0 k + (wordPosToOffset d p m P0 k wp j).1)) :
    localWordAndPos d p m P0 k x = wp := by
  have hs : 8 ≤ subdivExp p m P0 k := subdivExp_ge_eight hP0 hk
  set s := subdivExp p m P0 k
  have hle : rhoExp p m P0 (k - 1) ≤ rhoExp p m P0 k := rhoExp_mono p m P0 (Nat.sub_le k 1)
  have hidx_lt : ∀ j, pidx j * 2 ^ s + (wordPosToOffset d p m P0 k wp j).1 < 2 ^ rhoExp p m P0 k := by
    intro j
    have hs_eq : rhoExp p m P0 (k - 1) + s = rhoExp p m P0 k := Nat.add_sub_cancel' hle
    have hpow : 2 ^ rhoExp p m P0 k = 2 ^ rhoExp p m P0 (k - 1) * 2 ^ s := by
      rw [← pow_add, hs_eq]
    have h1 := hpidx j
    have h2 := (wordPosToOffset d p m P0 k wp j).2
    rw [hpow]
    have : (pidx j + 1) * 2 ^ s ≤ 2 ^ rhoExp p m P0 (k - 1) * 2 ^ s :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h1)
    nlinarith
  have hgc : ∀ j, gridCoord (rhoExp p m P0 k) (x j) % 2 ^ s = (wordPosToOffset d p m P0 k wp j).1 := by
    intro j
    rw [gridCoord_eq_of_mem_dyadicCell hidx_lt hx j, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (wordPosToOffset d p m P0 k wp j).2]
  unfold localWordAndPos
  rcases hd with rfl | rfl
  · simp only [↓reduceIte]
    have hgc0 : gridCoord (rhoExp p m P0 k) (x 0) % 2 ^ subdivExp p m P0 k =
        (4 * wp.1.1 + wp.2.1) % 2 ^ s := by
      simpa [s, wordPosToOffset] using hgc 0
    have hlt : 4 * wp.1.1 + wp.2.1 < 2 ^ s := by
      have hw : wp.1.1 < 2 ^ (s - 2) := by simpa [wordsPerParent] using wp.1.2
      have hp' : wp.2.1 < 4 := wp.2.2
      have hpow : 4 * 2 ^ (s - 2) = 2 ^ s := by
        have : 4 = 2 ^ 2 := by norm_num
        rw [this, ← pow_add, Nat.add_sub_cancel' (by omega)]
      omega
    ext
    · change (gridCoord (rhoExp p m P0 k) (x 0) % 2 ^ subdivExp p m P0 k / 4) % wordsPerParent 1 p m P0 k = wp.1.1
      rw [hgc0, Nat.mod_eq_of_lt hlt]
      have hdiv : (4 * wp.1.1 + wp.2.1) / 4 = wp.1.1 := by have := wp.2.2; omega
      rw [hdiv, Nat.mod_eq_of_lt wp.1.2]
    · change gridCoord (rhoExp p m P0 k) (x 0) % 2 ^ subdivExp p m P0 k % 4 = wp.2.1
      rw [hgc0, Nat.mod_eq_of_lt hlt]
      have := wp.2.2; omega
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Nat.one_lt_ofNat, ↓reduceDIte]
    set half := 2 ^ (s - 1)
    have hhalf_sq : half * half = wordsPerParent 2 p m P0 k := by
      unfold wordsPerParent; simp only [half, ← pow_add]; congr 1; omega
    have h2half : 2 * half = 2 ^ s := by
      calc 2 * half = 2 ^ 1 * 2 ^ (s - 1) := by simp [half]
        _ = 2 ^ (1 + (s - 1)) := (pow_add 2 1 (s - 1)).symm
        _ = 2 ^ s := by rw [Nat.add_sub_cancel' (by omega)]
    have hw0 : wp.1.1 / half < half :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [hhalf_sq]; exact wp.1.2)
    have hw1 : wp.1.1 % half < half := Nat.mod_lt _ (by positivity)
    have hlt0 : 2 * (wp.1.1 / half) + wp.2.1 / 2 < 2 ^ s := by have := wp.2.2; omega
    have hlt1 : 2 * (wp.1.1 % half) + wp.2.1 % 2 < 2 ^ s := by have := wp.2.2; omega
    have hgc0 : gridCoord (rhoExp p m P0 k) (x 0) % 2 ^ subdivExp p m P0 k =
        2 * (wp.1.1 / half) + wp.2.1 / 2 := by
      have h0 := hgc 0
      simp only [wordPosToOffset, OfNat.ofNat_ne_one, ↓reduceDIte, Fin.val_zero, ↓reduceIte] at h0
      exact h0.trans (Nat.mod_eq_of_lt hlt0)
    have hgc1 : gridCoord (rhoExp p m P0 k) (x ⟨1, Nat.one_lt_ofNat⟩) % 2 ^ subdivExp p m P0 k =
        2 * (wp.1.1 % half) + wp.2.1 % 2 := by
      have h1 := hgc 1
      have h10 : (1 : ℕ) ≠ 0 := by decide
      simp only [wordPosToOffset, OfNat.ofNat_ne_one, ↓reduceDIte, Fin.val_one, h10, ↓reduceIte] at h1
      exact h1.trans (Nat.mod_eq_of_lt hlt1)
    ext
    · change ((gridCoord (rhoExp p m P0 k) (x 0) % 2 ^ subdivExp p m P0 k / 2) * half +
          (gridCoord (rhoExp p m P0 k) (x ⟨1, Nat.one_lt_ofNat⟩) % 2 ^ subdivExp p m P0 k / 2)) %
          wordsPerParent 2 p m P0 k = wp.1.1
      rw [hgc0, hgc1]
      have hq0 : (2 * (wp.1.1 / half) + wp.2.1 / 2) / 2 = wp.1.1 / half := by
        have := wp.2.2; omega
      have hq1 : (2 * (wp.1.1 % half) + wp.2.1 % 2) / 2 = wp.1.1 % half := by
        have := wp.2.2; omega
      rw [hq0, hq1]
      have hrec : wp.1.1 / half * half + wp.1.1 % half = wp.1.1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod wp.1.1 half
      rw [hrec, Nat.mod_eq_of_lt wp.1.2]
    · change 2 * (gridCoord (rhoExp p m P0 k) (x 0) % 2 ^ subdivExp p m P0 k % 2) +
          (gridCoord (rhoExp p m P0 k) (x ⟨1, Nat.one_lt_ofNat⟩) % 2 ^ subdivExp p m P0 k % 2) = wp.2.1
      rw [hgc0, hgc1]
      have hr0 : (2 * (wp.1.1 / half) + wp.2.1 / 2) % 2 = wp.2.1 / 2 := by
        have := wp.2.2; omega
      have hr1 : (2 * (wp.1.1 % half) + wp.2.1 % 2) % 2 = wp.2.1 % 2 := by
        have := wp.2.2; omega
      rw [hr0, hr1]
      exact Nat.div_add_mod wp.2.1 2

/-- One-step exact balance: for `1 ≤ k ≤ m`, the integral of `F_k` over any depth-`(k-1)` cell
equals the integral of `F_{k-1}` over that cell. -/
lemma lintegral_densityF_step {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ} (hp : 1 < p)
    {m P0 k : ℕ} (hP0 : 1 ≤ P0) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (ω : StageSampleSpace d p m P0)
    (pidx : Fin d → ℕ) (hpidx : ∀ j, pidx j < 2 ^ rhoExp p m P0 (k - 1)) :
    ∫⁻ x in dyadicCell d (rhoExp p m P0 (k - 1)) pidx,
        ENNReal.ofReal (densityF d p m P0 ω k x) ∂volume =
      ∫⁻ x in dyadicCell d (rhoExp p m P0 (k - 1)) pidx,
        ENNReal.ofReal (densityF d p m P0 ω (k - 1) x) ∂volume := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one] at hpidx ⊢
  have hk_lt : k < m := by omega
  have hle : rhoExp p m P0 k ≤ rhoExp p m P0 (k + 1) := rhoExp_mono p m P0 (Nat.le_succ k)
  have hle0 : rhoExp p m P0 0 ≤ rhoExp p m P0 k := rhoExp_mono p m P0 (Nat.zero_le _)
  let s0 := rhoExp p m P0 k - rhoExp p m P0 0
  let idx0 : Fin d → ℕ := fun j => pidx j / 2 ^ s0
  have hidx0 : ∀ j, idx0 j < 2 ^ bandExp p m := by
    intro j
    have hs0 : bandExp p m + s0 = rhoExp p m P0 k := by
      rw [← rhoExp_zero p m P0]; exact Nat.add_sub_cancel' hle0
    have hpow : 2 ^ rhoExp p m P0 k = 2 ^ bandExp p m * 2 ^ s0 := by
      rw [← pow_add, hs0]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow]; exact hpidx j)
  have hsub0 : dyadicCell d (rhoExp p m P0 k) pidx ⊆ dyadicCell d (bandExp p m) idx0 := by
    have hEq : pidx = fun j => idx0 j * 2 ^ s0 + (pidx j % 2 ^ s0) := by
      ext j; simp only [idx0]
      linarith [Nat.div_add_mod (pidx j) (2 ^ s0), Nat.mul_comm (2 ^ s0) (pidx j / 2 ^ s0)]
    have hc := dyadicCell_subcell_subset (d := d) hle0 idx0
      (fun j => ⟨pidx j % 2 ^ s0, Nat.mod_lt _ (by positivity)⟩)
    rw [← hEq] at hc
    simpa only [rhoExp_zero] using hc
  obtain ⟨a, ham, hband⟩ := band_of_dyadicCell_rho0 hp idx0 hidx0
  by_cases hka : k + 1 ≤ a
  · apply setLIntegral_congr_fun (isOpen_dyadicCell _ _ _).measurableSet
    intro x hx; dsimp only
    have hmem : x ∈ bandSet d p m a := hband (hsub0 hx)
    rw [densityF_on_band_le hp ω ham hmem (k + 1) hka,
        densityF_on_band_le hp ω ham hmem k (by omega)]
  · obtain ⟨v_prev, hv_prev⟩ := densityF_const_on_dyadicCell hp ω k (by omega) pidx hpidx
    set s := subdivExp p m P0 (k + 1)
    let subcell (c : Fin d → Fin (2 ^ s)) : Set (Euc d) :=
      dyadicCell d (rhoExp p m P0 (k + 1)) (fun j => pidx j * 2 ^ s + (c j).1)
    have hU_sub : (⋃ c, subcell c) ⊆ dyadicCell d (rhoExp p m P0 k) pidx :=
      Set.iUnion_subset fun c => dyadicCell_subcell_subset hle pidx c
    have hU_ae : volume (dyadicCell d (rhoExp p m P0 k) pidx \ ⋃ c, subcell c) = 0 :=
      dyadicCell_subdivide_ae hle pidx hpidx
    have hdisj : Pairwise (fun c₁ c₂ => Disjoint (subcell c₁) (subcell c₂)) := by
      intro c₁ c₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hidx_lt : ∀ (c : Fin d → Fin (2 ^ s)) j,
          pidx j * 2 ^ s + (c j).1 < 2 ^ rhoExp p m P0 (k + 1) := by
        intro c j
        have hs' : rhoExp p m P0 k + s = rhoExp p m P0 (k + 1) := Nat.add_sub_cancel' hle
        have hpow : 2 ^ rhoExp p m P0 (k + 1) = 2 ^ rhoExp p m P0 k * 2 ^ s := by
          rw [← pow_add, hs']
        have := hpidx j; have := (c j).2
        rw [hpow]; nlinarith
      apply hne; ext j
      have h1 := gridCoord_eq_of_mem_dyadicCell (hidx_lt c₁) hx₁ j
      have h2 := gridCoord_eq_of_mem_dyadicCell (hidx_lt c₂) hx₂ j
      omega
    have hmeas_sub : ∀ c, MeasurableSet (subcell c) := fun c => (isOpen_dyadicCell _ _ _).measurableSet
    have hlhs : ∫⁻ x in dyadicCell d (rhoExp p m P0 k) pidx,
        ENNReal.ofReal (densityF d p m P0 ω (k + 1) x) ∂volume =
        ∑ c : Fin d → Fin (2 ^ s),
          ∫⁻ x in subcell c, ENNReal.ofReal (densityF d p m P0 ω (k + 1) x) ∂volume := by
      have hEq_ae := ae_eq_of_subset_diff_null hU_sub hU_ae
      rw [← setLIntegral_congr hEq_ae, lintegral_iUnion hmeas_sub hdisj, tsum_fintype]
    rw [hlhs]
    let e := Equiv.ofBijective (wordPosToOffset d p m P0 (k + 1)) (wordPosToOffset_bijective hd hP0 hk1)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    obtain ⟨x_par, hx_par⟩ := dyadicCell_nonempty d (rhoExp p m P0 k) pidx
    set pid := parentIdx d p m P0 (k + 1) x_par
    have hpid_eq : ∀ x ∈ dyadicCell d (rhoExp p m P0 k) pidx,
        parentIdx d p m P0 (k + 1) x = pid := by
      intro x hx
      unfold parentIdx
      have hgc : ∀ j, gridCoord (rhoExp p m P0 k) (x j) =
          gridCoord (rhoExp p m P0 k) (x_par j) := fun j => by
        rw [gridCoord_eq_of_mem_dyadicCell hpidx hx j,
            gridCoord_eq_of_mem_dyadicCell hpidx hx_par j]
      simp [pid, parentIdx, hgc]
    have hcell_eval : ∀ (wid : Fin (wordsPerParent d p m P0 (k + 1))) (pos : Fin 4),
        ∫⁻ x in subcell (e (wid, pos)), ENNReal.ofReal (densityF d p m P0 ω (k + 1) x) ∂volume =
          (if (oddWordOfFin8 ⟨(ω ⟨k, hk_lt⟩ pid wid).val % 8, Nat.mod_lt _ (by decide)⟩).1 pos
           then (2 : ℝ≥0∞) else 0) *
          (ENNReal.ofReal v_prev * ENNReal.ofReal (((2 : ℝ) ^ (-(rhoExp p m P0 (k + 1) : ℤ))) ^ d)) := by
      intro wid pos
      have hcongr : ∫⁻ x in subcell (e (wid, pos)),
          ENNReal.ofReal (densityF d p m P0 ω (k + 1) x) ∂volume =
          ∫⁻ _ in subcell (e (wid, pos)),
            (if (oddWordOfFin8 ⟨(ω ⟨k, hk_lt⟩ pid wid).val % 8, Nat.mod_lt _ (by decide)⟩).1 pos
             then (2 : ℝ≥0∞) else 0) * ENNReal.ofReal v_prev ∂volume := by
        apply setLIntegral_congr_fun (hmeas_sub _)
        intro x hx; dsimp only
        have hx_par' : x ∈ dyadicCell d (rhoExp p m P0 k) pidx :=
          dyadicCell_subcell_subset hle pidx (e (wid, pos)) hx
        have hmem_band : x ∈ bandSet d p m a := hband (hsub0 hx_par')
        have hex : ∃ b ≤ m, x ∈ bandSet d p m b := ⟨a, ham, hmem_band⟩
        have hF : densityF d p m P0 ω (k + 1) x =
            if bitAt d p m P0 ω ⟨k, hk_lt⟩ x then 2 * v_prev else 0 := by
          rw [densityF]
          simp only [hk_lt, hex, ↓reduceDIte]
          rw [nat_find_bandSet hp ham hmem_band hex]
          simp only [hka, ↓reduceIte, hv_prev x hx_par']
        have hbit : bitAt d p m P0 ω ⟨k, hk_lt⟩ x =
            (oddWordOfFin8 ⟨(ω ⟨k, hk_lt⟩ pid wid).val % 8, Nat.mod_lt _ (by decide)⟩).1 pos := by
          simp only [bitAt, hpid_eq x hx_par',
              localWordAndPos_of_wordPosToOffset hd hP0 hk1 pidx hpidx (wid, pos) hx]
        rw [hF, hbit]
        split_ifs
        · rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
        · simp
      rw [hcongr, setLIntegral_const, volume_dyadicCell, mul_assoc]
    simp_rw [hcell_eval, ← Finset.sum_mul,
      perm_balanced_bit_sum (wordsPerParent_dvd_eight hd hP0 hk1)]
    have hrhs : ∫⁻ x in dyadicCell d (rhoExp p m P0 k) pidx,
        ENNReal.ofReal (densityF d p m P0 ω k x) ∂volume =
        ENNReal.ofReal v_prev * ENNReal.ofReal (((2 : ℝ) ^ (-(rhoExp p m P0 k : ℤ))) ^ d) := by
      have hcongr : ∫⁻ x in dyadicCell d (rhoExp p m P0 k) pidx,
          ENNReal.ofReal (densityF d p m P0 ω k x) ∂volume =
          ∫⁻ _ in dyadicCell d (rhoExp p m P0 k) pidx, ENNReal.ofReal v_prev ∂volume :=
        setLIntegral_congr_fun (isOpen_dyadicCell _ _ _).measurableSet
          fun x hx => congrArg ENNReal.ofReal (hv_prev x hx)
      rw [hcongr, setLIntegral_const, volume_dyadicCell]
    rw [hrhs, mul_left_comm]
    congr 1
    have hvol_eq : (4 * wordsPerParent d p m P0 (k + 1) : ℝ) *
        ((2 : ℝ) ^ (-(rhoExp p m P0 (k + 1) : ℤ))) ^ d =
        ((2 : ℝ) ^ (-(rhoExp p m P0 k : ℤ))) ^ d := by
      have hs8 : 8 ≤ s := subdivExp_ge_eight hP0 hk1
      have h4H : (4 * wordsPerParent d p m P0 (k + 1) : ℝ) = (2 : ℝ) ^ (d * s) := by
        unfold wordsPerParent
        have hexp : 2 ≤ d * s := by rcases hd with rfl | rfl <;> omega
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        push_cast
        rw [h4, ← pow_add, Nat.add_sub_cancel' hexp]
      rw [h4H, ← zpow_natCast, ← zpow_natCast ((2 : ℝ) ^ _), ← zpow_natCast ((2 : ℝ) ^ _),
          ← zpow_mul, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      have hs_eq : rhoExp p m P0 k + s = rhoExp p m P0 (k + 1) := Nat.add_sub_cancel' hle
      zify at hs_eq
      push_cast
      nlinarith
    have hnat : ((4 * wordsPerParent d p m P0 (k + 1) : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal (4 * wordsPerParent d p m P0 (k + 1) : ℝ) := by
      rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    rw [hnat, ← ENNReal.ofReal_mul (by positivity), hvol_eq]

/-- Multi-step exact balance: for `k ≤ j ≤ m`, the integral of `F_j` over any depth-`k` cell
equals the integral of `F_k` over that cell. -/
lemma lintegral_densityF_eq_of_le {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ} (hp : 1 < p)
    {m P0 : ℕ} (hP0 : 1 ≤ P0) (ω : StageSampleSpace d p m P0) :
    ∀ {k j : ℕ}, k ≤ j → j ≤ m →
    ∀ (idx : Fin d → ℕ), (∀ i, idx i < 2 ^ rhoExp p m P0 k) →
    ∫⁻ x in dyadicCell d (rhoExp p m P0 k) idx,
        ENNReal.ofReal (densityF d p m P0 ω j x) ∂volume =
      ∫⁻ x in dyadicCell d (rhoExp p m P0 k) idx,
        ENNReal.ofReal (densityF d p m P0 ω k x) ∂volume := by
  intro k j hkj hjm
  induction j with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; intro _ _; rfl
  | succ j ih =>
    by_cases hEq : k = j + 1
    · subst hEq; intro _ _; rfl
    · have hkj' : k ≤ j := by omega
      intro idx hidx
      -- Subdivide depth-`k` cell into depth-`j` cells, apply 1-step balance on each, recombine!
      have hle : rhoExp p m P0 k ≤ rhoExp p m P0 j := rhoExp_mono p m P0 hkj'
      let s := rhoExp p m P0 j - rhoExp p m P0 k
      let subcell (c : Fin d → Fin (2 ^ s)) : Set (Euc d) :=
        dyadicCell d (rhoExp p m P0 j) (fun i => idx i * 2 ^ s + (c i).1)
      have hsub_lt : ∀ (c : Fin d → Fin (2 ^ s)) i,
          idx i * 2 ^ s + (c i).1 < 2 ^ rhoExp p m P0 j := by
        intro c i
        have hs' : rhoExp p m P0 k + s = rhoExp p m P0 j := Nat.add_sub_cancel' hle
        have hpow : 2 ^ rhoExp p m P0 j = 2 ^ rhoExp p m P0 k * 2 ^ s := by rw [← pow_add, hs']
        have := hidx i; have := (c i).2
        rw [hpow]; nlinarith
      have hU_sub : (⋃ c, subcell c) ⊆ dyadicCell d (rhoExp p m P0 k) idx :=
        Set.iUnion_subset fun c => dyadicCell_subcell_subset hle idx c
      have hU_ae : volume (dyadicCell d (rhoExp p m P0 k) idx \ ⋃ c, subcell c) = 0 :=
        dyadicCell_subdivide_ae hle idx hidx
      have hEq_ae := ae_eq_of_subset_diff_null hU_sub hU_ae
      have hdisj : Pairwise (fun c₁ c₂ => Disjoint (subcell c₁) (subcell c₂)) := by
        intro c₁ c₂ hne
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        apply hne; ext i
        have h1 := gridCoord_eq_of_mem_dyadicCell (hsub_lt c₁) hx₁ i
        have h2 := gridCoord_eq_of_mem_dyadicCell (hsub_lt c₂) hx₂ i
        omega
      have hmeas_sub : ∀ c, MeasurableSet (subcell c) := fun c => (isOpen_dyadicCell _ _ _).measurableSet
      rw [← setLIntegral_congr hEq_ae, lintegral_iUnion hmeas_sub hdisj, tsum_fintype]
      have hstep_each : ∀ c,
          ∫⁻ x in subcell c, ENNReal.ofReal (densityF d p m P0 ω (j + 1) x) ∂volume =
            ∫⁻ x in subcell c, ENNReal.ofReal (densityF d p m P0 ω j x) ∂volume := fun c =>
        lintegral_densityF_step hd hp hP0 (Nat.succ_pos j) hjm ω _ (hsub_lt c)
      simp_rw [hstep_each]
      have hback : ∑ c : Fin d → Fin (2 ^ s),
          ∫⁻ x in subcell c, ENNReal.ofReal (densityF d p m P0 ω j x) ∂volume =
          ∫⁻ x in ⋃ c, subcell c, ENNReal.ofReal (densityF d p m P0 ω j x) ∂volume := by
        rw [lintegral_iUnion hmeas_sub hdisj, tsum_fintype]
      rw [hback, setLIntegral_congr hEq_ae]
      exact ih hkj' (by omega) idx hidx

/-- Exact balance on a depth-`k` cell all the way to `F_m`. -/
lemma lintegral_densityF_m_eq_k {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ} (hp : 1 < p)
    {m P0 k : ℕ} (hP0 : 1 ≤ P0) (hkm : k ≤ m)
    (ω : StageSampleSpace d p m P0)
    (idx : Fin d → ℕ) (hidx : ∀ i, idx i < 2 ^ rhoExp p m P0 k) :
    ∫⁻ x in dyadicCell d (rhoExp p m P0 k) idx,
        ENNReal.ofReal (densityF d p m P0 ω m x) ∂volume =
      ∫⁻ x in dyadicCell d (rhoExp p m P0 k) idx,
        ENNReal.ofReal (densityF d p m P0 ω k x) ∂volume :=
  lintegral_densityF_eq_of_le hd hp hP0 ω hkm le_rfl idx hidx

/-- Odd-word lower bound on a single depth-`k` four-cell word inside a retained depth-`(k-1)` parent. -/
lemma lintegral_densityF_m_word_ge {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ} (hp : 1 < p)
    {m P0 k : ℕ} (hP0 : 1 ≤ P0) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (ω : StageSampleSpace d p m P0)
    (pidx : Fin d → ℕ) (hpidx : ∀ j, pidx j < 2 ^ rhoExp p m P0 (k - 1))
    {a : ℕ} (ham : a ≤ m) (hka : a < k)
    (hband : dyadicCell d (rhoExp p m P0 (k - 1)) pidx ⊆ bandSet d p m a)
    (hret : ∀ x ∈ dyadicCell d (rhoExp p m P0 (k - 1)) pidx,
      densityF d p m P0 ω (k - 1) x = (2 : ℝ) ^ (k - 1))
    (wid : Fin (wordsPerParent d p m P0 k)) :
    let s := subdivExp p m P0 k
    let wordSet : Set (Euc d) :=
      ⋃ pos : Fin 4,
        dyadicCell d (rhoExp p m P0 k)
          (fun j => pidx j * 2 ^ s + (wordPosToOffset d p m P0 k (wid, pos) j).1)
    ENNReal.ofReal ((2 : ℝ) ^ k * ((2 : ℝ) ^ (-(rhoExp p m P0 k : ℤ))) ^ d) ≤
      ∫⁻ x in wordSet, ENNReal.ofReal (densityF d p m P0 ω m x) ∂volume := by
  intro s wordSet
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one] at hpidx hband hret ⊢
  have hk_lt : k < m := by omega
  have hle : rhoExp p m P0 k ≤ rhoExp p m P0 (k + 1) := rhoExp_mono p m P0 (Nat.le_succ k)
  obtain ⟨x_par, hx_par⟩ := dyadicCell_nonempty d (rhoExp p m P0 k) pidx
  set pid := parentIdx d p m P0 (k + 1) x_par
  obtain ⟨pos₀, hpos₀⟩ := oddWord_has_true ⟨(ω ⟨k, hk_lt⟩ pid wid).val % 8, Nat.mod_lt _ (by decide)⟩
  let cidx : Fin d → ℕ :=
    fun j => pidx j * 2 ^ s + (wordPosToOffset d p m P0 (k + 1) (wid, pos₀) j).1
  have hcidx_lt : ∀ j, cidx j < 2 ^ rhoExp p m P0 (k + 1) := by
    intro j
    have hs' : rhoExp p m P0 k + s = rhoExp p m P0 (k + 1) := Nat.add_sub_cancel' hle
    have hpow : 2 ^ rhoExp p m P0 (k + 1) = 2 ^ rhoExp p m P0 k * 2 ^ s := by rw [← pow_add, hs']
    have h1 := hpidx j
    have h2 : (wordPosToOffset d p m P0 (k + 1) (wid, pos₀) j).1 < 2 ^ s :=
      (wordPosToOffset d p m P0 (k + 1) (wid, pos₀) j).2
    rw [hpow]
    have hle1 : (pidx j + 1) * 2 ^ s ≤ 2 ^ rhoExp p m P0 k * 2 ^ s :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h1)
    have hadd : (pidx j + 1) * 2 ^ s = pidx j * 2 ^ s + 2 ^ s := by ring
    dsimp only [cidx]
    omega
  have hsub_word : dyadicCell d (rhoExp p m P0 (k + 1)) cidx ⊆ wordSet :=
    Set.subset_iUnion (fun pos : Fin 4 =>
      dyadicCell d (rhoExp p m P0 (k + 1))
        (fun j => pidx j * 2 ^ s + (wordPosToOffset d p m P0 (k + 1) (wid, pos) j).1)) pos₀
  calc ENNReal.ofReal ((2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (-(rhoExp p m P0 (k + 1) : ℤ))) ^ d)
      = ∫⁻ _ in dyadicCell d (rhoExp p m P0 (k + 1)) cidx, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ∂volume := by
        rw [setLIntegral_const, volume_dyadicCell, ENNReal.ofReal_mul (by positivity)]
    _ = ∫⁻ x in dyadicCell d (rhoExp p m P0 (k + 1)) cidx,
          ENNReal.ofReal (densityF d p m P0 ω (k + 1) x) ∂volume := by
        apply setLIntegral_congr_fun (isOpen_dyadicCell _ _ _).measurableSet
        intro x hx; dsimp only
        have hx_par' : x ∈ dyadicCell d (rhoExp p m P0 k) pidx :=
          dyadicCell_subcell_subset hle pidx (wordPosToOffset d p m P0 (k + 1) (wid, pos₀)) hx
        have hmem_band : x ∈ bandSet d p m a := hband hx_par'
        have hex : ∃ b ≤ m, x ∈ bandSet d p m b := ⟨a, ham, hmem_band⟩
        have hpid_eq : parentIdx d p m P0 (k + 1) x = pid := by
          unfold parentIdx
          have hgc : ∀ j, gridCoord (rhoExp p m P0 k) (x j) =
              gridCoord (rhoExp p m P0 k) (x_par j) := fun j => by
            rw [gridCoord_eq_of_mem_dyadicCell hpidx hx_par' j,
                gridCoord_eq_of_mem_dyadicCell hpidx hx_par j]
          simp [pid, parentIdx, hgc]
        have hwp_eq : localWordAndPos d p m P0 (k + 1) x = (wid, pos₀) :=
          localWordAndPos_of_wordPosToOffset hd hP0 hk1 pidx hpidx (wid, pos₀) hx
        have hbit : bitAt d p m P0 ω ⟨k, hk_lt⟩ x = true := by
          simp only [bitAt, hpid_eq, hwp_eq]; exact hpos₀
        have hFk : densityF d p m P0 ω (k + 1) x = (2 : ℝ) ^ (k + 1) := by
          rw [densityF]
          simp only [hk_lt, hex, ↓reduceDIte]
          rw [nat_find_bandSet hp ham hmem_band hex]
          have hnotle : ¬ (k + 1 ≤ a) := by omega
          simp only [hnotle, hbit, ↓reduceIte]
          rw [hret x hx_par', ← pow_succ']
        rw [hFk]
    _ = ∫⁻ x in dyadicCell d (rhoExp p m P0 (k + 1)) cidx,
          ENNReal.ofReal (densityF d p m P0 ω m x) ∂volume :=
        (lintegral_densityF_m_eq_k hd hp hP0 hkm ω cidx hcidx_lt).symm
    _ ≤ ∫⁻ x in wordSet, ENNReal.ofReal (densityF d p m P0 ω m x) ∂volume :=
        lintegral_mono_set hsub_word

/-- Integral of `F_m` over any axis-parallel open box aligned with the `2^{-e}` dyadic grid
(for `e ≤ bandExp p m`) equals the integral of `profileW` over that box. -/
lemma lintegral_densityF_m_eq_W_on_aligned {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m P0 : ℕ} (hP0 : 1 ≤ P0) (ω : StageSampleSpace d p m P0)
    (S : Set (Euc d)) (hS_sub : S ⊆ unitCube d)
    (hS_aligned : ∀ idx : Fin d → Fin (2 ^ bandExp p m),
      (dyadicCell d (bandExp p m) (fun j => (idx j).1) ∩ S).Nonempty →
      dyadicCell d (bandExp p m) (fun j => (idx j).1) ⊆ S) :
    ∫⁻ x in S, ENNReal.ofReal (densityF d p m P0 ω m x) ∂volume =
      ∫⁻ x in S, ENNReal.ofReal (profileW d p m x) ∂volume := by
  let idxSet : Finset (Fin d → Fin (2 ^ bandExp p m)) :=
    Finset.univ.filter (fun idx => dyadicCell d (bandExp p m) (fun j => (idx j).1) ⊆ S)
  let U : Set (Euc d) := ⋃ idx ∈ idxSet, dyadicCell d (bandExp p m) (fun j => (idx j).1)
  have hU_sub : U ⊆ S := Set.iUnion₂_subset fun idx hidx => (Finset.mem_filter.mp hidx).2
  have hS_diff : volume (S \ U) = 0 := by
    have hsub : S \ U ⊆ {x : Euc d | ¬ OffGridLines d p m P0 0 x} := by
      intro x ⟨hxS, hxU⟩
      by_contra hoff
      have hoff' : ∀ (j : Fin d) (r : ℤ), x j ≠ (r : ℝ) * (2 : ℝ) ^ (-(bandExp p m : ℤ)) := by
        simpa [OffGridLines, meshRho, rhoExp_zero] using hoff
      obtain ⟨idx, hidx⟩ := mem_dyadicCell_of_offGrid (bandExp p m) (hS_sub hxS) hoff'
      have hsub_idx : dyadicCell d (bandExp p m) (fun j => (idx j).1) ⊆ S :=
        hS_aligned idx ⟨x, hidx, hxS⟩
      apply hxU
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub_idx⟩) hidx
    exact measure_mono_null hsub (volume_not_offGridLines d p m P0 0)
  have hEq_ae := ae_eq_of_subset_diff_null hU_sub hS_diff
  rw [← setLIntegral_congr hEq_ae, ← setLIntegral_congr hEq_ae]
  have hdisj : Set.PairwiseDisjoint (idxSet : Set (Fin d → Fin (2 ^ bandExp p m)))
      (fun idx => dyadicCell d (bandExp p m) (fun j => (idx j).1)) :=
    fun idx₁ _ idx₂ _ hne => pairwise_disjoint_dyadicCell d (bandExp p m) hne
  rw [lintegral_biUnion_finset hdisj (fun _ _ => (isOpen_dyadicCell _ _ _).measurableSet),
      lintegral_biUnion_finset hdisj (fun _ _ => (isOpen_dyadicCell _ _ _).measurableSet)]
  apply Finset.sum_congr rfl
  intro idx _
  have h0 := lintegral_densityF_m_eq_k hd hp hP0 (Nat.zero_le m) ω
    (fun j => (idx j).1) (fun j => by rw [rhoExp_zero]; exact (idx j).2)
  simpa [rhoExp_zero, densityF] using h0

/-- `F_m = τ⁻¹ · 1_{R_m}` almost everywhere on `Q`, hence `|R_m ∩ S| = τ · ∫_S F_m` for `S ⊆ Q`. -/
lemma volume_retainedR_inter {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) {m P0 : ℕ}
    (ω : StageSampleSpace d p m P0) {S : Set (Euc d)} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ unitCube d) :
    volume (retainedR d p m P0 ω ∩ S) =
      ENNReal.ofReal (tau m) * ∫⁻ x in S, ENNReal.ofReal (densityF d p m P0 ω m x) ∂volume := by
  have hinv : ENNReal.ofReal (tau m) * ENNReal.ofReal ((2 : ℝ) ^ m) = 1 := by
    rw [← ENNReal.ofReal_mul (le_of_lt (tau_pos m))]
    have : tau m * (2 : ℝ) ^ m = 1 := by
      unfold tau; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    rw [this, ENNReal.ofReal_one]
  rw [← lintegral_indicator_one (by
    -- Show `retainedR ∩ S` is measurable
    have hR_meas : MeasurableSet (retainedR d p m P0 ω) := by
      unfold retainedR
      have hoff_meas : MeasurableSet {x : Euc d | OffGridLines d p m P0 m x} := by
        have hEq : {x : Euc d | OffGridLines d p m P0 m x} =
            (⋃ (j : Fin d) (r : ℤ), {x : Euc d | x j = (r : ℝ) * meshRho p m P0 m})ᶜ := by
          ext x; simp [OffGridLines]
        rw [hEq]
        exact (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun r =>
          measurableSet_eq_fun (measurable_pi_apply j) measurable_const).compl
      have hpos_meas : MeasurableSet {x : Euc d | 0 < densityF d p m P0 ω m x} :=
        measurableSet_lt measurable_const (measurable_densityF hp ω m le_rfl)
      have hbm : MeasurableSet (bandSet d p m m) := measurableSet_bandSet p m m
      exact (((isOpen_unitCube d).measurableSet.inter (hoff_meas.inter hpos_meas)).union hbm)
    exact hR_meas.inter hS_meas)]
  rw [← lintegral_const_mul _ ((measurable_densityF hp ω m le_rfl).ennreal_ofReal)]
  have h1 : ∫⁻ x, (retainedR d p m P0 ω ∩ S).indicator 1 x ∂volume =
      ∫⁻ x in S, (retainedR d p m P0 ω).indicator 1 x ∂volume := by
    rw [← lintegral_indicator hS_meas]
    congr 1; ext x
    by_cases hx : x ∈ S <;> by_cases hr : x ∈ retainedR d p m P0 ω <;> simp [hx, hr]
  rw [h1]
  apply lintegral_congr_ae
  have hae : ∀ᵐ x ∂volume, OffGridLines d p m P0 m x := by
    rw [ae_iff]; exact volume_not_offGridLines d p m P0 m
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hS_meas] with x hoff hxS
  have hxQ : x ∈ unitCube d := hS_sub hxS
  -- Find depth-`0` cell containing `x` (since `OffGridLines m` implies `OffGridLines 0`)
  have hoff0 : ∀ (j : Fin d) (r : ℤ), x j ≠ (r : ℝ) * (2 : ℝ) ^ (-(bandExp p m : ℤ)) := by
    intro j r heq
    have hle : bandExp p m ≤ rhoExp p m P0 m := by
      rw [← rhoExp_zero p m P0]; exact rhoExp_mono p m P0 (Nat.zero_le m)
    have hpow : (2 : ℝ) ^ (-(bandExp p m : ℤ)) =
        ((2 ^ (rhoExp p m P0 m - bandExp p m) : ℕ) : ℝ) * meshRho p m P0 m := by
      unfold meshRho
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    apply hoff j (r * (2 ^ (rhoExp p m P0 m - bandExp p m) : ℕ))
    rw [heq, hpow]; push_cast; ring
  obtain ⟨idx0, hidx0⟩ := mem_dyadicCell_of_offGrid (bandExp p m) hxQ hoff0
  obtain ⟨a, ham, hband⟩ := band_of_dyadicCell_rho0 hp (fun j => (idx0 j).1) (fun j => (idx0 j).2)
  have hmem_a : x ∈ bandSet d p m a := hband hidx0
  have hmax : max a m = m := Nat.max_eq_right ham
  rcases densityF_zero_or_pow hp ω ham hmem_a m le_rfl with h0 | hpow
  · -- `F_m x = 0`, so `a < m` and `x ∉ R_m`
    have hne_m : a ≠ m := by
      intro hae
      have := densityF_on_band_le hp ω le_rfl (hae ▸ hmem_a) m le_rfl
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      linarith
    have hnotR : x ∉ retainedR d p m P0 ω := by
      rintro (⟨_, _, hpos⟩ | hbm)
      · linarith
      · exact Set.disjoint_left.mp (bandSet_disjoint hp ham le_rfl hne_m) hmem_a hbm
    simp [Set.indicator_of_notMem hnotR, h0]
  · -- `F_m x = 2^m`, so `x ∈ R_m`
    rw [hmax] at hpow
    have hmemR : x ∈ retainedR d p m P0 ω :=
      Or.inl ⟨hxQ, hoff, by rw [hpow]; positivity⟩
    rw [Set.indicator_of_mem hmemR, Pi.one_apply, hpow, hinv]

lemma volume_bandSet {d : ℕ} [NeZero d] {p : ℝ} (_hp : 1 < p) {m a : ℕ} (_ham : a ≤ m) :
    volume (bandSet d p m a) =
      ENNReal.ofReal (if a < m then bandPt p a - bandPt p (a + 1) else bandPt p m) := by
  have hEq : bandSet d p m a =
      Set.pi Set.univ (fun j : Fin d =>
        if j = 0 then bandInterval p m a else Set.Ioo (0 : ℝ) 1) := by
    ext x
    simp only [bandSet, unitCube, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · rintro ⟨hxQ, hx0⟩ j
      split_ifs with hj
      · subst hj; exact hx0
      · exact hxQ j
    · intro h
      refine ⟨fun j => ?_, by simpa using h 0⟩
      by_cases hj : j = 0
      · subst hj
        have h0 := h 0; simp only [↓reduceIte, bandInterval] at h0
        split_ifs at h0 with ha
        · exact ⟨lt_trans (bandPt_pos p (a + 1)) h0.1, lt_of_lt_of_le h0.2 (bandPt_le_one p a)⟩
        · exact ⟨h0.1, lt_of_lt_of_le h0.2 (bandPt_le_one p m)⟩
      · simpa [hj] using h j
  rw [hEq, MeasureTheory.volume_pi_pi]
  rw [Finset.prod_eq_single (0 : Fin d)]
  · simp only [↓reduceIte, bandInterval]
    split_ifs <;> simp [Real.volume_Ioo]
  · intro j _ hj; simp [hj, Real.volume_Ioo]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `1 ≤ ∫_Q W ≤ p` (Equation `(2)` in Section 2.1). -/
lemma lintegral_profileW_bounds {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) (m : ℕ) :
    1 ≤ ∫⁻ x in unitCube d, ENNReal.ofReal (profileW d p m x) ∂volume ∧
    ∫⁻ x in unitCube d, ENNReal.ofReal (profileW d p m x) ∂volume ≤ ENNReal.ofReal p := by
  have hdisj : Set.PairwiseDisjoint (Finset.range (m + 1) : Set ℕ) (bandSet d p m) :=
    fun a ha b hb hne => bandSet_disjoint hp (Finset.mem_range_succ_iff.mp ha)
      (Finset.mem_range_succ_iff.mp hb) hne
  have hmeas : ∀ a, MeasurableSet (bandSet d p m a) := measurableSet_bandSet p m
  let U : Set (Euc d) := ⋃ a ∈ Finset.range (m + 1), bandSet d p m a
  have hU_sub : U ⊆ unitCube d := Set.iUnion₂_subset fun _ _ _ hx => hx.1
  have hdiff_null : volume (unitCube d \ U) = 0 := by
    have hsub : unitCube d \ U ⊆
        ⋃ a ∈ Finset.range (m + 1), {x : Euc d | x 0 = bandPt p a} := by
      intro x ⟨hxQ, hxU⟩
      have hx0 : x 0 ∈ Set.Ioo (0 : ℝ) 1 := hxQ 0 (Set.mem_univ 0)
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
      have hS : (Finset.filter (fun a => x 0 < bandPt p a) (Finset.range (m + 1))).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), by rw [bandPt_zero]; exact hx0.2⟩⟩
      let a := (Finset.filter (fun a => x 0 < bandPt p a) (Finset.range (m + 1))).max' hS
      have ha_mem := Finset.mem_filter.mp (Finset.max'_mem _ hS)
      have ham : a ≤ m := Finset.mem_range_succ_iff.mp ha_mem.1
      apply hxU
      refine Set.mem_biUnion (Finset.mem_range_succ_iff.mpr ham) ⟨hxQ, ?_⟩
      unfold bandInterval
      by_cases hlt : a < m
      · simp only [hlt, ↓reduceIte]
        have hge : bandPt p (a + 1) ≤ x 0 := by
          by_contra hc; push Not at hc
          have hmem' : a + 1 ∈ Finset.filter (fun a => x 0 < bandPt p a) (Finset.range (m + 1)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩
          have := Finset.le_max' _ (a + 1) hmem'
          omega
        have hne : x 0 ≠ bandPt p (a + 1) := hnot (a + 1) (Finset.mem_range.mpr (by omega))
        exact ⟨lt_of_le_of_ne hge hne.symm, ha_mem.2⟩
      · simp only [hlt, ↓reduceIte]
        have hae : a = m := by omega
        exact ⟨hx0.1, hae ▸ ha_mem.2⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr
      fun a _ => volume_coord_eq_const 0 _)
  have hEq_ae := ae_eq_of_subset_diff_null hU_sub hdiff_null
  rw [← setLIntegral_congr hEq_ae, lintegral_biUnion_finset hdisj (fun a _ => hmeas a)]
  have hterm : ∀ a ∈ Finset.range (m + 1),
      ∫⁻ x in bandSet d p m a, ENNReal.ofReal (profileW d p m x) ∂volume =
        ENNReal.ofReal ((2 : ℝ) ^ a) * volume (bandSet d p m a) := by
    intro a ha
    have ham := Finset.mem_range_succ_iff.mp ha
    have hcongr : ∫⁻ x in bandSet d p m a, ENNReal.ofReal (profileW d p m x) ∂volume =
        ∫⁻ _ in bandSet d p m a, ENNReal.ofReal ((2 : ℝ) ^ a) ∂volume :=
      setLIntegral_congr_fun (hmeas a) fun x hx => by
        have := densityF_on_band_le hp (P0 := 1) (fun _ _ => Equiv.refl _) ham hx 0 (Nat.zero_le a)
        simp only [densityF] at this; exact congrArg ENNReal.ofReal this
    rw [hcongr, setLIntegral_const]
  rw [Finset.sum_congr rfl hterm]
  constructor
  · calc (1 : ℝ≥0∞) = volume (unitCube d) := (volume_unitCube d).symm
      _ = volume U := (measure_congr hEq_ae).symm
      _ = ∑ a ∈ Finset.range (m + 1), volume (bandSet d p m a) :=
          measure_biUnion_finset hdisj (fun a _ => hmeas a)
      _ ≤ ∑ a ∈ Finset.range (m + 1), ENNReal.ofReal ((2 : ℝ) ^ a) * volume (bandSet d p m a) := by
          apply Finset.sum_le_sum; intro a _
          have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ a) := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
          calc volume (bandSet d p m a) = 1 * volume (bandSet d p m a) := (one_mul _).symm
            _ ≤ ENNReal.ofReal ((2 : ℝ) ^ a) * volume (bandSet d p m a) := by gcongr
  · have hsum_le : ∑ a ∈ Finset.range (m + 1),
        ENNReal.ofReal ((2 : ℝ) ^ a) * volume (bandSet d p m a) ≤
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / conjExp p))) ∂volume := by
      have hdisj1 : Set.PairwiseDisjoint (Finset.range (m + 1) : Set ℕ) (bandInterval p m) := by
        intro a ha b hb hne
        change Disjoint (bandInterval p m a) (bandInterval p m b)
        rw [Set.disjoint_left]
        intro t hta htb
        have ham := Finset.mem_range_succ_iff.mp ha
        have hbm := Finset.mem_range_succ_iff.mp hb
        have hpos : (0 : ℝ) < t ∧ t < 1 := by
          unfold bandInterval at hta; split_ifs at hta with h1
          · exact ⟨lt_trans (bandPt_pos p (a + 1)) hta.1, lt_of_lt_of_le hta.2 (bandPt_le_one p a)⟩
          · exact ⟨hta.1, lt_of_lt_of_le hta.2 (bandPt_le_one p m)⟩
        exact Set.disjoint_left.mp (bandSet_disjoint hp ham hbm hne)
          (show (fun _ : Fin d => t) ∈ bandSet d p m a from ⟨fun _ _ => hpos, hta⟩)
          (show (fun _ : Fin d => t) ∈ bandSet d p m b from ⟨fun _ _ => hpos, htb⟩)
      have hsub1 : (⋃ a ∈ Finset.range (m + 1), bandInterval p m a) ⊆ Set.Ioo (0 : ℝ) 1 := by
        refine Set.iUnion₂_subset fun a ha t ht => ?_
        unfold bandInterval at ht; split_ifs at ht with h1
        · exact ⟨lt_trans (bandPt_pos p (a + 1)) ht.1, lt_of_lt_of_le ht.2 (bandPt_le_one p a)⟩
        · exact ⟨ht.1, lt_of_lt_of_le ht.2 (bandPt_le_one p m)⟩
      calc ∑ a ∈ Finset.range (m + 1),
            ENNReal.ofReal ((2 : ℝ) ^ a) * volume (bandSet d p m a)
          = ∑ a ∈ Finset.range (m + 1),
            ∫⁻ _ in bandInterval p m a, ENNReal.ofReal ((2 : ℝ) ^ a) ∂volume := by
            apply Finset.sum_congr rfl; intro a ha
            rw [setLIntegral_const, volume_bandSet hp (Finset.mem_range_succ_iff.mp ha)]
            unfold bandInterval; split_ifs <;> simp [Real.volume_Ioo]
        _ ≤ ∑ a ∈ Finset.range (m + 1),
            ∫⁻ t in bandInterval p m a, ENNReal.ofReal (t ^ (-(1 / conjExp p))) ∂volume := by
            apply Finset.sum_le_sum; intro a ha
            apply setLIntegral_mono' (measurableSet_bandInterval p m a)
            intro t ht
            apply ENNReal.ofReal_le_ofReal
            have ht_pos : 0 < t := by
              unfold bandInterval at ht; split_ifs at ht with h1
              · exact lt_trans (bandPt_pos p (a + 1)) ht.1
              · exact ht.1
            have ht_le : t ≤ (2 : ℝ) ^ (-((a : ℝ) * conjExp p)) := by
              have hle_pt : t ≤ bandPt p a := by
                unfold bandInterval at ht; split_ifs at ht with h1
                · exact le_of_lt ht.2
                · have hae : a = m := by have := Finset.mem_range_succ_iff.mp ha; omega
                  subst hae; exact le_of_lt ht.2
              exact le_trans hle_pt (bandPt_le_rpow hp a)
            have hq_pos := conjExp_pos hp
            have hpow_eq : (2 : ℝ) ^ a = ((2 : ℝ) ^ (-((a : ℝ) * conjExp p))) ^ (-(1 / conjExp p)) := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast]
              congr 1; field_simp
            rw [hpow_eq]
            have hinvq : 0 < 1 / conjExp p := div_pos zero_lt_one hq_pos
            exact Real.rpow_le_rpow_of_nonpos ht_pos ht_le (by linarith)
        _ = ∫⁻ t in ⋃ a ∈ Finset.range (m + 1), bandInterval p m a,
              ENNReal.ofReal (t ^ (-(1 / conjExp p))) ∂volume :=
            (lintegral_biUnion_finset hdisj1 (fun a _ => measurableSet_bandInterval p m a) _).symm
        _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / conjExp p))) ∂volume :=
            lintegral_mono_set hsub1
    -- Evaluate `∫_0^1 t^{-1/q} dt = p`
    have hint_eq : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / conjExp p))) ∂volume =
        ENNReal.ofReal p := by
      have hexp_gt : -1 < -(1 / conjExp p) := by
        have hq := conjExp_gt_one hp
        have : 1 / conjExp p < 1 := (div_lt_one (conjExp_pos hp)).mpr hq
        linarith
      have hInt : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / conjExp p))) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' hexp_gt
      have hval : ∫ t in (0 : ℝ)..1, t ^ (-(1 / conjExp p)) = p := by
        rw [integral_rpow (Or.inl hexp_gt)]
        have h1 : -(1 / conjExp p) + 1 = 1 / p := by linarith [inv_p_add_inv_q hp]
        rw [h1, Real.one_rpow, Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0)]
        have hp0 : p ≠ 0 := by linarith
        field_simp
        ring
      have hIoc_eq : ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-(1 / conjExp p)) = p := by
        rw [← intervalIntegral.integral_of_le zero_le_one]
        exact hval
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← hIoc_eq]
      symm
      convert ofReal_integral_eq_lintegral_ofReal hInt.1 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact Real.rpow_nonneg (le_of_lt ht.1) _)
    exact hsum_le.trans (le_of_eq hint_eq)

/-- Deterministic volume bounds `τ ≤ |R_m| ≤ p τ` (Equation `(5)`). -/
lemma volume_retainedR_bounds {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ} (hp : 1 < p)
    {m P0 : ℕ} (hP0 : 1 ≤ P0) (ω : StageSampleSpace d p m P0) :
    ENNReal.ofReal (tau m) ≤ volume (retainedR d p m P0 ω) ∧
    volume (retainedR d p m P0 ω) ≤ ENNReal.ofReal (p * tau m) := by
  have hR_sub : retainedR d p m P0 ω ⊆ unitCube d := by
    rintro x (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hR_eq : retainedR d p m P0 ω = retainedR d p m P0 ω ∩ unitCube d :=
    (Set.inter_eq_left.mpr hR_sub).symm
  rw [hR_eq, volume_retainedR_inter hp ω (isOpen_unitCube d).measurableSet Subset.rfl,
      lintegral_densityF_m_eq_W_on_aligned hd hp hP0 ω (unitCube d) Subset.rfl
        (fun idx _ => dyadicCell_subset_unitCube (fun j => (idx j).2))]
  obtain ⟨hlo, hhi⟩ := lintegral_profileW_bounds (d := d) hp m
  constructor
  · calc ENNReal.ofReal (tau m) = ENNReal.ofReal (tau m) * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal (tau m) * ∫⁻ x in unitCube d, ENNReal.ofReal (profileW d p m x) ∂volume := by gcongr
  · calc ENNReal.ofReal (tau m) * ∫⁻ x in unitCube d, ENNReal.ofReal (profileW d p m x) ∂volume
        ≤ ENNReal.ofReal (tau m) * ENNReal.ofReal p := by gcongr
      _ = ENNReal.ofReal (p * tau m) := by
          rw [← ENNReal.ofReal_mul (le_of_lt (tau_pos m)), mul_comm]

/-- Deterministic collar volume bound `|Ω_m \ R_m| ≤ τ^q` (Section 2.3). -/
lemma volume_envelope_diff_retainedR {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2) {p : ℝ} (_hp : 1 < p)
    {m : ℕ} (R : StageRealization d p m) :
    volume (R.Omega \ R.Rset) ≤ ENNReal.ofReal (tau m ^ conjExp p) := by
  rcases hd with rfl | rfl
  · simp [StageRealization.Omega, StageRealization.Rset, envelopeOmega]
  · -- For `d = 2`, every point of `Ω_m \ R_m` lies in `Q` within `dist < ζ` of some grid line `r * ρ_m`
    have hsub : R.Omega \ R.Rset ⊆
        ⋃ (j : Fin 2) (r : Fin (2 ^ rhoExp p m R.P0 m + 1)),
          {z ∈ unitCube 2 | |z j - (r.1 : ℝ) * meshRho p m R.P0 m| < R.zeta} := by
      intro z ⟨hzO, hzNotR⟩
      simp only [StageRealization.Omega, StageRealization.Rset, envelopeOmega, ↓reduceDIte,
        Set.mem_union, Set.mem_ofPred_eq] at hzO hzNotR
      rcases hzO with hzR | ⟨hzQ, y, hyΓ, hdist⟩
      · exact absurd hzR hzNotR
      · -- `y ∈ planarSkeleton` implies `y ∈ [0,1]^2` and some coordinate `y j = r * ρ_k` for `0 ≤ k ≤ m`,
        -- hence `y j = r' * ρ_m` with `0 ≤ r' ≤ 2^{rhoExp m}`!
        have hgrid : ∃ (j : Fin 2) (r : ℤ), y j = (r : ℝ) * meshRho p m R.P0 m := by
          rcases hyΓ.2 with ⟨j, r, hr⟩ | ⟨k, hk1, hkm, ⟨j, r, hr⟩, _⟩
          · have hle : rhoExp p m R.P0 0 ≤ rhoExp p m R.P0 m := rhoExp_mono p m R.P0 (Nat.zero_le m)
            refine ⟨j, r * (2 ^ (rhoExp p m R.P0 m - rhoExp p m R.P0 0) : ℕ), ?_⟩
            rw [hr]; unfold meshRho
            rw [Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
                ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 2; omega
          · have hle : rhoExp p m R.P0 k ≤ rhoExp p m R.P0 m := rhoExp_mono p m R.P0 hkm
            refine ⟨j, r * (2 ^ (rhoExp p m R.P0 m - rhoExp p m R.P0 k) : ℕ), ?_⟩
            rw [hr]; unfold meshRho
            rw [Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
                ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 2; omega
        rcases hgrid with ⟨j, r, hr⟩
        have hyj := hyΓ.1 j
        have hρ_pos : 0 < meshRho p m R.P0 m := meshRho_pos p m R.P0 m
        have hr_nn : 0 ≤ r := by
          have : (0 : ℝ) ≤ (r : ℝ) * meshRho p m R.P0 m := by linarith [hyj.1]
          have : (0 : ℝ) ≤ (r : ℝ) := nonneg_of_mul_nonneg_left this hρ_pos
          exact_mod_cast this
        have hr_le : r ≤ (2 ^ rhoExp p m R.P0 m : ℕ) := by
          have h1 : (r : ℝ) * meshRho p m R.P0 m ≤ 1 := by linarith [hyj.2]
          have hinv : (2 : ℝ) ^ rhoExp p m R.P0 m * meshRho p m R.P0 m = 1 := by
            unfold meshRho; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
          have h2 : (r : ℝ) ≤ (2 : ℝ) ^ rhoExp p m R.P0 m := by
            have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ rhoExp p m R.P0 m)
            rwa [mul_assoc, mul_comm (meshRho _ _ _ _), hinv, mul_one, one_mul] at this
          exact_mod_cast h2
        refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨⟨r.toNat, by omega⟩, hzQ, ?_⟩⟩
        have hrcast : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr_nn
        rw [hrcast, ← hr]
        exact lt_of_le_of_lt (dist_le_pi_dist z y j) hdist
    calc volume (R.Omega \ R.Rset)
        ≤ volume (⋃ (j : Fin 2) (r : Fin (2 ^ rhoExp p m R.P0 m + 1)),
            {z ∈ unitCube 2 | |z j - (r.1 : ℝ) * meshRho p m R.P0 m| < R.zeta}) := measure_mono hsub
      _ ≤ ∑ j : Fin 2, ∑ r : Fin (2 ^ rhoExp p m R.P0 m + 1),
            volume {z ∈ unitCube 2 | |z j - (r.1 : ℝ) * meshRho p m R.P0 m| < R.zeta} := by
          exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ =>
            measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _j : Fin 2, ∑ _r : Fin (2 ^ rhoExp p m R.P0 m + 1), ENNReal.ofReal (2 * R.zeta) := by
          apply Finset.sum_le_sum; intro j _
          apply Finset.sum_le_sum; intro r _
          have hstrip_sub : {z ∈ unitCube 2 | |z j - (r.1 : ℝ) * meshRho p m R.P0 m| < R.zeta} ⊆
              Set.pi Set.univ (fun i : Fin 2 =>
                if i = j then Set.Ioo ((r.1 : ℝ) * meshRho p m R.P0 m - R.zeta)
                                       ((r.1 : ℝ) * meshRho p m R.P0 m + R.zeta)
                else Set.Ioo (0 : ℝ) 1) := by
            intro z ⟨hzQ, hdz⟩ i _
            dsimp only
            split_ifs with hij
            · subst hij; rw [abs_sub_lt_iff] at hdz; exact ⟨by linarith, by linarith⟩
            · exact hzQ i (Set.mem_univ i)
          calc volume {z ∈ unitCube 2 | |z j - (r.1 : ℝ) * meshRho p m R.P0 m| < R.zeta}
              ≤ volume (Set.pi Set.univ (fun i : Fin 2 =>
                  if i = j then Set.Ioo ((r.1 : ℝ) * meshRho p m R.P0 m - R.zeta)
                                         ((r.1 : ℝ) * meshRho p m R.P0 m + R.zeta)
                  else Set.Ioo (0 : ℝ) 1)) := measure_mono hstrip_sub
            _ = ENNReal.ofReal (2 * R.zeta) := by
                rw [MeasureTheory.volume_pi_pi, Finset.prod_eq_single j]
                · simp only [↓reduceIte, Real.volume_Ioo]; congr 1; ring
                · intro i _ hij; simp [hij, Real.volume_Ioo]
                · intro h; exact absurd (Finset.mem_univ _) h
      _ = ENNReal.ofReal (2 * ((2 ^ rhoExp p m R.P0 m + 1 : ℕ) : ℝ) * (2 * R.zeta)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; ring
      _ ≤ ENNReal.ofReal (tau m ^ conjExp p) := by
          apply ENNReal.ofReal_le_ofReal
          have hζ : R.zeta ≤ tau m ^ conjExp p * meshRho p m R.P0 m / 8 :=
            le_trans R.hzeta_le (min_le_right _ _)
          have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ rhoExp p m R.P0 m := one_le_pow₀ (by norm_num)
          have hinv : (2 : ℝ) ^ rhoExp p m R.P0 m * meshRho p m R.P0 m = 1 := by
            unfold meshRho; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
          have hpos_ζ : 0 < R.zeta := R.hzeta_pos
          calc 2 * ((2 ^ rhoExp p m R.P0 m + 1 : ℕ) : ℝ) * (2 * R.zeta)
              = 4 * ((2 : ℝ) ^ rhoExp p m R.P0 m + 1) * R.zeta := by push_cast; ring
            _ ≤ 4 * (2 * (2 : ℝ) ^ rhoExp p m R.P0 m) * R.zeta := by nlinarith
            _ = 8 * (2 : ℝ) ^ rhoExp p m R.P0 m * R.zeta := by ring
            _ ≤ 8 * (2 : ℝ) ^ rhoExp p m R.P0 m * (tau m ^ conjExp p * meshRho p m R.P0 m / 8) := by
                gcongr
            _ = tau m ^ conjExp p * ((2 : ℝ) ^ rhoExp p m R.P0 m * meshRho p m R.P0 m) := by ring
            _ = tau m ^ conjExp p := by rw [hinv, mul_one]

/-! ### 5. Lemma 6.1: Coarse-Grid Localization `(L)` -/

/-- Number of complete aligned intervals of step `Δ` strictly inside `(a, a + w)` has total length
at least `w - 2 Δ`. -/
lemma aligned_intervals_length_ge {a w Δ : ℝ} (hΔ : 0 < Δ) (_hw : 2 * Δ ≤ w) :
    let lo : ℤ := ⌈a / Δ⌉
    let hi : ℤ := ⌊(a + w) / Δ⌋ - 1
    w - 2 * Δ ≤ ((max 0 (hi - lo + 1) : ℤ) : ℝ) * Δ ∧
    ∀ r : ℤ, lo ≤ r → r ≤ hi → a ≤ (r : ℝ) * Δ ∧ ((r : ℝ) + 1) * Δ ≤ a + w := by
  intro lo hi
  have hlo : a ≤ (lo : ℝ) * Δ := by
    have := Int.le_ceil (a / Δ)
    have := mul_le_mul_of_nonneg_right this (le_of_lt hΔ)
    rwa [div_mul_cancel₀ _ (ne_of_gt hΔ)] at this
  have hlo_lt : (lo : ℝ) * Δ < a + Δ := by
    have := Int.ceil_lt_add_one (a / Δ)
    have := mul_lt_mul_of_pos_right this hΔ
    rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hΔ)] at this
    exact this
  have hhi_le : ((hi : ℝ) + 1) * Δ ≤ a + w := by
    have h1 : ((hi : ℝ) + 1) = (⌊(a + w) / Δ⌋ : ℝ) := by simp [hi]
    rw [h1]
    have := Int.floor_le ((a + w) / Δ)
    have := mul_le_mul_of_nonneg_right this (le_of_lt hΔ)
    rwa [div_mul_cancel₀ _ (ne_of_gt hΔ)] at this
  have hhi_gt : a + w - Δ < ((hi : ℝ) + 1) * Δ := by
    have h1 : ((hi : ℝ) + 1) = (⌊(a + w) / Δ⌋ : ℝ) := by simp [hi]
    rw [h1]
    have := Int.sub_one_lt_floor ((a + w) / Δ)
    have := mul_lt_mul_of_pos_right this hΔ
    rwa [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hΔ)] at this
  constructor
  · have hdiff_ge : w - 2 * Δ ≤ ((hi - lo + 1 : ℤ) : ℝ) * Δ := by
      push_cast
      linarith
    have hmax : ((hi - lo + 1 : ℤ) : ℝ) ≤ ((max 0 (hi - lo + 1) : ℤ) : ℝ) := by
      exact_mod_cast le_max_right (0 : ℤ) (hi - lo + 1)
    nlinarith
  · intro r hrl hrh
    have hrl' : (lo : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrl
    have hrh' : (r : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hrh
    exact ⟨le_trans hlo (mul_le_mul_of_nonneg_right hrl' (le_of_lt hΔ)),
           le_trans (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hΔ)) hhi_le⟩

/-- Inside an open cube `Q_cell = axisCube q₀ side` containing `x₀`, for any `0 < w ≤ side`
there is a subcube `K = axisCube low w ⊆ Q_cell` such that `∀ y ∈ K, ∀ j, |y j - x₀ j| ≤ w`. -/
lemma exists_subcube_near_point {d : ℕ} {q₀ x₀ : Euc d} {side w : ℝ}
    (hx₀ : x₀ ∈ axisCube q₀ side) (_hw_pos : 0 < w) (hw_le : w ≤ side) :
    ∃ low : Euc d, axisCube low w ⊆ axisCube q₀ side ∧
      ∀ y ∈ axisCube low w, ∀ j : Fin d, |y j - x₀ j| ≤ w := by
  refine ⟨fun j => max (q₀ j) (min (x₀ j) (q₀ j + side - w)), ?_, ?_⟩
  · intro y hy j _
    have hyj := hy j (Set.mem_univ j)
    simp only [Set.mem_Ioo] at hyj ⊢
    constructor
    · exact lt_of_le_of_lt (le_max_left _ _) hyj.1
    · have hmax_le : max (q₀ j) (min (x₀ j) (q₀ j + side - w)) ≤ q₀ j + side - w :=
        max_le (by linarith) (min_le_right _ _)
      linarith [hyj.2]
  · intro y hy j
    have hyj := hy j (Set.mem_univ j)
    have hxj := hx₀ j (Set.mem_univ j)
    simp only [Set.mem_Ioo] at hyj hxj
    have hlow_le : max (q₀ j) (min (x₀ j) (q₀ j + side - w)) ≤ x₀ j :=
      max_le (le_of_lt hxj.1) (min_le_left _ _)
    have hlow_ge : x₀ j - w ≤ max (q₀ j) (min (x₀ j) (q₀ j + side - w)) := by
      by_cases h : x₀ j ≤ q₀ j + side - w
      · rw [min_eq_left h]; exact le_trans (by linarith) (le_max_right _ _)
      · push Not at h
        rw [min_eq_right (le_of_lt h)]
        exact le_trans (by linarith [hxj.2]) (le_max_right _ _)
    rw [abs_le]
    exact ⟨by linarith [hyj.1], by linarith [hyj.2]⟩

/-- A cube `K = axisCube low w` inside a retained depth-`(j-1)` cell `Q_{j-1}` (with `8 ρ_j ≤ w`,
active depth `j > a`, `F_{j-1} = 2^{j-1}` on `Q_{j-1}`) satisfies
`∫_K F_m ≥ 2^{-d} · (2^j / 4) · w^d`. -/
lemma lintegral_densityF_m_subcube_words_ge {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m P0 j : ℕ} (hP0 : 1 ≤ P0) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (ω : StageSampleSpace d p m P0)
    (pidx : Fin d → ℕ) (hpidx : ∀ i, pidx i < 2 ^ rhoExp p m P0 (j - 1))
    {a : ℕ} (ham : a ≤ m) (hja : a < j)
    (hband : dyadicCell d (rhoExp p m P0 (j - 1)) pidx ⊆ bandSet d p m a)
    (hret : ∀ x ∈ dyadicCell d (rhoExp p m P0 (j - 1)) pidx,
      densityF d p m P0 ω (j - 1) x = (2 : ℝ) ^ (j - 1))
    {low : Euc d} {w : ℝ} (hw_ge : 16 * meshRho p m P0 j ≤ w)
    (hK_sub : axisCube low w ⊆ dyadicCell d (rhoExp p m P0 (j - 1)) pidx) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ)) * ((2 : ℝ) ^ j / 4) * w ^ d) ≤
      ∫⁻ x in axisCube low w, ENNReal.ofReal (densityF d p m P0 ω m x) ∂volume := by
  have hle : rhoExp p m P0 (j - 1) ≤ rhoExp p m P0 j := rhoExp_mono p m P0 (Nat.sub_le j 1)
  set s := subdivExp p m P0 j
  have hs8 : 8 ≤ s := subdivExp_ge_eight hP0 hj1
  set ρ := meshRho p m P0 j
  have hρ_pos : 0 < ρ := meshRho_pos p m P0 j
  have hw_pos : 0 < w := by linarith
  -- Word step size per coordinate: `4 ρ` for `d = 1`, `2 ρ` for `d = 2`.
  let wordSet (wid : Fin (wordsPerParent d p m P0 j)) : Set (Euc d) :=
    ⋃ pos : Fin 4,
      dyadicCell d (rhoExp p m P0 j)
        (fun i => pidx i * 2 ^ s + (wordPosToOffset d p m P0 j (wid, pos) i).1)
  -- Distinct words have pairwise disjoint `wordSet`
  have hword_disj : Pairwise (fun w₁ w₂ => Disjoint (wordSet w₁) (wordSet w₂)) := by
    intro w₁ w₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases Set.mem_iUnion.mp hx₁ with ⟨p₁, hp₁⟩
    rcases Set.mem_iUnion.mp hx₂ with ⟨p₂, hp₂⟩
    have h1 := localWordAndPos_of_wordPosToOffset hd hP0 hj1 pidx hpidx (w₁, p₁) hp₁
    have h2 := localWordAndPos_of_wordPosToOffset hd hP0 hj1 pidx hpidx (w₂, p₂) hp₂
    rw [h1] at h2
    exact hne (Prod.mk.inj h2).1
  -- Filter words whose `wordSet` is contained in `axisCube low w`
  let goodWords : Finset (Fin (wordsPerParent d p m P0 j)) :=
    Finset.univ.filter (fun wid => wordSet wid ⊆ axisCube low w)
  have hU_sub : (⋃ wid ∈ goodWords, wordSet wid) ⊆ axisCube low w :=
    Set.iUnion₂_subset fun wid hw => (Finset.mem_filter.mp hw).2
  have hmeas_w : ∀ wid, MeasurableSet (wordSet wid) := fun wid =>
    MeasurableSet.iUnion fun _ => (isOpen_dyadicCell _ _ _).measurableSet
  -- Count lower bound on `goodWords.card`
  have hcard_ge : (2 : ℝ) ^ (-(d : ℤ)) * w ^ d ≤
      (goodWords.card : ℝ) * (4 * ρ ^ d) := by
    rcases hd with rfl | rfl
    · -- `d = 1`: word width is `Δ = 4 ρ`, `2 Δ = 8 ρ ≤ w`, so complete words cover length ≥ `w - 8 ρ ≥ w / 2`
      set Δ : ℝ := 4 * ρ
      have hΔ_pos : 0 < Δ := by positivity
      have h2Δ : 2 * Δ ≤ w := by
        have hΔeq : Δ = 4 * meshRho p m P0 j := rfl
        linarith [hw_ge, hΔeq]
      have haligned := aligned_intervals_length_ge (a := low 0) (w := w) hΔ_pos h2Δ
      set lo : ℤ := ⌈low 0 / Δ⌉
      set hi : ℤ := ⌊(low 0 + w) / Δ⌋ - 1
      have hlen : w / 2 ≤ ((max 0 (hi - lo + 1) : ℤ) : ℝ) * Δ := by
        have h1 : w - 2 * Δ ≤ ((max 0 (hi - lo + 1) : ℤ) : ℝ) * Δ := haligned.1
        have hΔeq : Δ = 4 * meshRho p m P0 j := rfl
        rw [hΔeq] at h1 ⊢; linarith [hw_ge]
      -- Each `r ∈ [lo, hi]` gives a distinct `wid ∈ goodWords`!
      set N : ℕ := Int.toNat (max 0 (hi - lo + 1))
      have hN_cast : (N : ℝ) = ((max 0 (hi - lo + 1) : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (le_max_left 0 _)
      -- Map `t : Fin N` to `wid ∈ goodWords`
      have hpar_bounds : (pidx 0 : ℝ) * meshRho p m P0 (j - 1) ≤ low 0 ∧
          low 0 + w ≤ ((pidx 0 : ℝ) + 1) * meshRho p m P0 (j - 1) := by
        have h1 : ∀ ε > 0, ε < w → low 0 + ε ∈ Set.Ioo ((pidx 0 : ℝ) * meshRho p m P0 (j - 1))
            ((pidx 0 : ℝ) * meshRho p m P0 (j - 1) + meshRho p m P0 (j - 1)) := by
          intro ε hε hεw
          have hx : (fun _ : Fin 1 => low 0 + ε) ∈ axisCube low w := by
            intro i _; have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0; exact ⟨by linarith, by linarith⟩
          exact hK_sub hx 0 (Set.mem_univ 0)
        have hlo_ge : (pidx 0 : ℝ) * meshRho p m P0 (j - 1) ≤ low 0 := by
          by_contra hc; push Not at hc
          set ε := min (w / 2) (((pidx 0 : ℝ) * meshRho p m P0 (j - 1) - low 0) / 2)
          have hε : 0 < ε := lt_min (by linarith) (by linarith)
          have := (h1 ε hε (lt_of_le_of_lt (min_le_left _ _) (by linarith))).1
          have := min_le_right (w / 2) (((pidx 0 : ℝ) * meshRho p m P0 (j - 1) - low 0) / 2)
          linarith
        have hhi_le : low 0 + w ≤ ((pidx 0 : ℝ) + 1) * meshRho p m P0 (j - 1) := by
          by_contra hc; push Not at hc
          set ε := w - min (w / 2) ((low 0 + w - ((pidx 0 : ℝ) + 1) * meshRho p m P0 (j - 1)) / 2)
          have hε : 0 < ε := by
            have := min_le_left (w / 2) ((low 0 + w - ((pidx 0 : ℝ) + 1) * meshRho p m P0 (j - 1)) / 2)
            linarith
          have hεw : ε < w := by
            have : 0 < min (w / 2) ((low 0 + w - ((pidx 0 : ℝ) + 1) * meshRho p m P0 (j - 1)) / 2) :=
              lt_min (by linarith) (by linarith)
            linarith
          have := (h1 ε hε hεw).2
          have := min_le_right (w / 2) ((low 0 + w - ((pidx 0 : ℝ) + 1) * meshRho p m P0 (j - 1)) / 2)
          linarith
        exact ⟨hlo_ge, hhi_le⟩
      have hH_eq : (wordsPerParent 1 p m P0 j : ℝ) * Δ = meshRho p m P0 (j - 1) := by
        unfold wordsPerParent meshRho
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        simp only [Δ, one_mul, ρ, meshRho, Nat.cast_pow, Nat.cast_ofNat]
        rw [← mul_assoc, mul_comm _ (4 : ℝ), h4, ← pow_add, Nat.add_sub_cancel' (by omega),
            ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
        have hs_eq : rhoExp p m P0 (j - 1) + s = rhoExp p m P0 j := Nat.add_sub_cancel' hle
        omega
      -- Every `r ∈ [lo, hi]` lies in `[pidx 0 * H, (pidx 0 + 1) * H - 1]`
      have hcard_le : N ≤ goodWords.card := by
        let f : Fin N → Fin (wordsPerParent 1 p m P0 j) := fun t =>
          let r : ℤ := lo + t.1
          have hr_le : r ≤ hi := by
            have ht : (t.1 : ℤ) < max 0 (hi - lo + 1) := by
              have := t.2; omega
            have hpos_m : 0 < max 0 (hi - lo + 1) := by omega
            have : max 0 (hi - lo + 1) = hi - lo + 1 := by omega
            omega
          have hbounds := haligned.2 r (by omega) hr_le
          have hr_ge_par : (pidx 0 * wordsPerParent 1 p m P0 j : ℤ) ≤ r := by
            have h1 : (pidx 0 * wordsPerParent 1 p m P0 j : ℝ) * Δ ≤ (r : ℝ) * Δ := by
              calc (pidx 0 * wordsPerParent 1 p m P0 j : ℝ) * Δ
                  = (pidx 0 : ℝ) * ((wordsPerParent 1 p m P0 j : ℝ) * Δ) := by ring
                _ = (pidx 0 : ℝ) * meshRho p m P0 (j - 1) := by rw [hH_eq]
                _ ≤ low 0 := hpar_bounds.1
                _ ≤ (r : ℝ) * Δ := hbounds.1
            have := le_of_mul_le_mul_right h1 hΔ_pos
            exact_mod_cast this
          have hr_lt_par : r < ((pidx 0 + 1) * wordsPerParent 1 p m P0 j : ℤ) := by
            have h1 : ((r : ℝ) + 1) * Δ ≤ ((pidx 0 + 1 : ℕ) * wordsPerParent 1 p m P0 j : ℝ) * Δ := by
              calc ((r : ℝ) + 1) * Δ ≤ low 0 + w := hbounds.2
                _ ≤ ((pidx 0 : ℝ) + 1) * meshRho p m P0 (j - 1) := hpar_bounds.2
                _ = ((pidx 0 + 1 : ℕ) * wordsPerParent 1 p m P0 j : ℝ) * Δ := by
                    rw [← hH_eq]; push_cast; ring
            have := le_of_mul_le_mul_right h1 hΔ_pos
            have : r + 1 ≤ ((pidx 0 + 1) * wordsPerParent 1 p m P0 j : ℤ) := by exact_mod_cast this
            omega
          ⟨Int.toNat (r - (pidx 0 * wordsPerParent 1 p m P0 j : ℤ)), by
            have hH : ((pidx 0 + 1) * wordsPerParent 1 p m P0 j : ℤ) =
                (pidx 0 * wordsPerParent 1 p m P0 j : ℤ) + wordsPerParent 1 p m P0 j := by ring
            omega⟩
        have hf_inj : Function.Injective f := by
          intro t₁ t₂ heq
          have hval : (f t₁).1 = (f t₂).1 := congrArg Fin.val heq
          -- Both arguments of `Int.toNat` are nonnegative
          have hpos_m : 0 < max 0 (hi - lo + 1) := by have := t₁.2; omega
          have h1 : (pidx 0 * wordsPerParent 1 p m P0 j : ℤ) ≤ lo + t₁.1 := by
            have hr_le : lo + t₁.1 ≤ hi := by have := t₁.2; omega
            have hbounds := haligned.2 (lo + t₁.1) (by omega) hr_le
            have : (pidx 0 * wordsPerParent 1 p m P0 j : ℝ) * Δ ≤ ((lo + t₁.1 : ℤ) : ℝ) * Δ := by
              calc _ = (pidx 0 : ℝ) * meshRho p m P0 (j - 1) := by rw [mul_assoc, hH_eq]
                _ ≤ low 0 := hpar_bounds.1
                _ ≤ _ := hbounds.1
            exact_mod_cast le_of_mul_le_mul_right this hΔ_pos
          have h2 : (pidx 0 * wordsPerParent 1 p m P0 j : ℤ) ≤ lo + t₂.1 := by
            have hr_le : lo + t₂.1 ≤ hi := by have := t₂.2; omega
            have hbounds := haligned.2 (lo + t₂.1) (by omega) hr_le
            have : (pidx 0 * wordsPerParent 1 p m P0 j : ℝ) * Δ ≤ ((lo + t₂.1 : ℤ) : ℝ) * Δ := by
              calc _ = (pidx 0 : ℝ) * meshRho p m P0 (j - 1) := by rw [mul_assoc, hH_eq]
                _ ≤ low 0 := hpar_bounds.1
                _ ≤ _ := hbounds.1
            exact_mod_cast le_of_mul_le_mul_right this hΔ_pos
          dsimp [f] at hval
          ext; omega
        have hf_mem : ∀ t : Fin N, f t ∈ goodWords := by
          intro t
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Set.iUnion_subset fun pos x hx => ?_⟩
          have hr_le : lo + t.1 ≤ hi := by have := t.2; omega
          have hbounds := haligned.2 (lo + t.1) (by omega) hr_le
          have hge_par : (pidx 0 * wordsPerParent 1 p m P0 j : ℤ) ≤ lo + t.1 := by
            have : (pidx 0 * wordsPerParent 1 p m P0 j : ℝ) * Δ ≤ ((lo + t.1 : ℤ) : ℝ) * Δ := by
              calc _ = (pidx 0 : ℝ) * meshRho p m P0 (j - 1) := by rw [mul_assoc, hH_eq]
                _ ≤ low 0 := hpar_bounds.1
                _ ≤ _ := hbounds.1
            exact_mod_cast le_of_mul_le_mul_right this hΔ_pos
          have hf_eq : ((f t).1 : ℝ) = ((lo + t.1 : ℤ) : ℝ) - (pidx 0 * wordsPerParent 1 p m P0 j : ℝ) := by
            dsimp [f]
            have : (Int.toNat (lo + (t.1 : ℤ) - (pidx 0 * wordsPerParent 1 p m P0 j : ℤ)) : ℤ) =
                lo + (t.1 : ℤ) - (pidx 0 * wordsPerParent 1 p m P0 j : ℤ) :=
              Int.toNat_of_nonneg (by omega)
            have := congrArg (Int.cast (R := ℝ)) this
            push_cast at this ⊢; exact this
          have h4w : 4 * (f t).1 + pos.1 < 2 ^ s := by
            have hw := (f t).2; have hp' := pos.2
            have hpow : 4 * wordsPerParent 1 p m P0 j = 2 ^ s := by
              unfold wordsPerParent; simp only [one_mul]
              have : 4 = 2 ^ 2 := by norm_num
              rw [this, ← pow_add, Nat.add_sub_cancel' (by omega)]
            omega
          have hx0 := hx 0 (Set.mem_univ 0)
          simp only [Set.mem_Ioo, wordPosToOffset, ↓reduceDIte] at hx0
          intro i _; have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
          simp only [Set.mem_Ioo]
          have h2s : (2 ^ s : ℝ) = 4 * (wordsPerParent 1 p m P0 j : ℝ) := by
            unfold wordsPerParent; simp only [one_mul]
            have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            push_cast; rw [this, ← pow_add, Nat.add_sub_cancel' (by omega)]
          have hstart : ((pidx 0 * 2 ^ s + (4 * (f t).1 + pos.1) : ℕ) : ℝ) * ρ =
              ((lo + t.1 : ℤ) : ℝ) * Δ + (pos.1 : ℝ) * ρ := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
                Nat.cast_ofNat, h2s, hf_eq]
            simp only [Δ, Int.cast_add, Int.cast_natCast]; ring
          have hpos_le3 : (pos.1 : ℝ) + 1 ≤ 4 := by exact_mod_cast Nat.succ_le_of_lt pos.2
          have hx0_1 : ((pidx 0 * 2 ^ s + (4 * (f t).1 + pos.1) : ℕ) : ℝ) * ρ < x 0 := by
            have := hx0.1
            rw [show (4 * (f t).1 + pos.1) % 2 ^ subdivExp p m P0 j = 4 * (f t).1 + pos.1 from
              Nat.mod_eq_of_lt h4w] at this
            simpa only [ρ, meshRho, s] using this
          have hx0_2 : x 0 < ((pidx 0 * 2 ^ s + (4 * (f t).1 + pos.1) : ℕ) : ℝ) * ρ + ρ := by
            have := hx0.2
            rw [show (4 * (f t).1 + pos.1) % 2 ^ subdivExp p m P0 j = 4 * (f t).1 + pos.1 from
              Nat.mod_eq_of_lt h4w] at this
            simpa only [ρ, meshRho, s] using this
          constructor
          · calc low 0 ≤ ((lo + t.1 : ℤ) : ℝ) * Δ := hbounds.1
              _ ≤ ((lo + t.1 : ℤ) : ℝ) * Δ + (pos.1 : ℝ) * ρ := by
                  linarith [mul_nonneg (Nat.cast_nonneg pos.1) (le_of_lt hρ_pos)]
              _ = ((pidx 0 * 2 ^ s + (4 * (f t).1 + pos.1) : ℕ) : ℝ) * ρ := hstart.symm
              _ < x 0 := hx0_1
          · calc x 0 < ((pidx 0 * 2 ^ s + (4 * (f t).1 + pos.1) : ℕ) : ℝ) * ρ + ρ := hx0_2
              _ = ((lo + t.1 : ℤ) : ℝ) * Δ + ((pos.1 : ℝ) + 1) * ρ := by rw [hstart]; ring
              _ ≤ ((lo + t.1 : ℤ) : ℝ) * Δ + 4 * ρ := by nlinarith
              _ = (((lo + t.1 : ℤ) : ℝ) + 1) * Δ := by simp only [Δ]; ring
              _ ≤ low 0 + w := hbounds.2
        calc N = (Finset.univ : Finset (Fin N)).card := by simp
          _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ goodWords.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun t _ => hf_mem t)
      have hcard_r : (N : ℝ) ≤ (goodWords.card : ℝ) := by exact_mod_cast hcard_le
      calc (2 : ℝ) ^ (-(1 : ℤ)) * w ^ 1 = w / 2 := by norm_num; ring
        _ ≤ (N : ℝ) * Δ := by rw [hN_cast]; exact hlen
        _ ≤ (goodWords.card : ℝ) * (4 * ρ ^ 1) := by simp only [pow_one]; nlinarith
    · -- `d = 2`: each coordinate has word step `Δ = 2 ρ`, `2 Δ = 4 ρ ≤ 8 ρ ≤ w`, so ≥ `w - 4 ρ ≥ w / 2` per coord
      set Δ : ℝ := 2 * ρ
      have hΔ_pos : 0 < Δ := by positivity
      have haligned : ∀ i : Fin 2,
          w - 2 * Δ ≤ ((max 0 ((⌊(low i + w) / Δ⌋ - 1) - ⌈low i / Δ⌉ + 1) : ℤ) : ℝ) * Δ ∧
          ∀ r : ℤ, ⌈low i / Δ⌉ ≤ r → r ≤ ⌊(low i + w) / Δ⌋ - 1 →
            low i ≤ (r : ℝ) * Δ ∧ ((r : ℝ) + 1) * Δ ≤ low i + w := fun i =>
        aligned_intervals_length_ge (a := low i) (w := w) hΔ_pos (by linarith)
      let lo : Fin 2 → ℤ := fun i => ⌈low i / Δ⌉
      let hi : Fin 2 → ℤ := fun i => ⌊(low i + w) / Δ⌋ - 1
      let Ni : Fin 2 → ℕ := fun i => Int.toNat (max 0 (hi i - lo i + 1))
      have hNi_cast : ∀ i, (Ni i : ℝ) = ((max 0 (hi i - lo i + 1) : ℤ) : ℝ) := fun i => by
        exact_mod_cast Int.toNat_of_nonneg (le_max_left 0 _)
      have hNi_len : ∀ i, w / 2 ≤ (Ni i : ℝ) * Δ := fun i => by
        rw [hNi_cast i]; linarith [(haligned i).1]
      set half := 2 ^ (s - 1)
      have hhalf_eq : (half : ℝ) * Δ = meshRho p m P0 (j - 1) := by
        unfold meshRho; simp only [half, Δ, ρ, meshRho, Nat.cast_pow, Nat.cast_ofNat]
        have : (2 : ℝ) ^ (s - 1) * (2 * (2 : ℝ) ^ (-(rhoExp p m P0 j : ℤ))) =
            ((2 : ℝ) ^ (s - 1) * 2) * (2 : ℝ) ^ (-(rhoExp p m P0 j : ℤ)) := by ring
        rw [this]
        have hpow : (2 : ℝ) ^ (s - 1) * 2 = (2 : ℝ) ^ s := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hpow, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
        have hs_eq : rhoExp p m P0 (j - 1) + s = rhoExp p m P0 j := Nat.add_sub_cancel' hle
        omega
      have hhalf_sq : half * half = wordsPerParent 2 p m P0 j := by
        unfold wordsPerParent; simp only [half, ← pow_add]; congr 1; omega
      have hpar_bounds : ∀ i : Fin 2,
          (pidx i : ℝ) * meshRho p m P0 (j - 1) ≤ low i ∧
          low i + w ≤ ((pidx i : ℝ) + 1) * meshRho p m P0 (j - 1) := by
        intro i
        have h1 : ∀ ε > 0, ε < w → low i + ε ∈ Set.Ioo ((pidx i : ℝ) * meshRho p m P0 (j - 1))
            ((pidx i : ℝ) * meshRho p m P0 (j - 1) + meshRho p m P0 (j - 1)) := by
          intro ε hε hεw
          have hx : (fun k : Fin 2 => low k + ε) ∈ axisCube low w := fun k _ => ⟨by linarith, by linarith⟩
          exact hK_sub hx i (Set.mem_univ i)
        constructor
        · by_contra hc; push Not at hc
          set ε := min (w / 2) (((pidx i : ℝ) * meshRho p m P0 (j - 1) - low i) / 2)
          have hε : 0 < ε := lt_min (by linarith) (by linarith)
          have := (h1 ε hε (lt_of_le_of_lt (min_le_left _ _) (by linarith))).1
          have := min_le_right (w / 2) (((pidx i : ℝ) * meshRho p m P0 (j - 1) - low i) / 2)
          linarith
        · by_contra hc; push Not at hc
          set ε := w - min (w / 2) ((low i + w - ((pidx i : ℝ) + 1) * meshRho p m P0 (j - 1)) / 2)
          have hε : 0 < ε := by
            have := min_le_left (w / 2) ((low i + w - ((pidx i : ℝ) + 1) * meshRho p m P0 (j - 1)) / 2)
            linarith
          have hεw : ε < w := by
            have : 0 < min (w / 2) ((low i + w - ((pidx i : ℝ) + 1) * meshRho p m P0 (j - 1)) / 2) :=
              lt_min (by linarith) (by linarith)
            linarith
          have := (h1 ε hε hεw).2
          have := min_le_right (w / 2) ((low i + w - ((pidx i : ℝ) + 1) * meshRho p m P0 (j - 1)) / 2)
          linarith
      have hcoord_in : ∀ (i : Fin 2) (t : Fin (Ni i)),
          (pidx i * half : ℤ) ≤ lo i + t.1 ∧ lo i + t.1 < ((pidx i + 1) * half : ℤ) := by
        intro i t
        have hr_le : lo i + (t.1 : ℤ) ≤ hi i := by
          have ht : t.1 < Int.toNat (max 0 (hi i - lo i + 1)) := t.2
          have hpos : 0 < Int.toNat (max 0 (hi i - lo i + 1)) := lt_of_le_of_lt (Nat.zero_le _) ht
          have hle_max : 0 < max 0 (hi i - lo i + 1) := by
            by_contra hc
            have h0 : Int.toNat (max 0 (hi i - lo i + 1)) = 0 := Int.toNat_of_nonpos (not_lt.mp hc)
            omega
          have hcast : (Int.toNat (max 0 (hi i - lo i + 1)) : ℤ) = hi i - lo i + 1 := by
            rw [Int.toNat_of_nonneg (le_of_lt hle_max), max_eq_right (by omega)]
          have ht' : (t.1 : ℤ) < (Int.toNat (max 0 (hi i - lo i + 1)) : ℤ) := by exact_mod_cast ht
          omega
        have hb := (haligned i).2 (lo i + (t.1 : ℤ)) (Int.le_add_of_nonneg_right (Nat.cast_nonneg _)) hr_le
        constructor
        · have : (pidx i * half : ℝ) * Δ ≤ ((lo i + t.1 : ℤ) : ℝ) * Δ := by
            calc (pidx i * half : ℝ) * Δ = (pidx i : ℝ) * ((half : ℝ) * Δ) := by ring
              _ = (pidx i : ℝ) * meshRho p m P0 (j - 1) := by rw [hhalf_eq]
              _ ≤ low i := (hpar_bounds i).1
              _ ≤ _ := hb.1
          exact_mod_cast le_of_mul_le_mul_right this hΔ_pos
        · have : (((lo i + t.1 : ℤ) : ℝ) + 1) * Δ ≤ ((pidx i + 1 : ℕ) * half : ℝ) * Δ := by
            calc (((lo i + t.1 : ℤ) : ℝ) + 1) * Δ ≤ low i + w := hb.2
              _ ≤ ((pidx i : ℝ) + 1) * meshRho p m P0 (j - 1) := (hpar_bounds i).2
              _ = ((pidx i + 1 : ℕ) * half : ℝ) * Δ := by rw [← hhalf_eq]; push_cast; ring
          have : (lo i + t.1) + 1 ≤ ((pidx i + 1) * half : ℤ) := by
            exact_mod_cast le_of_mul_le_mul_right this hΔ_pos
          omega
      let f : Fin (Ni 0) × Fin (Ni 1) → Fin (wordsPerParent 2 p m P0 j) := fun ⟨t0, t1⟩ =>
        let w0 := Int.toNat (lo 0 + t0.1 - (pidx 0 * half : ℤ))
        let w1 := Int.toNat (lo 1 + t1.1 - (pidx 1 * half : ℤ))
        have hw0 : w0 < half := by
          have := hcoord_in 0 t0
          have : ((pidx 0 + 1) * half : ℤ) = (pidx 0 * half : ℤ) + half := by ring
          omega
        have hw1 : w1 < half := by
          have := hcoord_in 1 t1
          have : ((pidx 1 + 1) * half : ℤ) = (pidx 1 * half : ℤ) + half := by ring
          omega
        ⟨w0 * half + w1, by rw [← hhalf_sq]; nlinarith⟩
      have hf_inj : Function.Injective f := by
        intro ⟨a0, a1⟩ ⟨b0, b1⟩ heq
        have hval : (f (a0, a1)).1 = (f (b0, b1)).1 := congrArg Fin.val heq
        dsimp [f] at hval
        have ha0 := hcoord_in 0 a0; have ha1 := hcoord_in 1 a1
        have hb0 := hcoord_in 0 b0; have hb1 := hcoord_in 1 b1
        have hwa1 : Int.toNat (lo 1 + a1.1 - (pidx 1 * half : ℤ)) < half := by
          have : ((pidx 1 + 1) * half : ℤ) = (pidx 1 * half : ℤ) + half := by ring
          omega
        have hwb1 : Int.toNat (lo 1 + b1.1 - (pidx 1 * half : ℤ)) < half := by
          have : ((pidx 1 + 1) * half : ℤ) = (pidx 1 * half : ℤ) + half := by ring
          omega
        have hq : Int.toNat (lo 0 + a0.1 - (pidx 0 * half : ℤ)) =
            Int.toNat (lo 0 + b0.1 - (pidx 0 * half : ℤ)) := by
          have h1 : (Int.toNat (lo 0 + a0.1 - (pidx 0 * half : ℤ)) * half +
              Int.toNat (lo 1 + a1.1 - (pidx 1 * half : ℤ))) / half =
              Int.toNat (lo 0 + a0.1 - (pidx 0 * half : ℤ)) := by
            rw [Nat.mul_comm _ half, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hwa1, add_zero]
          have h2 : (Int.toNat (lo 0 + b0.1 - (pidx 0 * half : ℤ)) * half +
              Int.toNat (lo 1 + b1.1 - (pidx 1 * half : ℤ))) / half =
              Int.toNat (lo 0 + b0.1 - (pidx 0 * half : ℤ)) := by
            rw [Nat.mul_comm _ half, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hwb1, add_zero]
          rw [← h1, ← h2, hval]
        have hr : Int.toNat (lo 1 + a1.1 - (pidx 1 * half : ℤ)) =
            Int.toNat (lo 1 + b1.1 - (pidx 1 * half : ℤ)) := by
          rw [hq] at hval; omega
        have heq0 : (a0.1 : ℤ) = (b0.1 : ℤ) := by
          have h1 : (Int.toNat (lo 0 + a0.1 - (pidx 0 * half : ℤ)) : ℤ) =
              lo 0 + a0.1 - (pidx 0 * half : ℤ) := Int.toNat_of_nonneg (by omega)
          have h2 : (Int.toNat (lo 0 + b0.1 - (pidx 0 * half : ℤ)) : ℤ) =
              lo 0 + b0.1 - (pidx 0 * half : ℤ) := Int.toNat_of_nonneg (by omega)
          have hq' : (Int.toNat (lo 0 + a0.1 - (pidx 0 * half : ℤ)) : ℤ) =
              (Int.toNat (lo 0 + b0.1 - (pidx 0 * half : ℤ)) : ℤ) := by exact_mod_cast hq
          omega
        have heq1 : (a1.1 : ℤ) = (b1.1 : ℤ) := by
          have h1 : (Int.toNat (lo 1 + a1.1 - (pidx 1 * half : ℤ)) : ℤ) =
              lo 1 + a1.1 - (pidx 1 * half : ℤ) := Int.toNat_of_nonneg (by omega)
          have h2 : (Int.toNat (lo 1 + b1.1 - (pidx 1 * half : ℤ)) : ℤ) =
              lo 1 + b1.1 - (pidx 1 * half : ℤ) := Int.toNat_of_nonneg (by omega)
          have hr' : (Int.toNat (lo 1 + a1.1 - (pidx 1 * half : ℤ)) : ℤ) =
              (Int.toNat (lo 1 + b1.1 - (pidx 1 * half : ℤ)) : ℤ) := by exact_mod_cast hr
          omega
        exact Prod.ext (Fin.ext (by exact_mod_cast heq0)) (Fin.ext (by exact_mod_cast heq1))
      have hf_mem : ∀ t, f t ∈ goodWords := by
        intro ⟨t0, t1⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Set.iUnion_subset fun pos x hx => ?_⟩
        set w0 := Int.toNat (lo 0 + t0.1 - (pidx 0 * half : ℤ))
        set w1 := Int.toNat (lo 1 + t1.1 - (pidx 1 * half : ℤ))
        have hc0 := hcoord_in 0 t0; have hc1 := hcoord_in 1 t1
        have hw0 : w0 < half := by
          have : ((pidx 0 + 1) * half : ℤ) = (pidx 0 * half : ℤ) + half := by ring
          omega
        have hw1 : w1 < half := by
          have : ((pidx 1 + 1) * half : ℤ) = (pidx 1 * half : ℤ) + half := by ring
          omega
        have h2half : 2 * half = 2 ^ s := by
          calc 2 * half = 2 ^ 1 * 2 ^ (s - 1) := by simp [half]
            _ = 2 ^ (1 + (s - 1)) := (pow_add 2 1 (s - 1)).symm
            _ = 2 ^ s := by rw [Nat.add_sub_cancel' (by omega)]
        have hf_div : (f (t0, t1)).1 / half = w0 := by
          dsimp [f]; rw [Nat.mul_comm _ half, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hw1, add_zero]
        have hf_mod : (f (t0, t1)).1 % half = w1 := by
          dsimp [f]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hw1]
        have hw0_r : (w0 : ℝ) = ((lo 0 + t0.1 : ℤ) : ℝ) - (pidx 0 * half : ℝ) := by
          have : (w0 : ℤ) = lo 0 + t0.1 - (pidx 0 * half : ℤ) := Int.toNat_of_nonneg (by omega)
          have := congrArg (Int.cast (R := ℝ)) this; push_cast at this ⊢; exact this
        have hw1_r : (w1 : ℝ) = ((lo 1 + t1.1 : ℤ) : ℝ) - (pidx 1 * half : ℝ) := by
          have : (w1 : ℤ) = lo 1 + t1.1 - (pidx 1 * half : ℤ) := Int.toNat_of_nonneg (by omega)
          have := congrArg (Int.cast (R := ℝ)) this; push_cast at this ⊢; exact this
        have hlt0 : 2 * w0 + pos.1 / 2 < 2 ^ s := by have := pos.2; omega
        have hlt1 : 2 * w1 + pos.1 % 2 < 2 ^ s := by have := pos.2; omega
        have hle0 : lo 0 + (t0.1 : ℤ) ≤ hi 0 := by
          have ht : t0.1 < Int.toNat (max 0 (hi 0 - lo 0 + 1)) := t0.2
          have hpos : 0 < Int.toNat (max 0 (hi 0 - lo 0 + 1)) := lt_of_le_of_lt (Nat.zero_le _) ht
          have hle_max : 0 < max 0 (hi 0 - lo 0 + 1) := by
            by_contra hc
            have h0 : Int.toNat (max 0 (hi 0 - lo 0 + 1)) = 0 := Int.toNat_of_nonpos (not_lt.mp hc)
            omega
          have hcast : (Int.toNat (max 0 (hi 0 - lo 0 + 1)) : ℤ) = hi 0 - lo 0 + 1 := by
            rw [Int.toNat_of_nonneg (le_of_lt hle_max), max_eq_right (by omega)]
          have ht' : (t0.1 : ℤ) < (Int.toNat (max 0 (hi 0 - lo 0 + 1)) : ℤ) := by exact_mod_cast ht
          omega
        have hle1 : lo 1 + (t1.1 : ℤ) ≤ hi 1 := by
          have ht : t1.1 < Int.toNat (max 0 (hi 1 - lo 1 + 1)) := t1.2
          have hpos : 0 < Int.toNat (max 0 (hi 1 - lo 1 + 1)) := lt_of_le_of_lt (Nat.zero_le _) ht
          have hle_max : 0 < max 0 (hi 1 - lo 1 + 1) := by
            by_contra hc
            have h0 : Int.toNat (max 0 (hi 1 - lo 1 + 1)) = 0 := Int.toNat_of_nonpos (not_lt.mp hc)
            omega
          have hcast : (Int.toNat (max 0 (hi 1 - lo 1 + 1)) : ℤ) = hi 1 - lo 1 + 1 := by
            rw [Int.toNat_of_nonneg (le_of_lt hle_max), max_eq_right (by omega)]
          have ht' : (t1.1 : ℤ) < (Int.toNat (max 0 (hi 1 - lo 1 + 1)) : ℤ) := by exact_mod_cast ht
          omega
        have hb0 := (haligned 0).2 (lo 0 + (t0.1 : ℤ)) (Int.le_add_of_nonneg_right (Nat.cast_nonneg _)) hle0
        have hb1 := (haligned 1).2 (lo 1 + (t1.1 : ℤ)) (Int.le_add_of_nonneg_right (Nat.cast_nonneg _)) hle1
        intro i _
        fin_cases i
        · have hx0 := hx 0 (Set.mem_univ 0)
          simp only [Set.mem_Ioo, wordPosToOffset, OfNat.ofNat_ne_one,
            ↓reduceDIte, Fin.val_zero, ↓reduceIte] at hx0
          have h2half_r : (2 ^ s : ℝ) = 2 * (half : ℝ) := by exact_mod_cast h2half.symm
          have hstart : ((pidx 0 * 2 ^ s + (2 * w0 + pos.1 / 2) : ℕ) : ℝ) * ρ =
              ((lo 0 + t0.1 : ℤ) : ℝ) * Δ + (pos.1 / 2 : ℕ) * ρ := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
                h2half_r, hw0_r]
            simp only [Δ, Int.cast_add, Int.cast_natCast]; ring
          have hp_le1 : ((pos.1 / 2 : ℕ) : ℝ) + 1 ≤ 2 := by
            have : pos.1 / 2 < 2 := by have := pos.2; omega
            exact_mod_cast Nat.succ_le_of_lt this
          have hdiv0 : (f (t0, t1)).1 / 2 ^ (subdivExp p m P0 j - 1) = w0 := hf_div
          have hmod0 : (2 * w0 + pos.1 / 2) % 2 ^ subdivExp p m P0 j = 2 * w0 + pos.1 / 2 :=
            Nat.mod_eq_of_lt hlt0
          have hx0_1 : ((pidx 0 * 2 ^ s + (2 * w0 + pos.1 / 2) : ℕ) : ℝ) * ρ < x 0 := by
            have := hx0.1; rw [hdiv0, hmod0] at this; simpa only [ρ, meshRho, s] using this
          have hx0_2 : x 0 < ((pidx 0 * 2 ^ s + (2 * w0 + pos.1 / 2) : ℕ) : ℝ) * ρ + ρ := by
            have := hx0.2; rw [hdiv0, hmod0] at this; simpa only [ρ, meshRho, s] using this
          simp only [Set.mem_Ioo]
          constructor
          · calc low 0 ≤ ((lo 0 + t0.1 : ℤ) : ℝ) * Δ := hb0.1
              _ ≤ ((lo 0 + t0.1 : ℤ) : ℝ) * Δ + (pos.1 / 2 : ℕ) * ρ := by
                  linarith [mul_nonneg (Nat.cast_nonneg (pos.1 / 2)) (le_of_lt hρ_pos)]
              _ = _ := hstart.symm
              _ < x 0 := hx0_1
          · calc x 0 < ((pidx 0 * 2 ^ s + (2 * w0 + pos.1 / 2) : ℕ) : ℝ) * ρ + ρ := hx0_2
              _ = ((lo 0 + t0.1 : ℤ) : ℝ) * Δ + (((pos.1 / 2 : ℕ) : ℝ) + 1) * ρ := by rw [hstart]; ring
              _ ≤ ((lo 0 + t0.1 : ℤ) : ℝ) * Δ + 2 * ρ := by nlinarith
              _ = (((lo 0 + t0.1 : ℤ) : ℝ) + 1) * Δ := by simp only [Δ]; ring
              _ ≤ low 0 + w := hb0.2
        · have hx1 := hx 1 (Set.mem_univ 1)
          have h10 : (1 : Fin 2).1 ≠ 0 := Nat.one_ne_zero
          simp only [Set.mem_Ioo, wordPosToOffset, OfNat.ofNat_ne_one,
            ↓reduceDIte, h10, ↓reduceIte] at hx1
          have h2half_r : (2 ^ s : ℝ) = 2 * (half : ℝ) := by exact_mod_cast h2half.symm
          have hstart : ((pidx 1 * 2 ^ s + (2 * w1 + pos.1 % 2) : ℕ) : ℝ) * ρ =
              ((lo 1 + t1.1 : ℤ) : ℝ) * Δ + (pos.1 % 2 : ℕ) * ρ := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
                h2half_r, hw1_r]
            simp only [Δ, Int.cast_add, Int.cast_natCast]; ring
          have hp_le1 : ((pos.1 % 2 : ℕ) : ℝ) + 1 ≤ 2 := by
            have : pos.1 % 2 < 2 := Nat.mod_lt _ (by decide)
            exact_mod_cast Nat.succ_le_of_lt this
          have hmod_f1 : (f (t0, t1)).1 % 2 ^ (subdivExp p m P0 j - 1) = w1 := hf_mod
          have hmod1 : (2 * w1 + pos.1 % 2) % 2 ^ subdivExp p m P0 j = 2 * w1 + pos.1 % 2 :=
            Nat.mod_eq_of_lt hlt1
          have hx1_1 : ((pidx 1 * 2 ^ s + (2 * w1 + pos.1 % 2) : ℕ) : ℝ) * ρ < x 1 := by
            have := hx1.1; rw [hmod_f1, hmod1] at this; simpa only [ρ, meshRho, s] using this
          have hx1_2 : x 1 < ((pidx 1 * 2 ^ s + (2 * w1 + pos.1 % 2) : ℕ) : ℝ) * ρ + ρ := by
            have := hx1.2; rw [hmod_f1, hmod1] at this; simpa only [ρ, meshRho, s] using this
          simp only [Set.mem_Ioo]
          constructor
          · calc low 1 ≤ ((lo 1 + t1.1 : ℤ) : ℝ) * Δ := hb1.1
              _ ≤ ((lo 1 + t1.1 : ℤ) : ℝ) * Δ + (pos.1 % 2 : ℕ) * ρ := by
                  linarith [mul_nonneg (Nat.cast_nonneg (pos.1 % 2)) (le_of_lt hρ_pos)]
              _ = _ := hstart.symm
              _ < x 1 := hx1_1
          · calc x 1 < ((pidx 1 * 2 ^ s + (2 * w1 + pos.1 % 2) : ℕ) : ℝ) * ρ + ρ := hx1_2
              _ = ((lo 1 + t1.1 : ℤ) : ℝ) * Δ + (((pos.1 % 2 : ℕ) : ℝ) + 1) * ρ := by rw [hstart]; ring
              _ ≤ ((lo 1 + t1.1 : ℤ) : ℝ) * Δ + 2 * ρ := by nlinarith
              _ = (((lo 1 + t1.1 : ℤ) : ℝ) + 1) * Δ := by simp only [Δ]; ring
              _ ≤ low 1 + w := hb1.2
      have hcard_le : Ni 0 * Ni 1 ≤ goodWords.card := by
        calc Ni 0 * Ni 1 = (Finset.univ : Finset (Fin (Ni 0) × Fin (Ni 1))).card := by simp
          _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ goodWords.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun t _ => hf_mem t)
      have hcard_r : (Ni 0 : ℝ) * (Ni 1 : ℝ) ≤ (goodWords.card : ℝ) := by exact_mod_cast hcard_le
      calc (2 : ℝ) ^ (-(2 : ℤ)) * w ^ 2 = (w / 2) * (w / 2) := by norm_num; ring
        _ ≤ ((Ni 0 : ℝ) * Δ) * ((Ni 1 : ℝ) * Δ) := mul_le_mul (hNi_len 0) (hNi_len 1) (by positivity) (by positivity)
        _ = ((Ni 0 : ℝ) * (Ni 1 : ℝ)) * (4 * ρ ^ 2) := by simp only [Δ]; ring
        _ ≤ (goodWords.card : ℝ) * (4 * ρ ^ 2) := by gcongr
  -- Now sum the per-word lower bound over `goodWords`
  calc ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ)) * ((2 : ℝ) ^ j / 4) * w ^ d)
      = ENNReal.ofReal (((2 : ℝ) ^ (-(d : ℤ)) * w ^ d) * ((2 : ℝ) ^ j / 4)) := by ring_nf
    _ ≤ ENNReal.ofReal (((goodWords.card : ℝ) * (4 * ρ ^ d)) * ((2 : ℝ) ^ j / 4)) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right hcard_ge (by positivity)
    _ = (goodWords.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ j * ρ ^ d) := by
        have : ((goodWords.card : ℝ) * (4 * ρ ^ d)) * ((2 : ℝ) ^ j / 4) =
            (goodWords.card : ℝ) * ((2 : ℝ) ^ j * ρ ^ d) := by ring
        rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ = ∑ _wid ∈ goodWords, ENNReal.ofReal ((2 : ℝ) ^ j * ρ ^ d) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ wid ∈ goodWords, ∫⁻ x in wordSet wid, ENNReal.ofReal (densityF d p m P0 ω m x) ∂volume :=
        Finset.sum_le_sum fun wid _ =>
          lintegral_densityF_m_word_ge hd hp hP0 hj1 hjm ω pidx hpidx ham hja hband hret wid
    _ = ∫⁻ x in ⋃ wid ∈ goodWords, wordSet wid,
          ENNReal.ofReal (densityF d p m P0 ω m x) ∂volume :=
        (lintegral_biUnion_finset (fun w₁ _ w₂ _ hne => hword_disj hne) (fun w _ => hmeas_w w) _).symm
    _ ≤ ∫⁻ x in axisCube low w, ENNReal.ofReal (densityF d p m P0 ω m x) ∂volume :=
        lintegral_mono_set hU_sub

end LocalWeights

open LocalWeights in
/-- **Lemma 6.1 (Local average bound `(L)`).** -/
theorem lem_6_1_local_proved
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (m : ℕ) (hm : 1 ≤ m) (R : StageRealization d p m)
    (T : Homothety d) (t : Tile d p m)
    (cI : Euc d) (l : ℝ) (hl : 0 < l)
    (hmeet : 0 < volume (t.image T ∩ axisCube cI l))
    (hside : l ≤ t.scaledSide T)
    (k : ℕ) (hka : t.a.1 < k) (hkm : k ≤ m)
    (hk_lt : l < betaLevel p m R.P0 k * T.L)
    (hk_max : k < m → betaLevel p m R.P0 (k + 1) * T.L ≤ l) :
    ∀ᵐ z ∂(volume.restrict (t.image T ∩ axisCube cI l)),
      ENNReal.ofReal (T.pushFn (R.F k) z) ≤
        ENNReal.ofReal ((112 : ℝ) ^ d) *
          lavg d (concentricCube cI l 7)
            (fun x => ENNReal.ofReal (if x ∈ t.image T then T.pushFn (R.F m) x else 0)) := by
  have hP0_1 : 1 ≤ R.P0 := le_trans (by decide : 1 ≤ 2) R.hP0
  have hstep : ∀ j ∈ Finset.Icc 1 m, 1024 * meshRho p m R.P0 j ≤ meshRho p m R.P0 (j - 1) :=
    fun j hj => meshRho_step_1024 R.hP0 (Finset.mem_Icc.mp hj).1
  have hk1 : 1 ≤ k := by omega
  -- Restrict to points `z ∈ t.image T ∩ axisCube cI l` whose preimage `T.inv z` is off depth-`k` grid lines
  have hmeas_int : MeasurableSet (t.image T ∩ axisCube cI l) := by
    rw [tile_image_eq_axisCube t hd hp T]
    exact (isOpen_axisCube _ _).measurableSet.inter (isOpen_axisCube _ _).measurableSet
  have hae_off : ∀ᵐ z ∂volume, OffGridLines d p m R.P0 k (T.inv z) := by
    rw [ae_iff]
    have hEq : {z : Euc d | ¬ OffGridLines d p m R.P0 k (T.inv z)} =
        T.apply '' {x : Euc d | ¬ OffGridLines d p m R.P0 k x} :=
      homothety_inv_preimage_eq_image T {x : Euc d | ¬ OffGridLines d p m R.P0 k x}
    rw [hEq, volume_homothety_image, volume_not_offGridLines, mul_zero]
  rw [ae_restrict_iff' hmeas_int]
  filter_upwards [hae_off] with z hoff ⟨hzP, hzI⟩
  set x₀ := T.inv z with hx₀_def
  have hx₀_t : x₀ ∈ t.toSet := by rwa [Tile.image, ← homothety_inv_preimage_eq_image T] at hzP
  have hx₀_Q : x₀ ∈ unitCube d := tile_toSet_subset_unitCube t hd hp hx₀_t
  have hx₀_band : x₀ ∈ bandSet d p m t.a.1 := tile_toSet_subset_bandSet t hd hp hx₀_t
  have hTz_Q : T.inv z ∈ unitCube d := hx₀_Q
  simp only [Homothety.pushFn, hTz_Q, ↓reduceIte]
  rw [← hx₀_def]
  rcases densityF_zero_or_pow hp R.ω (Nat.le_of_lt_succ t.a.2) hx₀_band k hkm with h0 | hpow
  · rw [StageRealization.F, h0]; simp
  have hmax_k : max t.a.1 k = k := Nat.max_eq_right (le_of_lt hka)
  rw [hmax_k] at hpow
  -- Otherwise `R.F k x₀ = 2^k` and `x₀` lies in a unique depth-`k` cell `Q_k ⊆ t.toSet`!
  obtain ⟨idx_k, hidx_k⟩ := mem_dyadicCell_of_offGrid (rhoExp p m R.P0 k) hx₀_Q hoff
  -- Its depth-`(k-1)` parent cell `Q_{k-1}` is also contained in `t.toSet` (since `t.toSet` is aligned with `ρ_0`!)
  have hle_par : rhoExp p m R.P0 (k - 1) ≤ rhoExp p m R.P0 k := rhoExp_mono p m R.P0 (Nat.sub_le k 1)
  let s_k := rhoExp p m R.P0 k - rhoExp p m R.P0 (k - 1)
  let pidx : Fin d → ℕ := fun j => (idx_k j).1 / 2 ^ s_k
  have hpidx : ∀ j, pidx j < 2 ^ rhoExp p m R.P0 (k - 1) := by
    intro j
    have hs' : rhoExp p m R.P0 (k - 1) + s_k = rhoExp p m R.P0 k := Nat.add_sub_cancel' hle_par
    have hpow' : 2 ^ rhoExp p m R.P0 k = 2 ^ rhoExp p m R.P0 (k - 1) * 2 ^ s_k := by rw [← pow_add, hs']
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow']; exact (idx_k j).2)
  have hQk_sub_par : dyadicCell d (rhoExp p m R.P0 k) (fun j => (idx_k j).1) ⊆
      dyadicCell d (rhoExp p m R.P0 (k - 1)) pidx := by
    have hEq : (fun j => (idx_k j).1) = fun j => pidx j * 2 ^ s_k + ((idx_k j).1 % 2 ^ s_k) := by
      ext j; simp only [pidx]
      linarith [Nat.div_add_mod (idx_k j).1 (2 ^ s_k), Nat.mul_comm (2 ^ s_k) ((idx_k j).1 / 2 ^ s_k)]
    have hc := dyadicCell_subcell_subset (d := d) hle_par pidx
      (fun j => ⟨(idx_k j).1 % 2 ^ s_k, Nat.mod_lt _ (by positivity)⟩)
    simpa [← hEq, s_k] using hc
  have hx₀_par : x₀ ∈ dyadicCell d (rhoExp p m R.P0 (k - 1)) pidx := hQk_sub_par hidx_k
  -- Both `Q_k` and `Q_{k-1}` are subsets of `t.toSet`! (Since `t.toSet` is a cube whose endpoints are multiples of `ρ_0`, hence multiples of `ρ_{k-1}`!)
  have hpar_sub_t : dyadicCell d (rhoExp p m R.P0 (k - 1)) pidx ⊆ t.toSet := by
    have hle0 : bandExp p m ≤ rhoExp p m R.P0 (k - 1) := by
      rw [← rhoExp_zero p m R.P0]; exact rhoExp_mono p m R.P0 (Nat.zero_le _)
    have hmult : ∀ c : ℝ, (∃ N : ℤ, c = (N : ℝ) * bandPt p m) →
        ∃ M : ℤ, c = (M : ℝ) * meshRho p m R.P0 (k - 1) := by
      rintro c ⟨N, rfl⟩
      refine ⟨N * (2 ^ (rhoExp p m R.P0 (k - 1) - bandExp p m) : ℕ), ?_⟩
      unfold bandPt meshRho
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
          ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; omega
    have hint_sub : ∀ (j : Fin d) (A B : ℝ),
        (∃ M : ℤ, A = (M : ℝ) * meshRho p m R.P0 (k - 1)) →
        (∃ M : ℤ, B = (M : ℝ) * meshRho p m R.P0 (k - 1)) →
        A < x₀ j → x₀ j < B →
        ∀ y ∈ dyadicCell d (rhoExp p m R.P0 (k - 1)) pidx, A < y j ∧ y j < B := by
      intro j A B ⟨MA, hMA⟩ ⟨MB, hMB⟩ hAx hBx y hy
      have hρ_pos : 0 < meshRho p m R.P0 (k - 1) := meshRho_pos p m R.P0 (k - 1)
      have hx0j := hx₀_par j (Set.mem_univ j)
      have hyj := hy j (Set.mem_univ j)
      simp only [Set.mem_Ioo] at hx0j hyj
      have hx0j1 : (pidx j : ℝ) * meshRho p m R.P0 (k - 1) < x₀ j := by simpa [meshRho] using hx0j.1
      have hx0j2 : x₀ j < (pidx j : ℝ) * meshRho p m R.P0 (k - 1) + meshRho p m R.P0 (k - 1) := by
        simpa [meshRho] using hx0j.2
      have hMA_le : MA ≤ (pidx j : ℤ) := by
        have : (MA : ℝ) * meshRho p m R.P0 (k - 1) < ((pidx j : ℝ) + 1) * meshRho p m R.P0 (k - 1) := by
          rw [← hMA]; linarith
        have : (MA : ℝ) < (pidx j : ℝ) + 1 := lt_of_mul_lt_mul_right this (le_of_lt hρ_pos)
        have : MA < (pidx j : ℤ) + 1 := by exact_mod_cast this
        omega
      have hMB_ge : (pidx j : ℤ) + 1 ≤ MB := by
        have : (pidx j : ℝ) * meshRho p m R.P0 (k - 1) < (MB : ℝ) * meshRho p m R.P0 (k - 1) := by
          rw [← hMB]; linarith
        have : (pidx j : ℝ) < (MB : ℝ) := lt_of_mul_lt_mul_right this (le_of_lt hρ_pos)
        have : (pidx j : ℤ) < MB := by exact_mod_cast this
        omega
      constructor
      · calc A = (MA : ℝ) * meshRho p m R.P0 (k - 1) := hMA
          _ ≤ (pidx j : ℝ) * meshRho p m R.P0 (k - 1) := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hMA_le) (le_of_lt hρ_pos)
          _ < y j := by simpa [meshRho] using hyj.1
      · calc y j < (pidx j : ℝ) * meshRho p m R.P0 (k - 1) + meshRho p m R.P0 (k - 1) := by
              simpa [meshRho] using hyj.2
          _ = (((pidx j : ℤ) + 1 : ℤ) : ℝ) * meshRho p m R.P0 (k - 1) := by push_cast; ring
          _ ≤ (MB : ℝ) * meshRho p m R.P0 (k - 1) := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hMB_ge) (le_of_lt hρ_pos)
          _ = B := hMB.symm
    have hpt_mult : ∀ a ≤ m, ∃ N : ℤ, bandPt p a = (N : ℝ) * bandPt p m := by
      intro a ham
      refine ⟨(2 ^ (bandExp p m - bandExp p a) : ℕ), ?_⟩
      unfold bandPt
      have hle' : bandExp p a ≤ bandExp p m := bandExp_mono hp ham
      rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    rw [tile_toSet_eq_axisCube t hd hp] at hx₀_t ⊢
    intro y hy j _
    have hx₀j := hx₀_t j (Set.mem_univ j)
    rcases hd with rfl | rfl
    · have hj : j = 0 := Subsingleton.elim j 0; subst hj
      simp only [↓reduceIte, tileSide, Set.mem_Ioo] at hx₀j ⊢
      by_cases ha : t.a.1 < m
      · simp only [ha, ↓reduceIte] at hx₀j ⊢
        have hA := hmult _ (hpt_mult (t.a.1 + 1) (by omega))
        have hB := hmult _ (hpt_mult t.a.1 (by omega))
        have hsub := hint_sub 0 _ _ hA hB hx₀j.1 (by linarith [hx₀j.2]) y hy
        exact ⟨hsub.1, by linarith [hsub.2]⟩
      · simp only [ha, ↓reduceIte] at hx₀j ⊢
        have hA : ∃ M : ℤ, (0 : ℝ) = (M : ℝ) * meshRho p m R.P0 (k - 1) := ⟨0, by simp⟩
        have hB := hmult _ (hpt_mult m le_rfl)
        have hsub := hint_sub 0 _ _ hA hB hx₀j.1 (by linarith [hx₀j.2]) y hy
        exact ⟨hsub.1, by linarith [hsub.2]⟩
    · simp only [OfNat.ofNat_ne_one, ↓reduceIte, tileSide, Set.mem_Ioo] at hx₀j ⊢
      have hs_mult : ∃ N : ℤ, (if t.a.1 < m then bandPt p (t.a.1 + 1) else bandPt p m) =
          (N : ℝ) * bandPt p m := by
        split_ifs with ha
        · exact hpt_mult (t.a.1 + 1) (by omega)
        · exact hpt_mult m le_rfl
      rcases hs_mult with ⟨Ns, hNs⟩
      set s_val := if t.a.1 < m then bandPt p (t.a.1 + 1) else bandPt p m
      set c_idx : ℕ := if j.1 = 0 then t.ix.1 else t.iy.1
      have hc_cast : (c_idx : ℝ) = if j.1 = 0 then (t.ix.1 : ℝ) else (t.iy.1 : ℝ) := by
        simp only [c_idx]; split_ifs <;> rfl
      have hA : ∃ M : ℤ, (c_idx : ℝ) * s_val = (M : ℝ) * meshRho p m R.P0 (k - 1) :=
        hmult _ ⟨c_idx * Ns, by push_cast; rw [mul_assoc, ← hNs]⟩
      have hB : ∃ M : ℤ, ((c_idx : ℝ) + 1) * s_val = (M : ℝ) * meshRho p m R.P0 (k - 1) :=
        hmult _ ⟨(c_idx + 1) * Ns, by push_cast; rw [mul_assoc, ← hNs]⟩
      have hx0_lo : (c_idx : ℝ) * s_val < x₀ j := by rw [hc_cast]; exact hx₀j.1
      have hx0_hi : x₀ j < ((c_idx : ℝ) + 1) * s_val := by
        rw [hc_cast]; linarith [hx₀j.2, show ((if j.1 = 0 then (t.ix.1 : ℝ) else (t.iy.1 : ℝ)) + 1) * s_val =
          (if j.1 = 0 then (t.ix.1 : ℝ) else (t.iy.1 : ℝ)) * s_val + s_val by ring]
      have hsub := hint_sub j _ _ hA hB hx0_lo hx0_hi y hy
      rw [hc_cast] at hsub
      exact ⟨hsub.1, by linarith [hsub.2]⟩
  have hQk_sub_t : dyadicCell d (rhoExp p m R.P0 k) (fun j => (idx_k j).1) ⊆ t.toSet :=
    Subset.trans hQk_sub_par hpar_sub_t
  -- On `Q_k`, `R.F k = 2^k`; on `Q_{k-1}`, `R.F (k-1) = 2^{k-1}`!
  have hFk_const : ∀ y ∈ dyadicCell d (rhoExp p m R.P0 k) (fun j => (idx_k j).1),
      densityF d p m R.P0 R.ω k y = (2 : ℝ) ^ k := by
    obtain ⟨v, hv⟩ := densityF_const_on_dyadicCell hp R.ω k hkm (fun j => (idx_k j).1) (fun j => (idx_k j).2)
    have hv_eq : v = (2 : ℝ) ^ k := by rw [← hv x₀ hidx_k]; exact hpow
    intro y hy; rw [hv y hy, hv_eq]
  have hFpar_const : ∀ y ∈ dyadicCell d (rhoExp p m R.P0 (k - 1)) pidx,
      densityF d p m R.P0 R.ω (k - 1) y = (2 : ℝ) ^ (k - 1) := by
    obtain ⟨v, hv⟩ := densityF_const_on_dyadicCell hp R.ω (k - 1) (by omega) pidx hpidx
    have hx₀_pos : 0 < densityF d p m R.P0 R.ω (k - 1) x₀ := by
      by_contra hle0
      have h0 : densityF d p m R.P0 R.ω (k - 1) x₀ = 0 :=
        le_antisymm (not_lt.mp hle0) (densityF_nonneg _ _ _ _ _ _)
      have hk_eq : k = (k - 1) + 1 := by omega
      have hFk0 : densityF d p m R.P0 R.ω k x₀ = 0 := by
        conv_lhs => rw [hk_eq]
        unfold densityF
        have hex : ∃ b ≤ m, x₀ ∈ bandSet d p m b := ⟨t.a.1, Nat.le_of_lt_succ t.a.2, hx₀_band⟩
        simp only [show k - 1 < m by omega, hex, ↓reduceDIte,
            nat_find_bandSet hp (Nat.le_of_lt_succ t.a.2) hx₀_band hex,
            show ¬ (k - 1 + 1 ≤ t.a.1) by omega, ↓reduceIte, h0]
        split_ifs <;> ring
      have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      linarith
    have hx₀_eq : densityF d p m R.P0 R.ω (k - 1) x₀ = (2 : ℝ) ^ (k - 1) := by
      have := (densityF_pos_iff_eq_pow hp R.ω (Nat.le_of_lt_succ t.a.2) hx₀_band (by omega)).mp hx₀_pos
      rwa [Nat.max_eq_right (by omega : t.a.1 ≤ k - 1)] at this
    intro y hy; rw [hv y hy, ← hv x₀ hx₀_par, hx₀_eq]
  -- Helper: any measurable `K ⊆ t.toSet` with `∀ y ∈ K, ∀ j, |y j - x₀ j| ≤ w` maps into `t.image T ∩ 7I`
  set w : ℝ := l / T.L
  have hw_pos : 0 < w := div_pos hl T.hL
  have hw_lt_par : w < meshRho p m R.P0 (k - 1) / 64 := by
    unfold betaLevel at hk_lt
    exact (div_lt_iff₀ T.hL).mpr hk_lt
  have hmap_7I : ∀ (K : Set (Euc d)), MeasurableSet K → K ⊆ t.toSet →
      (∀ y ∈ K, ∀ j : Fin d, |y j - x₀ j| ≤ w) →
      (∫⁻ x in K, ENNReal.ofReal (R.F m x) ∂volume) / ENNReal.ofReal ((7 * w) ^ d) ≤
        lavg d (concentricCube cI l 7)
          (fun x => ENNReal.ofReal (if x ∈ t.image T then T.pushFn (R.F m) x else 0)) := by
    intro K hK_meas hK_sub hK_near
    have hTK_sub_7I : T.apply '' K ⊆ concentricCube cI l 7 := by
      rintro z' ⟨y, hy, rfl⟩ j _
      have hyj := hK_near y hy j
      have hzj := hzI j (Set.mem_univ j)
      simp only [Set.mem_Ioo] at hzj
      have hdiff : |T.apply y j - z j| ≤ l := by
        have h1 : T.apply y j - z j = T.L * (y j - x₀ j) := by
          have : z j = T.apply x₀ j := by simp [x₀]
          rw [this]; simp [Homothety.apply]; ring
        rw [h1, abs_mul, abs_of_pos T.hL]
        calc T.L * |y j - x₀ j| ≤ T.L * w := mul_le_mul_of_nonneg_left hyj (le_of_lt T.hL)
          _ = l := mul_div_cancel₀ l (ne_of_gt T.hL)
      rw [abs_le] at hdiff
      simp only [Set.mem_Ioo]
      constructor <;> linarith
    have hTK_sub_P : T.apply '' K ⊆ t.image T := Set.image_mono hK_sub
    unfold lavg
    have hvol7 : volume (concentricCube cI l 7) = ENNReal.ofReal (T.L ^ d) * ENNReal.ofReal ((7 * w) ^ d) := by
      unfold concentricCube
      rw [volume_axisCube _ (by positivity), ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt T.hL) d), ← mul_pow]
      congr 2; simp only [w]; field_simp [ne_of_gt T.hL]
    rw [hvol7]
    have hnum : ENNReal.ofReal (T.L ^ d) * ∫⁻ x in K, ENNReal.ofReal (R.F m x) ∂volume ≤
        ∫⁻ x in concentricCube cI l 7,
          ENNReal.ofReal (if x ∈ t.image T then T.pushFn (R.F m) x else 0) ∂volume := by
      calc ENNReal.ofReal (T.L ^ d) * ∫⁻ x in K, ENNReal.ofReal (R.F m x) ∂volume
          = ∫⁻ z' in T.apply '' K, ENNReal.ofReal (R.F m (T.inv z')) ∂volume :=
            (lintegral_homothety_image_meas T hK_meas
              ((measurable_densityF hp R.ω m le_rfl).ennreal_ofReal)).symm
        _ = ∫⁻ z' in T.apply '' K,
              ENNReal.ofReal (if z' ∈ t.image T then T.pushFn (R.F m) z' else 0) ∂volume := by
            apply setLIntegral_congr_fun (homothety_measurableSet_image T hK_meas)
            intro z' hz'
            have hzP' : z' ∈ t.image T := hTK_sub_P hz'
            have hQ' : T.inv z' ∈ unitCube d := by
              rcases hz' with ⟨y, hy, rfl⟩
              rw [homothety_inv_apply T]; exact tile_toSet_subset_unitCube t hd hp (hK_sub hy)
            simp [hzP', Homothety.pushFn, hQ']
        _ ≤ ∫⁻ z' in concentricCube cI l 7,
              ENNReal.ofReal (if z' ∈ t.image T then T.pushFn (R.F m) z' else 0) ∂volume :=
            lintegral_mono_set hTK_sub_7I
    have hLd_pos : ENNReal.ofReal (T.L ^ d) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact pow_pos T.hL d
    have hLd_top : ENNReal.ofReal (T.L ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← ENNReal.mul_div_mul_left _ _ hLd_pos hLd_top]
    exact ENNReal.div_le_div_right hnum _
  -- Now 3 exhaustive cases on `w` vs `meshRho p m R.P0 k`!
  set ρk := meshRho p m R.P0 k
  have hρk_pos : 0 < ρk := meshRho_pos p m R.P0 k
  rw [StageRealization.F, hpow]
  by_cases hc1 : w ≤ ρk
  · -- Case 1: `w ≤ ρ_k`
    obtain ⟨low, hK_sub_Qk, hK_near⟩ :=
      exists_subcube_near_point (q₀ := fun j => ((idx_k j).1 : ℝ) * ρk) (side := ρk) hidx_k hw_pos hc1
    have hK_sub_t : axisCube low w ⊆ t.toSet := Subset.trans hK_sub_Qk hQk_sub_t
    have havg := hmap_7I (axisCube low w) (isOpen_axisCube _ _).measurableSet hK_sub_t hK_near
    by_cases hkeqm : k = m
    · -- Subcase `k = m`: `F_m = 2^m = 2^k` throughout `K ⊆ Q_k`
      subst hkeqm
      have hInt : ∫⁻ x in axisCube low w, ENNReal.ofReal (R.F k x) ∂volume =
          ENNReal.ofReal ((2 : ℝ) ^ k * w ^ d) := by
        have hc : ∫⁻ x in axisCube low w, ENNReal.ofReal (R.F k x) ∂volume =
            ∫⁻ _ in axisCube low w, ENNReal.ofReal ((2 : ℝ) ^ k) ∂volume :=
          setLIntegral_congr_fun (isOpen_axisCube _ _).measurableSet fun y hy => by
            rw [StageRealization.F, hFk_const y (hK_sub_Qk hy)]
        rw [hc, setLIntegral_const, volume_axisCube _ (le_of_lt hw_pos),
            ENNReal.ofReal_mul (by positivity)]
      calc ENNReal.ofReal ((2 : ℝ) ^ k)
          ≤ ENNReal.ofReal ((112 : ℝ) ^ d) * (ENNReal.ofReal ((2 : ℝ) ^ k * w ^ d) / ENNReal.ofReal ((7 * w) ^ d)) := by
            rw [← ENNReal.ofReal_div_of_pos (pow_pos (by linarith) d),
                ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have h112 : (112 : ℝ) ^ d = (16 : ℝ) ^ d * (7 : ℝ) ^ d := by rw [← mul_pow]; norm_num
            have : (112 : ℝ) ^ d * ((2 : ℝ) ^ k * w ^ d / (7 * w) ^ d) = (16 : ℝ) ^ d * (2 : ℝ) ^ k := by
              rw [mul_pow, h112]; field_simp [ne_of_gt hw_pos]
            rw [this]
            have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ d := one_le_pow₀ (by norm_num)
            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
        _ = ENNReal.ofReal ((112 : ℝ) ^ d) *
              ((∫⁻ x in axisCube low w, ENNReal.ofReal (R.F k x) ∂volume) / ENNReal.ofReal ((7 * w) ^ d)) := by
            rw [hInt]
        _ ≤ ENNReal.ofReal ((112 : ℝ) ^ d) *
              lavg d (concentricCube cI l 7)
                (fun x => ENNReal.ofReal (if x ∈ t.image T then T.pushFn (R.F k) x else 0)) := by
            gcongr
    · -- Subcase `k < m`: `ρ_{k+1} ≤ ρ_k / 1024 ≤ 64 w / 1024 = w / 16`, so `8 ρ_{k+1} ≤ w`!
      have hkltm : k < m := lt_of_le_of_ne hkm hkeqm
      have hmax_k1 := hk_max hkltm
      unfold betaLevel at hmax_k1
      have hw_ge_k : ρk / 64 ≤ w := (le_div_iff₀ T.hL).mpr (by simpa [ρk] using hmax_k1)
      have hstep_k1 := hstep (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have h8ρ : 16 * meshRho p m R.P0 (k + 1) ≤ w := by
        simp only [Nat.add_sub_cancel] at hstep_k1
        linarith
      have hInt_ge := lintegral_densityF_m_subcube_words_ge hd hp hP0_1 (by omega : 1 ≤ k + 1)
        (by omega : k + 1 ≤ m) R.ω (fun j => (idx_k j).1) (fun j => (idx_k j).2)
        (Nat.le_of_lt_succ t.a.2) (by omega)
        (Subset.trans hQk_sub_t (tile_toSet_subset_bandSet t hd hp)) hFk_const h8ρ hK_sub_Qk
      calc ENNReal.ofReal ((2 : ℝ) ^ k)
          ≤ ENNReal.ofReal ((112 : ℝ) ^ d) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ)) * ((2 : ℝ) ^ (k + 1) / 4) * w ^ d) /
               ENNReal.ofReal ((7 * w) ^ d)) := by
            rw [← ENNReal.ofReal_div_of_pos (pow_pos (by linarith) d),
                ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hsimp : (112 : ℝ) ^ d * ((2 : ℝ) ^ (-(d : ℤ)) * ((2 : ℝ) ^ (k + 1) / 4) * w ^ d / (7 * w) ^ d) =
                (8 : ℝ) ^ d / 2 * (2 : ℝ) ^ k := by
              rw [mul_pow, pow_succ', zpow_neg, zpow_natCast]
              have : (112 : ℝ) ^ d = (8 : ℝ) ^ d * (2 : ℝ) ^ d * (7 : ℝ) ^ d := by
                rw [← mul_pow, ← mul_pow]; norm_num
              rw [this]; field_simp [ne_of_gt hw_pos]; ring
            rw [hsimp]
            have h8d : (2 : ℝ) ≤ (8 : ℝ) ^ d := by
              rcases hd with rfl | rfl <;> norm_num
            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
        _ ≤ ENNReal.ofReal ((112 : ℝ) ^ d) *
              ((∫⁻ x in axisCube low w, ENNReal.ofReal (R.F m x) ∂volume) / ENNReal.ofReal ((7 * w) ^ d)) := by
            rw [StageRealization.F]; gcongr
        _ ≤ ENNReal.ofReal ((112 : ℝ) ^ d) *
              lavg d (concentricCube cI l 7)
                (fun x => ENNReal.ofReal (if x ∈ t.image T then T.pushFn (R.F m) x else 0)) := by
            gcongr
  · push Not at hc1
    by_cases hc2 : w < 16 * ρk
    · -- Case 2: `ρ_k < w < 16 ρ_k`: take `K = Q_k` itself!
      have hQk_near : ∀ y ∈ dyadicCell d (rhoExp p m R.P0 k) (fun j => (idx_k j).1),
          ∀ j : Fin d, |y j - x₀ j| ≤ w := by
        intro y hy j
        have hyj := hy j (Set.mem_univ j)
        have hxj := hidx_k j (Set.mem_univ j)
        simp only [Set.mem_Ioo] at hyj hxj
        have hy1 : ((idx_k j).1 : ℝ) * ρk < y j := by simpa [ρk, meshRho] using hyj.1
        have hy2 : y j < ((idx_k j).1 : ℝ) * ρk + ρk := by simpa [ρk, meshRho] using hyj.2
        have hx1 : ((idx_k j).1 : ℝ) * ρk < x₀ j := by simpa [ρk, meshRho] using hxj.1
        have hx2 : x₀ j < ((idx_k j).1 : ℝ) * ρk + ρk := by simpa [ρk, meshRho] using hxj.2
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have havg := hmap_7I _ (isOpen_dyadicCell _ _ _).measurableSet hQk_sub_t hQk_near
      have hInt : ∫⁻ x in dyadicCell d (rhoExp p m R.P0 k) (fun j => (idx_k j).1),
          ENNReal.ofReal (R.F m x) ∂volume = ENNReal.ofReal ((2 : ℝ) ^ k * ρk ^ d) := by
        rw [StageRealization.F, lintegral_densityF_m_eq_k hd hp hP0_1 hkm R.ω _ (fun j => (idx_k j).2)]
        have hc : ∫⁻ x in dyadicCell d (rhoExp p m R.P0 k) (fun j => (idx_k j).1),
            ENNReal.ofReal (densityF d p m R.P0 R.ω k x) ∂volume =
            ∫⁻ _ in dyadicCell d (rhoExp p m R.P0 k) (fun j => (idx_k j).1),
              ENNReal.ofReal ((2 : ℝ) ^ k) ∂volume :=
          setLIntegral_congr_fun (isOpen_dyadicCell _ _ _).measurableSet fun y hy =>
            congrArg ENNReal.ofReal (hFk_const y hy)
        rw [hc, setLIntegral_const, volume_dyadicCell, ← ENNReal.ofReal_mul (by positivity)]
        rfl
      calc ENNReal.ofReal ((2 : ℝ) ^ k)
          ≤ ENNReal.ofReal ((112 : ℝ) ^ d) *
              (ENNReal.ofReal ((2 : ℝ) ^ k * ρk ^ d) / ENNReal.ofReal ((7 * w) ^ d)) := by
            rw [← ENNReal.ofReal_div_of_pos (pow_pos (by linarith) d),
                ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have h112 : (112 : ℝ) ^ d * ρk ^ d = (7 * (16 * ρk)) ^ d := by
              rw [← mul_pow]; congr 1; ring
            have hpow_ge : (7 * w) ^ d ≤ (7 * (16 * ρk)) ^ d :=
              pow_le_pow_left₀ (by positivity) (by linarith) d
            have hrew : (112 : ℝ) ^ d * ((2 : ℝ) ^ k * ρk ^ d / (7 * w) ^ d) =
                (2 : ℝ) ^ k * ((7 * (16 * ρk)) ^ d / (7 * w) ^ d) := by
              rw [← h112]; ring
            rw [hrew]
            have : (1 : ℝ) ≤ (7 * (16 * ρk)) ^ d / (7 * w) ^ d :=
              (one_le_div (pow_pos (by linarith) d)).mpr hpow_ge
            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
        _ = ENNReal.ofReal ((112 : ℝ) ^ d) *
              ((∫⁻ x in dyadicCell d (rhoExp p m R.P0 k) (fun j => (idx_k j).1),
                ENNReal.ofReal (R.F m x) ∂volume) / ENNReal.ofReal ((7 * w) ^ d)) := by
            rw [hInt]
        _ ≤ ENNReal.ofReal ((112 : ℝ) ^ d) *
              lavg d (concentricCube cI l 7)
                (fun x => ENNReal.ofReal (if x ∈ t.image T then T.pushFn (R.F m) x else 0)) := by
            gcongr
    · -- Case 3: `16 ρ_k ≤ w < ρ_{k-1} / 64`: pick `K ⊆ Q_{k-1}` of side `w`!
      push Not at hc2
      have hw_le_par : w ≤ meshRho p m R.P0 (k - 1) := by
        linarith [meshRho_pos p m R.P0 (k - 1)]
      obtain ⟨low, hK_sub_par, hK_near⟩ :=
        exists_subcube_near_point (q₀ := fun j => (pidx j : ℝ) * meshRho p m R.P0 (k - 1))
          (side := meshRho p m R.P0 (k - 1)) hx₀_par hw_pos hw_le_par
      have hK_sub_t : axisCube low w ⊆ t.toSet := Subset.trans hK_sub_par hpar_sub_t
      have havg := hmap_7I (axisCube low w) (isOpen_axisCube _ _).measurableSet hK_sub_t hK_near
      have hInt_ge := lintegral_densityF_m_subcube_words_ge hd hp hP0_1 hk1 hkm R.ω
        pidx hpidx (Nat.le_of_lt_succ t.a.2) hka
        (Subset.trans hpar_sub_t (tile_toSet_subset_bandSet t hd hp)) hFpar_const (by linarith) hK_sub_par
      calc ENNReal.ofReal ((2 : ℝ) ^ k)
          ≤ ENNReal.ofReal ((112 : ℝ) ^ d) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ)) * ((2 : ℝ) ^ k / 4) * w ^ d) /
               ENNReal.ofReal ((7 * w) ^ d)) := by
            rw [← ENNReal.ofReal_div_of_pos (pow_pos (by linarith) d),
                ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hsimp : (112 : ℝ) ^ d * ((2 : ℝ) ^ (-(d : ℤ)) * ((2 : ℝ) ^ k / 4) * w ^ d / (7 * w) ^ d) =
                (8 : ℝ) ^ d / 4 * (2 : ℝ) ^ k := by
              rw [mul_pow, zpow_neg, zpow_natCast]
              have : (112 : ℝ) ^ d = (8 : ℝ) ^ d * (2 : ℝ) ^ d * (7 : ℝ) ^ d := by
                rw [← mul_pow, ← mul_pow]; norm_num
              rw [this]; field_simp [ne_of_gt hw_pos]
            rw [hsimp]
            have h8d : (4 : ℝ) ≤ (8 : ℝ) ^ d := by
              rcases hd with rfl | rfl <;> norm_num
            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
        _ ≤ ENNReal.ofReal ((112 : ℝ) ^ d) *
              ((∫⁻ x in axisCube low w, ENNReal.ofReal (R.F m x) ∂volume) / ENNReal.ofReal ((7 * w) ^ d)) := by
            rw [StageRealization.F]; gcongr
        _ ≤ ENNReal.ofReal ((112 : ℝ) ^ d) *
              lavg d (concentricCube cI l 7)
                (fun x => ENNReal.ofReal (if x ∈ t.image T then T.pushFn (R.F m) x else 0)) := by
            gcongr

namespace LocalWeights

/-! ### 6. Lemma 7.1: Block Weight Selection and Close-Pair Bound `(W)` -/

lemma inBlock_unique {d : ℕ} {T : IndexedCopy d} {B₁ B₂ : Block d}
    (h1 : InBlock T B₁) (h2 : InBlock T B₂) : B₁ = B₂ := by
  have hm : B₁.m = B₂.m := h1.1.symm.trans h2.1
  have hDexp : B₁.D_exp = B₂.D_exp := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : B₁.D_exp + 1 ≤ B₂.D_exp := by omega
      have hpow : 2 * B₁.D ≤ B₂.D := by
        unfold Block.D
        rw [show (2 : ℝ) * (2 : ℝ) ^ B₁.D_exp = (2 : ℝ) ^ (B₁.D_exp + 1) by
          rw [zpow_add_one₀ (by norm_num), mul_comm]]
        exact zpow_le_zpow_right₀ (by norm_num) hle
      linarith [h1.2.2.1, h2.2.1]
    · have hle : B₂.D_exp + 1 ≤ B₁.D_exp := by omega
      have hpow : 2 * B₂.D ≤ B₁.D := by
        unfold Block.D
        rw [show (2 : ℝ) * (2 : ℝ) ^ B₂.D_exp = (2 : ℝ) ^ (B₂.D_exp + 1) by
          rw [zpow_add_one₀ (by norm_num), mul_comm]]
        exact zpow_le_zpow_right₀ (by norm_num) hle
      linarith [h2.2.2.1, h1.2.1]
  have hD_eq : B₁.D = B₂.D := by unfold Block.D; rw [hDexp]
  have hD_pos : 0 < B₁.D := by unfold Block.D; positivity
  have hj : B₁.j = B₂.j := by
    ext i
    have hi1 := h1.2.2.2 i
    have hi2 := h2.2.2.2 i
    rw [← hD_eq] at hi2
    have hlt1 : (B₁.j i : ℝ) < (B₂.j i : ℝ) + 1 := by
      have : B₁.D * (B₁.j i : ℝ) < B₁.D * ((B₂.j i : ℝ) + 1) := lt_of_le_of_lt hi1.1 hi2.2
      exact lt_of_mul_lt_mul_left this (le_of_lt hD_pos)
    have hlt2 : (B₂.j i : ℝ) < (B₁.j i : ℝ) + 1 := by
      have : B₁.D * (B₂.j i : ℝ) < B₁.D * ((B₁.j i : ℝ) + 1) := lt_of_le_of_lt hi2.1 hi1.2
      exact lt_of_mul_lt_mul_left this (le_of_lt hD_pos)
    have : B₁.j i < B₂.j i + 1 := by exact_mod_cast hlt1
    have : B₂.j i < B₁.j i + 1 := by exact_mod_cast hlt2
    omega
  cases B₁; cases B₂; simp_all

lemma envelope_subset_unitCube {d : ℕ} [NeZero d] (p : ℝ) (m : ℕ) (R : StageRealization d p m) :
    R.Omega ⊆ unitCube d := by
  unfold StageRealization.Omega envelopeOmega
  split_ifs with hd
  · subst hd
    rintro x ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  · rintro x (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

lemma measurableSet_envelope {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) (m : ℕ)
    (R : StageRealization d p m) :
    MeasurableSet R.Omega := by
  have hR_meas : ∀ (d' : ℕ) [NeZero d'] (ω' : StageSampleSpace d' p m R.P0),
      MeasurableSet (retainedR d' p m R.P0 ω') := by
    intro d' _ ω'
    unfold retainedR
    have hoff_meas : MeasurableSet {x : Euc d' | OffGridLines d' p m R.P0 m x} := by
      have hEq : {x : Euc d' | OffGridLines d' p m R.P0 m x} =
          (⋃ (j : Fin d') (r : ℤ), {x : Euc d' | x j = (r : ℝ) * meshRho p m R.P0 m})ᶜ := by
        ext x; simp [OffGridLines]
      rw [hEq]
      exact (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun r =>
        measurableSet_eq_fun (measurable_pi_apply j) measurable_const).compl
    have hpos_meas : MeasurableSet {x : Euc d' | 0 < densityF d' p m R.P0 ω' m x} :=
      measurableSet_lt measurable_const (measurable_densityF hp ω' m le_rfl)
    have hbm : MeasurableSet (bandSet d' p m m) := measurableSet_bandSet p m m
    exact ((isOpen_unitCube d').measurableSet.inter (hoff_meas.inter hpos_meas)).union hbm
  unfold StageRealization.Omega envelopeOmega
  split_ifs with hd
  · subst hd
    apply MeasurableSet.union (hR_meas 2 R.ω)
    have hopen : IsOpen {z : Euc 2 | ∃ y ∈ planarSkeleton p m R.P0 R.ω, dist z y < R.zeta} := by
      have hEq : {z : Euc 2 | ∃ y ∈ planarSkeleton p m R.P0 R.ω, dist z y < R.zeta} =
          ⋃ y ∈ planarSkeleton p m R.P0 R.ω, Metric.ball y R.zeta := by
        ext z; simp [Metric.mem_ball]
      rw [hEq]
      exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
    exact (isOpen_unitCube 2).measurableSet.inter hopen.measurableSet
  · exact hR_meas d R.ω

lemma paramCellIdx_refines {d : ℕ} {p : ℝ} {m P0 : ℕ} {delta : ℝ} (hdelta : 0 < delta)
    {B : Block d} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {T₁ T₂ : IndexedCopy d}
    (heq : paramCellIdx p m P0 delta B k₂ T₁ = paramCellIdx p m P0 delta B k₂ T₂) :
    paramCellIdx p m P0 delta B k₁ T₁ = paramCellIdx p m P0 delta B k₁ T₂ := by
  have hle : rhoExp p m P0 k₁ ≤ rhoExp p m P0 k₂ := rhoExp_mono p m P0 hk
  set M : ℕ := 2 ^ (rhoExp p m P0 k₂ - rhoExp p m P0 k₁)
  have hM_pos : 0 < M := by positivity
  have hstep_ratio : delta * meshRho p m P0 k₁ = (M : ℝ) * (delta * meshRho p m P0 k₂) := by
    unfold meshRho
    have : (M : ℝ) * meshRho p m P0 k₂ = meshRho p m P0 k₁ := by
      unfold meshRho; simp only [M]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    calc delta * (2 : ℝ) ^ (-(rhoExp p m P0 k₁ : ℤ))
        = delta * ((M : ℝ) * (2 : ℝ) ^ (-(rhoExp p m P0 k₂ : ℤ))) := by
          simpa [meshRho] using congrArg (delta * ·) this.symm
      _ = (M : ℝ) * (delta * (2 : ℝ) ^ (-(rhoExp p m P0 k₂ : ℤ))) := by ring
  have hfloor_div : ∀ (u v : ℝ) (s₂ : ℝ), 0 < s₂ →
      ⌊u / s₂⌋ = ⌊v / s₂⌋ → ⌊u / ((M : ℝ) * s₂)⌋ = ⌊v / ((M : ℝ) * s₂)⌋ := by
    intro u v s₂ hs₂ hfl
    have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hfloor_ediv : ∀ x : ℝ, ⌊x / (M : ℝ)⌋ = ⌊x⌋ / (M : ℤ) := by
      intro x
      rw [Int.floor_eq_iff]
      have hq := Int.emod_add_mul_ediv ⌊x⌋ (M : ℤ)
      have hrem_nn : 0 ≤ ⌊x⌋ % (M : ℤ) := Int.emod_nonneg ⌊x⌋ (by omega)
      have hrem_lt : ⌊x⌋ % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos ⌊x⌋ (by omega)
      have hx1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
      have hx2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
      have hq_r : ((⌊x⌋ / (M : ℤ) : ℤ) : ℝ) * (M : ℝ) + ((⌊x⌋ % (M : ℤ) : ℤ) : ℝ) = (⌊x⌋ : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) hq
        push_cast at this ⊢; linarith
      have hr1 : (0 : ℝ) ≤ ((⌊x⌋ % (M : ℤ) : ℤ) : ℝ) := by exact_mod_cast hrem_nn
      have hr2 : ((⌊x⌋ % (M : ℤ) : ℤ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hrem_lt
      constructor
      · rw [le_div_iff₀ hM_r]; linarith
      · rw [div_lt_iff₀ hM_r]; linarith
    rw [mul_comm (M : ℝ) s₂, ← div_div, hfloor_ediv, ← div_div, hfloor_ediv, hfl]
  have hs2_pos : 0 < delta * meshRho p m P0 k₂ := mul_pos hdelta (meshRho_pos p m P0 k₂)
  unfold paramCellIdx at heq ⊢
  rw [hstep_ratio]
  rcases Prod.mk.inj heq with ⟨hb, hL⟩
  refine Prod.ext (funext fun i => ?_) ?_
  · exact hfloor_div _ _ _ hs2_pos (congrFun hb i)
  · exact hfloor_div _ _ _ hs2_pos hL

lemma two_pow_commonParamDepth_eq {d : ℕ} {p : ℝ} {m P0 : ℕ} {delta : ℝ} (hdelta : 0 < delta)
    (B : Block d) (T₁ T₂ : IndexedCopy d) :
    (2 : ℝ) ^ (commonParamDepth p m P0 delta B T₁ T₂) =
      1 + ∑ k ∈ Finset.Icc 1 m,
        if paramCellIdx p m P0 delta B k T₁ = paramCellIdx p m P0 delta B k T₂ then
          (2 : ℝ) ^ (k - 1)
        else 0 := by
  set r := commonParamDepth p m P0 delta B T₁ T₂
  have hr_le : r ≤ m :=
    Finset.sup_le fun k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
  have hiff : ∀ k ∈ Finset.Icc 1 m,
      paramCellIdx p m P0 delta B k T₁ = paramCellIdx p m P0 delta B k T₂ ↔ k ≤ r := by
    intro k hk
    constructor
    · intro heq
      exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hk, heq⟩)
    · intro hkr
      have hr_pos : 1 ≤ r := le_trans (Finset.mem_Icc.mp hk).1 hkr
      have hne : ((Finset.Icc 1 m).filter (fun j =>
          paramCellIdx p m P0 delta B j T₁ = paramCellIdx p m P0 delta B j T₂)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have : r = 0 := by simp [r, commonParamDepth, hemp]
        omega
      obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup _ hne id
      have hj_r : r = j := hj_eq
      rw [hj_r] at hkr
      exact paramCellIdx_refines hdelta hkr (Finset.mem_filter.mp hj_mem).2
  have hsum : ∑ k ∈ Finset.Icc 1 m,
      (if paramCellIdx p m P0 delta B k T₁ = paramCellIdx p m P0 delta B k T₂ then (2 : ℝ) ^ (k - 1) else 0) =
      ∑ k ∈ Finset.Icc 1 r, (2 : ℝ) ^ (k - 1) := by
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, hkm⟩, heq⟩
      exact ⟨hk1, (hiff k (Finset.mem_Icc.mpr ⟨hk1, hkm⟩)).mp heq⟩
    · rintro ⟨hk1, hkr⟩
      have hkm : k ≤ m := le_trans hkr hr_le
      exact ⟨⟨hk1, hkm⟩, (hiff k (Finset.mem_Icc.mpr ⟨hk1, hkm⟩)).mpr hkr⟩
  rw [hsum]
  clear hsum hiff hr_le
  induction r with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel]
    linarith [pow_succ (2 : ℝ) r]

lemma floor_abs_sub_le_four {a b : ℝ} (h : |a - b| ≤ 4) :
    |⌊a⌋ - ⌊b⌋| ≤ 4 := by
  rw [abs_le] at h ⊢
  have ha1 : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
  have ha2 : a < (⌊a⌋ : ℝ) + 1 := Int.lt_floor_add_one a
  have hb1 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have hb2 : b < (⌊b⌋ : ℝ) + 1 := Int.lt_floor_add_one b
  have h1 : (⌊a⌋ : ℝ) - (⌊b⌋ : ℝ) < 5 := by linarith
  have h2 : (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) < 5 := by linarith
  have h1' : ⌊a⌋ - ⌊b⌋ < 5 := by exact_mod_cast h1
  have h2' : ⌊b⌋ - ⌊a⌋ < 5 := by exact_mod_cast h2
  omega

/-- Strong form of Lemma 7.1 (including `E_B B ⊆` the actual block union). -/
theorem lem_7_1_weights_strong
    (d : ℕ) [NeZero d] (_hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (hU : SatisfiesU d p seq) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ (c : ZMod 2 × (Fin d → ZMod 4)) (F : Finset (IndexedCopy d))
        (blk : IndexedCopy d → Block d),
        (∀ T ∈ F, InBlock T (blk T) ∧ (blk T).color = c) →
        ∃ (w : IndexedCopy d → ℝ) (E_B : Block d → Set (Euc d)),
          (∀ T ∈ F, 0 ≤ w T) ∧
          (∀ B, MeasurableSet (E_B B)) ∧
          (∀ B₁ B₂, B₁ ≠ B₂ → Disjoint (E_B B₁) (E_B B₂)) ∧
          (∀ B, E_B B ⊆ ⋃ T ∈ F.filter (fun T => blk T = B), T.T.apply '' (seq T.m T.hm).Omega) ∧
          (∀ B, E_B B ⊆ {x : Euc d | ∀ i, B.D * (B.j i : ℝ) ≤ x i ∧ x i ≤ B.D * ((B.j i : ℝ) + 3)}) ∧
          (∀ B, ∑ T ∈ F.filter (fun T => blk T = B), w T = (volume (E_B B)).toReal) ∧
          (∑ T ∈ F, w T = (volume (⋃ T ∈ F, T.T.apply '' (seq T.m T.hm).Omega)).toReal) ∧
          (∀ T ∈ F, 0 < w T →
            ∑ k ∈ Finset.Icc 1 T.m, (2 : ℝ) ^ k *
              ∑ S ∈ F.filter (fun S =>
                IsCloseAt p (seq T.m T.hm).P0 (seq T.m T.hm).delta (blk T) k S T),
                (w S / S.T.L ^ d) ≤ C_p) := by
  rcases hU with ⟨C_U, hCU_pos, hCU⟩
  refine ⟨32 * (9 : ℝ) ^ (d + 1) * C_U, by positivity, ?_⟩
  intro c F blk hFblk
  -- Step 1: Partition the full union across occupied blocks `Blist`
  let Bset : Finset (Block d) := F.image blk
  let Blist : List (Block d) := Bset.toList
  have hBnodup : Blist.Nodup := Finset.nodup_toList Bset
  let blockUnion (B : Block d) : Set (Euc d) :=
    ⋃ T ∈ F.filter (fun T => blk T = B), T.T.apply '' (seq T.m T.hm).Omega
  have hBU_meas : ∀ B, MeasurableSet (blockUnion B) := fun B =>
    MeasurableSet.biUnion (Finset.countable_toSet _) fun T _ =>
      homothety_measurableSet_image T.T (measurableSet_envelope hp T.m (seq T.m T.hm))
  have hBU_box : ∀ B, blockUnion B ⊆
      {x : Euc d | ∀ i, B.D * (B.j i : ℝ) ≤ x i ∧ x i ≤ B.D * ((B.j i : ℝ) + 3)} := by
    intro B x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨T, hTF, y, hyΩ, rfl⟩
    have hTB : blk T = B := (Finset.mem_filter.mp hTF).2
    have hIn : InBlock T B := hTB ▸ (hFblk T (Finset.mem_filter.mp hTF).1).1
    have hyQ : y ∈ unitCube d := envelope_subset_unitCube p T.m (seq T.m T.hm) hyΩ
    intro i
    have hyi := hyQ i (Set.mem_univ i)
    simp only [Set.mem_Ioo] at hyi
    have hbi := hIn.2.2.2 i
    have hL1 := hIn.2.1
    have hL2 := hIn.2.2.1
    have hD_pos : 0 < B.D := by unfold Block.D; positivity
    simp only [Homothety.apply]
    constructor
    · nlinarith
    · nlinarith
  have hBU_fin : ∀ B, volume (blockUnion B) < ⊤ := by
    intro B
    have hbox_sub : {x : Euc d | ∀ i, B.D * (B.j i : ℝ) ≤ x i ∧ x i ≤ B.D * ((B.j i : ℝ) + 3)} ⊆
        axisCube (fun i => B.D * (B.j i : ℝ) - 1) (3 * B.D + 2) := by
      intro x hx i _
      have hxi := hx i
      simp only [Set.mem_Ioo]
      constructor <;> linarith
    calc volume (blockUnion B)
        ≤ volume (axisCube (fun i => B.D * (B.j i : ℝ) - 1) (3 * B.D + 2)) :=
          measure_mono (Subset.trans (hBU_box B) hbox_sub)
      _ = ENNReal.ofReal ((3 * B.D + 2) ^ d) :=
          volume_axisCube _ (by unfold Block.D; positivity)
      _ < ⊤ := ENNReal.ofReal_lt_top
  -- Define disjoint partition `E_B` via first-occurrence index in `Blist`
  let E_B (B : Block d) : Set (Euc d) :=
    if h : B ∈ Blist then
      blockUnion B \ ⋃ (k : Fin Blist.length) (_ : k.1 < Blist.idxOf B), blockUnion (Blist.get k)
    else ∅
  have hEB_sub_BU : ∀ B, E_B B ⊆ blockUnion B := by
    intro B; dsimp [E_B]; split_ifs
    · exact Set.sdiff_subset
    · exact Set.empty_subset _
  have hEB_meas : ∀ B, MeasurableSet (E_B B) := by
    intro B; dsimp [E_B]; split_ifs
    · exact (hBU_meas B).diff (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hBU_meas _)
    · exact MeasurableSet.empty
  have hEB_disj : ∀ B₁ B₂, B₁ ≠ B₂ → Disjoint (E_B B₁) (E_B B₂) := by
    intro B₁ B₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    dsimp [E_B] at hx₁ hx₂
    split_ifs at hx₁ with h₁
    · split_ifs at hx₂ with h₂
      · have hidx_ne : Blist.idxOf B₁ ≠ Blist.idxOf B₂ := by
          intro heq
          have hget1 : Blist[Blist.idxOf B₁]'(List.idxOf_lt_length_iff.mpr h₁) = B₁ :=
            List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h₁)
          have hget2 : Blist[Blist.idxOf B₂]'(List.idxOf_lt_length_iff.mpr h₂) = B₂ :=
            List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h₂)
          apply hne; rw [← hget1, ← hget2]; simp [heq]
        rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
        · apply hx₂.2
          refine Set.mem_iUnion.mpr ⟨⟨Blist.idxOf B₁, List.idxOf_lt_length_iff.mpr h₁⟩,
            Set.mem_iUnion.mpr ⟨hlt, ?_⟩⟩
          have hget1 : Blist[Blist.idxOf B₁]'(List.idxOf_lt_length_iff.mpr h₁) = B₁ :=
            List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h₁)
          simpa [hget1] using hx₁.1
        · apply hx₁.2
          refine Set.mem_iUnion.mpr ⟨⟨Blist.idxOf B₂, List.idxOf_lt_length_iff.mpr h₂⟩,
            Set.mem_iUnion.mpr ⟨hgt, ?_⟩⟩
          have hget2 : Blist[Blist.idxOf B₂]'(List.idxOf_lt_length_iff.mpr h₂) = B₂ :=
            List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h₂)
          simpa [hget2] using hx₂.1
      · exact hx₂
    · exact hx₁
  have hEB_union : (⋃ B ∈ Bset, E_B B) = ⋃ T ∈ F, T.T.apply '' (seq T.m T.hm).Omega := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨B, _, hxB⟩
      rcases Set.mem_iUnion₂.mp (hEB_sub_BU B hxB) with ⟨T, hTF, hxT⟩
      exact Set.mem_biUnion (Finset.mem_filter.mp hTF).1 hxT
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨T, hTF, hxT⟩
      have hB_mem : blk T ∈ Blist := Finset.mem_toList.mpr (Finset.mem_image_of_mem blk hTF)
      have hx_ex : ∃ n : ℕ, ∃ hn : n < Blist.length, x ∈ blockUnion (Blist.get ⟨n, hn⟩) := by
        refine ⟨Blist.idxOf (blk T), List.idxOf_lt_length_iff.mpr hB_mem, ?_⟩
        have hget : Blist.get ⟨Blist.idxOf (blk T), List.idxOf_lt_length_iff.mpr hB_mem⟩ = blk T :=
          List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hB_mem)
        rw [hget]
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hTF, rfl⟩) hxT
      let n₀ := Nat.find hx_ex
      have hn₀_spec := Nat.find_spec hx_ex
      rcases hn₀_spec with ⟨hn₀_lt, hx_n₀⟩
      set B₀ := Blist.get ⟨n₀, hn₀_lt⟩
      have hB₀_mem : B₀ ∈ Blist := List.get_mem Blist ⟨n₀, hn₀_lt⟩
      have hidx₀ : Blist.idxOf B₀ = n₀ := by
        have hget : Blist[n₀]'hn₀_lt = B₀ := rfl
        have := List.Nodup.idxOf_getElem hBnodup n₀ hn₀_lt
        exact this
      refine Set.mem_biUnion (Finset.mem_toList.mp hB₀_mem) ?_
      dsimp only [E_B]; simp only [hB₀_mem, ↓reduceDIte]
      refine ⟨hx_n₀, ?_⟩
      intro hprev
      rcases Set.mem_iUnion.mp hprev with ⟨k, hk⟩
      rcases Set.mem_iUnion.mp hk with ⟨hk_lt, hx_k⟩
      rw [hidx₀] at hk_lt
      exact Nat.find_min hx_ex hk_lt ⟨k.2, hx_k⟩
  -- Step 2: Inside each occupied block `B ∈ Bset`, choose weights `w_block B : IndexedCopy d → ℝ`
  have hblock_weights : ∀ B ∈ Bset,
      ∃ wB : IndexedCopy d → ℝ,
        (∀ T ∈ F.filter (fun T => blk T = B), 0 ≤ wB T) ∧
        (∑ T ∈ F.filter (fun T => blk T = B), wB T = (volume (E_B B)).toReal) ∧
        (∀ T ∈ F.filter (fun T => blk T = B), 0 < wB T →
          ∑ k ∈ Finset.Icc 1 T.m, (2 : ℝ) ^ k *
            ∑ S ∈ (F.filter (fun T => blk T = B)).filter (fun S =>
              IsCloseAt p (seq T.m T.hm).P0 (seq T.m T.hm).delta B k S T),
              (wB S / S.T.L ^ d) ≤ 32 * (9 : ℝ) ^ (d + 1) * C_U) := by
    intro B hB
    set FB := F.filter (fun T => blk T = B)
    have hFB_ne : FB.Nonempty := by
      rcases Finset.mem_image.mp hB with ⟨T, hTF, hTB⟩
      exact ⟨T, Finset.mem_filter.mpr ⟨hTF, hTB⟩⟩
    have hFB_in : ∀ T ∈ FB, InBlock T B := fun T hT => by
      have h1 := (Finset.mem_filter.mp hT).1
      have h2 := (Finset.mem_filter.mp hT).2
      exact h2 ▸ (hFblk T h1).1
    set w_vol : ℝ := (volume (E_B B)).toReal
    by_cases hw0 : w_vol = 0
    · refine ⟨fun _ => 0, fun _ _ => le_rfl, by simp [hw0], fun T _ hpos => by linarith⟩
    have hw_pos : 0 < w_vol := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hw0)
    -- Apply `(U)` to `FB` in block `B`
    set R := seq B.m B.hm
    have hδ_pos : 0 < R.delta := by unfold StageRealization.delta; positivity
    set κB : ℝ := familyCap p B.m R B FB
    have hU_B : volume (blockUnion B) ≤ ENNReal.ofReal (C_U * B.D ^ d * κB) := by
      have hBU_eq : blockUnion B = ⋃ T ∈ FB, T.T.apply '' R.Omega := by
        ext x
        simp only [blockUnion, Set.mem_iUnion]
        refine exists_congr fun T => exists_congr fun hT => ?_
        have hm_eq : T.m = B.m := (hFB_in T hT).1
        have hOm : (seq T.m T.hm).Omega = R.Omega := by
          have : ∀ (m₁ m₂ : ℕ) (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (he : m₁ = m₂),
              (seq m₁ h₁).Omega = (seq m₂ h₂).Omega := by
            intro m₁ m₂ h₁ h₂ he; subst he; rfl
          exact this T.m B.m T.hm B.hm hm_eq
        rw [hOm]
      rw [hBU_eq]
      exact hCU B.m B.hm B rfl FB hFB_ne hFB_in
    -- Basic positivity & finiteness of `I(μ)` on `FB`
    set S_E : Set ℝ := {E : ℝ | ∃ μ : IndexedCopy d → ℝ, IsProbOn FB μ ∧
      E = treeEnergy FB (commonParamDepth p B.m R.P0 R.delta B) μ}
    have hSE_ne : S_E.Nonempty := by
      obtain ⟨T₀, hT₀⟩ := hFB_ne
      refine ⟨treeEnergy FB (commonParamDepth p B.m R.P0 R.delta B) (fun T => if T = T₀ then 1 else 0),
        fun T => if T = T₀ then 1 else 0,
        ⟨fun T _ => by dsimp only; split_ifs <;> norm_num, by simp [hT₀]⟩, rfl⟩
    have hE_ge_one : ∀ μ, IsProbOn FB μ →
        1 ≤ treeEnergy FB (commonParamDepth p B.m R.P0 R.delta B) μ := by
      intro μ hμ
      unfold treeEnergy
      calc (1 : ℝ) = (∑ v ∈ FB, μ v) * (∑ w ∈ FB, μ w) := by rw [hμ.2]; ring
        _ = ∑ v ∈ FB, ∑ w ∈ FB, 1 * μ v * μ w := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro v _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
        _ ≤ ∑ v ∈ FB, ∑ w ∈ FB, (2 : ℝ) ^ (commonParamDepth p B.m R.P0 R.delta B v w) * μ v * μ w := by
            apply Finset.sum_le_sum; intro v hv
            apply Finset.sum_le_sum; intro w hw
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (commonParamDepth p B.m R.P0 R.delta B v w) :=
              one_le_pow₀ (by norm_num)
            have hprod_nn : 0 ≤ μ v * μ w := mul_nonneg (hμ.1 v hv) (hμ.1 w hw)
            have hstep := mul_le_mul_of_nonneg_right h1 hprod_nn
            linarith
    have hSE_bdd : BddBelow S_E := ⟨1, by rintro E ⟨μ, hμ, rfl⟩; exact hE_ge_one μ hμ⟩
    have hInf_ge_one : 1 ≤ sInf S_E := le_csInf hSE_ne (by rintro E ⟨μ, hμ, rfl⟩; exact hE_ge_one μ hμ)
    have hInf_pos : 0 < sInf S_E := lt_of_lt_of_le zero_lt_one hInf_ge_one
    have hκB_eq : κB = (sInf S_E)⁻¹ := rfl
    have hκB_pos : 0 < κB := inv_pos.mpr hInf_pos
    -- Pick a near-minimizing probability `μ` on `FB` with `I(μ) ≤ 2 * sInf S_E = 2 / κB`!
    obtain ⟨E₀, ⟨μ, hμ_prob, rfl⟩, hμ_lt⟩ := Real.lt_sInf_add_pos hSE_ne hInf_pos
    have hIμ_le : treeEnergy FB (commonParamDepth p B.m R.P0 R.delta B) μ ≤ 2 / κB := by
      rw [hκB_eq, div_inv_eq_mul]; linarith
    -- Express `w_vol ≤ C_U * B.D^d * κB`
    have hw_le_U : w_vol ≤ C_U * B.D ^ d * κB := by
      have hD_pos : 0 < B.D := by unfold Block.D; positivity
      have h1 : volume (E_B B) ≤ ENNReal.ofReal (C_U * B.D ^ d * κB) :=
        (measure_mono (hEB_sub_BU B)).trans hU_B
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (by positivity)] at h2
    -- Define potential `V(T) = ∑_{k=1}^{B.m} 2^k ∑_{S ∈ FB close to T at k} μ(S)`
    let V (T : IndexedCopy d) : ℝ :=
      ∑ k ∈ Finset.Icc 1 B.m, (2 : ℝ) ^ k *
        ∑ S ∈ FB.filter (fun S => IsCloseAt p R.P0 R.delta B k S T), μ S
    have hV_nn : ∀ T, 0 ≤ V T := fun T =>
      Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun S hS => hμ_prob.1 S (Finset.mem_filter.mp hS).1)
    -- Bound `∑_{T ∈ FB} μ(T) * V(T) ≤ 4 * 9^(d+1) * I(μ)`
    have havg_V : ∑ T ∈ FB, μ T * V T ≤ 4 * (9 : ℝ) ^ (d + 1) *
        treeEnergy FB (commonParamDepth p B.m R.P0 R.delta B) μ := by
      -- First expand `I(μ)` by depth using `two_pow_commonParamDepth_eq`
      have hI_expand : treeEnergy FB (commonParamDepth p B.m R.P0 R.delta B) μ =
          1 + ∑ j ∈ Finset.Icc 1 B.m, (2 : ℝ) ^ (j - 1) *
            ∑ T ∈ FB, ∑ S ∈ FB,
              if paramCellIdx p B.m R.P0 R.delta B j S = paramCellIdx p B.m R.P0 R.delta B j T then
                μ T * μ S
              else 0 := by
        unfold treeEnergy
        simp_rw [two_pow_commonParamDepth_eq hδ_pos B]
        have h1 : ∀ T ∈ FB, ∑ S ∈ FB, (1 + ∑ j ∈ Finset.Icc 1 B.m,
            if paramCellIdx p B.m R.P0 R.delta B j T = paramCellIdx p B.m R.P0 R.delta B j S then
              (2 : ℝ) ^ (j - 1) else 0) * μ T * μ S =
            (∑ S ∈ FB, μ T * μ S) + ∑ j ∈ Finset.Icc 1 B.m, (2 : ℝ) ^ (j - 1) *
              ∑ S ∈ FB, if paramCellIdx p B.m R.P0 R.delta B j S = paramCellIdx p B.m R.P0 R.delta B j T then
                μ T * μ S else 0 := by
          intro T _
          simp_rw [add_mul, one_mul, Finset.sum_add_distrib, Finset.sum_mul]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro S _
          by_cases he : paramCellIdx p B.m R.P0 R.delta B j S = paramCellIdx p B.m R.P0 R.delta B j T
          · rw [he]; simp only [↓reduceIte]; ring
          · simp only [Ne.symm he, he, ↓reduceIte]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        congr 1
        · calc ∑ T ∈ FB, ∑ S ∈ FB, μ T * μ S
              = (∑ T ∈ FB, μ T) * (∑ S ∈ FB, μ S) := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro T _; rw [Finset.mul_sum]
            _ = 1 := by rw [hμ_prob.2]; ring
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [← Finset.mul_sum]
      -- Swap sums in `∑ T, μ T * V T`
      have hLHS_swap : ∑ T ∈ FB, μ T * V T =
          ∑ k ∈ Finset.Icc 1 B.m, (2 : ℝ) ^ k *
            ∑ T ∈ FB, ∑ S ∈ FB.filter (fun S => IsCloseAt p R.P0 R.delta B k S T), μ T * μ S := by
        simp_rw [V, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro T _
        apply Finset.sum_congr rfl; intro S _; ring
      rw [hLHS_swap]
      have hIcc_split : Finset.Icc 1 B.m = insert 1 (Finset.Icc 2 B.m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; have := B.hm; omega
      rw [hIcc_split, Finset.sum_insert (by simp)]
      have hk1_le : (2 : ℝ) ^ 1 *
          ∑ T ∈ FB, ∑ S ∈ FB.filter (fun S => IsCloseAt p R.P0 R.delta B 1 S T), μ T * μ S ≤ 2 := by
        calc (2 : ℝ) ^ 1 * ∑ T ∈ FB, ∑ S ∈ FB.filter (fun S => IsCloseAt p R.P0 R.delta B 1 S T), μ T * μ S
            ≤ 2 * ∑ T ∈ FB, ∑ S ∈ FB, μ T * μ S := by
              rw [pow_one]
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply Finset.sum_le_sum; intro T hT
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun S hS _ => mul_nonneg (hμ_prob.1 T hT) (hμ_prob.1 S hS)
          _ = 2 := by
              have : ∑ T ∈ FB, ∑ S ∈ FB, μ T * μ S = 1 := by
                have := Finset.sum_mul_sum FB FB μ μ
                rw [hμ_prob.2] at this; linarith
              rw [this, mul_one]
      -- For `k ∈ Icc 2 B.m`, bound close pairs via `9^{d+1}` neighboring depth-`(k-1)` parameter cells!
      have hk_ge2 : ∀ k ∈ Finset.Icc 2 B.m,
          ∑ T ∈ FB, ∑ S ∈ FB.filter (fun S => IsCloseAt p R.P0 R.delta B k S T), μ T * μ S ≤
          (9 : ℝ) ^ (d + 1) *
            ∑ T ∈ FB, ∑ S ∈ FB,
              if paramCellIdx p B.m R.P0 R.delta B (k - 1) S =
                 paramCellIdx p B.m R.P0 R.delta B (k - 1) T then μ T * μ S else 0 := by
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        -- Cell mass function `m_cell v = ∑_{T ∈ FB, cell(T) = v} μ(T)`
        let cell (T : IndexedCopy d) := paramCellIdx p B.m R.P0 R.delta B (k - 1) T
        let cells := FB.image cell
        let mCell (v : (Fin d → ℤ) × ℤ) : ℝ := ∑ T ∈ FB.filter (fun T => cell T = v), μ T
        have hmCell_nn : ∀ v, 0 ≤ mCell v := fun v =>
          Finset.sum_nonneg fun T hT => hμ_prob.1 T (Finset.mem_filter.mp hT).1
        -- Key identity: `∑_T ∑_S 1_{cell S = cell T} μ T μ S = ∑_{v ∈ cells} mCell(v)^2`
        have hRHS_sq : ∑ T ∈ FB, ∑ S ∈ FB, (if cell S = cell T then μ T * μ S else 0) =
            ∑ v ∈ cells, (mCell v) ^ 2 := by
          have h1 : ∀ T ∈ FB, ∑ S ∈ FB, (if cell S = cell T then μ T * μ S else 0) =
              μ T * mCell (cell T) := fun T _ => by
            rw [← Finset.sum_filter, ← Finset.mul_sum]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_fiberwise_of_maps_to (fun T hT => Finset.mem_image_of_mem cell hT)]
          apply Finset.sum_congr rfl; intro v _
          have h2 : ∀ T ∈ FB.filter (fun T => cell T = v), μ T * mCell (cell T) = μ T * mCell v :=
            fun T hT => by rw [(Finset.mem_filter.mp hT).2]
          rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, sq]
        -- Neighborhood predicate on `(Fin d → ℤ) × ℤ`: all `d + 1` coordinates within `4`
        let isNbr (v w : (Fin d → ℤ) × ℤ) : Prop :=
          (∀ i : Fin d, |v.1 i - w.1 i| ≤ 4) ∧ |v.2 - w.2| ≤ 4
        have hclose_nbr : ∀ T ∈ FB, ∀ S ∈ FB, IsCloseAt p R.P0 R.delta B k S T →
            isNbr (cell S) (cell T) := by
          intro T _ S _ hcl
          rcases hcl.2.2 with hk1 | ⟨hb, hL⟩
          · omega
          · have hstep_pos : 0 < R.delta * meshRho p B.m R.P0 (k - 1) :=
              mul_pos hδ_pos (meshRho_pos p B.m R.P0 (k - 1))
            have hD_pos : 0 < B.D := by unfold Block.D; positivity
            constructor
            · intro i
              apply floor_abs_sub_le_four
              have hbi := hb i
              have hdiff : ((S.T.b i - B.D * (B.j i : ℝ)) / B.D) / (R.delta * meshRho p B.m R.P0 (k - 1)) -
                  ((T.T.b i - B.D * (B.j i : ℝ)) / B.D) / (R.delta * meshRho p B.m R.P0 (k - 1)) =
                  ((S.T.b i - T.T.b i) / B.D) / (R.delta * meshRho p B.m R.P0 (k - 1)) := by
                field_simp [ne_of_gt hD_pos, ne_of_gt hstep_pos]; ring
              rw [hdiff, abs_div, abs_of_pos hstep_pos, abs_div, abs_of_pos hD_pos]
              exact (div_le_iff₀ hstep_pos).mpr (by linarith [hbi])
            · apply floor_abs_sub_le_four
              have hdiff : (S.T.L / B.D - 1) / (R.delta * meshRho p B.m R.P0 (k - 1)) -
                  (T.T.L / B.D - 1) / (R.delta * meshRho p B.m R.P0 (k - 1)) =
                  ((S.T.L - T.T.L) / B.D) / (R.delta * meshRho p B.m R.P0 (k - 1)) := by
                field_simp [ne_of_gt hD_pos, ne_of_gt hstep_pos]; ring
              rw [hdiff, abs_div, abs_of_pos hstep_pos, abs_div, abs_of_pos hD_pos]
              exact (div_le_iff₀ hstep_pos).mpr (by linarith [hL])
        -- Every cell `v` has at most `9^{d+1}` neighbors `w ∈ cells`
        have hnbr_card : ∀ v : (Fin d → ℤ) × ℤ,
            (cells.filter (fun w => isNbr w v)).card ≤ 9 ^ (d + 1) := by
          intro v
          let offs : Finset ((Fin d → ℤ) × ℤ) :=
            (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-4 : ℤ) 4)) ×ˢ Finset.Icc (-4 : ℤ) 4
          have hcard_offs : offs.card = 9 ^ (d + 1) := by
            simp only [offs, Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin]
            have h9 : (Finset.Icc (-4 : ℤ) 4).card = 9 := by decide
            rw [h9, pow_succ]
          let shift (δ : (Fin d → ℤ) × ℤ) : (Fin d → ℤ) × ℤ := (fun i => v.1 i + δ.1 i, v.2 + δ.2)
          have hsub : cells.filter (fun w => isNbr w v) ⊆ offs.image shift := by
            intro w hw
            have hnw := (Finset.mem_filter.mp hw).2
            refine Finset.mem_image.mpr ⟨(fun i => w.1 i - v.1 i, w.2 - v.2), ?_, ?_⟩
            · simp only [offs, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
              exact ⟨fun i => abs_le.mp (hnw.1 i), abs_le.mp hnw.2⟩
            · ext i <;> simp [shift]
          exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (le_of_eq hcard_offs))
        have hnbr_symm : ∀ v w, isNbr v w ↔ isNbr w v := fun v w => by
          simp only [isNbr, abs_sub_comm]
        rw [hRHS_sq]
        calc ∑ T ∈ FB, ∑ S ∈ FB.filter (fun S => IsCloseAt p R.P0 R.delta B k S T), μ T * μ S
            ≤ ∑ T ∈ FB, ∑ S ∈ FB.filter (fun S => isNbr (cell S) (cell T)), μ T * μ S := by
              apply Finset.sum_le_sum; intro T hT
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro S hS
                rw [Finset.mem_filter] at hS ⊢
                exact ⟨hS.1, hclose_nbr T hT S hS.1 hS.2⟩
              · intro S hS _; exact mul_nonneg (hμ_prob.1 T hT) (hμ_prob.1 S (Finset.mem_filter.mp hS).1)
          _ = ∑ v ∈ cells, ∑ w ∈ cells.filter (fun w => isNbr w v), mCell v * mCell w := by
              -- Group by `v = cell T` and `w = cell S`
              have hinner : ∀ T ∈ FB, ∑ S ∈ FB.filter (fun S => isNbr (cell S) (cell T)), μ T * μ S =
                  μ T * ∑ w ∈ cells.filter (fun w => isNbr w (cell T)), mCell w := by
                intro T _
                rw [← Finset.mul_sum]; congr 1
                rw [← Finset.sum_fiberwise_of_maps_to (g := cell) (t := cells.filter (fun w => isNbr w (cell T)))
                  (fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem cell (Finset.mem_filter.mp hS).1,
                    (Finset.mem_filter.mp hS).2⟩)]
                apply Finset.sum_congr rfl; intro w hw
                congr 1; ext S; simp only [Finset.mem_filter]
                have hnw := (Finset.mem_filter.mp hw).2
                constructor
                · rintro ⟨⟨hSF, _⟩, rfl⟩; exact ⟨hSF, rfl⟩
                · rintro ⟨hSF, rfl⟩; exact ⟨⟨hSF, hnw⟩, rfl⟩
              rw [Finset.sum_congr rfl hinner,
                  ← Finset.sum_fiberwise_of_maps_to (fun T hT => Finset.mem_image_of_mem cell hT)]
              apply Finset.sum_congr rfl; intro v _
              have h2 : ∀ T ∈ FB.filter (fun T => cell T = v),
                  μ T * ∑ w ∈ cells.filter (fun w => isNbr w (cell T)), mCell w =
                  μ T * ∑ w ∈ cells.filter (fun w => isNbr w v), mCell w :=
                fun T hT => by rw [(Finset.mem_filter.mp hT).2]
              rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, Finset.mul_sum]
          _ ≤ ∑ v ∈ cells, ∑ w ∈ cells.filter (fun w => isNbr w v),
                ((mCell v) ^ 2 + (mCell w) ^ 2) / 2 := by
              apply Finset.sum_le_sum; intro v _
              apply Finset.sum_le_sum; intro w _
              nlinarith [sq_nonneg (mCell v - mCell w)]
          _ = ∑ v ∈ cells, ∑ w ∈ cells.filter (fun w => isNbr w v), (mCell v) ^ 2 := by
              have hsplit : ∑ v ∈ cells, ∑ w ∈ cells.filter (fun w => isNbr w v),
                  ((mCell v) ^ 2 + (mCell w) ^ 2) / 2 =
                  (1 / 2 : ℝ) * (∑ v ∈ cells, ∑ w ∈ cells.filter (fun w => isNbr w v), (mCell v) ^ 2) +
                  (1 / 2 : ℝ) * (∑ v ∈ cells, ∑ w ∈ cells.filter (fun w => isNbr w v), (mCell w) ^ 2) := by
                simp_rw [add_div, Finset.sum_add_distrib, div_eq_inv_mul, ← Finset.mul_sum]
                norm_num
              have hswap : ∑ v ∈ cells, ∑ w ∈ cells.filter (fun w => isNbr w v), (mCell w) ^ 2 =
                  ∑ w ∈ cells, ∑ v ∈ cells.filter (fun v => isNbr v w), (mCell w) ^ 2 := by
                simp_rw [Finset.sum_filter]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro w _
                apply Finset.sum_congr rfl; intro v _
                simp [hnbr_symm v w]
              rw [hsplit, hswap]; ring
          _ ≤ (9 : ℝ) ^ (d + 1) * ∑ v ∈ cells, (mCell v) ^ 2 := by
              rw [Finset.mul_sum]
              apply Finset.sum_le_sum; intro v _
              rw [Finset.sum_const, nsmul_eq_mul]
              have hc : ((cells.filter (fun w => isNbr w v)).card : ℝ) ≤ (9 : ℝ) ^ (d + 1) := by
                exact_mod_cast hnbr_card v
              exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      -- Combine `k = 1` and `k ≥ 2` terms with `hI_expand`
      have hge2_sum : ∑ k ∈ Finset.Icc 2 B.m, (2 : ℝ) ^ k *
          ∑ T ∈ FB, ∑ S ∈ FB.filter (fun S => IsCloseAt p R.P0 R.delta B k S T), μ T * μ S ≤
          4 * (9 : ℝ) ^ (d + 1) * ∑ j ∈ Finset.Icc 1 B.m, (2 : ℝ) ^ (j - 1) *
            ∑ T ∈ FB, ∑ S ∈ FB,
              if paramCellIdx p B.m R.P0 R.delta B j S = paramCellIdx p B.m R.P0 R.delta B j T then
                μ T * μ S else 0 := by
        calc ∑ k ∈ Finset.Icc 2 B.m, (2 : ℝ) ^ k *
              ∑ T ∈ FB, ∑ S ∈ FB.filter (fun S => IsCloseAt p R.P0 R.delta B k S T), μ T * μ S
            ≤ ∑ k ∈ Finset.Icc 2 B.m, (2 : ℝ) ^ k * ((9 : ℝ) ^ (d + 1) *
                ∑ T ∈ FB, ∑ S ∈ FB,
                  if paramCellIdx p B.m R.P0 R.delta B (k - 1) S =
                     paramCellIdx p B.m R.P0 R.delta B (k - 1) T then μ T * μ S else 0) :=
              Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hk_ge2 k hk) (by positivity)
          _ = 4 * (9 : ℝ) ^ (d + 1) * ∑ k ∈ Finset.Icc 2 B.m, (2 : ℝ) ^ ((k - 1) - 1) *
                ∑ T ∈ FB, ∑ S ∈ FB,
                  if paramCellIdx p B.m R.P0 R.delta B (k - 1) S =
                     paramCellIdx p B.m R.P0 R.delta B (k - 1) T then μ T * μ S else 0 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k hk
              have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
              have hpow : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ ((k - 1) - 1) := by
                have hk_eq : k = ((k - 1) - 1) + 2 := by omega
                conv_lhs => rw [hk_eq]
                rw [pow_add]; norm_num; ring
              rw [hpow]; ring
          _ ≤ 4 * (9 : ℝ) ^ (d + 1) * ∑ j ∈ Finset.Icc 1 B.m, (2 : ℝ) ^ (j - 1) *
                ∑ T ∈ FB, ∑ S ∈ FB,
                  if paramCellIdx p B.m R.P0 R.delta B j S =
                     paramCellIdx p B.m R.P0 R.delta B j T then μ T * μ S else 0 := by
              gcongr
              -- Reindex `k ∈ Icc 2 B.m` to `j = k - 1 ∈ Icc 1 (B.m - 1) ⊆ Icc 1 B.m`
              have hreindex : ∑ k ∈ Finset.Icc 2 B.m, (2 : ℝ) ^ ((k - 1) - 1) *
                  ∑ T ∈ FB, ∑ S ∈ FB,
                    (if paramCellIdx p B.m R.P0 R.delta B (k - 1) S =
                        paramCellIdx p B.m R.P0 R.delta B (k - 1) T then μ T * μ S else 0) =
                  ∑ j ∈ Finset.Icc 1 (B.m - 1), (2 : ℝ) ^ (j - 1) *
                  ∑ T ∈ FB, ∑ S ∈ FB,
                    (if paramCellIdx p B.m R.P0 R.delta B j S =
                        paramCellIdx p B.m R.P0 R.delta B j T then μ T * μ S else 0) := by
                apply Finset.sum_bij (fun k _ => k - 1)
                · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
                · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
                · intro j hj; simp only [Finset.mem_Icc] at hj
                  exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro k _; rfl
              rw [hreindex]
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
              · intro j _ _
                exact mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun T hT => Finset.sum_nonneg fun S hS => by
                    split_ifs
                    · exact mul_nonneg (hμ_prob.1 T hT) (hμ_prob.1 S hS)
                    · exact le_rfl)
      rw [hI_expand]
      have h9ge : (2 : ℝ) ≤ 4 * (9 : ℝ) ^ (d + 1) := by
        have : (1 : ℝ) ≤ (9 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
        linarith
      linarith
    -- Step 3: Markov pruning at threshold `M = 16 * 9^(d+1) / κB`
    set M : ℝ := 16 * (9 : ℝ) ^ (d + 1) / κB
    have hM_pos : 0 < M := by positivity
    have havg_le_halfM : ∑ T ∈ FB, μ T * V T ≤ M / 2 := by
      calc ∑ T ∈ FB, μ T * V T
          ≤ 4 * (9 : ℝ) ^ (d + 1) * treeEnergy FB (commonParamDepth p B.m R.P0 R.delta B) μ := havg_V
        _ ≤ 4 * (9 : ℝ) ^ (d + 1) * (2 / κB) := by gcongr
        _ = M / 2 := by simp only [M]; ring
    let Surv := FB.filter (fun T => V T ≤ M)
    let Bad := FB.filter (fun T => ¬ V T ≤ M)
    have hBad_mass : ∑ T ∈ Bad, μ T ≤ 1 / 2 := by
      have h1 : M * ∑ T ∈ Bad, μ T ≤ ∑ T ∈ FB, μ T * V T := by
        rw [Finset.mul_sum]
        calc ∑ T ∈ Bad, M * μ T
            ≤ ∑ T ∈ Bad, μ T * V T := by
              apply Finset.sum_le_sum; intro T hT
              have hT_bad : M < V T := not_le.mp (Finset.mem_filter.mp hT).2
              have hμT := hμ_prob.1 T (Finset.mem_filter.mp hT).1
              nlinarith
          _ ≤ ∑ T ∈ FB, μ T * V T :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun T hT _ => mul_nonneg (hμ_prob.1 T hT) (hV_nn T)
      nlinarith
    have hSurv_mass : 1 / 2 ≤ ∑ T ∈ Surv, μ T := by
      have hsplit : ∑ T ∈ Surv, μ T + ∑ T ∈ Bad, μ T = ∑ T ∈ FB, μ T :=
        Finset.sum_filter_add_sum_filter_not FB (fun T => V T ≤ M) μ
      linarith [hμ_prob.2]
    set Z_surv := ∑ T ∈ Surv, μ T
    have hZ_pos : 0 < Z_surv := by linarith
    -- Define `wB T = if T ∈ Surv then w_vol * (μ T / Z_surv) else 0`
    let wB (T : IndexedCopy d) : ℝ := if T ∈ Surv then w_vol * (μ T / Z_surv) else 0
    refine ⟨wB, ?_, ?_, ?_⟩
    · intro T hT
      dsimp [wB]; split_ifs
      · exact mul_nonneg (le_of_lt hw_pos) (div_nonneg (hμ_prob.1 T hT) (le_of_lt hZ_pos))
      · exact le_rfl
    · have hsum_wB : ∑ T ∈ FB, wB T = ∑ T ∈ Surv, w_vol * (μ T / Z_surv) := by
        dsimp [wB]
        rw [← Finset.sum_filter]
        congr 1; ext T; simp [Surv]
      rw [hsum_wB, ← Finset.mul_sum, ← Finset.sum_div, div_self (ne_of_gt hZ_pos), mul_one]
    · intro T hT hwT_pos
      have hT_surv : T ∈ Surv := by
        by_contra hnot; dsimp [wB] at hwT_pos; simp only [hnot, ↓reduceIte] at hwT_pos; linarith
      have hVT_le : V T ≤ M := (Finset.mem_filter.mp hT_surv).2
      have hTm_eq : T.m = B.m := (hFB_in T hT).1
      -- Bound each `wB S / S.T.L^d ≤ 2 * C_U * κB * μ S`
      have hD_pos : 0 < B.D := by unfold Block.D; positivity
      have hterm_le : ∀ S ∈ FB, wB S / S.T.L ^ d ≤ 2 * C_U * κB * μ S := by
        intro S hS
        have hSL_ge : B.D ≤ S.T.L := (hFB_in S hS).2.1
        have hSL_pow : B.D ^ d ≤ S.T.L ^ d := pow_le_pow_left₀ (le_of_lt hD_pos) hSL_ge d
        dsimp [wB]
        split_ifs with hSs
        · calc w_vol * (μ S / Z_surv) / S.T.L ^ d
              ≤ (C_U * B.D ^ d * κB) * (μ S / (1 / 2)) / B.D ^ d := by
                have hμS := hμ_prob.1 S hS
                have h1 : μ S / Z_surv ≤ μ S / (1 / 2) :=
                  div_le_div_of_nonneg_left hμS (by norm_num) hSurv_mass
                have h2 : w_vol * (μ S / Z_surv) ≤ (C_U * B.D ^ d * κB) * (μ S / (1 / 2)) :=
                  mul_le_mul hw_le_U h1 (div_nonneg hμS (le_of_lt hZ_pos)) (by positivity)
                exact div_le_div₀ (by positivity) h2 (pow_pos hD_pos d) hSL_pow
            _ = 2 * C_U * κB * μ S := by field_simp [ne_of_gt hD_pos]
        · rw [zero_div]; exact mul_nonneg (by positivity) (hμ_prob.1 S hS)
      have hseq_eq : (seq T.m T.hm).P0 = R.P0 ∧ (seq T.m T.hm).delta = R.delta := by
        have : ∀ (m₁ m₂ : ℕ) (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (he : m₁ = m₂),
            (seq m₁ h₁).P0 = (seq m₂ h₂).P0 ∧ (seq m₁ h₁).delta = (seq m₂ h₂).delta := by
          intro m₁ m₂ h₁ h₂ he; subst he; exact ⟨rfl, rfl⟩
        exact this T.m B.m T.hm B.hm hTm_eq
      have hsum_eq : ∑ k ∈ Finset.Icc 1 T.m, (2 : ℝ) ^ k *
            ∑ S ∈ FB.filter (fun S => IsCloseAt p (seq T.m T.hm).P0 (seq T.m T.hm).delta B k S T),
              (wB S / S.T.L ^ d) =
          ∑ k ∈ Finset.Icc 1 B.m, (2 : ℝ) ^ k *
            ∑ S ∈ FB.filter (fun S => IsCloseAt p R.P0 R.delta B k S T), (wB S / S.T.L ^ d) := by
        rw [hseq_eq.1, hseq_eq.2, hTm_eq]
      rw [hsum_eq]
      calc ∑ k ∈ Finset.Icc 1 B.m, (2 : ℝ) ^ k *
            ∑ S ∈ FB.filter (fun S => IsCloseAt p R.P0 R.delta B k S T), (wB S / S.T.L ^ d)
          ≤ ∑ k ∈ Finset.Icc 1 B.m, (2 : ℝ) ^ k *
            ∑ S ∈ FB.filter (fun S => IsCloseAt p R.P0 R.delta B k S T), (2 * C_U * κB * μ S) := by
            apply Finset.sum_le_sum; intro k _
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum fun S hS => hterm_le S (Finset.mem_filter.mp hS).1
        _ = 2 * C_U * κB * V T := by
            simp_rw [V, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _
            apply Finset.sum_congr rfl; intro S _; ring
        _ ≤ 2 * C_U * κB * M := by gcongr
        _ = 32 * (9 : ℝ) ^ (d + 1) * C_U := by
            simp only [M]; field_simp [ne_of_gt hκB_pos]; ring
  -- Step 3: Assemble global weight function `w T` across all blocks
  choose wBlock hwBlock_nn hwBlock_sum hwBlock_close using hblock_weights
  let w (T : IndexedCopy d) : ℝ :=
    if h : blk T ∈ Bset then wBlock (blk T) h T else 0
  refine ⟨w, E_B, ?_, hEB_meas, hEB_disj, hEB_sub_BU,
    fun B => Subset.trans (hEB_sub_BU B) (hBU_box B), ?_, ?_, ?_⟩
  · intro T hT
    have hB : blk T ∈ Bset := Finset.mem_image_of_mem blk hT
    dsimp [w]; simp only [hB, ↓reduceDIte]
    exact hwBlock_nn (blk T) hB T (Finset.mem_filter.mpr ⟨hT, rfl⟩)
  · intro B
    by_cases hB : B ∈ Bset
    · have hcongr : ∑ T ∈ F.filter (fun T => blk T = B), w T =
          ∑ T ∈ F.filter (fun T => blk T = B), wBlock B hB T := by
        apply Finset.sum_congr rfl; intro T hT
        have hTB : blk T = B := (Finset.mem_filter.mp hT).2
        dsimp [w]; subst hTB; simp only [hB, ↓reduceDIte]
      rw [hcongr, hwBlock_sum B hB]
    · have hemp : F.filter (fun T => blk T = B) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro T hT hTB; exact hB (hTB ▸ Finset.mem_image_of_mem blk hT)
      have hEB_emp : E_B B = ∅ := by
        have hBlist : B ∉ Blist := by rwa [Finset.mem_toList]
        dsimp only [E_B]; simp only [hBlist, ↓reduceDIte]
      rw [hemp, hEB_emp]; simp
  · rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := Bset) (fun T hT => Finset.mem_image_of_mem blk hT)]
    have hsum_B : ∀ B ∈ Bset, ∑ T ∈ F.filter (fun T => blk T = B), w T = (volume (E_B B)).toReal := by
      intro B hB
      have hcongr : ∑ T ∈ F.filter (fun T => blk T = B), w T =
          ∑ T ∈ F.filter (fun T => blk T = B), wBlock B hB T := by
        apply Finset.sum_congr rfl; intro T hT
        have hTB : blk T = B := (Finset.mem_filter.mp hT).2
        dsimp [w]; subst hTB; simp only [hB, ↓reduceDIte]
      rw [hcongr, hwBlock_sum B hB]
    rw [Finset.sum_congr rfl hsum_B, ← hEB_union]
    rw [measure_biUnion_finset (fun B₁ _ B₂ _ hne => hEB_disj B₁ B₂ hne) (fun B _ => hEB_meas B)]
    rw [ENNReal.toReal_sum (fun B _ => ne_of_lt (lt_of_le_of_lt (measure_mono (hEB_sub_BU B)) (hBU_fin B)))]
  · intro T hT hwT_pos
    have hB : blk T ∈ Bset := Finset.mem_image_of_mem blk hT
    have hwB_pos : 0 < wBlock (blk T) hB T := by
      dsimp [w] at hwT_pos; simp only [hB, ↓reduceDIte] at hwT_pos; exact hwT_pos
    have hbound := hwBlock_close (blk T) hB T (Finset.mem_filter.mpr ⟨hT, rfl⟩) hwB_pos
    -- Any `S ∈ F` close to `T` in `blk T` satisfies `InBlock S (blk T)`, hence `blk S = blk T`!
    have hfilter_eq : ∀ k,
        F.filter (fun S => IsCloseAt p (seq T.m T.hm).P0 (seq T.m T.hm).delta (blk T) k S T) =
        (F.filter (fun S => blk S = blk T)).filter (fun S =>
          IsCloseAt p (seq T.m T.hm).P0 (seq T.m T.hm).delta (blk T) k S T) := by
      intro k; ext S; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hSF, hcl⟩
        exact ⟨⟨hSF, inBlock_unique (hFblk S hSF).1 hcl.1⟩, hcl⟩
      · rintro ⟨⟨hSF, _⟩, hcl⟩; exact ⟨hSF, hcl⟩
    calc ∑ k ∈ Finset.Icc 1 T.m, (2 : ℝ) ^ k *
          ∑ S ∈ F.filter (fun S => IsCloseAt p (seq T.m T.hm).P0 (seq T.m T.hm).delta (blk T) k S T),
            (w S / S.T.L ^ d)
        = ∑ k ∈ Finset.Icc 1 T.m, (2 : ℝ) ^ k *
          ∑ S ∈ (F.filter (fun S => blk S = blk T)).filter (fun S =>
            IsCloseAt p (seq T.m T.hm).P0 (seq T.m T.hm).delta (blk T) k S T),
            (wBlock (blk T) hB S / S.T.L ^ d) := by
          apply Finset.sum_congr rfl; intro k _
          rw [hfilter_eq k]; congr 1
          apply Finset.sum_congr rfl; intro S hS
          have hSB : blk S = blk T := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
          dsimp [w]; simp only [hSB, hB, ↓reduceDIte]
      _ ≤ 32 * (9 : ℝ) ^ (d + 1) * C_U := hbound

end LocalWeights

open LocalWeights in
/-- **Lemma 7.1 (Weight selection and close-pair bound `(W)`).** -/
theorem lem_7_1_weights_proved
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (hU : SatisfiesU d p seq) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ (c : ZMod 2 × (Fin d → ZMod 4)) (F : Finset (IndexedCopy d))
        (blk : IndexedCopy d → Block d),
        (∀ T ∈ F, InBlock T (blk T) ∧ (blk T).color = c) →
        ∃ (w : IndexedCopy d → ℝ) (E_B : Block d → Set (Euc d)),
          (∀ T ∈ F, 0 ≤ w T) ∧
          (∀ B, MeasurableSet (E_B B)) ∧
          (∀ B₁ B₂, B₁ ≠ B₂ → Disjoint (E_B B₁) (E_B B₂)) ∧
          (∀ B, E_B B ⊆ ⋃ T ∈ F.filter (fun T => blk T = B), T.T.apply '' (seq T.m T.hm).Omega) ∧
          (∀ B, E_B B ⊆ {x : Euc d | ∀ i, B.D * (B.j i : ℝ) ≤ x i ∧ x i ≤ B.D * ((B.j i : ℝ) + 3)}) ∧
          (∀ B, ∑ T ∈ F.filter (fun T => blk T = B), w T = (volume (E_B B)).toReal) ∧
          (∑ T ∈ F, w T = (volume (⋃ T ∈ F, T.T.apply '' (seq T.m T.hm).Omega)).toReal) ∧
          (∀ T ∈ F, 0 < w T →
            ∑ k ∈ Finset.Icc 1 T.m, (2 : ℝ) ^ k *
              ∑ S ∈ F.filter (fun S =>
                IsCloseAt p (seq T.m T.hm).P0 (seq T.m T.hm).delta (blk T) k S T),
                (w S / S.T.L ^ d) ≤ C_p) :=
  lem_7_1_weights_strong d hd p hp seq hU

end HaloDisproof
