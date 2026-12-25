/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import HaloDisproof.Defs.Construction
public import HaloDisproof.Defs.Analysis
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Proofs of Proposition 1.2 (Busemann--Feller Blowup) and Lemma 2.1 (Word Coupling)

Pure Mathlib proofs of:
- `prop_1_2_bf_blowup_proved`: Blowup `φ_{B_H}(2) = ∞` of the Busemann--Feller closure of
  Hagelstein's two-interval family (Section 1, Proposition 1.2).
- `lem_2_1_word_coupling_proved`: Total-variation coupling bound `N_req (N_req - 1) / (2 H)`
  for querying `N_req` distinct four-cell words inside a parent (Section 2, Lemma 2.1). -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset Filter Topology
open scoped ENNReal NNReal Classical

/-! ### Helper lemmas for 1D interval volumes in `Euc 1` -/

private lemma volume_euc1_Ioo (a b : ℝ) :
    volume ({x : Euc 1 | a < x 0 ∧ x 0 < b}) = ENNReal.ofReal (b - a) := by
  have hEq : ({x : Euc 1 | a < x 0 ∧ x 0 < b} : Set (Euc 1)) =
      Set.pi Set.univ (fun _ : Fin 1 => Set.Ioo a b) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioo]
    exact ⟨fun h i => by fin_cases i; exact h, fun h => h 0⟩
  rw [hEq]
  change (Measure.pi (fun _ : Fin 1 => (volume : Measure ℝ))) (Set.pi Set.univ (fun _ => Set.Ioo a b)) = _
  rw [Measure.pi_pi]
  simp [Real.volume_Ioo]

private lemma volume_euc1_Iio (b : ℝ) :
    volume ({x : Euc 1 | x 0 < b}) = ⊤ := by
  have hEq : ({x : Euc 1 | x 0 < b} : Set (Euc 1)) =
      Set.pi Set.univ (fun _ : Fin 1 => Set.Iio b) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iio]
    exact ⟨fun h i => by fin_cases i; exact h, fun h => h 0⟩
  rw [hEq]
  change (Measure.pi (fun _ : Fin 1 => (volume : Measure ℝ))) (Set.pi Set.univ (fun _ => Set.Iio b)) = _
  rw [Measure.pi_pi]
  simp [Real.volume_Iio]

/-! ### Proposition 1.2: Blowup of the Busemann--Feller closure of Hagelstein's family -/

theorem prop_1_2_bf_blowup_proved
    (A : ℕ → ℝ) (hA_pos : ∀ j, 0 < A j) (hA_top : Tendsto A atTop atTop) :
    halo 1 (hagelsteinBasis A) 2 = ⊤ := by
  unfold halo
  simp only [show (1 : ℝ) < 2 by norm_num, ↓reduceIte]
  set E : Set (Euc 1) := {x : Euc 1 | -1 < x 0 ∧ x 0 < 1}
  have hE_meas : MeasurableSet E := by
    have hEq : E = Set.pi Set.univ (fun _ : Fin 1 => Set.Ioo (-1 : ℝ) 1) := by
      ext x; simp only [E, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioo]
      exact ⟨fun h i => by fin_cases i; exact h, fun h => h 0⟩
    rw [hEq]
    exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have hE_vol : volume E = ENNReal.ofReal 2 := by
    have h := volume_euc1_Ioo (-1 : ℝ) 1
    have h2 : (1 : ℝ) - (-1) = 2 := by norm_num
    rw [h2] at h
    exact h
  have hE_pos : 0 < volume E := by rw [hE_vol]; positivity
  have hE_fin : volume E < ⊤ := by rw [hE_vol]; exact ENNReal.ofReal_lt_top
  refine top_unique ?_
  refine le_trans ?_ (le_iSup₂_of_le E hE_meas (le_iSup₂_of_le hE_pos hE_fin le_rfl))
  have hsub : {z : Euc 1 | z 0 < 0} ⊆
      {z : Euc 1 | ENNReal.ofReal (1 / 2) <
        maxOp 1 (hagelsteinBasis A) (E.indicator (fun _ => (1 : ℝ))) z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have hEv := (Filter.tendsto_atTop.mp hA_top) (max 1 (|z 0| / 2 + 1))
    rcases Filter.eventually_atTop.mp hEv with ⟨N, hN⟩
    set j : ℕ := max N 1
    have hj1 : 1 ≤ j := le_max_right N 1
    have hAj : max 1 (|z 0| / 2 + 1) ≤ A j := hN j (le_max_left N 1)
    have hAj_gt : |z 0| / 2 < A j := by
      linarith [le_max_right (1 : ℝ) (|z 0| / 2 + 1)]
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := by positivity
    have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := by positivity
    have h2j1_half : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(j : ℤ)) / 2 := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
      ring
    set denom : ℝ := A j + (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))
    have hdenom_pos : 0 < denom := by linarith [hA_pos j]
    set s : ℝ := -z 0 / denom
    have hs_pos : 0 < s := div_pos (neg_pos.mpr hz) hdenom_pos
    have hs_lt2 : s < 2 := by
      rw [div_lt_iff₀ hdenom_pos]
      have habs : -z 0 = |z 0| := (abs_of_neg hz).symm
      rw [habs]
      linarith
    set T : Homothety 1 := ⟨0, s, hs_pos⟩
    set R : Set (Euc 1) := T.apply '' hagelsteinProto A j
    have hR_mem : R ∈ hagelsteinBasis A := ⟨j, T, hj1, rfl⟩
    have hz_mem : z ∈ R := by
      refine ⟨fun _ => -denom, ?_, ?_⟩
      · simp only [hagelsteinProto, Set.mem_ofPred_eq]
        left
        constructor <;> linarith
      · ext i; fin_cases i
        simp only [Homothety.apply, T, Pi.zero_apply, zero_add]
        dsimp only [s]
        have hdne : denom ≠ 0 := hdenom_pos.ne'
        field_simp [hdne]
        rfl
    set I₁ : Set (Euc 1) := {x : Euc 1 | s * (-A j - (2 : ℝ) ^ (-(j : ℤ))) < x 0 ∧ x 0 < s * (-A j)}
    set I₂ : Set (Euc 1) := {x : Euc 1 | -(s / 2) < x 0 ∧ x 0 < s / 2}
    have hR_sub : R ⊆ I₁ ∪ I₂ := by
      rintro y ⟨x, hx, rfl⟩
      simp only [hagelsteinProto, Set.mem_ofPred_eq] at hx
      simp only [Set.mem_union, I₁, I₂, Set.mem_ofPred_eq, Homothety.apply, T, Pi.zero_apply, zero_add]
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨mul_lt_mul_of_pos_left h1 hs_pos, mul_lt_mul_of_pos_left h2 hs_pos⟩
      · right; constructor <;> nlinarith
    have hI₂_sub_R : I₂ ⊆ R := by
      intro y hy
      simp only [I₂, Set.mem_ofPred_eq] at hy
      refine ⟨fun _ => y 0 / s, ?_, ?_⟩
      · simp only [hagelsteinProto, Set.mem_ofPred_eq]
        right
        rw [lt_div_iff₀ hs_pos, div_lt_iff₀ hs_pos]
        constructor <;> linarith
      · ext i; fin_cases i
        simp only [Homothety.apply, T, Pi.zero_apply, zero_add]
        have hsne : s ≠ 0 := hs_pos.ne'
        field_simp [hsne]
        rfl
    have hI₂_sub_E : I₂ ⊆ E := by
      intro y hy
      simp only [I₂, E, Set.mem_ofPred_eq] at hy ⊢
      constructor <;> linarith
    have hvol_R_le : volume R ≤ ENNReal.ofReal (s * (1 + (2 : ℝ) ^ (-(j : ℤ)))) := by
      calc volume R ≤ volume (I₁ ∪ I₂) := measure_mono hR_sub
        _ ≤ volume I₁ + volume I₂ := measure_union_le I₁ I₂
        _ = ENNReal.ofReal (s * (-A j) - s * (-A j - (2 : ℝ) ^ (-(j : ℤ)))) +
            ENNReal.ofReal (s / 2 - -(s / 2)) := by
              rw [volume_euc1_Ioo, volume_euc1_Ioo]
        _ = ENNReal.ofReal (s * (2 : ℝ) ^ (-(j : ℤ))) + ENNReal.ofReal s := by
              congr 2 <;> ring
        _ = ENNReal.ofReal (s * (2 : ℝ) ^ (-(j : ℤ)) + s) := by
              rw [← ENNReal.ofReal_add (by positivity) hs_pos.le]
        _ = ENNReal.ofReal (s * (1 + (2 : ℝ) ^ (-(j : ℤ)))) := by congr 1; ring
    have hvol_R_pos : 0 < volume R := by
      calc (0 : ℝ≥0∞) < ENNReal.ofReal s := by positivity
        _ = volume I₂ := by
          rw [volume_euc1_Ioo]; congr 1; ring
        _ ≤ volume R := measure_mono hI₂_sub_R
    have hvol_R_fin : volume R ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hvol_R_le ENNReal.ofReal_lt_top)
    have hnum_ge : ENNReal.ofReal s ≤
        ∫⁻ x in R, ENNReal.ofReal |(E.indicator (fun _ => (1 : ℝ))) x| := by
      calc ENNReal.ofReal s = volume I₂ := by rw [volume_euc1_Ioo]; congr 1; ring
        _ = ∫⁻ _ in I₂, (1 : ℝ≥0∞) := by simp
        _ ≤ ∫⁻ x in I₂, ENNReal.ofReal |(E.indicator (fun _ => (1 : ℝ))) x| := by
          refine setLIntegral_mono' (by
            have hEq : I₂ = Set.pi Set.univ (fun _ : Fin 1 => Set.Ioo (-(s / 2)) (s / 2)) := by
              ext x; simp only [I₂, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioo]
              exact ⟨fun h i => by fin_cases i; exact h, fun h => h 0⟩
            rw [hEq]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)) ?_
          intro x hx
          have hxE : x ∈ E := hI₂_sub_E hx
          simp [Set.indicator_of_mem hxE]
        _ ≤ ∫⁻ x in R, ENNReal.ofReal |(E.indicator (fun _ => (1 : ℝ))) x| :=
          lintegral_mono_set hI₂_sub_R
    have h2j_le_half : (2 : ℝ) ^ (-(j : ℤ)) ≤ 1 / 2 := by
      have h1 : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj1
      have h2 : (-(j : ℤ)) ≤ -1 := by omega
      calc (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h2
        _ = 1 / 2 := by norm_num
    have hlavg_gt : ENNReal.ofReal (1 / 2) <
        lavg 1 R (fun x => ENNReal.ofReal |(E.indicator (fun _ => (1 : ℝ))) x|) := by
      unfold lavg
      have h1 : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (s * (1 + (2 : ℝ) ^ (-(j : ℤ)))) <
          ENNReal.ofReal s := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        refine (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr ?_
        nlinarith
      have h2 : ENNReal.ofReal (1 / 2) * volume R <
          ∫⁻ x in R, ENNReal.ofReal |(E.indicator (fun _ => (1 : ℝ))) x| := by
        calc ENNReal.ofReal (1 / 2) * volume R
            ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (s * (1 + (2 : ℝ) ^ (-(j : ℤ)))) := by
              gcongr
          _ < ENNReal.ofReal s := h1
          _ ≤ ∫⁻ x in R, ENNReal.ofReal |(E.indicator (fun _ => (1 : ℝ))) x| := hnum_ge
      rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hvol_R_pos.ne') (Or.inl hvol_R_fin)]
    exact lt_of_lt_of_le hlavg_gt
      (le_iSup₂_of_le R hR_mem (le_iSup_of_le hz_mem le_rfl))
  have htop : volume {z : Euc 1 | ENNReal.ofReal (1 / 2) <
      maxOp 1 (hagelsteinBasis A) (E.indicator (fun _ => (1 : ℝ))) z} = ⊤ :=
    top_unique (by rw [← volume_euc1_Iio 0]; exact measure_mono hsub)
  rw [htop, ENNReal.top_div_of_ne_top hE_fin.ne]

/-! ### Lemma 2.1: Word coupling inside a parent -/

/-- Exact fiber size of `π ↦ (fun i => π (pos i))` on `Equiv.Perm (Fin H)` is `(H - N_req)!`. -/
private lemma card_perm_restrict_eq {H N_req : ℕ}
    (pos : Fin N_req ↪ Fin H) (f : Fin N_req ↪ Fin H) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin H) => ∀ i, π (pos i) = f i)).card =
      Nat.factorial (H - N_req) := by
  let S_dom : Finset (Fin H) := Finset.univ.image pos
  let S_cod : Finset (Fin H) := Finset.univ.image f
  have hcard_dom : S_dom.card = N_req := by
    rw [Finset.card_image_of_injective _ pos.injective, Finset.card_fin]
  have hcard_cod : S_cod.card = N_req := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  let e_dom : {x : Fin H // x ∉ S_dom} ≃ Fin (H - N_req) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have : Fintype.card {x : Fin H // x ∈ S_dom} = S_dom.card := Fintype.card_coe S_dom
      rw [this, hcard_dom])
  let e_cod : {x : Fin H // x ∉ S_cod} ≃ Fin (H - N_req) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have : Fintype.card {x : Fin H // x ∈ S_cod} = S_cod.card := Fintype.card_coe S_cod
      rw [this, hcard_cod])
  let midEquiv : {π : Equiv.Perm (Fin H) // ∀ i, π (pos i) = f i} →
      ({x : Fin H // x ∉ S_dom} ≃ {y : Fin H // y ∉ S_cod}) :=
    fun ⟨π, hπ⟩ =>
      { toFun := fun ⟨x, hx⟩ => ⟨π x, by
          simp only [S_cod, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro i hi
          apply hx
          simp only [S_dom, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨i, π.injective (by rw [hπ i, hi])⟩⟩
        invFun := fun ⟨y, hy⟩ => ⟨π.symm y, by
          simp only [S_dom, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro i hi
          apply hy
          simp only [S_cod, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨i, ?_⟩
          have := congrArg π hi
          simp [hπ i] at this
          exact this⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (π.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (π.apply_symm_apply y) }
  let toPerm : {π : Equiv.Perm (Fin H) // ∀ i, π (pos i) = f i} ≃ Equiv.Perm (Fin (H - N_req)) :=
    { toFun := fun p => (e_dom.symm.trans (midEquiv p)).trans e_cod
      invFun := fun σ =>
        let g : {x : Fin H // x ∉ S_dom} ≃ {y : Fin H // y ∉ S_cod} :=
          (e_dom.trans σ).trans e_cod.symm
        let raw : Fin H → Fin H := fun x =>
          if hx : x ∈ S_dom then f (Classical.choose (Finset.mem_image.mp hx))
          else (g ⟨x, hx⟩).1
        have hraw_pos : ∀ i, raw (pos i) = f i := by
          intro i
          have hmem : pos i ∈ S_dom := Finset.mem_image_of_mem pos (Finset.mem_univ i)
          simp only [raw, hmem, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          rw [pos.injective hspec]
        have hraw_inj : Function.Injective raw := by
          intro x₁ x₂ h
          by_cases hx₁ : x₁ ∈ S_dom <;> by_cases hx₂ : x₂ ∈ S_dom
          · simp only [raw, hx₁, hx₂, ↓reduceDIte] at h
            have h1 := (Classical.choose_spec (Finset.mem_image.mp hx₁)).2
            have h2 := (Classical.choose_spec (Finset.mem_image.mp hx₂)).2
            rw [← h1, ← h2, f.injective h]
          · simp only [raw, hx₁, hx₂, ↓reduceDIte] at h
            exfalso
            exact (g ⟨x₂, hx₂⟩).2 (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
          · simp only [raw, hx₁, hx₂, ↓reduceDIte] at h
            exfalso
            exact (g ⟨x₁, hx₁⟩).2 (h.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
          · simp only [raw, hx₁, hx₂, ↓reduceDIte] at h
            have hg := g.injective (Subtype.ext h)
            exact congrArg Subtype.val hg
        ⟨Equiv.ofBijective raw (Finite.injective_iff_bijective.mp hraw_inj), hraw_pos⟩
      left_inv := fun ⟨π, hπ⟩ => by
        apply Subtype.ext
        ext x
        by_cases hx : x ∈ S_dom
        · rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
          simp only [Equiv.ofBijective_apply, hx, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hx)).2
          rw [pos.injective hspec, hπ i]
        · simp [Equiv.ofBijective_apply, midEquiv, hx]
      right_inv := fun σ => by
        ext z
        have hmem : (e_dom.symm z).1 ∉ S_dom := (e_dom.symm z).2
        simp [midEquiv, hmem] }
  rw [← Fintype.card_subtype, Fintype.card_congr toPerm, Fintype.card_perm, Fintype.card_fin]

/-- Count of residues `r ∈ Fin 8` in `Fin H` when `8 ∣ H` is `H / 8`. -/
private lemma card_mod8_eq {H : ℕ} (hH : 8 ∣ H) (r : Fin 8) :
    (Finset.univ.filter (fun x : Fin H => x.val % 8 = r.val)).card = H / 8 := by
  rcases hH with ⟨q, rfl⟩
  have hbij : (Finset.univ.filter (fun x : Fin (8 * q) => x.val % 8 = r.val)) =
      Finset.univ.image (fun k : Fin q => ⟨8 * k.val + r.val, by omega⟩) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨⟨x.val / 8, by omega⟩, ?_⟩
      ext; dsimp; omega
    · rintro ⟨k, rfl⟩
      dsimp; omega
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ h
    ext
    have hval := congrArg Fin.val h
    dsimp at hval
    omega

/-- TV distance between `p` and `q` when `α * p_w ≤ q_w` is at most `1 - α`. -/
private lemma tv_le_one_sub_alpha {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (α : ℝ) (hα1 : α ≤ 1)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hq_sum : ∑ i, q i = 1) (hle : ∀ i, α * p i ≤ q i) :
    (1 / 2 : ℝ) * ∑ i, |p i - q i| ≤ 1 - α := by
  have h1 : ∑ i, (p i - q i) = 0 := by rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
  have h2 : ∑ i, |p i - q i| = 2 * ∑ i, max (p i - q i) 0 := by
    have hpt : ∀ i, |p i - q i| = 2 * max (p i - q i) 0 - (p i - q i) := by
      intro i
      by_cases h : 0 ≤ p i - q i
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · push Not at h
        rw [abs_of_neg h, max_eq_right h.le]; ring
    calc ∑ i, |p i - q i|
        = ∑ i, (2 * max (p i - q i) 0 - (p i - q i)) := Finset.sum_congr rfl (fun i _ => hpt i)
      _ = ∑ i, 2 * max (p i - q i) 0 - ∑ i, (p i - q i) := Finset.sum_sub_distrib _ _
      _ = 2 * ∑ i, max (p i - q i) 0 := by rw [← Finset.mul_sum, h1, sub_zero]
  rw [h2]
  have hmax : ∀ i, max (p i - q i) 0 ≤ (1 - α) * p i := by
    intro i
    apply max_le
    · linarith [hle i]
    · exact mul_nonneg (by linarith) (hp_nn i)
  calc (1 / 2 : ℝ) * (2 * ∑ i, max (p i - q i) 0)
      = ∑ i, max (p i - q i) 0 := by ring
    _ ≤ ∑ i, (1 - α) * p i := Finset.sum_le_sum (fun i _ => hmax i)
    _ = (1 - α) * ∑ i, p i := (Finset.mul_sum _ _ _).symm
    _ = 1 - α := by rw [hp_sum, mul_one]

theorem lem_2_1_word_coupling_proved
    (H N_req : ℕ) (hH_pos : 0 < H) (hH_div : 8 ∣ H) (hN : N_req ≤ H)
    (pos : Fin N_req ↪ Fin H) :
    (1 / 2 : ℝ) * ∑ w : Fin N_req → Fin 8,
      |finProb (fun π : Equiv.Perm (Fin H) => ∀ i, (π (pos i)).val % 8 = (w i).val) -
        ((8 : ℝ) ^ N_req)⁻¹| ≤
      (N_req * (N_req - 1) : ℝ) / (2 * (H : ℝ)) := by
  let p : (Fin N_req → Fin 8) → ℝ := fun w =>
    finProb (fun π : Equiv.Perm (Fin H) => ∀ i, (π (pos i)).val % 8 = (w i).val)
  let q : (Fin N_req → Fin 8) → ℝ := fun _ => ((8 : ℝ) ^ N_req)⁻¹
  let α : ℝ := ((Finset.univ.filter (fun f : Fin N_req → Fin H => Function.Injective f)).card : ℝ) /
    ((H : ℝ) ^ N_req)
  have hH_pow_pos : (0 : ℝ) < (H : ℝ) ^ N_req := by positivity
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hH_pow_pos]
    have hcard : (Finset.univ.filter (fun f : Fin N_req → Fin H => Function.Injective f)).card ≤
        Fintype.card (Fin N_req → Fin H) := Finset.card_filter_le _ _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
    exact_mod_cast hcard
  have hp_nn : ∀ w, 0 ≤ p w := by
    intro w; unfold p finProb; positivity
  have hp_sum : ∑ w, p w = 1 := by
    unfold p finProb
    rw [← Finset.mul_sum]
    have hpart : ∑ w : Fin N_req → Fin 8,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin H) => ∀ i, (π (pos i)).val % 8 = (w i).val)).card =
        Fintype.card (Equiv.Perm (Fin H)) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext π
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
        exact ⟨fun i => ⟨(π (pos i)).val % 8, Nat.mod_lt _ (by decide)⟩, fun _ => rfl⟩
      · intro w₁ _ w₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro π h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        apply hne; ext i; rw [← h1 i, h2 i]
    have hcard_pos : (Fintype.card (Equiv.Perm (Fin H)) : ℝ) ≠ 0 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero H)
    have hsum_cast : (∑ x : Fin N_req → Fin 8,
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin H) =>
          ∀ i, (π (pos i)).val % 8 = (x i).val)).card : ℝ)) =
        (Fintype.card (Equiv.Perm (Fin H)) : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hpart
    rw [show (∑ x : Fin N_req → Fin 8,
        ((@Finset.filter _ (fun π : Equiv.Perm (Fin H) => ∀ i, (π (pos i)).val % 8 = (x i).val)
          (Classical.decPred _) Finset.univ).card : ℝ)) =
        (Fintype.card (Equiv.Perm (Fin H)) : ℝ) from by
      convert hsum_cast using 2 with x
      congr 1; congr 1
      exact Finset.filter_congr_decidable Finset.univ
        (fun π : Equiv.Perm (Fin H) => ∀ i, (π (pos i)).val % 8 = (x i).val) _]
    exact inv_mul_cancel₀ hcard_pos
  have hq_sum : ∑ w : Fin N_req → Fin 8, q w = 1 := by
    simp only [q, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    have hne : ((8 : ℝ) ^ N_req) ≠ 0 := by positivity
    push_cast
    exact mul_inv_cancel₀ hne
  have hperm_eq : ∀ w : Fin N_req → Fin 8,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin H) => ∀ i, (π (pos i)).val % 8 = (w i).val)).card =
        Nat.factorial (H - N_req) *
          (Finset.univ.filter (fun f : Fin N_req → Fin H =>
            Function.Injective f ∧ ∀ i, (f i).val % 8 = (w i).val)).card := by
    intro w
    let S_inj := Finset.univ.filter (fun f : Fin N_req → Fin H =>
      Function.Injective f ∧ ∀ i, (f i).val % 8 = (w i).val)
    have hfib : Finset.univ.filter (fun π : Equiv.Perm (Fin H) => ∀ i, (π (pos i)).val % 8 = (w i).val) =
        S_inj.biUnion (fun f => Finset.univ.filter (fun π : Equiv.Perm (Fin H) => ∀ i, π (pos i) = f i)) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S_inj]
      constructor
      · intro h
        exact ⟨fun i => π (pos i), ⟨π.injective.comp pos.injective, h⟩, fun _ => rfl⟩
      · rintro ⟨f, ⟨_, hf⟩, hπ⟩ i
        rw [hπ i, hf i]
    rw [hfib, Finset.card_biUnion]
    · have hconst : ∀ f ∈ S_inj,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin H) => ∀ i, π (pos i) = f i)).card =
            Nat.factorial (H - N_req) := by
        intro f hf
        have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2.1
        exact card_perm_restrict_eq pos ⟨f, hinj⟩
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro f₁ _ f₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      apply hne; ext i; rw [← h1 i, h2 i]
  have hinj_card :
      Nat.factorial (H - N_req) *
        (Finset.univ.filter (fun f : Fin N_req → Fin H => Function.Injective f)).card =
        Nat.factorial H := by
    have htot := Finset.card_biUnion
      (s := Finset.univ.filter (fun f : Fin N_req → Fin H => Function.Injective f))
      (t := fun f => Finset.univ.filter (fun π : Equiv.Perm (Fin H) => ∀ i, π (pos i) = f i))
      (by
        intro f₁ _ f₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro π h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        apply hne; ext i; rw [← h1 i, h2 i])
    have huniv : (Finset.univ.filter (fun f : Fin N_req → Fin H => Function.Injective f)).biUnion
        (fun f => Finset.univ.filter (fun π : Equiv.Perm (Fin H) => ∀ i, π (pos i) = f i)) =
        Finset.univ := by
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun i => π (pos i), π.injective.comp pos.injective, fun _ => rfl⟩
    rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at htot
    rw [htot]
    have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin N_req → Fin H => Function.Injective f),
        (Finset.univ.filter (fun π : Equiv.Perm (Fin H) => ∀ i, π (pos i) = f i)).card =
          Nat.factorial (H - N_req) := by
      intro f hf
      exact card_perm_restrict_eq pos ⟨f, (Finset.mem_filter.mp hf).2⟩
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hall_w : ∀ w : Fin N_req → Fin 8,
      (Finset.univ.filter (fun f : Fin N_req → Fin H => ∀ i, (f i).val % 8 = (w i).val)).card =
        (H / 8) ^ N_req := by
    intro w
    have hEq : Finset.univ.filter (fun f : Fin N_req → Fin H => ∀ i, (f i).val % 8 = (w i).val) =
        Fintype.piFinset (fun i : Fin N_req =>
          Finset.univ.filter (fun x : Fin H => x.val % 8 = (w i).val)) := by
      ext f; simp [Fintype.mem_piFinset]
    rw [hEq, Fintype.card_piFinset]
    simp_rw [card_mod8_eq hH_div]
    simp
  have hle : ∀ w, α * p w ≤ q w := by
    intro w
    dsimp only [α, p, q, finProb]
    rw [Fintype.card_perm, Fintype.card_fin]
    have hpw_dec :
        (@Finset.filter _ (fun π : Equiv.Perm (Fin H) => ∀ i, (π (pos i)).val % 8 = (w i).val)
          (Classical.decPred _) Finset.univ) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin H) =>
          ∀ i, (π (pos i)).val % 8 = (w i).val) :=
      Finset.filter_congr_decidable _ _ _
    rw [hpw_dec, hperm_eq w]
    push_cast
    have hfac_ne : (Nat.factorial H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero H)
    have hinj_real : (Nat.factorial (H - N_req) : ℝ) *
        ((Finset.univ.filter (fun f : Fin N_req → Fin H => Function.Injective f)).card : ℝ) =
        (Nat.factorial H : ℝ) := by exact_mod_cast hinj_card
    have hsimp : ((Finset.univ.filter (fun f : Fin N_req → Fin H => Function.Injective f)).card : ℝ) /
        (H : ℝ) ^ N_req *
        ((Nat.factorial H : ℝ)⁻¹ *
          ((Nat.factorial (H - N_req) : ℝ) *
            ((Finset.univ.filter (fun f : Fin N_req → Fin H =>
              Function.Injective f ∧ ∀ i, (f i).val % 8 = (w i).val)).card : ℝ))) =
        ((Finset.univ.filter (fun f : Fin N_req → Fin H =>
            Function.Injective f ∧ ∀ i, (f i).val % 8 = (w i).val)).card : ℝ) /
          (H : ℝ) ^ N_req := by
      field_simp [hH_pow_pos.ne', hfac_ne]
      linear_combination
        ((Finset.univ.filter (fun f : Fin N_req → Fin H =>
          Function.Injective f ∧ ∀ i, (f i).val % 8 = (w i).val)).card : ℝ) * hinj_real
    rw [hsimp]
    have hsub : (Finset.univ.filter (fun f : Fin N_req → Fin H =>
          Function.Injective f ∧ ∀ i, (f i).val % 8 = (w i).val)).card ≤
        (Finset.univ.filter (fun f : Fin N_req → Fin H =>
          ∀ i, (f i).val % 8 = (w i).val)).card := by
      apply Finset.card_le_card
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact hf.2
    rw [hall_w w] at hsub
    have hdiv8 : ((H / 8 : ℕ) : ℝ) = (H : ℝ) / 8 := by
      rcases hH_div with ⟨k, rfl⟩
      rw [Nat.mul_div_right k (by decide : 0 < 8)]
      push_cast; ring
    have hsub_r : ((Finset.univ.filter (fun f : Fin N_req → Fin H =>
          Function.Injective f ∧ ∀ i, (f i).val % 8 = (w i).val)).card : ℝ) ≤
        ((H : ℝ) / 8) ^ N_req := by
      calc _ ≤ (((H / 8) ^ N_req : ℕ) : ℝ) := by exact_mod_cast hsub
        _ = ((H / 8 : ℕ) : ℝ) ^ N_req := by push_cast; rfl
        _ = ((H : ℝ) / 8) ^ N_req := by rw [hdiv8]
    calc _ ≤ ((H : ℝ) / 8) ^ N_req / (H : ℝ) ^ N_req :=
          div_le_div_of_nonneg_right hsub_r hH_pow_pos.le
      _ = ((8 : ℝ) ^ N_req)⁻¹ := by
          rw [div_pow, div_div, mul_comm ((8 : ℝ) ^ N_req), ← div_div,
            div_self hH_pow_pos.ne', one_div]
  refine le_trans (tv_le_one_sub_alpha p q α hα_le1 hp_nn hp_sum hq_sum hle) ?_
  have hcomp_card :
      (Finset.univ.filter (fun f : Fin N_req → Fin H => ¬ Function.Injective f)).card +
      (Finset.univ.filter (fun f : Fin N_req → Fin H => Function.Injective f)).card =
      H ^ N_req := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun f : Fin N_req → Fin H => Function.Injective f)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
    omega
  have h1_sub : 1 - α =
      ((Finset.univ.filter (fun f : Fin N_req → Fin H => ¬ Function.Injective f)).card : ℝ) /
        (H : ℝ) ^ N_req := by
    dsimp only [α]
    rw [one_sub_div hH_pow_pos.ne']
    congr 1
    have hc : ((Finset.univ.filter (fun f : Fin N_req → Fin H => ¬ Function.Injective f)).card : ℝ) +
        ((Finset.univ.filter (fun f : Fin N_req → Fin H => Function.Injective f)).card : ℝ) =
        (H : ℝ) ^ N_req := by exact_mod_cast hcomp_card
    linarith
  rw [h1_sub]
  rcases eq_or_ne N_req 0 with rfl | hN0
  · have hzero : (Finset.univ.filter (fun f : Fin 0 → Fin H => ¬ Function.Injective f)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ hf; exact hf (fun i => Fin.elim0 i)
    rw [hzero]
    simp
  · let pairs := (Finset.univ : Finset (Fin N_req × Fin N_req)).filter (fun ij => ij.1 < ij.2)
    have hsub_noninj :
        Finset.univ.filter (fun f : Fin N_req → Fin H => ¬ Function.Injective f) ⊆
        pairs.biUnion (fun ij => Finset.univ.filter (fun f : Fin N_req → Fin H => f ij.1 = f ij.2)) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [Function.Injective, not_forall] at hf
      rcases hf with ⟨i, j, heq, hne⟩
      simp only [Finset.mem_biUnion, pairs, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(i, j), hlt, heq⟩
      · exact ⟨(j, i), hgt, heq.symm⟩
    have hpair_card : ∀ ij ∈ pairs,
        (Finset.univ.filter (fun f : Fin N_req → Fin H => f ij.1 = f ij.2)).card =
          H ^ (N_req - 1) := by
      intro ⟨i, j⟩ hij
      have hne : i ≠ j := ne_of_lt (Finset.mem_filter.mp hij).2
      let e : {f : Fin N_req → Fin H // f i = f j} ≃ ({k : Fin N_req // k ≠ j} → Fin H) :=
        { toFun := fun ⟨f, _⟩ k => f k.1
          invFun := fun g => ⟨fun k => if hk : k = j then g ⟨i, hne⟩ else g ⟨k, hk⟩, by
            simp [hne]⟩
          left_inv := fun ⟨f, hfi⟩ => by
            apply Subtype.ext; ext k
            by_cases hk : k = j
            · subst hk; simp [hfi]
            · simp [hk]
          right_inv := fun g => by
            ext ⟨k, hk⟩; simp [hk] }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
      congr 1
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hpairs_count : 2 * pairs.card = N_req * (N_req - 1) := by
      have hlt_gt : pairs.card = ((Finset.univ : Finset (Fin N_req × Fin N_req)).filter
          (fun ij => ij.2 < ij.1)).card := by
        refine Finset.card_bij (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_
        · intro ⟨i, j⟩ hij; simpa [pairs] using hij
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2 h.1
        · intro ⟨i, j⟩ hij; exact ⟨(j, i), by simpa [pairs] using hij, rfl⟩
      have hdisj : Disjoint pairs
          ((Finset.univ : Finset (Fin N_req × Fin N_req)).filter (fun ij => ij.2 < ij.1)) := by
        rw [Finset.disjoint_left]
        intro ⟨i, j⟩ h1 h2
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact lt_asymm h1 h2
      have hne_eq : pairs ∪ ((Finset.univ : Finset (Fin N_req × Fin N_req)).filter (fun ij => ij.2 < ij.1)) =
          (Finset.univ : Finset (Fin N_req × Fin N_req)).filter (fun ij => ij.1 ≠ ij.2) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_union, pairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ne_iff_lt_or_gt.symm
      have hdiag : ((Finset.univ : Finset (Fin N_req × Fin N_req)).filter (fun ij => ij.1 = ij.2)).card = N_req := by
        have hEq : (Finset.univ : Finset (Fin N_req × Fin N_req)).filter (fun ij => ij.1 = ij.2) =
            Finset.univ.image (fun i : Fin N_req => (i, i)) := by
          ext ⟨i, j⟩; simp [eq_comm]
        rw [hEq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_fin]
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin N_req × Fin N_req))) (p := fun ij => ij.1 = ij.2)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at htot
      have hne_eq_not : (Finset.univ : Finset (Fin N_req × Fin N_req)).filter (fun ij => ij.1 ≠ ij.2) =
          (Finset.univ : Finset (Fin N_req × Fin N_req)).filter (fun ij => ¬ ij.1 = ij.2) := by
        ext ⟨i, j⟩; simp [ne_eq]
      have hne_card : ((Finset.univ : Finset (Fin N_req × Fin N_req)).filter (fun ij => ij.1 ≠ ij.2)).card =
          N_req * (N_req - 1) := by
        rw [hne_eq_not]
        have hmul : N_req * (N_req - 1) + N_req = N_req * N_req := by
          cases N_req with
          | zero => contradiction
          | succ k => simp [Nat.mul_succ, Nat.add_comm]
        omega
      have hu := Finset.card_union_of_disjoint hdisj
      rw [hne_eq, hne_card, ← hlt_gt] at hu
      omega
    have hbound_nat :
        (Finset.univ.filter (fun f : Fin N_req → Fin H => ¬ Function.Injective f)).card ≤
        pairs.card * H ^ (N_req - 1) := by
      calc _ ≤ (pairs.biUnion (fun ij =>
              Finset.univ.filter (fun f : Fin N_req → Fin H => f ij.1 = f ij.2))).card :=
            Finset.card_le_card hsub_noninj
        _ ≤ ∑ ij ∈ pairs,
              (Finset.univ.filter (fun f : Fin N_req → Fin H => f ij.1 = f ij.2)).card :=
            Finset.card_biUnion_le
        _ = ∑ _ ∈ pairs, H ^ (N_req - 1) := Finset.sum_congr rfl hpair_card
        _ = pairs.card * H ^ (N_req - 1) := by simp
    have hbound_r :
        ((Finset.univ.filter (fun f : Fin N_req → Fin H => ¬ Function.Injective f)).card : ℝ) ≤
        (pairs.card : ℝ) * (H : ℝ) ^ (N_req - 1) := by exact_mod_cast hbound_nat
    have hH_split : (H : ℝ) ^ N_req = (H : ℝ) * (H : ℝ) ^ (N_req - 1) := by
      have hsub1 : (N_req - 1) + 1 = N_req := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN0)
      conv_lhs => rw [← hsub1, pow_succ']
    have hpairs_r : (pairs.card : ℝ) = (N_req * (N_req - 1) : ℝ) / 2 := by
      have h : (2 : ℝ) * (pairs.card : ℝ) = (N_req : ℝ) * ((N_req - 1 : ℕ) : ℝ) := by
        exact_mod_cast hpairs_count
      have hcast : ((N_req - 1 : ℕ) : ℝ) = (N_req : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN0), Nat.cast_one]
      rw [hcast] at h
      linarith
    calc _ ≤ ((pairs.card : ℝ) * (H : ℝ) ^ (N_req - 1)) / (H : ℝ) ^ N_req :=
          div_le_div_of_nonneg_right hbound_r hH_pow_pos.le
      _ = (pairs.card : ℝ) / (H : ℝ) := by
          rw [hH_split, mul_div_mul_right _ _ (by positivity)]
      _ = (N_req * (N_req - 1) : ℝ) / (2 * (H : ℝ)) := by
          rw [hpairs_r, div_div]

end HaloDisproof
