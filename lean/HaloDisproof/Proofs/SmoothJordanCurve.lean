/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Piecewise `C¹` Closed Curve Gluing and Collar Measure Bound

Provides:
- `SmoothPiece`: an elementary globally-`C¹` non-vanishing-speed curve piece of positive length.
- `glueSmoothPieces`: glues a cyclic array of `SmoothPiece`s with matching endpoints and tangents
  and pairwise disjoint half-open images into a regular `2π`-periodic `C¹` injective curve `γ`.
- `exists_collar_of_c1_periodic`: for any `C¹` `2π`-periodic curve `γ` in an open set `Ω` avoiding
  `x₀`, constructs a collar radius `η₀ > 0` inside `Ω \ {x₀}` of area `< ε / 2`. -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset Filter Topology
open scoped ENNReal NNReal Classical

/-- An elementary curve segment defined on all of `ℝ` with continuous nonvanishing derivative
and positive active length `len > 0`. -/
structure SmoothPiece where
  len : ℝ
  hlen : 0 < len
  pos : ℝ → Euc 2
  vel : ℝ → Euc 2
  hderiv : ∀ s, HasDerivAt pos (vel s) s
  hvel_cont : Continuous vel
  hvel_ne : ∀ s, vel s ≠ 0

private def cumLen {M : ℕ} (pieces : Fin M → SmoothPiece) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, if hj : j < M then (pieces ⟨j, hj⟩).len else 0

private lemma cumLen_zero {M : ℕ} (pieces : Fin M → SmoothPiece) : cumLen pieces 0 = 0 := by
  simp [cumLen]

private lemma cumLen_succ {M : ℕ} (pieces : Fin M → SmoothPiece) {i : ℕ} (hi : i < M) :
    cumLen pieces (i + 1) = cumLen pieces i + (pieces ⟨i, hi⟩).len := by
  simp [cumLen, Finset.sum_range_succ, hi]

private lemma cumLen_strictMono {M : ℕ} (pieces : Fin M → SmoothPiece)
    {i j : ℕ} (hij : i < j) (hj : j ≤ M) :
    cumLen pieces i < cumLen pieces j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hjM : j < M := by omega
    rw [cumLen_succ pieces hjM]
    by_cases heq : i = j
    · subst heq; linarith [(pieces ⟨i, hjM⟩).hlen]
    · have := ih (by omega) (by omega)
      linarith [(pieces ⟨j, hjM⟩).hlen]

private lemma cumLen_mono {M : ℕ} (pieces : Fin M → SmoothPiece)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M) :
    cumLen pieces i ≤ cumLen pieces j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (cumLen_strictMono pieces hlt hj)

private lemma cumLen_total_pos {M : ℕ} (hM : 0 < M) (pieces : Fin M → SmoothPiece) :
    0 < cumLen pieces M := by
  simpa [cumLen_zero] using cumLen_strictMono pieces hM le_rfl

private lemma exists_unique_piece_idx {M : ℕ} (_hM : 0 < M) (pieces : Fin M → SmoothPiece)
    {s : ℝ} (hs0 : 0 ≤ s) (hsL : s < cumLen pieces M) :
    ∃! k : Fin M, cumLen pieces k.1 ≤ s ∧ s < cumLen pieces (k.1 + 1) := by
  have hex : ∀ m : ℕ, m ≤ M → s < cumLen pieces m →
      ∃ k : Fin M, k.1 < m ∧ cumLen pieces k.1 ≤ s ∧ s < cumLen pieces (k.1 + 1) := by
    intro m
    induction m with
    | zero => intro _ h; rw [cumLen_zero] at h; linarith
    | succ m ih =>
      intro hm hlt
      by_cases hle : cumLen pieces m ≤ s
      · exact ⟨⟨m, by omega⟩, Nat.lt_succ_self m, hle, hlt⟩
      · rcases ih (by omega) (lt_of_not_ge hle) with ⟨k, hkm, hk1, hk2⟩
        exact ⟨k, Nat.lt_succ_of_lt hkm, hk1, hk2⟩
  rcases hex M le_rfl hsL with ⟨k, _, hk1, hk2⟩
  refine ⟨k, ⟨hk1, hk2⟩, ?_⟩
  intro k' ⟨hk'1, hk'2⟩
  by_contra hne
  have hval : k'.1 ≠ k.1 := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have := cumLen_mono pieces (Nat.succ_le_of_lt hlt) (le_of_lt k.2)
    linarith
  · have := cumLen_mono pieces (Nat.succ_le_of_lt hgt) (le_of_lt k'.2)
    linarith

/-- Glue a cyclic array of `SmoothPiece`s into a single `2π`-periodic `C¹` regular injective curve. -/
theorem glueSmoothPieces
    {M : ℕ} (hM : 0 < M) (pieces : Fin M → SmoothPiece)
    (hmatch_pos : ∀ k : Fin M,
      (pieces k).pos (pieces k).len = (pieces ⟨(k.1 + 1) % M, Nat.mod_lt _ hM⟩).pos 0)
    (hmatch_vel : ∀ k : Fin M,
      (pieces k).vel (pieces k).len = (pieces ⟨(k.1 + 1) % M, Nat.mod_lt _ hM⟩).vel 0)
    (hinj_each : ∀ k : Fin M, Set.InjOn (pieces k).pos (Set.Ico 0 (pieces k).len))
    (hdisj : ∀ k₁ k₂ : Fin M, k₁ ≠ k₂ →
      Disjoint ((pieces k₁).pos '' Set.Ico 0 (pieces k₁).len)
               ((pieces k₂).pos '' Set.Ico 0 (pieces k₂).len)) :
    ∃ γ : ℝ → Euc 2,
      ContDiff ℝ 1 γ ∧
      (∀ t, γ (t + 2 * Real.pi) = γ t) ∧
      (∀ t, deriv γ t ≠ 0) ∧
      Function.Injective (fun t : Set.Ico (0 : ℝ) (2 * Real.pi) => γ t) ∧
      Set.range γ = ⋃ k : Fin M, (pieces k).pos '' Set.Ico 0 (pieces k).len := by
  let L : ℝ := cumLen pieces M
  have hL : 0 < L := cumLen_total_pos hM pieces
  let smod : ℝ → ℝ := fun s => s - L * (⌊s / L⌋ : ℝ)
  have hsmod_bounds : ∀ s, 0 ≤ smod s ∧ smod s < L := by
    intro s
    have h1 : (⌊s / L⌋ : ℝ) ≤ s / L := Int.floor_le _
    have h2 : s / L < (⌊s / L⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h1' : L * (⌊s / L⌋ : ℝ) ≤ s := by
      have := mul_le_mul_of_nonneg_left h1 hL.le; field_simp at this ⊢; linarith
    have h2' : s < L * ((⌊s / L⌋ : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left h2 hL; field_simp at this ⊢; linarith
    dsimp only [smod]; constructor <;> linarith
  have hsmod_add_L : ∀ s, smod (s + L) = smod s := by
    intro s
    dsimp only [smod]
    have hdiv : (s + L) / L = s / L + 1 := by field_simp
    rw [hdiv, Int.floor_add_one]
    push_cast; ring
  have hsmod_of_Ico : ∀ {s}, 0 ≤ s → s < L → smod s = s := by
    intro s hs0 hsL
    dsimp only [smod]
    have h0 : 0 ≤ s / L := div_nonneg hs0 hL.le
    have h1 : s / L < 1 := (div_lt_one hL).mpr hsL
    have hfl : ⌊s / L⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩
    simp [hfl]
  let idxOf : ℝ → Fin M := fun s =>
    Classical.choose (exists_unique_piece_idx hM pieces (hsmod_bounds s).1 (hsmod_bounds s).2).exists
  have hidx_spec : ∀ s, cumLen pieces (idxOf s).1 ≤ smod s ∧ smod s < cumLen pieces ((idxOf s).1 + 1) :=
    fun s => Classical.choose_spec
      (exists_unique_piece_idx hM pieces (hsmod_bounds s).1 (hsmod_bounds s).2).exists
  have hidx_eq : ∀ {s : ℝ} {k : Fin M},
      cumLen pieces k.1 ≤ smod s → smod s < cumLen pieces (k.1 + 1) → idxOf s = k := by
    intro s k hk1 hk2
    exact (exists_unique_piece_idx hM pieces (hsmod_bounds s).1 (hsmod_bounds s).2).unique
      (hidx_spec s) ⟨hk1, hk2⟩
  let basePos : ℝ → Euc 2 := fun s => (pieces (idxOf s)).pos (smod s - cumLen pieces (idxOf s).1)
  let baseVel : ℝ → Euc 2 := fun s => (pieces (idxOf s)).vel (smod s - cumLen pieces (idxOf s).1)
  have hbase_per : ∀ s, basePos (s + L) = basePos s := by
    intro s; dsimp only [basePos, idxOf]; simp only [hsmod_add_L]
  have hbase_eq_on : ∀ (k : Fin M) (u : ℝ),
      cumLen pieces k.1 ≤ smod u → smod u < cumLen pieces (k.1 + 1) →
      basePos u = (pieces k).pos (smod u - cumLen pieces k.1) ∧
      baseVel u = (pieces k).vel (smod u - cumLen pieces k.1) := by
    intro k u h1 h2
    have hi : idxOf u = k := hidx_eq h1 h2
    dsimp only [basePos, baseVel]; rw [hi]; exact ⟨rfl, rfl⟩
  -- Key local identity: for every `s`, `basePos`/`baseVel` match a single `SmoothPiece` on `[s, s + δ)`
  -- and another (matching at `s`) on `(s - δ, s]`.
  have hright : ∀ s : ℝ, ∃ δ > 0, ∀ u ∈ Set.Ico s (s + δ),
      basePos u = (pieces (idxOf s)).pos (smod s - cumLen pieces (idxOf s).1 + (u - s)) ∧
      baseVel u = (pieces (idxOf s)).vel (smod s - cumLen pieces (idxOf s).1 + (u - s)) := by
    intro s
    let k := idxOf s
    have hk := hidx_spec s
    let δ := cumLen pieces (k.1 + 1) - smod s
    have hδ : 0 < δ := sub_pos.mpr hk.2
    refine ⟨δ, hδ, fun u hu => ?_⟩
    have hu_mod : smod u = smod s + (u - s) := by
      have h1 : 0 ≤ smod s + (u - s) := by linarith [(hsmod_bounds s).1, hu.1]
      have h2 : smod s + (u - s) < L := by
        have hle : cumLen pieces (k.1 + 1) ≤ L := cumLen_mono pieces k.2 le_rfl
        linarith [hu.2]
      have hdiff : u - L * (⌊s / L⌋ : ℝ) = smod s + (u - s) := by dsimp only [smod]; ring
      have hfl : ⌊u / L⌋ = ⌊s / L⌋ := by
        rw [Int.floor_eq_iff]
        have hle1 : (⌊s / L⌋ : ℝ) ≤ u / L := by
          rw [le_div_iff₀ hL]; linarith
        have hlt2 : u / L < (⌊s / L⌋ : ℝ) + 1 := by
          rw [div_lt_iff₀ hL]; linarith
        exact ⟨hle1, hlt2⟩
      dsimp only [smod]; rw [hfl]; ring
    have hu1 : cumLen pieces k.1 ≤ smod u := by linarith [hk.1, hu.1]
    have hu2 : smod u < cumLen pieces (k.1 + 1) := by linarith [hu.2]
    rcases hbase_eq_on k u hu1 hu2 with ⟨hp, hv⟩
    rw [hp, hv, hu_mod]
    exact ⟨by congr 1; ring, by congr 1; ring⟩
  have hleft : ∀ s : ℝ, ∃ (kL : Fin M) (aL : ℝ) (δ : ℝ),
      0 < δ ∧
      (pieces kL).pos aL = basePos s ∧
      (pieces kL).vel aL = baseVel s ∧
      ∀ u ∈ Set.Ioc (s - δ) s,
        basePos u = (pieces kL).pos (aL + (u - s)) ∧
        baseVel u = (pieces kL).vel (aL + (u - s)) := by
    intro s
    let k := idxOf s
    have hk := hidx_spec s
    by_cases hstrict : cumLen pieces k.1 < smod s
    · let δ := smod s - cumLen pieces k.1
      refine ⟨k, smod s - cumLen pieces k.1, δ, sub_pos.mpr hstrict, rfl, rfl, fun u hu => ?_⟩
      have hu_mod : smod u = smod s + (u - s) := by
        have h1 : 0 ≤ smod s + (u - s) := by
          have h0 : 0 ≤ cumLen pieces k.1 := by
            simpa [cumLen_zero] using cumLen_mono pieces (Nat.zero_le k.1) (le_of_lt k.2)
          linarith [hu.1]
        have h2 : smod s + (u - s) < L := by linarith [(hsmod_bounds s).2, hu.2]
        have hfl : ⌊u / L⌋ = ⌊s / L⌋ := by
          rw [Int.floor_eq_iff]
          constructor
          · rw [le_div_iff₀ hL]; dsimp only [smod] at h1; linarith
          · rw [div_lt_iff₀ hL]; dsimp only [smod] at h2; linarith
        dsimp only [smod]; rw [hfl]; ring
      have hu1 : cumLen pieces k.1 ≤ smod u := by linarith [hu.1]
      have hu2 : smod u < cumLen pieces (k.1 + 1) := by linarith [hk.2, hu.2]
      rcases hbase_eq_on k u hu1 hu2 with ⟨hp, hv⟩
      rw [hp, hv, hu_mod]
      exact ⟨by congr 1; ring, by congr 1; ring⟩
    · -- Junction point: `smod s = cumLen pieces k.1`!
      have heq : smod s = cumLen pieces k.1 := le_antisymm (not_lt.mp hstrict) hk.1
      let kL : Fin M := ⟨(k.1 + M - 1) % M, Nat.mod_lt _ hM⟩
      have hkL_succ : (kL.1 + 1) % M = k.1 := by
        dsimp only [kL]
        by_cases hk0 : k.1 = 0
        · rw [hk0]; simp only [zero_add]
          have h1 : (M - 1) % M = M - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, Nat.sub_add_cancel hM, Nat.mod_self]
        · have h1 : (k.1 + M - 1) % M = k.1 - 1 := by
            have h2 : k.1 + M - 1 = (k.1 - 1) + M := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), Nat.mod_eq_of_lt k.2]
      have hfin_eq : (⟨(kL.1 + 1) % M, Nat.mod_lt _ hM⟩ : Fin M) = k := Fin.ext hkL_succ
      have hmp : (pieces kL).pos (pieces kL).len = basePos s := by
        have := hmatch_pos kL
        rw [hfin_eq] at this
        dsimp only [basePos]; rw [heq, sub_self]; exact this
      have hmv : (pieces kL).vel (pieces kL).len = baseVel s := by
        have := hmatch_vel kL
        rw [hfin_eq] at this
        dsimp only [baseVel]; rw [heq, sub_self]; exact this
      let δ := (pieces kL).len
      refine ⟨kL, (pieces kL).len, δ, (pieces kL).hlen, hmp, hmv, fun u hu => ?_⟩
      by_cases hus : u = s
      · subst hus; simp [hmp, hmv]
      · have hult : u < s := lt_of_le_of_ne hu.2 hus
        by_cases hk0 : k.1 = 0
        · -- Wraps around `0`: `smod s = 0`, so for `u ∈ (s - δ, s)`, `smod u = L + (u - s)`!
          have hs0 : smod s = 0 := by rw [heq, hk0, cumLen_zero]
          have hkL_val : kL.1 = M - 1 := by
            dsimp only [kL]; rw [hk0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
          have hcumL : cumLen pieces (kL.1 + 1) = L := by
            dsimp only [L]; rw [hkL_val, Nat.sub_add_cancel hM]
          have hlen_eq : L - cumLen pieces kL.1 = (pieces kL).len := by
            have := cumLen_succ pieces kL.2
            rw [hcumL] at this; linarith
          have hu_mod : smod u = L + (u - s) := by
            have h1 : 0 ≤ L + (u - s) := by
              have h0 : 0 ≤ cumLen pieces kL.1 := by
                simpa [cumLen_zero] using cumLen_mono pieces (Nat.zero_le kL.1) (le_of_lt kL.2)
              linarith [hu.1]
            have h2 : L + (u - s) < L := by linarith
            have hfl : ⌊u / L⌋ = ⌊s / L⌋ - 1 := by
              rw [Int.floor_eq_iff]
              have hs_eq : s = L * (⌊s / L⌋ : ℝ) := by dsimp only [smod] at hs0; linarith
              push_cast
              constructor
              · rw [le_div_iff₀ hL]; linarith
              · rw [div_lt_iff₀ hL]; linarith
            dsimp only [smod] at hs0 ⊢
            rw [hfl]; push_cast; linarith
          have hu1 : cumLen pieces kL.1 ≤ smod u := by linarith [hu.1, hlen_eq]
          have hu2 : smod u < cumLen pieces (kL.1 + 1) := by rw [hcumL]; linarith
          rcases hbase_eq_on kL u hu1 hu2 with ⟨hp, hv⟩
          rw [hp, hv, hu_mod]
          exact ⟨by congr 1; linarith, by congr 1; linarith⟩
        · -- Interior junction `k.1 > 0`: `kL.1 = k.1 - 1`, `cumLen (kL.1 + 1) = smod s`.
          have hkL_val : kL.1 = k.1 - 1 := by
            dsimp only [kL]
            have h2 : k.1 + M - 1 = (k.1 - 1) + M := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hcumL : cumLen pieces (kL.1 + 1) = smod s := by
            rw [heq, hkL_val, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
          have hlen_eq : smod s - cumLen pieces kL.1 = (pieces kL).len := by
            have := cumLen_succ pieces kL.2
            rw [hcumL] at this; linarith
          have hu_mod : smod u = smod s + (u - s) := by
            have h1 : 0 ≤ smod s + (u - s) := by
              have h0 : 0 ≤ cumLen pieces kL.1 := by
                simpa [cumLen_zero] using cumLen_mono pieces (Nat.zero_le kL.1) (le_of_lt kL.2)
              linarith [hu.1]
            have h2 : smod s + (u - s) < L := by linarith [(hsmod_bounds s).2]
            have hfl : ⌊u / L⌋ = ⌊s / L⌋ := by
              rw [Int.floor_eq_iff]
              constructor
              · rw [le_div_iff₀ hL]; dsimp only [smod] at h1; linarith
              · rw [div_lt_iff₀ hL]; dsimp only [smod] at h2; linarith
            dsimp only [smod]; rw [hfl]; ring
          have hu1 : cumLen pieces kL.1 ≤ smod u := by linarith [hu.1, hlen_eq]
          have hu2 : smod u < cumLen pieces (kL.1 + 1) := by rw [hcumL]; linarith
          rcases hbase_eq_on kL u hu1 hu2 with ⟨hp, hv⟩
          rw [hp, hv, hu_mod]
          exact ⟨by congr 1; linarith, by congr 1; linarith⟩
  -- Prove `HasDerivAt basePos (baseVel s) s` and `ContinuousAt baseVel s` at every `s : ℝ`!
  have hbase_deriv : ∀ s : ℝ, HasDerivAt basePos (baseVel s) s := by
    intro s
    rcases hright s with ⟨δR, hδR, hR⟩
    rcases hleft s with ⟨kL, aL, δL, hδL, hmp, hmv, hL_eq⟩
    let fR : ℝ → Euc 2 := fun u =>
      (pieces (idxOf s)).pos (smod s - cumLen pieces (idxOf s).1 + (u - s))
    let fL : ℝ → Euc 2 := fun u => (pieces kL).pos (aL + (u - s))
    have hfR_deriv : HasDerivAt fR (baseVel s) s := by
      have h1 : HasDerivAt (fun u : ℝ => smod s - cumLen pieces (idxOf s).1 + (u - s)) 1 s := by
        simpa using ((hasDerivAt_id s).sub_const s).const_add (smod s - cumLen pieces (idxOf s).1)
      have hg : HasDerivAt (pieces (idxOf s)).pos (baseVel s)
          (smod s - cumLen pieces (idxOf s).1 + (s - s)) := by
        simpa [baseVel] using (pieces (idxOf s)).hderiv (smod s - cumLen pieces (idxOf s).1)
      have h2 := hg.scomp s h1
      rw [one_smul] at h2
      exact h2
    have hfL_deriv : HasDerivAt fL (baseVel s) s := by
      have h1 : HasDerivAt (fun u : ℝ => aL + (u - s)) 1 s := by
        simpa using ((hasDerivAt_id s).sub_const s).const_add aL
      have hg : HasDerivAt (pieces kL).pos (baseVel s) (aL + (s - s)) := by
        simpa [hmv] using (pieces kL).hderiv aL
      have h2 := hg.scomp s h1
      rw [one_smul] at h2
      exact h2
    have hR_within : HasDerivWithinAt basePos (baseVel s) (Set.Ici s) s := by
      refine hfR_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [fR, basePos])
      rw [eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ico s (s + δR), Ico_mem_nhdsGE (by linarith), fun u hu => (hR u hu).1⟩
    have hL_within : HasDerivWithinAt basePos (baseVel s) (Set.Iic s) s := by
      refine hfL_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [fL, hmp])
      rw [eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ioc (s - δL) s, Ioc_mem_nhdsLE (by linarith), fun u hu => (hL_eq u hu).1⟩
    have hunion := hL_within.union hR_within
    rw [Set.Iic_union_Ici] at hunion
    exact hunion.hasDerivAt Filter.univ_mem
  have hbase_vel_cont : Continuous baseVel := by
    rw [continuous_iff_continuousAt]
    intro s
    rcases hright s with ⟨δR, hδR, hR⟩
    rcases hleft s with ⟨kL, aL, δL, hδL, _, hmv, hL_eq⟩
    let gR : ℝ → Euc 2 := fun u =>
      (pieces (idxOf s)).vel (smod s - cumLen pieces (idxOf s).1 + (u - s))
    let gL : ℝ → Euc 2 := fun u => (pieces kL).vel (aL + (u - s))
    have hgR_cont : ContinuousAt gR s :=
      ((pieces (idxOf s)).hvel_cont.comp (by fun_prop)).continuousAt
    have hgL_cont : ContinuousAt gL s :=
      ((pieces kL).hvel_cont.comp (by fun_prop)).continuousAt
    have hR_c : ContinuousWithinAt baseVel (Set.Ici s) s := by
      refine hgR_cont.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [gR, baseVel])
      rw [eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ico s (s + δR), Ico_mem_nhdsGE (by linarith), fun u hu => (hR u hu).2⟩
    have hL_c : ContinuousWithinAt baseVel (Set.Iic s) s := by
      refine hgL_cont.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [gL, hmv])
      rw [eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ioc (s - δL) s, Ioc_mem_nhdsLE (by linarith), fun u hu => (hL_eq u hu).2⟩
    have hunion := hL_c.union hR_c
    rw [Set.Iic_union_Ici] at hunion
    exact hunion.continuousAt Filter.univ_mem
  -- Rescale to period `2 * π`.
  let c : ℝ := L / (2 * Real.pi)
  have hc_pos : 0 < c := div_pos hL (by positivity)
  let γ : ℝ → Euc 2 := fun t => basePos (c * t)
  have hγ_deriv : ∀ t, HasDerivAt γ (c • baseVel (c * t)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => c * u) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact (hbase_deriv (c * t)).scomp t h1
  have hγ_c1 : ContDiff ℝ 1 γ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hγ_deriv t).differentiableAt, ?_⟩
    have hdeq : deriv γ = fun t => c • baseVel (c * t) := funext fun t => (hγ_deriv t).deriv
    rw [hdeq]
    exact Continuous.const_smul (hbase_vel_cont.comp (continuous_id.const_mul c)) c
  have hγ_per : ∀ t, γ (t + 2 * Real.pi) = γ t := by
    intro t
    dsimp only [γ]
    have hmul : c * (t + 2 * Real.pi) = c * t + L := by
      dsimp only [c]; field_simp [Real.pi_ne_zero]
    rw [hmul, hbase_per]
  have hγ_reg : ∀ t, deriv γ t ≠ 0 := by
    intro t
    rw [(hγ_deriv t).deriv]
    exact smul_ne_zero hc_pos.ne' ((pieces (idxOf (c * t))).hvel_ne _)
  have hγ_inj : Function.Injective (fun t : Set.Ico (0 : ℝ) (2 * Real.pi) => γ t) := by
    intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hEq
    have hs₁0 : 0 ≤ c * t₁ := mul_nonneg hc_pos.le ht₁.1
    have hs₁L : c * t₁ < L := by
      calc c * t₁ < c * (2 * Real.pi) := mul_lt_mul_of_pos_left ht₁.2 hc_pos
        _ = L := by dsimp only [c]; field_simp [Real.pi_ne_zero]
    have hs₂0 : 0 ≤ c * t₂ := mul_nonneg hc_pos.le ht₂.1
    have hs₂L : c * t₂ < L := by
      calc c * t₂ < c * (2 * Real.pi) := mul_lt_mul_of_pos_left ht₂.2 hc_pos
        _ = L := by dsimp only [c]; field_simp [Real.pi_ne_zero]
    have hm1 : smod (c * t₁) = c * t₁ := hsmod_of_Ico hs₁0 hs₁L
    have hm2 : smod (c * t₂) = c * t₂ := hsmod_of_Ico hs₂0 hs₂L
    set k₁ := idxOf (c * t₁)
    set k₂ := idxOf (c * t₂)
    have hk₁ := hidx_spec (c * t₁); rw [hm1] at hk₁
    have hk₂ := hidx_spec (c * t₂); rw [hm2] at hk₂
    have ha₁ : c * t₁ - cumLen pieces k₁.1 ∈ Set.Ico 0 (pieces k₁).len := by
      rw [cumLen_succ pieces k₁.2] at hk₁
      exact ⟨by linarith [hk₁.1], by linarith [hk₁.2]⟩
    have ha₂ : c * t₂ - cumLen pieces k₂.1 ∈ Set.Ico 0 (pieces k₂).len := by
      rw [cumLen_succ pieces k₂.2] at hk₂
      exact ⟨by linarith [hk₂.1], by linarith [hk₂.2]⟩
    have hEq' : (pieces k₁).pos (c * t₁ - cumLen pieces k₁.1) =
        (pieces k₂).pos (c * t₂ - cumLen pieces k₂.1) := by
      simpa [γ, basePos, k₁, k₂, hm1, hm2] using hEq
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      have hdis := hdisj k₁ k₂ hne
      exact Set.disjoint_left.mp hdis ⟨_, ha₁, rfl⟩ ⟨_, ha₂, hEq'.symm⟩
    rw [← hk_eq] at ha₂ hEq'
    have harg_eq := hinj_each k₁ ha₁ ha₂ hEq'
    have hct_eq : c * t₁ = c * t₂ := by linarith
    exact Subtype.ext (mul_left_cancel₀ hc_pos.ne' hct_eq)
  have hγ_range : Set.range γ = ⋃ k : Fin M, (pieces k).pos '' Set.Ico 0 (pieces k).len := by
    ext z
    simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨t, rfl⟩
      let k := idxOf (c * t)
      have hk := hidx_spec (c * t)
      rw [cumLen_succ pieces k.2] at hk
      refine ⟨k, smod (c * t) - cumLen pieces k.1, ⟨by linarith [hk.1], by linarith [hk.2]⟩, rfl⟩
    · rintro ⟨k, a, ⟨ha0, hal⟩, rfl⟩
      let s := cumLen pieces k.1 + a
      have hs0 : 0 ≤ s := by
        have h0 : 0 ≤ cumLen pieces k.1 := by
          simpa [cumLen_zero] using cumLen_mono pieces (Nat.zero_le k.1) (le_of_lt k.2)
        linarith
      have hsL : s < L := by
        have hle : cumLen pieces (k.1 + 1) ≤ L := cumLen_mono pieces k.2 le_rfl
        rw [cumLen_succ pieces k.2] at hle
        linarith
      refine ⟨s / c, ?_⟩
      have hcs : c * (s / c) = s := mul_div_cancel₀ s hc_pos.ne'
      have hsm : smod s = s := hsmod_of_Ico hs0 hsL
      have hk1 : cumLen pieces k.1 ≤ smod s := by rw [hsm]; linarith
      have hk2 : smod s < cumLen pieces (k.1 + 1) := by
        rw [hsm, cumLen_succ pieces k.2]; linarith
      have hpos_eq := (hbase_eq_on k s hk1 hk2).1
      dsimp only [γ]; rw [hcs, hpos_eq, hsm]
      congr 1; dsimp only [s]; ring
  exact ⟨γ, hγ_c1, hγ_per, hγ_reg, hγ_inj, hγ_range⟩

/-- Any `C¹` `2π`-periodic curve `γ` in an open set `Ω` avoiding `x₀` admits a collar `η₀ > 0`
contained in `Ω \ {x₀}` whose Lebesgue measure is strictly less than `ε / 2`. -/
theorem exists_collar_of_c1_periodic
    (Ω : Set (Euc 2)) (x₀ : Euc 2) (γ : ℝ → Euc 2) (ε : ℝ)
    (hΩ_open : IsOpen Ω) (hε : 0 < ε)
    (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ_per : ∀ t, γ (t + 2 * Real.pi) = γ t)
    (hγ_sub : Set.range γ ⊆ Ω)
    (hx₀_not : x₀ ∉ Set.range γ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧
      (∀ z, (∃ t, dist z (γ t) ≤ η₀) → z ∈ Ω ∧ z ≠ x₀) ∧
      volume {z | ∃ t, dist z (γ t) ≤ η₀} < ENNReal.ofReal (ε / 2) := by
  have hγ_cont : Continuous γ := hγ_c1.continuous
  have hγ_diff : Differentiable ℝ γ := (contDiff_one_iff_deriv.mp hγ_c1).1
  have hdγ_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ_c1).2
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Periodicity reduces `Set.range γ` to `γ '' [0, 2π]`.
  have hrange_eq : Set.range γ = γ '' Set.Icc 0 (2 * Real.pi) := by
    apply Set.Subset.antisymm _ (Set.image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    let k : ℤ := ⌊t / (2 * Real.pi)⌋
    let t' : ℝ := t - (2 * Real.pi) * (k : ℝ)
    have hperZ : ∀ n : ℤ, ∀ u : ℝ, γ (u + (2 * Real.pi) * (n : ℝ)) = γ u := by
      intro n
      induction n using Int.induction_on with
      | zero => intro u; simp
      | succ n ih =>
        intro u
        have : u + 2 * Real.pi * (((n : ℤ) + 1 : ℤ) : ℝ) = (u + 2 * Real.pi * ((n : ℤ) : ℝ)) + 2 * Real.pi := by
          push_cast; ring
        rw [this, hγ_per, ih]
      | pred n ih =>
        intro u
        have h1 : u + 2 * Real.pi * ((-n - 1 : ℤ) : ℝ) + 2 * Real.pi = u + 2 * Real.pi * ((-n : ℤ) : ℝ) := by
          push_cast; ring
        rw [← hγ_per (u + 2 * Real.pi * ((-n - 1 : ℤ) : ℝ)), h1, ih]
    have ht'0 : 0 ≤ t' := by
      have h1 : (k : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
      have := mul_le_mul_of_nonneg_left h1 h2pi_pos.le
      rw [mul_div_cancel₀ _ h2pi_pos.ne'] at this
      dsimp only [t']; linarith
    have ht'1 : t' ≤ 2 * Real.pi := by
      have h2 : t / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have := mul_lt_mul_of_pos_left h2 h2pi_pos
      rw [mul_div_cancel₀ _ h2pi_pos.ne'] at this
      dsimp only [t']; linarith
    refine ⟨t', ⟨ht'0, ht'1⟩, ?_⟩
    have : t = t' + 2 * Real.pi * (k : ℝ) := by dsimp only [t']; ring
    rw [this, hperZ]
  -- Step 1: Compactness gives `η₁ > 0` keeping the `η₁`-collar inside `Ω \ {x₀}`.
  have hU_open : IsOpen (Ω \ {x₀}) := hΩ_open.sdiff isClosed_singleton
  have hK_comp : IsCompact (Set.range γ) := by
    rw [hrange_eq]; exact isCompact_Icc.image hγ_cont
  have hK_sub : Set.range γ ⊆ Ω \ {x₀} := fun z hz =>
    ⟨hγ_sub hz, fun hEq => hx₀_not (hEq ▸ hz)⟩
  have hex_η1 : ∃ η₁ > 0, ∀ z, (∃ t, dist z (γ t) ≤ η₁) → z ∈ Ω ∧ z ≠ x₀ := by
    let rad : Euc 2 → ℝ := fun z =>
      if hz : z ∈ Ω \ {x₀} then Classical.choose (Metric.isOpen_iff.mp hU_open z hz) / 2 else 1
    have hrad_pos : ∀ z, 0 < rad z := by
      intro z; dsimp only [rad]; split_ifs with hz
      · exact half_pos (Classical.choose_spec (Metric.isOpen_iff.mp hU_open z hz)).1
      · exact zero_lt_one
    have hcov : Set.range γ ⊆ ⋃ z ∈ Set.range γ, Metric.ball z (rad z) := fun z hz =>
      Set.mem_biUnion hz (Metric.mem_ball_self (hrad_pos z))
    rcases hK_comp.elim_finite_subcover_image (fun _ _ => Metric.isOpen_ball) hcov with
      ⟨F, hFK, hF_fin, hF_cov⟩
    have hF_ne : hF_fin.toFinset.Nonempty := by
      rw [Set.Finite.toFinset_nonempty]
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : γ 0 ∈ Set.range γ := ⟨0, rfl⟩
      have := hF_cov h0; rw [hempty] at this; simp at this
    let η₁ := (hF_fin.toFinset.inf' hF_ne rad) / 2
    have hη₁_pos : 0 < η₁ := half_pos ((Finset.lt_inf'_iff _).mpr fun z _ => hrad_pos z)
    refine ⟨η₁, hη₁_pos, fun z ⟨t, hzt⟩ => ?_⟩
    have hgtF := hF_cov ⟨t, rfl⟩
    simp only [Set.mem_iUnion] at hgtF
    rcases hgtF with ⟨c, hcF, htc⟩
    have hcU : c ∈ Ω \ {x₀} := hK_sub (hFK hcF)
    have hc_spec := Classical.choose_spec (Metric.isOpen_iff.mp hU_open c hcU)
    have hη₁_lt : η₁ < rad c := by
      have h1 : hF_fin.toFinset.inf' hF_ne rad ≤ rad c :=
        Finset.inf'_le rad (hF_fin.mem_toFinset.mpr hcF)
      have h2 := hrad_pos c
      dsimp only [η₁]; linarith
    have hrad_eq : rad c = Classical.choose (Metric.isOpen_iff.mp hU_open c hcU) / 2 := by
      dsimp only [rad]; rw [dite_eq_left hcU]
    have hdist : dist z c < Classical.choose (Metric.isOpen_iff.mp hU_open c hcU) := by
      calc dist z c ≤ dist z (γ t) + dist (γ t) c := dist_triangle _ _ _
        _ ≤ η₁ + rad c :=
            add_le_add hzt (le_of_lt (Metric.mem_ball.mp htc))
        _ < Classical.choose (Metric.isOpen_iff.mp hU_open c hcU) := by linarith
    have hzU := hc_spec.2 (Metric.mem_ball.mpr hdist)
    exact ⟨hzU.1, hzU.2⟩
  rcases hex_η1 with ⟨η₁, hη₁_pos, hη₁_sub⟩
  -- Step 2: Lipschitz constant `M ≥ 1` on `[0, 2π]` via `isCompact_Icc` + mean value theorem.
  have hcomp_deriv : IsCompact ((fun t => ‖deriv γ t‖) '' Set.Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.image hdγ_cont.norm
  rcases hcomp_deriv.bddAbove with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hlip : ∀ s ∈ Set.Icc 0 (2 * Real.pi), ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      dist (γ s) (γ t) ≤ M * |s - t| := by
    intro s hs t ht
    rw [dist_eq_norm]
    have hbound : ∀ u ∈ Set.Icc 0 (2 * Real.pi), ‖deriv γ u‖ ≤ M := fun u hu =>
      le_trans (hM₀ ⟨u, hu, rfl⟩) (le_max_left _ _)
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u _ => hγ_diff u) hbound (convex_Icc 0 (2 * Real.pi)) ht hs
    simpa [Real.norm_eq_abs] using hmv
  -- Step 3: Pick `η₀` small and cover the collar by `N` closed `ℓ_∞`-balls of radius `2 * η₀`.
  let η₀ : ℝ := min (min η₁ 1) (ε / (100 * (Real.pi + 1) * M))
  have hη₀_pos : 0 < η₀ := by positivity
  have hη₀_le1 : η₀ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη₀_le_η1 : η₀ ≤ η₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη₀_le_eps : η₀ ≤ ε / (100 * (Real.pi + 1) * M) := min_le_right _ _
  let N : ℕ := Nat.ceil (2 * Real.pi * M / η₀) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_ge : 2 * Real.pi * M / η₀ ≤ (N : ℝ) := by
    have := Nat.le_ceil (2 * Real.pi * M / η₀)
    dsimp only [N]; push_cast; linarith
  have hN_le : (N : ℝ) ≤ 2 * Real.pi * M / η₀ + 2 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.pi * M / η₀)
    dsimp only [N]; push_cast; linarith
  let tgrid : Fin N → ℝ := fun j => (2 * Real.pi) * (j.1 : ℝ) / (N : ℝ)
  have hcov_balls : {z | ∃ t, dist z (γ t) ≤ η₀} ⊆
      ⋃ j : Fin N, Metric.closedBall (γ (tgrid j)) (2 * η₀) := by
    intro z ⟨t, hzt⟩
    have hmem_range : γ t ∈ γ '' Set.Icc 0 (2 * Real.pi) := by
      rw [← hrange_eq]; exact ⟨t, rfl⟩
    rcases hmem_range with ⟨s, hs, hgs⟩
    rw [← hgs] at hzt
    let idxNat : ℕ := min (N - 1) (Nat.floor (s * (N : ℝ) / (2 * Real.pi)))
    have hidx_lt : idxNat < N := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hN_pos one_pos)
    let j : Fin N := ⟨idxNat, hidx_lt⟩
    refine Set.mem_iUnion.mpr ⟨j, Metric.mem_closedBall.mpr ?_⟩
    have htj_mem : tgrid j ∈ Set.Icc 0 (2 * Real.pi) := by
      dsimp only [tgrid]
      constructor
      · positivity
      · have hle : (j.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt j.2
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < N)]
        nlinarith [Real.pi_pos]
    have hstep : |s - tgrid j| ≤ 2 * Real.pi / (N : ℝ) := by
      have hN_r : (0 : ℝ) < (N : ℝ) := by positivity
      have hq_nn : 0 ≤ s * (N : ℝ) / (2 * Real.pi) := by positivity [hs.1]
      have hq_le : s * (N : ℝ) / (2 * Real.pi) ≤ (N : ℝ) := by
        rw [div_le_iff₀ h2pi_pos]; nlinarith [hs.2]
      by_cases htop : Nat.floor (s * (N : ℝ) / (2 * Real.pi)) ≤ N - 1
      · have hj_eq : j.1 = Nat.floor (s * (N : ℝ) / (2 * Real.pi)) := Nat.min_eq_right htop
        have hfl1 : (j.1 : ℝ) ≤ s * (N : ℝ) / (2 * Real.pi) := by
          rw [hj_eq]; exact Nat.floor_le hq_nn
        have hfl2 : s * (N : ℝ) / (2 * Real.pi) < (j.1 : ℝ) + 1 := by
          rw [hj_eq]; exact Nat.lt_floor_add_one _
        dsimp only [tgrid]
        rw [abs_le]
        have h1 : 2 * Real.pi * (j.1 : ℝ) / (N : ℝ) ≤ s := by
          rw [div_le_iff₀ hN_r]
          have := (le_div_iff₀ h2pi_pos).mp hfl1; linarith
        have h2 : s < 2 * Real.pi * ((j.1 : ℝ) + 1) / (N : ℝ) := by
          rw [lt_div_iff₀ hN_r]
          have := (div_lt_iff₀ h2pi_pos).mp hfl2; linarith
        have h3 : 2 * Real.pi * ((j.1 : ℝ) + 1) / (N : ℝ) - 2 * Real.pi * (j.1 : ℝ) / (N : ℝ) =
            2 * Real.pi / (N : ℝ) := by ring
        constructor <;> linarith
      · have hj_eq : j.1 = N - 1 := Nat.min_eq_left (by omega)
        have hfl_ge : (N : ℝ) - 1 ≤ s * (N : ℝ) / (2 * Real.pi) := by
          have hgeN : N ≤ Nat.floor (s * (N : ℝ) / (2 * Real.pi)) := by omega
          have hgeN_r : (N : ℝ) ≤ (Nat.floor (s * (N : ℝ) / (2 * Real.pi)) : ℝ) := by exact_mod_cast hgeN
          have := le_trans hgeN_r (Nat.floor_le hq_nn)
          linarith
        dsimp only [tgrid]
        have hcast : (j.1 : ℝ) = (N : ℝ) - 1 := by
          rw [hj_eq, Nat.cast_sub hN_pos]; simp
        rw [hcast, abs_le]
        have h1 : 2 * Real.pi * ((N : ℝ) - 1) / (N : ℝ) ≤ s := by
          rw [div_le_iff₀ hN_r]
          have := (le_div_iff₀ h2pi_pos).mp hfl_ge; linarith
        have h2 : 2 * Real.pi - 2 * Real.pi * ((N : ℝ) - 1) / (N : ℝ) = 2 * Real.pi / (N : ℝ) := by
          field_simp [hN_r.ne']; ring
        constructor <;> linarith [hs.2]
    have hdist_g : dist (γ s) (γ (tgrid j)) ≤ η₀ := by
      calc dist (γ s) (γ (tgrid j)) ≤ M * |s - tgrid j| := hlip s hs (tgrid j) htj_mem
        _ ≤ M * (2 * Real.pi / (N : ℝ)) := mul_le_mul_of_nonneg_left hstep hM_pos.le
        _ = (2 * Real.pi * M) / (N : ℝ) := by ring
        _ ≤ η₀ := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < N)]
            have := (div_le_iff₀ hη₀_pos).mp hN_ge
            linarith
    calc dist z (γ (tgrid j)) ≤ dist z (γ s) + dist (γ s) (γ (tgrid j)) := dist_triangle _ _ _
      _ ≤ η₀ + η₀ := add_le_add hzt hdist_g
      _ = 2 * η₀ := by ring
  -- Compute the volume of each closed `ℓ_∞`-ball of radius `2 * η₀` in `Euc 2`.
  have hball_vol : ∀ c : Euc 2, volume (Metric.closedBall c (2 * η₀)) = ENNReal.ofReal (16 * η₀ ^ 2) := by
    intro c
    have heq : Metric.closedBall c (2 * η₀) =
        Set.pi Set.univ (fun i : Fin 2 => Set.Icc (c i - 2 * η₀) (c i + 2 * η₀)) := by
      ext y
      rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
      simp only [Set.mem_univ_pi, Set.mem_Icc, Real.dist_eq, abs_le]
      constructor <;> intro h i <;> have := h i <;> constructor <;> linarith
    rw [heq]
    change (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))) _ = _
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp only [Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  refine ⟨η₀, hη₀_pos, fun z ⟨t, hzt⟩ => hη₁_sub z ⟨t, le_trans hzt hη₀_le_η1⟩, ?_⟩
  calc volume {z | ∃ t, dist z (γ t) ≤ η₀}
      ≤ volume (⋃ j : Fin N, Metric.closedBall (γ (tgrid j)) (2 * η₀)) := measure_mono hcov_balls
    _ ≤ ∑ j : Fin N, volume (Metric.closedBall (γ (tgrid j)) (2 * η₀)) := measure_iUnion_fintype_le _ _
    _ = (N : ℝ≥0∞) * ENNReal.ofReal (16 * η₀ ^ 2) := by
        simp [hball_vol]
    _ = ENNReal.ofReal ((N : ℝ) * (16 * η₀ ^ 2)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    _ < ENNReal.ofReal (ε / 2) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mpr
        have h1 : (N : ℝ) * (16 * η₀ ^ 2) ≤ (2 * Real.pi * M / η₀ + 2) * (16 * η₀ ^ 2) :=
          mul_le_mul_of_nonneg_right hN_le (by positivity)
        have h2 : (2 * Real.pi * M / η₀ + 2) * (16 * η₀ ^ 2) =
            32 * Real.pi * M * η₀ + 32 * η₀ ^ 2 := by
          field_simp [hη₀_pos.ne']; ring
        have h3 : 32 * η₀ ^ 2 ≤ 32 * M * η₀ := by nlinarith
        have h4 : 32 * Real.pi * M * η₀ + 32 * M * η₀ = 32 * (Real.pi + 1) * M * η₀ := by ring
        have hpi_pos : (0 : ℝ) < Real.pi + 1 := by linarith [Real.pi_pos]
        have h5 : 32 * (Real.pi + 1) * M * η₀ ≤
            32 * (Real.pi + 1) * M * (ε / (100 * (Real.pi + 1) * M)) := by
          have hnn : 0 ≤ 32 * (Real.pi + 1) * M := by positivity
          exact mul_le_mul_of_nonneg_left hη₀_le_eps hnn
        have h6 : 32 * (Real.pi + 1) * M * (ε / (100 * (Real.pi + 1) * M)) = (32 / 100) * ε := by
          field_simp [hpi_pos.ne', hM_pos.ne']
        linarith

end HaloDisproof
