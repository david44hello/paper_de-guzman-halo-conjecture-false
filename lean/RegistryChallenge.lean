/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import HaloDisproof.Defs.Construction
public import HaloDisproof.Defs.Analysis

/-! # Comparison Challenge for *De Guzmán's (1975) Halo Conjecture Is False*

Statement-only Comparator challenge containing five headline declarations:
- `HaloDisproof.prop_1_2_bf_blowup` (unconditional Busemann--Feller blowup of the two-interval family),
- `HaloDisproof.lem_3_3_perm_conc` (unconditional permutation concentration),
- `HaloDisproof.thm_3_2_product_estimate` (unconditional simultaneous Union `(U)` and Product `(P)` estimates),
- `HaloDisproof.thm_1_1_main_d1` (Main Theorem on the line `d = 1`, given Hardy--Littlewood cube bounds),
- `HaloDisproof.thm_1_1_main_d2` (Main Theorem in the plane `d = 2`, given Hardy--Littlewood cube bounds,
  Jordan curve homotopy input, and smooth planar approximation). -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset Filter Topology
open scoped ENNReal NNReal Classical

theorem prop_1_2_bf_blowup
    (A : ℕ → ℝ) (hA_pos : ∀ j, 0 < A j) (hA_top : Tendsto A atTop atTop) :
    halo 1 (hagelsteinBasis A) 2 = ⊤ := by
  sorry

theorem lem_3_3_perm_conc
    {M : ℕ} (N : Fin M → ℕ) (b : Fin M → ℝ) (hb : ∀ j, 0 ≤ b j)
    (Z : ((j : Fin M) → Equiv.Perm (Fin (N j))) → ℝ)
    (hdiff : ∀ (π : (j : Fin M) → Equiv.Perm (Fin (N j))) (j : Fin M) (x y : Fin (N j)),
      |Z (Function.update π j (π j * Equiv.swap x y)) - Z π| ≤ b j)
    (u : ℝ) (hu : 0 < u)
    (hSigma : 0 < ∑ j : Fin M, (N j : ℝ) * (b j) ^ 2) :
    finProb (fun π => u ≤ |Z π - finExpect Z|) ≤
      2 * Real.exp (-2 * u ^ 2 / ∑ j : Fin M, (N j : ℝ) * (b j) ^ 2) := by
  sorry

theorem thm_3_2_product_estimate
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p) :
    ∃ seq : (m : ℕ) → 1 ≤ m → StageRealization d p m,
      SatisfiesU d p seq ∧
      SatisfiesP d p seq ∧
      (∀ m₁ m₂ (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂), m₁ < m₂ →
        meshRho p m₂ (seq m₂ h₂).P0 1 ≤ meshRho p m₁ (seq m₁ h₁).P0 m₁) := by
  sorry

theorem thm_1_1_main_d1
    (HL : HardyLittlewoodCubeBounds 1)
    (p : ℝ) (hp : 1 < p) :
    ∃ G : ℕ → Set (Euc 1),
      (∀ m, 1 ≤ m → G m ⊆ unitCube 1 ∧ IsOpen (G m) ∧ Bornology.IsBounded (G m) ∧
        (G m).Nonempty ∧ IsDisconnectedFiniteUnionOpenIntervals (G m)) ∧
      let B := homothecyBasis 1 G
      IsDensityBasis 1 B ∧
      (∃ c_p C_p : ℝ, 0 < c_p ∧ c_p ≤ C_p ∧
        ∀ u : ℝ, 1 ≤ u →
          ENNReal.ofReal (c_p * u ^ p) ≤ halo 1 B u ∧
          halo 1 B u ≤ ENNReal.ofReal (C_p * u ^ p)) ∧
      (∀ h : ℝ → ℝ, IsValidProfile h →
        (lorentzL p h < ⊤ →
          ∀ f : Euc 1 → ℝ, Measurable f → (∀ x, x ∉ unitCube 1 → f x = 0) →
            HasDistOnQ 1 f h → Differentiates 1 B f) ∧
        (lorentzL p h = ⊤ →
          ∃ f : Euc 1 → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
            (∀ x, x ∉ unitCube 1 → f x = 0) ∧
            HasDistOnQ 1 f h ∧ LimsupAvgInfOn 1 B f (unitCube 1))) ∧
      (∃ (f : Euc 1 → ℝ) (h : ℝ → ℝ),
        Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, x ∉ unitCube 1 → f x = 0) ∧
        IsValidProfile h ∧ HasDistOnQ 1 f h ∧
        (∫⁻ x, ENNReal.ofReal (|f x| ^ p) < ⊤) ∧
        (∀ r : ℝ, 1 < r →
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((t ^ (1 / p) * h t) ^ r / t) < ⊤) ∧
        (∃ M : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ^ (1 / p) * h t ≤ M) ∧
        (∫⁻ x, halo 1 B |f x| < ⊤) ∧
        LimsupAvgInfOn 1 B f (unitCube 1) ∧
        HasRestrictedWeakType 1 B p ∧
        ¬ HasWeakType 1 B p) := by
  sorry

theorem thm_1_1_main_d2
    (HL : HardyLittlewoodCubeBounds 2)
    (JC : JordanCurveHomotopyInput)
    (hSmooth : SmoothJordanApproxProp)
    (p : ℝ) (hp : 1 < p) :
    ∃ G : ℕ → Set (Euc 2),
      (∀ m, 1 ≤ m → G m ⊆ unitCube 2 ∧ IsAnalyticJordanDomain (G m) ∧ (G m).Nonempty) ∧
      let B := homothecyBasis 2 G
      IsDensityBasis 2 B ∧
      (∃ c_p C_p : ℝ, 0 < c_p ∧ c_p ≤ C_p ∧
        ∀ u : ℝ, 1 ≤ u →
          ENNReal.ofReal (c_p * u ^ p) ≤ halo 2 B u ∧
          halo 2 B u ≤ ENNReal.ofReal (C_p * u ^ p)) ∧
      (∀ h : ℝ → ℝ, IsValidProfile h →
        (lorentzL p h < ⊤ →
          ∀ f : Euc 2 → ℝ, Measurable f → (∀ x, x ∉ unitCube 2 → f x = 0) →
            HasDistOnQ 2 f h → Differentiates 2 B f) ∧
        (lorentzL p h = ⊤ →
          ∃ f : Euc 2 → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
            (∀ x, x ∉ unitCube 2 → f x = 0) ∧
            HasDistOnQ 2 f h ∧ LimsupAvgInfOn 2 B f (unitCube 2))) ∧
      (∃ (f : Euc 2 → ℝ) (h : ℝ → ℝ),
        Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, x ∉ unitCube 2 → f x = 0) ∧
        IsValidProfile h ∧ HasDistOnQ 2 f h ∧
        (∫⁻ x, ENNReal.ofReal (|f x| ^ p) < ⊤) ∧
        (∀ r : ℝ, 1 < r →
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((t ^ (1 / p) * h t) ^ r / t) < ⊤) ∧
        (∃ M : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ^ (1 / p) * h t ≤ M) ∧
        (∫⁻ x, halo 2 B |f x| < ⊤) ∧
        LimsupAvgInfOn 2 B f (unitCube 2) ∧
        HasRestrictedWeakType 2 B p ∧
        ¬ HasWeakType 2 B p) := by
  sorry

end HaloDisproof
