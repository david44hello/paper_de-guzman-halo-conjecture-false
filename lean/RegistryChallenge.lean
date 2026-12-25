/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Comparison Challenge for *De Guzmán's (1975) Halo Conjecture Is False*

Self-contained Mathlib-only Comparator challenge containing all compared definitions verbatim
from `HaloDisproof/Defs/Core.lean` and the two Main Theorem declarations:
- `HaloDisproof.thm_1_1_main_d1` (Main Theorem 1.1 on the line `d = 1`, given Hardy--Littlewood cube bounds),
- `HaloDisproof.thm_1_1_main_d2` (Main Theorem 1.1 in the plane `d = 2`, given Hardy--Littlewood cube bounds
  and the classical Jordan curve / straight-line homotopy theorem). -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

/-- `d`-dimensional Euclidean space with product Lebesgue measure and `ℓ_∞` metric. -/
abbrev Euc (d : ℕ) : Type := Fin d → ℝ

/-- The open unit cube `Q = (0,1)^d ⊂ ℝ^d`. -/
def unitCube (d : ℕ) : Set (Euc d) :=
  Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) 1)

/-- The Hölder conjugate exponent `q = p / (p - 1)`. -/
def conjExp (p : ℝ) : ℝ := p / (p - 1)

/-- The moment exponent `n = ⌊max(q, 2)⌋ + 1 > max(q, 2)`. -/
def momentExp (p : ℝ) : ℕ := Nat.floor (max (conjExp p) 2) + 1

/-- A homothety `T(x) = b + L • x` on `ℝ^d` with translation `b ∈ ℝ^d` and positive scale `L > 0`. -/
structure Homothety (d : ℕ) where
  b : Euc d
  L : ℝ
  hL : 0 < L

/-- Forward action `T(x) = b + L x`. -/
def Homothety.apply {d : ℕ} (T : Homothety d) (x : Euc d) : Euc d :=
  fun i => T.b i + T.L * x i

/-- The Busemann--Feller family of all homothecy copies of prototypes `G m` (`m ≥ 1`). -/
def homothecyBasis (d : ℕ) (G : ℕ → Set (Euc d)) : Set (Set (Euc d)) :=
  {R | ∃ (m : ℕ) (T : Homothety d), 1 ≤ m ∧ R = T.apply '' G m}

/-- A homothecy-invariant Busemann--Feller family of bounded nonempty open sets covering every
point with arbitrarily small members. -/
def IsHomothecyInvariantBFBasis (d : ℕ) (B : Set (Set (Euc d))) : Prop :=
  (∀ R ∈ B, IsOpen R ∧ Bornology.IsBounded R ∧ R.Nonempty) ∧
  (∀ R ∈ B, ∀ T : Homothety d, T.apply '' R ∈ B) ∧
  (∀ z : Euc d, ∀ δ > 0, ∃ R ∈ B, z ∈ R ∧ Metric.diam R < δ)

/-- Integral average `avg_R f = (1 / |R|) ∫_R f dx` (real-valued). -/
def setAvg (d : ℕ) (R : Set (Euc d)) (f : Euc d → ℝ) : ℝ :=
  (volume R).toReal⁻¹ * ∫ x in R, f x

/-- Nonnegative `ℝ≥0∞`-valued integral average `(∫⁻_R f) / |R|`. -/
def lavg (d : ℕ) (R : Set (Euc d)) (f : Euc d → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x in R, f x) / volume R

/-- The uncentered geometric maximal operator `M_B f(z) = sup_{z ∈ R ∈ B} avg_R |f|`. -/
def maxOp (d : ℕ) (B : Set (Set (Euc d))) (f : Euc d → ℝ) (z : Euc d) : ℝ≥0∞ :=
  ⨆ R ∈ B, ⨆ (_ : z ∈ R), lavg d R (fun x => ENNReal.ofReal |f x|)

/-- `B` differentiates `f` almost everywhere if `avg_R f → f(z)` as `z ∈ R ∈ B, diam(R) → 0`. -/
def Differentiates (d : ℕ) (B : Set (Set (Euc d))) (f : Euc d → ℝ) : Prop :=
  ∀ᵐ z ∂(volume : Measure (Euc d)),
    ∀ ε > 0, ∃ δ > 0, ∀ R ∈ B, z ∈ R → Metric.diam R < δ → |setAvg d R f - f z| < ε

/-- A homothecy-invariant Busemann--Feller density basis differentiates every measurable indicator. -/
def IsDensityBasis (d : ℕ) (B : Set (Set (Euc d))) : Prop :=
  IsHomothecyInvariantBFBasis d B ∧
  ∀ E : Set (Euc d), MeasurableSet E → Differentiates d B (E.indicator (fun _ => (1 : ℝ)))

/-- Infinite upper limit of shrinking `B`-averages almost everywhere on `S`. -/
def LimsupAvgInfOn (d : ℕ) (B : Set (Set (Euc d))) (f : Euc d → ℝ) (S : Set (Euc d)) : Prop :=
  ∀ᵐ z ∂((volume : Measure (Euc d)).restrict S),
    ∀ M : ℝ, ∀ δ > 0, ∃ R ∈ B, z ∈ R ∧ Metric.diam R < δ ∧ M < setAvg d R f

/-- The indicator halo function `φ_B(u)`. -/
def halo (d : ℕ) (B : Set (Set (Euc d))) (u : ℝ) : ℝ≥0∞ :=
  if 1 < u then
    ⨆ (E : Set (Euc d)) (_ : MeasurableSet E) (_ : 0 < volume E) (_ : volume E < ⊤),
      volume {z | ENNReal.ofReal (1 / u) < maxOp d B (E.indicator (fun _ => (1 : ℝ))) z} / volume E
  else
    ENNReal.ofReal u

/-- Restricted weak type `(p,p)` for `M_B`. -/
def HasRestrictedWeakType (d : ℕ) (B : Set (Set (Euc d))) (p : ℝ) : Prop :=
  ∃ C > 0, ∀ E : Set (Euc d), MeasurableSet E → 0 < volume E → volume E < ⊤ →
    ∀ α : ℝ, 0 < α → α < 1 →
      volume {z | ENNReal.ofReal α < maxOp d B (E.indicator (fun _ => (1 : ℝ))) z} ≤
        ENNReal.ofReal (C * α ^ (-p)) * volume E

/-- Full weak type `(p,p)` for `M_B`. -/
def HasWeakType (d : ℕ) (B : Set (Set (Euc d))) (p : ℝ) : Prop :=
  ∃ C > 0, ∀ f : Euc d → ℝ, Measurable f →
    ∀ α : ℝ, 0 < α →
      volume {z | ENNReal.ofReal α < maxOp d B f z} ≤
        ENNReal.ofReal (C * α ^ (-p)) * ∫⁻ x, ENNReal.ofReal (|f x| ^ p)

/-- `|f|` on `Q` has the same distribution as `h` on `(0,1)`. -/
def HasDistOnQ (d : ℕ) (f : Euc d → ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    volume {z ∈ unitCube d | t < |f z|} = volume {s ∈ Set.Ioo (0 : ℝ) 1 | t < h s}

/-- The Lorentz `L^{p,1}` functional `ℒ(h) = ∫_0^1 h(t) t^{-1/q} dt`. -/
def lorentzL (p : ℝ) (h : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h t * t ^ (-(1 / conjExp p)))

/-- `h` is a nonnegative nonincreasing integrable function on `(0,1)`. -/
def IsValidProfile (h : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ h t) ∧
  AntitoneOn h (Set.Ioo (0 : ℝ) 1) ∧
  IntegrableOn h (Set.Ioo (0 : ℝ) 1) volume

/-- Prototype regularity in dimension `d = 1`: disconnected finite union of bounded open intervals. -/
def IsDisconnectedFiniteUnionOpenIntervals (G : Set (Euc 1)) : Prop :=
  (∃ I : Finset (ℝ × ℝ), (∀ ab ∈ I, ab.1 < ab.2) ∧
    G = ⋃ ab ∈ I, {x : Euc 1 | ab.1 < x 0 ∧ x 0 < ab.2}) ∧
  ¬ IsConnected G

/-- A `2π`-periodic trigonometric polynomial in `ℝ^2` with rational coefficients. -/
def IsRatTrigPoly (γ : ℝ → Euc 2) : Prop :=
  ∃ (N : ℕ) (a b : Fin 2 → Fin (N + 1) → ℚ),
    ∀ (j : Fin 2) (t : ℝ),
      γ t j = ∑ k : Fin (N + 1),
        ((a j k : ℝ) * Real.cos ((k : ℝ) * t) + (b j k : ℝ) * Real.sin ((k : ℝ) * t))

/-- Regular `2π`-periodic injective parametrization by a rational trigonometric polynomial. -/
def IsRegularRatTrigJordanCurve (γ : ℝ → Euc 2) : Prop :=
  IsRatTrigPoly γ ∧
  (∀ t, γ (t + 2 * Real.pi) = γ t) ∧
  (∀ t, deriv γ t ≠ 0) ∧
  Function.Injective (fun t : Set.Ico (0 : ℝ) (2 * Real.pi) => γ t)

/-- Prototype regularity in dimension `d = 2`: simply connected Jordan domain whose boundary
admits a regular `2π`-periodic rational trigonometric polynomial parametrization. -/
def IsAnalyticJordanDomain (G : Set (Euc 2)) : Prop :=
  IsOpen G ∧ Bornology.IsBounded G ∧ IsConnected G ∧ SimplyConnectedSpace G ∧
  ∃ γ : ℝ → Euc 2, IsRegularRatTrigJordanCurve γ ∧ frontier G = Set.range γ

/-- Axis-parallel open cube with lower corner `c` and side length `s > 0`. -/
def axisCube {d : ℕ} (c : Euc d) (s : ℝ) : Set (Euc d) :=
  Set.pi Set.univ (fun i : Fin d => Set.Ioo (c i) (c i + s))

/-- The uncentered Hardy--Littlewood maximal operator `ℳ` over open axis-parallel cubes. -/
def cubeMaxOp (d : ℕ) (f : Euc d → ℝ≥0∞) (z : Euc d) : ℝ≥0∞ :=
  ⨆ (c : Euc d) (s : ℝ) (_ : 0 < s) (_ : z ∈ axisCube c s), lavg d (axisCube c s) f

/-- Classical weak-type `(1,1)` and strong `L^n` bounds for the uncentered axis-parallel cube
Hardy--Littlewood maximal operator `ℳ` on `ℝ^d` (L. Grafakos, *Classical Fourier Analysis*,
3rd ed., §2.1, Exercise 2.1.3, p. 99; E. M. Stein and G. Weiss, *Introduction to Fourier
Analysis on Euclidean Spaces*, Princeton Univ. Press, 1971). -/
structure HardyLittlewoodCubeBounds (d : ℕ) where
  weakType11 :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : Euc d → ℝ≥0∞), Measurable f → ∀ α : ℝ, 0 < α →
      volume {z | ENNReal.ofReal α < cubeMaxOp d f z} ≤
        ENNReal.ofReal (K / α) * ∫⁻ x, f x
  strongLn :
    ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, 0 < C ∧ ∀ (f : Euc d → ℝ≥0∞), Measurable f →
      ∫⁻ z, (cubeMaxOp d f z) ^ n ≤ ENNReal.ofReal C * ∫⁻ x, (f x) ^ n

/-- Classical planar Jordan Curve Theorem and straight-line winding-number homotopy invariance
(J. B. Conway, *Functions of One Complex Variable II*, §13.1, Theorem 1.3 and Corollary 1.4, p. 3;
Heesung Yang, *Analytic Function Theory*, Dalhousie MATH 5020, Theorem 19.2 and Proposition 19.5,
pp. 43--44): every regular `C^1` simple closed curve `γ : ℝ/2πℤ → ℝ^2` bounds a unique bounded
open connected simply connected interior `interior γ` with `frontier (interior γ) = Set.range γ`,
and two such curves whose straight-line homotopy avoids `z` enclose `z` simultaneously. -/
structure JordanCurveHomotopyInput where
  interior : (ℝ → Euc 2) → Set (Euc 2)
  jordan_domain :
    ∀ (γ : ℝ → Euc 2),
      ContDiff ℝ 1 γ →
      (∀ t, γ (t + 2 * Real.pi) = γ t) →
      (∀ t, deriv γ t ≠ 0) →
      Function.Injective (fun t : Set.Ico (0 : ℝ) (2 * Real.pi) => γ t) →
      IsOpen (interior γ) ∧ Bornology.IsBounded (interior γ) ∧
      IsConnected (interior γ) ∧ SimplyConnectedSpace (interior γ) ∧
      frontier (interior γ) = Set.range γ ∧
      (∀ U : Set (Euc 2), IsOpen U → Bornology.IsBounded U → frontier U = Set.range γ →
        U = interior γ)
  straight_line_homotopy :
    ∀ (γ γt : ℝ → Euc 2) (z : Euc 2),
      ContDiff ℝ 1 γ →
      (∀ t, γ (t + 2 * Real.pi) = γ t) →
      (∀ t, deriv γ t ≠ 0) →
      Function.Injective (fun t : Set.Ico (0 : ℝ) (2 * Real.pi) => γ t) →
      ContDiff ℝ 1 γt →
      (∀ t, γt (t + 2 * Real.pi) = γt t) →
      (∀ t, deriv γt t ≠ 0) →
      Function.Injective (fun t : Set.Ico (0 : ℝ) (2 * Real.pi) => γt t) →
      (∀ t, dist (γt t) (γ t) < dist z (γ t)) →
      (z ∈ interior γ ↔ z ∈ interior γt)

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
