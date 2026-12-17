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

/-! # Core Definitions for the Disproof of de Guzmán's Halo Conjecture

Defines Euclidean space `Euc d = Fin d → ℝ`, the open unit cube `Q = (0,1)^d`, homotheties,
homothecy-invariant Busemann--Feller bases, the uncentered geometric maximal operator `M_B`,
Lebesgue differentiation, the indicator halo function `φ_B`, Lorentz `L^{p,1}` functional `ℒ(h)`,
regularity of prototypes (real-analytic rational-trigonometric Jordan domains for `d = 2`,
disconnected finite unions of open intervals for `d = 1`), Hagelstein's two-interval family,
and the two explicit classical inputs (`HardyLittlewoodCubeBounds` from Grafakos / Stein--Weiss,
and `JordanCurveHomotopyInput` from Conway / Yang for planar Jordan-curve topology in `d = 2`). -/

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

/-- Inverse action `T⁻¹(z) = (z - b) / L`. -/
def Homothety.inv {d : ℕ} (T : Homothety d) (z : Euc d) : Euc d :=
  fun i => (z i - T.b i) / T.L

/-- Enclosing cube `U_T = T(Q)`. -/
def Homothety.enclosingCube {d : ℕ} (T : Homothety d) : Set (Euc d) :=
  T.apply '' unitCube d

/-- Pushforward density `f^T := f ∘ T⁻¹` extended by zero outside `U_T`. -/
def Homothety.pushFn {d : ℕ} (T : Homothety d) (f : Euc d → ℝ) (z : Euc d) : ℝ :=
  if T.inv z ∈ unitCube d then f (T.inv z) else 0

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

/-- Hagelstein's two-interval prototype `P_j = (-A_j - 2^{-j}, -A_j) ∪ (-1/2, 1/2)` in `ℝ^1`. -/
def hagelsteinProto (A : ℕ → ℝ) (j : ℕ) : Set (Euc 1) :=
  {x : Euc 1 | (-A j - (2 : ℝ) ^ (-(j : ℤ)) < x 0 ∧ x 0 < -A j) ∨
               (-((1 : ℝ) / 2) < x 0 ∧ x 0 < (1 : ℝ) / 2)}

/-- The Busemann--Feller homothecy closure `B_H` of Hagelstein's two-interval family. -/
def hagelsteinBasis (A : ℕ → ℝ) : Set (Set (Euc 1)) :=
  homothecyBasis 1 (hagelsteinProto A)

/-! ### Explicit Classical External Inputs -/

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

/-- Classical planar Jordan curve separation, simple connectivity of the bounded complementary
component, and straight-line winding-number homotopy invariance including the off-collar
interior-preservation deduction (J. B. Conway, *Functions of One Complex Variable II*, §13.1,
Theorem 1.3 and Corollary 1.4, p. 3; Heesung Yang, *Analytic Function Theory*, Dalhousie
MATH 5020, Theorem 19.2 and Proposition 19.5, pp. 43--44). -/
structure JordanCurveHomotopyInput where
  jordan_c1_homotopy :
    ∀ (Ω V : Set (Euc 2)) (x₀ : Euc 2) (γ γt : ℝ → Euc 2) (η₀ : ℝ),
      IsOpen Ω → IsOpen V → Bornology.IsBounded V → x₀ ∈ V → closure V ⊆ Ω →
      ContDiff ℝ 1 γ →
      (∀ t, γ (t + 2 * Real.pi) = γ t) →
      (∀ t, deriv γ t ≠ 0) →
      Function.Injective (fun t : Set.Ico (0 : ℝ) (2 * Real.pi) => γ t) →
      frontier V = Set.range γ → 0 < η₀ →
      (∀ z, (∃ t, dist z (γ t) ≤ η₀) → z ∈ Ω ∧ z ≠ x₀) →
      ContDiff ℝ 1 γt →
      (∀ t, γt (t + 2 * Real.pi) = γt t) →
      (∀ t, deriv γt t ≠ 0) →
      Function.Injective (fun t : Set.Ico (0 : ℝ) (2 * Real.pi) => γt t) →
      (∀ t, dist (γt t) (γ t) < η₀) →
      ∃ G : Set (Euc 2),
        IsOpen G ∧ Bornology.IsBounded G ∧ IsConnected G ∧ SimplyConnectedSpace G ∧
        frontier G = Set.range γt ∧
        x₀ ∈ G ∧ closure G ⊆ Ω ∧
        (V \ {z | ∃ t, dist z (γ t) ≤ η₀}) ⊆ G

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

end HaloDisproof
