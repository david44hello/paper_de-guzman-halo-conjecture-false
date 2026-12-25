/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import HaloDisproof.Defs.Construction
public import HaloDisproof.Defs.Analysis
import HaloDisproof.Proofs.BFBlowupAndCoupling
import HaloDisproof.Proofs.PermConc
import HaloDisproof.Proofs.TreeSurvival
import HaloDisproof.Proofs.Lifting
import HaloDisproof.Proofs.Containment
import HaloDisproof.Proofs.Admissible
import HaloDisproof.Proofs.ProductHelpers
import HaloDisproof.Proofs.UnionStage
import HaloDisproof.Proofs.SimultaneousRealization
import HaloDisproof.Proofs.LocalAndWeights
import HaloDisproof.Proofs.Moments
import HaloDisproof.Proofs.JordanStep3
import HaloDisproof.Proofs.HaloBounds
import HaloDisproof.Proofs.LowerAndThreshold

/-! # Paper Statements for *De Guzmán's (1975) Halo Conjecture Is False*

Single-writer statement catalog covering every numbered Theorem, Proposition, and Lemma
in the paper (Sections 1--10). All theorem signatures use only `Defs/` and Mathlib;
classical external inputs (`HardyLittlewoodCubeBounds`, `JordanCurveHomotopyInput`) are
passed transparently as explicit hypotheses with zero custom axioms. -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset Filter Topology
open scoped ENNReal NNReal Classical

/-! ### Section 1: Main Theorem (Theorem 1.1) and Busemann--Feller Blowup (Proposition 1.2) -/

/-- **Theorem 1.1 (`d = 1`, Main Theorem on the line).**
For every finite exponent `1 < p < ∞`, there exists a countable sequence of bounded open
prototypes `G_m ⊆ (0,1)` (`m ≥ 1`), each a disconnected finite union of bounded open intervals,
whose homothecy copies form a homothecy-invariant Busemann--Feller density basis `B` in `ℝ`
satisfying:
(2) exact power-law halo `c_p u^p ≤ φ(u) ≤ C_p u^p` for all `u ≥ 1`;
(3) sharp `L^{p,1}` rearrangement differentiation threshold `ℒ(h) < ∞` vs. `ℒ(h) = ∞`;
(4) a single nonnegative compactly supported witness `f ∈ ⋂_{1 < r ≤ ∞} L^{p,r}(Q) ⊂ L^p(Q)`
with `∫ φ(|f|) < ∞` whose shrinking averages have infinite upper limit a.e. on `Q`,
disproving the Halo Conjecture and separating restricted weak type `(p,p)` from weak type `(p,p)`.
Depends only on `HardyLittlewoodCubeBounds 1` (Grafakos Ex. 2.1.3 / Stein--Weiss 1971). -/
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
  exact thm_1_1_main_d1_of thm_3_2_product_estimate_proved prop_8_2_upper_halo_proved HL p hp

/-- **Theorem 1.1 (`d = 2`, Main Theorem in the plane).**
Same conclusion in `ℝ^2`, where every prototype `G_m ⊆ (0,1)^2` (`m ≥ 1`) is a simply connected
Jordan domain whose boundary admits a regular `2π`-periodic trigonometric polynomial
parametrization with rational coefficients.
Depends only on `HardyLittlewoodCubeBounds 2` (Grafakos Ex. 2.1.3 / Stein--Weiss 1971) and
`JordanCurveHomotopyInput` (Conway II §13.1 / Yang §19). -/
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
  exact thm_1_1_main_d2_of thm_3_2_product_estimate_proved prop_8_2_upper_halo_proved HL JC p hp

/-- **Proposition 1.2 (Blowup of the Busemann--Feller closure of Hagelstein's two-interval family).**
For any sequence `A_j > 0` with `A_j → ∞`, the Busemann--Feller homothecy closure `B_H` of
`P_j = (-A_j - 2^{-j}, -A_j) ∪ (-1/2, 1/2)` satisfies `φ_{B_H}(2) = ∞`. -/
theorem prop_1_2_bf_blowup
    (A : ℕ → ℝ) (hA_pos : ∀ j, 0 < A j) (hA_top : Tendsto A atTop atTop) :
    halo 1 (hagelsteinBasis A) 2 = ⊤ := by
  exact prop_1_2_bf_blowup_proved A hA_pos hA_top

/-! ### Section 2: Odd-Parity Word Coupling (Lemma 2.1) -/

/-- **Lemma 2.1 (Word coupling inside a parent).**
Querying `N_req` distinct four-cell word positions in a uniformly random permutation of the
balanced multiset of `H / 8` copies of each of the 8 odd-parity words has total-variation
discrepancy at most `N_req (N_req - 1) / (2 H)` from `N_req` independent uniform draws from `W_odd`. -/
theorem lem_2_1_word_coupling
    (H N_req : ℕ) (hH_pos : 0 < H) (hH_div : 8 ∣ H) (hN : N_req ≤ H)
    (pos : Fin N_req ↪ Fin H) :
    (1 / 2 : ℝ) * ∑ w : Fin N_req → Fin 8,
      |finProb (fun π : Equiv.Perm (Fin H) => ∀ i, (π (pos i)).val % 8 = (w i).val) -
        ((8 : ℝ) ^ N_req)⁻¹| ≤
      (N_req * (N_req - 1) : ℝ) / (2 * (H : ℝ)) := by
  exact lem_2_1_word_coupling_proved H N_req hH_pos hH_div hN pos

/-! ### Section 3: Union Estimate (Theorem 3.1), Product Estimate (Theorem 3.2),
and Permutation Concentration (Lemma 3.3) -/

/-- **Theorem 3.1 (Union estimate `(U)`).**
For `d ∈ {1, 2}` and `1 < p < ∞`, there exists a sequence of deterministic stage realizations
satisfying the uniform union estimate `(U)`. -/
theorem thm_3_1_union_estimate
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p) :
    ∃ seq : (m : ℕ) → 1 ≤ m → StageRealization d p m,
      SatisfiesU d p seq := by
  exact thm_3_1_union_estimate_proved d hd p hp

/-- **Theorem 3.2 (Simultaneous Union `(U)` and Product `(P)` estimates).**
For `d ∈ {1, 2}` and `1 < p < ∞`, there exists a single simultaneous sequence of deterministic
stage realizations satisfying both Theorem 3.1 `(U)` and the product estimate `(P)`, with each
stage's `ρ_1` refining all earlier stages' final meshes. -/
theorem thm_3_2_product_estimate
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p) :
    ∃ seq : (m : ℕ) → 1 ≤ m → StageRealization d p m,
      SatisfiesU d p seq ∧
      SatisfiesP d p seq ∧
      (∀ m₁ m₂ (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂), m₁ < m₂ →
        meshRho p m₂ (seq m₂ h₂).P0 1 ≤ meshRho p m₁ (seq m₁ h₁).P0 m₁) := by
  exact thm_3_2_product_estimate_proved d hd p hp

/-- **Lemma 3.3 (Permutation concentration, non-degenerate case `Σ > 0`).**
If a real observable `Z` on a product of `M` independent uniform permutations of sizes `N_j`
changes by at most `b_j ≥ 0` under any single transposition in coordinate `j`, then for `u > 0`
and `Σ = ∑_j N_j b_j^2 > 0`, `Pr(|Z - E Z| ≥ u) ≤ 2 exp(-2 u^2 / Σ)`. -/
theorem lem_3_3_perm_conc
    {M : ℕ} (N : Fin M → ℕ) (b : Fin M → ℝ) (hb : ∀ j, 0 ≤ b j)
    (Z : ((j : Fin M) → Equiv.Perm (Fin (N j))) → ℝ)
    (hdiff : ∀ (π : (j : Fin M) → Equiv.Perm (Fin (N j))) (j : Fin M) (x y : Fin (N j)),
      |Z (Function.update π j (π j * Equiv.swap x y)) - Z π| ≤ b j)
    (u : ℝ) (hu : 0 < u)
    (hSigma : 0 < ∑ j : Fin M, (N j : ℝ) * (b j) ^ 2) :
    finProb (fun π => u ≤ |Z π - finExpect Z|) ≤
      2 * Real.exp (-2 * u ^ 2 / ∑ j : Fin M, (N j : ℝ) * (b j) ^ 2) := by
  exact lem_3_3_perm_conc_proved N b hb Z hdiff u hu hSigma

/-! ### Section 4: Tree Survival (Lemma 4.1), Lifting (Lemma 4.2), Containment (Lemma 4.3) -/

/-- **Lemma 4.1 (Tree survival lemma `(S)`, finite uniform depth-space formulation used for `(U)`).**
On a finite measure space `(S, ν_S)` and finite rooted tree `T`, if depth-wise random fair bits
on finite uniform depth spaces `Ω_k` are independent across depths, invariant under global bit
complementation at each depth, and pairwise independent or identical at each depth, then the
integrated survival probability is at most `128 · κ(T) · max_v ∫_S 2^{s_v(z)} dν_S(z)`. -/
theorem lem_4_1_tree_survival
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
  exact lem_4_1_tree_survival_proved ν T D hD Ω skip hskip_meas bit hbit_meas hfair hcomp hpair

/-- **Lemma 4.2 (Lifting lemma).**
Shortening an occupied parameter tree `T` at the first vertex with strictly more than `2^{m+1}`
occupied children satisfies `κ(T') ≤ 2 κ(T)`. -/
theorem lem_4_2_lifting
    (d : ℕ) [NeZero d] (p : ℝ) (m P0 : ℕ) (delta : ℝ) (hdelta : 0 < delta)
    (B : Block d) (hBm : B.m = m)
    (F : Finset (IndexedCopy d)) (hF : F.Nonempty) (hFB : ∀ T ∈ F, InBlock T B) :
    treeCapacity F (shortenedCommonDepth p m P0 delta B F) ≤
      2 * treeCapacity F (commonParamDepth p m P0 delta B) := by
  exact lem_4_2_lifting_proved d p m P0 delta hdelta B hBm F hF hFB

/-- **Lemma 4.3 (Containment off the removed strips).**
For `d ∈ {1, 2}`, every point `z ∈ T(Ω_m)` in normalized block coordinates lying outside the
removed `6 δ ρ_k`-strips passes the relaxed test along the branch of `T'` containing `T`. -/
theorem lem_4_3_containment
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (m : ℕ) (hm : 1 ≤ m) (R : StageRealization d p m)
    (B : Block d) (hBm : B.m = m) (hBD : B.D_exp = 0) (hBj : ∀ i, B.j i = 0)
    (F : Finset (IndexedCopy d)) (hF : F.Nonempty) (hFB : ∀ T ∈ F, InBlock T B)
    (T : IndexedCopy d) (hTF : T ∈ F)
    (hr₀ : 1 ≤ stopDepth p m R.P0 R.delta B F T)
    (z : Euc d) (hz : z ∈ T.T.apply '' R.Omega)
    (reps : Finset (ℕ × Homothety d))
    (hreps : ∀ k, 1 ≤ k → k ≤ stopDepth p m R.P0 R.delta B F T →
      (k, paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)) ∈ reps)
    (hstrip : ¬ InRemovedStrips p m R.P0 R.delta reps z) :
    PassesRelaxedBranch p m R.P0 R.delta R.ω (stopDepth p m R.P0 R.delta B F T)
      (fun k => paramCellRep p m R.P0 R.delta B k (paramCellIdx p m R.P0 R.delta B k T)) z := by
  exact lem_4_3_containment_proved d hd p hp m hm R B hBm hBD hBj F hF hFB T hTF hr₀ z hz reps hreps hstrip

/-! ### Section 5: Separated Mean (Lemma 5.1), Discretization (Lemma 5.2),
and Parameter Admissibility (Proposition 5.3) -/

/-- **Lemma 5.1 (Separated conditional mean).**
Conditioned on levels strictly preceding `k` in template `m`, for any separated active tuple
in blocks of a single color `c` with `J ⊆ U_{T_i}` for every active factor, `|J| ≤ L_*^d`,
active scales `≤ L_*`, active pre-step values `≤ 2^{m-1}` (so post-step `≤ 2^m`), and inactive
values `≤ 2^m`, `|E_0 X - X^-| ≤ L_*^d n^2 2^{mn} (16 ρ_k / ξ + 1 / (2 H_k))`. -/
theorem lem_5_1_sep_mean
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (m k P0 deltaExp : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hP0 : 2 ≤ P0)
    (hsep_mesh : 4 * meshRho p m P0 k < 3 * ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 (k - 1)) / 2)
    (r_len : ℕ) (hr : r_len ≤ momentExp p)
    (c : ZMod 2 × (Fin d → ZMod 4))
    (T : Fin r_len → IndexedCopy d) (B : Fin r_len → Block d)
    (active : Fin r_len → Bool)
    (baseVal : Fin r_len → Euc d → ℝ)
    (hbase_nn : ∀ i x, 0 ≤ baseVal i x)
    (hbase_le : ∀ i x, baseVal i x ≤ (2 : ℝ) ^ m)
    (hbase_act_le : ∀ i x, active i = true → baseVal i x ≤ (2 : ℝ) ^ (m - 1))
    (hbase_meas : ∀ i, Measurable (baseVal i))
    (aJ bJ : Euc d) (L_star : ℝ) (hL_star : 0 < L_star)
    (hJ_vol : volume (axisBox aJ bJ) ≤ ENNReal.ofReal (L_star ^ d))
    (hJ_act : ∀ i, active i = true → axisBox aJ bJ ⊆ (T i).T.enclosingCube)
    (hcol : ∀ i, InBlock (T i) (B i) ∧ (B i).color = c)
    (hscale_le : ∀ i, active i = true → (T i).m = m ∧ (T i).T.L ≤ L_star)
    (hnotclose : ∀ i₁ i₂, i₁ ≠ i₂ → active i₁ = true → active i₂ = true →
      ∀ B₀ : Block d, B₀.m = m →
        ¬ IsCloseAt p P0 ((2 : ℝ) ^ (-(deltaExp : ℤ))) B₀ k (T i₁) (T i₂)) :
    let delta := (2 : ℝ) ^ (-(deltaExp : ℤ))
    let ξ := delta * meshRho p m P0 (k - 1)
    let ρ := meshRho p m P0 k
    let Hk := wordsPerParent d p m P0 k
    |finExpect (fun π => ∫ x in axisBox aJ bJ,
        ∏ i : Fin r_len, stepFactorAt p m k P0 (T i).T (active i) (baseVal i) π x) -
      ∫ x in axisBox aJ bJ, ∏ i : Fin r_len, baseVal i x| ≤
      L_star ^ d * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (m * momentExp p) *
        (16 * ρ / ξ + 1 / (2 * (Hk : ℝ))) := by
  exact lem_5_1_sep_mean_proved d hd p hp m k P0 deltaExp hm hk1 hkm hP0 hsep_mesh r_len hr c T B active baseVal hbase_nn hbase_le hbase_act_le hbase_meas aJ bJ L_star hL_star hJ_vol hJ_act hcol hscale_le hnotclose

/-- **Lemma 5.2 (Discretization lemma via line arrangements).**
At stage `m` and depth `k.1 + 1` (`k : Fin m`), assuming `ρ_{k.1 + 1}` refines every earlier
template's final mesh, there exists a deterministic finite list of normalized configurations
(independent of `ω`) of size at most `N_P(k.1 + 1)` such that for every normalized configuration
`cfg`, some representative `rep` on the list satisfies `|X(cfg, ω) - X(rep, ω)| ≤ E_{k.1 + 1}`
and `|E_0 X(cfg, ω) - E_0 X(rep, ω)| ≤ E_{k.1 + 1}` for every stage-`m` realization `ω`. -/
theorem lem_5_2_discretize
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (m P0 : ℕ) (k : Fin m) (hm : 1 ≤ m) (hP0 : 2 ≤ P0)
    (prev : (i : ℕ) → 1 ≤ i → i < m → StageRealization d p i)
    (hrefine : ∀ (i : ℕ) (hi1 : 1 ≤ i) (him : i < m),
      meshRho p m P0 (k.1 + 1) ≤ meshRho p i (prev i hi1 him).P0 i) :
    ∃ reps : Finset (NormConfig d p m P0 (k.1 + 1)),
      (reps.card : ℝ) ≤ countNP d p m P0 (k.1 + 1) ∧
      ∀ cfg : NormConfig d p m P0 (k.1 + 1), ∃ rep ∈ reps,
        ∀ ω : StageSampleSpace d p m P0,
          |configIntegral prev cfg ω - configIntegral prev rep ω| ≤
            discError d p m P0 (k.1 + 1) ∧
          |condExpectAtDepth k (configIntegral prev cfg) ω -
            condExpectAtDepth k (configIntegral prev rep) ω| ≤
            discError d p m P0 (k.1 + 1) := by
  exact lem_5_2_discretize_proved d hd p hp m P0 k hm hP0 prev hrefine

/-- **Proposition 5.3 (Simultaneous parameter admissibility of `P_0`).**
At stage `m ≥ 1`, with `p > 1`, `d ∈ {1, 2}`, `deltaExp`, and any earlier final mesh `ρ_prev > 0`
fixed, for every sufficiently large integer `P_0 ≥ 2` all four admissibility inequalities
hold simultaneously for all `k = 1, ..., m`, giving total union + product failure probability `< 1/2`. -/
theorem prop_5_3_mesh_admissible
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (m deltaExp : ℕ) (hm : 1 ≤ m) (ρ_prev : ℝ) (hρ_prev : 0 < ρ_prev) :
    ∃ P_min : ℕ, ∀ P0 ≥ P_min,
      2 ≤ P0 ∧
      meshRho p m P0 1 ≤ ρ_prev ∧
      (72 * (2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 1 *
        ∑ a ∈ Finset.range (m + 1), (2 : ℝ) ^ a ≤ 1) ∧
      (2 * countNU d p m P0 deltaExp *
        Real.exp (-(tau m) ^ 2 /
          (128 * (m : ℝ) * (stageLambda m : ℝ) ^ 2 * (meshRho p m P0 1) ^ d)) < 1 / 4) ∧
      (∀ k ∈ Finset.Icc 1 m,
        let ρ := meshRho p m P0 k
        let σ := meshRho p m P0 (k - 1)
        let δ := (2 : ℝ) ^ (-(deltaExp : ℤ))
        let ξ := δ * σ
        let β := betaLevel p m P0 k
        let Hk := wordsPerParent d p m P0 k
        let n := momentExp p
        1024 * ρ ≤ σ ∧
        4 * ρ < 3 * ξ / 2 ∧
        (m : ℝ) * (stageLambda m : ℝ) ^ 2 / (2 * (Hk : ℝ)) ≤ tau m ∧
        (n : ℝ) ^ 2 * (2 : ℝ) ^ (m * n) * (16 * ρ / ξ + 1 / (2 * (Hk : ℝ))) ≤
          epsLevel m k * β ^ d / 4 ∧
        discError d p m P0 k ≤ epsLevel m k * β ^ d / 8) ∧
      (∑ k ∈ Finset.Icc 1 m,
        2 * countNP d p m P0 k *
          Real.exp (-(epsLevel m k) ^ 2 * (betaLevel p m P0 k) ^ (2 * d) /
            (128 * (momentExp p : ℝ) ^ 2 * (2 : ℝ) ^ (2 * m * momentExp p) *
              (meshRho p m P0 k) ^ d)) < 1 / 4) := by
  exact prop_5_3_mesh_admissible_proved d hd p hp m deltaExp hm ρ_prev hρ_prev

/-! ### Section 6: Coarse-Grid Localization (Lemma 6.1) -/

/-- **Lemma 6.1 (Local average bound `(L)`).**
For `d ∈ {1, 2}`, a transformed tile `P` of band index `a` under copy `T` of template `m`
meeting an axis-parallel cube `I` of side `l` (with `l ≤ side(P)`), if `k ∈ {a+1, ..., m}`
is the largest depth with `l < β_{(m,k)} L`, then `essSup_{P ∩ I} F_k^T ≤ 112^d avg_{7I}(F_m^T 1_P)`. -/
theorem lem_6_1_local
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
  exact lem_6_1_local_proved d hd p hp m hm R T t cI l hl hmeet hside k hka hkm hk_lt hk_max

/-! ### Section 7: Weights (Lemma 7.1), Profile Bound (Lemma 7.2),
Moment Estimate (Theorem 7.3), and Forest Lemma (Lemma 7.4) -/

/-- **Lemma 7.1 (Weight selection and close-pair bound `(W)`).**
Given a finite monochromatic family `F` under `(U)`, there exist nonnegative weights `d_T`
with `∑_{T ∈ F} d_T = V` (preserving each block's disjoint piece mass `w_B`) such that
every positively weighted `T` satisfies `∑_{k=1}^{m(T)} 2^k ∑_{S close to T at k} λ_S ≤ C_p`. -/
theorem lem_7_1_weights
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
                (w S / S.T.L ^ d) ≤ C_p) := by
  exact lem_7_1_weights_proved d hd p hp seq hU

/-- **Lemma 7.2 (Deterministic profile bound `(D)`).**
For weights `w` preserving the disjoint block partition `E_B` of total volume `V` and truncation
height `H ≥ 1`, `∫ A ≤ 3^d p V` and `(∫ A^n)^{1/n} ≤ C_{p,n} V^{1/n} H^{1 - q/n}`. -/
theorem lem_7_2_profile_bound
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2)
    (HL : HardyLittlewoodCubeBounds d)
    (p : ℝ) (hp : 1 < p) :
    ∃ C_pn : ℝ, 0 < C_pn ∧
      ∀ (F : Finset (IndexedCopy d)) (blk : IndexedCopy d → Block d)
        (w : IndexedCopy d → ℝ) (E_B : Block d → Set (Euc d)) (H : ℝ),
        1 ≤ H →
        (∀ T ∈ F, InBlock T (blk T)) →
        (∀ T ∈ F, 0 ≤ w T) →
        (∀ B, MeasurableSet (E_B B)) →
        (∀ B₁ B₂, B₁ ≠ B₂ → Disjoint (E_B B₁) (E_B B₂)) →
        (∀ B, E_B B ⊆ {x : Euc d | ∀ i, B.D * (B.j i : ℝ) ≤ x i ∧ x i ≤ B.D * ((B.j i : ℝ) + 3)}) →
        (∀ B, ∑ T ∈ F.filter (fun T => blk T = B), w T = (volume (E_B B)).toReal) →
        let V := ∑ T ∈ F, w T
        (∫⁻ x, ENNReal.ofReal (profileA p F w H x) ≤ ENNReal.ofReal ((3 : ℝ) ^ d * p * V)) ∧
        (∫⁻ x, ENNReal.ofReal (profileA p F w H x) ^ (momentExp p) ≤
          ENNReal.ofReal (C_pn * V * H ^ ((momentExp p : ℝ) - conjExp p))) := by
  exact lem_7_2_profile_bound_proved d hd HL p hp

/-- **Lemma 7.4 (Forest lemma).**
For any directed forest on `Fin n` (acyclic parent map `par` with distinguished root `i_*`),
root types (`constOrAlive` vs `localExit`, counts `b` and `j`), and error factor `e ≥ 0`,
summing the upper-bound product (over all `n`-tuples of positively weighted tiles `(T_i, P_i)`
with `I = P_{i_*}` of minimal side length `l` meeting every `P_i` in positive volume and every
deleted slot `i` close to `T_{par i}` at edge label `k_i`) is bounded by
`((4^d C_W)^{del} · (112^d)^j) · e · ∫ A^{1 + b} (ℳ Z)^j`. -/
theorem lem_7_4_forest
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (C_W : ℝ) (hCW : 0 < C_W)
    (F : Finset (IndexedCopy d)) (blk : IndexedCopy d → Block d)
    (w : IndexedCopy d → ℝ) (hw : ∀ T ∈ F, 0 ≤ w T)
    (hW : ∀ T ∈ F, 0 < w T →
      ∑ k ∈ Finset.Icc 1 T.m, (2 : ℝ) ^ k *
        ∑ S ∈ F.filter (fun S =>
          IsCloseAt p (seq T.m T.hm).P0 (seq T.m T.hm).delta (blk T) k S T),
          (w S / S.T.L ^ d) ≤ C_W)
    (H : ℝ) (hH : 1 ≤ H)
    (i_star : Fin (momentExp p))
    (par : Fin (momentExp p) → Option (Fin (momentExp p)))
    (hroot_star : par i_star = none)
    (hacyc : ∃ rank : Fin (momentExp p) → ℕ,
      ∀ i j, par i = some j → rank j < rank i)
    (isLocal : Fin (momentExp p) → Bool)
    (hstar_not_local : isLocal i_star = false)
    (e : ℝ) (he : 0 ≤ e) :
    let n := momentExp p
    let b_cnt := (Finset.univ.filter (fun i : Fin n => i ≠ i_star ∧ par i = none ∧ isLocal i = false)).card
    let j_cnt := (Finset.univ.filter (fun i : Fin n => i ≠ i_star ∧ par i = none ∧ isLocal i = true)).card
    let del_cnt := (Finset.univ.filter (fun i : Fin n => (par i).isSome)).card
    let eligible (T₀ : IndexedCopy d) (P₀ : Tile d p T₀.m) (T : IndexedCopy d) (P : Tile d p T.m) : Prop :=
      (2 : ℝ) ^ P.a.1 ≤ H ∧ P₀.scaledSide T₀.T ≤ P.scaledSide T.T ∧
      0 < volume (P.image T.T ∩ P₀.image T₀.T)
    (∑ T_tup : Fin n → {T // T ∈ F.filter (fun T => 0 < w T)},
      ∑ P_tup : (i : Fin n) → Tile d p (T_tup i).1.m,
        if (2 : ℝ) ^ (P_tup i_star).a.1 ≤ H ∧
           (∀ i, eligible (T_tup i_star).1 (P_tup i_star) (T_tup i).1 (P_tup i)) then
          ENNReal.ofReal e *
          volume ((P_tup i_star).image (T_tup i_star).1.T) *
          (∏ i : Fin n,
            ENNReal.ofReal (w (T_tup i).1 / (T_tup i).1.T.L ^ d) *
            match par i with
            | some j =>
                ENNReal.ofReal (∑ k ∈ (Finset.Icc 1 (T_tup i).1.m).filter (fun k =>
                  IsCloseAt p (seq (T_tup j).1.m (T_tup j).1.hm).P0
                    (seq (T_tup j).1.m (T_tup j).1.hm).delta (blk (T_tup j).1) k
                    (T_tup i).1 (T_tup j).1), (2 : ℝ) ^ k)
            | none =>
                if isLocal i = true then
                  ENNReal.ofReal ((112 : ℝ) ^ d) *
                    (⨆ (cI : Euc d) (_ : (P_tup i_star).image (T_tup i_star).1.T =
                        axisCube cI ((P_tup i_star).scaledSide (T_tup i_star).1.T)),
                      lavg d (concentricCube cI ((P_tup i_star).scaledSide (T_tup i_star).1.T) 7)
                        (fun y => ENNReal.ofReal
                          (if y ∈ (P_tup i).image (T_tup i).1.T then
                            (T_tup i).1.T.pushFn ((seq (T_tup i).1.m (T_tup i).1.hm).F (T_tup i).1.m) y
                          else 0)))
                else
                  ENNReal.ofReal ((2 : ℝ) ^ (P_tup i).a.1))
        else 0) ≤
      ENNReal.ofReal (e * ((4 : ℝ) ^ d * C_W) ^ del_cnt * ((112 : ℝ) ^ d) ^ j_cnt) *
        ∫⁻ x, ENNReal.ofReal (profileA p F w H x) ^ (1 + b_cnt) *
          (cubeMaxOp d (fun y => ENNReal.ofReal (truncatedZ p seq F w H y)) x) ^ j_cnt := by
  exact lem_7_4_forest_proved d hd p hp seq C_W hCW F blk w hw hW H hH i_star par hroot_star hacyc isLocal hstar_not_local e he

/-- **Theorem 7.3 (Positive moment estimate `(M)`).**
For any finite monochromatic family `F` and any weights `w` with disjoint block pieces `E_B`
satisfying Lemma 7.1 (with close-pair constant `C_W > 0`), uniformly over all truncation
heights `H ≥ 1`, `∫ Z^n ≤ C_{p,n} V H^{n - q}`. -/
theorem thm_7_3_moment_estimate
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2)
    (HL : HardyLittlewoodCubeBounds d)
    (p : ℝ) (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (hP : SatisfiesP d p seq)
    (C_W : ℝ) (hCW : 0 < C_W) :
    ∃ C_pn : ℝ, 0 < C_pn ∧
      ∀ (c : ZMod 2 × (Fin d → ZMod 4)) (F : Finset (IndexedCopy d))
        (blk : IndexedCopy d → Block d) (w : IndexedCopy d → ℝ)
        (E_B : Block d → Set (Euc d)) (H : ℝ),
        1 ≤ H →
        (∀ T ∈ F, InBlock T (blk T) ∧ (blk T).color = c) →
        (∀ T ∈ F, 0 ≤ w T) →
        (∀ B, MeasurableSet (E_B B)) →
        (∀ B₁ B₂, B₁ ≠ B₂ → Disjoint (E_B B₁) (E_B B₂)) →
        (∀ B, E_B B ⊆ {x : Euc d | ∀ i, B.D * (B.j i : ℝ) ≤ x i ∧ x i ≤ B.D * ((B.j i : ℝ) + 3)}) →
        (∀ B, ∑ T ∈ F.filter (fun T => blk T = B), w T = (volume (E_B B)).toReal) →
        (∀ T ∈ F, 0 < w T →
          ∑ k ∈ Finset.Icc 1 T.m, (2 : ℝ) ^ k *
            ∑ S ∈ F.filter (fun S =>
              IsCloseAt p (seq T.m T.hm).P0 (seq T.m T.hm).delta (blk T) k S T),
              (w S / S.T.L ^ d) ≤ C_W) →
        ∫⁻ x, ENNReal.ofReal (truncatedZ p seq F w H x) ^ (momentExp p) ≤
          ENNReal.ofReal (C_pn * (∑ T ∈ F, w T) *
            H ^ ((momentExp p : ℝ) - conjExp p)) := by
  exact thm_7_3_moment_estimate_proved d hd HL p hp seq hP C_W hCW

/-! ### Section 8: Real-Analytic Jordan Approximation (Proposition 8.1)
and Upper Halo Bound / Density (Proposition 8.2) -/

/-- **Proposition 8.1, Step 3 (Rational trigonometric polynomial `C^1` Jordan approximation).**
Given a smooth `C^1` Jordan domain `V ⋐ Ω` parametrized by `γ` with collar `η_0` and
`JordanCurveHomotopyInput` (Conway II §13.1 / Yang §19), trigonometric-kernel convolution
`K_N(t) = c_N (1 + cos t)^N` and rational coefficient rounding produce an analytic rational
trigonometric polynomial Jordan domain `G` with `x_0 ∈ G`, `closure G ⊆ Ω`, and `|Ω \ G| < ε`. -/
theorem prop_8_1_jordan_trig_step3
    (JC : JordanCurveHomotopyInput)
    (Ω V : Set (Euc 2)) (x₀ : Euc 2) (γ : ℝ → Euc 2) (η₀ ε : ℝ)
    (hΩ_open : IsOpen Ω) (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hx₀ : x₀ ∈ V) (hV_sub : closure V ⊆ Ω)
    (hV_vol : volume (Ω \ V) < ENNReal.ofReal (ε / 2))
    (hγ_c1 : ContDiff ℝ 1 γ)
    (hγ_per : ∀ t, γ (t + 2 * Real.pi) = γ t)
    (hγ_reg : ∀ t, deriv γ t ≠ 0)
    (hγ_inj : Function.Injective (fun t : Set.Ico (0 : ℝ) (2 * Real.pi) => γ t))
    (hγ_fr : frontier V = Set.range γ)
    (hη₀ : 0 < η₀) (hε : 0 < ε)
    (hN_sub : ∀ z, (∃ t, dist z (γ t) ≤ η₀) → z ∈ Ω ∧ z ≠ x₀)
    (hN_vol : volume {z | ∃ t, dist z (γ t) ≤ η₀} < ENNReal.ofReal (ε / 2)) :
    ∃ G : Set (Euc 2),
      IsAnalyticJordanDomain G ∧ x₀ ∈ G ∧ closure G ⊆ Ω ∧
      volume (Ω \ G) < ENNReal.ofReal ε := by
  exact prop_8_1_jordan_trig_step3_proved JC Ω V x₀ γ η₀ ε hΩ_open hV_open hV_bdd hx₀ hV_sub hV_vol hγ_c1 hγ_per hγ_reg hγ_inj hγ_fr hη₀ hε hN_sub hN_vol

/-- **Proposition 8.1 (Real-analytic Jordan approximation inside a planar domain).**
For any bounded connected open `Ω ⊂ ℝ^2`, `x_0 ∈ Ω`, and `ε > 0`, there exists a real-analytic
rational-trigonometric Jordan domain `G` with `x_0 ∈ G`, `closure G ⊆ Ω`, and `|Ω \ G| < ε`.
Depends only on `JordanCurveHomotopyInput` (Conway II §13.1 / Yang §19); Steps 1--2
(`SmoothJordanApproxProp`) and Step 3 are proved directly in Lean. -/
theorem prop_8_1_jordan
    (JC : JordanCurveHomotopyInput)
    (Ω : Set (Euc 2)) (x₀ : Euc 2) (ε : ℝ)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    (hx₀ : x₀ ∈ Ω) (hε : 0 < ε) :
    ∃ G : Set (Euc 2),
      IsAnalyticJordanDomain G ∧ x₀ ∈ G ∧ closure G ⊆ Ω ∧
      volume (Ω \ G) < ENNReal.ofReal ε := by
  exact prop_8_1_jordan_proved JC Ω x₀ ε hΩ_open hΩ_bdd hΩ_conn hx₀ hε

/-- **Proposition 8.2 (Upper halo bound and density).**
If prototypes `G_m ⊆ Ω_m` (`m ≥ 1`) satisfy `|Ω_m \ G_m| < τ^q / 16` for a simultaneous
realization sequence satisfying `(U)` and `(P)`, then `B = homothecyBasis d G` is a
homothecy-invariant Busemann--Feller density basis with restricted weak type `(p,p)`
and upper halo bound `φ(u) ≤ C_p u^p` for all `u ≥ 1`. -/
theorem prop_8_2_upper_halo
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2)
    (HL : HardyLittlewoodCubeBounds d)
    (p : ℝ) (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (hU : SatisfiesU d p seq) (hP : SatisfiesP d p seq)
    (G : ℕ → Set (Euc d))
    (hG_open : ∀ m, 1 ≤ m → IsOpen (G m))
    (hG_sub : ∀ m (hm : 1 ≤ m), G m ⊆ (seq m hm).Omega)
    (hG_loss : ∀ m (hm : 1 ≤ m),
      volume ((seq m hm).Omega \ G m) < ENNReal.ofReal (tau m ^ conjExp p / 16)) :
    let B := homothecyBasis d G
    IsDensityBasis d B ∧
    HasRestrictedWeakType d B p ∧
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ u : ℝ, 1 ≤ u → halo d B u ≤ ENNReal.ofReal (C_p * u ^ p) := by
  exact prop_8_2_upper_halo_proved d hd HL p hp seq hU hP G hG_open hG_sub hG_loss

/-! ### Section 9: Observation Points and Lower Halo Bound (Proposition 9.1) -/

/-- **Proposition 9.1 (Lower halo bound).**
Under the same prototype containment `G_m ⊆ Ω_m` with `|Ω_m \ G_m| < τ^q / 16`,
there exists `c_p > 0` such that `φ_B(u) ≥ c_p u^p` for all `u ≥ 1`. -/
theorem prop_9_1_lower_halo
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (G : ℕ → Set (Euc d))
    (hG_open : ∀ m, 1 ≤ m → IsOpen (G m))
    (hG_sub : ∀ m (hm : 1 ≤ m), G m ⊆ (seq m hm).Omega)
    (hG_loss : ∀ m (hm : 1 ≤ m),
      volume ((seq m hm).Omega \ G m) < ENNReal.ofReal (tau m ^ conjExp p / 16)) :
    ∃ c_p : ℝ, 0 < c_p ∧
      ∀ u : ℝ, 1 ≤ u → ENNReal.ofReal (c_p * u ^ p) ≤ halo d (homothecyBasis d G) u := by
  exact prop_9_1_lower_halo_proved d hd p hp seq G hG_open hG_sub hG_loss

/-! ### Section 10: Exact Rearrangement Threshold (Propositions 10.1 and 10.2) -/

/-- **Proposition 10.1 (Differentiation of `L^{p,1}`).**
For any density basis `B` satisfying restricted weak type `(p,p)`, if `|f|` on `Q` (extended
by zero outside `Q`) has the distribution of a valid profile `h` with `ℒ(h) < ∞`, then `B`
differentiates `f` almost everywhere. -/
theorem prop_10_1_pos_diff
    (d : ℕ) [NeZero d] (p : ℝ) (hp : 1 < p)
    (B : Set (Set (Euc d)))
    (hB_dens : IsDensityBasis d B) (hB_rwt : HasRestrictedWeakType d B p)
    (h : ℝ → ℝ) (hh : IsValidProfile h) (hL : lorentzL p h < ⊤)
    (f : Euc d → ℝ) (hf_meas : Measurable f)
    (hf_supp : ∀ x, x ∉ unitCube d → f x = 0)
    (hf_dist : HasDistOnQ d f h) :
    Differentiates d B f := by
  exact prop_10_1_pos_diff_proved d p hp B hB_dens hB_rwt h hh hL f hf_meas hf_supp hf_dist

/-- **Proposition 10.2 (Adverse rearrangement when `ℒ(h) = ∞`).**
Under the prototype containment `G_m ⊆ Ω_m` with `|Ω_m \ G_m| < τ^q / 16`, if `h` is a valid
profile with `ℒ(h) = ∞`, then there exists a nonnegative measurable function `f` on `Q`
(extended by zero outside `Q`) having the exact distribution of `h` such that
`limsup_{z ∈ R ∈ B, diam(R) → 0} avg_R f = ∞` for almost every `z ∈ Q`. -/
theorem prop_10_2_neg_diff
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2) (p : ℝ) (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (G : ℕ → Set (Euc d))
    (hG_open : ∀ m, 1 ≤ m → IsOpen (G m))
    (hG_sub : ∀ m (hm : 1 ≤ m), G m ⊆ (seq m hm).Omega)
    (hG_loss : ∀ m (hm : 1 ≤ m),
      volume ((seq m hm).Omega \ G m) < ENNReal.ofReal (tau m ^ conjExp p / 16))
    (h : ℝ → ℝ) (hh : IsValidProfile h) (hL : lorentzL p h = ⊤) :
    ∃ f : Euc d → ℝ,
      Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, x ∉ unitCube d → f x = 0) ∧
      HasDistOnQ d f h ∧ LimsupAvgInfOn d (homothecyBasis d G) f (unitCube d) := by
  exact prop_10_2_neg_diff_proved d hd p hp seq G hG_open hG_sub hG_loss h hh hL

end HaloDisproof
