/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Construction
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Analytic & Combinatorial Definitions for Sections 4--7

Clean, zero-assumption definitions supporting the statements of:
- Lemma 3.3 (Permutation concentration),
- Lemma 4.1 (Tree survival), Lemma 4.2 (Lifting), Lemma 4.3 (Containment),
- Lemma 5.1 (Separated mean), Lemma 5.2 (Discretization), Proposition 5.3 (Admissibility),
- Lemma 6.1 (Coarse-grid localization `(L)`),
- Lemma 7.1 (Block weights `(W)`), Lemma 7.2 (Profile bound `(D)`),
  Theorem 7.3 (Moment estimate `(M)`), and Lemma 7.4 (Forest lemma). -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset
open scoped ENNReal NNReal Classical

/-! ### Section 3.3: Finite permutation expectation and bounded-differences -/

/-- Uniform expectation of a real observable on a nonempty finite type. -/
def finExpect {Ω : Type*} [Fintype Ω] (Z : Ω → ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, Z ω

/-- Uniform probability of a predicate on a finite type. -/
def finProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ((Finset.univ.filter P).card : ℝ)

/-! ### Section 4.1: Finite rooted tree model for Lemma 4.1 -/

/-- A finite rooted tree of depth at most `D`, represented by its finite vertex set, parent map,
depth map, and leaf subset, with deepest-common-ancestor depth `r(v,w)`. -/
structure FiniteRootedTree where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  root : V
  depth : V → ℕ
  parent : V → V
  hdepth_root : depth root = 0
  hparent_root : parent root = root
  hdepth_parent : ∀ v, v ≠ root → depth (parent v) + 1 = depth v
  leaves : Finset V
  hleaves_ne : leaves.Nonempty
  hleaves_no_child : ∀ v ∈ leaves, ∀ u, u ≠ root → parent u ≠ v

attribute [instance] FiniteRootedTree.fintypeV FiniteRootedTree.decEqV

/-- Ancestor of `v` `k` steps up in `T`. -/
def FiniteRootedTree.anc (T : FiniteRootedTree) : ℕ → T.V → T.V
  | 0, v => v
  | k + 1, v => T.parent (T.anc k v)

/-- Strict/non-strict ancestor relation in `T`. -/
def FiniteRootedTree.IsAnc (T : FiniteRootedTree) (u v : T.V) : Prop :=
  ∃ k ≤ T.depth v, T.anc k v = u

/-- Deepest common ancestor depth `r(v,w)` of two vertices in `T`. -/
def FiniteRootedTree.commonDepth (T : FiniteRootedTree) (v w : T.V) : ℕ :=
  (Finset.univ.filter (fun u : T.V => T.IsAnc u v ∧ T.IsAnc u w)).sup T.depth

/-- Number of skipped nonroot ancestors on the path from root to `v` under skip rule `skip`. -/
def FiniteRootedTree.skipCount (T : FiniteRootedTree) (skip : T.V → Bool) (v : T.V) : ℕ :=
  (Finset.univ.filter (fun u : T.V => u ≠ T.root ∧ T.IsAnc u v ∧ skip u = true)).card

/-! ### Section 4.2--4.3: Shortened parameter trees, representative maps, and relaxed test -/

/-- Normalized parameter cell representative (lower corner) for a cell at depth `k` in block `B`. -/
def paramCellRep {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (B : Block d) (k : ℕ)
    (idx : (Fin d → ℤ) × ℤ) : Homothety d where
  b := fun i => B.D * ((B.j i : ℝ) + (idx.1 i : ℝ) * (delta * meshRho p m P0 k))
  L := B.D * (1 + max 0 ((idx.2 : ℝ) * (delta * meshRho p m P0 k)))
  hL := by
    have hD : 0 < B.D := by unfold Block.D; positivity
    have h1 : 0 < 1 + max (0 : ℝ) ((idx.2 : ℝ) * (delta * meshRho p m P0 k)) := by
      linarith [le_max_left (0 : ℝ) ((idx.2 : ℝ) * (delta * meshRho p m P0 k))]
    exact mul_pos hD h1

/-- Normalized block coordinates of a homothety `T` in block `B`: maps `B` to `[0,1)^d × [1,2)`. -/
def normalizeCopy {d : ℕ} (B : Block d) (T : Homothety d) : Homothety d where
  b := fun i => (T.b i - B.D * (B.j i : ℝ)) / B.D
  L := T.L / B.D
  hL := div_pos T.hL (by unfold Block.D; positivity)

/-- Shortened-tree stopping depth for a copy `T ∈ F` in block `B`: first depth `j < m` whose
occupied cell has strictly more than `2^{m+1}` occupied children in `F`, or `m` if none. -/
def stopDepth {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (B : Block d)
    (F : Finset (IndexedCopy d)) (T : IndexedCopy d) : ℕ :=
  if h : ∃ j < m,
    2 ^ (m + 1) <
      ((F.filter (fun S => j = 0 ∨ paramCellIdx p m P0 delta B j S = paramCellIdx p m P0 delta B j T)).image
        (fun S => paramCellIdx p m P0 delta B (j + 1) S)).card
  then Nat.find h
  else m

/-- Shortened tree common ancestor depth `r'(T₁, T₂)` on `F`. -/
def shortenedCommonDepth {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (B : Block d)
    (F : Finset (IndexedCopy d)) (T₁ T₂ : IndexedCopy d) : ℕ :=
  min (commonParamDepth p m P0 delta B T₁ T₂)
    (min (stopDepth p m P0 delta B F T₁) (stopDepth p m P0 delta B F T₂))

/-- Enlarged skip exponent `a_i(z)` for a depth-1 representative `T_i` at `z ∈ [0,3]^d`. -/
def enlargedSkip {d : ℕ} [NeZero d] (p : ℝ) (m P0 : ℕ) (delta : ℝ)
    (Ti : Homothety d) (z : Euc d) : ℕ :=
  ((Finset.range (m + 1)).filter (fun a =>
    ∃ x ∈ closure (bandInterval p m a), |x - Ti.inv z 0| ≤ 6 * delta * meshRho p m P0 1)).sup id

/-- Point `z ∈ [0,3]^d` lies in the removed `6 δ ρ_k`-strips of a finite list of representatives. -/
def InRemovedStrips {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ)
    (reps : Finset (ℕ × Homothety d)) (z : Euc d) : Prop :=
  ∃ kv ∈ reps, 1 ≤ kv.1 ∧ kv.1 ≤ m ∧
    ∃ (j : Fin d) (r : ℤ),
      |kv.2.inv z j - (r : ℝ) * meshRho p m P0 kv.1| ≤ 6 * delta * meshRho p m P0 kv.1

/-- Relaxed test along a branch of representatives `(k, T_v)` (`1 ≤ k ≤ r_0`) at `z`. -/
def PassesRelaxedBranch {d : ℕ} [NeZero d] (p : ℝ) (m P0 : ℕ) (delta : ℝ)
    (ω : StageSampleSpace d p m P0) (r₀ : ℕ) (branch : ℕ → Homothety d) (z : Euc d) : Prop :=
  ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkr : k ≤ r₀) → (hkm : k ≤ m) →
    enlargedSkip p m P0 delta (branch 1) z < k →
    (branch k).inv z ∈ unitCube d ∧
    bitAt d p m P0 ω ⟨k - 1, by omega⟩ ((branch k).inv z) = true

/-! ### Section 5: Discretization counts and admissibility bounds -/

/-- Upper bound `N_U` on the number of shortened trees (Equation `(13)`). -/
def countNU (d : ℕ) (p : ℝ) (m P0 deltaExp : ℕ) : ℝ :=
  (2 + ∑ k ∈ Finset.Icc 1 m,
    ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 k) ^ (-((d + 1 : ℕ) : ℤ))) ^ (stageLambda m)

/-- Total weighted tile count `M_m` across templates `1 ≤ i ≤ m`. -/
def totalTileCount (d : ℕ) (p : ℝ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 m, (i + 1) * Nat.card (Tile d p i)

/-- Upper bound `N_P(k)` on the discretization list size (Equation `(15)`). -/
def countNP (d : ℕ) (p : ℝ) (m P0 k : ℕ) : ℝ :=
  let n := momentExp p
  let ρ := meshRho p m P0 k
  (n : ℝ) ^ 2 *
    ((totalTileCount d p m : ℝ) * (4 * (1 + 4 * ρ ^ (-4 : ℤ)) ^ 2) ^ d) ^ n *
    (3 * ρ ^ (-3 : ℤ)) ^ (2 * d)

/-- Discretization error `E_k = 2^{mn} · 2 d (n + 1) ρ_k^2` (Equation `(16)`). -/
def discError (d : ℕ) (p : ℝ) (m P0 k : ℕ) : ℝ :=
  (2 : ℝ) ^ (m * momentExp p) * (2 * (d : ℝ) * ((momentExp p : ℝ) + 1)) *
    (meshRho p m P0 k) ^ 2

/-- A normalized factor tuple + box configuration at stage `m`, depth `k` (Section 5.2). -/
structure NormConfig (d : ℕ) [NeZero d] (p : ℝ) (m P0 k : ℕ) where
  r_len : ℕ
  hr_len : r_len ≤ momentExp p
  tmpl : Fin r_len → ℕ
  htmpl_ge : ∀ i, 1 ≤ tmpl i
  htmpl_le : ∀ i, tmpl i ≤ m
  depth : Fin r_len → ℕ
  hdepth_le : ∀ i, depth i ≤ tmpl i
  hdepth_act : ∀ i, tmpl i = m → depth i ≤ k
  tile : (i : Fin r_len) → Tile d p (tmpl i)
  hom : Fin r_len → Homothety d
  hact_scale : ∀ i, tmpl i = m → depth i = k →
    betaLevel p m P0 k ≤ (hom i).L ∧ (hom i).L ≤ 1
  aJ : Euc d
  bJ : Euc d
  hJQ : axisBox aJ bJ ⊆ unitCube d
  hJtile : ∀ i, axisBox aJ bJ ⊆ (tile i).image (hom i)

/-- Normalized integral `X(ω)` of a configuration `cfg` given earlier templates `prev` and
stage-`m` sample `ω`. -/
def configIntegral {d : ℕ} [NeZero d] {p : ℝ} {m P0 k : ℕ}
    (prev : (i : ℕ) → 1 ≤ i → i < m → StageRealization d p i)
    (cfg : NormConfig d p m P0 k) (ω : StageSampleSpace d p m P0) : ℝ :=
  ∫ x in axisBox cfg.aJ cfg.bJ,
    ∏ i : Fin cfg.r_len,
      if hlt : cfg.tmpl i < m then
        (cfg.hom i).pushFn ((prev (cfg.tmpl i) (cfg.htmpl_ge i) hlt).F (cfg.depth i)) x
      else
        (cfg.hom i).pushFn (densityF d p m P0 ω (cfg.depth i)) x

/-- Replace the depth-`k` slice of a stage-`m` sample `ω` by `π_k`. -/
def updateDepthSlice {d : ℕ} {p : ℝ} {m P0 : ℕ}
    (ω : StageSampleSpace d p m P0) (k : Fin m)
    (π_k : (pid : Fin (numParents d p m P0 (k.1 + 1))) →
      Equiv.Perm (Fin (wordsPerParent d p m P0 (k.1 + 1)))) :
    StageSampleSpace d p m P0 :=
  fun j => if h : j = k then h ▸ π_k else ω j

/-- Conditional expectation `E_0(X)` over the depth-`k` permutations holding all other depths fixed. -/
def condExpectAtDepth {d : ℕ} [NeZero d] {p : ℝ} {m P0 : ℕ}
    (k : Fin m) (X : StageSampleSpace d p m P0 → ℝ) (ω : StageSampleSpace d p m P0) : ℝ :=
  finExpect (fun π_k => X (updateDepthSlice ω k π_k))

/-- Single-depth active/inactive factor at depth `k` (`1 ≤ k ≤ m`) for Lemma 5.1. -/
def stepFactorAt {d : ℕ} [NeZero d] (p : ℝ) (m k P0 : ℕ)
    (T : Homothety d) (active : Bool) (baseVal : Euc d → ℝ)
    (π : (pid : Fin (numParents d p m P0 k)) → Equiv.Perm (Fin (wordsPerParent d p m P0 k)))
    (x : Euc d) : ℝ :=
  if active = true then
    let u := T.inv x
    let pid := parentIdx d p m P0 k u
    let wp := localWordAndPos d p m P0 k u
    if (oddWordOfFin8 ⟨(π pid wp.1).val % 8, Nat.mod_lt _ (by decide)⟩).1 wp.2 then
      2 * baseVal x
    else 0
  else baseVal x

/-! ### Sections 6--7: Concentric cubes, weighted truncated sums `Z` and `A` -/

/-- Concentric scaling of an open axis-parallel cube `axisCube c s` by factor `γ > 0`. -/
def concentricCube {d : ℕ} (c : Euc d) (s γ : ℝ) : Set (Euc d) :=
  axisCube (fun i => c i - ((γ - 1) / 2) * s) (γ * s)

/-- Concentric triple `3P` of a transformed tile `T(P)`. -/
def Tile.tripleImage {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ}
    (t : Tile d p m) (T : Homothety d) : Set (Euc d) :=
  let s := t.scaledSide T
  let low : Euc d :=
    if d = 1 then
      fun _ => T.b 0 + T.L * (if t.a.1 < m then bandPt p (t.a.1 + 1) else 0)
    else
      fun j => T.b j + T.L * ((if j.1 = 0 then (t.ix.1 : ℝ) else (t.iy.1 : ℝ)) * tileSide d p m t.a.1)
  concentricCube low s 3

/-- Weighted truncated density `Z(x) = ∑_{T, P: 2^a ≤ H} λ_T F_{m(T)}^T(x) 1_P(x)`. -/
def truncatedZ {d : ℕ} [NeZero d] (p : ℝ)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (F : Finset (IndexedCopy d)) (w : IndexedCopy d → ℝ) (H : ℝ) (x : Euc d) : ℝ :=
  ∑ T ∈ F, (w T / T.T.L ^ d) *
    ∑ t : Tile d p T.m,
      if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
        T.T.pushFn ((seq T.m T.hm).F T.m) x
      else 0

/-- Deterministic profile majorant `A(x) = ∑_{T, P: 2^a ≤ H} λ_T 2^a 1_{3P}(x)`. -/
def profileA {d : ℕ} [NeZero d] (p : ℝ)
    (F : Finset (IndexedCopy d)) (w : IndexedCopy d → ℝ) (H : ℝ) (x : Euc d) : ℝ :=
  ∑ T ∈ F, (w T / T.T.L ^ d) *
    ∑ t : Tile d p T.m,
      if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.tripleImage T.T then (2 : ℝ) ^ t.a.1 else 0

end HaloDisproof
