/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Core
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Construction Definitions: Dyadic Bands, Odd-Parity Words, Envelopes, Blocks, and Capacity

Formalizes all concrete objects of Sections 2--5 of the paper:
- dyadic bands `I_a`, endpoints `t_a = 2^{-⌈aq⌉}`, profile `W`, and axis-parallel tiles;
- odd-parity four-bit words `OddWord` (`|W_odd| = 8`), nested mesh scales `ρ_k = ρ_0 2^{-P_0 8^k}`,
  and the finite permutation probability space `StageSampleSpace`;
- martingale densities `F_0, ..., F_m`, retained set `R_m`, planar grid skeleton `Γ`,
  and connected envelope `Ω_m`;
- parameter blocks `B = (m, D, j)`, `2 · 4^d` block colors, closeness at depth `k`,
  parameter-cell tree energy `I(μ)` and capacity `κ(F)`, and the uniform estimates `(U)` and `(P)`. -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset
open scoped ENNReal NNReal Classical

/-! ### Section 2.1: Dyadic bands, profile `W`, and tiles -/

/-- Target volume parameter `τ = 2^{-m}`. -/
def tau (m : ℕ) : ℝ := (2 : ℝ) ^ (-(m : ℤ))

/-- Dyadic exponent `⌈a q⌉` as a natural number (for `p > 1`, `q > 1` so `⌈a q⌉ ≥ 0`). -/
def bandExp (p : ℝ) (a : ℕ) : ℕ := Int.toNat ⌈(a : ℝ) * conjExp p⌉

/-- Band boundary `t_a = 2^{-⌈a q⌉}`. -/
def bandPt (p : ℝ) (a : ℕ) : ℝ := (2 : ℝ) ^ (-(bandExp p a : ℤ))

/-- Initial mesh scale `ρ_0 = t_m`. -/
def rho0 (p : ℝ) (m : ℕ) : ℝ := bandPt p m

/-- Horizontal band interval `I_a = (t_{a+1}, t_a)` (`a < m`) and `I_m = (0, t_m)`. -/
def bandInterval (p : ℝ) (m a : ℕ) : Set ℝ :=
  if a < m then Set.Ioo (bandPt p (a + 1)) (bandPt p a) else Set.Ioo 0 (bandPt p m)

/-- Band strip of index `a` inside `Q = (0,1)^d`. -/
def bandSet (d : ℕ) [NeZero d] (p : ℝ) (m a : ℕ) : Set (Euc d) :=
  {x ∈ unitCube d | x 0 ∈ bandInterval p m a}

/-- Piecewise-constant profile `W(x) = 2^a` on band `a` (and `0` outside bands / on grid lines). -/
def profileW (d : ℕ) [NeZero d] (p : ℝ) (m : ℕ) (x : Euc d) : ℝ :=
  if h : ∃ a ≤ m, x ∈ bandSet d p m a then (2 : ℝ) ^ (Nat.find h) else 0

/-- Side length of a tile in band `a` (`I_a` width for `d = 1`, `t_{a+1}` / `t_m` for `d = 2`). -/
def tileSide (d : ℕ) (p : ℝ) (m a : ℕ) : ℝ :=
  if d = 1 then
    if a < m then bandPt p a - bandPt p (a + 1) else bandPt p m
  else
    if a < m then bandPt p (a + 1) else bandPt p m

/-- Validity predicate for a tile index `(a, ix, iy)` of template `m` in dimension `d ∈ {1, 2}`. -/
def TileValid (d : ℕ) (p : ℝ) (m : ℕ) (a : Fin (m + 1)) (ix iy : ℕ) : Prop :=
  if d = 1 then
    ix = 0 ∧ iy = 0
  else
    let s := tileSide d p m a.1
    (if a.1 < m then bandPt p (a.1 + 1) ≤ (ix : ℝ) * s ∧ ((ix : ℝ) + 1) * s ≤ bandPt p a.1
     else ix = 0) ∧
    ((iy : ℝ) + 1) * s ≤ 1

/-- Finite index type for tiles of template `m`. -/
structure Tile (d : ℕ) (p : ℝ) (m : ℕ) where
  a : Fin (m + 1)
  ix : Fin (2 ^ bandExp p m)
  iy : Fin (2 ^ bandExp p m)
  hvalid : TileValid d p m a ix.1 iy.1

instance {d : ℕ} {p : ℝ} {m : ℕ} : Finite (Tile d p m) := by
  refine Finite.of_injective
    (fun t : Tile d p m => (t.a, t.ix, t.iy)) ?_
  intro t₁ t₂ h
  cases t₁; cases t₂
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

noncomputable instance {d : ℕ} {p : ℝ} {m : ℕ} : Fintype (Tile d p m) :=
  Fintype.ofFinite (Tile d p m)

/-- Concrete open set of a tile `t` inside `Q = (0,1)^d`. -/
def Tile.toSet {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ} (t : Tile d p m) : Set (Euc d) :=
  let s := tileSide d p m t.a.1
  if d = 1 then
    bandSet d p m t.a.1
  else
    {x ∈ unitCube d |
      (t.ix.1 : ℝ) * s < x 0 ∧ x 0 < ((t.ix.1 : ℝ) + 1) * s ∧
      ∀ j : Fin d, j.1 ≠ 0 → (t.iy.1 : ℝ) * s < x j ∧ x j < ((t.iy.1 : ℝ) + 1) * s}

/-- Transformed tile `T(P)` under a homothety `T`. -/
def Tile.image {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ} (t : Tile d p m) (T : Homothety d) : Set (Euc d) :=
  T.apply '' t.toSet

/-- Side length of transformed tile `T(P)`. -/
def Tile.scaledSide {d : ℕ} {p : ℝ} {m : ℕ} (t : Tile d p m) (T : Homothety d) : ℝ :=
  T.L * tileSide d p m t.a.1

/-! ### Section 2.2: Odd-parity four-bit words and nested mesh refinement -/

/-- The 8 odd-Hamming-weight four-bit words `W_odd ⊂ {0,1}^4`. -/
def OddWord : Type :=
  {w : Fin 4 → Bool // (Finset.univ.filter (fun i : Fin 4 => w i = true)).card % 2 = 1}

/-- Explicit canonical bijection `Fin 8 → OddWord` (paired with complements `i ↔ i + 4`). -/
def oddWordOfFin8 (i : Fin 8) : OddWord :=
  match i with
  | ⟨0, _⟩ => ⟨fun j => j == 0, by decide⟩
  | ⟨1, _⟩ => ⟨fun j => j == 1, by decide⟩
  | ⟨2, _⟩ => ⟨fun j => j == 2, by decide⟩
  | ⟨3, _⟩ => ⟨fun j => j == 3, by decide⟩
  | ⟨4, _⟩ => ⟨fun j => j != 0, by decide⟩
  | ⟨5, _⟩ => ⟨fun j => j != 1, by decide⟩
  | ⟨6, _⟩ => ⟨fun j => j != 2, by decide⟩
  | ⟨7, _⟩ => ⟨fun j => j != 3, by decide⟩

/-- Tree vertex budget `Λ = (2^{m+1} + 1)^{m+1}`. -/
def stageLambda (m : ℕ) : ℕ := (2 ^ (m + 1) + 1) ^ (m + 1)

/-- Integer dyadic exponent of `ρ_k = ρ_0 2^{-P_0 8^k}` (for `k ≥ 1`) and `ρ_0 = t_m` (`k = 0`). -/
def rhoExp (p : ℝ) (m P0 k : ℕ) : ℕ :=
  if k = 0 then bandExp p m else bandExp p m + P0 * 8 ^ k

/-- Nested mesh scale `ρ_k = 2^{-rhoExp(k)}`. -/
def meshRho (p : ℝ) (m P0 k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(rhoExp p m P0 k : ℤ))

/-- Bit-refinement step `log_2(ρ_{k-1} / ρ_k)` at depth `k ≥ 1`. -/
def subdivExp (p : ℝ) (m P0 k : ℕ) : ℕ :=
  rhoExp p m P0 k - rhoExp p m P0 (k - 1)

/-- Number of depth-`(k-1)` parent cubes in `[0,1)^d`. -/
def numParents (d : ℕ) (p : ℝ) (m P0 k : ℕ) : ℕ :=
  (2 ^ rhoExp p m P0 (k - 1)) ^ d

/-- Number of four-cell words `H_k = (1/4) (ρ_{k-1} / ρ_k)^d` inside a depth-`(k-1)` parent. -/
def wordsPerParent (d : ℕ) (p : ℝ) (m P0 k : ℕ) : ℕ :=
  2 ^ (d * subdivExp p m P0 k - 2)

/-- Finite probability space of independent uniformly random balanced word permutations at stage `m`. -/
def StageSampleSpace (d : ℕ) (p : ℝ) (m P0 : ℕ) : Type :=
  (k : Fin m) → (pid : Fin (numParents d p m P0 (k.1 + 1))) →
    Equiv.Perm (Fin (wordsPerParent d p m P0 (k.1 + 1)))

instance {d : ℕ} {p : ℝ} {m P0 : ℕ} : Fintype (StageSampleSpace d p m P0) := by
  unfold StageSampleSpace
  infer_instance

/-- Grid coordinate index `⌊t · 2^e⌋` clamped to `[0, 2^e - 1]`. -/
def gridCoord (e : ℕ) (t : ℝ) : ℕ :=
  min (Int.toNat ⌊t * (2 : ℝ) ^ e⌋) (2 ^ e - 1)

/-- Parent cube index at depth `k ≥ 1` (`0 ≤ pid < numParents`). -/
def parentIdx (d : ℕ) [NeZero d] (p : ℝ) (m P0 k : ℕ) (x : Euc d) :
    Fin (numParents d p m P0 k) :=
  let e := rhoExp p m P0 (k - 1)
  let M := 2 ^ e
  if hd : d = 1 then
    ⟨gridCoord e (x 0), by
      have hpos : 0 < M := by positivity
      have hlt : gridCoord e (x 0) < M := by
        unfold gridCoord; omega
      simpa [numParents, hd, M, e] using hlt⟩
  else
    let i0 := gridCoord e (x 0)
    let i1 := if h1 : 1 < d then gridCoord e (x ⟨1, h1⟩) else 0
    ⟨(i0 * M + i1) % numParents d p m P0 k,
      Nat.mod_lt _ (by unfold numParents; positivity)⟩

/-- Local four-cell word index and bit position (`Fin 4`) inside a depth-`(k-1)` parent. -/
def localWordAndPos (d : ℕ) [NeZero d] (p : ℝ) (m P0 k : ℕ) (x : Euc d) :
    Fin (wordsPerParent d p m P0 k) × Fin 4 :=
  let ek := rhoExp p m P0 k
  let s := subdivExp p m P0 k
  let c0 := gridCoord ek (x 0) % (2 ^ s)
  if d = 1 then
    (⟨(c0 / 4) % wordsPerParent d p m P0 k,
      Nat.mod_lt _ (by unfold wordsPerParent; positivity)⟩,
     ⟨c0 % 4, Nat.mod_lt _ (by decide)⟩)
  else
    let c1 := if h1 : 1 < d then gridCoord ek (x ⟨1, h1⟩) % (2 ^ s) else 0
    let w0 := c0 / 2
    let w1 := c1 / 2
    let half := 2 ^ (s - 1)
    (⟨(w0 * half + w1) % wordsPerParent d p m P0 k,
      Nat.mod_lt _ (by unfold wordsPerParent; positivity)⟩,
     ⟨2 * (c0 % 2) + (c1 % 2), by omega⟩)

/-- Random bit `B_k(x) ∈ {false, true}` assigned at depth `k` (`1 ≤ k ≤ m`) by sample `ω`. -/
def bitAt (d : ℕ) [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) (k : Fin m) (x : Euc d) : Bool :=
  let pid := parentIdx d p m P0 (k.1 + 1) x
  let (wid, pos) := localWordAndPos d p m P0 (k.1 + 1) x
  let slot := (ω k pid wid).val % 8
  (oddWordOfFin8 ⟨slot, Nat.mod_lt _ (by decide)⟩).1 pos

/-- Martingale density sequence `F_0, F_1, ..., F_m` on `Q` (0 outside `Q` / on grid boundaries). -/
def densityF (d : ℕ) [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) : ℕ → Euc d → ℝ
  | 0, x => profileW d p m x
  | k + 1, x =>
    if hk : k < m then
      if h : ∃ a ≤ m, x ∈ bandSet d p m a then
        if k + 1 ≤ Nat.find h then
          densityF d p m P0 ω k x
        else if bitAt d p m P0 ω ⟨k, hk⟩ x then
          2 * densityF d p m P0 ω k x
        else
          0
      else
        0
    else
      densityF d p m P0 ω k x

/-- A point `x` lies off all depth-`k` grid hyperplanes (`i · ρ_k`). -/
def OffGridLines (d : ℕ) (p : ℝ) (m P0 k : ℕ) (x : Euc d) : Prop :=
  ∀ (j : Fin d) (r : ℤ), x j ≠ (r : ℝ) * meshRho p m P0 k

/-- Retained open set `R_m ⊆ Q`: interiors of retained depth-`m` cubes plus the uncut last band. -/
def retainedR (d : ℕ) [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) : Set (Euc d) :=
  {x ∈ unitCube d | OffGridLines d p m P0 m x ∧ 0 < densityF d p m P0 ω m x} ∪
    bandSet d p m m

/-- Closed nested grid skeleton `Γ ⊂ cl(Q)` in dimension `d = 2`. At depth `k ≥ 1`, adjoins
only depth-`k` child boundary segments lying in the closed depth-`(k-1)` parent cube of a
retained point `y`. -/
def planarSkeleton (p : ℝ) (m P0 : ℕ) (ω : StageSampleSpace 2 p m P0) : Set (Euc 2) :=
  {x : Euc 2 | (∀ j : Fin 2, 0 ≤ x j ∧ x j ≤ 1) ∧
    ((∃ j : Fin 2, ∃ r : ℤ, x j = (r : ℝ) * meshRho p m P0 0) ∨
     ∃ (k : ℕ), 1 ≤ k ∧ k ≤ m ∧
       (∃ j : Fin 2, ∃ r : ℤ, x j = (r : ℝ) * meshRho p m P0 k) ∧
       ∃ y ∈ unitCube 2, OffGridLines 2 p m P0 (k - 1) y ∧
         0 < densityF 2 p m P0 ω (k - 1) y ∧
         ∀ j : Fin 2,
           (gridCoord (rhoExp p m P0 (k - 1)) (y j) : ℝ) * meshRho p m P0 (k - 1) ≤ x j ∧
           x j ≤ ((gridCoord (rhoExp p m P0 (k - 1)) (y j) : ℝ) + 1) * meshRho p m P0 (k - 1))}

/-- Connected envelope `Ω_m ⊆ Q`: `R_m` on the line (`d = 1`), `R_m ∪ {z ∈ Q : dist_∞(z, Γ) < ζ}`
in the plane (`d = 2`). -/
def envelopeOmega (d : ℕ) [NeZero d] (p : ℝ) (m P0 : ℕ)
    (ω : StageSampleSpace d p m P0) (ζ : ℝ) : Set (Euc d) :=
  if hd : d = 2 then
    hd ▸ (retainedR 2 p m P0 (hd ▸ ω) ∪
      {z ∈ unitCube 2 | ∃ y ∈ planarSkeleton p m P0 (hd ▸ ω), dist z y < ζ})
  else
    retainedR d p m P0 ω

/-! ### Section 3: Deterministic Stage Realizations, Blocks, Closeness, Capacity, `(U)`, `(P)` -/

/-- A concrete deterministic stage-`m` realization (parameters `P_0 ≥ 2, δ, ζ` and permutation
sample `ω`; carries zero assumed analytic properties). Requiring `2 ≤ P_0` ensures
`ρ_{k-1} / ρ_k ≥ 2^{16} ≥ 1024` at every depth `k ≥ 1`. -/
structure StageRealization (d : ℕ) [NeZero d] (p : ℝ) (m : ℕ) where
  P0 : ℕ
  hP0 : 2 ≤ P0
  deltaExp : ℕ
  hdelta : (512 * stageLambda m : ℝ) * (2 : ℝ) ^ (-(deltaExp : ℤ)) ≤ tau m
  zeta : ℝ
  hzeta_pos : 0 < zeta
  hzeta_le : zeta ≤ min ((2 : ℝ) ^ (-(deltaExp : ℤ)) * meshRho p m P0 m)
                        (tau m ^ conjExp p * meshRho p m P0 m / 8)
  ω : StageSampleSpace d p m P0

/-- Parameter `δ = 2^{-deltaExp}` of a stage realization. -/
def StageRealization.delta {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ}
    (R : StageRealization d p m) : ℝ :=
  (2 : ℝ) ^ (-(R.deltaExp : ℤ))

/-- Density `F_s` of a stage realization. -/
def StageRealization.F {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ}
    (R : StageRealization d p m) (s : ℕ) : Euc d → ℝ :=
  densityF d p m R.P0 R.ω s

/-- Retained open set `R_m` of a stage realization. -/
def StageRealization.Rset {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ}
    (R : StageRealization d p m) : Set (Euc d) :=
  retainedR d p m R.P0 R.ω

/-- Envelope `Ω_m` of a stage realization. -/
def StageRealization.Omega {d : ℕ} [NeZero d] {p : ℝ} {m : ℕ}
    (R : StageRealization d p m) : Set (Euc d) :=
  envelopeOmega d p m R.P0 R.ω R.zeta

/-- Indexed homothety copy `(m, T)` pairing a homothety with its template index `m ≥ 1`. -/
structure IndexedCopy (d : ℕ) where
  m : ℕ
  hm : 1 ≤ m
  T : Homothety d

/-- Parameter block `B = (m, D, j)` with `D = 2^{D_exp}` and `j ∈ ℤ^d`. -/
structure Block (d : ℕ) where
  m : ℕ
  hm : 1 ≤ m
  D_exp : ℤ
  j : Fin d → ℤ

/-- Dyadic scale `D = 2^{D_exp}` of a block. -/
def Block.D {d : ℕ} (B : Block d) : ℝ := (2 : ℝ) ^ B.D_exp

/-- Block color in `ℤ/2ℤ × (ℤ/4ℤ)^d` (`2 · 4^d` colors). -/
def Block.color {d : ℕ} (B : Block d) : ZMod 2 × (Fin d → ZMod 4) :=
  (B.D_exp, fun i => B.j i)

/-- Membership of an indexed copy `T` in block `B`. -/
def InBlock {d : ℕ} (T : IndexedCopy d) (B : Block d) : Prop :=
  T.m = B.m ∧ B.D ≤ T.T.L ∧ T.T.L < 2 * B.D ∧
  ∀ i : Fin d, B.D * (B.j i : ℝ) ≤ T.T.b i ∧ T.T.b i < B.D * ((B.j i : ℝ) + 1)

/-- Closeness of two copies in the same block `B` at depth `k` (`1 ≤ k ≤ m`). -/
def IsCloseAt {d : ℕ} (p : ℝ) (P0 : ℕ) (delta : ℝ) (B : Block d) (k : ℕ)
    (T₁ T₂ : IndexedCopy d) : Prop :=
  InBlock T₁ B ∧ InBlock T₂ B ∧
  (k = 1 ∨
    ((∀ i : Fin d, |T₁.T.b i - T₂.T.b i| / B.D ≤ 4 * delta * meshRho p B.m P0 (k - 1)) ∧
     |T₁.T.L - T₂.T.L| / B.D ≤ 4 * delta * meshRho p B.m P0 (k - 1)))

/-- Normalized parameter cell coordinates at depth `k` inside block `B`. -/
def paramCellIdx {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (B : Block d) (k : ℕ)
    (T : IndexedCopy d) : (Fin d → ℤ) × ℤ :=
  let step := delta * meshRho p m P0 k
  (fun i => ⌊((T.T.b i - B.D * (B.j i : ℝ)) / B.D) / step⌋,
   ⌊(T.T.L / B.D - 1) / step⌋)

/-- Deepest common ancestor depth `r(T₁, T₂) ∈ {0, ..., m}` in the nested parameter tree of `B`. -/
def commonParamDepth {d : ℕ} (p : ℝ) (m P0 : ℕ) (delta : ℝ) (B : Block d)
    (T₁ T₂ : IndexedCopy d) : ℕ :=
  ((Finset.Icc 1 m).filter (fun k =>
    paramCellIdx p m P0 delta B k T₁ = paramCellIdx p m P0 delta B k T₂)).sup id

/-- Probability distribution predicate on a finite set `F`. -/
def IsProbOn {α : Type*} (F : Finset α) (μ : α → ℝ) : Prop :=
  (∀ x ∈ F, 0 ≤ μ x) ∧ (∑ x ∈ F, μ x = 1)

/-- Tree energy `I(μ) = ∑_{v, w ∈ F} 2^{r(v,w)} μ(v) μ(w)`. -/
def treeEnergy {α : Type*} (F : Finset α) (r : α → α → ℕ) (μ : α → ℝ) : ℝ :=
  ∑ v ∈ F, ∑ w ∈ F, (2 : ℝ) ^ (r v w) * μ v * μ w

/-- Tree capacity `κ(F) = (min_μ I(μ))⁻¹`. -/
def treeCapacity {α : Type*} (F : Finset α) (r : α → α → ℕ) : ℝ :=
  (sInf {E : ℝ | ∃ μ : α → ℝ, IsProbOn F μ ∧ E = treeEnergy F r μ})⁻¹

/-- Parameter-tree capacity `κ(F)` of a finite family `F` in block `B`. -/
def familyCap {d : ℕ} [NeZero d] (p : ℝ) (m : ℕ) (R : StageRealization d p m)
    (B : Block d) (F : Finset (IndexedCopy d)) : ℝ :=
  treeCapacity F (commonParamDepth p m R.P0 R.delta B)

/-- Error scale `ε_r = 2^{-m^2 - k}` at level `r = (m, k)`. -/
def epsLevel (m k : ℕ) : ℝ := (2 : ℝ) ^ (-((m ^ 2 + k : ℕ) : ℤ))

/-- Coarse-scale threshold `β_r = ρ_{k-1} / 64` at level `r = (m, k)`. -/
def betaLevel (p : ℝ) (m P0 k : ℕ) : ℝ := meshRho p m P0 (k - 1) / 64

/-- Union estimate `(U)` (Theorem 3.1) for a sequence of stage realizations. -/
def SatisfiesU (d : ℕ) [NeZero d] (p : ℝ)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m) : Prop :=
  ∃ C_p : ℝ, 0 < C_p ∧
    ∀ (m : ℕ) (hm : 1 ≤ m) (B : Block d), B.m = m →
      ∀ (F : Finset (IndexedCopy d)), F.Nonempty → (∀ T ∈ F, InBlock T B) →
        volume (⋃ T ∈ F, T.T.apply '' (seq m hm).Omega) ≤
          ENNReal.ofReal (C_p * B.D ^ d * familyCap p m (seq m hm) B F)

/-- An axis-parallel open box `∏_i (a_i, b_i)` in `ℝ^d`. -/
def axisBox {d : ℕ} (a b : Euc d) : Set (Euc d) :=
  Set.pi Set.univ (fun i : Fin d => Set.Ioo (a i) (b i))

/-- Product estimate `(P)` (Theorem 3.2) for a sequence of stage realizations. -/
def SatisfiesP (d : ℕ) [NeZero d] (p : ℝ)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m) : Prop :=
  ∀ (c : ZMod 2 × (Fin d → ZMod 4)) (r_len : ℕ), r_len ≤ momentExp p →
    ∀ (m k : ℕ) (hm : 1 ≤ m), 1 ≤ k → k ≤ m →
    ∀ (T : Fin r_len → IndexedCopy d) (B : Fin r_len → Block d)
      (s : Fin r_len → ℕ)
      (P : (i : Fin r_len) → Tile d p (T i).m)
      (aJ bJ : Euc d) (l : ℝ),
      0 < l →
      (∀ i, InBlock (T i) (B i) ∧ (B i).color = c) →
      (∀ i, (T i).m ≤ m) →
      (∀ i, s i ≤ (T i).m) →
      (∀ i, (T i).m = m → s i ≤ k) →
      (∀ i, l ≤ (T i).T.L) →
      (∀ j : Fin d, bJ j - aJ j ≤ l) →
      (∀ i, axisBox aJ bJ ⊆ (P i).image (T i).T) →
      (∀ i, (T i).m = m → s i = k →
        betaLevel p m (seq m hm).P0 k * (T i).T.L ≤ l) →
      (∀ i₁ i₂, i₁ ≠ i₂ → (T i₁).m = m → s i₁ = k → (T i₂).m = m → s i₂ = k →
        ∀ B₀ : Block d, B₀.m = m → ¬ IsCloseAt p (seq m hm).P0 (seq m hm).delta B₀ k (T i₁) (T i₂)) →
      ∫⁻ x in axisBox aJ bJ,
          (∏ i : Fin r_len,
            ENNReal.ofReal ((T i).T.pushFn ((seq (T i).m (T i).hm).F (s i)) x)) ≤
        (∫⁻ x in axisBox aJ bJ,
          (∏ i : Fin r_len,
            ENNReal.ofReal ((T i).T.pushFn
              ((seq (T i).m (T i).hm).F (if (T i).m = m ∧ s i = k then k - 1 else s i)) x))) +
        ENNReal.ofReal (epsLevel m k * l ^ d)

end HaloDisproof
