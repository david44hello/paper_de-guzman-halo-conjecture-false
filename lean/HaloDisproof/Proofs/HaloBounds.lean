/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Proofs.Moments
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Bases

/-! # Upper Halo Bound and Density Basis (Proposition 8.2)

Proves `prop_8_2_upper_halo_proved` (Proposition 8.2): given open prototypes
`G_m ⊆ Ω_m` (`m ≥ 1`) with `|Ω_m \ G_m| < τ_m^q / 16` for a simultaneous realization
sequence satisfying `(U)` and `(P)`, the homothecy-invariant Busemann--Feller family
`B = homothecyBasis d G` is a density basis, has restricted weak type `(p, p)`, and
satisfies the upper halo bound `φ_B(u) ≤ C_p u^p` for all `u ≥ 1`.

Imports only `HaloDisproof.Defs.*`, `HaloDisproof.Proofs.LocalAndWeights`,
`HaloDisproof.Proofs.Moments`, and targeted Mathlib modules (never `Paper/Statements.lean`). -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset
open scoped ENNReal NNReal Classical

namespace HaloBounds

open LocalWeights Moments

/-! ### Part 1: Basic Geometry, Prototype Bounds, and Busemann--Feller Basis -/

lemma retainedR_subset_envelope {d : ℕ} [NeZero d] (p : ℝ) (m : ℕ)
    (R : StageRealization d p m) :
    R.Rset ⊆ R.Omega := by
  intro x hx
  unfold StageRealization.Omega envelopeOmega
  split_ifs with hd
  · subst hd
    exact Or.inl hx
  · exact hx

lemma retainedR_subset_unitCube {d : ℕ} [NeZero d] (p : ℝ) (m : ℕ)
    (R : StageRealization d p m) :
    R.Rset ⊆ unitCube d :=
  Subset.trans (retainedR_subset_envelope p m R) (envelope_subset_unitCube p m R)

lemma homothety_enclosingCube_eq_axisCube {d : ℕ} (T : Homothety d) :
    T.enclosingCube = axisCube T.b T.L := by
  unfold Homothety.enclosingCube
  have hQ : unitCube d = axisCube (fun _ => (0 : ℝ)) 1 := by
    ext x; simp [unitCube, axisCube]
  rw [hQ, homothety_image_axisCube]
  congr 1
  · ext i; simp [Homothety.apply]
  · ring

lemma volume_enclosingCube {d : ℕ} (T : Homothety d) :
    volume T.enclosingCube = ENNReal.ofReal (T.L ^ d) := by
  rw [homothety_enclosingCube_eq_axisCube, volume_axisCube _ (le_of_lt T.hL)]

lemma dist_le_of_mem_axisCube {d : ℕ} {c : Euc d} {s : ℝ} (hs : 0 ≤ s)
    {x y : Euc d} (hx : x ∈ axisCube c s) (hy : y ∈ axisCube c s) :
    dist x y ≤ s := by
  rw [dist_pi_le_iff hs]
  intro i
  have hxi := hx i (Set.mem_univ i)
  have hyi := hy i (Set.mem_univ i)
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]

lemma isBounded_axisCube {d : ℕ} (c : Euc d) {s : ℝ} (hs : 0 ≤ s) :
    Bornology.IsBounded (axisCube c s) :=
  Metric.isBounded_iff.mpr ⟨s, fun _ hx _ hy => dist_le_of_mem_axisCube hs hx hy⟩

lemma diam_axisCube_le {d : ℕ} (c : Euc d) {s : ℝ} (hs : 0 ≤ s) :
    Metric.diam (axisCube c s) ≤ s :=
  Metric.diam_le_of_forall_dist_le hs (fun _ hx _ hy => dist_le_of_mem_axisCube hs hx hy)

lemma isBounded_enclosingCube {d : ℕ} (T : Homothety d) :
    Bornology.IsBounded T.enclosingCube := by
  rw [homothety_enclosingCube_eq_axisCube]
  exact isBounded_axisCube T.b (le_of_lt T.hL)

lemma diam_enclosingCube_le {d : ℕ} (T : Homothety d) :
    Metric.diam T.enclosingCube ≤ T.L := by
  rw [homothety_enclosingCube_eq_axisCube]
  exact diam_axisCube_le T.b (le_of_lt T.hL)

def compHomothety {d : ℕ} (T₁ T₂ : Homothety d) : Homothety d where
  b := fun i => T₁.b i + T₁.L * T₂.b i
  L := T₁.L * T₂.L
  hL := mul_pos T₁.hL T₂.hL

lemma compHomothety_apply {d : ℕ} (T₁ T₂ : Homothety d) (x : Euc d) :
    (compHomothety T₁ T₂).apply x = T₁.apply (T₂.apply x) := by
  ext i
  simp only [compHomothety, Homothety.apply]
  ring

lemma volume_prototype_ge {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (R : StageRealization d p m) {Gm : Set (Euc d)}
    (hG_loss : volume (R.Omega \ Gm) < ENNReal.ofReal (tau m ^ conjExp p / 16)) :
    ENNReal.ofReal (tau m / 2) ≤ volume Gm := by
  have htau_pos : 0 < tau m := tau_pos m
  have htau_le1 : tau m ≤ 1 := le_trans (tau_le_half hm) (by norm_num)
  have hq_gt1 : 1 < conjExp p := conjExp_gt_one hp
  have hpow_le : tau m ^ conjExp p ≤ tau m := by
    calc tau m ^ conjExp p ≤ tau m ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge htau_pos htau_le1 (le_of_lt hq_gt1)
      _ = tau m := Real.rpow_one _
  have hloss_le : volume (R.Omega \ Gm) ≤ ENNReal.ofReal (tau m / 16) :=
    (le_of_lt hG_loss).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hR_ge : ENNReal.ofReal (tau m) ≤ volume R.Rset :=
    (volume_retainedR_bounds hd hp (by linarith [R.hP0]) R.ω).1
  have hR_sub : R.Rset ⊆ Gm ∪ (R.Omega \ Gm) := by
    intro x hx
    by_cases h : x ∈ Gm
    · exact Or.inl h
    · exact Or.inr ⟨retainedR_subset_envelope p m R hx, h⟩
  have hsum : ENNReal.ofReal (tau m) ≤ volume Gm + ENNReal.ofReal (tau m / 16) := by
    calc ENNReal.ofReal (tau m) ≤ volume R.Rset := hR_ge
      _ ≤ volume (Gm ∪ (R.Omega \ Gm)) := measure_mono hR_sub
      _ ≤ volume Gm + volume (R.Omega \ Gm) := measure_union_le _ _
      _ ≤ volume Gm + ENNReal.ofReal (tau m / 16) := add_le_add le_rfl hloss_le
  have hsplit : ENNReal.ofReal (15 / 16 * tau m) + ENNReal.ofReal (tau m / 16) =
      ENNReal.ofReal (tau m) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have h15 : ENNReal.ofReal (15 / 16 * tau m) ≤ volume Gm := by
    rw [← hsplit] at hsum
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans h15

lemma prototype_nonempty {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m)
    (R : StageRealization d p m) {Gm : Set (Euc d)}
    (hG_loss : volume (R.Omega \ Gm) < ENNReal.ofReal (tau m ^ conjExp p / 16)) :
    Gm.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hge := volume_prototype_ge hd hp hm R hG_loss
  rw [hne, measure_empty] at hge
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (tau m / 2) :=
    ENNReal.ofReal_pos.mpr (by have := tau_pos m; linarith)
  exact not_lt_of_ge hge hpos

lemma isHomothecyInvariantBFBasis_of_prototypes
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2)
    (p : ℝ) (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (G : ℕ → Set (Euc d))
    (hG_open : ∀ m, 1 ≤ m → IsOpen (G m))
    (hG_sub : ∀ m (hm : 1 ≤ m), G m ⊆ (seq m hm).Omega)
    (hG_loss : ∀ m (hm : 1 ≤ m),
      volume ((seq m hm).Omega \ G m) < ENNReal.ofReal (tau m ^ conjExp p / 16)) :
    IsHomothecyInvariantBFBasis d (homothecyBasis d G) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro R ⟨m, T, hm, rfl⟩
    refine ⟨homothety_isOpenMap_apply T _ (hG_open m hm), ?_, ?_⟩
    · have hsub : T.apply '' G m ⊆ T.enclosingCube :=
        Set.image_mono (Subset.trans (hG_sub m hm) (envelope_subset_unitCube p m (seq m hm)))
      exact (isBounded_enclosingCube T).subset hsub
    · exact (prototype_nonempty hd hp hm (seq m hm) (hG_loss m hm)).image T.apply
  · rintro R ⟨m, T, hm, rfl⟩ T'
    refine ⟨m, compHomothety T' T, hm, ?_⟩
    ext z
    simp only [Set.mem_image, compHomothety_apply]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨T.apply x, ⟨x, hx, rfl⟩, rfl⟩
  · intro z δ hδ
    obtain ⟨y₀, hy₀⟩ := prototype_nonempty hd hp le_rfl (seq 1 le_rfl) (hG_loss 1 le_rfl)
    let L : ℝ := δ / 2
    have hL : 0 < L := by positivity
    let T : Homothety d := ⟨fun i => z i - L * y₀ i, L, hL⟩
    refine ⟨T.apply '' G 1, ⟨1, T, le_rfl, rfl⟩, ?_, ?_⟩
    · refine ⟨y₀, hy₀, ?_⟩
      ext i
      simp only [T, Homothety.apply]
      ring
    · have hsub : T.apply '' G 1 ⊆ T.enclosingCube :=
        Set.image_mono (Subset.trans (hG_sub 1 le_rfl) (envelope_subset_unitCube p 1 (seq 1 le_rfl)))
      have hdiam : Metric.diam (T.apply '' G 1) ≤ Metric.diam T.enclosingCube :=
        Metric.diam_mono hsub (isBounded_enclosingCube T)
      have hle : Metric.diam T.enclosingCube ≤ δ / 2 := diam_enclosingCube_le T
      linarith

/-! ### Part 2: Canonical Block Assignment and High-Band / Low-Tile Estimates -/

/-- Canonical parameter block `B(T)` containing an indexed copy `T`. -/
def canonicalBlock {d : ℕ} (T : IndexedCopy d) : Block d where
  m := T.m
  hm := T.hm
  D_exp := ⌊Real.logb 2 T.T.L⌋
  j := fun i => ⌊T.T.b i / (2 : ℝ) ^ ⌊Real.logb 2 T.T.L⌋⌋

lemma inBlock_canonicalBlock {d : ℕ} (T : IndexedCopy d) :
    InBlock T (canonicalBlock T) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [canonicalBlock, Block.D]
    have hle : ((⌊Real.logb 2 T.T.L⌋ : ℤ) : ℝ) ≤ Real.logb 2 T.T.L := Int.floor_le _
    calc (2 : ℝ) ^ (⌊Real.logb 2 T.T.L⌋ : ℤ)
        = (2 : ℝ) ^ ((⌊Real.logb 2 T.T.L⌋ : ℤ) : ℝ) := (Real.rpow_intCast 2 _).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 T.T.L) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = T.T.L := Real.rpow_logb (by norm_num) (by norm_num) T.T.hL
  · simp only [canonicalBlock, Block.D]
    have hlt : Real.logb 2 T.T.L < ((⌊Real.logb 2 T.T.L⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    calc T.T.L = (2 : ℝ) ^ (Real.logb 2 T.T.L) := (Real.rpow_logb (by norm_num) (by norm_num) T.T.hL).symm
      _ < (2 : ℝ) ^ (((⌊Real.logb 2 T.T.L⌋ : ℤ) : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
      _ = (2 : ℝ) ^ ((⌊Real.logb 2 T.T.L⌋ : ℤ) : ℝ) * (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add (by norm_num) _ _
      _ = 2 * (2 : ℝ) ^ (⌊Real.logb 2 T.T.L⌋ : ℤ) := by
          rw [Real.rpow_intCast, Real.rpow_one, mul_comm]
  · intro i
    simp only [canonicalBlock, Block.D]
    set D : ℝ := (2 : ℝ) ^ ⌊Real.logb 2 T.T.L⌋
    have hD_pos : 0 < D := by positivity
    have h1 : (⌊T.T.b i / D⌋ : ℝ) ≤ T.T.b i / D := Int.floor_le _
    have h2 : T.T.b i / D < (⌊T.T.b i / D⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    constructor
    · have := (le_div_iff₀ hD_pos).mp h1
      linarith
    · have := (div_lt_iff₀ hD_pos).mp h2
      linarith

/-- Volume of `R_m ∩ bandSet a` is bounded by `τ_m · 2^{-a(q-1)}`. -/
lemma volume_retainedR_inter_bandSet_le {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m P0 a : ℕ} (hP0 : 1 ≤ P0) (ham : a ≤ m)
    (ω : StageSampleSpace d p m P0) :
    volume (retainedR d p m P0 ω ∩ bandSet d p m a) ≤
      ENNReal.ofReal (tau m * (2 : ℝ) ^ (-((a : ℝ) * (conjExp p - 1)))) := by
  have hsub : bandSet d p m a ⊆ unitCube d := fun _ hx => hx.1
  have haligned : ∀ idx : Fin d → Fin (2 ^ bandExp p m),
      (dyadicCell d (bandExp p m) (fun j => (idx j).1) ∩ bandSet d p m a).Nonempty →
      dyadicCell d (bandExp p m) (fun j => (idx j).1) ⊆ bandSet d p m a := by
    intro idx ⟨x, hxcell, hxband⟩
    obtain ⟨a', ha'm, hcell_sub⟩ := band_of_dyadicCell_rho0 hp (fun j => (idx j).1) (fun j => (idx j).2)
    have hxband' : x ∈ bandSet d p m a' := hcell_sub hxcell
    have ha_eq : a' = a := by
      by_contra hne
      exact Set.disjoint_left.mp (bandSet_disjoint hp ha'm ham hne) hxband' hxband
    exact ha_eq ▸ hcell_sub
  rw [volume_retainedR_inter hp ω (measurableSet_bandSet p m a) hsub,
      lintegral_densityF_m_eq_W_on_aligned hd hp hP0 ω _ hsub haligned]
  have hW_eq : ∫⁻ x in bandSet d p m a, ENNReal.ofReal (profileW d p m x) ∂volume =
      ENNReal.ofReal ((2 : ℝ) ^ a) * volume (bandSet d p m a) := by
    have hcongr : ∫⁻ x in bandSet d p m a, ENNReal.ofReal (profileW d p m x) ∂volume =
        ∫⁻ _ in bandSet d p m a, ENNReal.ofReal ((2 : ℝ) ^ a) ∂volume :=
      setLIntegral_congr_fun (measurableSet_bandSet p m a) fun x hx => by
        have := densityF_on_band_le hp (P0 := 1) (fun _ _ => Equiv.refl _) ham hx 0 (Nat.zero_le a)
        simp only [densityF] at this
        exact congrArg ENNReal.ofReal this
    rw [hcongr, setLIntegral_const]
  rw [hW_eq, volume_bandSet hp ham]
  have hvol_le : (if a < m then bandPt p a - bandPt p (a + 1) else bandPt p m) ≤
      (2 : ℝ) ^ (-((a : ℝ) * conjExp p)) := by
    have hpt_le : (if a < m then bandPt p a - bandPt p (a + 1) else bandPt p m) ≤ bandPt p a := by
      split_ifs with hlt
      · linarith [bandPt_pos p (a + 1)]
      · have hae : a = m := by omega
        subst hae; exact le_rfl
    exact hpt_le.trans (bandPt_le_rpow hp a)
  calc ENNReal.ofReal (tau m) * (ENNReal.ofReal ((2 : ℝ) ^ a) *
        ENNReal.ofReal (if a < m then bandPt p a - bandPt p (a + 1) else bandPt p m))
      ≤ ENNReal.ofReal (tau m) * (ENNReal.ofReal ((2 : ℝ) ^ a) *
        ENNReal.ofReal ((2 : ℝ) ^ (-((a : ℝ) * conjExp p)))) := by gcongr
    _ = ENNReal.ofReal (tau m * ((2 : ℝ) ^ a * (2 : ℝ) ^ (-((a : ℝ) * conjExp p)))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (le_of_lt (tau_pos m))]
    _ = ENNReal.ofReal (tau m * (2 : ℝ) ^ (-((a : ℝ) * (conjExp p - 1)))) := by
        congr 2
        rw [← Real.rpow_natCast (2 : ℝ) a, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring

/-- Tail volume of `R_m` on high bands `{a ≤ m : H < 2^a}`. -/
lemma volume_retainedR_highBands_le {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m P0 : ℕ} (hP0 : 1 ≤ P0)
    (ω : StageSampleSpace d p m P0) {H : ℝ} (hH : 0 < H) :
    let γ : ℝ := 1 - (2 : ℝ) ^ (-(conjExp p - 1))
    volume (retainedR d p m P0 ω ∩
      ⋃ a ∈ (Finset.range (m + 1)).filter (fun a => H < (2 : ℝ) ^ a), bandSet d p m a) ≤
      ENNReal.ofReal (tau m * H ^ (-(conjExp p - 1)) / γ) := by
  intro γ
  have hq_gt1 : 1 < conjExp p := conjExp_gt_one hp
  have hq1_pos : 0 < conjExp p - 1 := by linarith
  set r : ℝ := (2 : ℝ) ^ (-(conjExp p - 1))
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by
    calc (2 : ℝ) ^ (-(conjExp p - 1)) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero _
  have hγ_pos : 0 < γ := by simp only [γ]; linarith
  set highSet := (Finset.range (m + 1)).filter (fun a => H < (2 : ℝ) ^ a)
  by_cases hne : highSet.Nonempty
  · let a₀ : ℕ := highSet.min' hne
    have ha₀_mem : a₀ ∈ highSet := Finset.min'_mem highSet hne
    have ha₀_gt : H < (2 : ℝ) ^ a₀ := (Finset.mem_filter.mp ha₀_mem).2
    have hsub : retainedR d p m P0 ω ∩ ⋃ a ∈ highSet, bandSet d p m a =
        ⋃ a ∈ highSet, (retainedR d p m P0 ω ∩ bandSet d p m a) := by
      ext x; simp
    rw [hsub]
    have hsum_le : volume (⋃ a ∈ highSet, (retainedR d p m P0 ω ∩ bandSet d p m a)) ≤
        ∑ a ∈ highSet, ENNReal.ofReal (tau m * (2 : ℝ) ^ (-((a : ℝ) * (conjExp p - 1)))) := by
      calc volume (⋃ a ∈ highSet, (retainedR d p m P0 ω ∩ bandSet d p m a))
          ≤ ∑ a ∈ highSet, volume (retainedR d p m P0 ω ∩ bandSet d p m a) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ a ∈ highSet, ENNReal.ofReal (tau m * (2 : ℝ) ^ (-((a : ℝ) * (conjExp p - 1)))) :=
            Finset.sum_le_sum fun a ha =>
              volume_retainedR_inter_bandSet_le hd hp hP0
                (Finset.mem_range_succ_iff.mp (Finset.mem_filter.mp ha).1) ω
    refine hsum_le.trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by have := tau_pos m; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have ha₀_rpow : (2 : ℝ) ^ (-((a₀ : ℝ) * (conjExp p - 1))) ≤ H ^ (-(conjExp p - 1)) := by
      have h1 : (2 : ℝ) ^ (-((a₀ : ℝ) * (conjExp p - 1))) = ((2 : ℝ) ^ a₀) ^ (-(conjExp p - 1)) := by
        rw [← Real.rpow_natCast (2 : ℝ) a₀, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [h1]
      exact Real.rpow_le_rpow_of_nonpos hH (le_of_lt ha₀_gt) (by linarith)
    have hterm_eq : ∀ a ∈ highSet,
        (2 : ℝ) ^ (-((a : ℝ) * (conjExp p - 1))) =
          (2 : ℝ) ^ (-((a₀ : ℝ) * (conjExp p - 1))) * r ^ (a - a₀) := by
      intro a ha
      have hle : a₀ ≤ a := Finset.min'_le highSet a ha
      have hcast : (a : ℝ) = (a₀ : ℝ) + ((a - a₀ : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le hle).symm
      rw [hcast, show r ^ (a - a₀) = (2 : ℝ) ^ (-(((a - a₀ : ℕ) : ℝ) * (conjExp p - 1))) by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hgeom : ∑ a ∈ highSet, r ^ (a - a₀) ≤ 1 / γ := by
      have hinj : Set.InjOn (fun a => a - a₀) (highSet : Set ℕ) := by
        intro a₁ ha₁ a₂ ha₂ heq
        dsimp only at heq
        have h1 : a₀ ≤ a₁ := Finset.min'_le highSet a₁ ha₁
        have h2 : a₀ ≤ a₂ := Finset.min'_le highSet a₂ ha₂
        omega
      have himg_sub : highSet.image (fun a => a - a₀) ⊆ Finset.range (m + 1) := by
        intro k hk
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
        have ham := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        exact Finset.mem_range.mpr (by omega)
      calc ∑ a ∈ highSet, r ^ (a - a₀)
          = ∑ k ∈ highSet.image (fun a => a - a₀), r ^ k :=
            (Finset.sum_image (fun a₁ ha₁ a₂ ha₂ heq => hinj ha₁ ha₂ heq)).symm
        _ ≤ ∑ k ∈ Finset.range (m + 1), r ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => pow_nonneg (le_of_lt hr_pos) _)
        _ = (1 - r ^ (m + 1)) / (1 - r) := by
            rw [geom_sum_eq (ne_of_lt hr_lt1)]
            have hne1 : 1 - r ≠ 0 := by linarith
            have hne2 : r - 1 ≠ 0 := by linarith
            field_simp; ring
        _ ≤ 1 / γ := by
            have h1 : 1 - r ^ (m + 1) ≤ 1 := by linarith [pow_nonneg (le_of_lt hr_pos) (m + 1)]
            have hγeq : γ = 1 - r := rfl
            rw [hγeq]
            exact div_le_div_of_nonneg_right h1 (by linarith)
    calc ∑ a ∈ highSet, tau m * (2 : ℝ) ^ (-((a : ℝ) * (conjExp p - 1)))
        = tau m * (2 : ℝ) ^ (-((a₀ : ℝ) * (conjExp p - 1))) * ∑ a ∈ highSet, r ^ (a - a₀) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a ha
          rw [hterm_eq a ha]; ring
      _ ≤ tau m * H ^ (-(conjExp p - 1)) * (1 / γ) := by
          have htau_pos := tau_pos m
          have h2 : 0 ≤ tau m * H ^ (-(conjExp p - 1)) := by positivity
          have h3 : tau m * (2 : ℝ) ^ (-((a₀ : ℝ) * (conjExp p - 1))) ≤
              tau m * H ^ (-(conjExp p - 1)) := mul_le_mul_of_nonneg_left ha₀_rpow (le_of_lt htau_pos)
          have h4 : 0 ≤ ∑ a ∈ highSet, r ^ (a - a₀) :=
            Finset.sum_nonneg fun _ _ => pow_nonneg (le_of_lt hr_pos) _
          exact (mul_le_mul_of_nonneg_right h3 h4).trans (mul_le_mul_of_nonneg_left hgeom h2)
      _ = tau m * H ^ (-(conjExp p - 1)) / γ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : retainedR d p m P0 ω ∩ ⋃ a ∈ highSet, bandSet d p m a = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      intro _ a ha
      rw [hne] at ha
      exact (Finset.notMem_empty a ha).elim
    rw [h0, measure_empty]
    exact zero_le

/-- Every point of `bandSet d p m a` that is off depth-`0` grid lines lies in some tile of band `a`. -/
lemma exists_tile_of_mem_bandSet_offGrid {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m P0 a : ℕ} (ham : a ≤ m)
    {x : Euc d} (hx : x ∈ bandSet d p m a) (hoff : OffGridLines d p m P0 0 x) :
    ∃ t : Tile d p m, t.a.1 = a ∧ x ∈ t.toSet := by
  have h2bm_pos : 0 < 2 ^ bandExp p m := by positivity
  rcases hd with rfl | rfl
  · refine ⟨⟨⟨a, Nat.lt_succ_of_le ham⟩, ⟨0, h2bm_pos⟩, ⟨0, h2bm_pos⟩, by simp [TileValid]⟩, rfl, ?_⟩
    simpa [Tile.toSet] using hx
  · set s : ℝ := tileSide 2 p m a
    have hs_pos : 0 < s := tileSide_pos hp m a
    -- Determine dyadic exponent `e ≤ bandExp p m` such that `s = 2^{-e}`.
    let e : ℕ := if a < m then bandExp p (a + 1) else bandExp p m
    have he_le : e ≤ bandExp p m := by
      dsimp only [e]; split_ifs with hlt
      · exact bandExp_mono hp (by omega)
      · exact le_rfl
    have hs_eq : s = (2 : ℝ) ^ (-(e : ℤ)) := by
      dsimp only [s, e, tileSide, bandPt]
      simp only [OfNat.ofNat_ne_one, ↓reduceIte]
      split_ifs <;> rfl
    have hnot_mult : ∀ (j : Fin 2) (r : ℤ), x j ≠ (r : ℝ) * s := by
      intro j r heq
      have hmul : s = ((2 ^ (bandExp p m - e) : ℕ) : ℝ) * meshRho p m P0 0 := by
        rw [hs_eq]
        unfold meshRho
        rw [rhoExp_zero, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      apply hoff j (r * (2 ^ (bandExp p m - e) : ℕ))
      rw [heq, hmul]; push_cast; ring
    have hxQ : x ∈ unitCube 2 := hx.1
    have hx0_pos : 0 < x 0 := (hxQ 0 (Set.mem_univ _)).1
    have hx0_lt1 : x 0 < 1 := (hxQ 0 (Set.mem_univ _)).2
    have hx1_pos : 0 < x 1 := (hxQ 1 (Set.mem_univ _)).1
    have hx1_lt1 : x 1 < 1 := (hxQ 1 (Set.mem_univ _)).2
    have hinv_s : (2 : ℝ) ^ e * s = 1 := by
      rw [hs_eq, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    have h2e_le : (2 : ℕ) ^ e ≤ 2 ^ bandExp p m := Nat.pow_le_pow_right (by norm_num) he_le
    -- Define `ix` and `iy` as floors of `x 0 / s` and `x 1 / s`.
    let ix_z : ℤ := ⌊x 0 / s⌋
    let iy_z : ℤ := ⌊x 1 / s⌋
    have hix_nn : 0 ≤ ix_z := Int.floor_nonneg.mpr (div_nonneg (le_of_lt hx0_pos) (le_of_lt hs_pos))
    have hiy_nn : 0 ≤ iy_z := Int.floor_nonneg.mpr (div_nonneg (le_of_lt hx1_pos) (le_of_lt hs_pos))
    let ix : ℕ := ix_z.toNat
    let iy : ℕ := iy_z.toNat
    have hix_cast : (ix : ℝ) = (ix_z : ℝ) := by
      dsimp only [ix]; exact_mod_cast Int.toNat_of_nonneg hix_nn
    have hiy_cast : (iy : ℝ) = (iy_z : ℝ) := by
      dsimp only [iy]; exact_mod_cast Int.toNat_of_nonneg hiy_nn
    have hix_lt_x0 : (ix : ℝ) * s < x 0 := by
      have hle : (ix : ℝ) * s ≤ x 0 := by
        rw [hix_cast]; exact (le_div_iff₀ hs_pos).mp (Int.floor_le _)
      exact lt_of_le_of_ne hle (fun heq => hnot_mult 0 ix heq.symm)
    have hx0_lt_ix : x 0 < ((ix : ℝ) + 1) * s := by
      rw [hix_cast]; exact (div_lt_iff₀ hs_pos).mp (Int.lt_floor_add_one _)
    have hiy_lt_x1 : (iy : ℝ) * s < x 1 := by
      have hle : (iy : ℝ) * s ≤ x 1 := by
        rw [hiy_cast]; exact (le_div_iff₀ hs_pos).mp (Int.floor_le _)
      exact lt_of_le_of_ne hle (fun heq => hnot_mult 1 iy heq.symm)
    have hx1_lt_iy : x 1 < ((iy : ℝ) + 1) * s := by
      rw [hiy_cast]; exact (div_lt_iff₀ hs_pos).mp (Int.lt_floor_add_one _)
    have hiy_lt_2e : iy < 2 ^ e := by
      have h1 : (iy : ℝ) < (2 : ℝ) ^ e := by
        have : (iy : ℝ) * s < (2 : ℝ) ^ e * s := by linarith
        exact lt_of_mul_lt_mul_right this (le_of_lt hs_pos)
      exact_mod_cast h1
    have hix_lt_2e : ix < 2 ^ e := by
      have h1 : (ix : ℝ) < (2 : ℝ) ^ e := by
        have : (ix : ℝ) * s < (2 : ℝ) ^ e * s := by linarith
        exact lt_of_mul_lt_mul_right this (le_of_lt hs_pos)
      exact_mod_cast h1
    have hiy_valid : ((iy : ℝ) + 1) * s ≤ 1 := by
      have h1 : ((iy : ℝ) + 1) ≤ (2 : ℝ) ^ e := by exact_mod_cast (show iy + 1 ≤ 2 ^ e by omega)
      calc ((iy : ℝ) + 1) * s ≤ (2 : ℝ) ^ e * s := by gcongr
        _ = 1 := hinv_s
    have hix_valid :
        if a < m then bandPt p (a + 1) ≤ (ix : ℝ) * s ∧ ((ix : ℝ) + 1) * s ≤ bandPt p a
        else ix = 0 := by
      have hx0_band := hx.2
      unfold bandInterval at hx0_band
      split_ifs with hlt
      · simp only [hlt, ↓reduceIte] at hx0_band
        have hs_eq' : s = bandPt p (a + 1) := by simp [s, tileSide, hlt]
        have hix_ge1 : (1 : ℝ) ≤ (ix : ℝ) := by
          have : (1 : ℝ) ≤ x 0 / s := (one_le_div hs_pos).mpr (by rw [hs_eq']; exact le_of_lt hx0_band.1)
          rw [hix_cast]
          have : (1 : ℤ) ≤ ⌊x 0 / s⌋ := Int.le_floor.mpr (by exact_mod_cast this)
          exact_mod_cast this
        have hba_div : bandPt p a / s = ((2 ^ (bandExp p (a + 1) - bandExp p a) : ℕ) : ℝ) := by
          rw [hs_eq', div_eq_iff (ne_of_gt (bandPt_pos p (a + 1)))]
          unfold bandPt
          rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1
          have hle_exp : bandExp p a ≤ bandExp p (a + 1) := bandExp_mono hp (Nat.le_succ a)
          omega
        have hix_le : (ix : ℝ) + 1 ≤ bandPt p a / s := by
          have hlt_div : x 0 / s < ((2 ^ (bandExp p (a + 1) - bandExp p a) : ℕ) : ℝ) := by
            rw [← hba_div]; exact (div_lt_div_iff_of_pos_right hs_pos).mpr hx0_band.2
          have hfl_lt : ix_z < (2 ^ (bandExp p (a + 1) - bandExp p a) : ℕ) :=
            Int.floor_lt.mpr (by exact_mod_cast hlt_div)
          have hfl_le : ix_z + 1 ≤ (2 ^ (bandExp p (a + 1) - bandExp p a) : ℕ) := by omega
          rw [hix_cast, hba_div]
          exact_mod_cast hfl_le
        constructor
        · rw [← hs_eq']; nlinarith
        · exact (le_div_iff₀ hs_pos).mp hix_le
      · simp only [hlt, ↓reduceIte] at hx0_band
        have hs_eq' : s = bandPt p m := by simp [s, tileSide, hlt]
        have hlt1 : x 0 / s < 1 := (div_lt_one hs_pos).mpr (by rw [hs_eq']; exact hx0_band.2)
        have hfl0 : ix_z = 0 := Int.floor_eq_iff.mpr ⟨by simp [div_nonneg (le_of_lt hx0_pos) (le_of_lt hs_pos)], by simp; linarith⟩
        dsimp only [ix]; rw [hfl0]; rfl
    refine ⟨⟨⟨a, Nat.lt_succ_of_le ham⟩, ⟨ix, lt_of_lt_of_le hix_lt_2e h2e_le⟩,
      ⟨iy, lt_of_lt_of_le hiy_lt_2e h2e_le⟩, ?_⟩, rfl, ?_⟩
    · simp only [TileValid, OfNat.ofNat_ne_one, ↓reduceIte]
      exact ⟨hix_valid, hiy_valid⟩
    · simp only [Tile.toSet, OfNat.ofNat_ne_one, ↓reduceIte, Set.mem_ofPred_eq]
      refine ⟨hxQ, hix_lt_x0, hx0_lt_ix, fun j hj => ?_⟩
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      exact ⟨hiy_lt_x1, hx1_lt_iy⟩

/-- On `R_m`, `F_m(u) = 2^m` at every point off depth-`m` grid lines. -/
lemma densityF_eq_two_pow_on_retainedR_offGrid {d : ℕ} [NeZero d]
    {p : ℝ} (hp : 1 < p) {m P0 : ℕ} (ω : StageSampleSpace d p m P0)
    {u : Euc d} (huR : u ∈ retainedR d p m P0 ω) (hoff : OffGridLines d p m P0 m u) :
    densityF d p m P0 ω m u = (2 : ℝ) ^ m := by
  have huQ : u ∈ unitCube d := by
    rcases huR with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have hoff0 : ∀ (j : Fin d) (r : ℤ), u j ≠ (r : ℝ) * (2 : ℝ) ^ (-(bandExp p m : ℤ)) := by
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
  obtain ⟨idx0, hidx0⟩ := mem_dyadicCell_of_offGrid (bandExp p m) huQ hoff0
  obtain ⟨a, ham, hband⟩ := band_of_dyadicCell_rho0 hp (fun j => (idx0 j).1) (fun j => (idx0 j).2)
  have hmem_a : u ∈ bandSet d p m a := hband hidx0
  rcases densityF_zero_or_pow hp ω ham hmem_a m le_rfl with h0 | hpow
  · exfalso
    rcases huR with ⟨_, _, hpos⟩ | hbm
    · linarith
    · have ha_eq : a = m := by
        by_contra hne
        exact Set.disjoint_left.mp (bandSet_disjoint hp ham le_rfl hne) hmem_a hbm
      have hge := densityF_on_band_le hp ω le_rfl (ha_eq ▸ hmem_a) m le_rfl
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      linarith
  · rw [Nat.max_eq_right ham] at hpow
    exact hpow

/-- Almost every point of `R_m` lies in either a high band (`2^a > H`) or a low tile (`2^a ≤ H`). -/
lemma volume_retainedR_diff_high_low_eq_zero {d : ℕ} [NeZero d] (hd : d = 1 ∨ d = 2)
    {p : ℝ} (hp : 1 < p) {m P0 : ℕ} (ω : StageSampleSpace d p m P0) (H : ℝ) :
    volume (retainedR d p m P0 ω \
      ((⋃ a ∈ (Finset.range (m + 1)).filter (fun a => H < (2 : ℝ) ^ a), bandSet d p m a) ∪
       (⋃ t ∈ Finset.univ.filter (fun t : Tile d p m => (2 : ℝ) ^ t.a.1 ≤ H), t.toSet))) = 0 := by
  have hsub : retainedR d p m P0 ω \
      ((⋃ a ∈ (Finset.range (m + 1)).filter (fun a => H < (2 : ℝ) ^ a), bandSet d p m a) ∪
       (⋃ t ∈ Finset.univ.filter (fun t : Tile d p m => (2 : ℝ) ^ t.a.1 ≤ H), t.toSet)) ⊆
      {x : Euc d | ¬ OffGridLines d p m P0 0 x} := by
    intro x ⟨hxR, hxNot⟩
    by_contra hoff
    have hoff0 : OffGridLines d p m P0 0 x := by simpa using hoff
    have hxQ : x ∈ unitCube d := by
      rcases hxR with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have hoff' : ∀ (j : Fin d) (r : ℤ), x j ≠ (r : ℝ) * (2 : ℝ) ^ (-(bandExp p m : ℤ)) := by
      simpa [OffGridLines, meshRho, rhoExp_zero] using hoff0
    obtain ⟨idx0, hidx0⟩ := mem_dyadicCell_of_offGrid (bandExp p m) hxQ hoff'
    obtain ⟨a, ham, hband⟩ := band_of_dyadicCell_rho0 hp (fun j => (idx0 j).1) (fun j => (idx0 j).2)
    have hx_a : x ∈ bandSet d p m a := hband hidx0
    apply hxNot
    by_cases hgt : H < (2 : ℝ) ^ a
    · exact Or.inl (Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_range_succ_iff.mpr ham, hgt⟩) hx_a)
    · push Not at hgt
      obtain ⟨t, hta, hxt⟩ := exists_tile_of_mem_bandSet_offGrid hd hp ham hx_a hoff0
      exact Or.inr (Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hta.symm ▸ hgt⟩) hxt)
  exact measure_mono_null hsub (volume_not_offGridLines d p m P0 0)

/-! ### Part 3: Finite-Subfamily Restricted Weak Type Bound -/

lemma lintegral_indicator_abs_eq_volume_inter {d : ℕ} {E R : Set (Euc d)}
    (hE : MeasurableSet E) (hR : MeasurableSet R) :
    ∫⁻ x in R, ENNReal.ofReal |(E.indicator (fun _ => (1 : ℝ))) x| ∂volume =
      volume (E ∩ R) := by
  have hfun : (fun x => ENNReal.ofReal |(E.indicator (fun _ => (1 : ℝ))) x|) = E.indicator 1 := by
    ext x
    by_cases hx : x ∈ E <;> simp [hx]
  rw [hfun, ← lintegral_indicator hR, ← lintegral_indicator_one (hE.inter hR)]
  congr 1; ext x
  by_cases hxR : x ∈ R <;> by_cases hxE : x ∈ E <;> simp [hxR, hxE]

/-- Collar subfamily bound using `HL.weakType11`. -/
lemma collar_subfamily_bound
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2)
    (HL : HardyLittlewoodCubeBounds d)
    (p : ℝ) (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (G : ℕ → Set (Euc d))
    (hG_sub : ∀ m (hm : 1 ≤ m), G m ⊆ (seq m hm).Omega) :
    ∃ C_col : ℝ, 0 < C_col ∧
      ∀ (E : Set (Euc d)), MeasurableSet E →
        ∀ (α : ℝ), 0 < α →
          ∀ (F : Finset (IndexedCopy d)),
            (∀ T ∈ F, ENNReal.ofReal (α * tau T.m / 4 * T.T.L ^ d) <
              volume (E ∩ T.T.apply '' ((seq T.m T.hm).Omega \ (seq T.m T.hm).Rset))) →
            volume (⋃ T ∈ F, T.T.apply '' G T.m) ≤
              ENNReal.ofReal (C_col * α ^ (-p)) * volume E := by
  obtain ⟨K_HL, hK_pos, hHL11⟩ := HL.weakType11
  refine ⟨K_HL * (4 : ℝ) ^ p, by positivity, ?_⟩
  intro E hE_meas α hα_pos F hF
  have hsub : (⋃ T ∈ F, T.T.apply '' G T.m) ⊆
      {z : Euc d | ENNReal.ofReal ((α / 4) ^ p) < cubeMaxOp d (E.indicator 1) z} := by
    intro z hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    obtain ⟨T, hTF, hzT⟩ := hz
    have hT := hF T hTF
    -- Step 1: Compare collar volume to deduce `α / 4 < τ^{q-1}`.
    have hcol_le : volume (E ∩ T.T.apply '' ((seq T.m T.hm).Omega \ (seq T.m T.hm).Rset)) ≤
        ENNReal.ofReal (T.T.L ^ d * tau T.m ^ conjExp p) := by
      calc volume (E ∩ T.T.apply '' ((seq T.m T.hm).Omega \ (seq T.m T.hm).Rset))
          ≤ volume (T.T.apply '' ((seq T.m T.hm).Omega \ (seq T.m T.hm).Rset)) :=
            measure_mono Set.inter_subset_right
        _ = ENNReal.ofReal (T.T.L ^ d) * volume ((seq T.m T.hm).Omega \ (seq T.m T.hm).Rset) :=
            volume_homothety_image T.T _
        _ ≤ ENNReal.ofReal (T.T.L ^ d) * ENNReal.ofReal (tau T.m ^ conjExp p) := by
            gcongr; exact volume_envelope_diff_retainedR hd hp (seq T.m T.hm)
        _ = ENNReal.ofReal (T.T.L ^ d * tau T.m ^ conjExp p) :=
            (ENNReal.ofReal_mul (pow_nonneg (le_of_lt T.T.hL) d)).symm
    have hlt_real : α * tau T.m / 4 * T.T.L ^ d < T.T.L ^ d * tau T.m ^ conjExp p :=
      (ENNReal.ofReal_lt_ofReal_iff (by have := T.T.hL; have := tau_pos T.m; positivity)).mp
        (lt_of_lt_of_le hT hcol_le)
    have htau_pos : 0 < tau T.m := tau_pos T.m
    have hLd_pos : 0 < T.T.L ^ d := pow_pos T.T.hL d
    have htau_split : tau T.m ^ conjExp p = tau T.m * tau T.m ^ (conjExp p - 1) := by
      have : (1 : ℝ) + (conjExp p - 1) = conjExp p := by ring
      conv_lhs => rw [← this]
      rw [Real.rpow_add htau_pos, Real.rpow_one]
    have hα4_lt : α / 4 < tau T.m ^ (conjExp p - 1) := by
      rw [htau_split] at hlt_real
      have : (α / 4) * (tau T.m * T.T.L ^ d) < tau T.m ^ (conjExp p - 1) * (tau T.m * T.T.L ^ d) := by
        linarith
      exact lt_of_mul_lt_mul_right this (le_of_lt (mul_pos htau_pos hLd_pos))
    -- Step 2: Raise to power `p - 1 > 0` to obtain `(α / 4)^p < (α / 4) * τ`.
    have hp1_pos : 0 < p - 1 := by linarith
    have hqp : (conjExp p - 1) * (p - 1) = 1 := by
      unfold conjExp; field_simp [ne_of_gt hp1_pos]; ring
    have hα4_p1 : (α / 4) ^ (p - 1) < tau T.m := by
      calc (α / 4) ^ (p - 1)
          < (tau T.m ^ (conjExp p - 1)) ^ (p - 1) :=
            Real.rpow_lt_rpow (by positivity) hα4_lt hp1_pos
        _ = tau T.m ^ ((conjExp p - 1) * (p - 1)) :=
            (Real.rpow_mul (le_of_lt htau_pos) _ _).symm
        _ = tau T.m := by rw [hqp, Real.rpow_one]
    have hα4_p : (α / 4) ^ p < α / 4 * tau T.m := by
      have hp_eq : p = 1 + (p - 1) := by ring
      calc (α / 4) ^ p = (α / 4) ^ (1 + (p - 1)) := by rw [← hp_eq]
        _ = (α / 4) * (α / 4) ^ (p - 1) := by
            rw [Real.rpow_add (by positivity : (0 : ℝ) < α / 4), Real.rpow_one]
        _ < (α / 4) * tau T.m := mul_lt_mul_of_pos_left hα4_p1 (by positivity)
    -- Step 3: Show `lavg` on the enclosing cube exceeds `(α / 4)^p`.
    have hz_enc : z ∈ axisCube T.T.b T.T.L := by
      rw [← homothety_enclosingCube_eq_axisCube]
      exact Set.image_mono (Subset.trans (hG_sub T.m T.hm) (envelope_subset_unitCube p T.m (seq T.m T.hm))) hzT
    have hcol_sub : T.T.apply '' ((seq T.m T.hm).Omega \ (seq T.m T.hm).Rset) ⊆ axisCube T.T.b T.T.L := by
      rw [← homothety_enclosingCube_eq_axisCube]
      exact Set.image_mono (Subset.trans Set.sdiff_subset (envelope_subset_unitCube p T.m (seq T.m T.hm)))
    have hvol_cube : volume (axisCube T.T.b T.T.L) = ENNReal.ofReal (T.T.L ^ d) :=
      volume_axisCube T.T.b (le_of_lt T.T.hL)
    have hint_eq : ∫⁻ x in axisCube T.T.b T.T.L, E.indicator 1 x ∂volume =
        volume (E ∩ axisCube T.T.b T.T.L) := by
      rw [← lintegral_indicator (isOpen_axisCube _ _).measurableSet,
          ← lintegral_indicator_one (hE_meas.inter (isOpen_axisCube _ _).measurableSet)]
      congr 1; ext x
      by_cases hx1 : x ∈ axisCube T.T.b T.T.L <;> by_cases hx2 : x ∈ E <;> simp [hx1, hx2]
    have hlavg_gt : ENNReal.ofReal ((α / 4) ^ p) < lavg d (axisCube T.T.b T.T.L) (E.indicator 1) := by
      unfold lavg
      rw [hint_eq, hvol_cube, ENNReal.lt_div_iff_mul_lt
        (Or.inl (ENNReal.ofReal_pos.mpr hLd_pos).ne') (Or.inl ENNReal.ofReal_ne_top)]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) p)]
      have h1 : ENNReal.ofReal ((α / 4) ^ p * T.T.L ^ d) <
          ENNReal.ofReal (α * tau T.m / 4 * T.T.L ^ d) :=
        ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by nlinarith)
      exact lt_of_lt_of_le (lt_trans h1 hT) (measure_mono (Set.inter_subset_inter_right E hcol_sub))
    simp only [Set.mem_ofPred_eq, cubeMaxOp]
    exact lt_of_lt_of_le hlavg_gt
      (le_iSup_of_le T.T.b (le_iSup_of_le T.T.L (le_iSup_of_le T.T.hL (le_iSup_of_le hz_enc le_rfl))))
  calc volume (⋃ T ∈ F, T.T.apply '' G T.m)
      ≤ volume {z : Euc d | ENNReal.ofReal ((α / 4) ^ p) < cubeMaxOp d (E.indicator 1) z} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (K_HL / (α / 4) ^ p) * ∫⁻ x, E.indicator 1 x ∂volume :=
        hHL11 (E.indicator 1) (measurable_const.indicator hE_meas) ((α / 4) ^ p)
          (Real.rpow_pos_of_pos (by positivity) p)
    _ = ENNReal.ofReal (K_HL * (4 : ℝ) ^ p * α ^ (-p)) * volume E := by
        rw [lintegral_indicator_one hE_meas]
        congr 2
        rw [Real.div_rpow (le_of_lt hα_pos) (by norm_num : (0 : ℝ) ≤ 4) p,
            Real.rpow_neg (le_of_lt hα_pos)]
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ p := by positivity
        have hαp : (0 : ℝ) < α ^ p := Real.rpow_pos_of_pos hα_pos p
        field_simp [ne_of_gt h4pos, ne_of_gt hαp]

/-- Monochromatic main-subfamily bound using Lemma 7.1 (`lem_7_1_weights_proved`) and
Theorem 7.3 (`thm_7_3_moment_estimate_proved`). -/
lemma main_monochromatic_bound
    (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2)
    (HL : HardyLittlewoodCubeBounds d)
    (p : ℝ) (hp : 1 < p)
    (seq : (m : ℕ) → 1 ≤ m → StageRealization d p m)
    (hU : SatisfiesU d p seq) (hP : SatisfiesP d p seq) :
    ∃ C_mono : ℝ, 0 < C_mono ∧
      ∀ (c : ZMod 2 × (Fin d → ZMod 4))
        (E : Set (Euc d)), MeasurableSet E → 0 < volume E → volume E < ⊤ →
        ∀ (α : ℝ), 0 < α → α < 1 →
          ∀ (F : Finset (IndexedCopy d)),
            (∀ T ∈ F, (canonicalBlock T).color = c) →
            (∀ T ∈ F, ENNReal.ofReal (α * tau T.m / 4 * T.T.L ^ d) <
              volume (E ∩ T.T.apply '' (seq T.m T.hm).Rset)) →
            volume (⋃ T ∈ F, T.T.apply '' (seq T.m T.hm).Omega) ≤
              ENNReal.ofReal (C_mono * α ^ (-p)) * volume E := by
  obtain ⟨C_W, hCW_pos, hW_all⟩ := lem_7_1_weights_proved d hd p hp seq hU
  obtain ⟨C_pn, hCpn_pos, hM_all⟩ := thm_7_3_moment_estimate_proved d hd HL p hp seq hP C_W hCW_pos
  set n : ℕ := momentExp p
  have hn3 : 3 ≤ n := momentExp_ge_three p
  have hq_gt1 : 1 < conjExp p := conjExp_gt_one hp
  have hnq : conjExp p < (n : ℝ) := momentExp_gt_conjExp hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hq1_pos : 0 < conjExp p - 1 := by linarith
  set γ : ℝ := 1 - (2 : ℝ) ^ (-(conjExp p - 1))
  have hγ_pos : 0 < γ := by
    have hlt : (2 : ℝ) ^ (-(conjExp p - 1)) < 1 := by
      calc (2 : ℝ) ^ (-(conjExp p - 1)) < (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero _
    simp only [γ]; linarith
  have hγ_lt1 : γ < 1 := by
    have : (0 : ℝ) < (2 : ℝ) ^ (-(conjExp p - 1)) := by positivity
    simp only [γ]; linarith
  set C_mono : ℝ :=
    C_pn ^ (1 / ((n : ℝ) - 1)) * (8 : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1)) *
      (8 / γ) ^ (((n : ℝ) - conjExp p) / (((n : ℝ) - 1) * (conjExp p - 1)))
  have hCmono_pos : 0 < C_mono := by
    dsimp only [C_mono]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hCpn_pos _) (by positivity))
      (Real.rpow_pos_of_pos (div_pos (by norm_num) hγ_pos) _)
  refine ⟨C_mono, hCmono_pos, ?_⟩
  intro c E hE_meas hE_pos hE_fin α hα_pos hα_lt1 F hF_col hF_main
  obtain ⟨w, E_B, hw_nn, hEB_meas, hEB_disj, _hEB_sub, hEB_box, hEB_sum, hsum_w, hW_close⟩ :=
    hW_all c F canonicalBlock (fun T hT => ⟨inBlock_canonicalBlock T, hF_col T hT⟩)
  set U : Set (Euc d) := ⋃ T ∈ F, T.T.apply '' (seq T.m T.hm).Omega
  have hU_lt_top : volume U < ⊤ := by
    refine lt_of_le_of_lt (measure_biUnion_finset_le F (fun T => T.T.apply '' (seq T.m T.hm).Omega)) ?_
    rw [ENNReal.sum_lt_top]
    intro T _
    have hsub : T.T.apply '' (seq T.m T.hm).Omega ⊆ T.T.enclosingCube :=
      Set.image_mono (envelope_subset_unitCube p T.m (seq T.m T.hm))
    exact lt_of_le_of_lt (measure_mono hsub) (by rw [volume_enclosingCube]; exact ENNReal.ofReal_lt_top)
  set V : ℝ := ∑ T ∈ F, w T
  have hV_eq : volume U = ENNReal.ofReal V := by
    rw [hsum_w, ENNReal.ofReal_toReal (ne_of_lt hU_lt_top)]
  have hV_nn : 0 ≤ V := Finset.sum_nonneg hw_nn
  by_cases hV0 : V = 0
  · rw [hV_eq, hV0, ENNReal.ofReal_zero]; exact zero_le
  have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
  -- Choose truncation height `H = (8 / (α * γ)) ^ (1 / (q - 1)) > 1`.
  set H : ℝ := (8 / (α * γ)) ^ (1 / (conjExp p - 1))
  have h8_gt1 : 1 < 8 / (α * γ) := by
    rw [one_lt_div (mul_pos hα_pos hγ_pos)]
    nlinarith
  have hH_ge1 : 1 ≤ H := by
    dsimp only [H]
    exact Real.one_le_rpow (le_of_lt h8_gt1) (by positivity)
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH_ge1
  have hH_pow_neg : H ^ (-(conjExp p - 1)) = α * γ / 8 := by
    dsimp only [H]
    rw [← Real.rpow_mul (by positivity)]
    have hexp : 1 / (conjExp p - 1) * -(conjExp p - 1) = -1 := by
      field_simp [ne_of_gt hq1_pos]
    rw [hexp, Real.rpow_neg_one, inv_div]
  -- Step 1: Lower bound `∫⁻ x in E, ofReal (truncatedZ x) ≥ ofReal (α / 8 * V)`.
  have hZ_lower : ENNReal.ofReal (α / 8 * V) ≤
      ∫⁻ x in E, ENNReal.ofReal (truncatedZ p seq F w H x) ∂volume := by
    have hper_T : ∀ T ∈ F,
        ENNReal.ofReal (α / 8 * w T) ≤
          ∫⁻ x in E, ENNReal.ofReal ((w T / T.T.L ^ d) *
            ∑ t : Tile d p T.m,
              if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
                T.T.pushFn ((seq T.m T.hm).F T.m) x
              else 0) ∂volume := by
      intro T hTF
      set Rset := (seq T.m T.hm).Rset
      set highU : Set (Euc d) :=
        ⋃ a ∈ (Finset.range (T.m + 1)).filter (fun a => H < (2 : ℝ) ^ a), bandSet d p T.m a
      set lowU : Set (Euc d) :=
        ⋃ t ∈ Finset.univ.filter (fun t : Tile d p T.m => (2 : ℝ) ^ t.a.1 ≤ H), t.toSet
      have hhigh_le : volume (T.T.apply '' (Rset ∩ highU)) ≤
          ENNReal.ofReal (α * tau T.m / 8 * T.T.L ^ d) := by
        rw [volume_homothety_image]
        have h1 := volume_retainedR_highBands_le hd hp (by linarith [(seq T.m T.hm).hP0])
          (seq T.m T.hm).ω hH_pos
        calc ENNReal.ofReal (T.T.L ^ d) * volume (Rset ∩ highU)
            ≤ ENNReal.ofReal (T.T.L ^ d) * ENNReal.ofReal (tau T.m * H ^ (-(conjExp p - 1)) / γ) := by
              gcongr; exact h1
          _ = ENNReal.ofReal (T.T.L ^ d * (tau T.m * (α * γ / 8) / γ)) := by
              rw [hH_pow_neg, ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt T.T.hL) d)]
          _ = ENNReal.ofReal (α * tau T.m / 8 * T.T.L ^ d) := by
              congr 1; field_simp [ne_of_gt hγ_pos]
      have hnull_img : volume (T.T.apply '' (Rset \ (highU ∪ lowU))) = 0 := by
        dsimp only [Rset, StageRealization.Rset, highU, lowU]
        rw [volume_homothety_image, volume_retainedR_diff_high_low_eq_zero hd hp (seq T.m T.hm).ω H,
            mul_zero]
      have hsplit_sub : E ∩ T.T.apply '' Rset ⊆
          T.T.apply '' (Rset ∩ highU) ∪
          (E ∩ T.T.apply '' (Rset ∩ lowU)) ∪
          T.T.apply '' (Rset \ (highU ∪ lowU)) := by
        rintro x ⟨hxE, u, huR, rfl⟩
        by_cases hh : u ∈ highU
        · exact Or.inl (Or.inl ⟨u, ⟨huR, hh⟩, rfl⟩)
        · by_cases hl : u ∈ lowU
          · exact Or.inl (Or.inr ⟨hxE, u, ⟨huR, hl⟩, rfl⟩)
          · exact Or.inr ⟨u, ⟨huR, fun h => h.elim hh hl⟩, rfl⟩
      have hlow_vol : ENNReal.ofReal (α * tau T.m / 8 * T.T.L ^ d) ≤
          volume (E ∩ T.T.apply '' (Rset ∩ lowU)) := by
        have h1 : ENNReal.ofReal (α * tau T.m / 4 * T.T.L ^ d) ≤
            ENNReal.ofReal (α * tau T.m / 8 * T.T.L ^ d) + volume (E ∩ T.T.apply '' (Rset ∩ lowU)) := by
          calc ENNReal.ofReal (α * tau T.m / 4 * T.T.L ^ d)
              ≤ volume (E ∩ T.T.apply '' Rset) := le_of_lt (hF_main T hTF)
            _ ≤ volume (T.T.apply '' (Rset ∩ highU) ∪ (E ∩ T.T.apply '' (Rset ∩ lowU))) +
                volume (T.T.apply '' (Rset \ (highU ∪ lowU))) :=
                (measure_mono hsplit_sub).trans (measure_union_le _ _)
            _ = volume (T.T.apply '' (Rset ∩ highU) ∪ (E ∩ T.T.apply '' (Rset ∩ lowU))) := by
                rw [hnull_img, add_zero]
            _ ≤ volume (T.T.apply '' (Rset ∩ highU)) + volume (E ∩ T.T.apply '' (Rset ∩ lowU)) :=
                measure_union_le _ _
            _ ≤ ENNReal.ofReal (α * tau T.m / 8 * T.T.L ^ d) + volume (E ∩ T.T.apply '' (Rset ∩ lowU)) :=
                add_le_add hhigh_le le_rfl
        have hhalf : ENNReal.ofReal (α * tau T.m / 8 * T.T.L ^ d) +
            ENNReal.ofReal (α * tau T.m / 8 * T.T.L ^ d) =
            ENNReal.ofReal (α * tau T.m / 4 * T.T.L ^ d) := by
          rw [← ENNReal.ofReal_add (by have := T.T.hL; have := tau_pos T.m; positivity)
              (by have := T.T.hL; have := tau_pos T.m; positivity)]
          congr 1; ring
        rw [← hhalf] at h1
        exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h1
      -- On `E ∩ T(Rset ∩ lowU)`, almost everywhere `T.inv x` is off depth-`m` grid lines, so the tile sum is `≥ 2^m`.
      have hbad_null : volume (T.T.apply '' {u : Euc d | ¬ OffGridLines d p T.m (seq T.m T.hm).P0 T.m u}) = 0 := by
        rw [volume_homothety_image, volume_not_offGridLines, mul_zero]
      have hlow_meas : MeasurableSet (E ∩ T.T.apply '' (Rset ∩ lowU)) := by
        have hR_meas : MeasurableSet Rset := by
          unfold Rset StageRealization.Rset retainedR
          have hoff_meas : MeasurableSet {x : Euc d | OffGridLines d p T.m (seq T.m T.hm).P0 T.m x} := by
            have hEq : {x : Euc d | OffGridLines d p T.m (seq T.m T.hm).P0 T.m x} =
                (⋃ (j : Fin d) (r : ℤ), {x : Euc d | x j = (r : ℝ) * meshRho p T.m (seq T.m T.hm).P0 T.m})ᶜ := by
              ext x; simp [OffGridLines]
            rw [hEq]
            exact (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun r =>
              measurableSet_eq_fun (measurable_pi_apply j) measurable_const).compl
          have hpos_meas : MeasurableSet {x : Euc d | 0 < (seq T.m T.hm).F T.m x} :=
            measurableSet_lt measurable_const (measurable_densityF hp (seq T.m T.hm).ω T.m le_rfl)
          exact (((isOpen_unitCube d).measurableSet.inter (hoff_meas.inter hpos_meas)).union
            (measurableSet_bandSet p T.m T.m))
        have hlowU_meas : MeasurableSet lowU :=
          MeasurableSet.biUnion (Finset.countable_toSet _) fun t _ => by
            rw [tile_toSet_eq_axisCube t hd hp]; exact (isOpen_axisCube _ _).measurableSet
        exact hE_meas.inter (homothety_measurableSet_image T.T (hR_meas.inter hlowU_meas))
      have hint_tile_ge : ENNReal.ofReal ((2 : ℝ) ^ T.m) * volume (E ∩ T.T.apply '' (Rset ∩ lowU)) ≤
          ∫⁻ x in E, ENNReal.ofReal (∑ t : Tile d p T.m,
            if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
              T.T.pushFn ((seq T.m T.hm).F T.m) x
            else 0) ∂volume := by
        calc ENNReal.ofReal ((2 : ℝ) ^ T.m) * volume (E ∩ T.T.apply '' (Rset ∩ lowU))
            = ∫⁻ _ in E ∩ T.T.apply '' (Rset ∩ lowU), ENNReal.ofReal ((2 : ℝ) ^ T.m) ∂volume :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in E ∩ T.T.apply '' (Rset ∩ lowU), ENNReal.ofReal (∑ t : Tile d p T.m,
                if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
                  T.T.pushFn ((seq T.m T.hm).F T.m) x
                else 0) ∂volume := by
              apply lintegral_mono_ae
              have hae_off : ∀ᵐ x ∂volume,
                  x ∉ T.T.apply '' {u : Euc d | ¬ OffGridLines d p T.m (seq T.m T.hm).P0 T.m u} := by
                rw [ae_iff]
                simp only [not_not]
                exact hbad_null
              filter_upwards [ae_restrict_of_ae hae_off, ae_restrict_mem hlow_meas] with x hx_off hx_mem
              obtain ⟨_, u, ⟨huR, huLow⟩, rfl⟩ := hx_mem
              have hoff_u : OffGridLines d p T.m (seq T.m T.hm).P0 T.m u := by
                by_contra hnot
                exact hx_off ⟨u, hnot, rfl⟩
              simp only [lowU, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop] at huLow
              obtain ⟨t₀, ht₀_le, hu_t₀⟩ := huLow
              apply ENNReal.ofReal_le_ofReal
              have hnonneg : ∀ t : Tile d p T.m,
                  0 ≤ (if (2 : ℝ) ^ t.a.1 ≤ H ∧ T.T.apply u ∈ t.image T.T then
                    T.T.pushFn ((seq T.m T.hm).F T.m) (T.T.apply u) else 0) := by
                intro t; split_ifs
                · unfold Homothety.pushFn
                  split_ifs
                  · exact densityF_nonneg p T.m (seq T.m T.hm).P0 (seq T.m T.hm).ω T.m _
                  · exact le_rfl
                · exact le_rfl
              have hterm_ge := Finset.single_le_sum (fun t _ => hnonneg t) (Finset.mem_univ t₀)
              have hcond : (2 : ℝ) ^ t₀.a.1 ≤ H ∧ T.T.apply u ∈ t₀.image T.T :=
                ⟨ht₀_le, ⟨u, hu_t₀, rfl⟩⟩
              simp only [hcond, and_self, ↓reduceIte] at hterm_ge
              have hpush : T.T.pushFn ((seq T.m T.hm).F T.m) (T.T.apply u) = (2 : ℝ) ^ T.m := by
                unfold Homothety.pushFn
                simp only [homothety_inv_apply, retainedR_subset_unitCube p T.m (seq T.m T.hm) huR, ↓reduceIte]
                exact densityF_eq_two_pow_on_retainedR_offGrid hp (seq T.m T.hm).ω huR hoff_u
              linarith
          _ ≤ ∫⁻ x in E, ENNReal.ofReal (∑ t : Tile d p T.m,
                if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
                  T.T.pushFn ((seq T.m T.hm).F T.m) x
                else 0) ∂volume :=
              lintegral_mono_set Set.inter_subset_left
      have hfactor_nn : 0 ≤ w T / T.T.L ^ d := div_nonneg (hw_nn T hTF) (pow_nonneg (le_of_lt T.T.hL) d)
      have htile_meas : Measurable (fun x => ENNReal.ofReal (∑ t : Tile d p T.m,
          if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
            T.T.pushFn ((seq T.m T.hm).F T.m) x
          else 0)) := by
        apply Measurable.ennreal_ofReal
        apply Finset.measurable_sum
        intro t _
        have hcond_meas : MeasurableSet {x : Euc d | (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T} := by
          by_cases hle : (2 : ℝ) ^ t.a.1 ≤ H
          · have hEq : {x : Euc d | (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T} = t.image T.T := by
              ext x; simp [hle]
            rw [hEq, tile_image_eq_axisCube t hd hp T.T]; exact (isOpen_axisCube _ _).measurableSet
          · have hEq : {x : Euc d | (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T} = ∅ := by
              ext x; simp [hle]
            rw [hEq]; exact MeasurableSet.empty
        have hpush_meas : Measurable (T.T.pushFn ((seq T.m T.hm).F T.m)) := by
          unfold Homothety.pushFn
          exact Measurable.ite ((isOpen_unitCube d).measurableSet.preimage (homothety_measurable_inv T.T))
            ((measurable_densityF hp (seq T.m T.hm).ω T.m le_rfl).comp (homothety_measurable_inv T.T))
            measurable_const
        exact Measurable.ite hcond_meas hpush_meas measurable_const
      have hmul_out :
          ∫⁻ x in E, ENNReal.ofReal ((w T / T.T.L ^ d) *
            ∑ t : Tile d p T.m,
              if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
                T.T.pushFn ((seq T.m T.hm).F T.m) x
              else 0) ∂volume =
          ENNReal.ofReal (w T / T.T.L ^ d) *
            ∫⁻ x in E, ENNReal.ofReal (∑ t : Tile d p T.m,
              if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
                T.T.pushFn ((seq T.m T.hm).F T.m) x
              else 0) ∂volume := by
        simp_rw [ENNReal.ofReal_mul hfactor_nn]
        exact lintegral_const_mul _ htile_meas
      rw [hmul_out]
      have h2tau : (2 : ℝ) ^ T.m * tau T.m = 1 := by
        unfold tau; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
      calc ENNReal.ofReal (α / 8 * w T)
          = ENNReal.ofReal (w T / T.T.L ^ d) *
              (ENNReal.ofReal ((2 : ℝ) ^ T.m) * ENNReal.ofReal (α * tau T.m / 8 * T.T.L ^ d)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hfactor_nn]
            congr 1
            have hLd_ne : T.T.L ^ d ≠ 0 := ne_of_gt (pow_pos T.T.hL d)
            calc α / 8 * w T = w T / T.T.L ^ d * (1 * (α / 8 * T.T.L ^ d)) := by
                  field_simp [hLd_ne]
              _ = w T / T.T.L ^ d * (((2 : ℝ) ^ T.m * tau T.m) * (α / 8 * T.T.L ^ d)) := by
                  rw [h2tau]
              _ = w T / T.T.L ^ d * ((2 : ℝ) ^ T.m * (α * tau T.m / 8 * T.T.L ^ d)) := by ring
        _ ≤ ENNReal.ofReal (w T / T.T.L ^ d) *
              (ENNReal.ofReal ((2 : ℝ) ^ T.m) * volume (E ∩ T.T.apply '' (Rset ∩ lowU))) := by
            gcongr
        _ ≤ ENNReal.ofReal (w T / T.T.L ^ d) *
              ∫⁻ x in E, ENNReal.ofReal (∑ t : Tile d p T.m,
                if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
                  T.T.pushFn ((seq T.m T.hm).F T.m) x
                else 0) ∂volume := by
            gcongr
    have hZ_sum_eq :
        ∫⁻ x in E, ENNReal.ofReal (truncatedZ p seq F w H x) ∂volume =
          ∑ T ∈ F, ∫⁻ x in E, ENNReal.ofReal ((w T / T.T.L ^ d) *
            ∑ t : Tile d p T.m,
              if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
                T.T.pushFn ((seq T.m T.hm).F T.m) x
              else 0) ∂volume := by
      have hterm_nn : ∀ T ∈ F, ∀ x : Euc d,
          0 ≤ (w T / T.T.L ^ d) *
            ∑ t : Tile d p T.m,
              if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
                T.T.pushFn ((seq T.m T.hm).F T.m) x
              else 0 := by
        intro T hT x
        apply mul_nonneg (div_nonneg (hw_nn T hT) (pow_nonneg (le_of_lt T.T.hL) d))
        apply Finset.sum_nonneg; intro t _
        split_ifs
        · unfold Homothety.pushFn
          split_ifs
          · exact densityF_nonneg p T.m (seq T.m T.hm).P0 (seq T.m T.hm).ω T.m _
          · exact le_rfl
        · exact le_rfl
      have hpoint : ∀ x : Euc d,
          ENNReal.ofReal (truncatedZ p seq F w H x) =
            ∑ T ∈ F, ENNReal.ofReal ((w T / T.T.L ^ d) *
              ∑ t : Tile d p T.m,
                if (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T then
                  T.T.pushFn ((seq T.m T.hm).F T.m) x
                else 0) := fun x => by
        unfold truncatedZ
        exact ENNReal.ofReal_sum_of_nonneg (fun T hT => hterm_nn T hT x)
      simp_rw [hpoint]
      refine lintegral_finsetSum F fun T _ => ?_
      apply Measurable.ennreal_ofReal
      apply Measurable.const_mul
      apply Finset.measurable_sum; intro t _
      have hcond_meas : MeasurableSet {x : Euc d | (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T} := by
        by_cases hle : (2 : ℝ) ^ t.a.1 ≤ H
        · have hEq : {x : Euc d | (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T} = t.image T.T := by
            ext x; simp [hle]
          rw [hEq, tile_image_eq_axisCube t hd hp T.T]; exact (isOpen_axisCube _ _).measurableSet
        · have hEq : {x : Euc d | (2 : ℝ) ^ t.a.1 ≤ H ∧ x ∈ t.image T.T} = ∅ := by
            ext x; simp [hle]
          rw [hEq]; exact MeasurableSet.empty
      have hpush_meas : Measurable (T.T.pushFn ((seq T.m T.hm).F T.m)) := by
        unfold Homothety.pushFn
        exact Measurable.ite ((isOpen_unitCube d).measurableSet.preimage (homothety_measurable_inv T.T))
          ((measurable_densityF hp (seq T.m T.hm).ω T.m le_rfl).comp (homothety_measurable_inv T.T))
          measurable_const
      exact Measurable.ite hcond_meas hpush_meas measurable_const
    rw [hZ_sum_eq]
    calc ENNReal.ofReal (α / 8 * V)
        = ∑ T ∈ F, ENNReal.ofReal (α / 8 * w T) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun T hT => mul_nonneg (by positivity) (hw_nn T hT)),
              ← Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum hper_T
  -- Step 2: Apply Hölder's inequality `(n', n)` on `E` and Theorem 7.3!
  set n' : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hconj : Real.HolderConjugate n' (n : ℝ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [n']; rw [one_lt_div hn1_pos]; linarith
    · dsimp only [n']; field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]; ring
  have hHolder : ∫⁻ x in E, ENNReal.ofReal (truncatedZ p seq F w H x) ∂volume ≤
      (volume E) ^ (1 / n') *
        (∫⁻ x, ENNReal.ofReal (truncatedZ p seq F w H x) ^ n ∂volume) ^ (1 / (n : ℝ)) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict E) hconj
      (f := fun _ => (1 : ℝ≥0∞)) (g := fun x => ENNReal.ofReal (truncatedZ p seq F w H x))
      aemeasurable_const (measurable_truncatedZ hp seq F w H).ennreal_ofReal.aemeasurable
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, setLIntegral_const] at h1
    refine h1.trans (mul_le_mul_right ?_ _)
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∫⁻ x in E, ENNReal.ofReal (truncatedZ p seq F w H x) ^ (n : ℝ) ∂volume
        = ∫⁻ x in E, ENNReal.ofReal (truncatedZ p seq F w H x) ^ n ∂volume := by
          simp_rw [ENNReal.rpow_natCast]
      _ ≤ ∫⁻ x, ENNReal.ofReal (truncatedZ p seq F w H x) ^ n ∂volume :=
          setLIntegral_le_lintegral _ _
  have hM_bound : ∫⁻ x, ENNReal.ofReal (truncatedZ p seq F w H x) ^ n ∂volume ≤
      ENNReal.ofReal (C_pn * V * H ^ ((n : ℝ) - conjExp p)) :=
    hM_all c F canonicalBlock w E_B H hH_ge1
      (fun T hT => ⟨inBlock_canonicalBlock T, hF_col T hT⟩)
      hw_nn hEB_meas hEB_disj hEB_box hEB_sum hW_close
  -- Step 3: Convert to a real inequality and solve for `V`!
  set e : ℝ := (volume E).toReal
  have he_pos : 0 < e := ENNReal.toReal_pos (ne_of_gt hE_pos) (ne_of_lt hE_fin)
  have he_eq : volume E = ENNReal.ofReal e := (ENNReal.ofReal_toReal (ne_of_lt hE_fin)).symm
  have hcomb : ENNReal.ofReal (α / 8 * V) ≤
      ENNReal.ofReal (e ^ (1 / n') * (C_pn * V * H ^ ((n : ℝ) - conjExp p)) ^ (1 / (n : ℝ))) := by
    calc ENNReal.ofReal (α / 8 * V)
        ≤ (volume E) ^ (1 / n') *
            (∫⁻ x, ENNReal.ofReal (truncatedZ p seq F w H x) ^ n ∂volume) ^ (1 / (n : ℝ)) :=
          hZ_lower.trans hHolder
      _ ≤ ENNReal.ofReal e ^ (1 / n') *
            ENNReal.ofReal (C_pn * V * H ^ ((n : ℝ) - conjExp p)) ^ (1 / (n : ℝ)) := by
          rw [he_eq]; gcongr
      _ = ENNReal.ofReal (e ^ (1 / n') * (C_pn * V * H ^ ((n : ℝ) - conjExp p)) ^ (1 / (n : ℝ))) := by
          rw [ENNReal.ofReal_rpow_of_pos he_pos,
              ENNReal.ofReal_rpow_of_pos (mul_pos (mul_pos hCpn_pos hV_pos) (Real.rpow_pos_of_pos hH_pos _)),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt he_pos) _)]
  have hreal : α / 8 * V ≤ e ^ (1 / n') * (C_pn * V * H ^ ((n : ℝ) - conjExp p)) ^ (1 / (n : ℝ)) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  have hpow_n : (α / 8) ^ (n : ℝ) * V ^ (n : ℝ) ≤
      e ^ ((n : ℝ) - 1) * (C_pn * V * H ^ ((n : ℝ) - conjExp p)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hreal (le_of_lt hn_pos)
    rw [Real.mul_rpow (by positivity) (le_of_lt hV_pos),
        Real.mul_rpow (Real.rpow_nonneg (le_of_lt he_pos) _) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (le_of_lt he_pos),
        ← Real.rpow_mul (by positivity)] at h1
    have h1n : (1 : ℝ) / (n : ℝ) * (n : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hn_pos)
    have h1n' : (1 : ℝ) / n' * (n : ℝ) = (n : ℝ) - 1 := by
      dsimp only [n']; field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
    rw [h1n, h1n', Real.rpow_one] at h1
    exact h1
  have hV_pow : V ^ ((n : ℝ) - 1) ≤
      e ^ ((n : ℝ) - 1) * C_pn * (8 / α) ^ (n : ℝ) * H ^ ((n : ℝ) - conjExp p) := by
    have hVn : V ^ (n : ℝ) = V ^ ((n : ℝ) - 1) * V := by
      have : (n : ℝ) = ((n : ℝ) - 1) + 1 := by ring
      conv_lhs => rw [this, Real.rpow_add hV_pos, Real.rpow_one]
    have hcancel : (α / 8) ^ (n : ℝ) * V ^ ((n : ℝ) - 1) ≤
        e ^ ((n : ℝ) - 1) * C_pn * H ^ ((n : ℝ) - conjExp p) := by
      rw [hVn] at hpow_n
      have : ((α / 8) ^ (n : ℝ) * V ^ ((n : ℝ) - 1)) * V ≤
          (e ^ ((n : ℝ) - 1) * C_pn * H ^ ((n : ℝ) - conjExp p)) * V := by linarith
      exact le_of_mul_le_mul_right this hV_pos
    have hinv_α8 : ((α / 8) ^ (n : ℝ))⁻¹ = (8 / α) ^ (n : ℝ) := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    have hpos_α8 : 0 < (α / 8) ^ (n : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have hdiv := (le_div_iff₀' hpos_α8).mpr hcancel
    rw [div_eq_inv_mul, hinv_α8] at hdiv
    linarith
  have hV_le : V ≤ C_mono * α ^ (-p) * e := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hV_pos) _) hV_pow (by positivity : 0 ≤ 1 / ((n : ℝ) - 1))
    rw [← Real.rpow_mul (le_of_lt hV_pos), mul_one_div_cancel (ne_of_gt hn1_pos), Real.rpow_one] at h1
    refine h1.trans (le_of_eq ?_)
    have hH_decomp : H = (8 / γ) ^ (1 / (conjExp p - 1)) * α ^ (-(1 / (conjExp p - 1))) := by
      dsimp only [H]
      have h8γ : 8 / (α * γ) = (8 / γ) * α⁻¹ := by field_simp [ne_of_gt hα_pos, ne_of_gt hγ_pos]
      rw [h8γ, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (le_of_lt hα_pos),
          ← Real.rpow_neg (le_of_lt hα_pos)]
    have h8α : (8 / α) ^ (n : ℝ) = (8 : ℝ) ^ (n : ℝ) * α ^ (-(n : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity),
          Real.inv_rpow (le_of_lt hα_pos), ← Real.rpow_neg (le_of_lt hα_pos)]
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (le_of_lt hCpn_pos),
        ← Real.rpow_mul (le_of_lt he_pos), mul_one_div_cancel (ne_of_gt hn1_pos), Real.rpow_one,
        h8α, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8),
        ← Real.rpow_mul (le_of_lt hα_pos),
        ← Real.rpow_mul (le_of_lt hH_pos),
        hH_decomp, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (le_of_lt hα_pos)]
    have hexp_α : -(n : ℝ) * (1 / ((n : ℝ) - 1)) +
        -(1 / (conjExp p - 1)) * (((n : ℝ) - conjExp p) * (1 / ((n : ℝ) - 1))) = -p := by
      have hp_eq : conjExp p / (conjExp p - 1) = p := by
        have hp1 : p - 1 ≠ 0 := by linarith
        unfold conjExp; field_simp [hp1]; ring
      have hstep : -(n : ℝ) * (1 / ((n : ℝ) - 1)) +
          -(1 / (conjExp p - 1)) * (((n : ℝ) - conjExp p) * (1 / ((n : ℝ) - 1))) =
          -(conjExp p / (conjExp p - 1)) := by
        field_simp [ne_of_gt hn1_pos, ne_of_gt hq1_pos]; ring
      rw [hstep, hp_eq]
    have hα_comb : α ^ (-(n : ℝ) * (1 / ((n : ℝ) - 1))) *
        α ^ (-(1 / (conjExp p - 1)) * (((n : ℝ) - conjExp p) * (1 / ((n : ℝ) - 1)))) = α ^ (-p) := by
      rw [← Real.rpow_add hα_pos, hexp_α]
    have h8_exp : (n : ℝ) * (1 / ((n : ℝ) - 1)) = (n : ℝ) / ((n : ℝ) - 1) := by ring
    have h8γ_exp : 1 / (conjExp p - 1) * (((n : ℝ) - conjExp p) * (1 / ((n : ℝ) - 1))) =
        ((n : ℝ) - conjExp p) / (((n : ℝ) - 1) * (conjExp p - 1)) := by
      field_simp [ne_of_gt hn1_pos, ne_of_gt hq1_pos]
    rw [h8_exp, h8γ_exp]
    calc e * C_pn ^ (1 / ((n : ℝ) - 1)) *
          ((8 : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1)) * α ^ (-(n : ℝ) * (1 / ((n : ℝ) - 1)))) *
          ((8 / γ) ^ (((n : ℝ) - conjExp p) / (((n : ℝ) - 1) * (conjExp p - 1))) *
            α ^ (-(1 / (conjExp p - 1)) * (((n : ℝ) - conjExp p) * (1 / ((n : ℝ) - 1)))))
        = C_mono * (α ^ (-(n : ℝ) * (1 / ((n : ℝ) - 1))) *
            α ^ (-(1 / (conjExp p - 1)) * (((n : ℝ) - conjExp p) * (1 / ((n : ℝ) - 1))))) * e := by
          dsimp only [C_mono]; ring
      _ = C_mono * α ^ (-p) * e := by rw [hα_comb]
  rw [hV_eq, he_eq, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hV_le

/-- Finite-subfamily restricted weak type `(p, p)` bound. -/
lemma finite_subfamily_rwt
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
    ∃ C_RWT : ℝ, 0 < C_RWT ∧
      ∀ (E : Set (Euc d)), MeasurableSet E → 0 < volume E → volume E < ⊤ →
        ∀ (α : ℝ), 0 < α → α < 1 →
          ∀ (F : Finset (IndexedCopy d)),
            (∀ T ∈ F, ENNReal.ofReal α <
              lavg d (T.T.apply '' G T.m)
                (fun x => ENNReal.ofReal |(E.indicator (fun _ => (1 : ℝ))) x|)) →
            volume (⋃ T ∈ F, T.T.apply '' G T.m) ≤
              ENNReal.ofReal (C_RWT * α ^ (-p)) * volume E := by
  obtain ⟨C_col, hCcol_pos, hcol⟩ := collar_subfamily_bound d hd HL p hp seq G hG_sub
  obtain ⟨C_mono, hCmono_pos, hmono⟩ := main_monochromatic_bound d hd HL p hp seq hU hP
  let nCol : ℕ := Fintype.card (ZMod 2 × (Fin d → ZMod 4))
  set C_RWT : ℝ := C_col + (nCol : ℝ) * C_mono
  have hCRWT_pos : 0 < C_RWT := by positivity
  refine ⟨C_RWT, hCRWT_pos, ?_⟩
  intro E hE_meas hE_pos hE_fin α hα_pos hα_lt1 F hF
  -- Split `F` into `F_main` and `F_collar`.
  set F_main := F.filter (fun T =>
    ENNReal.ofReal (α * tau T.m / 4 * T.T.L ^ d) < volume (E ∩ T.T.apply '' (seq T.m T.hm).Rset))
  set F_col := F.filter (fun T =>
    ENNReal.ofReal (α * tau T.m / 4 * T.T.L ^ d) <
      volume (E ∩ T.T.apply '' ((seq T.m T.hm).Omega \ (seq T.m T.hm).Rset)))
  have hF_cover : F ⊆ F_main ∪ F_col := by
    intro T hTF
    rw [Finset.mem_union]
    have hT := hF T hTF
    have hTG_open : IsOpen (T.T.apply '' G T.m) := homothety_isOpenMap_apply T.T _ (hG_open T.m T.hm)
    have hTG_vol_ge : ENNReal.ofReal (tau T.m / 2 * T.T.L ^ d) ≤ volume (T.T.apply '' G T.m) := by
      rw [volume_homothety_image]
      calc ENNReal.ofReal (tau T.m / 2 * T.T.L ^ d)
          = ENNReal.ofReal (T.T.L ^ d) * ENNReal.ofReal (tau T.m / 2) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt T.T.hL) d), mul_comm]
        _ ≤ ENNReal.ofReal (T.T.L ^ d) * volume (G T.m) := by
            gcongr; exact volume_prototype_ge hd hp T.hm (seq T.m T.hm) (hG_loss T.m T.hm)
    have hTG_pos : 0 < volume (T.T.apply '' G T.m) :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by have := tau_pos T.m; have := T.T.hL; positivity)) hTG_vol_ge
    have hTG_lt_top : volume (T.T.apply '' G T.m) < ⊤ := by
      have hsub : T.T.apply '' G T.m ⊆ T.T.enclosingCube :=
        Set.image_mono (Subset.trans (hG_sub T.m T.hm) (envelope_subset_unitCube p T.m (seq T.m T.hm)))
      exact lt_of_le_of_lt (measure_mono hsub) (by rw [volume_enclosingCube]; exact ENNReal.ofReal_lt_top)
    unfold lavg at hT
    rw [lintegral_indicator_abs_eq_volume_inter hE_meas hTG_open.measurableSet,
        ENNReal.lt_div_iff_mul_lt (Or.inl hTG_pos.ne') (Or.inl hTG_lt_top.ne)] at hT
    have hET_gt : ENNReal.ofReal (α * tau T.m / 2 * T.T.L ^ d) < volume (E ∩ T.T.apply '' G T.m) := by
      have hle : ENNReal.ofReal (α * tau T.m / 2 * T.T.L ^ d) ≤
          ENNReal.ofReal α * volume (T.T.apply '' G T.m) := by
        calc ENNReal.ofReal (α * tau T.m / 2 * T.T.L ^ d)
            = ENNReal.ofReal α * ENNReal.ofReal (tau T.m / 2 * T.T.L ^ d) := by
              rw [← ENNReal.ofReal_mul (le_of_lt hα_pos)]; congr 1; ring
          _ ≤ ENNReal.ofReal α * volume (T.T.apply '' G T.m) := by gcongr
      exact lt_of_le_of_lt hle hT
    have hG_split : E ∩ T.T.apply '' G T.m ⊆
        (E ∩ T.T.apply '' (seq T.m T.hm).Rset) ∪
        (E ∩ T.T.apply '' ((seq T.m T.hm).Omega \ (seq T.m T.hm).Rset)) := by
      rintro x ⟨hxE, u, huG, rfl⟩
      have huO := hG_sub T.m T.hm huG
      by_cases huR : u ∈ (seq T.m T.hm).Rset
      · exact Or.inl ⟨hxE, u, huR, rfl⟩
      · exact Or.inr ⟨hxE, u, ⟨huO, huR⟩, rfl⟩
    have hsum_gt : ENNReal.ofReal (α * tau T.m / 4 * T.T.L ^ d) +
        ENNReal.ofReal (α * tau T.m / 4 * T.T.L ^ d) <
        volume (E ∩ T.T.apply '' (seq T.m T.hm).Rset) +
        volume (E ∩ T.T.apply '' ((seq T.m T.hm).Omega \ (seq T.m T.hm).Rset)) := by
      have hhalf : ENNReal.ofReal (α * tau T.m / 4 * T.T.L ^ d) +
          ENNReal.ofReal (α * tau T.m / 4 * T.T.L ^ d) =
          ENNReal.ofReal (α * tau T.m / 2 * T.T.L ^ d) := by
        rw [← ENNReal.ofReal_add (by have := tau_pos T.m; have := T.T.hL; positivity)
            (by have := tau_pos T.m; have := T.T.hL; positivity)]
        congr 1; ring
      rw [hhalf]
      exact lt_of_lt_of_le hET_gt ((measure_mono hG_split).trans (measure_union_le _ _))
    by_contra hnot
    push Not at hnot
    have h1 : volume (E ∩ T.T.apply '' (seq T.m T.hm).Rset) ≤
        ENNReal.ofReal (α * tau T.m / 4 * T.T.L ^ d) := by
      by_contra hlt; push Not at hlt
      exact hnot.1 (Finset.mem_filter.mpr ⟨hTF, hlt⟩)
    have h2 : volume (E ∩ T.T.apply '' ((seq T.m T.hm).Omega \ (seq T.m T.hm).Rset)) ≤
        ENNReal.ofReal (α * tau T.m / 4 * T.T.L ^ d) := by
      by_contra hlt; push Not at hlt
      exact hnot.2 (Finset.mem_filter.mpr ⟨hTF, hlt⟩)
    exact not_lt_of_ge (add_le_add h1 h2) hsum_gt
  have hU_sub : (⋃ T ∈ F, T.T.apply '' G T.m) ⊆
      (⋃ T ∈ F_col, T.T.apply '' G T.m) ∪
      (⋃ c : ZMod 2 × (Fin d → ZMod 4),
        ⋃ T ∈ F_main.filter (fun T => (canonicalBlock T).color = c),
          T.T.apply '' (seq T.m T.hm).Omega) := by
    intro z hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    obtain ⟨T, hTF, hzT⟩ := hz
    rcases Finset.mem_union.mp (hF_cover hTF) with hM | hC
    · refine Or.inr (Set.mem_iUnion.mpr ⟨(canonicalBlock T).color, ?_⟩)
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hM, rfl⟩)
        (Set.image_mono (hG_sub T.m T.hm) hzT)
    · exact Or.inl (Set.mem_biUnion hC hzT)
  have hcol_bound : volume (⋃ T ∈ F_col, T.T.apply '' G T.m) ≤
      ENNReal.ofReal (C_col * α ^ (-p)) * volume E :=
    hcol E hE_meas α hα_pos F_col (fun T hT => (Finset.mem_filter.mp hT).2)
  have hmain_bound : volume (⋃ c : ZMod 2 × (Fin d → ZMod 4),
        ⋃ T ∈ F_main.filter (fun T => (canonicalBlock T).color = c),
          T.T.apply '' (seq T.m T.hm).Omega) ≤
      ENNReal.ofReal ((nCol : ℝ) * C_mono * α ^ (-p)) * volume E := by
    calc volume (⋃ c : ZMod 2 × (Fin d → ZMod 4), _)
        ≤ ∑ c : ZMod 2 × (Fin d → ZMod 4),
            volume (⋃ T ∈ F_main.filter (fun T => (canonicalBlock T).color = c),
              T.T.apply '' (seq T.m T.hm).Omega) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _c : ZMod 2 × (Fin d → ZMod 4),
            ENNReal.ofReal (C_mono * α ^ (-p)) * volume E := by
          apply Finset.sum_le_sum; intro c _
          exact hmono c E hE_meas hE_pos hE_fin α hα_pos hα_lt1
            (F_main.filter (fun T => (canonicalBlock T).color = c))
            (fun T hT => (Finset.mem_filter.mp hT).2)
            (fun T hT => (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2)
      _ = ENNReal.ofReal ((nCol : ℝ) * C_mono * α ^ (-p)) * volume E := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
          congr 1
          rw [show (nCol : ℝ≥0∞) = ENNReal.ofReal (nCol : ℝ) from (ENNReal.ofReal_natCast nCol).symm,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg nCol)]
          congr 1; ring
  calc volume (⋃ T ∈ F, T.T.apply '' G T.m)
      ≤ volume (⋃ T ∈ F_col, T.T.apply '' G T.m) +
          volume (⋃ c : ZMod 2 × (Fin d → ZMod 4),
            ⋃ T ∈ F_main.filter (fun T => (canonicalBlock T).color = c),
              T.T.apply '' (seq T.m T.hm).Omega) :=
        (measure_mono hU_sub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (C_col * α ^ (-p)) * volume E +
          ENNReal.ofReal ((nCol : ℝ) * C_mono * α ^ (-p)) * volume E :=
        add_le_add hcol_bound hmain_bound
    _ = ENNReal.ofReal (C_RWT * α ^ (-p)) * volume E := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; dsimp only [C_RWT]; ring

/-! ### Part 4: Countable Exhaustion to `HasRestrictedWeakType` and Upper Halo Bound -/

lemma hasRestrictedWeakType_of_prototypes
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
    HasRestrictedWeakType d (homothecyBasis d G) p := by
  obtain ⟨C_RWT, hCRWT_pos, hfin⟩ :=
    finite_subfamily_rwt d hd HL p hp seq hU hP G hG_open hG_sub hG_loss
  refine ⟨C_RWT, hCRWT_pos, ?_⟩
  intro E hE_meas hE_pos hE_fin α hα_pos hα_lt1
  let Good : Set (IndexedCopy d) :=
    {T | ENNReal.ofReal α < lavg d (T.T.apply '' G T.m)
      (fun x => ENNReal.ofReal |(E.indicator (fun _ => (1 : ℝ))) x|)}
  have hset_eq :
      {z : Euc d | ENNReal.ofReal α < maxOp d (homothecyBasis d G) (E.indicator (fun _ => (1 : ℝ))) z} =
      ⋃ T : Good, T.1.T.apply '' G T.1.m := by
    ext z
    simp only [Set.mem_ofPred_eq, maxOp, Set.mem_iUnion, lt_iSup_iff, exists_prop]
    constructor
    · rintro ⟨R, ⟨m, T, hm, rfl⟩, hzR, hlt⟩
      exact ⟨⟨⟨m, hm, T⟩, hlt⟩, hzR⟩
    · rintro ⟨⟨⟨m, hm, T⟩, hlt⟩, hzR⟩
      exact ⟨T.apply '' G m, ⟨m, T, hm, rfl⟩, hzR, hlt⟩
  rw [hset_eq]
  obtain ⟨C, hC_count, hC_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun T : Good => T.1.T.apply '' G T.1.m)
    (fun T => homothety_isOpenMap_apply T.1.T _ (hG_open T.1.m T.1.hm))
  rw [← hC_eq]
  by_cases hC_ne : C.Nonempty
  · obtain ⟨seqT, hseq_eq⟩ := hC_count.exists_eq_range hC_ne
    let U : ℕ → Set (Euc d) := fun N =>
      ⋃ T ∈ (Finset.range N).image (fun k => (seqT k).1), T.T.apply '' G T.m
    have hU_mono : Monotone U := by
      intro N₁ N₂ hle
      exact Set.biUnion_subset_biUnion_left
        (Finset.image_subset_image (Finset.range_mono hle))
    have hU_union : (⋃ T ∈ C, T.1.T.apply '' G T.1.m) = ⋃ N : ℕ, U N := by
      ext z
      simp only [U, Set.mem_iUnion, Finset.mem_image, Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨T, hTC, hzT⟩
        rw [hseq_eq] at hTC
        obtain ⟨k, rfl⟩ := hTC
        exact ⟨k + 1, (seqT k).1, ⟨k, Nat.lt_succ_self k, rfl⟩, hzT⟩
      · rintro ⟨N, T, ⟨k, _, rfl⟩, hzT⟩
        exact ⟨seqT k, hseq_eq.symm ▸ ⟨k, rfl⟩, hzT⟩
    rw [hU_union, hU_mono.measure_iUnion]
    refine iSup_le fun N => ?_
    exact hfin E hE_meas hE_pos hE_fin α hα_pos hα_lt1
      ((Finset.range N).image (fun k => (seqT k).1)) (fun T hT => by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hT
        exact (seqT k).2)
  · rw [Set.not_nonempty_iff_eq_empty] at hC_ne
    rw [hC_ne]
    simp

lemma upper_halo_of_rwt {d : ℕ} {B : Set (Set (Euc d))} {p : ℝ}
    (hRWT : HasRestrictedWeakType d B p) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ u : ℝ, 1 ≤ u → halo d B u ≤ ENNReal.ofReal (C_p * u ^ p) := by
  obtain ⟨C, hC_pos, hC⟩ := hRWT
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro u hu
  unfold halo
  split_ifs with hgt
  · refine iSup_le fun E => iSup_le fun hE_meas => iSup_le fun hE_pos => iSup_le fun hE_fin => ?_
    have hα_pos : 0 < 1 / u := one_div_pos.mpr (by linarith)
    have hα_lt1 : 1 / u < 1 := (div_lt_one (by linarith)).mpr hgt
    have hbound := hC E hE_meas hE_pos hE_fin (1 / u) hα_pos hα_lt1
    have hpow : (1 / u) ^ (-p) = u ^ p := by
      rw [one_div, Real.inv_rpow (by linarith), Real.rpow_neg (by linarith), inv_inv]
    rw [hpow] at hbound
    have hCle : C * u ^ p ≤ max 1 C * u ^ p :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) p)
    exact ENNReal.div_le_of_le_mul (hbound.trans (by gcongr))
  · have hu1 : u = 1 := le_antisymm (not_lt.mp hgt) hu
    rw [hu1, Real.one_rpow, mul_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left 1 C)

/-! ### Part 5: Differentiation of Measurable Indicators (`IsDensityBasis`) -/

lemma rwt_apply_of_lt_top {d : ℕ} {B : Set (Set (Euc d))} {p C : ℝ}
    (hC : ∀ E : Set (Euc d), MeasurableSet E → 0 < volume E → volume E < ⊤ →
      ∀ α : ℝ, 0 < α → α < 1 →
        volume {z | ENNReal.ofReal α < maxOp d B (E.indicator (fun _ => (1 : ℝ))) z} ≤
          ENNReal.ofReal (C * α ^ (-p)) * volume E)
    {S : Set (Euc d)} (hS_meas : MeasurableSet S) (hS_fin : volume S < ⊤)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt1 : α < 1) :
    volume {z | ENNReal.ofReal α < maxOp d B (S.indicator (fun _ => (1 : ℝ))) z} ≤
      ENNReal.ofReal (C * α ^ (-p)) * volume S := by
  by_cases hS0 : volume S = 0
  · have hempty : {z | ENNReal.ofReal α < maxOp d B (S.indicator (fun _ => (1 : ℝ))) z} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hmax0 : maxOp d B (S.indicator (fun _ => (1 : ℝ))) z = 0 := by
        unfold maxOp
        refine le_antisymm (iSup_le fun R => iSup_le fun _ => iSup_le fun _ => ?_) zero_le
        unfold lavg
        have hint0 : ∫⁻ x in R, ENNReal.ofReal |(S.indicator (fun _ => (1 : ℝ))) x| ∂volume = 0 := by
          have hfun : (fun x => ENNReal.ofReal |(S.indicator (fun _ => (1 : ℝ))) x|) = S.indicator 1 := by
            ext x; by_cases hx : x ∈ S <;> simp [hx]
          rw [hfun]
          have hle : ∫⁻ x in R, S.indicator 1 x ∂volume ≤ 0 :=
            calc ∫⁻ x in R, S.indicator 1 x ∂volume
                ≤ ∫⁻ x, S.indicator 1 x ∂volume := setLIntegral_le_lintegral _ _
              _ = volume S := lintegral_indicator_one hS_meas
              _ = 0 := hS0
          exact le_antisymm hle zero_le
        rw [hint0, ENNReal.zero_div]
      rw [hmax0]; exact zero_le
    rw [hempty, measure_empty]; exact zero_le
  · exact hC S hS_meas (pos_iff_ne_zero.mpr hS0) hS_fin α hα_pos hα_lt1

lemma setAvg_indicator_eq {d : ℕ} {E R : Set (Euc d)}
    (hE : MeasurableSet E) :
    setAvg d R (E.indicator (fun _ => (1 : ℝ))) = (volume (E ∩ R)).toReal / (volume R).toReal := by
  unfold setAvg
  have hint : ∫ x in R, E.indicator (fun _ => (1 : ℝ)) x ∂volume = (volume (E ∩ R)).toReal := by
    rw [MeasureTheory.integral_indicator_const _ hE, smul_eq_mul, mul_one,
        Measure.real_def, Measure.restrict_apply hE]
  rw [hint, div_eq_inv_mul]

lemma differentiates_indicator_of_finite
    {d : ℕ} {B : Set (Set (Euc d))} {p : ℝ}
    (hBF : IsHomothecyInvariantBFBasis d B) (hRWT : HasRestrictedWeakType d B p)
    {E : Set (Euc d)} (hE_meas : MeasurableSet E) (hE_fin : volume E < ⊤) :
    Differentiates d B (E.indicator (fun _ => (1 : ℝ))) := by
  obtain ⟨C, hC_pos, hC⟩ := hRWT
  unfold Differentiates
  rw [ae_iff]
  let Bad : Set (Euc d) :=
    {z | ¬ ∀ ε > 0, ∃ δ > 0, ∀ R ∈ B, z ∈ R → Metric.diam R < δ →
      |setAvg d R (E.indicator (fun _ => (1 : ℝ))) - (E.indicator (fun _ => (1 : ℝ))) z| < ε}
  let BadM : ℕ → Set (Euc d) := fun m =>
    {z | ∀ δ > 0, ∃ R ∈ B, z ∈ R ∧ Metric.diam R < δ ∧
      1 / ((m : ℝ) + 2) ≤
        |setAvg d R (E.indicator (fun _ => (1 : ℝ))) - (E.indicator (fun _ => (1 : ℝ))) z|}
  have hBad_sub : Bad ⊆ ⋃ m : ℕ, BadM m := by
    intro z hz
    dsimp only [Bad, Set.mem_ofPred_eq] at hz
    push Not at hz
    obtain ⟨ε, hε_pos, hδ⟩ := hz
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm_le : 1 / ((m : ℝ) + 2) ≤ ε := by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      rw [div_le_iff₀ hm_pos]
      have h1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hm
      nlinarith
    refine Set.mem_iUnion.mpr ⟨m, fun δ hδ_pos => ?_⟩
    obtain ⟨R, hRB, hzR, hdiam, hge⟩ := hδ δ hδ_pos
    exact ⟨R, hRB, hzR, hdiam, hm_le.trans hge⟩
  refine measure_mono_null hBad_sub (measure_iUnion_null fun m => ?_)
  set α : ℝ := 1 / ((m : ℝ) + 2)
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := by
    dsimp only [α]; rw [div_lt_one (by positivity)]; linarith
  have hα2_pos : 0 < α / 2 := by positivity
  have hα2_lt1 : α / 2 < 1 := by linarith
  set K_m : ℝ := 2 + 2 * C * (α / 2) ^ (-p)
  have hKm_pos : 0 < K_m := by positivity
  have hvol_le : ∀ η : ℝ, 0 < η → volume (BadM m) ≤ ENNReal.ofReal (K_m * η) := by
    intro η hη_pos
    obtain ⟨U, hEU, hU_open, _hU_fin, hUE_lt⟩ :=
      hE_meas.exists_isOpen_sdiff_lt (ne_of_lt hE_fin) (ENNReal.ofReal_pos.mpr hη_pos).ne'
    obtain ⟨K, hKE, hK_cpt, hEK_lt⟩ :=
      hE_meas.exists_isCompact_sdiff_lt (ne_of_lt hE_fin) (ENNReal.ofReal_pos.mpr hη_pos).ne'
    have hUE_meas : MeasurableSet (U \ E) := hU_open.measurableSet.diff hE_meas
    have hEK_meas : MeasurableSet (E \ K) := hE_meas.diff hK_cpt.isClosed.measurableSet
    have hUE_fin : volume (U \ E) < ⊤ := lt_trans hUE_lt ENNReal.ofReal_lt_top
    have hEK_fin : volume (E \ K) < ⊤ := lt_trans hEK_lt ENNReal.ofReal_lt_top
    have hBadM_sub : BadM m ⊆
        (U \ E) ∪ (E \ K) ∪
        {z | ENNReal.ofReal (α / 2) < maxOp d B ((U \ E).indicator (fun _ => (1 : ℝ))) z} ∪
        {z | ENNReal.ofReal (α / 2) < maxOp d B ((E \ K).indicator (fun _ => (1 : ℝ))) z} := by
      intro z hz
      by_cases hzU : z ∈ U
      · by_cases hzE : z ∈ E
        · -- `z ∈ E ⊆ U`: small `R ∈ B` around `z` stay inside `U`.
          obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.isOpen_iff.mp hU_open z hzU
          obtain ⟨R, hRB, hzR, hdiam, hge⟩ := hz δ₀ hδ₀_pos
          obtain ⟨hR_open, hR_bdd, _⟩ := hBF.1 R hRB
          have hR_sub_U : R ⊆ U := fun x hx =>
            hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.dist_le_diam_of_mem hR_bdd hx hzR) hdiam))
          have hR_pos : 0 < volume R := hR_open.measure_pos volume ⟨z, hzR⟩
          have hR_fin : volume R < ⊤ := hR_bdd.measure_lt_top
          have hR_rpos : 0 < (volume R).toReal := ENNReal.toReal_pos hR_pos.ne' hR_fin.ne
          have hER_le : volume (E ∩ R) ≤ volume R := measure_mono Set.inter_subset_right
          have havg_eq := setAvg_indicator_eq hE_meas (R := R)
          have havg_le1 : setAvg d R (E.indicator (fun _ => (1 : ℝ))) ≤ 1 := by
            rw [havg_eq, div_le_one hR_rpos]
            exact ENNReal.toReal_mono hR_fin.ne hER_le
          have hind_z : (E.indicator (fun _ => (1 : ℝ))) z = 1 := Set.indicator_of_mem hzE _
          rw [hind_z, abs_of_nonpos (by linarith)] at hge
          have hpart : R = (E ∩ R) ∪ ((U \ E) ∩ R) := by
            ext x; constructor
            · intro hxR
              by_cases hxE : x ∈ E
              · exact Or.inl ⟨hxE, hxR⟩
              · exact Or.inr ⟨⟨hR_sub_U hxR, hxE⟩, hxR⟩
            · rintro (⟨_, hxR⟩ | ⟨_, hxR⟩) <;> exact hxR
          have hdisj : Disjoint (E ∩ R) ((U \ E) ∩ R) :=
            Set.disjoint_left.mpr fun _ h1 h2 => h2.1.2 h1.1
          have hvol_add : volume R = volume (E ∩ R) + volume ((U \ E) ∩ R) := by
            conv_lhs => rw [hpart]
            exact measure_union hdisj (hUE_meas.inter hR_open.measurableSet)
          have hvol_toReal : (volume R).toReal =
              (volume (E ∩ R)).toReal + (volume ((U \ E) ∩ R)).toReal := by
            rw [hvol_add, ENNReal.toReal_add
              (ne_of_lt (lt_of_le_of_lt hER_le hR_fin))
              (ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hR_fin))]
          have hdiff_eq : 1 - setAvg d R (E.indicator (fun _ => (1 : ℝ))) =
              (volume ((U \ E) ∩ R)).toReal / (volume R).toReal := by
            rw [havg_eq, one_sub_div (ne_of_gt hR_rpos), hvol_toReal]; ring
          have hlavg_ge : ENNReal.ofReal α ≤
              lavg d R (fun x => ENNReal.ofReal |((U \ E).indicator (fun _ => (1 : ℝ))) x|) := by
            unfold lavg
            rw [lintegral_indicator_abs_eq_volume_inter hUE_meas hR_open.measurableSet,
                ENNReal.le_div_iff_mul_le (Or.inl hR_pos.ne') (Or.inl hR_fin.ne)]
            have h1 : α * (volume R).toReal ≤ (volume ((U \ E) ∩ R)).toReal := by
              rw [← le_div_iff₀ hR_rpos]; linarith
            calc ENNReal.ofReal α * volume R
                = ENNReal.ofReal α * ENNReal.ofReal (volume R).toReal := by
                  rw [ENNReal.ofReal_toReal hR_fin.ne]
              _ = ENNReal.ofReal (α * (volume R).toReal) :=
                  (ENNReal.ofReal_mul (le_of_lt hα_pos)).symm
              _ ≤ ENNReal.ofReal (volume ((U \ E) ∩ R)).toReal := ENNReal.ofReal_le_ofReal h1
              _ = volume ((U \ E) ∩ R) :=
                  ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hR_fin))
          refine Or.inl (Or.inr ?_)
          simp only [Set.mem_ofPred_eq, maxOp]
          have hstrict : ENNReal.ofReal (α / 2) < ENNReal.ofReal α :=
            (ENNReal.ofReal_lt_ofReal_iff hα_pos).mpr (by linarith)
          exact lt_of_lt_of_le hstrict (hlavg_ge.trans
            (le_iSup_of_le R (le_iSup_of_le hRB (le_iSup_of_le hzR le_rfl))))
        · exact Or.inl (Or.inl (Or.inl ⟨hzU, hzE⟩))
      · -- `z ∉ U`, hence `z ∉ E` and `z ∈ Kᶜ` (open).
        have hzE : z ∉ E := fun h => hzU (hEU h)
        have hzKc : z ∈ Kᶜ := fun h => hzE (hKE h)
        obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.isOpen_iff.mp hK_cpt.isClosed.isOpen_compl z hzKc
        obtain ⟨R, hRB, hzR, hdiam, hge⟩ := hz δ₀ hδ₀_pos
        obtain ⟨hR_open, hR_bdd, _⟩ := hBF.1 R hRB
        have hR_sub_Kc : R ⊆ Kᶜ := fun x hx =>
          hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.dist_le_diam_of_mem hR_bdd hx hzR) hdiam))
        have hR_pos : 0 < volume R := hR_open.measure_pos volume ⟨z, hzR⟩
        have hR_fin : volume R < ⊤ := hR_bdd.measure_lt_top
        have hR_rpos : 0 < (volume R).toReal := ENNReal.toReal_pos hR_pos.ne' hR_fin.ne
        have havg_eq := setAvg_indicator_eq hE_meas (R := R)
        have havg_nn : 0 ≤ setAvg d R (E.indicator (fun _ => (1 : ℝ))) := by
          rw [havg_eq]; positivity
        have hind_z : (E.indicator (fun _ => (1 : ℝ))) z = 0 := Set.indicator_of_notMem hzE _
        rw [hind_z, sub_zero, abs_of_nonneg havg_nn] at hge
        have hinter_eq : E ∩ R = (E \ K) ∩ R := by
          ext x; constructor
          · rintro ⟨hxE, hxR⟩; exact ⟨⟨hxE, hR_sub_Kc hxR⟩, hxR⟩
          · rintro ⟨⟨hxE, _⟩, hxR⟩; exact ⟨hxE, hxR⟩
        have hlavg_ge : ENNReal.ofReal α ≤
            lavg d R (fun x => ENNReal.ofReal |((E \ K).indicator (fun _ => (1 : ℝ))) x|) := by
          unfold lavg
          rw [lintegral_indicator_abs_eq_volume_inter hEK_meas hR_open.measurableSet,
              ← hinter_eq, ENNReal.le_div_iff_mul_le (Or.inl hR_pos.ne') (Or.inl hR_fin.ne)]
          have h1 : α * (volume R).toReal ≤ (volume (E ∩ R)).toReal := by
            rw [← le_div_iff₀ hR_rpos, ← havg_eq]; exact hge
          calc ENNReal.ofReal α * volume R
              = ENNReal.ofReal α * ENNReal.ofReal (volume R).toReal := by
                rw [ENNReal.ofReal_toReal hR_fin.ne]
            _ = ENNReal.ofReal (α * (volume R).toReal) :=
                (ENNReal.ofReal_mul (le_of_lt hα_pos)).symm
            _ ≤ ENNReal.ofReal (volume (E ∩ R)).toReal := ENNReal.ofReal_le_ofReal h1
            _ = volume (E ∩ R) :=
                ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hR_fin))
        refine Or.inr ?_
        simp only [Set.mem_ofPred_eq, maxOp]
        have hstrict : ENNReal.ofReal (α / 2) < ENNReal.ofReal α :=
          (ENNReal.ofReal_lt_ofReal_iff hα_pos).mpr (by linarith)
        exact lt_of_lt_of_le hstrict (hlavg_ge.trans
          (le_iSup_of_le R (le_iSup_of_le hRB (le_iSup_of_le hzR le_rfl))))
    have hrwt1 := rwt_apply_of_lt_top hC hUE_meas hUE_fin hα2_pos hα2_lt1
    have hrwt2 := rwt_apply_of_lt_top hC hEK_meas hEK_fin hα2_pos hα2_lt1
    calc volume (BadM m)
        ≤ volume (U \ E) + volume (E \ K) +
            volume {z | ENNReal.ofReal (α / 2) < maxOp d B ((U \ E).indicator (fun _ => (1 : ℝ))) z} +
            volume {z | ENNReal.ofReal (α / 2) < maxOp d B ((E \ K).indicator (fun _ => (1 : ℝ))) z} :=
          (measure_mono hBadM_sub).trans
            ((measure_union_le _ _).trans (add_le_add
              ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η +
            ENNReal.ofReal (C * (α / 2) ^ (-p)) * ENNReal.ofReal η +
            ENNReal.ofReal (C * (α / 2) ^ (-p)) * ENNReal.ofReal η := by
          gcongr
          · exact hrwt1.trans (mul_le_mul_right (le_of_lt hUE_lt) _)
          · exact hrwt2.trans (mul_le_mul_right (le_of_lt hEK_lt) _)
      _ = ENNReal.ofReal (K_m * η) := by
          rw [← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (le_of_lt hη_pos) (le_of_lt hη_pos),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [K_m]; ring
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have h1 := hvol_le ((ε : ℝ) / K_m) (div_pos hε_pos hKm_pos)
  rw [mul_div_cancel₀ _ (ne_of_gt hKm_pos), ENNReal.ofReal_coe_nnreal] at h1
  exact h1

lemma isDensityBasis_of_rwt {d : ℕ} [NeZero d] {B : Set (Set (Euc d))} {p : ℝ}
    (hBF : IsHomothecyInvariantBFBasis d B) (hRWT : HasRestrictedWeakType d B p) :
    IsDensityBasis d B := by
  refine ⟨hBF, fun E hE_meas => ?_⟩
  let Qbox : ℕ → Set (Euc d) := fun N => axisCube (fun _ => -((N + 1 : ℕ) : ℝ)) (2 * ((N + 1 : ℕ) : ℝ))
  have hQ_open : ∀ N, IsOpen (Qbox N) := fun N => isOpen_axisCube _ _
  have hQ_fin : ∀ N, volume (Qbox N) < ⊤ := fun N =>
    (isBounded_axisCube _ (by positivity)).measure_lt_top
  have hQ_cover : (⋃ N : ℕ, Qbox N) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let M : ℝ := (Finset.univ : Finset (Fin d)).sup' Finset.univ_nonempty (fun i => |x i|)
    obtain ⟨N, hN⟩ := exists_nat_gt M
    refine ⟨N, fun i _ => ?_⟩
    have hxi : |x i| ≤ M := Finset.le_sup' (fun j => |x j|) (Finset.mem_univ i)
    have hlt : |x i| < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [abs_lt] at hlt
    constructor <;> linarith
  have hdiff_N : ∀ N : ℕ, Differentiates d B ((E ∩ Qbox N).indicator (fun _ => (1 : ℝ))) :=
    fun N => differentiates_indicator_of_finite hBF hRWT
      (hE_meas.inter (hQ_open N).measurableSet)
      (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (hQ_fin N))
  unfold Differentiates at hdiff_N ⊢
  have hall : ∀ᵐ z ∂volume, ∀ N : ℕ,
      ∀ ε > 0, ∃ δ > 0, ∀ R ∈ B, z ∈ R → Metric.diam R < δ →
        |setAvg d R ((E ∩ Qbox N).indicator (fun _ => (1 : ℝ))) -
          ((E ∩ Qbox N).indicator (fun _ => (1 : ℝ))) z| < ε :=
    ae_all_iff.mpr hdiff_N
  filter_upwards [hall] with z hz ε hε_pos
  have hz_mem : z ∈ ⋃ N : ℕ, Qbox N := by rw [hQ_cover]; exact Set.mem_univ z
  obtain ⟨N, hzN⟩ := Set.mem_iUnion.mp hz_mem
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.isOpen_iff.mp (hQ_open N) z hzN
  obtain ⟨δ₁, hδ₁_pos, hR₁⟩ := hz N ε hε_pos
  refine ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos, fun R hRB hzR hdiam => ?_⟩
  obtain ⟨_, hR_bdd, _⟩ := hBF.1 R hRB
  have hR_sub : R ⊆ Qbox N := fun x hx =>
    hball (Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.dist_le_diam_of_mem hR_bdd hx hzR) (lt_of_lt_of_le hdiam (min_le_left _ _))))
  have havg_eq : setAvg d R (E.indicator (fun _ => (1 : ℝ))) =
      setAvg d R ((E ∩ Qbox N).indicator (fun _ => (1 : ℝ))) := by
    unfold setAvg
    congr 1
    refine setIntegral_congr_fun (hBF.1 R hRB).1.measurableSet fun x hx => ?_
    by_cases hxE : x ∈ E
    · simp [hxE, hR_sub hx]
    · simp [hxE]
  have hind_eq : (E.indicator (fun _ => (1 : ℝ))) z =
      ((E ∩ Qbox N).indicator (fun _ => (1 : ℝ))) z := by
    by_cases hzE : z ∈ E
    · simp [hzE, hzN]
    · simp [hzE]
  rw [havg_eq, hind_eq]
  exact hR₁ R hRB hzR (lt_of_lt_of_le hdiam (min_le_right _ _))

end HaloBounds

/-! ### Main Theorem: Proposition 8.2 -/

open HaloBounds in
/-- **Proposition 8.2 (Upper halo bound and density).** -/
theorem prop_8_2_upper_halo_proved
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
  have hBF := isHomothecyInvariantBFBasis_of_prototypes d hd p hp seq G hG_open hG_sub hG_loss
  have hRWT := hasRestrictedWeakType_of_prototypes d hd HL p hp seq hU hP G hG_open hG_sub hG_loss
  exact ⟨isDensityBasis_of_rwt hBF hRWT, hRWT, upper_halo_of_rwt hRWT⟩

end HaloDisproof
