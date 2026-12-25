/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Proofs.SmoothJordanGridTree
public import HaloDisproof.Proofs.SmoothJordanCurve
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Euler Tour Single-Cycle Theorem and Rounded-Boundary Primitives for a Grid Tree

Proves:
1. For any `IsGridTree S E`, the transition map `tourNext E (v, d)` on `S × Fin 4` is a single
   cycle of length `4 * S.card` starting at `((0, 0), 0)`.
2. For any `RoundedParams` (`0 < r`, `0 < w`, `w + r < a - r`, `a + r < 1 / 2`), expanding each
   state in the cycle into 2 (non-edge) or 6 (tree-edge) elementary constant-speed `SmoothPiece`s
   gives a cyclic array of `SmoothPiece`s with matching endpoints and tangents, injective on each
   half-open piece, and pairwise disjoint across all pieces. -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open MeasureTheory Set Finset Filter Topology
open scoped ENNReal NNReal Classical

/-- Construct a `Euc 2` point from coordinates `(x, y)`. -/
def mkEuc2 (x y : ℝ) : Euc 2 := fun i => if i = 0 then x else y

@[simp] lemma mkEuc2_zero (x y : ℝ) : mkEuc2 x y 0 = x := rfl
@[simp] lemma mkEuc2_one (x y : ℝ) : mkEuc2 x y 1 = y := rfl

lemma mkEuc2_ext {x₁ y₁ x₂ y₂ : ℝ} (hx : x₁ = x₂) (hy : y₁ = y₂) :
    mkEuc2 x₁ y₁ = mkEuc2 x₂ y₂ := by
  subst hx; subst hy; rfl

lemma mkEuc2_inj {x₁ y₁ x₂ y₂ : ℝ} (h : mkEuc2 x₁ y₁ = mkEuc2 x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨congrFun h 0, congrFun h 1⟩

lemma mkEuc2_add (x₁ y₁ x₂ y₂ : ℝ) :
    mkEuc2 x₁ y₁ + mkEuc2 x₂ y₂ = mkEuc2 (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> simp [mkEuc2]

/-- Counter-clockwise rotation of `(x, y)` by `d * 90°`. -/
def rot2 (d : Fin 4) (x y : ℝ) : Euc 2 :=
  match d with
  | ⟨0, _⟩ => mkEuc2 x y
  | ⟨1, _⟩ => mkEuc2 (-y) x
  | ⟨2, _⟩ => mkEuc2 (-x) (-y)
  | ⟨3, _⟩ => mkEuc2 y (-x)

lemma rot2_add (d : Fin 4) (x₁ y₁ x₂ y₂ : ℝ) :
    rot2 d (x₁ + x₂) (y₁ + y₂) = rot2 d x₁ y₁ + rot2 d x₂ y₂ := by
  fin_cases d <;> ext i <;> fin_cases i <;> simp [rot2, mkEuc2] <;> ring

lemma rot2_succ (d : Fin 4) (x y : ℝ) : rot2 (d + 1) x y = rot2 d (-y) x := by
  fin_cases d <;> ext i <;> fin_cases i <;> simp [rot2, mkEuc2]

lemma rot2_add2 (d : Fin 4) (x y : ℝ) : rot2 (d + 2) x y = rot2 d (-x) (-y) := by
  fin_cases d <;> ext i <;> fin_cases i <;> simp [rot2, mkEuc2]

lemma rot2_add3 (d : Fin 4) (x y : ℝ) : rot2 (d + 3) x y = rot2 d y (-x) := by
  fin_cases d <;> ext i <;> fin_cases i <;> simp [rot2, mkEuc2]

lemma rot2_inj (d : Fin 4) {x₁ y₁ x₂ y₂ : ℝ} (h : rot2 d x₁ y₁ = rot2 d x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases d <;> simp [rot2, mkEuc2] at h0 h1 <;> constructor <;> linarith

/-- Center of cell `v ∈ ℤ²` in unit grid coordinates. -/
def cellOrigin (v : ℤ × ℤ) : Euc 2 := mkEuc2 (v.1 : ℝ) (v.2 : ℝ)

lemma cellOrigin_gridStep (v : ℤ × ℤ) (d : Fin 4) :
    cellOrigin (gridStep v d) = cellOrigin v + rot2 d 1 0 := by
  fin_cases d <;> ext i <;> fin_cases i <;> simp [cellOrigin, gridStep, rot2, mkEuc2] <;> ring

/-- Local coordinates `(x, y)` of a point `z` in cell `v`'s frame rotated by `d`:
`z = cellOrigin v + rot2 d (localX v d z) (localY v d z)`. -/
def localX (v : ℤ × ℤ) (d : Fin 4) (z : Euc 2) : ℝ :=
  let dx := z 0 - (v.1 : ℝ)
  let dy := z 1 - (v.2 : ℝ)
  match d with
  | ⟨0, _⟩ => dx
  | ⟨1, _⟩ => dy
  | ⟨2, _⟩ => -dx
  | ⟨3, _⟩ => -dy

def localY (v : ℤ × ℤ) (d : Fin 4) (z : Euc 2) : ℝ :=
  let dx := z 0 - (v.1 : ℝ)
  let dy := z 1 - (v.2 : ℝ)
  match d with
  | ⟨0, _⟩ => dy
  | ⟨1, _⟩ => -dx
  | ⟨2, _⟩ => -dy
  | ⟨3, _⟩ => dx

lemma localXY_spec (v : ℤ × ℤ) (d : Fin 4) (z : Euc 2) :
    cellOrigin v + rot2 d (localX v d z) (localY v d z) = z := by
  fin_cases d <;> ext i <;> fin_cases i <;>
    simp [cellOrigin, rot2, localX, localY, mkEuc2]

lemma localX_cellOrigin_add_rot2 (v : ℤ × ℤ) (d : Fin 4) (x y : ℝ) :
    localX v d (cellOrigin v + rot2 d x y) = x := by
  fin_cases d <;> simp [cellOrigin, rot2, localX, mkEuc2]

lemma localY_cellOrigin_add_rot2 (v : ℤ × ℤ) (d : Fin 4) (x y : ℝ) :
    localY v d (cellOrigin v + rot2 d x y) = y := by
  fin_cases d <;> simp [cellOrigin, rot2, localY, mkEuc2]

lemma hasDerivAt_mkEuc2 {f g : ℝ → ℝ} {f' g' s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t => mkEuc2 (f t) (g t)) (mkEuc2 f' g') s := by
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  · simpa [mkEuc2] using hf
  · simpa [mkEuc2] using hg

lemma hasDerivAt_cellOrigin_add_rot2 (v : ℤ × ℤ) (d : Fin 4)
    {f g : ℝ → ℝ} {f' g' s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t => cellOrigin v + rot2 d (f t) (g t)) (rot2 d f' g') s := by
  have h1 : HasDerivAt (fun t => rot2 d (f t) (g t)) (rot2 d f' g') s := by
    fin_cases d
    · exact hasDerivAt_mkEuc2 hf hg
    · exact hasDerivAt_mkEuc2 hf.neg hg |> fun _ => hasDerivAt_mkEuc2 hg.neg hf
    · exact hasDerivAt_mkEuc2 hf.neg hg.neg
    · exact hasDerivAt_mkEuc2 hg hf.neg
  simpa using h1.const_add (cellOrigin v)

lemma continuous_rot2_comp (d : Fin 4) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => rot2 d (f t) (g t)) := by
  rw [continuous_pi_iff]
  intro i; fin_cases d <;> fin_cases i <;> simp [rot2, mkEuc2] <;> fun_prop

lemma rot2_ne_zero (d : Fin 4) {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : rot2 d x y ≠ 0 := by
  intro h0
  have hxy : x = 0 ∧ y = 0 := by
    have : rot2 d x y = rot2 d 0 0 := by
      rw [h0]; fin_cases d <;> ext i <;> fin_cases i <;> simp [rot2, mkEuc2]
    exact rot2_inj d this
  rcases h with hx | hy
  · exact hx hxy.1
  · exact hy hxy.2

/-! ### Part 1: Single-Cycle Euler Tour on `S × Fin 4` -/

/-- State transition of the boundary Euler tour on `ℤ² × Fin 4`. -/
def tourNext (E : (ℤ × ℤ) → Fin 4 → Bool) (q : (ℤ × ℤ) × Fin 4) : (ℤ × ℤ) × Fin 4 :=
  if E q.1 q.2 then (gridStep q.1 q.2, q.2 + 3) else (q.1, q.2 + 1)

/-- For any embedded grid tree `IsGridTree S E`, there is a cyclic enumeration `cyc` of length
`4 * S.card` visiting every state `(v, d)` (`v ∈ S`, `d : Fin 4`) exactly once in `tourNext E` order. -/
theorem exists_euler_cycle {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool}
    (hT : IsGridTree S E) :
    ∃ cyc : List ((ℤ × ℤ) × Fin 4),
      cyc.length = 4 * S.card ∧
      cyc.Nodup ∧
      (∀ q, q ∈ cyc ↔ q.1 ∈ S) ∧
      ∀ (i : ℕ) (hi : i < cyc.length),
        cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)) =
          tourNext E (cyc[i]'hi) := by
  induction hT with
  | single =>
    refine ⟨[((0, 0), 0), ((0, 0), 1), ((0, 0), 2), ((0, 0), 3)], ?_, ?_, ?_, ?_⟩
    · simp
    · decide
    · intro ⟨v, d⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> rfl
      · rintro rfl; fin_cases d <;> simp
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i <;> simp [tourNext]
  | @attach S E hT' u d₀ hu hw ih =>
    rcases ih with ⟨cyc, hlen, hnodup, hmem, hstep⟩
    let w := gridStep u d₀
    let E' : (ℤ × ℤ) → Fin 4 → Bool := fun v dir =>
      if (v = u ∧ dir = d₀) ∨ (v = w ∧ dir = d₀ + 2) then true else E v dir
    have hE_ud0 : E u d₀ = false := by
      by_contra htrue
      have h1 : E u d₀ = true := Bool.eq_true_of_not_eq_false htrue
      exact hw (hT'.edge_mem h1).2
    have hE_w : ∀ d : Fin 4, E w d = false := by
      intro d
      by_contra htrue
      exact hw (hT'.edge_mem (Bool.eq_true_of_not_eq_false htrue)).1
    -- Locate `(u, d₀)` in `cyc` at some index `p < cyc.length`.
    have hud0_mem : (u, d₀) ∈ cyc := (hmem (u, d₀)).mpr hu
    rcases List.getElem_of_mem hud0_mem with ⟨p, hp, hcyc_p⟩
    -- Splice the 4 new states of `w` immediately after index `p`!
    let pre := cyc.take (p + 1)
    let suf := cyc.drop (p + 1)
    let ins : List ((ℤ × ℤ) × Fin 4) := [(w, d₀ + 3), (w, d₀), (w, d₀ + 1), (w, d₀ + 2)]
    let cyc' := pre ++ ins ++ suf
    have hpre_len : pre.length = p + 1 := List.length_take_of_le (by omega)
    have hsuf_len : suf.length = cyc.length - (p + 1) := List.length_drop
    have hcyc'_len : cyc'.length = cyc.length + 4 := by
      simp [cyc', pre, suf, ins, hpre_len, hsuf_len]; omega
    have hcard' : (insert w S).card = S.card + 1 := Finset.card_insert_of_notMem hw
    have hlen' : cyc'.length = 4 * (insert w S).card := by omega
    have hcyc_split : pre ++ suf = cyc := List.take_append_drop (p + 1) cyc
    have hins_nodup : ins.Nodup := by
      dsimp only [ins]
      fin_cases d₀ <;> simp
    have hins_disj : ∀ q ∈ ins, q ∉ cyc := by
      intro q hq hq_cyc
      have hqS : q.1 ∈ S := (hmem q).mp hq_cyc
      have hqw : q.1 = gridStep u d₀ := by
        simp only [ins, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> rfl
      exact hw (hqw ▸ hqS)
    have hnodup' : cyc'.Nodup := by
      have hps_nodup : (pre ++ suf).Nodup := hcyc_split.symm ▸ hnodup
      rw [List.nodup_append] at hps_nodup
      dsimp only [cyc']
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hps_nodup.1, hins_nodup, fun a ha b hb hab => ?_⟩, hps_nodup.2.1, ?_⟩
      · subst hab; exact hins_disj a hb (hcyc_split ▸ List.mem_append_left suf ha)
      · intro a ha b hb hab
        subst hab
        rcases List.mem_append.mp ha with ha_pre | ha_ins
        · exact hps_nodup.2.2 a ha_pre a hb rfl
        · exact hins_disj a ha_ins (hcyc_split ▸ List.mem_append_right pre hb)
    have hmem' : ∀ q, q ∈ cyc' ↔ q.1 ∈ insert w S := by
      intro ⟨v, d⟩
      simp only [cyc', List.mem_append, Finset.mem_insert]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inr ((hmem _).mp (hcyc_split ▸ List.mem_append_left suf h))
        · simp only [ins, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Or.inl rfl
        · exact Or.inr ((hmem _).mp (hcyc_split ▸ List.mem_append_right pre h))
      · rintro (rfl | hvS)
        · left; right
          have : d = d₀ + 3 ∨ d = d₀ ∨ d = d₀ + 1 ∨ d = d₀ + 2 := by
            fin_cases d₀ <;> fin_cases d <;> simp
          simp only [ins, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
          exact this
        · have hmem_cyc : (v, d) ∈ pre ++ suf := hcyc_split.symm ▸ (hmem (v, d)).mpr hvS
          rcases List.mem_append.mp hmem_cyc with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
    -- Helper to read elements of `cyc'`.
    have get_pre : ∀ (j : ℕ) (hj : j ≤ p),
        cyc'[j]'(by omega) = cyc[j]'(by omega) := by
      intro j hj
      have h1 : j < (pre ++ ins).length := by simp [hpre_len, ins]; omega
      have h2 : j < pre.length := by omega
      simp only [cyc', List.getElem_append_left h1, List.getElem_append_left h2, pre, List.getElem_take]
    have get_ins : ∀ (r : ℕ) (hr : r < 4),
        cyc'[p + 1 + r]'(by omega) = ins[r]'(by simpa [ins] using hr) := by
      intro r hr
      have h1 : p + 1 + r < (pre ++ ins).length := by simp [hpre_len, ins]; omega
      have h2 : pre.length ≤ p + 1 + r := by omega
      simp only [cyc', List.getElem_append_left h1, List.getElem_append_right h2]
      congr 1; omega
    have get_suf : ∀ (j : ℕ) (hj1 : p + 5 ≤ j) (hj2 : j < cyc'.length),
        cyc'[j]'hj2 = cyc[j - 4]'(by omega) := by
      intro j hj1 hj2
      have h1 : (pre ++ ins).length ≤ j := by simp [hpre_len, ins]; omega
      simp only [cyc', List.getElem_append_right h1, suf, List.getElem_drop]
      congr 1; simp [hpre_len, ins]; omega
    -- Helper comparing `tourNext E'` vs `tourNext E` on states `≠ (u, d₀)` in `cyc`.
    have hnext_eq : ∀ q ∈ cyc, q ≠ (u, d₀) → tourNext E' q = tourNext E q := by
      intro q hq hne
      have hqS : q.1 ∈ S := (hmem q).mp hq
      have hqw : q.1 ≠ gridStep u d₀ := fun h => hw (h ▸ hqS)
      have hEq : E' q.1 q.2 = E q.1 q.2 := by
        dsimp only [E']
        rw [ite_eq_right]
        rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact hne (Prod.ext h1 h2)
        · exact hqw h1
      simp only [tourNext, hEq]
    have htour_false : ∀ (v : ℤ × ℤ) (d : Fin 4), E' v d = false →
        tourNext E' (v, d) = (v, d + 1) := fun v d h => by
      unfold tourNext; simp [h]
    -- Verify the successor transition for every index `i < cyc'.length`.
    refine ⟨cyc', hlen', hnodup', hmem', fun i hi => ?_⟩
    by_cases hi_lt : i < p
    · -- `i < p`: both `i` and `i + 1` lie in `pre`.
      have hmod : (i + 1) % cyc'.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      have hmod0 : (i + 1) % cyc.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      rw [get_pre (i + 1) (by omega), get_pre i (by omega)]
      have hne : cyc[i]'(by omega) ≠ (u, d₀) := by
        rw [← hcyc_p]
        exact fun h => Nat.ne_of_lt hi_lt ((List.Nodup.getElem_inj_iff hnodup).mp h)
      rw [hnext_eq _ (List.getElem_mem _) hne]
      simpa [hmod0] using hstep i (by omega)
    · by_cases hi_p : i = p
      · -- `i = p`: `(u, d₀) → (w, d₀ + 3)`!
        have hmod : (i + 1) % cyc'.length = p + 1 := by rw [hi_p]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        have hlhs : cyc'[p + 1]'(by omega) = (w, d₀ + 3) := by
          simpa [ins] using get_ins 0 (by omega)
        have hrhs : cyc'[i]'hi = (u, d₀) := by
          simpa [hi_p] using (get_pre p le_rfl).trans hcyc_p
        rw [hlhs, hrhs]
        simp [tourNext, w]
      · by_cases hi_ins0 : i = p + 1
        · have hmod : (i + 1) % cyc'.length = p + 1 + 1 := by rw [hi_ins0]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          have hcur : cyc'[i]'hi = (w, d₀ + 3) := by
            simpa [hi_ins0, ins] using get_ins 0 (by omega)
          have hnxt : cyc'[p + 1 + 1]'(by omega) = (w, d₀) := by
            simpa [ins] using get_ins 1 (by omega)
          rw [hcur, hnxt]
          have hfalse : E' w (d₀ + 3) = false := by
            dsimp only [E']; rw [ite_eq_right, hE_w]
            rintro (⟨h1, _⟩ | ⟨_, h2⟩)
            · have : w ∈ S := h1 ▸ hu; exact hw this
            · fin_cases d₀ <;> simp at h2
          have hd_next : (d₀ + 3 : Fin 4) + 1 = d₀ := by fin_cases d₀ <;> rfl
          exact ((htour_false w (d₀ + 3) hfalse).trans (by rw [hd_next])).symm
        · by_cases hi_ins1 : i = p + 2
          · have hmod : (i + 1) % cyc'.length = p + 1 + 2 := by
              rw [hi_ins1, Nat.mod_eq_of_lt (by omega)]
            simp only [hmod]
            have hcur : cyc'[i]'hi = (w, d₀) := by
              simpa [hi_ins1, ins, Nat.add_assoc] using get_ins 1 (by omega)
            have hnxt : cyc'[p + 1 + 2]'(by omega) = (w, d₀ + 1) := by
              simpa [ins] using get_ins 2 (by omega)
            rw [hcur, hnxt]
            have hfalse : E' w d₀ = false := by
              dsimp only [E']; rw [ite_eq_right, hE_w]
              rintro (⟨h1, _⟩ | ⟨_, h2⟩)
              · have : w ∈ S := h1 ▸ hu; exact hw this
              · fin_cases d₀ <;> simp at h2
            exact (htour_false w d₀ hfalse).symm
          · by_cases hi_ins2 : i = p + 3
            · have hmod : (i + 1) % cyc'.length = p + 1 + 3 := by
                rw [hi_ins2, Nat.mod_eq_of_lt (by omega)]
              simp only [hmod]
              have hcur : cyc'[i]'hi = (w, d₀ + 1) := by
                simpa [hi_ins2, ins, Nat.add_assoc] using get_ins 2 (by omega)
              have hnxt : cyc'[p + 1 + 3]'(by omega) = (w, d₀ + 2) := by
                simpa [ins] using get_ins 3 (by omega)
              rw [hcur, hnxt]
              have hfalse : E' w (d₀ + 1) = false := by
                dsimp only [E']; rw [ite_eq_right, hE_w]
                rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                · have : w ∈ S := h1 ▸ hu; exact hw this
                · fin_cases d₀ <;> simp at h2
              have hd_next : (d₀ + 1 : Fin 4) + 1 = d₀ + 2 := by fin_cases d₀ <;> rfl
              exact ((htour_false w (d₀ + 1) hfalse).trans (by rw [hd_next])).symm
            · by_cases hi_ins3 : i = p + 4
              · -- `i = p + 4`: `(w, d₀ + 2) → (u, d₀ + 1) = tourNext E (u, d₀) = cyc[(p + 1) % cyc.length]`!
                have hcur : cyc'[i]'hi = (w, d₀ + 2) := by
                  simpa [hi_ins3, ins, Nat.add_assoc] using get_ins 3 (by omega)
                rw [hcur]
                have hrhs : tourNext E' (w, d₀ + 2) = (u, d₀ + 1) := by
                  have htrue : E' w (d₀ + 2) = true := by simp [E']
                  simp only [tourNext, htrue, ↓reduceIte]
                  refine Prod.ext (gridStep_opp u d₀) ?_
                  fin_cases d₀ <;> rfl
                rw [hrhs]
                have hnext_old : cyc[(p + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = (u, d₀ + 1) := by
                  have := hstep p hp
                  rw [hcyc_p] at this
                  simpa [tourNext, hE_ud0] using this
                by_cases hplast : p + 1 = cyc.length
                · have hmod' : (i + 1) % cyc'.length = 0 := by
                    have : i + 1 = cyc'.length := by omega
                    rw [this, Nat.mod_self]
                  have hmod0 : (p + 1) % cyc.length = 0 := by rw [hplast, Nat.mod_self]
                  simp only [hmod']
                  rw [get_pre 0 (Nat.zero_le p)]
                  simpa [hmod0] using hnext_old
                · have hmod' : (i + 1) % cyc'.length = p + 5 := by
                    rw [hi_ins3, Nat.mod_eq_of_lt (by omega)]
                  have hmod0 : (p + 1) % cyc.length = p + 1 := Nat.mod_eq_of_lt (by omega)
                  simp only [hmod']
                  rw [get_suf (p + 5) le_rfl (by omega)]
                  simpa [hmod0] using hnext_old
              · -- `i ≥ p + 5`: `i` is in `suf`!
                have hi_ge : p + 5 ≤ i := by omega
                rw [get_suf i hi_ge hi]
                have hne : cyc[i - 4]'(by omega) ≠ (u, d₀) := by
                  rw [← hcyc_p]
                  exact fun h => by
                    have := (List.Nodup.getElem_inj_iff hnodup).mp h
                    omega
                rw [hnext_eq _ (List.getElem_mem _) hne]
                by_cases hilast : i + 1 = cyc'.length
                · have hmod' : (i + 1) % cyc'.length = 0 := by rw [hilast, Nat.mod_self]
                  have hmod0 : (i - 4 + 1) % cyc.length = 0 := by
                    have : i - 4 + 1 = cyc.length := by omega
                    rw [this, Nat.mod_self]
                  simp only [hmod']
                  rw [get_pre 0 (Nat.zero_le p)]
                  simpa [hmod0] using hstep (i - 4) (by omega)
                · have hmod' : (i + 1) % cyc'.length = i + 1 := Nat.mod_eq_of_lt (by omega)
                  have hmod0 : (i - 4 + 1) % cyc.length = i - 4 + 1 := Nat.mod_eq_of_lt (by omega)
                  simp only [hmod']
                  rw [get_suf (i + 1) (by omega) (by omega)]
                  have hidx : i + 1 - 4 = i - 4 + 1 := by omega
                  simpa [hmod0, hidx] using hstep (i - 4) (by omega)

/-! ### Part 2: Geometric Parameters and Elementary `SmoothPiece` Primitives -/

/-- Geometric parameters for the rounded square-and-bridge domain in unit grid coordinates. -/
structure RoundedParams where
  a : ℝ
  w : ℝ
  r : ℝ
  hr_pos : 0 < r
  hw_pos : 0 < w
  hwr_lt_ar : w + r < a - r
  har_lt_half : a + r < 1 / 2

namespace RoundedParams

lemma ha_lt_half (P : RoundedParams) : P.a < 1 / 2 := by linarith [P.hr_pos, P.har_lt_half]
lemma ha_pos (P : RoundedParams) : 0 < P.a := by linarith [P.hr_pos, P.hw_pos, P.hwr_lt_ar]
lemma har_pos (P : RoundedParams) : 0 < P.a - P.r := by linarith [P.hr_pos, P.hw_pos, P.hwr_lt_ar]
lemma hseg_full_pos (P : RoundedParams) : 0 < 2 * (P.a - P.r) := by linarith [P.har_pos]
lemma hseg_half_pos (P : RoundedParams) : 0 < P.a - P.w - 2 * P.r := by linarith [P.hwr_lt_ar]
lemma hseg_bridge_pos (P : RoundedParams) : 0 < 1 - 2 * P.a - 2 * P.r := by linarith [P.har_lt_half]
lemma harc_pos (P : RoundedParams) : 0 < Real.pi * P.r / 2 := by
  have := P.hr_pos; positivity

end RoundedParams

/-- Straight unit-speed segment in cell `v`'s `rot2 d` frame from `(x₀, y₀)` in direction `(ux, uy)`
(`ux ≠ 0 ∨ uy ≠ 0`) of positive length `len`. -/
def mkLinePiece (v : ℤ × ℤ) (d : Fin 4) (x₀ y₀ ux uy len : ℝ) (hlen : 0 < len)
    (hu : ux ≠ 0 ∨ uy ≠ 0) : SmoothPiece where
  len := len
  hlen := hlen
  pos := fun s => cellOrigin v + rot2 d (x₀ + s * ux) (y₀ + s * uy)
  vel := fun _ => rot2 d ux uy
  hderiv := fun s => by
    have hx : HasDerivAt (fun t : ℝ => x₀ + t * ux) ux s := by
      simpa using ((hasDerivAt_id s).mul_const ux).const_add x₀
    have hy : HasDerivAt (fun t : ℝ => y₀ + t * uy) uy s := by
      simpa using ((hasDerivAt_id s).mul_const uy).const_add y₀
    exact hasDerivAt_cellOrigin_add_rot2 v d hx hy
  hvel_cont := continuous_const
  hvel_ne := fun _ => rot2_ne_zero d hu

/-- Unit-speed quarter-circle arc in cell `v`'s `rot2 d` frame:
`s ↦ cellOrigin v + rot2 d (cx + sx * r * cos(s/r) + tx * r * sin(s/r)) (cy + sy * r * cos(s/r) + ty * r * sin(s/r))`.
Here `(sx, sy)` and `(tx, ty)` are orthonormal signed cardinal vectors, specifically we construct
the four concrete quarter-circle patterns directly. -/
def mkConvexArcPiece (P : RoundedParams) (v : ℤ × ℤ) (d : Fin 4) : SmoothPiece where
  len := Real.pi * P.r / 2
  hlen := P.harc_pos
  pos := fun s =>
    cellOrigin v + rot2 d (P.a - P.r + P.r * Real.cos (s / P.r)) (P.a - P.r + P.r * Real.sin (s / P.r))
  vel := fun s => rot2 d (-Real.sin (s / P.r)) (Real.cos (s / P.r))
  hderiv := fun s => by
    have hrne : P.r ≠ 0 := P.hr_pos.ne'
    have harg : HasDerivAt (fun t : ℝ => t / P.r) (1 / P.r) s := by
      simpa using (hasDerivAt_id s).div_const P.r
    have hx : HasDerivAt (fun t : ℝ => P.a - P.r + P.r * Real.cos (t / P.r)) (-Real.sin (s / P.r)) s := by
      have h1 := ((Real.hasDerivAt_cos (s / P.r)).comp s harg).const_mul P.r
      have h2 := h1.const_add (P.a - P.r)
      exact h2.congr_deriv (by field_simp [hrne])
    have hy : HasDerivAt (fun t : ℝ => P.a - P.r + P.r * Real.sin (t / P.r)) (Real.cos (s / P.r)) s := by
      have h1 := ((Real.hasDerivAt_sin (s / P.r)).comp s harg).const_mul P.r
      have h2 := h1.const_add (P.a - P.r)
      exact h2.congr_deriv (by field_simp [hrne])
    exact hasDerivAt_cellOrigin_add_rot2 v d hx hy
  hvel_cont := continuous_rot2_comp d (by fun_prop) (by fun_prop)
  hvel_ne := fun s => by
    apply rot2_ne_zero
    by_contra h
    push Not at h
    have hsq := Real.sin_sq_add_cos_sq (s / P.r)
    have h1 : Real.sin (s / P.r) = 0 := by linarith [h.1]
    rw [h1, h.2] at hsq; norm_num at hsq

/-- Lower concave arc (turning right from `(0, 1)` to `(1, 0)`) at `(a + r, -(w + r))`. -/
def mkConcaveArc1Piece (P : RoundedParams) (v : ℤ × ℤ) (d : Fin 4) : SmoothPiece where
  len := Real.pi * P.r / 2
  hlen := P.harc_pos
  pos := fun s =>
    cellOrigin v + rot2 d (P.a + P.r - P.r * Real.cos (s / P.r)) (-(P.w + P.r) + P.r * Real.sin (s / P.r))
  vel := fun s => rot2 d (Real.sin (s / P.r)) (Real.cos (s / P.r))
  hderiv := fun s => by
    have hrne : P.r ≠ 0 := P.hr_pos.ne'
    have harg : HasDerivAt (fun t : ℝ => t / P.r) (1 / P.r) s := by
      simpa using (hasDerivAt_id s).div_const P.r
    have hx : HasDerivAt (fun t : ℝ => P.a + P.r - P.r * Real.cos (t / P.r)) (Real.sin (s / P.r)) s := by
      have h1 := ((Real.hasDerivAt_cos (s / P.r)).comp s harg).const_mul P.r
      have h2 := (hasDerivAt_const s (P.a + P.r)).sub h1
      exact h2.congr_deriv (by field_simp [hrne]; ring)
    have hy : HasDerivAt (fun t : ℝ => -(P.w + P.r) + P.r * Real.sin (t / P.r)) (Real.cos (s / P.r)) s := by
      have h1 := ((Real.hasDerivAt_sin (s / P.r)).comp s harg).const_mul P.r
      have h2 := h1.const_add (-(P.w + P.r))
      exact h2.congr_deriv (by field_simp [hrne])
    exact hasDerivAt_cellOrigin_add_rot2 v d hx hy
  hvel_cont := continuous_rot2_comp d (by fun_prop) (by fun_prop)
  hvel_ne := fun s => by
    apply rot2_ne_zero
    by_contra h; push Not at h
    have hsq := Real.sin_sq_add_cos_sq (s / P.r)
    rw [h.1, h.2] at hsq; norm_num at hsq

/-- Second concave arc across a bridge (turning right from `(1, 0)` to `(0, -1)`)
at `(1 - a - r, -(w + r))` in cell `v`'s `rot2 d` frame. -/
def mkConcaveArc2Piece (P : RoundedParams) (v : ℤ × ℤ) (d : Fin 4) : SmoothPiece where
  len := Real.pi * P.r / 2
  hlen := P.harc_pos
  pos := fun s =>
    cellOrigin v + rot2 d (1 - P.a - P.r + P.r * Real.sin (s / P.r)) (-(P.w + P.r) + P.r * Real.cos (s / P.r))
  vel := fun s => rot2 d (Real.cos (s / P.r)) (-Real.sin (s / P.r))
  hderiv := fun s => by
    have hrne : P.r ≠ 0 := P.hr_pos.ne'
    have harg : HasDerivAt (fun t : ℝ => t / P.r) (1 / P.r) s := by
      simpa using (hasDerivAt_id s).div_const P.r
    have hx : HasDerivAt (fun t : ℝ => 1 - P.a - P.r + P.r * Real.sin (t / P.r)) (Real.cos (s / P.r)) s := by
      have h1 := ((Real.hasDerivAt_sin (s / P.r)).comp s harg).const_mul P.r
      have h2 := h1.const_add (1 - P.a - P.r)
      exact h2.congr_deriv (by field_simp [hrne])
    have hy : HasDerivAt (fun t : ℝ => -(P.w + P.r) + P.r * Real.cos (t / P.r)) (-Real.sin (s / P.r)) s := by
      have h1 := ((Real.hasDerivAt_cos (s / P.r)).comp s harg).const_mul P.r
      have h2 := h1.const_add (-(P.w + P.r))
      exact h2.congr_deriv (by field_simp [hrne])
    exact hasDerivAt_cellOrigin_add_rot2 v d hx hy
  hvel_cont := continuous_rot2_comp d (by fun_prop) (by fun_prop)
  hvel_ne := fun s => by
    apply rot2_ne_zero
    by_contra h; push Not at h
    have hsq := Real.sin_sq_add_cos_sq (s / P.r)
    have h2 : Real.sin (s / P.r) = 0 := by linarith [h.2]
    rw [h2, h.1] at hsq; norm_num at hsq

/-- Starting point of state `(v, d)`. -/
def stateStartPos (P : RoundedParams) (q : (ℤ × ℤ) × Fin 4) : Euc 2 :=
  cellOrigin q.1 + rot2 q.2 P.a (-(P.a - P.r))

/-- Starting unit tangent of state `(v, d)`. -/
def stateStartVel (q : (ℤ × ℤ) × Fin 4) : Euc 2 :=
  rot2 q.2 0 1

/-- Tag identifying each primitive piece uniquely by its geometric slot, used to prove pairwise
disjointness cleanly. -/
inductive PieceTag where
  | fullSide (v : ℤ × ℤ) (d : Fin 4)
  | lowerSide (v : ℤ × ℤ) (d : Fin 4)
  | upperSide (v : ℤ × ℤ) (d : Fin 4)
  | convexArc (v : ℤ × ℤ) (d : Fin 4)
  | concaveArc1 (v : ℤ × ℤ) (d : Fin 4)
  | concaveArc2 (v : ℤ × ℤ) (d : Fin 4)
  | bridgeSeg (v : ℤ × ℤ) (d : Fin 4)
  deriving DecidableEq

/-- The `SmoothPiece` associated with a `PieceTag`. -/
def tagToPiece (P : RoundedParams) : PieceTag → SmoothPiece
  | .fullSide v d =>
      mkLinePiece v d P.a (-(P.a - P.r)) 0 1 (2 * (P.a - P.r)) P.hseg_full_pos (Or.inr one_ne_zero)
  | .lowerSide v d =>
      mkLinePiece v d P.a (-(P.a - P.r)) 0 1 (P.a - P.w - 2 * P.r) P.hseg_half_pos (Or.inr one_ne_zero)
  | .upperSide v d =>
      mkLinePiece v d P.a (P.w + P.r) 0 1 (P.a - P.w - 2 * P.r) P.hseg_half_pos (Or.inr one_ne_zero)
  | .convexArc v d =>
      mkConvexArcPiece P v d
  | .concaveArc1 v d =>
      mkConcaveArc1Piece P v d
  | .concaveArc2 v d =>
      mkConcaveArc2Piece P v d
  | .bridgeSeg v d =>
      mkLinePiece v d (P.a + P.r) (-P.w) 1 0 (1 - 2 * P.a - 2 * P.r) P.hseg_bridge_pos (Or.inl one_ne_zero)

/-- Note: for a yes-edge `(v, d)` with `u = gridStep v d`, the last 3 primitives are
`concaveArc2 v d`, `upperSide u (d + 2)`, and `convexArc u (d + 2)`! Let's check:
`upperSide u (d + 2)` starts at `cellOrigin u + rot2 (d + 2) a (w + r)` =
`cellOrigin v + rot2 d (1 - a) (-(w + r))` with velocity `rot2 (d + 2) 0 1 = rot2 d 0 (-1)`!
And `convexArc u (d + 2)` starts at `cellOrigin u + rot2 (d + 2) a (a - r)` =
`cellOrigin v + rot2 d (1 - a) (-(a - r))` and ends at `cellOrigin u + rot2 (d + 2) (a - r) a` =
`cellOrigin u + rot2 (d + 3) a (-(a - r))` = `stateStartPos P (u, d + 3)`!! -/
def stateTags (E : (ℤ × ℤ) → Fin 4 → Bool) (q : (ℤ × ℤ) × Fin 4) : List PieceTag :=
  if E q.1 q.2 then
    let u := gridStep q.1 q.2
    [ .lowerSide q.1 q.2,
      .concaveArc1 q.1 q.2,
      .bridgeSeg q.1 q.2,
      .concaveArc2 q.1 q.2,
      .upperSide u (q.2 + 2),
      .convexArc u (q.2 + 2) ]
  else
    [ .fullSide q.1 q.2,
      .convexArc q.1 q.2 ]

/-- Helper: check `stateTags` produces a non-empty chain of tags whose endpoints and velocities
match internally and connect `stateStartPos P q` to `stateStartPos P (tourNext E q)`. -/
lemma stateTags_chain (P : RoundedParams) (E : (ℤ × ℤ) → Fin 4 → Bool) (q : (ℤ × ℤ) × Fin 4) :
    let ts := stateTags E q
    ts ≠ [] ∧
    (tagToPiece P (ts.head (by simp [ts, stateTags]; split_ifs <;> simp))).pos 0 = stateStartPos P q ∧
    (tagToPiece P (ts.head (by simp [ts, stateTags]; split_ifs <;> simp))).vel 0 = stateStartVel q ∧
    (tagToPiece P (ts.getLast (by simp [ts, stateTags]; split_ifs <;> simp))).pos
      (tagToPiece P (ts.getLast (by simp [ts, stateTags]; split_ifs <;> simp))).len =
        stateStartPos P (tourNext E q) ∧
    (tagToPiece P (ts.getLast (by simp [ts, stateTags]; split_ifs <;> simp))).vel
      (tagToPiece P (ts.getLast (by simp [ts, stateTags]; split_ifs <;> simp))).len =
        stateStartVel (tourNext E q) ∧
    (∀ (i : ℕ) (hi : i + 1 < ts.length),
      (tagToPiece P (ts[i]'(by omega))).pos (tagToPiece P (ts[i]'(by omega))).len =
        (tagToPiece P (ts[i + 1]'hi)).pos 0 ∧
      (tagToPiece P (ts[i]'(by omega))).vel (tagToPiece P (ts[i]'(by omega))).len =
        (tagToPiece P (ts[i + 1]'hi)).vel 0) := by
  have hrne : P.r ≠ 0 := P.hr_pos.ne'
  have hpi_div : Real.pi * P.r / 2 / P.r = Real.pi / 2 := by field_simp [hrne]
  rcases q with ⟨v, d⟩
  dsimp only [stateTags]
  split_ifs with hE
  · refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
    · simp [tagToPiece, mkLinePiece, stateStartPos]
    · simp [tagToPiece, mkLinePiece, stateStartVel]
    · -- Last piece is `convexArc (gridStep v d) (d + 2)` at `s = π r / 2`!
      simp only [List.getLast_cons_cons, List.getLast_singleton, tagToPiece, mkConvexArcPiece,
        hpi_div, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, add_zero, mul_one,
        sub_add_cancel, stateStartPos, tourNext, hE, ↓reduceIte]
      have hd : (d + 2) + 1 = d + 3 := by fin_cases d <;> decide
      rw [← hd, rot2_succ]; congr 2; ring
    · simp only [List.getLast_cons_cons, List.getLast_singleton, tagToPiece, mkConvexArcPiece,
        hpi_div, Real.cos_pi_div_two, Real.sin_pi_div_two, stateStartVel, tourNext, hE, ↓reduceIte]
      have hd : (d + 2) + 1 = d + 3 := by fin_cases d <;> decide
      rw [← hd, rot2_succ]
    · intro i hi
      have hi' : i < 5 := by simp at hi; omega
      interval_cases i
      · -- 0 -> 1: `lowerSide` -> `concaveArc1`
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, tagToPiece, mkLinePiece,
          mkConcaveArc1Piece, zero_div, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
          add_zero]
        exact ⟨by congr 1; congr 1 <;> ring, trivial⟩
      · -- 1 -> 2: `concaveArc1` -> `bridgeSeg`
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, tagToPiece, mkConcaveArc1Piece,
          mkLinePiece, hpi_div, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, sub_zero,
          mul_one, add_zero]
        exact ⟨by congr 1; congr 1; ring, trivial⟩
      · -- 2 -> 3: `bridgeSeg` -> `concaveArc2`
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, tagToPiece, mkLinePiece,
          mkConcaveArc2Piece, zero_div, Real.sin_zero, Real.cos_zero, mul_zero, add_zero, mul_one]
        exact ⟨by congr 1; congr 1 <;> ring, by simp⟩
      · -- 3 -> 4: `concaveArc2 v d` -> `upperSide (gridStep v d) (d + 2)`
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, tagToPiece, mkConcaveArc2Piece,
          mkLinePiece, hpi_div, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero,
          add_zero]
        constructor
        · rw [cellOrigin_gridStep, add_assoc, rot2_add2, ← rot2_add]
          congr 2 <;> ring
        · rw [rot2_add2]; simp
      · -- 4 -> 5: `upperSide u (d+2)` -> `convexArc u (d+2)`
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, tagToPiece, mkLinePiece,
          mkConvexArcPiece, zero_div, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero,
          sub_add_cancel]
        exact ⟨by congr 1; congr 1; ring, by simp⟩
  · refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
    · simp [tagToPiece, mkLinePiece, stateStartPos]
    · simp [tagToPiece, mkLinePiece, stateStartVel]
    · simp only [List.getLast_cons_cons, List.getLast_singleton, tagToPiece, mkConvexArcPiece,
        hpi_div, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, add_zero, mul_one,
        sub_add_cancel, stateStartPos, tourNext, hE, Bool.false_eq_true, ↓reduceIte]
      rw [rot2_succ]; congr 2; ring
    · simp only [List.getLast_cons_cons, List.getLast_singleton, tagToPiece, mkConvexArcPiece,
        hpi_div, Real.cos_pi_div_two, Real.sin_pi_div_two, stateStartVel, tourNext, hE,
        Bool.false_eq_true, ↓reduceIte]
      rw [rot2_succ]
    · intro i hi
      have hi' : i < 1 := by simp at hi; omega
      interval_cases i
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, tagToPiece, mkLinePiece,
        mkConvexArcPiece, zero_div, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero,
        sub_add_cancel]
      exact ⟨by congr 1; congr 1; ring, by simp⟩

/-! ### Part 3: Injectivity and Pairwise Disjointness of Half-Open Primitive Images -/

/-- Each individual primitive piece is injective on `[0, len)`. -/
lemma tagToPiece_injOn (P : RoundedParams) (t : PieceTag) :
    Set.InjOn (tagToPiece P t).pos (Set.Ico 0 (tagToPiece P t).len) := by
  have hrpos := P.hr_pos
  have line_inj : ∀ (v : ℤ × ℤ) (d : Fin 4) (x₀ y₀ ux uy len : ℝ) (hlen : 0 < len)
      (hu : ux ≠ 0 ∨ uy ≠ 0),
      Set.InjOn (mkLinePiece v d x₀ y₀ ux uy len hlen hu).pos (Set.Ico 0 len) := by
    intro v d x₀ y₀ ux uy len hlen hu s₁ _ s₂ _ hEq
    dsimp only [mkLinePiece] at hEq
    have hrot := rot2_inj d (add_left_cancel hEq)
    rcases hu with hux | huy
    · exact mul_right_cancel₀ hux (by linarith [hrot.1])
    · exact mul_right_cancel₀ huy (by linarith [hrot.2])
  have arc_angle_inj : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Set.Ico 0 (Real.pi * P.r / 2) →
      s₂ ∈ Set.Ico 0 (Real.pi * P.r / 2) →
      Real.sin (s₁ / P.r) = Real.sin (s₂ / P.r) → s₁ = s₂ := by
    intro s₁ s₂ hs₁ hs₂ hsin
    have h1 : s₁ / P.r ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor
      · have : 0 ≤ s₁ / P.r := div_nonneg hs₁.1 hrpos.le; linarith [Real.pi_pos]
      · rw [div_le_iff₀ hrpos]; linarith [hs₁.2]
    have h2 : s₂ / P.r ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor
      · have : 0 ≤ s₂ / P.r := div_nonneg hs₂.1 hrpos.le; linarith [Real.pi_pos]
      · rw [div_le_iff₀ hrpos]; linarith [hs₂.2]
    have heq := Real.injOn_sin h1 h2 hsin
    exact (div_left_inj' hrpos.ne').mp heq
  cases t with
  | fullSide v d => exact line_inj _ _ _ _ _ _ _ _ (Or.inr one_ne_zero)
  | lowerSide v d => exact line_inj _ _ _ _ _ _ _ _ (Or.inr one_ne_zero)
  | upperSide v d => exact line_inj _ _ _ _ _ _ _ _ (Or.inr one_ne_zero)
  | bridgeSeg v d => exact line_inj _ _ _ _ _ _ _ _ (Or.inl one_ne_zero)
  | convexArc v d =>
    intro s₁ hs₁ s₂ hs₂ hEq
    have hrot := rot2_inj d (add_left_cancel hEq)
    exact arc_angle_inj hs₁ hs₂ (mul_left_cancel₀ hrpos.ne' (by linarith [hrot.2]))
  | concaveArc1 v d =>
    intro s₁ hs₁ s₂ hs₂ hEq
    have hrot := rot2_inj d (add_left_cancel hEq)
    exact arc_angle_inj hs₁ hs₂ (mul_left_cancel₀ hrpos.ne' (by linarith [hrot.2]))
  | concaveArc2 v d =>
    intro s₁ hs₁ s₂ hs₂ hEq
    have hrot := rot2_inj d (add_left_cancel hEq)
    exact arc_angle_inj hs₁ hs₂ (mul_left_cancel₀ hrpos.ne' (by linarith [hrot.1]))

/-- Every point `z` in the half-open image of a primitive tag has explicit local bounds in its own
frame, which uniquely determine the tag among all active tags of a tree `IsGridTree S E`. -/
lemma tag_mem_bounds (P : RoundedParams) (t : PieceTag) {s : ℝ}
    (hs : s ∈ Set.Ico 0 (tagToPiece P t).len) :
    let z := (tagToPiece P t).pos s
    match t with
    | .fullSide v d =>
        localX v d z = P.a ∧ -(P.a - P.r) ≤ localY v d z ∧ localY v d z < P.a - P.r
    | .lowerSide v d =>
        localX v d z = P.a ∧ -(P.a - P.r) ≤ localY v d z ∧ localY v d z < -(P.w + P.r)
    | .upperSide v d =>
        localX v d z = P.a ∧ P.w + P.r ≤ localY v d z ∧ localY v d z < P.a - P.r
    | .convexArc v d =>
        P.a - P.r < localX v d z ∧ localX v d z ≤ P.a ∧
        P.a - P.r ≤ localY v d z ∧ localY v d z < P.a ∧
        (localX v d z - (P.a - P.r)) ^ 2 + (localY v d z - (P.a - P.r)) ^ 2 = P.r ^ 2
    | .concaveArc1 v d =>
        P.a ≤ localX v d z ∧ localX v d z < P.a + P.r ∧
        -(P.w + P.r) ≤ localY v d z ∧ localY v d z < -P.w ∧
        (localX v d z - (P.a + P.r)) ^ 2 + (localY v d z + (P.w + P.r)) ^ 2 = P.r ^ 2
    | .concaveArc2 v d =>
        1 - P.a - P.r ≤ localX v d z ∧ localX v d z < 1 - P.a ∧
        -(P.w + P.r) < localY v d z ∧ localY v d z ≤ -P.w ∧
        (localX v d z - (1 - P.a - P.r)) ^ 2 + (localY v d z + (P.w + P.r)) ^ 2 = P.r ^ 2
    | .bridgeSeg v d =>
        P.a + P.r ≤ localX v d z ∧ localX v d z < 1 - P.a - P.r ∧ localY v d z = -P.w := by
  have hrpos := P.hr_pos
  have hθ : ∀ {s : ℝ}, s ∈ Set.Ico 0 (Real.pi * P.r / 2) →
      0 ≤ s / P.r ∧ s / P.r < Real.pi / 2 := by
    intro s hs
    exact ⟨div_nonneg hs.1 hrpos.le, (div_lt_iff₀ hrpos).mpr (by linarith [hs.2])⟩
  have hcos_pos : ∀ {θ : ℝ}, 0 ≤ θ → θ < Real.pi / 2 → 0 < Real.cos θ ∧ Real.cos θ ≤ 1 := by
    intro θ h0 hlt
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩, Real.cos_le_one θ⟩
  have hsin_nn : ∀ {θ : ℝ}, 0 ≤ θ → θ < Real.pi / 2 → 0 ≤ Real.sin θ ∧ Real.sin θ < 1 := by
    intro θ h0 hlt
    refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]), ?_⟩
    have hlt1 : Real.sin θ < Real.sin (Real.pi / 2) :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hlt.le⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt
    simpa [Real.sin_pi_div_two] using hlt1
  cases t with
  | fullSide v d =>
    simp only [tagToPiece, mkLinePiece, localX_cellOrigin_add_rot2, localY_cellOrigin_add_rot2] at hs ⊢
    exact ⟨by ring, by linarith [hs.1], by linarith [hs.2]⟩
  | lowerSide v d =>
    simp only [tagToPiece, mkLinePiece, localX_cellOrigin_add_rot2, localY_cellOrigin_add_rot2] at hs ⊢
    exact ⟨by ring, by linarith [hs.1], by linarith [hs.2]⟩
  | upperSide v d =>
    simp only [tagToPiece, mkLinePiece, localX_cellOrigin_add_rot2, localY_cellOrigin_add_rot2] at hs ⊢
    exact ⟨by ring, by linarith [hs.1], by linarith [hs.2]⟩
  | bridgeSeg v d =>
    simp only [tagToPiece, mkLinePiece, localX_cellOrigin_add_rot2, localY_cellOrigin_add_rot2] at hs ⊢
    exact ⟨by linarith [hs.1], by linarith [hs.2], by ring⟩
  | convexArc v d =>
    simp only [tagToPiece, mkConvexArcPiece, localX_cellOrigin_add_rot2, localY_cellOrigin_add_rot2] at hs ⊢
    rcases hθ hs with ⟨h0, hlt⟩
    rcases hcos_pos h0 hlt with ⟨hc0, hc1⟩
    rcases hsin_nn h0 hlt with ⟨hs0, hs1⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
    have hsq := Real.sin_sq_add_cos_sq (s / P.r)
    nlinarith
  | concaveArc1 v d =>
    simp only [tagToPiece, mkConcaveArc1Piece, localX_cellOrigin_add_rot2, localY_cellOrigin_add_rot2] at hs ⊢
    rcases hθ hs with ⟨h0, hlt⟩
    rcases hcos_pos h0 hlt with ⟨hc0, hc1⟩
    rcases hsin_nn h0 hlt with ⟨hs0, hs1⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
    have hsq := Real.sin_sq_add_cos_sq (s / P.r)
    nlinarith
  | concaveArc2 v d =>
    simp only [tagToPiece, mkConcaveArc2Piece, localX_cellOrigin_add_rot2, localY_cellOrigin_add_rot2] at hs ⊢
    rcases hθ hs with ⟨h0, hlt⟩
    rcases hcos_pos h0 hlt with ⟨hc0, hc1⟩
    rcases hsin_nn h0 hlt with ⟨hs0, hs1⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
    have hsq := Real.sin_sq_add_cos_sq (s / P.r)
    nlinarith

/-- Any point `z` with `|z 0 - v.1| < 1/2` and `|z 1 - v.2| < 1/2` uniquely determines `v : ℤ × ℤ`. -/
lemma unique_cell_of_strict_interior {v₁ v₂ : ℤ × ℤ} {z : Euc 2}
    (h₁ : |z 0 - (v₁.1 : ℝ)| < 1 / 2 ∧ |z 1 - (v₁.2 : ℝ)| < 1 / 2)
    (h₂ : |z 0 - (v₂.1 : ℝ)| < 1 / 2 ∧ |z 1 - (v₂.2 : ℝ)| < 1 / 2) :
    v₁ = v₂ := by
  have hx : |((v₁.1 - v₂.1 : ℤ) : ℝ)| < 1 := by
    have : ((v₁.1 - v₂.1 : ℤ) : ℝ) = (z 0 - (v₂.1 : ℝ)) - (z 0 - (v₁.1 : ℝ)) := by push_cast; ring
    rw [this]
    calc _ ≤ |z 0 - (v₂.1 : ℝ)| + |z 0 - (v₁.1 : ℝ)| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add h₂.1 h₁.1
      _ = 1 := by norm_num
  have hy : |((v₁.2 - v₂.2 : ℤ) : ℝ)| < 1 := by
    have : ((v₁.2 - v₂.2 : ℤ) : ℝ) = (z 1 - (v₂.2 : ℝ)) - (z 1 - (v₁.2 : ℝ)) := by push_cast; ring
    rw [this]
    calc _ ≤ |z 1 - (v₂.2 : ℝ)| + |z 1 - (v₁.2 : ℝ)| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add h₂.2 h₁.2
      _ = 1 := by norm_num
  rw [abs_lt] at hx hy
  have hx1 : (-1 : ℤ) < v₁.1 - v₂.1 := by exact_mod_cast hx.1
  have hx2 : v₁.1 - v₂.1 < (1 : ℤ) := by exact_mod_cast hx.2
  have hy1 : (-1 : ℤ) < v₁.2 - v₂.2 := by exact_mod_cast hy.1
  have hy2 : v₁.2 - v₂.2 < (1 : ℤ) := by exact_mod_cast hy.2
  exact Prod.ext (by omega) (by omega)

/-- Helper: `localX v d z` and `localY v d z` satisfy `|z 0 - v.1| = |localX|` or `|localY|`. -/
lemma abs_sub_cellOrigin_lt_of_local {v : ℤ × ℤ} {d : Fin 4} {z : Euc 2} {B : ℝ}
    (hx : |localX v d z| < B) (hy : |localY v d z| < B) :
    |z 0 - (v.1 : ℝ)| < B ∧ |z 1 - (v.2 : ℝ)| < B := by
  fin_cases d <;> simp [localX, localY] at hx hy <;>
    exact ⟨by first | assumption | (rwa [abs_sub_comm]),
           by first | assumption | (rwa [abs_sub_comm])⟩

/-- Helper: `concaveArc2 v d` lies strictly inside cell `gridStep v d` in `rot2 (d + 2)` frame! -/
lemma concaveArc2_in_neighbor (P : RoundedParams) (v : ℤ × ℤ) (d : Fin 4) {z : Euc 2}
    (hx1 : 1 - P.a - P.r ≤ localX v d z) (hx2 : localX v d z < 1 - P.a)
    (hy1 : -(P.w + P.r) < localY v d z) (hy2 : localY v d z ≤ -P.w) :
    let u := gridStep v d
    P.a < localX u (d + 2) z ∧ localX u (d + 2) z ≤ P.a + P.r ∧
    P.w ≤ localY u (d + 2) z ∧ localY u (d + 2) z < P.w + P.r := by
  have hrelX : localX (gridStep v d) (d + 2) z = 1 - localX v d z := by
    fin_cases d <;> dsimp [localX, gridStep] <;> push_cast <;> ring
  have hrelY : localY (gridStep v d) (d + 2) z = -localY v d z := by
    fin_cases d <;> dsimp [localY, gridStep] <;> ring
  dsimp only
  rw [hrelX, hrelY]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Classify a point `z` in the half-open image of any non-bridge tag: it lies strictly inside its
owning cell `ownerCell t`, with `max(|dx|, |dy|) ≤ a + r < 1/2`. -/
def ownerCell : PieceTag → ℤ × ℤ
  | .fullSide v _ => v
  | .lowerSide v _ => v
  | .upperSide v _ => v
  | .convexArc v _ => v
  | .concaveArc1 v _ => v
  | .concaveArc2 v d => gridStep v d
  | .bridgeSeg v _ => v

/-- Helper: a point on `bridgeSeg v d` NEVER lies in `|dx| ≤ a + r ∧ |dy| ≤ a + r` of ANY cell!
Wait: at `s = 0`, `localX v d z = a + r` and `localY v d z = -w`, which DOES have `|dx| ≤ a + r`
in cell `v`! So we separate `bridgeSeg` cleanly by checking `localX v d z ≥ a + r` vs `< a + r`! -/
lemma tag_in_strict_cell (P : RoundedParams) (t : PieceTag) {s : ℝ}
    (hs : s ∈ Set.Ico 0 (tagToPiece P t).len)
    (hnb : ∀ v d, t ≠ .bridgeSeg v d) :
    let z := (tagToPiece P t).pos s
    let u := ownerCell t
    |z 0 - (u.1 : ℝ)| < 1 / 2 ∧ |z 1 - (u.2 : ℝ)| < 1 / 2 := by
  have hb := tag_mem_bounds P t hs
  have har := P.har_lt_half
  have ha := P.ha_lt_half
  have hr := P.hr_pos
  have hw := P.hw_pos
  have hwr := P.hwr_lt_ar
  cases t with
  | bridgeSeg v d => exact absurd rfl (hnb v d)
  | fullSide v d =>
    dsimp only [ownerCell] at hb ⊢
    apply abs_sub_cellOrigin_lt_of_local (d := d)
    · rw [hb.1, abs_of_pos P.ha_pos]; exact ha
    · rw [abs_lt]; constructor <;> linarith [hb.2.1, hb.2.2]
  | lowerSide v d =>
    dsimp only [ownerCell] at hb ⊢
    apply abs_sub_cellOrigin_lt_of_local (d := d)
    · rw [hb.1, abs_of_pos P.ha_pos]; exact ha
    · rw [abs_lt]; constructor <;> linarith [hb.2.1, hb.2.2]
  | upperSide v d =>
    dsimp only [ownerCell] at hb ⊢
    apply abs_sub_cellOrigin_lt_of_local (d := d)
    · rw [hb.1, abs_of_pos P.ha_pos]; exact ha
    · rw [abs_lt]; constructor <;> linarith [hb.2.1, hb.2.2]
  | convexArc v d =>
    dsimp only [ownerCell] at hb ⊢
    apply abs_sub_cellOrigin_lt_of_local (d := d)
    · rw [abs_lt]; constructor <;> linarith [hb.1, hb.2.1]
    · rw [abs_lt]; constructor <;> linarith [hb.2.2.1, hb.2.2.2.1]
  | concaveArc1 v d =>
    dsimp only [ownerCell] at hb ⊢
    apply abs_sub_cellOrigin_lt_of_local (d := d)
    · rw [abs_lt]; constructor <;> linarith [hb.1, hb.2.1]
    · rw [abs_lt]; constructor <;> linarith [hb.2.2.1, hb.2.2.2.1]
  | concaveArc2 v d =>
    dsimp only [ownerCell] at hb ⊢
    have hn := concaveArc2_in_neighbor P v d hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
    apply abs_sub_cellOrigin_lt_of_local (d := d + 2)
    · rw [abs_lt]; constructor <;> linarith [hn.1, hn.2.1]
    · rw [abs_lt]; constructor <;> linarith [hn.2.2.1, hn.2.2.2]

/-- Bridge-vs-any disjointness extracted as a standalone helper lemma. -/
private lemma bridge_tag_disjoint (P : RoundedParams)
    (v₁ : ℤ × ℤ) (d₁ : Fin 4) (t : PieceTag) (sB sT : ℝ)
    (hsB : sB ∈ Set.Ico 0 (tagToPiece P (.bridgeSeg v₁ d₁)).len)
    (hsT : sT ∈ Set.Ico 0 (tagToPiece P t).len)
    (hB_eq : (tagToPiece P (.bridgeSeg v₁ d₁)).pos sB = (tagToPiece P t).pos sT)
    (hneB : .bridgeSeg v₁ d₁ ≠ t) : False := by
  have hr := P.hr_pos
  have hw := P.hw_pos
  have hwr := P.hwr_lt_ar
  have har := P.har_lt_half
  have ha := P.ha_lt_half
  set z := (tagToPiece P (.bridgeSeg v₁ d₁)).pos sB
  have hB := tag_mem_bounds P (.bridgeSeg v₁ d₁) hsB
  dsimp only at hB
  have hT_b := tag_mem_bounds P t hsT
  dsimp only at hT_b
  rw [← hB_eq] at hT_b
  have hcell_of_bridge : ∀ (u : ℤ × ℤ),
      |z 0 - (u.1 : ℝ)| < 1 / 2 → |z 1 - (u.2 : ℝ)| < 1 / 2 →
      (u = v₁ ∧ localX v₁ d₁ z < 1 / 2) ∨ (u = gridStep v₁ d₁ ∧ 1 / 2 < localX v₁ d₁ z) := by
    intro u hu0 hu1
    by_cases hhalf : localX v₁ d₁ z < 1 / 2
    · left
      have hv1_int : |z 0 - (v₁.1 : ℝ)| < 1 / 2 ∧ |z 1 - (v₁.2 : ℝ)| < 1 / 2 := by
        apply abs_sub_cellOrigin_lt_of_local (d := d₁)
        · rw [abs_lt]; constructor <;> linarith [hB.1, hhalf]
        · rw [hB.2.2, abs_neg, abs_of_pos hw]; linarith
      exact ⟨unique_cell_of_strict_interior ⟨hu0, hu1⟩ hv1_int, hhalf⟩
    · by_cases hgt : 1 / 2 < localX v₁ d₁ z
      · right
        have hrelX : localX (gridStep v₁ d₁) (d₁ + 2) z = 1 - localX v₁ d₁ z := by
          fin_cases d₁ <;> dsimp [localX, gridStep] <;> push_cast <;> ring
        have hrelY : localY (gridStep v₁ d₁) (d₁ + 2) z = -localY v₁ d₁ z := by
          fin_cases d₁ <;> dsimp [localY, gridStep] <;> ring
        have hu_int : |z 0 - ((gridStep v₁ d₁).1 : ℝ)| < 1 / 2 ∧
            |z 1 - ((gridStep v₁ d₁).2 : ℝ)| < 1 / 2 := by
          apply abs_sub_cellOrigin_lt_of_local (d := d₁ + 2)
          · rw [hrelX, abs_lt]; constructor <;> linarith [hB.2.1, hgt]
          · rw [hrelY, hB.2.2, neg_neg, abs_of_pos hw]; linarith
        exact ⟨unique_cell_of_strict_interior ⟨hu0, hu1⟩ hu_int, hgt⟩
      · have heq_half : localX v₁ d₁ z = 1 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hhalf)
        exfalso
        have hcoord : (z 0 - (v₁.1 : ℝ) = 1 / 2 ∨ z 0 - (v₁.1 : ℝ) = -(1 / 2)) ∨
            (z 1 - (v₁.2 : ℝ) = 1 / 2 ∨ z 1 - (v₁.2 : ℝ) = -(1 / 2)) := by
          fin_cases d₁ <;> simp [localX] at heq_half
          · exact Or.inl (Or.inl (by linarith))
          · exact Or.inr (Or.inl (by linarith))
          · exact Or.inl (Or.inr (by linarith))
          · exact Or.inr (Or.inr (by linarith))
        have hno_int : ∀ (x : ℝ) (a b : ℤ),
            (x - (a : ℝ) = 1 / 2 ∨ x - (a : ℝ) = -(1 / 2)) → |x - (b : ℝ)| < 1 / 2 → False := by
          intro x a b hhalf' hlt
          rw [abs_lt] at hlt
          rcases hhalf' with h | h
          · have h1 : (0 : ℤ) < a - b + 1 := by
              have : (0 : ℝ) < ((a - b + 1 : ℤ) : ℝ) := by push_cast; linarith
              exact_mod_cast this
            have h2 : a - b + 1 < (1 : ℤ) := by
              have : ((a - b + 1 : ℤ) : ℝ) < (1 : ℝ) := by push_cast; linarith
              exact_mod_cast this
            omega
          · have h1 : (0 : ℤ) < a - b := by
              have : (0 : ℝ) < ((a - b : ℤ) : ℝ) := by push_cast; linarith
              exact_mod_cast this
            have h2 : a - b < (1 : ℤ) := by
              have : ((a - b : ℤ) : ℝ) < (1 : ℝ) := by push_cast; linarith
              exact_mod_cast this
            omega
        rcases hcoord with h0 | h1
        · exact hno_int (z 0) v₁.1 u.1 h0 hu0
        · exact hno_int (z 1) v₁.2 u.2 h1 hu1
  have hnonbridge_contra : (∀ v d, t ≠ .bridgeSeg v d) → False := by
    intro hnb
    have hint := tag_in_strict_cell P t hsT hnb
    dsimp only at hint
    rw [← hB_eq] at hint
    rcases hcell_of_bridge (ownerCell t) hint.1 hint.2 with ⟨hu_eq, _⟩ | ⟨hu_eq, _⟩
    · have hmax_ge : max |z 0 - (v₁.1 : ℝ)| |z 1 - (v₁.2 : ℝ)| ≥ P.a + P.r := by
        have hB1 : P.a + P.r ≤ localX v₁ d₁ z := hB.1
        fin_cases d₁ <;> simp [localX] at hB1
        · exact le_trans hB1 (le_trans (le_abs_self _) (le_max_left _ _))
        · exact le_trans hB1 (le_trans (le_abs_self _) (le_max_right _ _))
        · exact le_trans hB1 (le_trans (by rw [abs_sub_comm]; exact le_abs_self _) (le_max_left _ _))
        · exact le_trans hB1 (le_trans (by rw [abs_sub_comm]; exact le_abs_self _) (le_max_right _ _))
      cases t with
      | fullSide v₂ d₂ =>
        dsimp only [ownerCell] at hu_eq; subst hu_eq
        have := abs_sub_cellOrigin_lt_of_local (v := v₂) (d := d₂) (z := z) (B := P.a + P.r)
          (by rw [hT_b.1, abs_of_pos P.ha_pos]; linarith)
          (by rw [abs_lt]; constructor <;> linarith [hT_b.2.1, hT_b.2.2])
        have : max |z 0 - (v₂.1 : ℝ)| |z 1 - (v₂.2 : ℝ)| < P.a + P.r := max_lt this.1 this.2
        linarith
      | lowerSide v₂ d₂ =>
        dsimp only [ownerCell] at hu_eq; subst hu_eq
        have := abs_sub_cellOrigin_lt_of_local (v := v₂) (d := d₂) (z := z) (B := P.a + P.r)
          (by rw [hT_b.1, abs_of_pos P.ha_pos]; linarith)
          (by rw [abs_lt]; constructor <;> linarith [hT_b.2.1, hT_b.2.2])
        have : max |z 0 - (v₂.1 : ℝ)| |z 1 - (v₂.2 : ℝ)| < P.a + P.r := max_lt this.1 this.2
        linarith
      | upperSide v₂ d₂ =>
        dsimp only [ownerCell] at hu_eq; subst hu_eq
        have := abs_sub_cellOrigin_lt_of_local (v := v₂) (d := d₂) (z := z) (B := P.a + P.r)
          (by rw [hT_b.1, abs_of_pos P.ha_pos]; linarith)
          (by rw [abs_lt]; constructor <;> linarith [hT_b.2.1, hT_b.2.2])
        have : max |z 0 - (v₂.1 : ℝ)| |z 1 - (v₂.2 : ℝ)| < P.a + P.r := max_lt this.1 this.2
        linarith
      | convexArc v₂ d₂ =>
        dsimp only [ownerCell] at hu_eq; subst hu_eq
        have := abs_sub_cellOrigin_lt_of_local (v := v₂) (d := d₂) (z := z) (B := P.a + P.r)
          (by rw [abs_lt]; constructor <;> linarith [hT_b.1, hT_b.2.1])
          (by rw [abs_lt]; constructor <;> linarith [hT_b.2.2.1, hT_b.2.2.2.1])
        have : max |z 0 - (v₂.1 : ℝ)| |z 1 - (v₂.2 : ℝ)| < P.a + P.r := max_lt this.1 this.2
        linarith
      | concaveArc1 v₂ d₂ =>
        dsimp only [ownerCell] at hu_eq; subst hu_eq
        have := abs_sub_cellOrigin_lt_of_local (v := v₂) (d := d₂) (z := z) (B := P.a + P.r)
          (by rw [abs_lt]; constructor <;> linarith [hT_b.1, hT_b.2.1])
          (by rw [abs_lt]; constructor <;> linarith [hT_b.2.2.1, hT_b.2.2.2.1])
        have : max |z 0 - (v₂.1 : ℝ)| |z 1 - (v₂.2 : ℝ)| < P.a + P.r := max_lt this.1 this.2
        linarith
      | concaveArc2 v₂ d₂ =>
        dsimp only [ownerCell] at hu_eq
        have hn := concaveArc2_in_neighbor P v₂ d₂ hT_b.1 hT_b.2.1 hT_b.2.2.1 hT_b.2.2.2.1
        dsimp only at hn
        rw [hu_eq] at hn
        have hB1 : P.a + P.r ≤ localX v₁ d₁ z := hB.1
        have hB3 : localY v₁ d₁ z = -P.w := hB.2.2
        fin_cases d₁ <;> fin_cases d₂ <;> simp [localX, localY] at hB1 hB3 hn <;> linarith
      | bridgeSeg v₂ d₂ => exact absurd rfl (hnb v₂ d₂)
    · have hrelX : localX (gridStep v₁ d₁) (d₁ + 2) z = 1 - localX v₁ d₁ z := by
        fin_cases d₁ <;> dsimp [localX, gridStep] <;> push_cast <;> ring
      have hgt : P.a + P.r < localX (gridStep v₁ d₁) (d₁ + 2) z := by linarith [hB.2.1]
      have hmax_gt : P.a + P.r < max |z 0 - ((gridStep v₁ d₁).1 : ℝ)| |z 1 - ((gridStep v₁ d₁).2 : ℝ)| := by
        have hgt' : P.a + P.r < |localX (gridStep v₁ d₁) (d₁ + 2) z| := lt_of_lt_of_le hgt (le_abs_self _)
        have hle_max : |localX (gridStep v₁ d₁) (d₁ + 2) z| ≤
            max |z 0 - ((gridStep v₁ d₁).1 : ℝ)| |z 1 - ((gridStep v₁ d₁).2 : ℝ)| := by
          fin_cases d₁
          · have h1 : |localX (gridStep v₁ 0) 2 z| = |z 0 - ((gridStep v₁ 0).1 : ℝ)| := by
              simp [localX, gridStep, abs_sub_comm]
            change |localX (gridStep v₁ 0) 2 z| ≤ _; rw [h1]; exact le_max_left _ _
          · have h1 : |localX (gridStep v₁ 1) 3 z| = |z 1 - ((gridStep v₁ 1).2 : ℝ)| := by
              simp [localX, gridStep, abs_sub_comm]
            change |localX (gridStep v₁ 1) 3 z| ≤ _; rw [h1]; exact le_max_right _ _
          · have h1 : |localX (gridStep v₁ 2) 0 z| = |z 0 - ((gridStep v₁ 2).1 : ℝ)| := by
              simp [localX, gridStep]
            change |localX (gridStep v₁ 2) 0 z| ≤ _; rw [h1]; exact le_max_left _ _
          · have h1 : |localX (gridStep v₁ 3) 1 z| = |z 1 - ((gridStep v₁ 3).2 : ℝ)| := by
              simp [localX, gridStep]
            change |localX (gridStep v₁ 3) 1 z| ≤ _; rw [h1]; exact le_max_right _ _
        exact lt_of_lt_of_le hgt' hle_max
      have hle_ar : ∀ (t' : PieceTag) (s' : ℝ), s' ∈ Set.Ico 0 (tagToPiece P t').len →
          (∀ v d, t' ≠ .bridgeSeg v d) →
          let p := (tagToPiece P t').pos s'
          let u := ownerCell t'
          max |p 0 - (u.1 : ℝ)| |p 1 - (u.2 : ℝ)| ≤ P.a + P.r := by
        intro t' s' hs' hnb'
        have hb' := tag_mem_bounds P t' hs'
        have hpair : ∀ (u : ℤ × ℤ) (d : Fin 4) (p : Euc 2),
            |localX u d p| ≤ P.a + P.r → |localY u d p| ≤ P.a + P.r →
            max |p 0 - (u.1 : ℝ)| |p 1 - (u.2 : ℝ)| ≤ P.a + P.r := by
          intro u d p hx hy
          fin_cases d <;> simp [localX, localY] at hx hy <;>
            exact max_le (by first | assumption | (rwa [abs_sub_comm]))
                         (by first | assumption | (rwa [abs_sub_comm]))
        cases t' with
        | bridgeSeg v d => exact absurd rfl (hnb' v d)
        | fullSide v d => exact hpair v d _ (by rw [hb'.1, abs_of_pos P.ha_pos]; linarith) (by rw [abs_le]; constructor <;> linarith [hb'.2.1, hb'.2.2])
        | lowerSide v d => exact hpair v d _ (by rw [hb'.1, abs_of_pos P.ha_pos]; linarith) (by rw [abs_le]; constructor <;> linarith [hb'.2.1, hb'.2.2])
        | upperSide v d => exact hpair v d _ (by rw [hb'.1, abs_of_pos P.ha_pos]; linarith) (by rw [abs_le]; constructor <;> linarith [hb'.2.1, hb'.2.2])
        | convexArc v d => exact hpair v d _ (by rw [abs_le]; constructor <;> linarith [hb'.1, hb'.2.1]) (by rw [abs_le]; constructor <;> linarith [hb'.2.2.1, hb'.2.2.2.1])
        | concaveArc1 v d => exact hpair v d _ (by rw [abs_le]; constructor <;> linarith [hb'.1, hb'.2.1]) (by rw [abs_le]; constructor <;> linarith [hb'.2.2.1, hb'.2.2.2.1])
        | concaveArc2 v d =>
          have hn := concaveArc2_in_neighbor P v d hb'.1 hb'.2.1 hb'.2.2.1 hb'.2.2.2.1
          exact hpair (gridStep v d) (d + 2) _ (by rw [abs_le]; constructor <;> linarith [hn.1, hn.2.1]) (by rw [abs_le]; constructor <;> linarith [hn.2.2.1, hn.2.2.2])
      have hle := hle_ar t sT hsT hnb
      dsimp only at hle
      rw [← hB_eq, hu_eq] at hle
      linarith
  cases t with
  | bridgeSeg v₂ d₂ =>
    have hcoord_in : ∀ (v : ℤ × ℤ) (d : Fin 4),
        P.a + P.r ≤ localX v d z → localX v d z < 1 - P.a - P.r → localY v d z = -P.w →
        (d = 0 ∧ (v.1 : ℝ) + P.a + P.r ≤ z 0 ∧ z 0 < (v.1 : ℝ) + 1 - P.a - P.r ∧ z 1 = (v.2 : ℝ) - P.w) ∨
        (d = 1 ∧ (v.2 : ℝ) + P.a + P.r ≤ z 1 ∧ z 1 < (v.2 : ℝ) + 1 - P.a - P.r ∧ z 0 = (v.1 : ℝ) + P.w) ∨
        (d = 2 ∧ (v.1 : ℝ) - (1 - P.a - P.r) < z 0 ∧ z 0 ≤ (v.1 : ℝ) - (P.a + P.r) ∧ z 1 = (v.2 : ℝ) + P.w) ∨
        (d = 3 ∧ (v.2 : ℝ) - (1 - P.a - P.r) < z 1 ∧ z 1 ≤ (v.2 : ℝ) - (P.a + P.r) ∧ z 0 = (v.1 : ℝ) - P.w) := by
      intro v d hx1 hx2 hy
      fin_cases d
      · left; simp [localX, localY] at hx1 hx2 hy; exact ⟨rfl, by linarith, by linarith, by linarith⟩
      · right; left; simp [localX, localY] at hx1 hx2 hy; exact ⟨rfl, by linarith, by linarith, by linarith⟩
      · right; right; left; simp [localX, localY] at hx1 hx2 hy; exact ⟨rfl, by linarith, by linarith, by linarith⟩
      · right; right; right; simp [localX, localY] at hx1 hx2 hy; exact ⟨rfl, by linarith, by linarith, by linarith⟩
    have hlong_ne_trans : ∀ (x : ℝ) (k m : ℤ),
        (k : ℝ) + P.a + P.r ≤ x → x ≤ (k : ℝ) + 1 - P.a - P.r →
        (x = (m : ℝ) + P.w ∨ x = (m : ℝ) - P.w) → False := by
      intro x k m h1 h2 hpm
      rcases hpm with rfl | rfl
      · have hgt : (k : ℤ) < m := by exact_mod_cast (show (k : ℝ) < (m : ℝ) by linarith)
        have hlt : m < k + 1 := by exact_mod_cast (show (m : ℝ) < ((k + 1 : ℤ) : ℝ) by push_cast; linarith)
        omega
      · have hgt : (k : ℤ) < m := by exact_mod_cast (show (k : ℝ) < (m : ℝ) by linarith)
        have hlt : m < k + 1 := by exact_mod_cast (show (m : ℝ) < ((k + 1 : ℤ) : ℝ) by push_cast; linarith)
        omega
    have hsame_int : ∀ (x : ℝ) (k₁ k₂ : ℤ),
        (k₁ : ℝ) + P.a + P.r ≤ x → x ≤ (k₁ : ℝ) + 1 - P.a - P.r →
        (k₂ : ℝ) + P.a + P.r ≤ x → x ≤ (k₂ : ℝ) + 1 - P.a - P.r → k₁ = k₂ := by
      intro x k₁ k₂ h1 h2 h3 h4
      have hlt1 : k₁ < k₂ + 1 := by exact_mod_cast (show (k₁ : ℝ) < ((k₂ + 1 : ℤ) : ℝ) by push_cast; linarith)
      have hlt2 : k₂ < k₁ + 1 := by exact_mod_cast (show (k₂ : ℝ) < ((k₁ + 1 : ℤ) : ℝ) by push_cast; linarith)
      omega
    have hsame_pm : ∀ (m₁ m₂ : ℤ), (m₁ : ℝ) + P.w = (m₂ : ℝ) - P.w → False := by
      intro m₁ m₂ h
      have hi1 : m₁ < m₂ := by exact_mod_cast (show (m₁ : ℝ) < (m₂ : ℝ) by linarith)
      have hi2 : m₂ < m₁ + 1 := by exact_mod_cast (show (m₂ : ℝ) < ((m₁ + 1 : ℤ) : ℝ) by push_cast; linarith)
      omega
    have hc1 := hcoord_in v₁ d₁ hB.1 hB.2.1 hB.2.2
    have hc2 := hcoord_in v₂ d₂ hT_b.1 hT_b.2.1 hT_b.2.2
    rcases hc1 with ⟨rfl, hx1, hx2, hy1⟩ | ⟨rfl, hx1, hx2, hy1⟩ | ⟨rfl, hx1, hx2, hy1⟩ | ⟨rfl, hx1, hx2, hy1⟩ <;>
    rcases hc2 with ⟨rfl, hx3, hx4, hy2⟩ | ⟨rfl, hx3, hx4, hy2⟩ | ⟨rfl, hx3, hx4, hy2⟩ | ⟨rfl, hx3, hx4, hy2⟩
    · have hvx := hsame_int (z 0) v₁.1 v₂.1 hx1 hx2.le hx3 hx4.le
      have hvy : v₁.2 = v₂.2 := by exact_mod_cast (show (v₁.2 : ℝ) = (v₂.2 : ℝ) by linarith)
      exact hneB (by rw [Prod.ext hvx hvy])
    · exact hlong_ne_trans (z 0) v₁.1 v₂.1 hx1 hx2.le (Or.inl hy2)
    · exact hsame_pm v₂.2 v₁.2 (by linarith)
    · exact hlong_ne_trans (z 0) v₁.1 v₂.1 hx1 hx2.le (Or.inr hy2)
    · exact hlong_ne_trans (z 0) v₂.1 v₁.1 hx3 hx4.le (Or.inl hy1)
    · have hvy := hsame_int (z 1) v₁.2 v₂.2 hx1 hx2.le hx3 hx4.le
      have hvx : v₁.1 = v₂.1 := by exact_mod_cast (show (v₁.1 : ℝ) = (v₂.1 : ℝ) by linarith)
      exact hneB (by rw [Prod.ext hvx hvy])
    · exact hlong_ne_trans (z 1) v₁.2 v₂.2 hx1 hx2.le (Or.inl hy2)
    · exact hsame_pm v₁.1 v₂.1 (by linarith)
    · exact hsame_pm v₁.2 v₂.2 (by linarith)
    · exact hlong_ne_trans (z 1) v₂.2 v₁.2 hx3 hx4.le (Or.inl hy1)
    · have hx1' : ((v₁.1 - 1 : ℤ) : ℝ) + P.a + P.r ≤ z 0 := by push_cast; linarith
      have hx2' : z 0 ≤ ((v₁.1 - 1 : ℤ) : ℝ) + 1 - P.a - P.r := by push_cast; linarith
      have hx3' : ((v₂.1 - 1 : ℤ) : ℝ) + P.a + P.r ≤ z 0 := by push_cast; linarith
      have hx4' : z 0 ≤ ((v₂.1 - 1 : ℤ) : ℝ) + 1 - P.a - P.r := by push_cast; linarith
      have hvx : v₁.1 = v₂.1 := by
        have := hsame_int (z 0) (v₁.1 - 1) (v₂.1 - 1) hx1' hx2' hx3' hx4'; omega
      have hvy : v₁.2 = v₂.2 := by exact_mod_cast (show (v₁.2 : ℝ) = (v₂.2 : ℝ) by linarith)
      exact hneB (by rw [Prod.ext hvx hvy])
    · exact hlong_ne_trans (z 0) (v₁.1 - 1) v₂.1 (by push_cast; linarith) (by push_cast; linarith) (Or.inr hy2)
    · exact hlong_ne_trans (z 0) v₂.1 v₁.1 hx3 hx4.le (Or.inr hy1)
    · exact hsame_pm v₂.1 v₁.1 (by linarith)
    · exact hlong_ne_trans (z 0) (v₂.1 - 1) v₁.1 (by push_cast; linarith) (by push_cast; linarith) (Or.inr hy1)
    · have hx1' : ((v₁.2 - 1 : ℤ) : ℝ) + P.a + P.r ≤ z 1 := by push_cast; linarith
      have hx2' : z 1 ≤ ((v₁.2 - 1 : ℤ) : ℝ) + 1 - P.a - P.r := by push_cast; linarith
      have hx3' : ((v₂.2 - 1 : ℤ) : ℝ) + P.a + P.r ≤ z 1 := by push_cast; linarith
      have hx4' : z 1 ≤ ((v₂.2 - 1 : ℤ) : ℝ) + 1 - P.a - P.r := by push_cast; linarith
      have hvy : v₁.2 = v₂.2 := by
        have := hsame_int (z 1) (v₁.2 - 1) (v₂.2 - 1) hx1' hx2' hx3' hx4'; omega
      have hvx : v₁.1 = v₂.1 := by exact_mod_cast (show (v₁.1 : ℝ) = (v₂.1 : ℝ) by linarith)
      exact hneB (by rw [Prod.ext hvx hvy])
  | fullSide _ _ => exact hnonbridge_contra (by intro _ _ h; cases h)
  | lowerSide _ _ => exact hnonbridge_contra (by intro _ _ h; cases h)
  | upperSide _ _ => exact hnonbridge_contra (by intro _ _ h; cases h)
  | convexArc _ _ => exact hnonbridge_contra (by intro _ _ h; cases h)
  | concaveArc1 _ _ => exact hnonbridge_contra (by intro _ _ h; cases h)
  | concaveArc2 _ _ => exact hnonbridge_contra (by intro _ _ h; cases h)

/-- Two distinct tags emitted by `IsGridTree S E` have disjoint half-open images! -/
theorem tags_disjoint (P : RoundedParams) {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool}
    (hT : IsGridTree S E)
    (t₁ t₂ : PieceTag) (hne : t₁ ≠ t₂)
    (hvalid : ∀ t, t = t₁ ∨ t = t₂ →
      match t with
      | .fullSide v d => E v d = false
      | .lowerSide v d => E v d = true
      | .upperSide v d => E v d = true
      | .convexArc _ _ => True
      | .concaveArc1 v d => E v d = true
      | .concaveArc2 v d => E v d = true
      | .bridgeSeg v d => E v d = true) :
    Disjoint ((tagToPiece P t₁).pos '' Set.Ico 0 (tagToPiece P t₁).len)
             ((tagToPiece P t₂).pos '' Set.Ico 0 (tagToPiece P t₂).len) := by
  rw [Set.disjoint_left]
  rintro z ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hEq⟩
  have hr := P.hr_pos
  have hw := P.hw_pos
  have hwr := P.hwr_lt_ar
  by_cases hb1 : ∃ v d, t₁ = .bridgeSeg v d
  · rcases hb1 with ⟨v₁, d₁, rfl⟩
    exact bridge_tag_disjoint P v₁ d₁ t₂ s₁ s₂ hs₁ hs₂ hEq.symm hne
  by_cases hb2 : ∃ v d, t₂ = .bridgeSeg v d
  · rcases hb2 with ⟨v₂, d₂, rfl⟩
    exact bridge_tag_disjoint P v₂ d₂ t₁ s₂ s₁ hs₂ hs₁ hEq hne.symm
  push Not at hb1 hb2
  -- Neither is a bridge: both lie strictly inside their `ownerCell`, so `ownerCell t₁ = ownerCell t₂`!
  have hint1 := tag_in_strict_cell P t₁ hs₁ hb1
  have hint2 := tag_in_strict_cell P t₂ hs₂ hb2
  dsimp only at hint1 hint2
  rw [hEq] at hint2
  have hcell_eq : ownerCell t₁ = ownerCell t₂ := unique_cell_of_strict_interior hint1 hint2
  -- Normalize every non-bridge tag into its cell `u = ownerCell t` with local bounds in `(localX u d z, localY u d z)`!
  have h1 := tag_mem_bounds P t₁ hs₁
  have h2 := tag_mem_bounds P t₂ hs₂
  dsimp only at h1 h2
  rw [hEq] at h2
  generalize hz_gen : (tagToPiece P t₁).pos s₁ = z at h1 h2
  have hv1 := hvalid t₁ (Or.inl rfl)
  have hv2 := hvalid t₂ (Or.inr rfl)
  -- Fast zone-and-direction uniqueness inside the common owning cell `u = ownerCell t₁ = ownerCell t₂`!
  set u := ownerCell t₁
  -- Group A (`fullSide`, `lowerSide`, `upperSide`, `concaveArc1`, `concaveArc2`) vs Group B (`convexArc`):
  have hAB_disj : ∀ (dA dB : Fin 4),
      P.a ≤ localX u dA z → -(P.a - P.r) ≤ localY u dA z → localY u dA z < P.a - P.r →
      P.a - P.r < localX u dB z → localX u dB z ≤ P.a →
      P.a - P.r ≤ localY u dB z → localY u dB z < P.a → False := by
    intro dA dB hAx hAy1 hAy2 hBx1 hBx2 hBy1 hBy2
    fin_cases dA <;> fin_cases dB <;> simp [localX, localY] at hAx hAy1 hAy2 hBx1 hBx2 hBy1 hBy2 <;> linarith
  have hB_uniq : ∀ (d₁ d₂ : Fin 4), d₁ ≠ d₂ →
      P.a - P.r < localX u d₁ z → localX u d₁ z ≤ P.a →
      P.a - P.r ≤ localY u d₁ z → localY u d₁ z < P.a →
      P.a - P.r < localX u d₂ z → localX u d₂ z ≤ P.a →
      P.a - P.r ≤ localY u d₂ z → localY u d₂ z < P.a → False := by
    intro d₁ d₂ hd h1x1 h1x2 h1y1 h1y2 h2x1 h2x2 h2y1 h2y2
    fin_cases d₁ <;> fin_cases d₂ <;> simp [localX, localY] at hd h1x1 h1x2 h1y1 h1y2 h2x1 h2x2 h2y1 h2y2 <;> linarith
  have hA_dir_eq : ∀ (d₁ d₂ : Fin 4),
      P.a ≤ localX u d₁ z → -(P.a - P.r) ≤ localY u d₁ z → localY u d₁ z < P.a - P.r →
      P.a ≤ localX u d₂ z → -(P.a - P.r) ≤ localY u d₂ z → localY u d₂ z < P.a - P.r →
      d₁ = d₂ := by
    intro d₁ d₂ h1x h1y1 h1y2 h2x h2y1 h2y2
    by_contra hd
    fin_cases d₁ <;> fin_cases d₂ <;> simp [localX, localY] at hd h1x h1y1 h1y2 h2x h2y1 h2y2 <;> linarith
  -- Extract Group A / Group B info for any non-bridge tag owned by `u`:
  -- `k = 0: fullSide, 1: lowerSide, 2: upperSide, 3: concaveArc1, 4: concaveArc2`
  have hclassify : ∀ (t : PieceTag) (s : ℝ),
      s ∈ Set.Ico 0 (tagToPiece P t).len →
      (tagToPiece P t).pos s = z →
      ownerCell t = u →
      (match t with
        | .fullSide v d => E v d = false
        | .lowerSide v d => E v d = true
        | .upperSide v d => E v d = true
        | .convexArc _ _ => True
        | .concaveArc1 v d => E v d = true
        | .concaveArc2 v d => E v d = true
        | .bridgeSeg v d => E v d = true) →
      (∀ v d, t ≠ .bridgeSeg v d) →
      (∃ d : Fin 4, t = .convexArc u d ∧
        P.a - P.r < localX u d z ∧ localX u d z ≤ P.a ∧
        P.a - P.r ≤ localY u d z ∧ localY u d z < P.a) ∨
      (∃ d : Fin 4,
        P.a ≤ localX u d z ∧ -(P.a - P.r) ≤ localY u d z ∧ localY u d z < P.a - P.r ∧
        ((t = .fullSide u d ∧ E u d = false ∧ localX u d z = P.a) ∨
         (t = .lowerSide u d ∧ E u d = true ∧ localX u d z = P.a ∧ localY u d z < -(P.w + P.r)) ∨
         (t = .upperSide u d ∧ E u d = true ∧ localX u d z = P.a ∧ P.w + P.r ≤ localY u d z) ∨
         (t = .concaveArc1 u d ∧ E u d = true ∧ -(P.w + P.r) ≤ localY u d z ∧ localY u d z < -P.w) ∨
         (t = .concaveArc2 (gridStep u d) (d + 2) ∧ E u d = true ∧ P.a < localX u d z ∧ P.w ≤ localY u d z ∧ localY u d z < P.w + P.r))) := by
    intro t s hs hpos_eq hu_eq hval hnb
    have hb := tag_mem_bounds P t hs
    dsimp only at hb
    rw [hpos_eq] at hb
    cases t with
    | bridgeSeg v d => exact absurd rfl (hnb v d)
    | convexArc v d =>
      dsimp only [ownerCell] at hu_eq; subst hu_eq
      exact Or.inl ⟨d, rfl, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩
    | fullSide v d =>
      dsimp only [ownerCell] at hu_eq; subst hu_eq
      exact Or.inr ⟨d, hb.1.ge, hb.2.1, hb.2.2, Or.inl ⟨rfl, hval, hb.1⟩⟩
    | lowerSide v d =>
      dsimp only [ownerCell] at hu_eq; subst hu_eq
      exact Or.inr ⟨d, hb.1.ge, hb.2.1, by linarith [hb.2.2], Or.inr (Or.inl ⟨rfl, hval, hb.1, hb.2.2⟩)⟩
    | upperSide v d =>
      dsimp only [ownerCell] at hu_eq; subst hu_eq
      exact Or.inr ⟨d, hb.1.ge, by linarith [hb.2.1], hb.2.2, Or.inr (Or.inr (Or.inl ⟨rfl, hval, hb.1, hb.2.1⟩))⟩
    | concaveArc1 v d =>
      dsimp only [ownerCell] at hu_eq; subst hu_eq
      exact Or.inr ⟨d, hb.1, by linarith [hb.2.2.1], by linarith [hb.2.2.2.1],
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hval, hb.2.2.1, hb.2.2.2.1⟩)))⟩
    | concaveArc2 v d =>
      dsimp only [ownerCell] at hu_eq
      have hn := concaveArc2_in_neighbor P v d hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
      rw [hu_eq] at hn
      have hv_eq : gridStep u (d + 2) = v := by rw [← hu_eq, gridStep_opp]
      have hd_eq : (d + 2 : Fin 4) + 2 = d := by fin_cases d <;> rfl
      have hEu : E u (d + 2) = true := by rw [← hu_eq, hT.edge_symm, hval]
      refine Or.inr ⟨d + 2, hn.1.le, by linarith [hn.2.2.1], by linarith [hn.2.2.2],
        Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hEu, hn.1, hn.2.2.1, hn.2.2.2⟩)))⟩
      rw [hv_eq, hd_eq]
  rcases hclassify t₁ s₁ hs₁ hz_gen rfl hv1 hb1 with ⟨d₁, ht1B, h1x1, h1x2, h1y1, h1y2⟩ | ⟨d₁, h1x, h1y1, h1y2, hc1⟩
  · rcases hclassify t₂ s₂ hs₂ (hEq.trans hz_gen) hcell_eq.symm hv2 hb2 with
      ⟨d₂, ht2B, h2x1, h2x2, h2y1, h2y2⟩ | ⟨d₂, h2x, h2y1, h2y2, _⟩
    · exact hB_uniq d₁ d₂ (fun h => hne (by rw [ht1B, ht2B, h])) h1x1 h1x2 h1y1 h1y2 h2x1 h2x2 h2y1 h2y2
    · exact hAB_disj d₂ d₁ h2x h2y1 h2y2 h1x1 h1x2 h1y1 h1y2
  · rcases hclassify t₂ s₂ hs₂ (hEq.trans hz_gen) hcell_eq.symm hv2 hb2 with
      ⟨d₂, _, h2x1, h2x2, h2y1, h2y2⟩ | ⟨d₂, h2x, h2y1, h2y2, hc2⟩
    · exact hAB_disj d₁ d₂ h1x h1y1 h1y2 h2x1 h2x2 h2y1 h2y2
    · have hd_eq : d₁ = d₂ := hA_dir_eq d₁ d₂ h1x h1y1 h1y2 h2x h2y1 h2y2
      rw [← hd_eq] at hc2
      set x := localX u d₁ z
      set y := localY u d₁ z
      rcases hc1 with ⟨ht1, hE1, hx1⟩ | ⟨ht1, hE1, hx1, hy1⟩ | ⟨ht1, hE1, hx1, hy1⟩ | ⟨ht1, hE1, hy1a, hy1b⟩ | ⟨ht1, hE1, hx1, hy1a, hy1b⟩
      · rcases hc2 with ⟨ht2, _, _⟩ | ⟨_, hE2, _, _⟩ | ⟨_, hE2, _, _⟩ | ⟨_, hE2, _, _⟩ | ⟨_, hE2, _, _, _⟩
        · exact hne (ht1.trans ht2.symm)
        · rw [hE1] at hE2; exact Bool.false_ne_true hE2
        · rw [hE1] at hE2; exact Bool.false_ne_true hE2
        · rw [hE1] at hE2; exact Bool.false_ne_true hE2
        · rw [hE1] at hE2; exact Bool.false_ne_true hE2
      · rcases hc2 with ⟨_, hE2, _⟩ | ⟨ht2, _, _, _⟩ | ⟨_, _, _, hy2⟩ | ⟨_, _, hy2a, _⟩ | ⟨_, _, _, hy2a, _⟩
        · rw [hE1] at hE2; exact Bool.false_ne_true hE2.symm
        · exact hne (ht1.trans ht2.symm)
        · linarith
        · linarith
        · linarith
      · rcases hc2 with ⟨_, hE2, _⟩ | ⟨_, _, _, hy2⟩ | ⟨ht2, _, _, _⟩ | ⟨_, _, _, hy2b⟩ | ⟨_, _, hx2, _, _⟩
        · rw [hE1] at hE2; exact Bool.false_ne_true hE2.symm
        · linarith
        · exact hne (ht1.trans ht2.symm)
        · linarith
        · linarith
      · rcases hc2 with ⟨_, hE2, _⟩ | ⟨_, _, _, hy2⟩ | ⟨_, _, _, hy2⟩ | ⟨ht2, _, _, _⟩ | ⟨_, _, _, hy2a, _⟩
        · rw [hE1] at hE2; exact Bool.false_ne_true hE2.symm
        · linarith
        · linarith
        · exact hne (ht1.trans ht2.symm)
        · linarith
      · rcases hc2 with ⟨_, hE2, _⟩ | ⟨_, _, hx2, _⟩ | ⟨_, _, hx2, _⟩ | ⟨_, _, _, hy2b⟩ | ⟨ht2, _, _, _, _⟩
        · rw [hE1] at hE2; exact Bool.false_ne_true hE2.symm
        · linarith
        · linarith
        · linarith
        · exact hne (ht1.trans ht2.symm)

/-- Every tag belongs to the flattened tour iff it is an active boundary tag of `IsGridTree S E`. -/
def IsActiveTag (S : Finset (ℤ × ℤ)) (E : (ℤ × ℤ) → Fin 4 → Bool) : PieceTag → Prop
  | .fullSide v d => v ∈ S ∧ E v d = false
  | .lowerSide v d => v ∈ S ∧ E v d = true
  | .upperSide v d => v ∈ S ∧ E v d = true
  | .convexArc v _ => v ∈ S
  | .concaveArc1 v d => v ∈ S ∧ E v d = true
  | .concaveArc2 v d => v ∈ S ∧ E v d = true
  | .bridgeSeg v d => v ∈ S ∧ E v d = true

/-- Main theorem of `SmoothJordanTour`: for any `IsGridTree S E` and `RoundedParams P`,
there exists a regular `2π`-periodic `C¹` injective curve `γ` whose image is the exact union of
all active boundary pieces of `(S, E)`. -/
theorem exists_unit_boundary_curve (P : RoundedParams)
    {S : Finset (ℤ × ℤ)} {E : (ℤ × ℤ) → Fin 4 → Bool} (hT : IsGridTree S E) :
    ∃ γ : ℝ → Euc 2,
      ContDiff ℝ 1 γ ∧
      (∀ t, γ (t + 2 * Real.pi) = γ t) ∧
      (∀ t, deriv γ t ≠ 0) ∧
      Function.Injective (fun t : Set.Ico (0 : ℝ) (2 * Real.pi) => γ t) ∧
      Set.range γ =
        ⋃ (t : PieceTag) (_ : IsActiveTag S E t),
          (tagToPiece P t).pos '' Set.Ico 0 (tagToPiece P t).len := by
  rcases exists_euler_cycle hT with ⟨cyc, hlen, hnodup, hmem, hstep⟩
  -- Flatten `cyc` into the list `tags : List PieceTag` of all boundary primitives in cyclic order.
  let tags : List PieceTag := cyc.flatMap (stateTags E)
  have hcyc_ne : cyc ≠ [] := by
    intro h
    have hcard_pos : 0 < S.card := Finset.card_pos.mpr ⟨(0, 0), hT.root_mem⟩
    rw [h, List.length_nil] at hlen
    omega
  have htags_ne : tags ≠ [] := by
    rcases List.exists_cons_of_ne_nil hcyc_ne with ⟨q, qs, hq⟩
    simp only [tags, hq, List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
    intro h0; exact absurd h0 (stateTags_chain P E q).1
  have hM_pos : 0 < tags.length := List.length_pos_of_ne_nil htags_ne
  -- Show `tags.Nodup` and `t ∈ tags ↔ IsActiveTag S E t`!
  have htags_mem : ∀ t : PieceTag, t ∈ tags ↔ IsActiveTag S E t := by
    intro t
    simp only [tags, List.mem_flatMap]
    constructor
    · rintro ⟨q, hq, ht⟩
      have hqS : q.1 ∈ S := (hmem q).mp hq
      dsimp only [stateTags] at ht
      split_ifs at ht with hE
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        have huS : gridStep q.1 q.2 ∈ S := (hT.edge_mem hE).2
        have hEopp : E (gridStep q.1 q.2) (q.2 + 2) = true := by rw [hT.edge_symm, hE]
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨hqS, hE⟩
        · exact ⟨hqS, hE⟩
        · exact ⟨hqS, hE⟩
        · exact ⟨hqS, hE⟩
        · exact ⟨huS, hEopp⟩
        · exact huS
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        have hEf : E q.1 q.2 = false := Bool.eq_false_iff.mpr hE
        rcases ht with rfl | rfl
        · exact ⟨hqS, hEf⟩
        · exact hqS
    · intro hact
      cases t with
      | fullSide v d =>
        refine ⟨(v, d), (hmem _).mpr hact.1, ?_⟩
        simp [stateTags, hact.2]
      | lowerSide v d =>
        refine ⟨(v, d), (hmem _).mpr hact.1, ?_⟩
        simp [stateTags, hact.2]
      | concaveArc1 v d =>
        refine ⟨(v, d), (hmem _).mpr hact.1, ?_⟩
        simp [stateTags, hact.2]
      | bridgeSeg v d =>
        refine ⟨(v, d), (hmem _).mpr hact.1, ?_⟩
        simp [stateTags, hact.2]
      | concaveArc2 v d =>
        refine ⟨(v, d), (hmem _).mpr hact.1, ?_⟩
        simp [stateTags, hact.2]
      | upperSide v d =>
        have huS : gridStep v d ∈ S := (hT.edge_mem hact.2).2
        have hEopp : E (gridStep v d) (d + 2) = true := by rw [hT.edge_symm, hact.2]
        refine ⟨(gridStep v d, d + 2), (hmem _).mpr huS, ?_⟩
        have hd : (d + 2) + 2 = d := by fin_cases d <;> decide
        simp [stateTags, hEopp, gridStep_opp, hd]
      | convexArc v d =>
        by_cases hE : E v d = true
        · have huS : gridStep v d ∈ S := (hT.edge_mem hE).2
          have hEopp : E (gridStep v d) (d + 2) = true := by rw [hT.edge_symm, hE]
          refine ⟨(gridStep v d, d + 2), (hmem _).mpr huS, ?_⟩
          have hd : (d + 2) + 2 = d := by fin_cases d <;> decide
          simp [stateTags, hEopp, gridStep_opp, hd]
        · refine ⟨(v, d), (hmem _).mpr hact, ?_⟩
          simp [stateTags, hE]
  -- Prove `tags.Nodup`: each `stateTags E q` is `Nodup`, and for `q₁ ≠ q₂`, `stateTags E q₁` and `stateTags E q₂` are disjoint!
  have htags_nodup : tags.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro q _
      dsimp only [stateTags]
      split_ifs <;> simp
    · exact hnodup.imp_of_mem fun {q₁ q₂} _ _ hne => by
        rcases q₁ with ⟨v₁, d₁⟩
        rcases q₂ with ⟨v₂, d₂⟩
        intro t ht1 ht2
        dsimp only [stateTags] at ht1 ht2
        split_ifs at ht1 with hE1 <;> split_ifs at ht2 with hE2 <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1 ht2
        · rcases ht1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases ht2 with h | h | h | h | h | h <;>
            first
            | (exfalso; cases h; done)
            | (cases h; exact hne rfl)
            | (have h1 : gridStep v₁ d₁ = gridStep v₂ d₂ := by injection h
               have h2 : d₁ + 2 = d₂ + 2 := by injection h
               have hd : d₁ = d₂ := by fin_cases d₁ <;> fin_cases d₂ <;> simp_all
               have hv : v₁ = v₂ := gridStep_left_inj d₁ (by rw [← hd] at h1; exact h1)
               exact hne (Prod.ext hv hd))
        · rcases ht1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases ht2 with h | h <;>
            first
            | (exfalso; cases h; done)
            | (have h1 : gridStep v₁ d₁ = v₂ := by injection h
               have h2 : d₁ + 2 = d₂ := by injection h
               have hE2' : E v₂ d₂ = true := by rw [← h1, ← h2, hT.edge_symm, hE1]
               exact hE2 hE2')
        · rcases ht1 with rfl | rfl <;>
            rcases ht2 with h | h | h | h | h | h <;>
            first
            | (exfalso; cases h; done)
            | (have h1 : v₁ = gridStep v₂ d₂ := by injection h
               have h2 : d₁ = d₂ + 2 := by injection h
               have hE1' : E v₁ d₁ = true := by rw [h1, h2, hT.edge_symm, hE2]
               exact hE1 hE1')
        · rcases ht1 with rfl | rfl <;> rcases ht2 with h | h <;>
            first
            | (exfalso; cases h; done)
            | (cases h; exact hne rfl)
  -- Verify cyclic endpoint and velocity matching along `tags`!
  -- General helper: flattening a list of non-empty chains `f : α → List PieceTag` whose internal
  -- links match and where `last (f (xs[i]))` connects to `head (f (xs[(i+1) % n]))` yields
  -- cyclic matching on `xs.flatMap f`!
  have hflat_match : ∀ (k : Fin tags.length),
      (tagToPiece P (tags[k.1])).pos (tagToPiece P (tags[k.1])).len =
        (tagToPiece P (tags[(k.1 + 1) % tags.length]'(Nat.mod_lt _ hM_pos))).pos 0 ∧
      (tagToPiece P (tags[k.1])).vel (tagToPiece P (tags[k.1])).len =
        (tagToPiece P (tags[(k.1 + 1) % tags.length]'(Nat.mod_lt _ hM_pos))).vel 0 := by
    have hchain_all : ∀ (xs : List ((ℤ × ℤ) × Fin 4)),
        (∀ (j : ℕ) (hj : j + 1 < xs.length), xs[j + 1]'hj = tourNext E (xs[j]'(Nat.lt_of_succ_lt hj))) →
        ∀ (i : ℕ) (hi : i + 1 < (xs.flatMap (stateTags E)).length),
          (tagToPiece P ((xs.flatMap (stateTags E))[i]'(Nat.lt_of_succ_lt hi))).pos
            (tagToPiece P ((xs.flatMap (stateTags E))[i]'(Nat.lt_of_succ_lt hi))).len =
            (tagToPiece P ((xs.flatMap (stateTags E))[i + 1]'hi)).pos 0 ∧
          (tagToPiece P ((xs.flatMap (stateTags E))[i]'(Nat.lt_of_succ_lt hi))).vel
            (tagToPiece P ((xs.flatMap (stateTags E))[i]'(Nat.lt_of_succ_lt hi))).len =
            (tagToPiece P ((xs.flatMap (stateTags E))[i + 1]'hi)).vel 0 := by
      intro xs
      induction xs with
      | nil => intro _ i hi; simp at hi
      | cons q qs ih =>
        intro hxs i hi
        simp only [List.flatMap_cons] at hi ⊢
        let A := stateTags E q
        let B := qs.flatMap (stateTags E)
        have hch := stateTags_chain P E q
        by_cases hi1 : i + 1 < A.length
        · have hi0 : i < A.length := Nat.lt_of_succ_lt hi1
          change (tagToPiece P ((A ++ B)[i]'(Nat.lt_of_succ_lt hi))).pos
                (tagToPiece P ((A ++ B)[i]'(Nat.lt_of_succ_lt hi))).len =
              (tagToPiece P ((A ++ B)[i + 1]'hi)).pos 0 ∧
            (tagToPiece P ((A ++ B)[i]'(Nat.lt_of_succ_lt hi))).vel
                (tagToPiece P ((A ++ B)[i]'(Nat.lt_of_succ_lt hi))).len =
              (tagToPiece P ((A ++ B)[i + 1]'hi)).vel 0
          simp only [List.getElem_append_left hi0, List.getElem_append_left hi1]
          exact hch.2.2.2.2.2 i hi1
        · by_cases hi0 : i < A.length
          · -- Boundary from last of `A` to head of `B`!
            have hi_eq : i = A.length - 1 := by omega
            have hB_pos : 0 < B.length := by
              have hlen_app : (A ++ B).length = A.length + B.length := List.length_append
              change i + 1 < (A ++ B).length at hi
              omega
            have hqs_ne : qs ≠ [] := by
              intro h; simp [B, h] at hB_pos
            rcases List.exists_cons_of_ne_nil hqs_ne with ⟨q₂, qs₂, hqs_eq⟩
            have hq2_eq : q₂ = tourNext E q := by
              have := hxs 0 (by simp [hqs_eq])
              simpa [hqs_eq] using this
            have hA_last : A[i]'hi0 = A.getLast hch.1 := by
              rw [List.getLast_eq_getElem]; congr 1
            have hB_head : B[i + 1 - A.length]'(by
                have hlen_app : (A ++ B).length = A.length + B.length := List.length_append
                change i + 1 < (A ++ B).length at hi
                omega) =
                (stateTags E q₂).head (stateTags_chain P E q₂).1 := by
              have hidx : i + 1 - A.length = 0 := by omega
              simp only [hidx, B, hqs_eq, List.flatMap_cons]
              have hne2 : (stateTags E q₂).length > 0 := List.length_pos_of_ne_nil (stateTags_chain P E q₂).1
              rw [List.getElem_append_left hne2, List.head_eq_getElem_zero]
            have hch2 := stateTags_chain P E q₂
            dsimp only at hch hch2
            change (tagToPiece P ((A ++ B)[i]'(Nat.lt_of_succ_lt hi))).pos
                  (tagToPiece P ((A ++ B)[i]'(Nat.lt_of_succ_lt hi))).len =
                (tagToPiece P ((A ++ B)[i + 1]'hi)).pos 0 ∧
              (tagToPiece P ((A ++ B)[i]'(Nat.lt_of_succ_lt hi))).vel
                  (tagToPiece P ((A ++ B)[i]'(Nat.lt_of_succ_lt hi))).len =
                (tagToPiece P ((A ++ B)[i + 1]'hi)).vel 0
            simp only [List.getElem_append_left hi0, List.getElem_append_right (Nat.le_of_not_lt hi1)]
            rw [hA_last, hB_head]
            exact ⟨hch.2.2.2.1.trans ((congrArg (stateStartPos P) hq2_eq.symm).trans hch2.2.1.symm),
                   hch.2.2.2.2.1.trans ((congrArg stateStartVel hq2_eq.symm).trans hch2.2.2.1.symm)⟩
          · -- Strictly inside `B`: apply `ih`!
            have hge : A.length ≤ i := Nat.le_of_not_lt hi0
            have hge1 : A.length ≤ i + 1 := by omega
            change (tagToPiece P ((A ++ B)[i]'(Nat.lt_of_succ_lt hi))).pos
                  (tagToPiece P ((A ++ B)[i]'(Nat.lt_of_succ_lt hi))).len =
                (tagToPiece P ((A ++ B)[i + 1]'hi)).pos 0 ∧
              (tagToPiece P ((A ++ B)[i]'(Nat.lt_of_succ_lt hi))).vel
                  (tagToPiece P ((A ++ B)[i]'(Nat.lt_of_succ_lt hi))).len =
                (tagToPiece P ((A ++ B)[i + 1]'hi)).vel 0
            simp only [List.getElem_append_right hge, List.getElem_append_right hge1]
            have hsub : i + 1 - A.length = (i - A.length) + 1 := by omega
            have hqs_chain : ∀ (j : ℕ) (hj : j + 1 < qs.length),
                qs[j + 1]'hj = tourNext E (qs[j]'(Nat.lt_of_succ_lt hj)) := fun j hj => by
              have := hxs (j + 1) (by simpa using Nat.succ_lt_succ hj)
              simpa using this
            have hB_lt : (i - A.length) + 1 < B.length := by
              have hlen_app : (A ++ B).length = A.length + B.length := List.length_append
              change i + 1 < (A ++ B).length at hi
              omega
            have hres := ih hqs_chain (i - A.length) hB_lt
            simpa [B, hsub] using hres
    intro ⟨k, hk⟩
    by_cases hlast : k + 1 < tags.length
    · have hmod : (k + 1) % tags.length = k + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod]
      exact hchain_all cyc (fun j hj => by
        simpa [Nat.mod_eq_of_lt hj] using hstep j (Nat.lt_of_succ_lt hj)) k hlast
    · -- Wrap-around: `k = tags.length - 1`, `(k + 1) % tags.length = 0`!
      have hk_eq : k = tags.length - 1 := by omega
      have hmod : (k + 1) % tags.length = 0 := by
        have : k + 1 = tags.length := by omega
        rw [this, Nat.mod_self]
      simp only [hmod]
      have hcyc_pos : 0 < cyc.length := List.length_pos_of_ne_nil hcyc_ne
      have hwrap : cyc[0]'hcyc_pos = tourNext E (cyc[cyc.length - 1]'(by omega)) := by
        have := hstep (cyc.length - 1) (by omega)
        have h1 : (cyc.length - 1 + 1) % cyc.length = 0 := by
          rw [Nat.sub_add_cancel hcyc_pos, Nat.mod_self]
        simpa [h1] using this
      have htag0 : tags[0]'hM_pos = (stateTags E (cyc[0]'hcyc_pos)).head (stateTags_chain P E _).1 := by
        rcases List.exists_cons_of_ne_nil hcyc_ne with ⟨q₀, qs₀, hq₀⟩
        simp only [tags, hq₀, List.flatMap_cons, List.getElem_cons_zero]
        have hpos0 : 0 < (stateTags E q₀).length := List.length_pos_of_ne_nil (stateTags_chain P E q₀).1
        rw [List.getElem_append_left hpos0, List.head_eq_getElem_zero]
      have htagLast : tags[k]'hk = (stateTags E (cyc[cyc.length - 1]'(by omega))).getLast (stateTags_chain P E _).1 := by
        have h1 : tags[k]'hk = tags.getLast htags_ne := by
          rw [List.getLast_eq_getElem]; congr 1
        rw [h1]
        have hsplit : cyc = cyc.dropLast ++ [cyc[cyc.length - 1]'(by omega)] := by
          have := List.dropLast_append_getLast hcyc_ne
          rw [List.getLast_eq_getElem] at this
          exact this.symm
        have hflat_split : tags = cyc.dropLast.flatMap (stateTags E) ++ stateTags E (cyc[cyc.length - 1]'(by omega)) := by
          dsimp only [tags]
          conv_lhs => rw [hsplit]
          simp [List.flatMap_append]
        have hne_last := (stateTags_chain P E (cyc[cyc.length - 1]'(by omega))).1
        have hlast_app : (cyc.dropLast.flatMap (stateTags E) ++ stateTags E (cyc[cyc.length - 1]'(by omega))).getLast
            (by rw [← hflat_split]; exact htags_ne) =
            (stateTags E (cyc[cyc.length - 1]'(by omega))).getLast hne_last :=
          List.getLast_append_of_ne_nil _ hne_last
        simpa [hflat_split] using hlast_app
      have hchL := stateTags_chain P E (cyc[cyc.length - 1]'(by omega))
      have hch0 := stateTags_chain P E (cyc[0]'hcyc_pos)
      dsimp only at hchL hch0
      rw [htagLast, htag0]
      exact ⟨hchL.2.2.2.1.trans ((congrArg (stateStartPos P) hwrap.symm).trans hch0.2.1.symm),
             hchL.2.2.2.2.1.trans ((congrArg stateStartVel hwrap.symm).trans hch0.2.2.1.symm)⟩
  -- Apply `glueSmoothPieces`!
  let pieces : Fin tags.length → SmoothPiece := fun k => tagToPiece P tags[k.1]
  have hdisj : ∀ k₁ k₂ : Fin tags.length, k₁ ≠ k₂ →
      Disjoint ((pieces k₁).pos '' Set.Ico 0 (pieces k₁).len)
               ((pieces k₂).pos '' Set.Ico 0 (pieces k₂).len) := by
    intro k₁ k₂ hne
    have ht_ne : tags[k₁.1] ≠ tags[k₂.1] := fun h =>
      hne (Fin.ext ((List.Nodup.getElem_inj_iff htags_nodup).mp h))
    apply tags_disjoint P hT tags[k₁.1] tags[k₂.1] ht_ne
    intro t ht
    have hact : IsActiveTag S E t := (htags_mem t).mp (by
      rcases ht with rfl | rfl <;> exact List.getElem_mem _)
    cases t <;> simp [IsActiveTag] at hact ⊢ <;> exact hact.2
  rcases glueSmoothPieces hM_pos pieces
      (fun k => (hflat_match k).1) (fun k => (hflat_match k).2)
      (fun k => tagToPiece_injOn P tags[k.1]) hdisj with
    ⟨γ, hγ_c1, hγ_per, hγ_reg, hγ_inj, hγ_range⟩
  refine ⟨γ, hγ_c1, hγ_per, hγ_reg, hγ_inj, ?_⟩
  rw [hγ_range]
  ext z
  simp only [Set.mem_iUnion, pieces]
  constructor
  · rintro ⟨k, hz⟩
    exact ⟨tags[k.1], (htags_mem _).mp (List.getElem_mem _), hz⟩
  · rintro ⟨t, hact, hz⟩
    rcases List.getElem_of_mem ((htags_mem t).mpr hact) with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, hz⟩

end HaloDisproof
