/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HaloDisproof.Defs.Analysis
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Proof of Lemma 3.3: Permutation Concentration

Pure Mathlib proof of the bounded-differences exponential concentration inequality for
independent uniformly random permutations (`lem_3_3_perm_conc_proved`):
1. `hoeffding_1d` & `hoeffding_fin`: Hoeffding's lemma `E[e^{s X}] ≤ e^{s^2 b^2 / 8}` for
   any centered bounded random variable on a finite type.
2. `perm_mgf_le`: MGF bound `E[e^{s(Z - EZ)}] ≤ e^{s^2 N b^2 / 8}` on `Equiv.Perm (Fin N)`
   by induction on `N` via right-transposition coupling between fibers.
3. `prod_perm_mgf_le`: Tensorization across `M` independent permutations by induction on `M`.
4. `lem_3_3_perm_conc_proved`: Two-sided Chernoff optimization at `s = 4u / Σ`. -/

@[expose] public section
noncomputable section

namespace HaloDisproof

open Finset
open scoped Classical

/-! ### Step 1: Hoeffding's Lemma on Finite Types -/

private lemma hoeffding_1d (p t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) * Real.exp (-p * t) + p * Real.exp ((1 - p) * t) ≤ Real.exp (t ^ 2 / 8) := by
  have hden_pos : ∀ x : ℝ, 0 < (1 - p) + p * Real.exp x := by
    intro x
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · norm_num
    · have : 0 < p * Real.exp x := mul_pos hp_pos (Real.exp_pos x)
      linarith
  -- Equivalently show f(x) = x^2 / 8 + p * x - log ((1 - p) + p * exp x) ≥ 0
  let f : ℝ → ℝ := fun x => x ^ 2 / 8 + p * x - Real.log ((1 - p) + p * Real.exp x)
  let f' : ℝ → ℝ := fun x => x / 4 + p - (p * Real.exp x) / ((1 - p) + p * Real.exp x)
  let f'' : ℝ → ℝ := fun x =>
    1 / 4 - (p * (1 - p) * Real.exp x) / ((1 - p) + p * Real.exp x) ^ 2
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 8 + p * y) (x / 4 + p) x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 8) (2 * x / 8) x := by
        simpa [mul_div_assoc] using (hasDerivAt_pow 2 x).div_const (8 : ℝ)
      have hlin : HasDerivAt (fun y : ℝ => p * y) p x := by
        simpa using (hasDerivAt_id x).const_mul p
      convert hsq.add hlin using 1; ring
    have h2 : HasDerivAt (fun y : ℝ => (1 - p) + p * Real.exp y) (p * Real.exp x) x := by
      have hexp : HasDerivAt (fun y : ℝ => p * Real.exp y) (p * Real.exp x) x :=
        (Real.hasDerivAt_exp x).const_mul p
      simpa using hexp.const_add (1 - p)
    have h3 : HasDerivAt (fun y : ℝ => Real.log ((1 - p) + p * Real.exp y))
        ((p * Real.exp x) / ((1 - p) + p * Real.exp x)) x :=
      h2.log (hden_pos x).ne'
    exact h1.sub h3
  have hf'_deriv : ∀ x : ℝ, HasDerivAt f' (f'' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y / 4 + p) (1 / 4) x := by
      simpa using ((hasDerivAt_id x).div_const (4 : ℝ)).add_const p
    have hnum : HasDerivAt (fun y : ℝ => p * Real.exp y) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun y : ℝ => (1 - p) + p * Real.exp y) (p * Real.exp x) x := by
      simpa using hnum.const_add (1 - p)
    have hq := hnum.div hden (hden_pos x).ne'
    have hq' : HasDerivAt (fun y : ℝ => (p * Real.exp y) / ((1 - p) + p * Real.exp y))
        ((p * (1 - p) * Real.exp x) / ((1 - p) + p * Real.exp x) ^ 2) x := by
      convert hq using 1; ring
    exact h1.sub hq'
  have hf''_nn : ∀ x : ℝ, 0 ≤ f'' x := by
    intro x
    dsimp only [f'']
    rw [sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos (hden_pos x)) (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg ((1 - p) - p * Real.exp x)]
  have hf'_mono : Monotone f' :=
    monotone_of_deriv_nonneg (fun x => (hf'_deriv x).differentiableAt)
      (fun x => by rw [(hf'_deriv x).deriv]; exact hf''_nn x)
  have hf'_zero : f' 0 = 0 := by
    dsimp only [f']
    simp
  have hf_zero : f 0 = 0 := by
    dsimp only [f]
    simp
  have hf_nn : 0 ≤ f t := by
    rcases le_total 0 t with ht | ht
    · have hmono : MonotoneOn f (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hf_deriv x).deriv]
            have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
            simpa [hf'_zero] using hf'_mono hx0)
      simpa [hf_zero] using hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
    · have hanti : AntitoneOn f (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hf_deriv x).deriv]
            have hx0 : x ≤ 0 := le_of_lt (by simpa [interior_Iic] using hx)
            simpa [hf'_zero] using hf'_mono hx0)
      simpa [hf_zero] using hanti ht (by simp : (0 : ℝ) ∈ Set.Iic 0) ht
  -- Convert f t ≥ 0 back to the exponential inequality
  have hlog_le : Real.log ((1 - p) + p * Real.exp t) ≤ t ^ 2 / 8 + p * t := by
    dsimp only [f] at hf_nn; linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (hden_pos t)] at hexp_le
  have hmul := mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos (-p * t)).le
  calc (1 - p) * Real.exp (-p * t) + p * Real.exp ((1 - p) * t)
      = Real.exp (-p * t) * ((1 - p) + p * Real.exp t) := by
          have hexp_comb : Real.exp (-p * t) * Real.exp t = Real.exp ((1 - p) * t) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (1 - p) * Real.exp (-p * t) + p * Real.exp ((1 - p) * t)
              = (1 - p) * Real.exp (-p * t) + p * (Real.exp (-p * t) * Real.exp t) := by
                rw [hexp_comb]
            _ = Real.exp (-p * t) * ((1 - p) + p * Real.exp t) := by ring
    _ ≤ Real.exp (-p * t) * Real.exp (t ^ 2 / 8 + p * t) := hmul
    _ = Real.exp (t ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring

private lemma finExpect_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    finExpect (fun _ : Ω => c) = c := by
  unfold finExpect
  have hne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma finExpect_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    finExpect (fun ω => f ω + g ω) = finExpect f + finExpect g := by
  unfold finExpect
  rw [Finset.sum_add_distrib, mul_add]

private lemma finExpect_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    finExpect (fun ω => f ω - g ω) = finExpect f - finExpect g := by
  unfold finExpect
  rw [Finset.sum_sub_distrib, mul_sub]

private lemma finExpect_mul_const {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    finExpect (fun ω => c * f ω) = c * finExpect f := by
  unfold finExpect
  rw [← Finset.mul_sum]; ring

private lemma finExpect_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    finExpect f ≤ finExpect g := by
  unfold finExpect
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ω _ => h ω)) (by positivity)

private lemma hoeffding_fin {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (a b s : ℝ) (hb : 0 ≤ b)
    (hmean : finExpect X = 0) (hrange : ∀ ω, a ≤ X ω ∧ X ω ≤ a + b) :
    finExpect (fun ω => Real.exp (s * X ω)) ≤ Real.exp (s ^ 2 * b ^ 2 / 8) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha0 : a = 0 := by
      have hX : X = fun _ => a := funext (fun ω => le_antisymm (by linarith [(hrange ω).2]) (hrange ω).1)
      have : finExpect X = a := by rw [hX, finExpect_const]
      linarith
    have hX0 : ∀ ω, X ω = 0 := fun ω => by linarith [(hrange ω).1, (hrange ω).2]
    simp [hX0, finExpect_const]
  · have ha_le0 : a ≤ 0 := by
      have := finExpect_mono (fun ω => (hrange ω).1)
      rw [finExpect_const, hmean] at this
      exact this
    have hab_ge0 : 0 ≤ a + b := by
      have := finExpect_mono (fun ω => (hrange ω).2)
      rw [finExpect_const, hmean] at this
      exact this
    set p : ℝ := -a / b
    have hp0 : 0 ≤ p := div_nonneg (by linarith) hb_pos.le
    have hp1 : p ≤ 1 := by rw [div_le_one hb_pos]; linarith
    have hpt : ∀ ω, Real.exp (s * X ω) ≤
        ((a + b - X ω) / b) * Real.exp (s * a) + ((X ω - a) / b) * Real.exp (s * (a + b)) := by
      intro ω
      set θ : ℝ := (X ω - a) / b
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith [(hrange ω).1]) hb_pos.le
      have h1θ0 : 0 ≤ 1 - θ := by
        have : θ ≤ 1 := by rw [div_le_one hb_pos]; linarith [(hrange ω).2]
        linarith
      have h1θ_eq : 1 - θ = (a + b - X ω) / b := by
        dsimp only [θ]; field_simp [hb_pos.ne']; ring
      have hcomb : (1 - θ) * (s * a) + θ * (s * (a + b)) = s * X ω := by
        rw [h1θ_eq]; dsimp only [θ]; field_simp [hb_pos.ne']; ring
      have hconv := convexOn_exp.2 (Set.mem_univ (s * a)) (Set.mem_univ (s * (a + b))) h1θ0 hθ0
        (by ring : (1 - θ) + θ = 1)
      rw [smul_eq_mul, smul_eq_mul, hcomb, smul_eq_mul, smul_eq_mul, h1θ_eq] at hconv
      exact hconv
    have hexp_bound : finExpect (fun ω => Real.exp (s * X ω)) ≤
        (1 - p) * Real.exp (s * a) + p * Real.exp (s * (a + b)) := by
      refine le_trans (finExpect_mono hpt) ?_
      rw [finExpect_add]
      have h1 : finExpect (fun ω => (a + b - X ω) / b * Real.exp (s * a)) =
          (1 - p) * Real.exp (s * a) := by
        have hlin : (fun ω => (a + b - X ω) / b * Real.exp (s * a)) =
            fun ω => ((a + b) / b * Real.exp (s * a)) - (Real.exp (s * a) / b) * X ω := by
          ext ω; ring
        rw [hlin, finExpect_sub, finExpect_const, finExpect_mul_const, hmean, mul_zero, sub_zero]
        congr 1; dsimp only [p]; field_simp [hb_pos.ne']; ring
      have h2 : finExpect (fun ω => (X ω - a) / b * Real.exp (s * (a + b))) =
          p * Real.exp (s * (a + b)) := by
        have hlin : (fun ω => (X ω - a) / b * Real.exp (s * (a + b))) =
            fun ω => (Real.exp (s * (a + b)) / b) * X ω + (-a / b * Real.exp (s * (a + b))) := by
          ext ω; ring
        rw [hlin, finExpect_add, finExpect_mul_const, hmean, mul_zero, zero_add, finExpect_const]
      rw [h1, h2]
    refine le_trans hexp_bound ?_
    have ha_eq : s * a = -p * (s * b) := by dsimp only [p]; field_simp [hb_pos.ne']
    have hab_eq : s * (a + b) = (1 - p) * (s * b) := by
      dsimp only [p]; field_simp [hb_pos.ne']; ring
    rw [ha_eq, hab_eq]
    calc (1 - p) * Real.exp (-p * (s * b)) + p * Real.exp ((1 - p) * (s * b))
        ≤ Real.exp ((s * b) ^ 2 / 8) := hoeffding_1d p (s * b) hp0 hp1
      _ = Real.exp (s ^ 2 * b ^ 2 / 8) := by congr 1; ring

/-! ### Step 2: Single Permutation MGF Bound by Induction on `N` -/

/-- Lift `σ ∈ Perm (Fin N)` to `Perm (Fin (N + 1))` mapping `Fin.last N ↦ v`. -/
private def liftPerm {N : ℕ} (v : Fin (N + 1)) (σ : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin (N + 1)) :=
  let extσ : Equiv.Perm (Fin (N + 1)) :=
    { toFun := fun i => Fin.lastCases (Fin.last N) (fun j => (σ j).castSucc) i
      invFun := fun i => Fin.lastCases (Fin.last N) (fun j => (σ.symm j).castSucc) i
      left_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i
      right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i }
  Equiv.swap (Fin.last N) v * extσ

private lemma liftPerm_last {N : ℕ} (v : Fin (N + 1)) (σ : Equiv.Perm (Fin N)) :
    liftPerm v σ (Fin.last N) = v := by
  simp [liftPerm]

private lemma liftPerm_mul_swap {N : ℕ} (v : Fin (N + 1)) (σ : Equiv.Perm (Fin N))
    (x y : Fin N) :
    liftPerm v (σ * Equiv.swap x y) = liftPerm v σ * Equiv.swap x.castSucc y.castSucc := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · have hx : Fin.last N ≠ x.castSucc := (Fin.castSucc_lt_last x).ne'
    have hy : Fin.last N ≠ y.castSucc := (Fin.castSucc_lt_last y).ne'
    simp [liftPerm, Equiv.swap_apply_of_ne_of_ne hx hy]
  · intro j
    simp only [liftPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
    by_cases hjx : j = x
    · subst hjx; simp
    · by_cases hjy : j = y
      · subst hjy; simp
      · have h1 : j.castSucc ≠ x.castSucc := fun h => hjx (Fin.castSucc_injective _ h)
        have h2 : j.castSucc ≠ y.castSucc := fun h => hjy (Fin.castSucc_injective _ h)
        simp [Equiv.swap_apply_of_ne_of_ne hjx hjy, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Bijection `Fin (N + 1) × Perm (Fin N) ≃ Perm (Fin (N + 1))`. -/
private def permSplitEquiv (N : ℕ) :
    Fin (N + 1) × Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin (N + 1)) where
  toFun := fun ⟨v, σ⟩ => liftPerm v σ
  invFun := fun π =>
    let v := π (Fin.last N)
    let τ := Equiv.swap (Fin.last N) v * π
    have hτ_last : τ (Fin.last N) = Fin.last N := by
      simp [τ, v]
    have hτ_lt : ∀ j : Fin N, τ j.castSucc ≠ Fin.last N := by
      intro j h
      have := τ.injective (h.trans hτ_last.symm)
      exact (Fin.castSucc_lt_last j).ne this
    have hτ_inv_lt : ∀ j : Fin N, τ.symm j.castSucc ≠ Fin.last N := by
      intro j h
      have := congrArg τ h
      simp [hτ_last] at this
    let σ : Equiv.Perm (Fin N) :=
      { toFun := fun j => (τ j.castSucc).castPred (hτ_lt j)
        invFun := fun j => (τ.symm j.castSucc).castPred (hτ_inv_lt j)
        left_inv := fun j => by
          apply Fin.ext; simp
        right_inv := fun j => by
          apply Fin.ext; simp }
    (v, σ)
  left_inv := fun ⟨v, σ⟩ => by
    apply Prod.ext
    · exact liftPerm_last v σ
    · ext j
      have hcancel : Equiv.swap (Fin.last N) v * liftPerm v σ =
          { toFun := fun i => Fin.lastCases (Fin.last N) (fun j => (σ j).castSucc) i
            invFun := fun i => Fin.lastCases (Fin.last N) (fun j => (σ.symm j).castSucc) i
            left_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i
            right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i } := by
        simp [liftPerm, ← mul_assoc]
      simp [liftPerm_last, hcancel]
  right_inv := fun π => by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · change (liftPerm (π (Fin.last N)) _ (Fin.last N)).val = (π (Fin.last N)).val
      rw [liftPerm_last]
    · intro j
      simp only [liftPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Fin.lastCases_castSucc,
        Fin.castSucc_castPred]
      simp

private lemma finExpect_congr_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) :
    finExpect f = finExpect (fun a => f (e a)) := by
  unfold finExpect
  rw [Fintype.card_congr e, ← Equiv.sum_comp e f]

private lemma finExpect_prod {α β : Type*} [Fintype α] [Fintype β]
    (f : α × β → ℝ) :
    finExpect f = finExpect (fun a => finExpect (fun b => f (a, b))) := by
  unfold finExpect
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  ring

private lemma perm_mgf_le : ∀ (N : ℕ) (b : ℝ), 0 ≤ b →
    ∀ (Z : Equiv.Perm (Fin N) → ℝ),
      (∀ π x y, |Z (π * Equiv.swap x y) - Z π| ≤ b) →
      ∀ s : ℝ,
        finExpect (fun π => Real.exp (s * (Z π - finExpect Z))) ≤
          Real.exp (s ^ 2 * (N : ℝ) * b ^ 2 / 8)
  | 0, b, _, Z, _, s => by
      have hZ : ∀ π : Equiv.Perm (Fin 0), Z π = finExpect Z := by
        intro π
        have hfun : Z = fun _ => Z π := funext (fun σ => congrArg Z (Subsingleton.elim σ π))
        rw [hfun, finExpect_const]
      simp [hZ, finExpect_const]
  | N + 1, b, hb, Z, hdiff, s => by
      let μ : Fin (N + 1) → ℝ := fun v => finExpect (fun σ => Z (liftPerm v σ))
      have hEZ : finExpect Z = finExpect μ := by
        rw [finExpect_congr_equiv (permSplitEquiv N) Z, finExpect_prod]
        rfl
      -- Bound |μ u - μ v| ≤ b using the bijection π ↦ swap u v * π = π * swap (π⁻¹ u) (π⁻¹ v)
      have hμ_diff : ∀ u v : Fin (N + 1), |μ v - μ u| ≤ b := by
        intro u v
        -- Re-express μ v via the bijection σ ↦ (permSplitEquiv N).symm (swap u v * liftPerm u σ)
        let ψ : Equiv.Perm (Fin N) → Equiv.Perm (Fin N) := fun σ =>
          ((permSplitEquiv N).symm (Equiv.swap u v * liftPerm u σ)).2
        have hψ_eq : ∀ σ, liftPerm v (ψ σ) = Equiv.swap u v * liftPerm u σ := by
          intro σ
          have h1 : (Equiv.swap u v * liftPerm u σ) (Fin.last N) = v := by
            simp [liftPerm_last]
          have h2 : ((permSplitEquiv N).symm (Equiv.swap u v * liftPerm u σ)).1 = v := h1
          have h3 := (permSplitEquiv N).apply_symm_apply (Equiv.swap u v * liftPerm u σ)
          change liftPerm ((permSplitEquiv N).symm (Equiv.swap u v * liftPerm u σ)).1 (ψ σ) = _ at h3
          rwa [h2] at h3
        have hψ_inj : Function.Injective ψ := by
          intro σ₁ σ₂ h
          have h1 : Equiv.swap u v * liftPerm u σ₁ = Equiv.swap u v * liftPerm u σ₂ := by
            rw [← hψ_eq σ₁, ← hψ_eq σ₂, h]
          have h2 : permSplitEquiv N (u, σ₁) = permSplitEquiv N (u, σ₂) := mul_left_cancel h1
          exact congrArg Prod.snd ((permSplitEquiv N).injective h2)
        let eψ : Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin N) :=
          Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψ_inj)
        have hμv : μ v = finExpect (fun σ => Z (Equiv.swap u v * liftPerm u σ)) := by
          dsimp only [μ]
          rw [finExpect_congr_equiv eψ]
          congr 1; ext σ; exact congrArg Z (hψ_eq σ)
        rw [hμv, show μ u = finExpect (fun σ => Z (liftPerm u σ)) from rfl, ← finExpect_sub]
        unfold finExpect
        have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by positivity
        rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
        calc (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ *
              |∑ σ : Equiv.Perm (Fin N), (Z (Equiv.swap u v * liftPerm u σ) - Z (liftPerm u σ))|
            ≤ (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ *
              ∑ σ : Equiv.Perm (Fin N), |Z (Equiv.swap u v * liftPerm u σ) - Z (liftPerm u σ)| := by
                gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ *
              ∑ _σ : Equiv.Perm (Fin N), b := by
                gcongr with σ
                have hconj : Equiv.swap u v * liftPerm u σ =
                    liftPerm u σ * Equiv.swap ((liftPerm u σ).symm u) ((liftPerm u σ).symm v) := by
                  ext x
                  simp only [Equiv.Perm.mul_apply]
                  by_cases h1 : x = (liftPerm u σ).symm u
                  · subst h1; simp
                  · by_cases h2 : x = (liftPerm u σ).symm v
                    · subst h2; simp
                    · have h1' : liftPerm u σ x ≠ u := fun h => h1 ((liftPerm u σ).symm_apply_eq.mpr h.symm).symm
                      have h2' : liftPerm u σ x ≠ v := fun h => h2 ((liftPerm u σ).symm_apply_eq.mpr h.symm).symm
                      simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
                rw [hconj]
                exact hdiff (liftPerm u σ) _ _
          _ = b := by
                simp [Finset.sum_const, nsmul_eq_mul]
      -- Apply IH to each fiber v
      have hfiber : ∀ v : Fin (N + 1),
          finExpect (fun σ => Real.exp (s * (Z (liftPerm v σ) - μ v))) ≤
            Real.exp (s ^ 2 * (N : ℝ) * b ^ 2 / 8) := by
        intro v
        refine perm_mgf_le N b hb (fun σ => Z (liftPerm v σ)) ?_ s
        intro σ x y
        rw [liftPerm_mul_swap]
        exact hdiff (liftPerm v σ) x.castSucc y.castSucc
      -- Apply Hoeffding to v ↦ μ v - finExpect Z
      have hmin_exists : ∃ u₀ : Fin (N + 1), ∀ v, μ u₀ ≤ μ v := by
        obtain ⟨u₀, _, hu₀⟩ := Finset.exists_min_image Finset.univ μ Finset.univ_nonempty
        exact ⟨u₀, fun v => hu₀ v (Finset.mem_univ v)⟩
      rcases hmin_exists with ⟨u₀, hu₀⟩
      have houter : finExpect (fun v => Real.exp (s * (μ v - finExpect Z))) ≤
          Real.exp (s ^ 2 * b ^ 2 / 8) := by
        refine hoeffding_fin (fun v => μ v - finExpect Z) (μ u₀ - finExpect Z) b s hb ?_ ?_
        · rw [finExpect_sub, ← hEZ, finExpect_const, sub_self]
        · intro v
          constructor
          · linarith [hu₀ v]
          · have := (abs_le.mp (hμ_diff u₀ v)).2; linarith
      -- Combine outer and inner fibers
      rw [finExpect_congr_equiv (permSplitEquiv N), finExpect_prod]
      have hstep : ∀ v : Fin (N + 1),
          finExpect (fun σ => Real.exp (s * (Z (liftPerm v σ) - finExpect Z))) ≤
            Real.exp (s * (μ v - finExpect Z)) * Real.exp (s ^ 2 * (N : ℝ) * b ^ 2 / 8) := by
        intro v
        have hsplit : (fun σ => Real.exp (s * (Z (liftPerm v σ) - finExpect Z))) =
            fun σ => Real.exp (s * (μ v - finExpect Z)) *
              Real.exp (s * (Z (liftPerm v σ) - μ v)) := by
          ext σ; rw [← Real.exp_add]; congr 1; ring
        rw [hsplit, finExpect_mul_const]
        exact mul_le_mul_of_nonneg_left (hfiber v) (Real.exp_pos _).le
      calc finExpect (fun v => finExpect (fun σ => Real.exp (s * (Z (liftPerm v σ) - finExpect Z))))
          ≤ finExpect (fun v =>
              Real.exp (s * (μ v - finExpect Z)) * Real.exp (s ^ 2 * (N : ℝ) * b ^ 2 / 8)) :=
            finExpect_mono hstep
        _ = Real.exp (s ^ 2 * (N : ℝ) * b ^ 2 / 8) *
              finExpect (fun v => Real.exp (s * (μ v - finExpect Z))) := by
            rw [← finExpect_mul_const]; congr 1; ext v; ring
        _ ≤ Real.exp (s ^ 2 * (N : ℝ) * b ^ 2 / 8) * Real.exp (s ^ 2 * b ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left houter (Real.exp_pos _).le
        _ = Real.exp (s ^ 2 * ((N + 1 : ℕ) : ℝ) * b ^ 2 / 8) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring

/-! ### Step 3: Tensorization across `M` Independent Permutations -/

private def piSnocEquiv {M : ℕ} (α : Fin (M + 1) → Type*) :
    ((j : Fin M) → α j.castSucc) × α (Fin.last M) ≃ ((j : Fin (M + 1)) → α j) where
  toFun := fun ⟨f, a⟩ => Fin.snoc f a
  invFun := fun g => (fun j => g j.castSucc, g (Fin.last M))
  left_inv := fun ⟨f, a⟩ => by
    apply Prod.ext
    · ext j; simp
    · simp
  right_inv := fun g => by
    ext j
    refine Fin.lastCases ?_ ?_ j <;> simp

private lemma prod_perm_mgf_le : ∀ (M : ℕ) (N : Fin M → ℕ) (b : Fin M → ℝ),
    (∀ j, 0 ≤ b j) →
    ∀ (Z : ((j : Fin M) → Equiv.Perm (Fin (N j))) → ℝ),
      (∀ π j x y, |Z (Function.update π j (π j * Equiv.swap x y)) - Z π| ≤ b j) →
      ∀ s : ℝ,
        finExpect (fun π => Real.exp (s * (Z π - finExpect Z))) ≤
          Real.exp (s ^ 2 * (∑ j : Fin M, (N j : ℝ) * (b j) ^ 2) / 8)
  | 0, N, b, _, Z, _, s => by
      have hZ : ∀ π, Z π = finExpect Z := by
        intro π
        have hfun : Z = fun _ => Z π := funext (fun σ => congrArg Z (Subsingleton.elim σ π))
        rw [hfun, finExpect_const]
      simp [hZ, finExpect_const]
  | M + 1, N, b, hb, Z, hdiff, s => by
      let N' : Fin M → ℕ := fun j => N j.castSucc
      let b' : Fin M → ℝ := fun j => b j.castSucc
      let snocP (π' : (j : Fin M) → Equiv.Perm (Fin (N' j)))
          (σ : Equiv.Perm (Fin (N (Fin.last M)))) : (j : Fin (M + 1)) → Equiv.Perm (Fin (N j)) :=
        Fin.snoc (α := fun j => Equiv.Perm (Fin (N j))) π' σ
      let Z_cond : ((j : Fin M) → Equiv.Perm (Fin (N' j))) → ℝ :=
        fun π' => finExpect (fun σ : Equiv.Perm (Fin (N (Fin.last M))) => Z (snocP π' σ))
      have hEZ : finExpect Z = finExpect Z_cond := by
        rw [finExpect_congr_equiv (piSnocEquiv (fun j => Equiv.Perm (Fin (N j)))) Z, finExpect_prod]
        rfl
      have hcond_diff : ∀ π' j x y,
          |Z_cond (Function.update π' j (π' j * Equiv.swap x y)) - Z_cond π'| ≤ b' j := by
        intro π' j x y
        dsimp only [Z_cond]
        rw [← finExpect_sub]
        unfold finExpect
        have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (N (Fin.last M)))) : ℝ) := by
          positivity
        rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
        calc _ ≤ (Fintype.card (Equiv.Perm (Fin (N (Fin.last M)))) : ℝ)⁻¹ *
              ∑ σ, |Z (snocP (Function.update π' j (π' j * Equiv.swap x y)) σ) -
                    Z (snocP π' σ)| := by
                gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ (Fintype.card (Equiv.Perm (Fin (N (Fin.last M)))) : ℝ)⁻¹ *
              ∑ _σ : Equiv.Perm (Fin (N (Fin.last M))), b' j := by
                gcongr with σ
                have hupd : snocP (Function.update π' j (π' j * Equiv.swap x y)) σ =
                    Function.update (snocP π' σ) j.castSucc
                      ((snocP π' σ) j.castSucc * Equiv.swap x y) := by
                  funext k
                  refine Fin.lastCases ?_ ?_ k
                  · simp [snocP, Function.update_of_ne (Fin.castSucc_lt_last j).ne']
                  · intro i
                    by_cases hij : i = j
                    · subst hij; simp [snocP]
                    · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective _ h)
                      simp [snocP, Function.update_of_ne hij, Function.update_of_ne hne]
                rw [hupd]
                exact hdiff (snocP π' σ) j.castSucc x y
          _ = b' j := by
                simp [Finset.sum_const, nsmul_eq_mul]
      have houter := prod_perm_mgf_le M N' b' (fun j => hb j.castSucc) Z_cond hcond_diff s
      have hinner : ∀ π',
          finExpect (fun σ => Real.exp (s * (Z (snocP π' σ) - Z_cond π'))) ≤
            Real.exp (s ^ 2 * (N (Fin.last M) : ℝ) * (b (Fin.last M)) ^ 2 / 8) := by
        intro π'
        refine perm_mgf_le (N (Fin.last M)) (b (Fin.last M)) (hb (Fin.last M))
          (fun σ => Z (snocP π' σ)) ?_ s
        intro σ x y
        have hupd : snocP π' (σ * Equiv.swap x y) =
            Function.update (snocP π' σ) (Fin.last M)
              ((snocP π' σ) (Fin.last M) * Equiv.swap x y) := by
          funext k
          refine Fin.lastCases ?_ ?_ k
          · simp [snocP]
          · intro i
            simp [snocP]
        rw [hupd]
        exact hdiff (snocP π' σ) (Fin.last M) x y
      rw [finExpect_congr_equiv (piSnocEquiv (fun j => Equiv.Perm (Fin (N j)))), finExpect_prod]
      have hstep : ∀ π',
          finExpect (fun σ => Real.exp (s * (Z (snocP π' σ) - finExpect Z))) ≤
            Real.exp (s * (Z_cond π' - finExpect Z_cond)) *
              Real.exp (s ^ 2 * (N (Fin.last M) : ℝ) * (b (Fin.last M)) ^ 2 / 8) := by
        intro π'
        have hsplit : (fun σ => Real.exp (s * (Z (snocP π' σ) - finExpect Z))) =
            fun σ => Real.exp (s * (Z_cond π' - finExpect Z_cond)) *
              Real.exp (s * (Z (snocP π' σ) - Z_cond π')) := by
          ext σ; rw [← Real.exp_add, hEZ]; congr 1; ring
        rw [hsplit, finExpect_mul_const]
        exact mul_le_mul_of_nonneg_left (hinner π') (Real.exp_pos _).le
      calc finExpect (fun π' => finExpect (fun σ => Real.exp (s * (Z (snocP π' σ) - finExpect Z))))
          ≤ finExpect (fun π' =>
              Real.exp (s * (Z_cond π' - finExpect Z_cond)) *
                Real.exp (s ^ 2 * (N (Fin.last M) : ℝ) * (b (Fin.last M)) ^ 2 / 8)) :=
            finExpect_mono hstep
        _ = Real.exp (s ^ 2 * (N (Fin.last M) : ℝ) * (b (Fin.last M)) ^ 2 / 8) *
              finExpect (fun π' => Real.exp (s * (Z_cond π' - finExpect Z_cond))) := by
            rw [← finExpect_mul_const]; congr 1; ext π'; ring
        _ ≤ Real.exp (s ^ 2 * (N (Fin.last M) : ℝ) * (b (Fin.last M)) ^ 2 / 8) *
              Real.exp (s ^ 2 * (∑ j : Fin M, (N' j : ℝ) * (b' j) ^ 2) / 8) :=
            mul_le_mul_of_nonneg_left houter (Real.exp_pos _).le
        _ = Real.exp (s ^ 2 * (∑ j : Fin (M + 1), (N j : ℝ) * (b j) ^ 2) / 8) := by
            rw [← Real.exp_add, Fin.sum_univ_castSucc]
            congr 1; ring

/-! ### Step 4: Two-Sided Chernoff Optimization (Lemma 3.3) -/

private lemma finProb_chernoff {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (u s : ℝ) (hs : 0 < s) :
    finProb (fun ω => u ≤ X ω) ≤ Real.exp (-s * u) * finExpect (fun ω => Real.exp (s * X ω)) := by
  have hpt : ∀ ω : Ω, (if u ≤ X ω then (1 : ℝ) else 0) ≤ Real.exp (s * (X ω - u)) := by
    intro ω
    by_cases h : u ≤ X ω
    · simp only [h, ↓reduceIte]
      exact Real.one_le_exp (mul_nonneg hs.le (sub_nonneg.mpr h))
    · simp only [h, ↓reduceIte]
      exact (Real.exp_pos _).le
  have hprob_eq : finProb (fun ω => u ≤ X ω) = finExpect (fun ω => if u ≤ X ω then (1 : ℝ) else 0) := by
    unfold finProb finExpect
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hprob_eq]
  calc finExpect (fun ω => if u ≤ X ω then (1 : ℝ) else 0)
      ≤ finExpect (fun ω => Real.exp (s * (X ω - u))) := finExpect_mono hpt
    _ = finExpect (fun ω => Real.exp (-s * u) * Real.exp (s * X ω)) := by
          congr 1; ext ω; rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp (-s * u) * finExpect (fun ω => Real.exp (s * X ω)) := finExpect_mul_const _ _

theorem lem_3_3_perm_conc_proved
    {M : ℕ} (N : Fin M → ℕ) (b : Fin M → ℝ) (hb : ∀ j, 0 ≤ b j)
    (Z : ((j : Fin M) → Equiv.Perm (Fin (N j))) → ℝ)
    (hdiff : ∀ (π : (j : Fin M) → Equiv.Perm (Fin (N j))) (j : Fin M) (x y : Fin (N j)),
      |Z (Function.update π j (π j * Equiv.swap x y)) - Z π| ≤ b j)
    (u : ℝ) (hu : 0 < u)
    (hSigma : 0 < ∑ j : Fin M, (N j : ℝ) * (b j) ^ 2) :
    finProb (fun π => u ≤ |Z π - finExpect Z|) ≤
      2 * Real.exp (-2 * u ^ 2 / ∑ j : Fin M, (N j : ℝ) * (b j) ^ 2) := by
  set S : ℝ := ∑ j : Fin M, (N j : ℝ) * (b j) ^ 2
  set s : ℝ := 4 * u / S
  have hs : 0 < s := div_pos (by linarith) hSigma
  have hupper : finProb (fun π => u ≤ Z π - finExpect Z) ≤ Real.exp (-2 * u ^ 2 / S) := by
    calc finProb (fun π => u ≤ Z π - finExpect Z)
        ≤ Real.exp (-s * u) * finExpect (fun π => Real.exp (s * (Z π - finExpect Z))) :=
          finProb_chernoff (fun π => Z π - finExpect Z) u s hs
      _ ≤ Real.exp (-s * u) * Real.exp (s ^ 2 * S / 8) :=
          mul_le_mul_of_nonneg_left (prod_perm_mgf_le M N b hb Z hdiff s) (Real.exp_pos _).le
      _ = Real.exp (-2 * u ^ 2 / S) := by
          rw [← Real.exp_add]; congr 1; dsimp only [s]; field_simp [hSigma.ne']; ring
  have hneg_diff : ∀ π j x y,
      |(-Z (Function.update π j (π j * Equiv.swap x y))) - (-Z π)| ≤ b j := by
    intro π j x y
    have hEq : -Z (Function.update π j (π j * Equiv.swap x y)) - (-Z π) =
        -(Z (Function.update π j (π j * Equiv.swap x y)) - Z π) := by ring
    rw [hEq, abs_neg]
    exact hdiff π j x y
  have hEneg : finExpect (fun π => -Z π) = -finExpect Z := by
    unfold finExpect; simp [Finset.sum_neg_distrib]
  have hlower : finProb (fun π => u ≤ finExpect Z - Z π) ≤ Real.exp (-2 * u ^ 2 / S) := by
    have hEq : (fun π => u ≤ finExpect Z - Z π) =
        fun π => u ≤ (-Z π) - finExpect (fun π' => -Z π') := by
      ext π; rw [hEneg]; ring_nf
    rw [hEq]
    calc finProb (fun π => u ≤ (-Z π) - finExpect (fun π' => -Z π'))
        ≤ Real.exp (-s * u) *
            finExpect (fun π => Real.exp (s * ((-Z π) - finExpect (fun π' => -Z π')))) :=
          finProb_chernoff _ u s hs
      _ ≤ Real.exp (-s * u) * Real.exp (s ^ 2 * S / 8) :=
          mul_le_mul_of_nonneg_left (prod_perm_mgf_le M N b hb (fun π => -Z π) hneg_diff s)
            (Real.exp_pos _).le
      _ = Real.exp (-2 * u ^ 2 / S) := by
          rw [← Real.exp_add]; congr 1; dsimp only [s]; field_simp [hSigma.ne']; ring
  have hunion : finProb (fun π => u ≤ |Z π - finExpect Z|) ≤
      finProb (fun π => u ≤ Z π - finExpect Z) + finProb (fun π => u ≤ finExpect Z - Z π) := by
    unfold finProb
    rw [← mul_add]
    gcongr
    norm_cast
    calc (Finset.univ.filter (fun π => u ≤ |Z π - finExpect Z|)).card
        ≤ (Finset.univ.filter (fun π => u ≤ Z π - finExpect Z) ∪
           Finset.univ.filter (fun π => u ≤ finExpect Z - Z π)).card := by
          apply Finset.card_le_card
          intro π hπ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hπ ⊢
          rcases le_abs.mp hπ with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by linarith)
      _ ≤ _ := Finset.card_union_le _ _
  linarith

end HaloDisproof
