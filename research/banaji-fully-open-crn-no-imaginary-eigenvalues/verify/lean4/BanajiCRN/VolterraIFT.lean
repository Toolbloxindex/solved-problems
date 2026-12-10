import BanajiCRN.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.Compact

/-!
# Reusable Banach-Space Volterra Implicit Function Theorem

This module provides a self-contained, zero-custom-typeclass $C^1$ parameterized ODE flow theorem
(`volterra_implicit_flow`) on the Banach space `PathSpace T n := Set.Icc (0 : ℝ) T →ᵇ Vec n`:

* `volterraLinOp`: bounded linear Volterra integral operator `(K h)(t) = ∫₀ᵗ M(s)(h(s)) ds`.
* `oneSubVolterraCLE`: invertibility of `I - K` as a `ContinuousLinearEquiv` via exponential
  conjugation `W_β h(t) = e^{-β t} h(t)` and `isUnit_one_sub_of_norm_lt_one` (Neumann series).
* `volterra_implicit_flow`: given globally `C^1` vector field `g(s, (p, x))` and initial condition
  `x₀(p)` with an existing solution `u₀` at `p₀`, produces a local solution map `U : P → PathSpace T n`
  that satisfies the Volterra integral equation near `p₀`, is strictly differentiable (`HasStrictFDerivAt`)
  at every `p` near `p₀`, has continuous derivative `p ↦ L p` near `p₀`, and whose derivative
  `L p dp` satisfies the exact linearized integral equation.
-/

namespace BanajiCRN

open scoped Topology
open MeasureTheory Set Filter

/-- Banach space of continuous paths `[0, T] → ℝ^n` with the uniform norm. -/
abbrev PathSpace (T : ℝ) (n : ℕ) := BoundedContinuousFunction (Set.Icc (0 : ℝ) T) (Vec n)

/-- Construct an element of `PathSpace T n` from any continuous map `Set.Icc 0 T → Vec n`. -/
noncomputable def mkPath {T : ℝ} {n : ℕ} (f : Set.Icc (0 : ℝ) T → Vec n) (hf : Continuous f) :
    PathSpace T n :=
  BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩

@[simp]
theorem mkPath_apply {T : ℝ} {n : ℕ} (f : Set.Icc (0 : ℝ) T → Vec n) (hf : Continuous f)
    (t : Set.Icc (0 : ℝ) T) :
    mkPath f hf t = f t := rfl

/-- Evaluation of a path at a fixed point `t ∈ [0, T]` as a continuous linear map. -/
noncomputable def evalPathCLM {T : ℝ} {n : ℕ} (t : Set.Icc (0 : ℝ) T) :
    PathSpace T n →L[ℝ] Vec n :=
  LinearMap.mkContinuous
    { toFun := fun u => u t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by simpa using BoundedContinuousFunction.norm_coe_le_norm u t)

@[simp]
theorem evalPathCLM_apply {T : ℝ} {n : ℕ} (t : Set.Icc (0 : ℝ) T) (u : PathSpace T n) :
    evalPathCLM t u = u t := rfl

/-- Constant-path inclusion `Vec n →L[ℝ] PathSpace T n`. -/
noncomputable def constPathCLM (T : ℝ) (n : ℕ) : Vec n →L[ℝ] PathSpace T n :=
  LinearMap.mkContinuous
    { toFun := fun x => BoundedContinuousFunction.const (Set.Icc (0 : ℝ) T) x
      map_add' := fun _ _ => by ext t; rfl
      map_smul' := fun _ _ => by ext t; rfl }
    1 (fun x => by simpa using BoundedContinuousFunction.norm_const_le x)

@[simp]
theorem constPathCLM_apply {T : ℝ} {n : ℕ} (x : Vec n) (t : Set.Icc (0 : ℝ) T) :
    constPathCLM T n x t = x := rfl

/-- Every continuous function `f : ℝ → E` has a continuous primitive `t ↦ ∫ s in 0..t, f s`. -/
theorem continuous_primitive_of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) :
    Continuous fun t : ℝ => ∫ s in (0 : ℝ)..t, f s := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hint : IntervalIntegrable f volume 0 t := hf.intervalIntegrable 0 t
  have hmeas : StronglyMeasurableAtFilter f (nhds t) volume :=
    hf.stronglyMeasurable.stronglyMeasurableAtFilter
  exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hf.continuousAt).continuousAt

/-- Fundamental Theorem of Calculus for a continuous function `f : ℝ → E` at every `t : ℝ`. -/
theorem hasDerivAt_integral_of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-! ### Part 1: Linear Volterra Operator and Invertibility of `I - K` -/

/-- Bounded linear Volterra operator `(volterraLinOp hT M hM h)(t) = ∫₀ᵗ M(projIcc s)(h(projIcc s)) ds`. -/
noncomputable def volterraLinOp {T : ℝ} {n : ℕ} (hT : 0 ≤ T)
    (M : Set.Icc (0 : ℝ) T → (Vec n →L[ℝ] Vec n)) (hM : Continuous M) :
    PathSpace T n →L[ℝ] PathSpace T n := by
  have hbound_ex : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Set.Icc (0 : ℝ) T, ‖M s‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (s := Set.univ) (f := M) hM.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun s => le_trans (hC s (Set.mem_univ s)) (le_max_left _ _)⟩
  let C : ℝ := Classical.choose hbound_ex
  have hC0 : 0 ≤ C := (Classical.choose_spec hbound_ex).1
  have hCM : ∀ s : Set.Icc (0 : ℝ) T, ‖M s‖ ≤ C := (Classical.choose_spec hbound_ex).2
  have hcont_fn : ∀ h : PathSpace T n,
      Continuous (fun s : ℝ => M (Set.projIcc 0 T hT s) (h (Set.projIcc 0 T hT s))) := fun h =>
    (hM.comp continuous_projIcc).clm_apply (h.continuous.comp continuous_projIcc)
  refine LinearMap.mkContinuous
    { toFun := fun h => mkPath
        (fun t : Set.Icc (0 : ℝ) T =>
          ∫ s in (0 : ℝ)..(t : ℝ), M (Set.projIcc 0 T hT s) (h (Set.projIcc 0 T hT s)))
        ((continuous_primitive_of_continuous (hcont_fn h)).comp continuous_subtype_val)
      map_add' := fun h₁ h₂ => by
        apply BoundedContinuousFunction.ext
        intro t
        change (∫ s in (0 : ℝ)..(t : ℝ),
            M (Set.projIcc 0 T hT s) (h₁ (Set.projIcc 0 T hT s) + h₂ (Set.projIcc 0 T hT s))) =
          (∫ s in (0 : ℝ)..(t : ℝ), M (Set.projIcc 0 T hT s) (h₁ (Set.projIcc 0 T hT s))) +
          (∫ s in (0 : ℝ)..(t : ℝ), M (Set.projIcc 0 T hT s) (h₂ (Set.projIcc 0 T hT s)))
        simp_rw [map_add]
        exact intervalIntegral.integral_add (μ := volume)
          ((hcont_fn h₁).intervalIntegrable 0 t.1) ((hcont_fn h₂).intervalIntegrable 0 t.1)
      map_smul' := fun c h => by
        apply BoundedContinuousFunction.ext
        intro t
        change (∫ s in (0 : ℝ)..(t : ℝ),
            M (Set.projIcc 0 T hT s) (c • h (Set.projIcc 0 T hT s))) =
          c • (∫ s in (0 : ℝ)..(t : ℝ), M (Set.projIcc 0 T hT s) (h (Set.projIcc 0 T hT s)))
        simp_rw [map_smul]
        exact intervalIntegral.integral_smul (μ := volume) c _ }
    (C * T) ?_
  intro h
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
  have ht0 : (0 : ℝ) ≤ t.1 := t.2.1
  have htT : t.1 ≤ T := t.2.2
  calc ‖∫ s in (0 : ℝ)..t.1, M (Set.projIcc 0 T hT s) (h (Set.projIcc 0 T hT s))‖
      ≤ ∫ s in (0 : ℝ)..t.1, ‖M (Set.projIcc 0 T hT s) (h (Set.projIcc 0 T hT s))‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht0
    _ ≤ ∫ _ in (0 : ℝ)..t.1, C * ‖h‖ := by
        refine intervalIntegral.integral_mono_on ht0
          ((hcont_fn h).norm.intervalIntegrable 0 t.1) intervalIntegrable_const fun s _ => ?_
        calc ‖M (Set.projIcc 0 T hT s) (h (Set.projIcc 0 T hT s))‖
            ≤ ‖M (Set.projIcc 0 T hT s)‖ * ‖h (Set.projIcc 0 T hT s)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * ‖h‖ :=
              mul_le_mul (hCM _) (BoundedContinuousFunction.norm_coe_le_norm h _)
                (norm_nonneg _) hC0
    _ = (t.1 - 0) * (C * ‖h‖) := by simp; ring
    _ = t.1 * (C * ‖h‖) := by ring
    _ ≤ T * (C * ‖h‖) := mul_le_mul_of_nonneg_right htT (mul_nonneg hC0 (norm_nonneg h))
    _ = C * T * ‖h‖ := by ring

@[simp]
theorem volterraLinOp_apply {T : ℝ} {n : ℕ} (hT : 0 ≤ T)
    (M : Set.Icc (0 : ℝ) T → (Vec n →L[ℝ] Vec n)) (hM : Continuous M)
    (h : PathSpace T n) (t : Set.Icc (0 : ℝ) T) :
    volterraLinOp hT M hM h t =
      ∫ s in (0 : ℝ)..(t : ℝ), M (Set.projIcc 0 T hT s) (h (Set.projIcc 0 T hT s)) := rfl

/-- Exponential weighting operator `(expWeightCLM β h)(t) = exp(-β t) • h(t)`. -/
noncomputable def expWeightCLM {T : ℝ} {n : ℕ} (β : ℝ) : PathSpace T n →L[ℝ] PathSpace T n := by
  have hcont_exp : Continuous (fun t : Set.Icc (0 : ℝ) T => Real.exp (-β * (t : ℝ))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)
  have hbound_ex : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Set.Icc (0 : ℝ) T, |Real.exp (-β * (t : ℝ))| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (s := Set.univ) (f := fun t : Set.Icc (0 : ℝ) T => Real.exp (-β * (t : ℝ)))
      hcont_exp.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun t =>
      le_trans (by simpa [Real.norm_eq_abs] using hC t (Set.mem_univ t)) (le_max_left _ _)⟩
  let C : ℝ := Classical.choose hbound_ex
  have hC0 : 0 ≤ C := (Classical.choose_spec hbound_ex).1
  have hCb : ∀ t : Set.Icc (0 : ℝ) T, |Real.exp (-β * (t : ℝ))| ≤ C :=
    (Classical.choose_spec hbound_ex).2
  refine LinearMap.mkContinuous
    { toFun := fun h => mkPath
        (fun t : Set.Icc (0 : ℝ) T => Real.exp (-β * (t : ℝ)) • h t)
        (hcont_exp.smul h.continuous)
      map_add' := fun h₁ h₂ => by
        apply BoundedContinuousFunction.ext
        intro t
        exact smul_add (Real.exp (-β * (t : ℝ))) (h₁ t) (h₂ t)
      map_smul' := fun c h => by
        apply BoundedContinuousFunction.ext
        intro t
        exact smul_comm (Real.exp (-β * (t : ℝ))) c (h t) }
    C ?_
  intro h
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hC0 (norm_nonneg h))).2 fun t => ?_
  calc ‖Real.exp (-β * (t : ℝ)) • h t‖
      = |Real.exp (-β * (t : ℝ))| * ‖h t‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ C * ‖h‖ := mul_le_mul (hCb t) (BoundedContinuousFunction.norm_coe_le_norm h t)
        (norm_nonneg _) hC0

@[simp]
theorem expWeightCLM_apply {T : ℝ} {n : ℕ} (β : ℝ) (h : PathSpace T n) (t : Set.Icc (0 : ℝ) T) :
    expWeightCLM β h t = Real.exp (-β * (t : ℝ)) • h t := rfl

theorem expWeightCLM_mul_neg {T : ℝ} {n : ℕ} (β : ℝ) :
    (expWeightCLM (T := T) (n := n) β) * (expWeightCLM (-β)) = 1 := by
  ext h t i
  change Real.exp (-β * (t : ℝ)) * (Real.exp (-(-β) * (t : ℝ)) * h t i) = h t i
  rw [← mul_assoc, ← Real.exp_add]
  have h0 : -β * (t : ℝ) + -(-β) * (t : ℝ) = 0 := by ring
  rw [h0, Real.exp_zero, one_mul]

/-- Exponentially conjugated Volterra operator has operator norm `< 1` for large `β`, hence
`1 - volterraLinOp hT M hM` is a unit in the Banach algebra `PathSpace T n →L[ℝ] PathSpace T n`. -/
theorem isUnit_one_sub_volterraLinOp {T : ℝ} {n : ℕ} (hT : 0 ≤ T)
    (M : Set.Icc (0 : ℝ) T → (Vec n →L[ℝ] Vec n)) (hM : Continuous M) :
    IsUnit ((1 : PathSpace T n →L[ℝ] PathSpace T n) - volterraLinOp hT M hM) := by
  obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    (s := Set.univ) (f := M) hM.continuousOn
  set C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hCM : ∀ s : Set.Icc (0 : ℝ) T, ‖M s‖ ≤ C := fun s =>
    le_trans (hC₀ s (Set.mem_univ s)) (le_max_left _ _)
  set β : ℝ := 2 * C + 1
  have hβ_pos : 0 < β := by linarith
  set W : PathSpace T n →L[ℝ] PathSpace T n := expWeightCLM β
  set Winv : PathSpace T n →L[ℝ] PathSpace T n := expWeightCLM (-β)
  have hWW : W * Winv = 1 := expWeightCLM_mul_neg β
  have hWinvW : Winv * W = 1 := by
    have h := expWeightCLM_mul_neg (T := T) (n := n) (-β)
    rw [neg_neg] at h
    exact h
  set K : PathSpace T n →L[ℝ] PathSpace T n := volterraLinOp hT M hM
  set Kβ : PathSpace T n →L[ℝ] PathSpace T n := W * K * Winv
  have hKβ_norm : ‖Kβ‖ < 1 := by
    have hle : ‖Kβ‖ ≤ C / β := by
      refine ContinuousLinearMap.opNorm_le_bound Kβ (div_nonneg hC0 hβ_pos.le) fun h => ?_
      refine (BoundedContinuousFunction.norm_le
        (mul_nonneg (div_nonneg hC0 hβ_pos.le) (norm_nonneg h))).2 fun t => ?_
      have ht0 : (0 : ℝ) ≤ t.1 := t.2.1
      have hval : Kβ h t = Real.exp (-β * t.1) •
          ∫ s in (0 : ℝ)..t.1,
            Real.exp (β * s) • M (Set.projIcc 0 T hT s) (h (Set.projIcc 0 T hT s)) := by
        change W (K (Winv h)) t = _
        simp only [W, K, Winv, expWeightCLM_apply, volterraLinOp_apply, neg_neg]
        congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        have hs' : s ∈ Set.Icc (0 : ℝ) T := by
          rw [Set.uIcc_of_le ht0] at hs
          exact ⟨hs.1, le_trans hs.2 t.2.2⟩
        have hproj : (Set.projIcc 0 T hT s : ℝ) = s :=
          congrArg Subtype.val (Set.projIcc_of_mem hT hs')
        rw [hproj, map_smul]
      rw [hval, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hcont_int : Continuous (fun s : ℝ =>
          Real.exp (β * s) • M (Set.projIcc 0 T hT s) (h (Set.projIcc 0 T hT s))) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
          ((hM.comp continuous_projIcc).clm_apply (h.continuous.comp continuous_projIcc))
      have hint_exp : IntervalIntegrable (fun s : ℝ => Real.exp (β * s) * (C * ‖h‖)) volume 0 t.1 :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).intervalIntegrable 0 t.1
      have hmono :
          ‖∫ s in (0 : ℝ)..t.1,
              Real.exp (β * s) • M (Set.projIcc 0 T hT s) (h (Set.projIcc 0 T hT s))‖ ≤
          ∫ s in (0 : ℝ)..t.1, Real.exp (β * s) * (C * ‖h‖) := by
        calc ‖∫ s in (0 : ℝ)..t.1,
                Real.exp (β * s) • M (Set.projIcc 0 T hT s) (h (Set.projIcc 0 T hT s))‖
            ≤ ∫ s in (0 : ℝ)..t.1,
                ‖Real.exp (β * s) • M (Set.projIcc 0 T hT s) (h (Set.projIcc 0 T hT s))‖ :=
              intervalIntegral.norm_integral_le_integral_norm ht0
          _ ≤ ∫ s in (0 : ℝ)..t.1, Real.exp (β * s) * (C * ‖h‖) := by
              refine intervalIntegral.integral_mono_on ht0
                (hcont_int.norm.intervalIntegrable 0 t.1) hint_exp fun s _ => ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              calc ‖M (Set.projIcc 0 T hT s) (h (Set.projIcc 0 T hT s))‖
                  ≤ ‖M (Set.projIcc 0 T hT s)‖ * ‖h (Set.projIcc 0 T hT s)‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ C * ‖h‖ :=
                    mul_le_mul (hCM _) (BoundedContinuousFunction.norm_coe_le_norm h _)
                      (norm_nonneg _) hC0
      have hexp_int : (∫ s in (0 : ℝ)..t.1, Real.exp (β * s)) = (Real.exp (β * t.1) - 1) / β := by
        have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t.1,
            HasDerivAt (fun x => Real.exp (β * x) / β) (Real.exp (β * s)) s := fun s _ => by
          have h0 : HasDerivAt (fun x : ℝ => β * x) β s := by
            simpa using (hasDerivAt_id s).const_mul β
          have h1 : HasDerivAt (fun x => Real.exp (β * x)) (Real.exp (β * s) * β) s :=
            h0.exp
          have h2 : HasDerivAt (fun x => Real.exp (β * x) / β) (Real.exp (β * s) * β / β) s :=
            h1.div_const β
          rwa [mul_div_cancel_right₀ _ hβ_pos.ne'] at h2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t.1)]
        simp [sub_div]
      have hmul : Real.exp (-β * t.1) * Real.exp (β * t.1) = 1 := by
        rw [← Real.exp_add]
        have h0 : -β * t.1 + β * t.1 = 0 := by ring
        rw [h0, Real.exp_zero]
      calc Real.exp (-β * t.1) *
              ‖∫ s in (0 : ℝ)..t.1,
                Real.exp (β * s) • M (Set.projIcc 0 T hT s) (h (Set.projIcc 0 T hT s))‖
          ≤ Real.exp (-β * t.1) * ∫ s in (0 : ℝ)..t.1, Real.exp (β * s) * (C * ‖h‖) :=
            mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
        _ = Real.exp (-β * t.1) * ((∫ s in (0 : ℝ)..t.1, Real.exp (β * s)) * (C * ‖h‖)) := by
            rw [intervalIntegral.integral_mul_const]
        _ = Real.exp (-β * t.1) * ((Real.exp (β * t.1) - 1) / β * (C * ‖h‖)) := by rw [hexp_int]
        _ = (Real.exp (-β * t.1) * Real.exp (β * t.1) - Real.exp (-β * t.1)) * (C / β * ‖h‖) := by
            ring
        _ = (1 - Real.exp (-β * t.1)) * (C / β * ‖h‖) := by rw [hmul]
        _ ≤ 1 * (C / β * ‖h‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith [Real.exp_pos (-β * t.1)]
        _ = C / β * ‖h‖ := one_mul _
    have hlt : C / β < 1 := by
      rw [div_lt_one hβ_pos]
      linarith
    exact lt_of_le_of_lt hle hlt
  have hu : IsUnit (1 - Kβ) :=
    isUnit_one_sub_of_norm_lt_one (R := PathSpace T n →L[ℝ] PathSpace T n) hKβ_norm
  have hW_unit : IsUnit W := ⟨⟨W, Winv, hWW, hWinvW⟩, rfl⟩
  have hWinv_unit : IsUnit Winv := ⟨⟨Winv, W, hWinvW, hWW⟩, rfl⟩
  have hconj : 1 - K = Winv * (1 - Kβ) * W := by
    apply ContinuousLinearMap.ext
    intro h
    have h2 : Winv (W h) = h := ContinuousLinearMap.ext_iff.mp hWinvW h
    have h3 : Winv (W (K h)) = K h := ContinuousLinearMap.ext_iff.mp hWinvW (K h)
    change h - K h = Winv ((1 - Kβ) (W h))
    rw [sub_apply, one_apply_eq_self]
    change h - K h = Winv (W h - W (K (Winv (W h))))
    rw [h2, map_sub, h2, h3]
  rw [hconj]
  exact (hWinv_unit.mul hu).mul hW_unit

/-- `1 - volterraLinOp hT M hM` packaged as a `ContinuousLinearEquiv`. -/
noncomputable def oneSubVolterraCLE {T : ℝ} {n : ℕ} (hT : 0 ≤ T)
    (M : Set.Icc (0 : ℝ) T → (Vec n →L[ℝ] Vec n)) (hM : Continuous M) :
    PathSpace T n ≃L[ℝ] PathSpace T n := by
  let u := (isUnit_one_sub_volterraLinOp hT M hM).unit
  exact
    { toLinearEquiv :=
        { toFun := (u : PathSpace T n →L[ℝ] PathSpace T n)
          invFun := (u⁻¹ : (PathSpace T n →L[ℝ] PathSpace T n)ˣ).val
          map_add' := map_add _
          map_smul' := map_smul _
          left_inv := fun h => ContinuousLinearMap.ext_iff.mp u.inv_mul h
          right_inv := fun h => ContinuousLinearMap.ext_iff.mp u.mul_inv h }
      continuous_toFun := u.val.continuous
      continuous_invFun := u.inv.continuous }

theorem oneSubVolterraCLE_coe {T : ℝ} {n : ℕ} (hT : 0 ≤ T)
    (M : Set.Icc (0 : ℝ) T → (Vec n →L[ℝ] Vec n)) (hM : Continuous M) :
    ((oneSubVolterraCLE hT M hM : PathSpace T n ≃L[ℝ] PathSpace T n) :
      PathSpace T n →L[ℝ] PathSpace T n) =
      (1 : PathSpace T n →L[ℝ] PathSpace T n) - volterraLinOp hT M hM := by
  rfl

/-- Uniqueness for linear Volterra integral equations: if `h(t) = ∫₀ᵗ M(s)(h(s)) ds`, then `h = 0`. -/
theorem volterra_linear_unique {T : ℝ} {n : ℕ} (hT : 0 ≤ T)
    (M : Set.Icc (0 : ℝ) T → (Vec n →L[ℝ] Vec n)) (hM : Continuous M)
    (h : PathSpace T n) (hh : h = volterraLinOp hT M hM h) :
    h = 0 := by
  have h0 : (oneSubVolterraCLE hT M hM) h = 0 := by
    change ((1 : PathSpace T n →L[ℝ] PathSpace T n) - volterraLinOp hT M hM) h = 0
    rw [sub_apply, one_apply_eq_self, ← hh, sub_self]
  exact (oneSubVolterraCLE hT M hM).injective (h0.trans (map_zero _).symm)

/-! ### Part 2: Nonlinear Nemytskii-Volterra Operator `N(p, u)` -/

section NonlinearVolterra

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable {T : ℝ} {n : ℕ}

/-- Nonlinear Volterra operator `N(p, u)(t) = ∫₀ᵗ g(s, (p, u(projIcc s))) ds`. -/
noncomputable def volterraOp (hT : 0 ≤ T) (g : ℝ → P × Vec n → Vec n)
    (hg_cont : Continuous (Function.uncurry g)) (pu : P × PathSpace T n) : PathSpace T n :=
  mkPath
    (fun t : Set.Icc (0 : ℝ) T =>
      ∫ s in (0 : ℝ)..(t : ℝ), g s (pu.1, pu.2 (Set.projIcc 0 T hT s)))
    ((continuous_primitive_of_continuous
      (hg_cont.comp (continuous_id.prodMk
        (continuous_const.prodMk (pu.2.continuous.comp continuous_projIcc))))).comp
      continuous_subtype_val)

omit [NormedSpace ℝ P] [CompleteSpace P] in
@[simp]
theorem volterraOp_apply (hT : 0 ≤ T) (g : ℝ → P × Vec n → Vec n)
    (hg_cont : Continuous (Function.uncurry g)) (pu : P × PathSpace T n)
    (t : Set.Icc (0 : ℝ) T) :
    volterraOp hT g hg_cont pu t =
      ∫ s in (0 : ℝ)..(t : ℝ), g s (pu.1, pu.2 (Set.projIcc 0 T hT s)) := rfl

/-- Candidate Fréchet derivative of `volterraOp` at `(p₁, u₁)`. -/
noncomputable def volterraOpDeriv (hT : 0 ≤ T)
    (dg : ℝ → P × Vec n → (P × Vec n →L[ℝ] Vec n))
    (hdg_cont : Continuous (Function.uncurry dg))
    (pu₁ : P × PathSpace T n) :
    (P × PathSpace T n) →L[ℝ] PathSpace T n := by
  have hcomp_cont : Continuous (fun s : Set.Icc (0 : ℝ) T => dg s.1 (pu₁.1, pu₁.2 s)) :=
    hdg_cont.comp (continuous_subtype_val.prodMk (continuous_const.prodMk pu₁.2.continuous))
  have hbound_ex : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Set.Icc (0 : ℝ) T, ‖dg s.1 (pu₁.1, pu₁.2 s)‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (s := Set.univ) hcomp_cont.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun s => le_trans (hC s (Set.mem_univ s)) (le_max_left _ _)⟩
  let C : ℝ := Classical.choose hbound_ex
  have hC0 : 0 ≤ C := (Classical.choose_spec hbound_ex).1
  have hCM : ∀ s : Set.Icc (0 : ℝ) T, ‖dg s.1 (pu₁.1, pu₁.2 s)‖ ≤ C :=
    (Classical.choose_spec hbound_ex).2
  have hfn_cont : ∀ h : P × PathSpace T n,
      Continuous (fun s : ℝ =>
        dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
          (h.1, h.2 (Set.projIcc 0 T hT s))) := fun h =>
    (hcomp_cont.comp continuous_projIcc).clm_apply
      (continuous_const.prodMk (h.2.continuous.comp continuous_projIcc))
  refine LinearMap.mkContinuous
    { toFun := fun h => mkPath
        (fun t : Set.Icc (0 : ℝ) T =>
          ∫ s in (0 : ℝ)..(t : ℝ),
            dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
              (h.1, h.2 (Set.projIcc 0 T hT s)))
        ((continuous_primitive_of_continuous (hfn_cont h)).comp continuous_subtype_val)
      map_add' := fun h₁ h₂ => by
        apply BoundedContinuousFunction.ext
        intro t
        have hpt : ∀ s,
            dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
              ((h₁ + h₂).1, (h₁ + h₂).2 (Set.projIcc 0 T hT s)) =
            dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
              (h₁.1, h₁.2 (Set.projIcc 0 T hT s)) +
            dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
              (h₂.1, h₂.2 (Set.projIcc 0 T hT s)) := fun s =>
          map_add (dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s)))
            (h₁.1, h₁.2 (Set.projIcc 0 T hT s)) (h₂.1, h₂.2 (Set.projIcc 0 T hT s))
        change (∫ s in (0 : ℝ)..(t : ℝ),
            dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
              ((h₁ + h₂).1, (h₁ + h₂).2 (Set.projIcc 0 T hT s))) =
          (∫ s in (0 : ℝ)..(t : ℝ),
            dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
              (h₁.1, h₁.2 (Set.projIcc 0 T hT s))) +
          (∫ s in (0 : ℝ)..(t : ℝ),
            dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
              (h₂.1, h₂.2 (Set.projIcc 0 T hT s)))
        simp_rw [hpt]
        exact intervalIntegral.integral_add (μ := volume)
          ((hfn_cont h₁).intervalIntegrable 0 t.1) ((hfn_cont h₂).intervalIntegrable 0 t.1)
      map_smul' := fun c h => by
        apply BoundedContinuousFunction.ext
        intro t
        have hpt : ∀ s,
            dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
              ((c • h).1, (c • h).2 (Set.projIcc 0 T hT s)) =
            c • dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
              (h.1, h.2 (Set.projIcc 0 T hT s)) := fun s =>
          map_smul (dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s)))
            c (h.1, h.2 (Set.projIcc 0 T hT s))
        change (∫ s in (0 : ℝ)..(t : ℝ),
            dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
              ((c • h).1, (c • h).2 (Set.projIcc 0 T hT s))) =
          c • (∫ s in (0 : ℝ)..(t : ℝ),
            dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
              (h.1, h.2 (Set.projIcc 0 T hT s)))
        simp_rw [hpt]
        exact intervalIntegral.integral_smul (μ := volume) c _ }
    (C * T) ?_
  intro h
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
  have ht0 : (0 : ℝ) ≤ t.1 := t.2.1
  calc ‖∫ s in (0 : ℝ)..t.1,
          dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
            (h.1, h.2 (Set.projIcc 0 T hT s))‖
      ≤ ∫ s in (0 : ℝ)..t.1,
          ‖dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
            (h.1, h.2 (Set.projIcc 0 T hT s))‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht0
    _ ≤ ∫ _ in (0 : ℝ)..t.1, C * ‖h‖ := by
        refine intervalIntegral.integral_mono_on ht0
          ((hfn_cont h).norm.intervalIntegrable 0 t.1) intervalIntegrable_const fun s _ => ?_
        calc ‖dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
                (h.1, h.2 (Set.projIcc 0 T hT s))‖
            ≤ ‖dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))‖ *
                ‖(h.1, h.2 (Set.projIcc 0 T hT s))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * ‖h‖ := by
              refine mul_le_mul (hCM _) ?_ (norm_nonneg _) hC0
              rw [Prod.norm_def, Prod.norm_def]
              exact max_le_max le_rfl (BoundedContinuousFunction.norm_coe_le_norm h.2 _)
    _ = (t.1 - 0) * (C * ‖h‖) := by simp; ring
    _ = t.1 * (C * ‖h‖) := by ring
    _ ≤ T * (C * ‖h‖) := mul_le_mul_of_nonneg_right t.2.2 (mul_nonneg hC0 (norm_nonneg h))
    _ = C * T * ‖h‖ := by ring

omit [CompleteSpace P] in
theorem volterraOpDeriv_apply (hT : 0 ≤ T)
    (dg : ℝ → P × Vec n → (P × Vec n →L[ℝ] Vec n))
    (hdg_cont : Continuous (Function.uncurry dg))
    (pu₁ h : P × PathSpace T n) (t : Set.Icc (0 : ℝ) T) :
    volterraOpDeriv hT dg hdg_cont pu₁ h t =
      ∫ s in (0 : ℝ)..(t : ℝ), dg s (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
        (h.1, h.2 (Set.projIcc 0 T hT s)) := by
  change ∫ s in (0 : ℝ)..(t : ℝ),
      dg (Set.projIcc 0 T hT s).1 (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
        (h.1, h.2 (Set.projIcc 0 T hT s)) = _
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le t.2.1] at hs
  have hs' : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 t.2.2⟩
  rw [congrArg Subtype.val (Set.projIcc_of_mem hT hs')]

omit [CompleteSpace P] in
/-- Uniform continuity tube lemma for `dg` along any path `pu₁` on compact `[0, T]`. -/
private theorem exists_ball_dg_close
    (dg : ℝ → P × Vec n → (P × Vec n →L[ℝ] Vec n))
    (hdg_cont : Continuous (Function.uncurry dg))
    (pu₁ : P × PathSpace T n) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (s : Set.Icc (0 : ℝ) T) (z : P × Vec n),
        ‖z - (pu₁.1, pu₁.2 s)‖ < r → ‖dg s.1 z - dg s.1 (pu₁.1, pu₁.2 s)‖ < ε := by
  let d : Set.Icc (0 : ℝ) T × (P × Vec n) → ℝ :=
    fun q => ‖dg q.1.1 (pu₁.1 + q.2.1, pu₁.2 q.1 + q.2.2) - dg q.1.1 (pu₁.1, pu₁.2 q.1)‖
  have hd : Continuous d := by
    have h1 : Continuous (fun q : Set.Icc (0 : ℝ) T × (P × Vec n) =>
        dg q.1.1 (pu₁.1 + q.2.1, pu₁.2 q.1 + q.2.2)) :=
      hdg_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_const.add (continuous_fst.comp continuous_snd)).prodMk
          ((pu₁.2.continuous.comp continuous_fst).add (continuous_snd.comp continuous_snd))))
    have h2 : Continuous (fun q : Set.Icc (0 : ℝ) T × (P × Vec n) =>
        dg q.1.1 (pu₁.1, pu₁.2 q.1)) :=
      hdg_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.prodMk (pu₁.2.continuous.comp continuous_fst)))
    exact (h1.sub h2).norm
  have hopen : IsOpen {q | d q < ε} := isOpen_lt hd continuous_const
  have hsub : (Set.univ : Set (Set.Icc (0 : ℝ) T)) ×ˢ ({(0 : P × Vec n)} : Set (P × Vec n)) ⊆
      {q | d q < ε} := by
    rintro ⟨s, δ⟩ ⟨_, hδ⟩
    have hδ0 : δ = 0 := Set.mem_singleton_iff.mp hδ
    subst hδ0
    simpa [d] using hε
  obtain ⟨U, V, _, hVo, hU, h0V, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hVo 0 (h0V rfl)
  refine ⟨r, hr_pos, fun s z hz => ?_⟩
  set δ : P × Vec n := z - (pu₁.1, pu₁.2 s)
  have hδV : δ ∈ V := hr_ball (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have hmem : (s, δ) ∈ U ×ˢ V := ⟨hU (Set.mem_univ s), hδV⟩
  have hlt : d (s, δ) < ε := hUV hmem
  have hadd : (pu₁.1 + δ.1, pu₁.2 s + δ.2) = z := by
    ext <;> simp [δ]
  simpa [d, hadd] using hlt

omit [CompleteSpace P] in
/-- `volterraOp` is strictly differentiable (`HasStrictFDerivAt`) at every `(p₁, u₁)`. -/
theorem hasStrictFDerivAt_volterraOp (hT : 0 ≤ T)
    (g : ℝ → P × Vec n → Vec n) (dg : ℝ → P × Vec n → (P × Vec n →L[ℝ] Vec n))
    (hg_cont : Continuous (Function.uncurry g))
    (hdg_cont : Continuous (Function.uncurry dg))
    (hg_deriv : ∀ s z, HasFDerivAt (g s) (dg s z) z)
    (pu₁ : P × PathSpace T n) :
    HasStrictFDerivAt (volterraOp hT g hg_cont) (volterraOpDeriv hT dg hdg_cont pu₁) pu₁ := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set ε : ℝ := c / (T + 1)
  have hε : 0 < ε := div_pos hc (by linarith)
  obtain ⟨r, hr_pos, hr_close⟩ := exists_ball_dg_close dg hdg_cont pu₁ hε
  have hnhds : Metric.ball pu₁ r ×ˢ Metric.ball pu₁ r ∈ nhds (pu₁, pu₁) :=
    prod_mem_nhds (Metric.ball_mem_nhds pu₁ hr_pos) (Metric.ball_mem_nhds pu₁ hr_pos)
  filter_upwards [hnhds] with ⟨a, b⟩ ⟨ha, hb⟩
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hc.le (norm_nonneg _))).2 fun t => ?_
  have ht0 : (0 : ℝ) ≤ t.1 := t.2.1
  have hca : Continuous (fun s : ℝ => g s (a.1, a.2 (Set.projIcc 0 T hT s))) :=
    hg_cont.comp (continuous_id.prodMk
      (continuous_const.prodMk (a.2.continuous.comp continuous_projIcc)))
  have hcb : Continuous (fun s : ℝ => g s (b.1, b.2 (Set.projIcc 0 T hT s))) :=
    hg_cont.comp (continuous_id.prodMk
      (continuous_const.prodMk (b.2.continuous.comp continuous_projIcc)))
  have hcd : Continuous (fun s : ℝ =>
      dg s (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
        ((a - b).1, (a - b).2 (Set.projIcc 0 T hT s))) :=
    (hdg_cont.comp (continuous_id.prodMk
      (continuous_const.prodMk (pu₁.2.continuous.comp continuous_projIcc)))).clm_apply
      (continuous_const.prodMk ((a - b).2.continuous.comp continuous_projIcc))
  have hval : (volterraOp hT g hg_cont a - volterraOp hT g hg_cont b -
      volterraOpDeriv hT dg hdg_cont pu₁ (a - b)) t =
      ∫ s in (0 : ℝ)..t.1,
        (g s (a.1, a.2 (Set.projIcc 0 T hT s)) - g s (b.1, b.2 (Set.projIcc 0 T hT s)) -
          dg s (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
            ((a - b).1, (a - b).2 (Set.projIcc 0 T hT s))) := by
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, volterraOp_apply,
      volterraOpDeriv_apply]
    have h1 := (intervalIntegral.integral_sub (μ := volume)
      (hca.intervalIntegrable 0 t.1) (hcb.intervalIntegrable 0 t.1)).symm
    have h2 := (intervalIntegral.integral_sub (μ := volume)
      ((hca.sub hcb).intervalIntegrable 0 t.1) (hcd.intervalIntegrable 0 t.1)).symm
    exact (congrArg (· - _) h1).trans h2
  rw [hval]
  calc ‖∫ s in (0 : ℝ)..t.1,
          (g s (a.1, a.2 (Set.projIcc 0 T hT s)) - g s (b.1, b.2 (Set.projIcc 0 T hT s)) -
            dg s (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
              ((a - b).1, (a - b).2 (Set.projIcc 0 T hT s)))‖
      ≤ ∫ s in (0 : ℝ)..t.1,
          ‖g s (a.1, a.2 (Set.projIcc 0 T hT s)) - g s (b.1, b.2 (Set.projIcc 0 T hT s)) -
            dg s (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s))
              ((a - b).1, (a - b).2 (Set.projIcc 0 T hT s))‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht0
    _ ≤ ∫ _ in (0 : ℝ)..t.1, ε * ‖a - b‖ := by
        refine intervalIntegral.integral_mono_on ht0
          (((hca.sub hcb).sub hcd).norm.intervalIntegrable 0 t.1) intervalIntegrable_const
          fun s hs => ?_
        have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 t.2.2⟩
        let sI : Set.Icc (0 : ℝ) T := ⟨s, hsIcc⟩
        have hproj : Set.projIcc 0 T hT s = sI := Set.projIcc_of_mem hT hsIcc
        rw [hproj]
        have ha_s : (a.1, a.2 sI) ∈ Metric.ball (pu₁.1, pu₁.2 sI) r := by
          rw [Metric.mem_ball, dist_eq_norm] at ha ⊢
          rw [Prod.norm_def] at ha ⊢
          exact lt_of_le_of_lt
            (max_le_max le_rfl (BoundedContinuousFunction.norm_coe_le_norm (a.2 - pu₁.2) sI)) ha
        have hb_s : (b.1, b.2 sI) ∈ Metric.ball (pu₁.1, pu₁.2 sI) r := by
          rw [Metric.mem_ball, dist_eq_norm] at hb ⊢
          rw [Prod.norm_def] at hb ⊢
          exact lt_of_le_of_lt
            (max_le_max le_rfl (BoundedContinuousFunction.norm_coe_le_norm (b.2 - pu₁.2) sI)) hb
        have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
          (f := g s) (f' := dg s) (φ := dg s (pu₁.1, pu₁.2 sI))
          (s := Metric.ball (pu₁.1, pu₁.2 sI) r) (C := ε)
          (fun z _ => (hg_deriv s z).hasFDerivWithinAt)
          (fun z hz => le_of_lt (hr_close sI z (by simpa [Metric.mem_ball, dist_eq_norm] using hz)))
          (convex_ball _ _) hb_s ha_s
        have hdiff_eq : (a.1, a.2 sI) - (b.1, b.2 sI) = ((a - b).1, (a - b).2 sI) := rfl
        rw [hdiff_eq] at hmvt
        refine le_trans hmvt (mul_le_mul_of_nonneg_left ?_ hε.le)
        rw [Prod.norm_def, Prod.norm_def]
        exact max_le_max le_rfl (BoundedContinuousFunction.norm_coe_le_norm (a - b).2 sI)
    _ = t.1 * (ε * ‖a - b‖) := by simp; ring
    _ ≤ c * ‖a - b‖ := by
        have h1 : t.1 * ε ≤ c := by
          simp only [ε]
          rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < T + 1)]
          nlinarith [t.2.2, hc]
        have h2 : t.1 * (ε * ‖a - b‖) = (t.1 * ε) * ‖a - b‖ := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

omit [CompleteSpace P] in
/-- Continuity of the Fréchet derivative `(p, u) ↦ volterraOpDeriv (p, u)`. -/
theorem continuous_volterraOpDeriv (hT : 0 ≤ T)
    (dg : ℝ → P × Vec n → (P × Vec n →L[ℝ] Vec n))
    (hdg_cont : Continuous (Function.uncurry dg)) :
    Continuous (volterraOpDeriv hT dg hdg_cont) := by
  refine continuous_iff_continuousAt.mpr fun pu₁ => ?_
  change Tendsto (volterraOpDeriv hT dg hdg_cont) (nhds pu₁) (nhds (volterraOpDeriv hT dg hdg_cont pu₁))
  refine (Metric.tendsto_nhds (α := (P × PathSpace T n) →L[ℝ] PathSpace T n)).mpr fun ε hε => ?_
  set ε' : ℝ := ε / (T + 1)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  obtain ⟨r, hr_pos, hr_close⟩ := exists_ball_dg_close dg hdg_cont pu₁ hε'
  have hmem : Metric.ball pu₁.1 r ×ˢ Metric.ball pu₁.2 r ∈ nhds pu₁ :=
    prod_mem_nhds (Metric.ball_mem_nhds pu₁.1 hr_pos) (Metric.ball_mem_nhds pu₁.2 hr_pos)
  filter_upwards [hmem] with pu₂ ⟨hp₂, hu₂⟩
  rw [dist_eq_norm (E := (P × PathSpace T n) →L[ℝ] PathSpace T n)]
  have hdist : ‖pu₂ - pu₁‖ < r := by
    rw [Prod.norm_def]
    exact max_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hp₂)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hu₂)
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (M := T * ε') (by positivity) fun h => ?_) ?_
  · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    have ht0 : (0 : ℝ) ≤ t.1 := t.2.1
    change ‖volterraOpDeriv hT dg hdg_cont pu₂ h t - volterraOpDeriv hT dg hdg_cont pu₁ h t‖ ≤ _
    rw [volterraOpDeriv_apply, volterraOpDeriv_apply]
    have hc₂ : Continuous (fun s : ℝ =>
        dg s (pu₂.1, pu₂.2 (Set.projIcc 0 T hT s)) (h.1, h.2 (Set.projIcc 0 T hT s))) :=
      (hdg_cont.comp (continuous_id.prodMk
        (continuous_const.prodMk (pu₂.2.continuous.comp continuous_projIcc)))).clm_apply
        (continuous_const.prodMk (h.2.continuous.comp continuous_projIcc))
    have hc₁ : Continuous (fun s : ℝ =>
        dg s (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s)) (h.1, h.2 (Set.projIcc 0 T hT s))) :=
      (hdg_cont.comp (continuous_id.prodMk
        (continuous_const.prodMk (pu₁.2.continuous.comp continuous_projIcc)))).clm_apply
        (continuous_const.prodMk (h.2.continuous.comp continuous_projIcc))
    rw [← intervalIntegral.integral_sub (μ := volume)
      (hc₂.intervalIntegrable 0 t.1) (hc₁.intervalIntegrable 0 t.1)]
    calc ‖∫ s in (0 : ℝ)..t.1,
            (dg s (pu₂.1, pu₂.2 (Set.projIcc 0 T hT s)) (h.1, h.2 (Set.projIcc 0 T hT s)) -
              dg s (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s)) (h.1, h.2 (Set.projIcc 0 T hT s)))‖
        ≤ ∫ s in (0 : ℝ)..t.1,
            ‖dg s (pu₂.1, pu₂.2 (Set.projIcc 0 T hT s)) (h.1, h.2 (Set.projIcc 0 T hT s)) -
              dg s (pu₁.1, pu₁.2 (Set.projIcc 0 T hT s)) (h.1, h.2 (Set.projIcc 0 T hT s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht0
      _ ≤ ∫ _ in (0 : ℝ)..t.1, ε' * ‖h‖ := by
          refine intervalIntegral.integral_mono_on ht0
            ((hc₂.sub hc₁).norm.intervalIntegrable 0 t.1) intervalIntegrable_const fun s hs => ?_
          have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 t.2.2⟩
          let sI : Set.Icc (0 : ℝ) T := ⟨s, hsIcc⟩
          have hproj : Set.projIcc 0 T hT s = sI := Set.projIcc_of_mem hT hsIcc
          rw [hproj]
          have hsub_clm : dg s (pu₂.1, pu₂.2 sI) (h.1, h.2 sI) -
              dg s (pu₁.1, pu₁.2 sI) (h.1, h.2 sI) =
              (dg s (pu₂.1, pu₂.2 sI) - dg s (pu₁.1, pu₁.2 sI)) (h.1, h.2 sI) := rfl
          rw [hsub_clm]
          have hz : ‖(pu₂.1, pu₂.2 sI) - (pu₁.1, pu₁.2 sI)‖ < r := by
            rw [Prod.norm_def] at hdist ⊢
            exact lt_of_le_of_lt
              (max_le_max le_rfl (BoundedContinuousFunction.norm_coe_le_norm (pu₂.2 - pu₁.2) sI))
              hdist
          calc ‖(dg s (pu₂.1, pu₂.2 sI) - dg s (pu₁.1, pu₁.2 sI)) (h.1, h.2 sI)‖
              ≤ ‖dg s (pu₂.1, pu₂.2 sI) - dg s (pu₁.1, pu₁.2 sI)‖ * ‖(h.1, h.2 sI)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ ε' * ‖h‖ := by
                refine mul_le_mul (le_of_lt (hr_close sI _ hz)) ?_ (norm_nonneg _) hε'.le
                rw [Prod.norm_def, Prod.norm_def]
                exact max_le_max le_rfl (BoundedContinuousFunction.norm_coe_le_norm h.2 sI)
      _ = t.1 * (ε' * ‖h‖) := by simp; ring
      _ ≤ T * ε' * ‖h‖ := by
          have h1 : t.1 * (ε' * ‖h‖) ≤ T * (ε' * ‖h‖) :=
            mul_le_mul_of_nonneg_right t.2.2 (mul_nonneg hε'.le (norm_nonneg h))
          linarith
  · simp only [ε']
    rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < T + 1)]
    nlinarith

/-! ### Part 3: Main Reusable Theorem `volterra_implicit_flow` -/

/-- Block lower-triangular `ContinuousLinearEquiv` on `P × E` given by
`(dp, du) ↦ (dp, B dp + A du)` where `A : E ≃L[ℝ] E`. -/
noncomputable def blockLowerCLE {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : P →L[ℝ] E) (A : E ≃L[ℝ] E) : (P × E) ≃L[ℝ] (P × E) where
  toLinearEquiv :=
    { toFun := fun q => (q.1, B q.1 + A q.2)
      invFun := fun q => (q.1, A.symm (q.2 - B q.1))
      map_add' := fun x y => by ext <;> simp [map_add, add_add_add_comm]
      map_smul' := fun c x => by ext <;> simp [map_smul, smul_add]
      left_inv := fun ⟨p, u⟩ => by simp
      right_inv := fun ⟨p, v⟩ => by simp }
  continuous_toFun := continuous_fst.prodMk ((B.continuous.comp continuous_fst).add
    (A.continuous.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk (A.symm.continuous.comp
    (continuous_snd.sub (B.continuous.comp continuous_fst)))

/-- Continuity of the operator inverse `x ↦ (A x).symm` for any continuous family of
`ContinuousLinearEquiv`s on a Banach space `E`, proved via the resolvent identity. -/
theorem continuous_cle_symm {X E : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : X → (E ≃L[ℝ] E)) (hA : Continuous fun x => (A x : E →L[ℝ] E)) :
    Continuous fun x => ((A x).symm : E →L[ℝ] E) := by
  refine continuous_iff_continuousAt.mpr fun x₁ => ?_
  change Tendsto (fun x : X => ((A x).symm : E →L[ℝ] E))
    (nhds x₁) (nhds ((A x₁).symm : E →L[ℝ] E))
  refine (Metric.tendsto_nhds (α := E →L[ℝ] E)).mpr fun ε hε => ?_
  set A₁ : E →L[ℝ] E := (A x₁ : E →L[ℝ] E)
  set I₁ : E →L[ℝ] E := ((A x₁).symm : E →L[ℝ] E)
  set M₁ : ℝ := ‖I₁‖ + 1
  have hI₁_nn : 0 ≤ ‖I₁‖ := ContinuousLinearMap.opNorm_nonneg I₁
  have hM₁ : 0 < M₁ := by linarith
  set δ : ℝ := min (1 / (2 * M₁)) (ε / (2 * M₁ ^ 2))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hnhds : ∀ᶠ x₂ in nhds x₁, dist (A x₂ : E →L[ℝ] E) A₁ < δ :=
    (Metric.tendsto_nhds (α := E →L[ℝ] E)).mp hA.continuousAt δ hδ
  filter_upwards [hnhds] with x₂ hx₂
  set A₂ : E →L[ℝ] E := (A x₂ : E →L[ℝ] E)
  set I₂ : E →L[ℝ] E := ((A x₂).symm : E →L[ℝ] E)
  have hI₂_nn : 0 ≤ ‖I₂‖ := ContinuousLinearMap.opNorm_nonneg I₂
  have hdist_lt : ‖A₁ - A₂‖ < δ := by
    have hsub : ‖A₂ - A₁‖ < δ := by
      rwa [dist_eq_norm (E := E →L[ℝ] E)] at hx₂
    have hrev : ‖A₁ - A₂‖ = ‖A₂ - A₁‖ := by
      have : A₁ - A₂ = -(A₂ - A₁) := (neg_sub A₂ A₁).symm
      rw [this, ContinuousLinearMap.opNorm_neg]
    rwa [hrev]
  have hA12_nn : 0 ≤ ‖A₁ - A₂‖ := ContinuousLinearMap.opNorm_nonneg (A₁ - A₂)
  have hres : I₂ - I₁ = I₂.comp ((A₁ - A₂).comp I₁) := by
    apply ContinuousLinearMap.ext
    intro h
    have h2 : I₂ (A₂ (I₁ h)) = I₁ h := (A x₂).symm_apply_apply (I₁ h)
    have h3 : A₁ (I₁ h) = h := (A x₁).apply_symm_apply h
    change I₂ h - I₁ h = I₂ ((A₁ - A₂) (I₁ h))
    rw [sub_apply, h3, map_sub, h2]
  have hnorm_res : ‖I₂ - I₁‖ ≤ ‖I₂‖ * ‖A₁ - A₂‖ * ‖I₁‖ := by
    rw [hres]
    calc ‖I₂.comp ((A₁ - A₂).comp I₁)‖
        ≤ ‖I₂‖ * ‖(A₁ - A₂).comp I₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖I₂‖ * (‖A₁ - A₂‖ * ‖I₁‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hI₂_nn
      _ = ‖I₂‖ * ‖A₁ - A₂‖ * ‖I₁‖ := by ring
  have hhalf : ‖A₁ - A₂‖ * ‖I₁‖ ≤ 1 / 2 := by
    have h1 : ‖A₁ - A₂‖ ≤ 1 / (2 * M₁) := le_trans hdist_lt.le (min_le_left _ _)
    have h2 : ‖I₁‖ ≤ M₁ := by linarith
    calc ‖A₁ - A₂‖ * ‖I₁‖ ≤ (1 / (2 * M₁)) * M₁ :=
          mul_le_mul h1 h2 hI₁_nn (by positivity)
      _ = 1 / 2 := by field_simp [hM₁.ne']
  have hI₂_le : ‖I₂‖ ≤ 2 * ‖I₁‖ := by
    have htri : ‖I₂‖ - ‖I₁‖ ≤ ‖I₂ - I₁‖ := sub_le_iff_le_add.mpr (by
      calc ‖I₂‖ = ‖(I₂ - I₁) + I₁‖ := by rw [sub_add_cancel]
        _ ≤ ‖I₂ - I₁‖ + ‖I₁‖ := ContinuousLinearMap.opNorm_add_le _ _)
    have h1 : ‖I₂‖ * (‖A₁ - A₂‖ * ‖I₁‖) ≤ ‖I₂‖ * (1 / 2) :=
      mul_le_mul_of_nonneg_left hhalf hI₂_nn
    nlinarith
  rw [dist_eq_norm (E := E →L[ℝ] E)]
  have h2 : ‖A₁ - A₂‖ < ε / (2 * M₁ ^ 2) := lt_of_lt_of_le hdist_lt (min_le_right _ _)
  have h3 : ‖I₂ - I₁‖ ≤ (2 * ‖I₁‖ ^ 2) * ‖A₁ - A₂‖ := by
    have hstep : ‖I₂‖ * ‖A₁ - A₂‖ * ‖I₁‖ ≤ (2 * ‖I₁‖) * ‖A₁ - A₂‖ * ‖I₁‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hI₂_le hA12_nn) hI₁_nn
    have hring : (2 * ‖I₁‖) * ‖A₁ - A₂‖ * ‖I₁‖ = (2 * ‖I₁‖ ^ 2) * ‖A₁ - A₂‖ := by ring
    linarith
  have h4 : (2 * ‖I₁‖ ^ 2) * ‖A₁ - A₂‖ < (2 * M₁ ^ 2) * (ε / (2 * M₁ ^ 2)) := by
    have hsq : 2 * ‖I₁‖ ^ 2 ≤ 2 * M₁ ^ 2 := by nlinarith
    have hpos_sq : 0 < 2 * M₁ ^ 2 := by positivity
    calc (2 * ‖I₁‖ ^ 2) * ‖A₁ - A₂‖
        ≤ (2 * M₁ ^ 2) * ‖A₁ - A₂‖ := mul_le_mul_of_nonneg_right hsq hA12_nn
      _ < (2 * M₁ ^ 2) * (ε / (2 * M₁ ^ 2)) := mul_lt_mul_of_pos_left h2 hpos_sq
  have h5 : (2 * M₁ ^ 2) * (ε / (2 * M₁ ^ 2)) = ε := by
    have hne : 2 * M₁ ^ 2 ≠ 0 := by positivity
    field_simp [hne]
  linarith

/-- **Reusable Banach-space Volterra Implicit Function Theorem:**
Given a globally `C^1` ODE kernel `g(s, (p, x))` and initial condition `x₀(p)` with an existing
solution `u₀ ∈ PathSpace T n` at `p₀`, there exist a local flow `U : P → PathSpace T n` and a
derivative family `L : P → (P →L[ℝ] PathSpace T n)` such that:
1. `U p₀ = u₀`.
2. For all `p` in a neighborhood of `p₀`, `U p` solves the Volterra integral equation on `[0, T]`.
3. For all `p` in a neighborhood of `p₀`, `HasStrictFDerivAt U (L p) p`.
4. `L` is continuous on a neighborhood of `p₀` (in particular `ContinuousAt L p₀`).
5. For every `p` in that neighborhood, every `dp : P`, and every `t ∈ [0, T]`, `L p dp` satisfies
   the exact linearized Volterra integral equation. -/
theorem volterra_implicit_flow (hT : 0 ≤ T)
    (g : ℝ → P × Vec n → Vec n) (dg : ℝ → P × Vec n → (P × Vec n →L[ℝ] Vec n))
    (hg_cont : Continuous (Function.uncurry g))
    (hdg_cont : Continuous (Function.uncurry dg))
    (hg_deriv : ∀ s z, HasFDerivAt (g s) (dg s z) z)
    (x₀ : P → Vec n) (dx₀ : P → (P →L[ℝ] Vec n))
    (hdx₀_cont : Continuous dx₀)
    (hx₀_deriv : ∀ p, HasStrictFDerivAt x₀ (dx₀ p) p)
    (p₀ : P) (u₀ : PathSpace T n)
    (hu₀ : ∀ t : Set.Icc (0 : ℝ) T,
      u₀ t = x₀ p₀ + ∫ s in (0 : ℝ)..(t : ℝ), g s (p₀, u₀ (Set.projIcc 0 T hT s))) :
    ∃ (U : P → PathSpace T n) (L : P → (P →L[ℝ] PathSpace T n)),
      U p₀ = u₀ ∧
      (∀ᶠ p in nhds p₀,
        (∀ t : Set.Icc (0 : ℝ) T,
          U p t = x₀ p + ∫ s in (0 : ℝ)..(t : ℝ), g s (p, U p (Set.projIcc 0 T hT s))) ∧
        HasStrictFDerivAt U (L p) p ∧
        ContinuousAt L p ∧
        (∀ (dp : P) (t : Set.Icc (0 : ℝ) T),
          L p dp t = dx₀ p dp +
            ∫ s in (0 : ℝ)..(t : ℝ),
              dg s (p, U p (Set.projIcc 0 T hT s)) (dp, L p dp (Set.projIcc 0 T hT s)))) := by
  let N : P × PathSpace T n → PathSpace T n := volterraOp hT g hg_cont
  let DN : P × PathSpace T n → ((P × PathSpace T n) →L[ℝ] PathSpace T n) :=
    volterraOpDeriv hT dg hdg_cont
  let Ψ : P × PathSpace T n → P × PathSpace T n :=
    fun q => (q.1, q.2 - constPathCLM T n (x₀ q.1) - N q)
  let M_of : P × PathSpace T n → Set.Icc (0 : ℝ) T → (Vec n →L[ℝ] Vec n) :=
    fun q s => (dg s.1 (q.1, q.2 s)).comp (ContinuousLinearMap.inr ℝ P (Vec n))
  have hM_cont : ∀ q, Continuous (M_of q) := fun q =>
    ((ContinuousLinearMap.compL ℝ (Vec n) (P × Vec n) (Vec n)).flip
      (ContinuousLinearMap.inr ℝ P (Vec n))).continuous.comp
      (hdg_cont.comp (continuous_subtype_val.prodMk (continuous_const.prodMk q.2.continuous)))
  let A_cle : P × PathSpace T n → (PathSpace T n ≃L[ℝ] PathSpace T n) :=
    fun q => oneSubVolterraCLE hT (M_of q) (hM_cont q)
  let B_clm : P × PathSpace T n → (P →L[ℝ] PathSpace T n) :=
    fun q => -((constPathCLM T n).comp (dx₀ q.1) +
      (DN q).comp (ContinuousLinearMap.inl ℝ P (PathSpace T n)))
  let DΨ_cle : P × PathSpace T n → ((P × PathSpace T n) ≃L[ℝ] (P × PathSpace T n)) :=
    fun q => blockLowerCLE (B_clm q) (A_cle q)
  have hΨ_deriv : ∀ q, HasStrictFDerivAt Ψ (DΨ_cle q : (P × PathSpace T n) →L[ℝ] _) q := by
    intro q
    have hfst : HasStrictFDerivAt (fun r : P × PathSpace T n => r.1)
        (ContinuousLinearMap.fst ℝ P (PathSpace T n)) q := hasStrictFDerivAt_fst
    have hsnd : HasStrictFDerivAt (fun r : P × PathSpace T n => r.2)
        (ContinuousLinearMap.snd ℝ P (PathSpace T n)) q := hasStrictFDerivAt_snd
    have hx : HasStrictFDerivAt (fun r : P × PathSpace T n => constPathCLM T n (x₀ r.1))
        ((constPathCLM T n).comp ((dx₀ q.1).comp (ContinuousLinearMap.fst ℝ P (PathSpace T n)))) q :=
      (constPathCLM T n).hasStrictFDerivAt.comp q ((hx₀_deriv q.1).comp q hfst)
    have hN : HasStrictFDerivAt N (DN q) q :=
      hasStrictFDerivAt_volterraOp hT g dg hg_cont hdg_cont hg_deriv q
    have hprod := hfst.prodMk ((hsnd.sub hx).sub hN)
    have hD_eq :
        (DΨ_cle q : (P × PathSpace T n) →L[ℝ] (P × PathSpace T n)) =
        (ContinuousLinearMap.fst ℝ P (PathSpace T n)).prod
          (((ContinuousLinearMap.snd ℝ P (PathSpace T n)) -
            (constPathCLM T n).comp ((dx₀ q.1).comp (ContinuousLinearMap.fst ℝ P (PathSpace T n)))) -
            DN q) := by
      apply ContinuousLinearMap.ext
      rintro ⟨dp, du⟩
      apply Prod.ext
      · rfl
      · apply BoundedContinuousFunction.ext
        intro t
        change (B_clm q dp + A_cle q du) t =
          (du - constPathCLM T n (dx₀ q.1 dp) - DN q (dp, du)) t
        have hA : A_cle q du t =
            du t - ∫ s in (0 : ℝ)..t.1,
              dg s (q.1, q.2 (Set.projIcc 0 T hT s)) (0, du (Set.projIcc 0 T hT s)) := by
          change ((1 : PathSpace T n →L[ℝ] PathSpace T n) -
            volterraLinOp hT (M_of q) (hM_cont q)) du t = _
          rw [sub_apply, one_apply_eq_self]
          change du t - ∫ s in (0 : ℝ)..t.1,
            dg (Set.projIcc 0 T hT s).1 (q.1, q.2 (Set.projIcc 0 T hT s))
              (0, du (Set.projIcc 0 T hT s)) = _
          congr 1
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le t.2.1] at hs
          rw [congrArg Subtype.val (Set.projIcc_of_mem hT ⟨hs.1, le_trans hs.2 t.2.2⟩)]
        have hDN_split : DN q (dp, du) t = DN q (dp, 0) t + DN q (0, du) t := by
          have hsum : (dp, du) = (dp, (0 : PathSpace T n)) + ((0 : P), du) := by
            apply Prod.ext <;> simp
          conv_lhs => rw [hsum, map_add]
          rfl
        have hDN_u : DN q (0, du) t =
            ∫ s in (0 : ℝ)..t.1,
              dg s (q.1, q.2 (Set.projIcc 0 T hT s)) (0, du (Set.projIcc 0 T hT s)) := by
          simpa [DN] using volterraOpDeriv_apply hT dg hdg_cont q (0, du) t
        have hB : B_clm q dp t = -(dx₀ q.1 dp + DN q (dp, 0) t) := rfl
        change B_clm q dp t + A_cle q du t = du t - dx₀ q.1 dp - DN q (dp, du) t
        rw [hB, hA, hDN_split, hDN_u]
        abel
    rw [hD_eq]
    exact hprod
  have hΨ₀ : Ψ (p₀, u₀) = (p₀, 0) := by
    apply Prod.ext
    · rfl
    · apply BoundedContinuousFunction.ext
      intro t
      change u₀ t - x₀ p₀ - ∫ s in (0 : ℝ)..t.1, g s (p₀, u₀ (Set.projIcc 0 T hT s)) = 0
      rw [hu₀ t]
      abel
  let e := (hΨ_deriv (p₀, u₀)).toOpenPartialHomeomorph Ψ
  let U : P → PathSpace T n := fun p => (e.symm (p, 0)).2
  let L : P → (P →L[ℝ] PathSpace T n) := fun p =>
    (ContinuousLinearMap.snd ℝ P (PathSpace T n)).comp
      (((DΨ_cle (p, U p)).symm : (P × PathSpace T n) →L[ℝ] _).comp
        (ContinuousLinearMap.inl ℝ P (PathSpace T n)))
  have hmem_tgt : (p₀, (0 : PathSpace T n)) ∈ e.target := by
    rw [← hΨ₀]
    exact (hΨ_deriv (p₀, u₀)).image_mem_toOpenPartialHomeomorph_target
  have hU₀ : U p₀ = u₀ := by
    have hinv : e.symm (p₀, 0) = (p₀, u₀) := by
      rw [← hΨ₀]
      exact (hΨ_deriv (p₀, u₀)).localInverse_apply_image
    exact congrArg Prod.snd hinv
  let W : Set P := {p | (p, (0 : PathSpace T n)) ∈ e.target}
  have hW_open : IsOpen W :=
    e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hp₀W : p₀ ∈ W := hmem_tgt
  have hsymm_eq : ∀ p ∈ W, e.symm (p, 0) = (p, U p) := fun p hp => by
    have hright : Ψ (e.symm (p, 0)) = (p, 0) := e.right_inv hp
    have hfst : (e.symm (p, 0)).1 = p := congrArg Prod.fst hright
    exact Prod.ext hfst rfl
  have hU_contOn : ContinuousOn U W := by
    have h1 : ContinuousOn (fun p : P => e.symm (p, 0)) W :=
      e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun p hp => hp)
    exact continuous_snd.comp_continuousOn h1
  have hA_cont : Continuous (fun q : P × PathSpace T n =>
      (A_cle q : PathSpace T n →L[ℝ] PathSpace T n)) := by
    have heq : (fun q : P × PathSpace T n => (A_cle q : PathSpace T n →L[ℝ] PathSpace T n)) =
        fun q => (1 : PathSpace T n →L[ℝ] PathSpace T n) -
          (DN q).comp (ContinuousLinearMap.inr ℝ P (PathSpace T n)) := by
      funext q
      apply ContinuousLinearMap.ext
      intro h
      apply BoundedContinuousFunction.ext
      intro t
      rw [oneSubVolterraCLE_coe]
      change h t - ∫ s in (0 : ℝ)..t.1,
          dg (Set.projIcc 0 T hT s).1 (q.1, q.2 (Set.projIcc 0 T hT s))
            (0, h (Set.projIcc 0 T hT s)) =
        h t - DN q (0, h) t
      rw [volterraOpDeriv_apply]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le t.2.1] at hs
      rw [congrArg Subtype.val (Set.projIcc_of_mem hT ⟨hs.1, le_trans hs.2 t.2.2⟩)]
    rw [heq]
    exact continuous_const.sub
      (((ContinuousLinearMap.compL ℝ (PathSpace T n) (P × PathSpace T n) (PathSpace T n)).flip
        (ContinuousLinearMap.inr ℝ P (PathSpace T n))).continuous.comp
        (continuous_volterraOpDeriv hT dg hdg_cont))
  have hB_cont : Continuous B_clm := by
    have h1 : Continuous (fun q : P × PathSpace T n => (constPathCLM T n).comp (dx₀ q.1)) :=
      ((ContinuousLinearMap.compL ℝ P (Vec n) (PathSpace T n)) (constPathCLM T n)).continuous.comp
        (hdx₀_cont.comp continuous_fst)
    have h2 : Continuous (fun q : P × PathSpace T n =>
        (DN q).comp (ContinuousLinearMap.inl ℝ P (PathSpace T n))) :=
      ((ContinuousLinearMap.compL ℝ P (P × PathSpace T n) (PathSpace T n)).flip
        (ContinuousLinearMap.inl ℝ P (PathSpace T n))).continuous.comp
        (continuous_volterraOpDeriv hT dg hdg_cont)
    have : ContinuousAdd (P →L[ℝ] PathSpace T n) :=
      (ContinuousLinearMap.topologicalAddGroup (𝕜₁ := ℝ) (𝕜₂ := ℝ)
        (E := P) (F := PathSpace T n)).toContinuousAdd
    have : ContinuousNeg (P →L[ℝ] PathSpace T n) :=
      (ContinuousLinearMap.topologicalAddGroup (𝕜₁ := ℝ) (𝕜₂ := ℝ)
        (E := P) (F := PathSpace T n)).toContinuousNeg
    exact (h1.add h2).neg
  have hAinv_cont : Continuous (fun q : P × PathSpace T n =>
      ((A_cle q).symm : PathSpace T n →L[ℝ] PathSpace T n)) :=
    continuous_cle_symm A_cle hA_cont
  have hL_formula : ∀ p : P, L p = -(((A_cle (p, U p)).symm : PathSpace T n →L[ℝ] _).comp
      (B_clm (p, U p))) := fun p => by
    apply ContinuousLinearMap.ext
    intro dp
    change ((A_cle (p, U p)).symm (0 - B_clm (p, U p) dp)) =
      -((A_cle (p, U p)).symm (B_clm (p, U p) dp))
    simp [map_neg]
  refine ⟨U, L, hU₀, ?_⟩
  filter_upwards [hW_open.mem_nhds hp₀W] with p hp
  have hright : Ψ (p, U p) = (p, 0) := by
    rw [← hsymm_eq p hp]
    exact e.right_inv hp
  have hsol : ∀ t : Set.Icc (0 : ℝ) T,
      U p t = x₀ p + ∫ s in (0 : ℝ)..(t : ℝ), g s (p, U p (Set.projIcc 0 T hT s)) := by
    intro t
    have h0 : U p t - x₀ p - ∫ s in (0 : ℝ)..t.1, g s (p, U p (Set.projIcc 0 T hT s)) = 0 := by
      have := congrArg (fun q : P × PathSpace T n => q.2 t) hright
      simpa [Ψ, N] using this
    exact sub_eq_zero.mp (by rw [sub_sub] at h0; exact h0)
  have hU_deriv : HasStrictFDerivAt U (L p) p := by
    have hsymm_contAt : ContinuousAt e.symm (p, 0) :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hp)
    have hfg : ∀ᶠ y in nhds (p, (0 : PathSpace T n)), Ψ (e.symm y) = y := by
      filter_upwards [e.open_target.mem_nhds hp] with y hy
      exact e.right_inv hy
    have hΨ_at : HasStrictFDerivAt Ψ (DΨ_cle (p, U p) : (P × PathSpace T n) →L[ℝ] _)
        (e.symm (p, 0)) := by
      rw [hsymm_eq p hp]
      exact hΨ_deriv (p, U p)
    have hsymm_deriv : HasStrictFDerivAt e.symm
        ((DΨ_cle (p, U p)).symm : (P × PathSpace T n) →L[ℝ] _) (p, 0) :=
      HasStrictFDerivAt.of_local_left_inverse hsymm_contAt hΨ_at hfg
    have hinl : HasStrictFDerivAt (fun q : P => (q, (0 : PathSpace T n)))
        (ContinuousLinearMap.inl ℝ P (PathSpace T n)) p :=
      (ContinuousLinearMap.inl ℝ P (PathSpace T n)).hasStrictFDerivAt
    have hcomp := (hasStrictFDerivAt_snd.comp (p, (0 : PathSpace T n)) hsymm_deriv).comp p hinl
    simpa [L, U, ContinuousLinearMap.comp_assoc] using hcomp
  have hL_contAt : ContinuousAt L p := by
    have hq_cont : ContinuousAt (fun r : P => (r, U r)) p :=
      continuousAt_id.prodMk (hU_contOn.continuousAt (hW_open.mem_nhds hp))
    have hAinv_at : ContinuousAt
        (fun r : P => ((A_cle (r, U r)).symm : PathSpace T n →L[ℝ] PathSpace T n)) p :=
      hAinv_cont.continuousAt.comp hq_cont
    have hB_at : ContinuousAt (fun r : P => B_clm (r, U r)) p :=
      hB_cont.continuousAt.comp hq_cont
    have hcomp_at : ContinuousAt
        (fun r : P =>
          (((A_cle (r, U r)).symm : PathSpace T n →L[ℝ] PathSpace T n)).comp (B_clm (r, U r))) p :=
      (ContinuousLinearMap.compL ℝ P (PathSpace T n) (PathSpace T n)).continuous₂.continuousAt.comp
        (hAinv_at.prodMk hB_at)
    have : ContinuousNeg (P →L[ℝ] PathSpace T n) :=
      (ContinuousLinearMap.topologicalAddGroup (𝕜₁ := ℝ) (𝕜₂ := ℝ)
        (E := P) (F := PathSpace T n)).toContinuousNeg
    have heqL : L = fun r : P =>
        -(((A_cle (r, U r)).symm : PathSpace T n →L[ℝ] PathSpace T n).comp (B_clm (r, U r))) :=
      funext hL_formula
    rw [heqL]
    exact hcomp_at.neg
  have hlin : ∀ (dp : P) (t : Set.Icc (0 : ℝ) T),
      L p dp t = dx₀ p dp +
        ∫ s in (0 : ℝ)..(t : ℝ),
          dg s (p, U p (Set.projIcc 0 T hT s)) (dp, L p dp (Set.projIcc 0 T hT s)) := by
    intro dp t
    have hA_eq : A_cle (p, U p) (L p dp) = -B_clm (p, U p) dp := by
      rw [hL_formula p]
      change A_cle (p, U p) (-((A_cle (p, U p)).symm (B_clm (p, U p) dp))) = -B_clm (p, U p) dp
      rw [map_neg, ContinuousLinearEquiv.apply_symm_apply]
    have hAt := congrArg (fun u : PathSpace T n => u t) hA_eq
    have hA_lhs : A_cle (p, U p) (L p dp) t =
        L p dp t - ∫ s in (0 : ℝ)..t.1,
          dg s (p, U p (Set.projIcc 0 T hT s)) (0, L p dp (Set.projIcc 0 T hT s)) := by
      change ((1 : PathSpace T n →L[ℝ] PathSpace T n) -
        volterraLinOp hT (M_of (p, U p)) (hM_cont (p, U p))) (L p dp) t = _
      rw [sub_apply, one_apply_eq_self]
      change L p dp t - ∫ s in (0 : ℝ)..t.1,
          dg (Set.projIcc 0 T hT s).1 (p, U p (Set.projIcc 0 T hT s))
            (0, L p dp (Set.projIcc 0 T hT s)) = _
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le t.2.1] at hs
      rw [congrArg Subtype.val (Set.projIcc_of_mem hT ⟨hs.1, le_trans hs.2 t.2.2⟩)]
    have hB_rhs : (-B_clm (p, U p) dp) t =
        dx₀ p dp + ∫ s in (0 : ℝ)..t.1,
          dg s (p, U p (Set.projIcc 0 T hT s)) (dp, 0) := by
      have hnegB : -B_clm (p, U p) dp =
          constPathCLM T n (dx₀ p dp) + DN (p, U p) (dp, 0) := by
        change -(-(constPathCLM T n (dx₀ p dp) + DN (p, U p) (dp, 0))) = _
        exact neg_neg _
      rw [hnegB]
      change dx₀ p dp + DN (p, U p) (dp, 0) t = _
      rw [volterraOpDeriv_apply]
      rfl
    rw [hA_lhs, hB_rhs] at hAt
    have hc1 : Continuous (fun s : ℝ =>
        dg s (p, U p (Set.projIcc 0 T hT s)) (dp, 0)) :=
      (hdg_cont.comp (continuous_id.prodMk
        (continuous_const.prodMk ((U p).continuous.comp continuous_projIcc)))).clm_apply
        continuous_const
    have hc2 : Continuous (fun s : ℝ =>
        dg s (p, U p (Set.projIcc 0 T hT s)) (0, L p dp (Set.projIcc 0 T hT s))) :=
      (hdg_cont.comp (continuous_id.prodMk
        (continuous_const.prodMk ((U p).continuous.comp continuous_projIcc)))).clm_apply
        (continuous_const.prodMk ((L p dp).continuous.comp continuous_projIcc))
    have hcomb :
        (∫ s in (0 : ℝ)..t.1, dg s (p, U p (Set.projIcc 0 T hT s)) (dp, 0)) +
        (∫ s in (0 : ℝ)..t.1, dg s (p, U p (Set.projIcc 0 T hT s)) (0, L p dp (Set.projIcc 0 T hT s))) =
        ∫ s in (0 : ℝ)..t.1,
          dg s (p, U p (Set.projIcc 0 T hT s)) (dp, L p dp (Set.projIcc 0 T hT s)) := by
      rw [← intervalIntegral.integral_add (μ := volume)
        (hc1.intervalIntegrable 0 t.1) (hc2.intervalIntegrable 0 t.1)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← map_add]
      congr 1
      apply Prod.ext <;> simp
    have h1 : L p dp t = dx₀ p dp +
        (∫ s in (0 : ℝ)..t.1, dg s (p, U p (Set.projIcc 0 T hT s)) (dp, 0)) +
        (∫ s in (0 : ℝ)..t.1,
          dg s (p, U p (Set.projIcc 0 T hT s)) (0, L p dp (Set.projIcc 0 T hT s))) :=
      eq_add_of_sub_eq hAt
    rw [h1, add_assoc, hcomb]
  exact ⟨hsol, hU_deriv, hL_contAt, hlin⟩

end NonlinearVolterra

end BanajiCRN
