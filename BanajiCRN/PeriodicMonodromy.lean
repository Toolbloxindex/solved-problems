module

public import BanajiCRN.Basic
public import BanajiCRN.HyperbolicMatrix
public import BanajiCRN.VolterraIFT
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Periodic Orbit Extension, Global Fundamental Matrix, and Coordinate-Section Monodromy

This module proves:
1. **Periodic solution extension (`periodicExtend`):** Extends any ODE solution on `[0, T]` with
   `γ₀(T) = γ₀(0)` to a global `T`-periodic `HasDerivAt` solution `γ : ℝ → Vec n` on all of `ℝ`.
2. **Global fundamental matrix extension (`fundamentalExtend`):** Given a fundamental matrix `Φ₀`
   on `[0, T]` of a continuous `T`-periodic linear ODE `Φ'(t) = A(t) Φ(t)` with `Φ₀(0) = 1`,
   proves `IsUnit (Φ₀ T)` via the adjoint linear Volterra equation and extends `Φ₀` to a global
   solution `Φ : ℝ → Mat n` on all of `ℝ` with `Φ 0 = 1` and `Φ T = Φ₀ T`.
3. **Uniqueness & tangent eigenvector (`fundamental_unique_on_Icc`, `monodromy_mulVec_tangent`):**
   Uniqueness of the fundamental matrix on `[0, T]` and the Floquet eigenvector identity
   `Φ(T) *ᵥ F(γ(0)) = F(γ(0))`.
4. **Coordinate-section basis & characteristic polynomial factorization (`charpoly_monodromy_eq`):**
   Given `v : Vec (m + 1)` with `v j₀ ≠ 0` and `M *ᵥ v = v`, defines the explicit rank-1
   coordinate-section basis `sectionBasis j₀ v` and `reducedMonodromy j₀ v M : Mat m`, proving:
   `((M.map (algebraMap ℝ ℂ)).charpoly) = (X - 1) * ((reducedMonodromy j₀ v M).map _).charpoly`.
5. **Continuation invertibility (`sectionPeriodDerivCLE`):** If `NoUnitCircleEigenvalue (reducedMonodromy j₀ v M)`,
   then `(dT, dy) ↦ dT • v + (M - 1) *ᵥ (j₀.insertNth 0 dy)` is a `ContinuousLinearEquiv`.
-/

@[expose] public section

namespace BanajiCRN

open scoped BigOperators Matrix Topology
open Set Filter MeasureTheory

/-! ### Part 1: Floor-Remainder Helper and Periodic Solution Extension -/

/-- Remainder `t - ⌊t / T⌋ * T ∈ [0, T]` for `T > 0`. -/
noncomputable def periodRem {T : ℝ} (hT : 0 < T) (t : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨t - (⌊t / T⌋ : ℝ) * T, by
    have h1 : (⌊t / T⌋ : ℝ) ≤ t / T := Int.floor_le (t / T)
    have h2 : t / T < (⌊t / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    constructor
    · have := (le_div_iff₀ hT).mp h1; linarith
    · have := (div_lt_iff₀ hT).mp h2; linarith⟩

theorem periodRem_add_period {T : ℝ} (hT : 0 < T) (t : ℝ) :
    periodRem hT (t + T) = periodRem hT t := by
  apply Subtype.ext
  change (t + T) - (⌊(t + T) / T⌋ : ℝ) * T = t - (⌊t / T⌋ : ℝ) * T
  have hdiv : (t + T) / T = t / T + 1 := by field_simp [hT.ne']
  rw [hdiv, Int.floor_add_one]
  push_cast
  ring

theorem periodRem_of_mem_Ico {T : ℝ} (hT : 0 < T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) :
    (periodRem hT t : ℝ) = t := by
  change t - (⌊t / T⌋ : ℝ) * T = t
  have hfl : ⌊t / T⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht0 hT.le, (div_lt_one hT).mpr htT⟩
  rw [hfl]
  simp

theorem periodRem_zero {T : ℝ} (hT : 0 < T) : (periodRem hT 0 : ℝ) = 0 :=
  periodRem_of_mem_Ico hT le_rfl hT

/-- Periodic extension of a path `γ₀ : PathSpace T n` to all of `ℝ`. -/
noncomputable def periodicExtend {T : ℝ} {n : ℕ} (hT : 0 < T) (γ₀ : PathSpace T n) (t : ℝ) : Vec n :=
  γ₀ (periodRem hT t)

theorem periodicExtend_periodic {T : ℝ} {n : ℕ} (hT : 0 < T) (γ₀ : PathSpace T n) (t : ℝ) :
    periodicExtend hT γ₀ (t + T) = periodicExtend hT γ₀ t := by
  simp only [periodicExtend, periodRem_add_period]

theorem periodicExtend_eq_on_Icc {T : ℝ} {n : ℕ} (hT : 0 < T) (γ₀ : PathSpace T n)
    (hclose : γ₀ ⟨T, ⟨hT.le, le_rfl⟩⟩ = γ₀ ⟨0, ⟨le_rfl, hT.le⟩⟩)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    periodicExtend hT γ₀ t = γ₀ ⟨t, ht⟩ := by
  rcases eq_or_lt_of_le ht.2 with hEq | hlt
  · have hrem : periodRem hT t = ⟨0, ⟨le_rfl, hT.le⟩⟩ := by
      apply Subtype.ext
      change t - (⌊t / T⌋ : ℝ) * T = 0
      rw [hEq, div_self hT.ne', Int.floor_one]
      simp
    simp only [periodicExtend, hrem]
    have ht_sub : (⟨t, ht⟩ : Set.Icc (0 : ℝ) T) = ⟨T, ⟨hT.le, le_rfl⟩⟩ := Subtype.ext hEq
    rw [ht_sub, hclose]
  · simp only [periodicExtend]
    congr 1
    exact Subtype.ext (periodRem_of_mem_Ico hT ht.1 hlt)

theorem periodicExtend_sub_int_mul {T : ℝ} {n : ℕ} (hT : 0 < T) (γ₀ : PathSpace T n)
    (k : ℤ) (t : ℝ) :
    periodicExtend hT γ₀ (t + (k : ℝ) * T) = periodicExtend hT γ₀ t := by
  simp only [periodicExtend]
  congr 1
  apply Subtype.ext
  change (t + (k : ℝ) * T) - (⌊(t + (k : ℝ) * T) / T⌋ : ℝ) * T = t - (⌊t / T⌋ : ℝ) * T
  have hdiv : (t + (k : ℝ) * T) / T = t / T + (k : ℝ) := by field_simp [hT.ne']
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

/-- Helper: combine left (`Iic t`) and right (`Ici t`) derivatives into a global `HasDerivAt`. -/
theorem hasDerivAt_of_Iic_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t : ℝ}
    (hleft : HasDerivWithinAt f f' (Set.Iic t) t)
    (hright : HasDerivWithinAt f f' (Set.Ici t) t) :
    HasDerivAt f f' t := by
  have hunion : HasDerivWithinAt f f' (Set.Iic t ∪ Set.Ici t) t := hleft.union hright
  rw [Set.Iic_union_Ici] at hunion
  exact hasDerivWithinAt_univ.mp hunion

/-- Global `HasDerivAt` of `periodicExtend hT γ₀` for an autonomous continuous ODE `F`. -/
theorem periodicExtend_hasDerivAt {T : ℝ} {n : ℕ} (hT : 0 < T)
    (F : Vec n → Vec n) (hF : Continuous F) (γ₀ : PathSpace T n)
    (hsol : ∀ t : Set.Icc (0 : ℝ) T,
      γ₀ t = γ₀ ⟨0, ⟨le_rfl, hT.le⟩⟩ + ∫ s in (0 : ℝ)..(t : ℝ), F (γ₀ (Set.projIcc 0 T hT.le s)))
    (hclose : γ₀ ⟨T, ⟨hT.le, le_rfl⟩⟩ = γ₀ ⟨0, ⟨le_rfl, hT.le⟩⟩) (t : ℝ) :
    HasDerivAt (periodicExtend hT γ₀) (F (periodicExtend hT γ₀ t)) t := by
  -- Define the smooth primitive `g(u) = γ₀ 0 + ∫₀^u F(γ₀ (projIcc s)) ds` on all of `ℝ`
  let integrand : ℝ → Vec n := fun s => F (γ₀ (Set.projIcc 0 T hT.le s))
  have hint_cont : Continuous integrand := hF.comp (γ₀.continuous.comp continuous_projIcc)
  let g : ℝ → Vec n := fun u => γ₀ ⟨0, ⟨le_rfl, hT.le⟩⟩ + ∫ s in (0 : ℝ)..u, integrand s
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (integrand u) u := fun u =>
    (hasDerivAt_integral_of_continuous hint_cont u).const_add _
  have hg_eq : ∀ u : ℝ, (hu : u ∈ Set.Icc (0 : ℝ) T) → g u = γ₀ ⟨u, hu⟩ := fun u hu =>
    (hsol ⟨u, hu⟩).symm
  let k : ℤ := ⌊t / T⌋
  set r : ℝ := t - (k : ℝ) * T
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
    linarith
  have hrT : r < T := by
    have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
    linarith
  have hright : HasDerivWithinAt (periodicExtend hT γ₀) (F (periodicExtend hT γ₀ t)) (Set.Ici t) t := by
    have hshift : HasDerivAt (fun s : ℝ => g (s - (k : ℝ) * T)) (integrand r) t := by
      have hsub : HasDerivAt (fun s : ℝ => s - (k : ℝ) * T) 1 t := (hasDerivAt_id t).sub_const _
      have h1 := (hg_deriv (t - (k : ℝ) * T)).scomp t hsub
      simpa only [Function.comp_def, one_smul, r] using h1
    have heq_right : periodicExtend hT γ₀ =ᶠ[nhdsWithin t (Set.Ici t)]
        fun s : ℝ => g (s - (k : ℝ) * T) := by
      have hopen : Set.Iio ((k : ℝ) * T + T) ∈ nhds t := Iio_mem_nhds (by linarith)
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with s hs_lt hs_ge
      have hs_lt' : s < (k : ℝ) * T + T := hs_lt
      have hs_ge' : t ≤ s := hs_ge
      have hs0 : 0 ≤ s - (k : ℝ) * T := by linarith
      have hsT : s - (k : ℝ) * T < T := by linarith
      have hper : periodicExtend hT γ₀ s = periodicExtend hT γ₀ (s - (k : ℝ) * T) := by
        have h1 : s = (s - (k : ℝ) * T) + (k : ℝ) * T := by ring
        conv_lhs => rw [h1]
        exact periodicExtend_sub_int_mul hT γ₀ k _
      rw [hper, periodicExtend_eq_on_Icc hT γ₀ hclose ⟨hs0, hsT.le⟩, hg_eq _ ⟨hs0, hsT.le⟩]
    have hval_r : integrand r = F (periodicExtend hT γ₀ t) := by
      have hproj : Set.projIcc 0 T hT.le r = ⟨r, ⟨hr0, hrT.le⟩⟩ :=
        Set.projIcc_of_mem hT.le ⟨hr0, hrT.le⟩
      have hper_t : periodicExtend hT γ₀ t = γ₀ ⟨r, ⟨hr0, hrT.le⟩⟩ := rfl
      simp only [integrand, hproj, hper_t]
    rw [← hval_r]
    exact hshift.hasDerivWithinAt.congr_of_eventuallyEq heq_right (by
      have hper_t : periodicExtend hT γ₀ t = γ₀ ⟨r, ⟨hr0, hrT.le⟩⟩ := rfl
      rw [hper_t, hg_eq r ⟨hr0, hrT.le⟩])
  have hleft : HasDerivWithinAt (periodicExtend hT γ₀) (F (periodicExtend hT γ₀ t)) (Set.Iic t) t := by
    rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
    · have ht_eq : t = (k : ℝ) * T := by linarith
      have hshift : HasDerivAt (fun s : ℝ => g (s - ((k - 1 : ℤ) : ℝ) * T)) (integrand T) t := by
        have hsub : HasDerivAt (fun s : ℝ => s - ((k - 1 : ℤ) : ℝ) * T) 1 t :=
          (hasDerivAt_id t).sub_const _
        have heval : t - ((k - 1 : ℤ) : ℝ) * T = T := by push_cast; linarith
        have h1 := (hg_deriv (t - ((k - 1 : ℤ) : ℝ) * T)).scomp t hsub
        simpa only [Function.comp_def, one_smul, heval] using h1
      have heq_left : periodicExtend hT γ₀ =ᶠ[nhdsWithin t (Set.Iic t)]
          fun s : ℝ => g (s - ((k - 1 : ℤ) : ℝ) * T) := by
        have hopen : Set.Ioi (((k - 1 : ℤ) : ℝ) * T) ∈ nhds t := by
          apply Ioi_mem_nhds
          push_cast; linarith
        filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with s hs_gt hs_le
        have hs_gt' : ((k - 1 : ℤ) : ℝ) * T < s := hs_gt
        have hs_le' : s ≤ t := hs_le
        have hs0 : 0 ≤ s - ((k - 1 : ℤ) : ℝ) * T := by linarith
        have hsT : s - ((k - 1 : ℤ) : ℝ) * T ≤ T := by push_cast at *; linarith
        have hper : periodicExtend hT γ₀ s = periodicExtend hT γ₀ (s - ((k - 1 : ℤ) : ℝ) * T) := by
          have h1 : s = (s - ((k - 1 : ℤ) : ℝ) * T) + ((k - 1 : ℤ) : ℝ) * T := by ring
          conv_lhs => rw [h1]
          exact periodicExtend_sub_int_mul hT γ₀ (k - 1) _
        rw [hper, periodicExtend_eq_on_Icc hT γ₀ hclose ⟨hs0, hsT⟩, hg_eq _ ⟨hs0, hsT⟩]
      have hval_T : integrand T = F (periodicExtend hT γ₀ t) := by
        have hproj : Set.projIcc 0 T hT.le T = ⟨T, ⟨hT.le, le_rfl⟩⟩ :=
          Set.projIcc_of_mem hT.le ⟨hT.le, le_rfl⟩
        have hper_t : periodicExtend hT γ₀ t = γ₀ ⟨0, ⟨le_rfl, hT.le⟩⟩ := by
          change γ₀ ⟨r, _⟩ = _
          congr 1; exact Subtype.ext hr_eq.symm
        simp only [integrand, hproj, hclose, hper_t]
      have hval_pt : periodicExtend hT γ₀ t = g (t - ((k - 1 : ℤ) : ℝ) * T) := by
        have heval : t - ((k - 1 : ℤ) : ℝ) * T = T := by push_cast; linarith
        rw [heval, hg_eq T ⟨hT.le, le_rfl⟩, hclose]
        change γ₀ ⟨r, _⟩ = _
        congr 1; exact Subtype.ext hr_eq.symm
      rw [← hval_T]
      exact hshift.hasDerivWithinAt.congr_of_eventuallyEq heq_left hval_pt
    · have hshift : HasDerivAt (fun s : ℝ => g (s - (k : ℝ) * T)) (integrand r) t := by
        have hsub : HasDerivAt (fun s : ℝ => s - (k : ℝ) * T) 1 t := (hasDerivAt_id t).sub_const _
        have h1 := (hg_deriv (t - (k : ℝ) * T)).scomp t hsub
        simpa only [Function.comp_def, one_smul, r] using h1
      have heq_left : periodicExtend hT γ₀ =ᶠ[nhdsWithin t (Set.Iic t)]
          fun s : ℝ => g (s - (k : ℝ) * T) := by
        have hopen : Set.Ioi ((k : ℝ) * T) ∈ nhds t := Ioi_mem_nhds (by linarith)
        filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with s hs_gt hs_le
        have hs_gt' : (k : ℝ) * T < s := hs_gt
        have hs_le' : s ≤ t := hs_le
        have hs0 : 0 ≤ s - (k : ℝ) * T := by linarith
        have hsT : s - (k : ℝ) * T ≤ T := by linarith
        have hper : periodicExtend hT γ₀ s = periodicExtend hT γ₀ (s - (k : ℝ) * T) := by
          have h1 : s = (s - (k : ℝ) * T) + (k : ℝ) * T := by ring
          conv_lhs => rw [h1]
          exact periodicExtend_sub_int_mul hT γ₀ k _
        rw [hper, periodicExtend_eq_on_Icc hT γ₀ hclose ⟨hs0, hsT⟩, hg_eq _ ⟨hs0, hsT⟩]
      have hval_r : integrand r = F (periodicExtend hT γ₀ t) := by
        have hproj : Set.projIcc 0 T hT.le r = ⟨r, ⟨hr0, hrT.le⟩⟩ :=
          Set.projIcc_of_mem hT.le ⟨hr0, hrT.le⟩
        have hper_t : periodicExtend hT γ₀ t = γ₀ ⟨r, ⟨hr0, hrT.le⟩⟩ := rfl
        simp only [integrand, hproj, hper_t]
      rw [← hval_r]
      exact hshift.hasDerivWithinAt.congr_of_eventuallyEq heq_left (by
        have hper_t : periodicExtend hT γ₀ t = γ₀ ⟨r, ⟨hr0, hrT.le⟩⟩ := rfl
        rw [hper_t, hg_eq r ⟨hr0, hrT.le⟩])
  exact hasDerivAt_of_Iic_Ici hleft hright

/-! ### Part 2: Linear ODE Uniqueness, Adjoint Invertibility, and Fundamental Matrix Extension -/

/-- Continuous linear map corresponding to multiplication by a real `n × n` matrix. -/
noncomputable def matToCLM {n : ℕ} (A : Mat n) : Vec n →L[ℝ] Vec n :=
  A.toLin'.toContinuousLinearMap

@[simp]
theorem matToCLM_apply {n : ℕ} (A : Mat n) (v : Vec n) : matToCLM A v = A.mulVec v := rfl

theorem continuous_matToCLM {n : ℕ} {X : Type*} [TopologicalSpace X] (A : X → Mat n)
    (hA : ∀ i j : Fin n, Continuous fun x => A x i j) :
    Continuous fun x => matToCLM (A x) := by
  refine continuous_iff_continuousAt.mpr fun x₁ => ?_
  change Tendsto (fun x : X => matToCLM (A x)) (nhds x₁) (nhds (matToCLM (A x₁)))
  refine (Metric.tendsto_nhds (α := Vec n →L[ℝ] Vec n)).mpr fun ε hε => ?_
  have hcoord : ∀ i j : Fin n,
      ∀ᶠ x in nhds x₁, |A x i j - A x₁ i j| < ε / (n + 1 : ℝ) := fun i j => by
    have hpos : (0 : ℝ) < ε / (n + 1 : ℝ) := div_pos hε (by positivity)
    have ht : ∀ᶠ x in nhds x₁, dist (A x i j) (A x₁ i j) < ε / (n + 1 : ℝ) :=
      (Metric.tendsto_nhds (α := ℝ)).mp ((hA i j).continuousAt (x := x₁)) (ε / (n + 1 : ℝ)) hpos
    filter_upwards [ht] with x hx
    simpa [Real.dist_eq] using hx
  have hall : ∀ᶠ x in nhds x₁, ∀ i j : Fin n, |A x i j - A x₁ i j| < ε / (n + 1 : ℝ) := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    exact hcoord i
  filter_upwards [hall] with x hx
  rw [dist_eq_norm (E := Vec n →L[ℝ] Vec n)]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
    (M := (n : ℝ) * (ε / (n + 1 : ℝ))) (by positivity) fun v => ?_) ?_
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    change |((A x).mulVec v - (A x₁).mulVec v) i| ≤ _
    rw [← Matrix.sub_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
    calc |∑ j : Fin n, (A x i j - A x₁ i j) * v j|
        ≤ ∑ j : Fin n, |(A x i j - A x₁ i j) * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |A x i j - A x₁ i j| * |v j| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ _j : Fin n, (ε / (n + 1 : ℝ)) * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul (le_of_lt (hx i j)) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
              (abs_nonneg _) (by positivity)
      _ = (n : ℝ) * ((ε / (n + 1 : ℝ)) * ‖v‖) := by simp
      _ = (n : ℝ) * (ε / (n + 1 : ℝ)) * ‖v‖ := by ring
  · rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    nlinarith

/-- Uniqueness of solutions to linear homogeneous ODE `w'(t) = A(t) w(t)` on `[0, T]` with `w(0) = 0`. -/
theorem linear_ode_unique_on_Icc {T : ℝ} {n : ℕ} (hT : 0 ≤ T)
    (A : ℝ → Mat n) (hA : ∀ i j : Fin n, Continuous fun t => A t i j)
    (w : ℝ → Vec n)
    (hw0 : w 0 = 0)
    (hw_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i : Fin n,
      HasDerivAt (fun s => w s i) ((A t).mulVec (w t) i) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, w t = 0 := by
  have hw_cont : ContinuousOn w (Set.Icc (0 : ℝ) T) := by
    rw [continuousOn_pi]
    intro i t ht
    exact (hw_deriv t ht i).continuousAt.continuousWithinAt
  let wPath : PathSpace T n := mkPath (fun t : Set.Icc (0 : ℝ) T => w t.1)
    (continuousOn_iff_continuous_domRestrict.mp hw_cont)
  let M : Set.Icc (0 : ℝ) T → (Vec n →L[ℝ] Vec n) := fun s => matToCLM (A s.1)
  have hM : Continuous M := (continuous_matToCLM A hA).comp continuous_subtypeVal
  have hfix : wPath = volterraLinOp hT M hM wPath := by
    apply BoundedContinuousFunction.ext
    intro t
    funext i
    have hproj_eq : ∀ s ∈ Set.uIcc (0 : ℝ) t.1,
        (M (Set.projIcc 0 T hT s) (wPath (Set.projIcc 0 T hT s))) i = (A s).mulVec (w s) i := by
      intro s hs
      rw [Set.uIcc_of_le t.2.1] at hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 t.2.2⟩
      have hp : Set.projIcc 0 T hT s = ⟨s, hsIcc⟩ := Set.projIcc_of_mem hT hsIcc
      rw [hp]
      rfl
    have hcont_fn : Continuous (fun s : ℝ => M (Set.projIcc 0 T hT s) (wPath (Set.projIcc 0 T hT s))) :=
      (hM.comp continuous_projIcc).clm_apply (wPath.continuous.comp continuous_projIcc)
    have hcoord_int : (volterraLinOp hT M hM wPath t) i =
        ∫ s in (0 : ℝ)..t.1, (M (Set.projIcc 0 T hT s) (wPath (Set.projIcc 0 T hT s))) i := by
      change (∫ s in (0 : ℝ)..t.1, M (Set.projIcc 0 T hT s) (wPath (Set.projIcc 0 T hT s))) i = _
      exact (ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
        (hcont_fn.intervalIntegrable 0 t.1)).symm
    rw [hcoord_int, intervalIntegral.integral_congr hproj_eq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => w s i) (f' := fun s => (A s).mulVec (w s) i) (a := 0) (b := t.1)
      (fun s hs => by
        rw [Set.uIcc_of_le t.2.1] at hs
        exact hw_deriv s ⟨hs.1, le_trans hs.2 t.2.2⟩ i)
      (by
        have hcont_rhs : ContinuousOn (fun s => (A s).mulVec (w s) i) (Set.Icc 0 T) := by
          simp only [Matrix.mulVec, dotProduct]
          refine continuousOn_finsetSum _ fun j _ =>
            (hA i j).continuousOn.mul ((continuousOn_pi.mp hw_cont) j)
        exact (hcont_rhs.mono (by
          rw [Set.uIcc_of_le t.2.1]
          exact fun s hs => ⟨hs.1, le_trans hs.2 t.2.2⟩)).intervalIntegrable)
    rw [hftc, hw0, Pi.zero_apply, sub_zero]
    rfl
  have hw0_path : wPath = 0 := volterra_linear_unique hT M hM wPath hfix
  intro t ht
  exact congrArg (fun u : PathSpace T n => u ⟨t, ht⟩) hw0_path

/-- Uniqueness of the fundamental matrix `Φ` on `[0, T]`. -/
theorem fundamental_unique_on_Icc {T : ℝ} {n : ℕ} (hT : 0 ≤ T)
    (A : ℝ → Mat n) (hA : ∀ i j : Fin n, Continuous fun t => A t i j)
    (Φ₁ Φ₂ : ℝ → Mat n)
    (h0₁ : Φ₁ 0 = 1) (h0₂ : Φ₂ 0 = 1)
    (hd₁ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin n,
      HasDerivAt (fun s => Φ₁ s i j) ((A t * Φ₁ t) i j) t)
    (hd₂ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin n,
      HasDerivAt (fun s => Φ₂ s i j) ((A t * Φ₂ t) i j) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, Φ₁ t = Φ₂ t := by
  intro t ht
  ext i j
  let w : ℝ → Vec n := fun s k => Φ₁ s k j - Φ₂ s k j
  have hw0 : w 0 = 0 := by funext k; simp [w, h0₁, h0₂]
  have hwd : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin n,
      HasDerivAt (fun u => w u k) ((A s).mulVec (w s) k) s := fun s hs k => by
    have hsub := (hd₁ s hs k j).sub (hd₂ s hs k j)
    have hrhs : (A s * Φ₁ s) k j - (A s * Φ₂ s) k j = (A s).mulVec (w s) k := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, w, mul_sub, Finset.sum_sub_distrib]
    rwa [hrhs] at hsub
  have hw_eq := linear_ode_unique_on_Icc hT A hA w hw0 hwd t ht
  exact sub_eq_zero.mp (congrFun hw_eq i)

/-- Along any `T`-periodic solution `γ` of a `C^1` autonomous ODE `F`, the velocity vector
`F (γ 0)` is an eigenvector of the monodromy matrix `Φ T` with eigenvalue `1`. -/
theorem monodromy_mulVec_tangent {T : ℝ} {n : ℕ} (hT : 0 ≤ T)
    (F : Vec n → Vec n) (hF : ContDiff ℝ 1 F)
    (γ : ℝ → Vec n) (hγ : ∀ t : ℝ, HasDerivAt γ (F (γ t)) t)
    (hper : γ T = γ 0)
    (Φ : ℝ → Mat n) (hΦ0 : Φ 0 = 1)
    (hΦd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin n,
      HasDerivAt (fun s => Φ s i j) ((jacobian F (γ t) * Φ t) i j) t) :
    (Φ T).mulVec (F (γ 0)) = F (γ 0) := by
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hJ_cont : ∀ i j : Fin n, Continuous fun t => jacobian F (γ t) i j := fun i j => by
    have hfd : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by decide)
    have hcomp : Continuous (fun t => fderiv ℝ F (γ t) (Pi.single j 1)) :=
      (hfd.comp hγ_cont).clm_apply continuous_const
    exact (continuous_apply i).comp hcomp
  let w : ℝ → Vec n := fun t => (Φ t).mulVec (F (γ 0)) - F (γ t)
  have hw0 : w 0 = 0 := by simp [w, hΦ0]
  have hwd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i : Fin n,
      HasDerivAt (fun s => w s i) ((jacobian F (γ t)).mulVec (w t) i) t := fun t ht i => by
    have h1 : HasDerivAt (fun s => (Φ s).mulVec (F (γ 0)) i)
        ((jacobian F (γ t) * Φ t).mulVec (F (γ 0)) i) t := by
      simp only [Matrix.mulVec, dotProduct]
      have hsum : HasDerivAt (fun s => ∑ j : Fin n, Φ s i j * F (γ 0) j)
          (∑ j : Fin n, (jacobian F (γ t) * Φ t) i j * F (γ 0) j) t :=
        HasDerivAt.fun_sum fun j _ => (hΦd t ht i j).mul_const (F (γ 0) j)
      exact hsum
    have h2 : HasDerivAt (fun s => F (γ s) i) ((jacobian F (γ t)).mulVec (F (γ t)) i) t := by
      have hFc : HasFDerivAt F (fderiv ℝ F (γ t)) (γ t) :=
        (hF.differentiable (by decide) (γ t)).hasFDerivAt
      have hcomp : HasDerivAt (fun s => F (γ s)) (fderiv ℝ F (γ t) (F (γ t))) t :=
        hFc.comp_hasDerivAt t (hγ t)
      have hproj : HasDerivAt (fun s => F (γ s) i) ((fderiv ℝ F (γ t) (F (γ t))) i) t :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp_hasDerivAt
          t hcomp
      rwa [← jacobian_mulVec] at hproj
    have hsub := h1.sub h2
    have hrhs : (jacobian F (γ t) * Φ t).mulVec (F (γ 0)) i -
        (jacobian F (γ t)).mulVec (F (γ t)) i = (jacobian F (γ t)).mulVec (w t) i := by
      simp only [w, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec]
    rwa [hrhs] at hsub
  have hwT := linear_ode_unique_on_Icc hT (fun t => jacobian F (γ t)) hJ_cont w hw0 hwd
    T ⟨hT, le_rfl⟩
  have heq : (Φ T).mulVec (F (γ 0)) = F (γ T) := sub_eq_zero.mp hwT
  rwa [hper] at heq

/-- Invertibility of `Φ₀ T` for a fundamental matrix `Φ₀` on `[0, T]`, proved via the adjoint
linear Volterra equation `Z(t) = I - ∫₀ᵗ A(s)ᵀ Z(s) ds`. -/
theorem exists_inv_monodromy {T : ℝ} {n : ℕ} (hT : 0 ≤ T)
    (A : ℝ → Mat n) (hA : ∀ i j : Fin n, Continuous fun t => A t i j)
    (Φ₀ : Set.Icc (0 : ℝ) T → Mat n)
    (hΦ_cont : ∀ i j : Fin n, Continuous fun t => Φ₀ t i j)
    (hΦ_int : ∀ t : Set.Icc (0 : ℝ) T, ∀ i j : Fin n,
      Φ₀ t i j = (1 : Mat n) i j +
        ∫ s in (0 : ℝ)..(t : ℝ), (A s * Φ₀ (Set.projIcc 0 T hT s)) i j) :
    ∃ Minv : Mat n, Minv * Φ₀ ⟨T, ⟨hT, le_rfl⟩⟩ = 1 ∧ Φ₀ ⟨T, ⟨hT, le_rfl⟩⟩ * Minv = 1 := by
  let M_adj : Set.Icc (0 : ℝ) T → (Vec n →L[ℝ] Vec n) := fun s => matToCLM (-(A s.1).transpose)
  have hM_adj : Continuous M_adj := by
    refine (continuous_matToCLM (fun t => -(A t).transpose) fun i j => ?_).comp continuous_subtypeVal
    exact (hA j i).neg
  let cle := oneSubVolterraCLE hT M_adj hM_adj
  -- Column `i` of `Z` solves `Z_i(t) = e_i - ∫₀ᵗ A(s)ᵀ Z_i(s) ds`
  let Zcol : Fin n → PathSpace T n := fun i => cle.symm (constPathCLM T n (Pi.single i 1))
  let Ψ : Set.Icc (0 : ℝ) T → Mat n := fun t i j => Zcol i t j
  have hZ_eq : ∀ i : Fin n, ∀ t : Set.Icc (0 : ℝ) T,
      Zcol i t = Pi.single i 1 +
        ∫ s in (0 : ℝ)..(t : ℝ), (-(A s).transpose).mulVec (Zcol i (Set.projIcc 0 T hT s)) := by
    intro i t
    have h1 : cle (Zcol i) = constPathCLM T n (Pi.single i 1) := cle.apply_symm_apply _
    have h2 := congrArg (fun u : PathSpace T n => u t) h1
    change Zcol i t - volterraLinOp hT M_adj hM_adj (Zcol i) t = Pi.single i 1 at h2
    have h3 : Zcol i t = Pi.single i 1 + volterraLinOp hT M_adj hM_adj (Zcol i) t :=
      eq_add_of_sub_eq h2
    rw [h3, volterraLinOp_apply]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le t.2.1] at hs
    have hs' : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 t.2.2⟩
    have hp : (Set.projIcc 0 T hT s : ℝ) = s := congrArg Subtype.val (Set.projIcc_of_mem hT hs')
    simp [M_adj, hp]
  -- Extend both `Ψ` and `Φ₀` by their integral formulas to all of `ℝ` so `HasDerivAt` holds on `[0, T]`
  let Φext : ℝ → Mat n := fun t i j =>
    (1 : Mat n) i j + ∫ s in (0 : ℝ)..t, (A s * Φ₀ (Set.projIcc 0 T hT s)) i j
  let Ψext : ℝ → Mat n := fun t i j =>
    (1 : Mat n) i j + ∫ s in (0 : ℝ)..t, (-(Ψ (Set.projIcc 0 T hT s) * A s)) i j
  have hΦext_eq : ∀ t : Set.Icc (0 : ℝ) T, Φext t.1 = Φ₀ t := fun t => by
    ext i j; exact (hΦ_int t i j).symm
  have hΨext_eq : ∀ t : Set.Icc (0 : ℝ) T, Ψext t.1 = Ψ t := fun t => by
    ext i j
    have hZ_j := congrFun (hZ_eq i t) j
    simp only [Pi.add_apply] at hZ_j
    have hcont_v : Continuous (fun s : ℝ =>
        (-(A s).transpose).mulVec (Zcol i (Set.projIcc 0 T hT s))) :=
      ((continuous_matToCLM (fun s => -(A s).transpose) fun a b => (hA b a).neg).clm_apply
        ((Zcol i).continuous.comp continuous_projIcc))
    have hcomm : (∫ s in (0 : ℝ)..t.1,
        (-(A s).transpose).mulVec (Zcol i (Set.projIcc 0 T hT s))) j =
        ∫ s in (0 : ℝ)..t.1, ((-(A s).transpose).mulVec (Zcol i (Set.projIcc 0 T hT s))) j :=
      (ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)
        (hcont_v.intervalIntegrable 0 t.1)).symm
    rw [hcomm] at hZ_j
    change (1 : Mat n) i j + ∫ s in (0 : ℝ)..t.1, (-(Ψ (Set.projIcc 0 T hT s) * A s)) i j = Zcol i t j
    rw [hZ_j]
    have h1 : (1 : Mat n) i j = (Pi.single i (1 : ℝ) : Vec n) j := by
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [h1]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    change -(∑ k : Fin n, Zcol i (Set.projIcc 0 T hT s) k * A s k j) =
      ∑ k : Fin n, (-(A s k j)) * Zcol i (Set.projIcc 0 T hT s) k
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hΦext_d : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin n,
      HasDerivAt (fun s => Φext s i j) ((A t * Φext t) i j) t := fun t ht i j => by
    have hcont : Continuous (fun s : ℝ => (A s * Φ₀ (Set.projIcc 0 T hT s)) i j) := by
      simp only [Matrix.mul_apply]
      refine continuous_finsetSum _ fun k _ =>
        (hA i k).mul ((hΦ_cont k j).comp continuous_projIcc)
    have hd := (hasDerivAt_integral_of_continuous hcont t).const_add ((1 : Mat n) i j)
    have hp : Set.projIcc 0 T hT t = ⟨t, ht⟩ := Set.projIcc_of_mem hT ht
    simpa only [Φext, hp, hΦext_eq ⟨t, ht⟩] using hd
  have hΨext_d : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin n,
      HasDerivAt (fun s => Ψext s i j) (-(Ψext t * A t) i j) t := fun t ht i j => by
    have hcont : Continuous (fun s : ℝ => (-(Ψ (Set.projIcc 0 T hT s) * A s)) i j) := by
      simp only [Matrix.neg_apply, Matrix.mul_apply]
      refine Continuous.neg (continuous_finsetSum _ fun k _ => ?_)
      have hΨc : Continuous (fun s : Set.Icc (0 : ℝ) T => Ψ s i k) :=
        (continuous_apply k).comp (Zcol i).continuous
      exact (hΨc.comp continuous_projIcc).mul (hA k j)
    have hd := (hasDerivAt_integral_of_continuous hcont t).const_add ((1 : Mat n) i j)
    have hp : Set.projIcc 0 T hT t = ⟨t, ht⟩ := Set.projIcc_of_mem hT ht
    have hval : (-(Ψ (Set.projIcc 0 T hT t) * A t)) i j = -(Ψext t * A t) i j := by
      rw [hp, hΨext_eq ⟨t, ht⟩]; rfl
    rwa [hval] at hd
  -- Derivative of `(Ψext s * Φext s) i j` vanishes on `[0, T]`
  have hprod_const : ∀ i j : Fin n, (Ψext T * Φext T) i j = (Ψext 0 * Φext 0) i j := by
    intro i j
    have hderiv_zero : ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt (fun s => (Ψext s * Φext s) i j) 0 t := fun t ht => by
      simp only [Matrix.mul_apply]
      have hsum : HasDerivAt (fun s => ∑ k : Fin n, Ψext s i k * Φext s k j)
          (∑ k : Fin n, ((-(Ψext t * A t) i k) * Φext t k j +
            Ψext t i k * (A t * Φext t) k j)) t :=
        HasDerivAt.fun_sum fun k _ => (hΨext_d t ht i k).mul (hΦext_d t ht k j)
      have hzero : (∑ k : Fin n, ((-(Ψext t * A t) i k) * Φext t k j +
          Ψext t i k * (A t * Φext t) k j)) = 0 := by
        rw [Finset.sum_add_distrib]
        have h1 : (∑ k : Fin n, (-(Ψext t * A t) i k) * Φext t k j) =
            -((Ψext t * A t) * Φext t) i j := by
          simp only [Matrix.mul_apply, neg_mul, Finset.sum_neg_distrib]
        have h2 : (∑ k : Fin n, Ψext t i k * (A t * Φext t) k j) =
            (Ψext t * (A t * Φext t)) i j := by
          simp only [Matrix.mul_apply]
        rw [h1, h2, Matrix.mul_assoc, neg_add_cancel]
      rwa [hzero] at hsum
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => (Ψext s * Φext s) i j) (f' := fun _ => (0 : ℝ)) (a := 0) (b := T)
      (fun t ht => by rw [Set.uIcc_of_le hT] at ht; exact hderiv_zero t ht)
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc
    linarith
  have hleft : Ψ ⟨T, ⟨hT, le_rfl⟩⟩ * Φ₀ ⟨T, ⟨hT, le_rfl⟩⟩ = 1 := by
    ext i j
    have h1 := hprod_const i j
    rw [hΨext_eq ⟨T, ⟨hT, le_rfl⟩⟩, hΦext_eq ⟨T, ⟨hT, le_rfl⟩⟩] at h1
    have hΨ0 : Ψext 0 = 1 := by ext a b; simp [Ψext]
    have hΦ0' : Φext 0 = 1 := by ext a b; simp [Φext]
    rw [h1, hΨ0, hΦ0', Matrix.one_mul]
  exact ⟨Ψ ⟨T, ⟨hT, le_rfl⟩⟩, hleft, mul_eq_one_comm.mp hleft⟩

/-- Integer power of an invertible matrix pair `(M, Minv)` with `Minv * M = 1`. -/
def matZPow {n : ℕ} (M Minv : Mat n) : ℤ → Mat n
  | Int.ofNat k => M ^ k
  | Int.negSucc k => Minv ^ (k + 1)

theorem matZPow_zero {n : ℕ} (M Minv : Mat n) : matZPow M Minv 0 = 1 := rfl

theorem matZPow_one {n : ℕ} (M Minv : Mat n) : matZPow M Minv 1 = M := by
  simp [matZPow]

theorem matZPow_add_one {n : ℕ} (M Minv : Mat n) (hright : M * Minv = 1) (k : ℤ) :
    M * matZPow M Minv k = matZPow M Minv (k + 1) := by
  cases k with
  | ofNat m =>
    change M * M ^ m = M ^ (m + 1)
    rw [pow_succ']
  | negSucc m =>
    cases m with
    | zero =>
      change M * Minv ^ 1 = 1
      simpa using hright
    | succ r =>
      have hsucc : (Int.negSucc (r + 1) + 1 : ℤ) = Int.negSucc r := by omega
      rw [hsucc]
      change M * Minv ^ (r + 2) = Minv ^ (r + 1)
      rw [pow_succ', ← Matrix.mul_assoc, hright, Matrix.one_mul]

/-- Global extension of a fundamental matrix `Φ₀` from `[0, T]` to all of `ℝ` via
`Φ(t) = Φ₀(periodRem t) * M^{⌊t / T⌋}`. -/
theorem fundamental_extend {T : ℝ} {n : ℕ} (hT : 0 < T)
    (A : ℝ → Mat n) (hA_cont : ∀ i j : Fin n, Continuous fun t => A t i j)
    (hA_per : ∀ t : ℝ, A (t + T) = A t)
    (Φ₀ : Set.Icc (0 : ℝ) T → Mat n)
    (hΦ0 : Φ₀ ⟨0, ⟨le_rfl, hT.le⟩⟩ = 1)
    (hΦ_cont : ∀ i j : Fin n, Continuous fun t => Φ₀ t i j)
    (hΦ_int : ∀ t : Set.Icc (0 : ℝ) T, ∀ i j : Fin n,
      Φ₀ t i j = (1 : Mat n) i j +
        ∫ s in (0 : ℝ)..(t : ℝ), (A s * Φ₀ (Set.projIcc 0 T hT.le s)) i j) :
    ∃ Φ : ℝ → Mat n,
      Φ 0 = 1 ∧
      Φ T = Φ₀ ⟨T, ⟨hT.le, le_rfl⟩⟩ ∧
      (∀ t : ℝ, ∀ i j : Fin n, HasDerivAt (fun s => Φ s i j) ((A t * Φ t) i j) t) := by
  set M : Mat n := Φ₀ ⟨T, ⟨hT.le, le_rfl⟩⟩
  obtain ⟨Minv, hMinv_left, hMinv_right⟩ := exists_inv_monodromy hT.le A hA_cont Φ₀ hΦ_cont hΦ_int
  let Φ : ℝ → Mat n := fun t => Φ₀ (periodRem hT t) * matZPow M Minv ⌊t / T⌋
  have hA_shift : ∀ (k : ℤ) (s : ℝ), A (s + (k : ℝ) * T) = A s := by
    intro k
    induction k using Int.induction_on with
    | zero => intro s; simp
    | succ m ih =>
      intro s
      have h1 : s + ((m + 1 : ℤ) : ℝ) * T = (s + (m : ℝ) * T) + T := by push_cast; ring
      rw [h1, hA_per]
      simpa using ih s
    | pred m ih =>
      intro s
      have h1 : (s + (((-(m : ℤ) - 1 : ℤ) : ℝ) * T)) + T = s + ((-(m : ℤ) : ℤ) : ℝ) * T := by
        push_cast; ring
      have h2 := hA_per (s + (((-(m : ℤ) - 1 : ℤ) : ℝ) * T))
      rw [h1] at h2
      have hih : A (s + ((-(m : ℤ) : ℤ) : ℝ) * T) = A s := by simpa using ih s
      rw [← h2, hih]
  -- Smooth integral extension on all of `ℝ` matching `Φ₀` on `[0, T]`
  let Φext : ℝ → Mat n := fun u i j =>
    (1 : Mat n) i j + ∫ s in (0 : ℝ)..u, (A s * Φ₀ (Set.projIcc 0 T hT.le s)) i j
  have hΦext_eq : ∀ u : ℝ, (hu : u ∈ Set.Icc (0 : ℝ) T) → Φext u = Φ₀ ⟨u, hu⟩ := fun u hu => by
    ext i j; exact (hΦ_int ⟨u, hu⟩ i j).symm
  have hΦext_d : ∀ u : ℝ, ∀ i j : Fin n,
      HasDerivAt (fun s => Φext s i j) ((A u * Φ₀ (Set.projIcc 0 T hT.le u)) i j) u :=
    fun u i j => by
      have hcont : Continuous (fun s : ℝ => (A s * Φ₀ (Set.projIcc 0 T hT.le s)) i j) := by
        simp only [Matrix.mul_apply]
        refine continuous_finsetSum _ fun k _ =>
          (hA_cont i k).mul ((hΦ_cont k j).comp continuous_projIcc)
      exact (hasDerivAt_integral_of_continuous hcont u).const_add ((1 : Mat n) i j)
  have hΦ_zero : Φ 0 = 1 := by
    have hrem : periodRem hT 0 = ⟨0, ⟨le_rfl, hT.le⟩⟩ := Subtype.ext (periodRem_zero hT)
    simp [Φ, hrem, hΦ0, matZPow_zero]
  have hΦ_T : Φ T = M := by
    have hrem : periodRem hT T = ⟨0, ⟨le_rfl, hT.le⟩⟩ := by
      apply Subtype.ext
      change T - (⌊T / T⌋ : ℝ) * T = 0
      rw [div_self hT.ne', Int.floor_one]; simp
    have hfl : ⌊T / T⌋ = 1 := by rw [div_self hT.ne']; exact Int.floor_one
    simp [Φ, hrem, hfl, hΦ0, matZPow_one]
  refine ⟨Φ, hΦ_zero, hΦ_T, fun t i j => ?_⟩
  let k : ℤ := ⌊t / T⌋
  set r : ℝ := t - (k : ℝ) * T
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ hT).mp (Int.floor_le (t / T)); linarith
  have hrT : r < T := by
    have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); linarith
  have hAt : A t = A r := by
    have h1 : t = r + (k : ℝ) * T := by ring
    conv_lhs => rw [h1]
    exact hA_shift k r
  -- Helper: right derivative of `(Φext (s - c * T) * P) i j`
  have hmul_deriv : ∀ (c : ℤ) (P : Mat n) (u : ℝ),
      HasDerivAt (fun s => (Φext (s - (c : ℝ) * T) * P) i j)
        (((A (u - (c : ℝ) * T) * Φ₀ (Set.projIcc 0 T hT.le (u - (c : ℝ) * T))) * P) i j) u := by
    intro c P u
    simp only [Matrix.mul_apply]
    refine HasDerivAt.fun_sum fun m _ => ?_
    have hsub : HasDerivAt (fun s : ℝ => s - (c : ℝ) * T) 1 u := (hasDerivAt_id u).sub_const _
    have h1 : HasDerivAt (fun s => Φext (s - (c : ℝ) * T) i m)
        ((A (u - (c : ℝ) * T) * Φ₀ (Set.projIcc 0 T hT.le (u - (c : ℝ) * T))) i m) u := by
      have hc := (hΦext_d (u - (c : ℝ) * T) i m).comp u hsub
      simpa only [Function.comp_def, mul_one] using hc
    exact h1.mul_const (P m j)
  have hright : HasDerivWithinAt (fun s => Φ s i j) ((A t * Φ t) i j) (Set.Ici t) t := by
    have heq_right : (fun s => Φ s i j) =ᶠ[nhdsWithin t (Set.Ici t)]
        fun s => (Φext (s - (k : ℝ) * T) * matZPow M Minv k) i j := by
      have hopen : Set.Iio ((k : ℝ) * T + T) ∈ nhds t := Iio_mem_nhds (by linarith)
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with s hs_lt hs_ge
      have hs_lt' : s < (k : ℝ) * T + T := hs_lt
      have hs_ge' : t ≤ s := hs_ge
      have hs0 : 0 ≤ s - (k : ℝ) * T := by linarith
      have hsT : s - (k : ℝ) * T < T := by linarith
      have hfl_s : ⌊s / T⌋ = k := by
        rw [Int.floor_eq_iff]
        exact ⟨(le_div_iff₀ hT).mpr (by linarith), (div_lt_iff₀ hT).mpr (by linarith)⟩
      have hrem_s : periodRem hT s = ⟨s - (k : ℝ) * T, ⟨hs0, hsT.le⟩⟩ := by
        apply Subtype.ext; simp [periodRem, hfl_s]
      simp only [Φ, hfl_s, hrem_s, hΦext_eq (s - (k : ℝ) * T) ⟨hs0, hsT.le⟩]
    have hhd := hmul_deriv k (matZPow M Minv k) t
    have hp : Set.projIcc 0 T hT.le (t - (k : ℝ) * T) = ⟨r, ⟨hr0, hrT.le⟩⟩ :=
      Set.projIcc_of_mem hT.le ⟨hr0, hrT.le⟩
    have hrhs_eq : (((A (t - (k : ℝ) * T) * Φ₀ (Set.projIcc 0 T hT.le (t - (k : ℝ) * T))) *
        matZPow M Minv k) i j) = (A t * Φ t) i j := by
      rw [hp, hAt, Matrix.mul_assoc]
      rfl
    rw [← hrhs_eq]
    exact hhd.hasDerivWithinAt.congr_of_eventuallyEq heq_right (by
      have hrem_t : periodRem hT t = ⟨r, ⟨hr0, hrT.le⟩⟩ := rfl
      change (Φ₀ (periodRem hT t) * matZPow M Minv k) i j = (Φext r * matZPow M Minv k) i j
      rw [hrem_t, hΦext_eq r ⟨hr0, hrT.le⟩])
  have hleft : HasDerivWithinAt (fun s => Φ s i j) ((A t * Φ t) i j) (Set.Iic t) t := by
    rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
    · have ht_eq : t = (k : ℝ) * T := by linarith
      have heq_left : (fun s => Φ s i j) =ᶠ[nhdsWithin t (Set.Iic t)]
          fun s => (Φext (s - ((k - 1 : ℤ) : ℝ) * T) * matZPow M Minv (k - 1)) i j := by
        have hopen : Set.Ioi (((k - 1 : ℤ) : ℝ) * T) ∈ nhds t := by
          apply Ioi_mem_nhds; push_cast; linarith
        filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with s hs_gt hs_le
        have hs_gt' : ((k - 1 : ℤ) : ℝ) * T < s := hs_gt
        have hs_le' : s ≤ t := hs_le
        rcases eq_or_lt_of_le hs_le' with rfl | hs_lt
        · have heval : s - ((k - 1 : ℤ) : ℝ) * T = T := by push_cast; linarith
          have hrem_t : periodRem hT s = ⟨0, ⟨le_rfl, hT.le⟩⟩ := by
            apply Subtype.ext; change r = 0; exact hr_eq.symm
          have hpow : M * matZPow M Minv (k - 1) = matZPow M Minv k := by
            have := matZPow_add_one M Minv hMinv_right (k - 1)
            simpa using this
          rw [heval, hΦext_eq T ⟨hT.le, le_rfl⟩]
          change (Φ₀ (periodRem hT s) * matZPow M Minv k) i j = (M * matZPow M Minv (k - 1)) i j
          rw [hrem_t, hΦ0, Matrix.one_mul, hpow]
        · have hs0 : 0 ≤ s - ((k - 1 : ℤ) : ℝ) * T := by linarith
          have hsT : s - ((k - 1 : ℤ) : ℝ) * T ≤ T := by push_cast at *; linarith
          have hfl_s : ⌊s / T⌋ = k - 1 := by
            rw [Int.floor_eq_iff]
            push_cast at hs_gt' ⊢
            exact ⟨(le_div_iff₀ hT).mpr (by linarith), (div_lt_iff₀ hT).mpr (by linarith)⟩
          have hrem_s : periodRem hT s = ⟨s - ((k - 1 : ℤ) : ℝ) * T, ⟨hs0, hsT⟩⟩ := by
            apply Subtype.ext; simp [periodRem, hfl_s]
          simp only [Φ, hfl_s, hrem_s, hΦext_eq (s - ((k - 1 : ℤ) : ℝ) * T) ⟨hs0, hsT⟩]
      have hhd := hmul_deriv (k - 1) (matZPow M Minv (k - 1)) t
      have heval : t - ((k - 1 : ℤ) : ℝ) * T = T := by push_cast; linarith
      have hp : Set.projIcc 0 T hT.le T = ⟨T, ⟨hT.le, le_rfl⟩⟩ :=
        Set.projIcc_of_mem hT.le ⟨hT.le, le_rfl⟩
      have hAT : A T = A t := by
        have h1 : A T = A 0 := by simpa using hA_per 0
        rw [h1, hAt, ← hr_eq]
      have hpow : M * matZPow M Minv (k - 1) = matZPow M Minv k := by
        simpa using matZPow_add_one M Minv hMinv_right (k - 1)
      have hΦt_eq : Φ t = matZPow M Minv k := by
        have hrem_t : periodRem hT t = ⟨0, ⟨le_rfl, hT.le⟩⟩ := by
          apply Subtype.ext; change r = 0; exact hr_eq.symm
        change Φ₀ (periodRem hT t) * matZPow M Minv k = matZPow M Minv k
        rw [hrem_t, hΦ0, Matrix.one_mul]
      have hrhs_eq : (((A (t - ((k - 1 : ℤ) : ℝ) * T) *
          Φ₀ (Set.projIcc 0 T hT.le (t - ((k - 1 : ℤ) : ℝ) * T))) *
          matZPow M Minv (k - 1)) i j) = (A t * Φ t) i j := by
        rw [heval, hp, hAT, Matrix.mul_assoc, hpow, hΦt_eq]
      have hval_pt : Φ t i j = (Φext (t - ((k - 1 : ℤ) : ℝ) * T) * matZPow M Minv (k - 1)) i j := by
        rw [heval, hΦext_eq T ⟨hT.le, le_rfl⟩, hpow, hΦt_eq]
      rw [← hrhs_eq]
      exact hhd.hasDerivWithinAt.congr_of_eventuallyEq heq_left hval_pt
    · have heq_left : (fun s => Φ s i j) =ᶠ[nhdsWithin t (Set.Iic t)]
          fun s => (Φext (s - (k : ℝ) * T) * matZPow M Minv k) i j := by
        have hopen : Set.Ioi ((k : ℝ) * T) ∈ nhds t := Ioi_mem_nhds (by linarith)
        filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with s hs_gt hs_le
        have hs_gt' : (k : ℝ) * T < s := hs_gt
        have hs_le' : s ≤ t := hs_le
        have hs0 : 0 ≤ s - (k : ℝ) * T := by linarith
        have hsT : s - (k : ℝ) * T ≤ T := by linarith
        have hfl_s : ⌊s / T⌋ = k := by
          rw [Int.floor_eq_iff]
          exact ⟨(le_div_iff₀ hT).mpr (by linarith), (div_lt_iff₀ hT).mpr (by linarith)⟩
        have hrem_s : periodRem hT s = ⟨s - (k : ℝ) * T, ⟨hs0, hsT⟩⟩ := by
          apply Subtype.ext; simp [periodRem, hfl_s]
        simp only [Φ, hfl_s, hrem_s, hΦext_eq (s - (k : ℝ) * T) ⟨hs0, hsT⟩]
      have hhd := hmul_deriv k (matZPow M Minv k) t
      have hp : Set.projIcc 0 T hT.le (t - (k : ℝ) * T) = ⟨r, ⟨hr0, hrT.le⟩⟩ :=
        Set.projIcc_of_mem hT.le ⟨hr0, hrT.le⟩
      have hrhs_eq : (((A (t - (k : ℝ) * T) * Φ₀ (Set.projIcc 0 T hT.le (t - (k : ℝ) * T))) *
          matZPow M Minv k) i j) = (A t * Φ t) i j := by
        rw [hp, hAt, Matrix.mul_assoc]
        rfl
      rw [← hrhs_eq]
      exact hhd.hasDerivWithinAt.congr_of_eventuallyEq heq_left (by
        have hrem_t : periodRem hT t = ⟨r, ⟨hr0, hrT.le⟩⟩ := rfl
        change (Φ₀ (periodRem hT t) * matZPow M Minv k) i j = (Φext r * matZPow M Minv k) i j
        rw [hrem_t, hΦext_eq r ⟨hr0, hrT.le⟩])
  exact hasDerivAt_of_Iic_Ici hleft hright

/-! ### Part 3: Explicit Rank-1 Coordinate-Section Basis and Characteristic Polynomial Factorization -/

/-- Index equivalence `Fin 1 ⊕ Fin m ≃ Fin (m + 1)` putting `j₀` first and `j₀.succAbove a` after. -/
def sectionEquiv {m : ℕ} (j₀ : Fin (m + 1)) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) where
  toFun
    | Sum.inl _ => j₀
    | Sum.inr a => j₀.succAbove a
  invFun i := j₀.succAboveCases (Sum.inl 0) (fun a => Sum.inr a) i
  left_inv x := by
    rcases x with i | a
    · fin_cases i; simp
    · simp
  right_inv i := by
    refine j₀.succAboveCases ?_ ?_ i
    · simp
    · intro a; simp

/-- Explicit rank-1 coordinate-section basis matrix `S` replacing column `j₀` of `I` by `v`. -/
def sectionBasis {m : ℕ} (j₀ : Fin (m + 1)) (v : Vec (m + 1)) : Mat (m + 1) :=
  fun i j => if j = j₀ then v i else if i = j then 1 else 0

/-- Explicit inverse `S⁻¹` of `sectionBasis j₀ v` (valid whenever `v j₀ ≠ 0`). -/
noncomputable def sectionBasisInv {m : ℕ} (j₀ : Fin (m + 1)) (v : Vec (m + 1)) : Mat (m + 1) :=
  fun i j =>
    if j = j₀ then
      if i = j₀ then (v j₀)⁻¹ else -(v i / v j₀)
    else
      if i = j then 1 else 0

theorem sectionBasisInv_mul_sectionBasis {m : ℕ} (j₀ : Fin (m + 1)) (v : Vec (m + 1))
    (hv : v j₀ ≠ 0) :
    sectionBasisInv j₀ v * sectionBasis j₀ v = 1 := by
  ext i j
  simp only [Matrix.mul_apply, sectionBasisInv, sectionBasis, Matrix.one_apply]
  by_cases hj : j = j₀
  · subst hj
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    by_cases hi : i = j
    · subst hi
      simp only [↓reduceIte, inv_mul_cancel₀ hv]
      have hzero : (∑ k ∈ Finset.univ.erase i,
          (if k = i then (v i)⁻¹ else if i = k then 1 else 0) * v k) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        simp [hki, hki.symm]
      linarith
    · simp only [hi, ↓reduceIte]
      have hterm : (∑ k ∈ Finset.univ.erase j,
          (if k = j then -(v i / v j) else if i = k then 1 else 0) * v k) = v i := by
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro k hk hki
          have hkj : k ≠ j := Finset.ne_of_mem_erase hk
          simp [hkj, hki.symm]
        · intro hmem
          exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hmem
      rw [hterm]
      field_simp [hv]
      ring
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj
      simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h

theorem sectionBasis_mulVec_single_same {m : ℕ} (j₀ : Fin (m + 1)) (v : Vec (m + 1)) :
    (sectionBasis j₀ v).mulVec (Pi.single j₀ 1) = v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, sectionBasis, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem sectionBasis_mulVec_insertNth_zero {m : ℕ} (j₀ : Fin (m + 1)) (v : Vec (m + 1))
    (dy : Vec m) :
    (sectionBasis j₀ v).mulVec (j₀.insertNth 0 dy) = j₀.insertNth 0 dy := by
  funext i
  simp only [Matrix.mulVec, dotProduct, sectionBasis]
  rw [Finset.sum_eq_single i]
  · by_cases hi : i = j₀
    · subst hi; simp
    · simp [hi]
  · intro k _ hki
    by_cases hk : k = j₀
    · subst hk; simp
    · simp [hk, Ne.symm hki]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Reduced `m × m` monodromy matrix on the coordinate section `{x_{j₀} = c}`:
`A_{a, b} = M_{j₀.succAbove a, j₀.succAbove b} - (v_{j₀.succAbove a} / v_{j₀}) * M_{j₀, j₀.succAbove b}`. -/
noncomputable def reducedMonodromy {m : ℕ} (j₀ : Fin (m + 1)) (v : Vec (m + 1)) (M : Mat (m + 1)) :
    Mat m :=
  fun a b =>
    M (j₀.succAbove a) (j₀.succAbove b) - (v (j₀.succAbove a) / v j₀) * M j₀ (j₀.succAbove b)

theorem sectionBasisInv_mul_monodromy_mul_sectionBasis_apply {m : ℕ} (j₀ : Fin (m + 1))
    (v : Vec (m + 1)) (hv : v j₀ ≠ 0) (M : Mat (m + 1)) (hMv : M.mulVec v = v) :
    (sectionBasisInv j₀ v * M * sectionBasis j₀ v) j₀ j₀ = 1 ∧
    (∀ a : Fin m, (sectionBasisInv j₀ v * M * sectionBasis j₀ v) (j₀.succAbove a) j₀ = 0) ∧
    (∀ a b : Fin m,
      (sectionBasisInv j₀ v * M * sectionBasis j₀ v) (j₀.succAbove a) (j₀.succAbove b) =
        reducedMonodromy j₀ v M a b) := by
  have hMS_col0 : ∀ r : Fin (m + 1), (M * sectionBasis j₀ v) r j₀ = v r := fun r => by
    have h1 := congrFun hMv r
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, sectionBasis] using h1
  have hMS_colb : ∀ (r : Fin (m + 1)) (b : Fin m),
      (M * sectionBasis j₀ v) r (j₀.succAbove b) = M r (j₀.succAbove b) := fun r b => by
    simp only [Matrix.mul_apply, sectionBasis, Fin.succAbove_ne, ↓reduceIte]
    rw [Finset.sum_eq_single (j₀.succAbove b)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨?_, ?_, ?_⟩
  · -- `(j₀, j₀)` entry = 1
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hMS_col0]
    have h1 := congrFun (congrFun (sectionBasisInv_mul_sectionBasis j₀ v hv) j₀) j₀
    simpa [Matrix.mul_apply, sectionBasis] using h1
  · -- `(j₀.succAbove a, j₀)` entry = 0
    intro a
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hMS_col0]
    have h1 := congrFun (congrFun (sectionBasisInv_mul_sectionBasis j₀ v hv) (j₀.succAbove a)) j₀
    simpa [Matrix.mul_apply, sectionBasis, Fin.succAbove_ne] using h1
  · -- `(j₀.succAbove a, j₀.succAbove b)` entry = `reducedMonodromy j₀ v M a b`
    intro a b
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hMS_colb]
    simp only [sectionBasisInv, reducedMonodromy]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [↓reduceIte, Fin.succAbove_ne]
    have hrest : (∑ k ∈ Finset.univ.erase j₀,
        (if k = j₀ then -(v (j₀.succAbove a) / v j₀)
         else if j₀.succAbove a = k then 1 else 0) * M k (j₀.succAbove b)) =
        M (j₀.succAbove a) (j₀.succAbove b) := by
      rw [Finset.sum_eq_single (j₀.succAbove a)]
      · simp [Fin.succAbove_ne]
      · intro k hk hka
        have hkj : k ≠ j₀ := Finset.ne_of_mem_erase hk
        simp [hkj, Ne.symm hka]
      · intro hmem
        exact absurd (Finset.mem_erase.mpr ⟨Fin.succAbove_ne j₀ a, Finset.mem_univ _⟩) hmem
    rw [hrest]
    ring

/-- **Monodromy Characteristic Polynomial Factorization:**
If `v j₀ ≠ 0` and `M *ᵥ v = v`, then
`(M_ℂ).charpoly = (X - 1) * ((reducedMonodromy j₀ v M)_ℂ).charpoly`. -/
theorem charpoly_monodromy_eq {m : ℕ} (j₀ : Fin (m + 1)) (v : Vec (m + 1)) (hv : v j₀ ≠ 0)
    (M : Mat (m + 1)) (hMv : M.mulVec v = v) :
    (M.map (algebraMap ℝ ℂ)).charpoly =
      (Polynomial.X - 1) * ((reducedMonodromy j₀ v M).map (algebraMap ℝ ℂ)).charpoly := by
  let B : Mat (m + 1) := sectionBasisInv j₀ v * M * sectionBasis j₀ v
  have hsim : (M.map (algebraMap ℝ ℂ)).charpoly = (B.map (algebraMap ℝ ℂ)).charpoly := by
    have hS : (sectionBasisInv j₀ v).map (algebraMap ℝ ℂ) * (sectionBasis j₀ v).map (algebraMap ℝ ℂ) = 1 := by
      rw [← Matrix.map_mul, sectionBasisInv_mul_sectionBasis j₀ v hv,
        Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
    have hB : B.map (algebraMap ℝ ℂ) =
        (sectionBasisInv j₀ v).map (algebraMap ℝ ℂ) * M.map (algebraMap ℝ ℂ) *
          (sectionBasis j₀ v).map (algebraMap ℝ ℂ) := by
      simp only [B]
      rw [Matrix.map_mul, Matrix.map_mul]
    rw [hB, charpoly_similar_eq _ _ _ hS]
  rw [hsim]
  let e := sectionEquiv j₀
  have hre : (B.map (algebraMap ℝ ℂ)).charpoly =
      (Matrix.reindex e.symm e.symm (B.map (algebraMap ℝ ℂ))).charpoly :=
    (Matrix.charpoly_reindex e.symm (B.map (algebraMap ℝ ℂ))).symm
  rw [hre]
  obtain ⟨h00, hcol0, hblk⟩ := sectionBasisInv_mul_monodromy_mul_sectionBasis_apply j₀ v hv M hMv
  let u : Matrix (Fin 1) (Fin m) ℂ := fun _ b => (B j₀ (j₀.succAbove b) : ℂ)
  have hfrom : Matrix.reindex e.symm e.symm (B.map (algebraMap ℝ ℂ)) =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => (1 : ℂ)) u 0
        ((reducedMonodromy j₀ v M).map (algebraMap ℝ ℂ)) := by
    ext r c
    rcases r with r1 | ra <;> rcases c with c1 | cb
    · fin_cases r1; fin_cases c1
      simp [e, sectionEquiv, B, h00]
    · fin_cases r1
      simp [e, sectionEquiv, u, Matrix.fromBlocks]
    · fin_cases c1
      simp [e, sectionEquiv, B, hcol0 ra]
    · simp [e, sectionEquiv, B, hblk ra cb]
  rw [hfrom]
  exact charpoly_fromBlocks_upper_one u ((reducedMonodromy j₀ v M).map (algebraMap ℝ ℂ))

/-- **Continuation Invertibility Lemma:**
If `v j₀ ≠ 0`, `M *ᵥ v = v`, and `NoUnitCircleEigenvalue (reducedMonodromy j₀ v M)`, then the
linear map `(dT, dy) ↦ dT • v + (M - 1) *ᵥ (j₀.insertNth 0 dy)` is a `ContinuousLinearEquiv`
`(ℝ × Vec m) ≃L[ℝ] Vec (m + 1)`. -/
noncomputable def sectionPeriodDerivCLE {m : ℕ} (j₀ : Fin (m + 1)) (v : Vec (m + 1))
    (hv : v j₀ ≠ 0) (M : Mat (m + 1)) (hMv : M.mulVec v = v)
    (hA : NoUnitCircleEigenvalue (reducedMonodromy j₀ v M)) :
    (ℝ × Vec m) ≃L[ℝ] Vec (m + 1) := by
  let L : (ℝ × Vec m) →ₗ[ℝ] Vec (m + 1) :=
    { toFun := fun q => q.1 • v + (M - 1).mulVec (j₀.insertNth (α := fun _ => ℝ) 0 q.2)
      map_add' := fun x y => by
        have hins : j₀.insertNth (α := fun _ => ℝ) (0 : ℝ) (x.2 + y.2) =
            j₀.insertNth (α := fun _ => ℝ) 0 x.2 + j₀.insertNth (α := fun _ => ℝ) 0 y.2 := by
          funext i
          refine j₀.succAboveCases ?_ ?_ i
          · simp
          · intro a; simp
        simp only [Prod.fst_add, Prod.snd_add, add_smul, hins, Matrix.mulVec_add]
        abel
      map_smul' := fun c x => by
        have hins : j₀.insertNth (α := fun _ => ℝ) (0 : ℝ) (c • x.2) =
            c • j₀.insertNth (α := fun _ => ℝ) 0 x.2 := by
          funext i
          refine j₀.succAboveCases ?_ ?_ i
          · simp
          · intro a; simp
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add,
          mul_smul, hins, Matrix.mulVec_smul] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dT, dy⟩ h0
    have hSinv := congrArg (sectionBasisInv j₀ v).mulVec h0
    change (sectionBasisInv j₀ v).mulVec
      (dT • v + (M - 1).mulVec (j₀.insertNth (α := fun _ => ℝ) 0 dy)) =
      (sectionBasisInv j₀ v).mulVec 0 at hSinv
    rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_smul] at hSinv
    have hSinv_v : (sectionBasisInv j₀ v).mulVec v = Pi.single j₀ 1 := by
      conv_lhs => arg 2; rw [← sectionBasis_mulVec_single_same j₀ v]
      rw [Matrix.mulVec_mulVec, sectionBasisInv_mul_sectionBasis j₀ v hv, Matrix.one_mulVec]
    have hSinv_M : (sectionBasisInv j₀ v).mulVec ((M - 1).mulVec (j₀.insertNth (α := fun _ => ℝ) 0 dy)) =
        (sectionBasisInv j₀ v * M * sectionBasis j₀ v - 1).mulVec (j₀.insertNth (α := fun _ => ℝ) 0 dy) := by
      calc (sectionBasisInv j₀ v).mulVec ((M - 1).mulVec (j₀.insertNth (α := fun _ => ℝ) 0 dy))
          = (sectionBasisInv j₀ v).mulVec ((M - 1).mulVec
              ((sectionBasis j₀ v).mulVec (j₀.insertNth (α := fun _ => ℝ) 0 dy))) := by
              rw [sectionBasis_mulVec_insertNth_zero]
        _ = (sectionBasisInv j₀ v * (M - 1) * sectionBasis j₀ v).mulVec
              (j₀.insertNth (α := fun _ => ℝ) 0 dy) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (sectionBasisInv j₀ v * M * sectionBasis j₀ v - 1).mulVec
              (j₀.insertNth (α := fun _ => ℝ) 0 dy) := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
                sectionBasisInv_mul_sectionBasis j₀ v hv]
    rw [hSinv_v, hSinv_M] at hSinv
    obtain ⟨_, hcol0, hblk⟩ := sectionBasisInv_mul_monodromy_mul_sectionBasis_apply j₀ v hv M hMv
    have hdy_eig : (reducedMonodromy j₀ v M).mulVec dy = dy := by
      funext a
      have ha := congrFun hSinv (j₀.succAbove a)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.succAbove_ne j₀ a),
        mul_zero, zero_add, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
        Matrix.one_apply] at ha
      rw [Fin.sum_univ_succAbove _ j₀] at ha
      simp only [Fin.insertNth_apply_same, mul_zero, zero_add, Fin.insertNth_apply_succAbove,
        hblk] at ha
      have hsum : (∑ b : Fin m, (reducedMonodromy j₀ v M a b -
          if j₀.succAbove a = j₀.succAbove b then 1 else 0) * dy b) =
          (∑ b : Fin m, reducedMonodromy j₀ v M a b * dy b) - dy a := by
        simp only [sub_mul, Finset.sum_sub_distrib, Fin.succAbove_right_inj, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hsum] at ha
      exact sub_eq_zero.mp ha
    have hdy0 : dy = 0 := by
      by_contra hne
      let w : Fin m → ℂ := fun a => (dy a : ℂ)
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hne
        funext a
        exact Complex.ofReal_eq_zero.mp (congrFun hw0 a)
      have hw_mul : ((reducedMonodromy j₀ v M).map (algebraMap ℝ ℂ)).mulVec w = (1 : ℂ) • w := by
        funext a
        have := congrArg (fun r : ℝ => (r : ℂ)) (congrFun hdy_eig a)
        simpa [w, Matrix.mulVec, dotProduct] using this
      exact (noUnitCircleEigenvalue_iff_no_eigenvector _).mp hA 1 w (by simp) hw_ne hw_mul
    subst hdy0
    have h0' : dT • v = 0 := by
      simpa [L] using h0
    have hdT0 : dT = 0 := by
      have := congrFun h0' j₀
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
      exact this.resolve_right hv
    exact Prod.ext hdT0 rfl
  have hfinrank : Module.finrank ℝ (ℝ × Vec m) = Module.finrank ℝ (Vec (m + 1)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, Module.finrank_fin_fun]
    omega
  have hbij : Function.Bijective L :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩
  exact (LinearEquiv.ofBijective L hbij).toContinuousLinearEquiv

@[simp]
theorem sectionPeriodDerivCLE_apply {m : ℕ} (j₀ : Fin (m + 1)) (v : Vec (m + 1))
    (hv : v j₀ ≠ 0) (M : Mat (m + 1)) (hMv : M.mulVec v = v)
    (hA : NoUnitCircleEigenvalue (reducedMonodromy j₀ v M)) (q : ℝ × Vec m) :
    sectionPeriodDerivCLE j₀ v hv M hMv hA q = q.1 • v + (M - 1).mulVec (j₀.insertNth 0 q.2) := rfl

end BanajiCRN
