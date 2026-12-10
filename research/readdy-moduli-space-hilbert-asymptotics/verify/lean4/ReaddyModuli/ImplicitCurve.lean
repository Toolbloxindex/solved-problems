import ReaddyModuli.KeelRecursion
import ReaddyModuli.ExpPoly
import ReaddyModuli.FormalLagrange
import ReaddyModuli.QuasilinearPDE
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic

namespace ReaddyModuli

open Finset PowerSeries

/-! ## General Formal Power Series Calculus over `ℚ`-Algebras -/

section PowerSeriesCalculus

variable {A : Type*} [CommRing A] [Algebra ℚ A]

omit [Algebra ℚ A] in
private theorem coeff_zero_X_mul_gen (f : PowerSeries A) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X, zero_mul]

omit [Algebra ℚ A] in
private theorem constantCoeff_map_gen {B : Type*} [CommRing B] (φ : A →+* B) (f : PowerSeries A) :
    PowerSeries.constantCoeff (PowerSeries.map φ f) = φ (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

omit [Algebra ℚ A] in
private theorem ps_derivative_mul (f g : PowerSeries A) :
    PowerSeries.derivative A (f * g) =
      f * PowerSeries.derivative A g + g * PowerSeries.derivative A f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

/-- If two power series over a `ℚ`-algebra have equal derivatives and constant terms, they are equal. -/
theorem ps_eq_of_deriv_eq {f g : PowerSeries A}
    (hd : PowerSeries.derivative A f = PowerSeries.derivative A g)
    (hc : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hc]
  | succ m =>
    have h := congrArg (PowerSeries.coeff m) hd
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at h
    have hinv : ((m : A) + 1) * algebraMap ℚ A (1 / ((m : ℚ) + 1)) = 1 := by
      have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hcast : ((m : A) + 1) = algebraMap ℚ A ((m : ℚ) + 1) := by simp
      rw [hcast, ← map_mul, mul_one_div_cancel hm, map_one]
    calc
      PowerSeries.coeff (m + 1) f
        = PowerSeries.coeff (m + 1) f * (((m : A) + 1) * algebraMap ℚ A (1 / ((m : ℚ) + 1))) := by
            rw [hinv, mul_one]
      _ = (PowerSeries.coeff (m + 1) f * ((m : A) + 1)) * algebraMap ℚ A (1 / ((m : ℚ) + 1)) := by
            rw [mul_assoc]
      _ = (PowerSeries.coeff (m + 1) g * ((m : A) + 1)) * algebraMap ℚ A (1 / ((m : ℚ) + 1)) := by
            rw [h]
      _ = PowerSeries.coeff (m + 1) g * (((m : A) + 1) * algebraMap ℚ A (1 / ((m : ℚ) + 1))) := by
            rw [mul_assoc]
      _ = PowerSeries.coeff (m + 1) g := by rw [hinv, mul_one]

/-- Alternating geometric series `∑_{n ≥ 0} (-1)^n X^n = 1/(1 + X)`. -/
noncomputable def geomAlt (A : Type*) [CommRing A] [Algebra ℚ A] : PowerSeries A :=
  PowerSeries.mk fun n => algebraMap ℚ A ((-1 : ℚ) ^ n)

theorem one_add_X_mul_geomAlt :
    (1 + PowerSeries.X : PowerSeries A) * geomAlt A = 1 := by
  ext n
  rw [add_mul, one_mul, map_add]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul_gen, add_zero]
    simp [geomAlt]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp [geomAlt, PowerSeries.coeff_one, pow_succ]

theorem derivative_exp_subst {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.derivative A ((PowerSeries.exp A).subst f) =
      (PowerSeries.exp A).subst f * PowerSeries.derivative A f := by
  have hhs : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf
  rw [PowerSeries.derivative_subst hhs, PowerSeries.derivative_exp]

theorem constantCoeff_exp_subst {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.constantCoeff ((PowerSeries.exp A).subst f) = 1 := by
  have hhs : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hhs]
  rw [finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_exp]
  · intro d hd
    cases d with
    | zero => exact absurd rfl hd
    | succ k =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hf, zero_pow (Nat.succ_ne_zero k),
        smul_zero]

theorem derivative_logOf_mul {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1) :
    f * PowerSeries.derivative A (PowerSeries.logOf f) = PowerSeries.derivative A f := by
  have hf1 : PowerSeries.constantCoeff (f - 1) = 0 := by rw [map_sub, map_one, hf, sub_self]
  have hhs : PowerSeries.HasSubst (f - 1) := PowerSeries.HasSubst.of_constantCoeff_zero' hf1
  have h1 : f * (geomAlt A).subst (f - 1) = 1 := by
    have hsub := congrArg (PowerSeries.substAlgHom (R := A) hhs) (one_add_X_mul_geomAlt (A := A))
    rw [map_mul, map_add, map_one, PowerSeries.substAlgHom_X, add_sub_cancel,
      PowerSeries.coe_substAlgHom hhs] at hsub
    exact hsub
  rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hhs, PowerSeries.deriv_log]
  change f * ((geomAlt A).subst (f - 1) * PowerSeries.derivative A (f - 1)) =
    PowerSeries.derivative A f
  rw [← mul_assoc, h1, one_mul, map_sub, PowerSeries.derivative_one, sub_zero]

omit [Algebra ℚ A] in
private theorem cancel_isUnit_left {f x y : PowerSeries A} (hu : IsUnit f) (h : f * x = f * y) :
    x = y := by
  rcases hu with ⟨u, rfl⟩
  have h1 := congrArg (fun z => (u⁻¹ : (PowerSeries A)ˣ).val * z) h
  simpa [mul_assoc] using h1

theorem logOf_mul {f g : PowerSeries A}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.logOf (f * g) = PowerSeries.logOf f + PowerSeries.logOf g := by
  have hfg : PowerSeries.constantCoeff (f * g) = 1 := by rw [map_mul, hf, hg, mul_one]
  have hunit : IsUnit (f * g) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hfg]; exact isUnit_one)
  apply ps_eq_of_deriv_eq
  · apply cancel_isUnit_left hunit
    rw [derivative_logOf_mul hfg, map_add, mul_add]
    have h1 : f * g * PowerSeries.derivative A (PowerSeries.logOf f) =
        g * PowerSeries.derivative A f := by
      calc
        f * g * PowerSeries.derivative A (PowerSeries.logOf f)
          = g * (f * PowerSeries.derivative A (PowerSeries.logOf f)) := by ring
        _ = g * PowerSeries.derivative A f := by rw [derivative_logOf_mul hf]
    have h2 : f * g * PowerSeries.derivative A (PowerSeries.logOf g) =
        f * PowerSeries.derivative A g := by
      rw [mul_assoc, derivative_logOf_mul hg]
    rw [h1, h2, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  · rw [map_add, PowerSeries.constantCoeff_logOf hfg, PowerSeries.constantCoeff_logOf hf,
      PowerSeries.constantCoeff_logOf hg, add_zero]

theorem exp_subst_neg_mul {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 0) :
    (PowerSeries.exp A).subst f * (PowerSeries.exp A).subst (-f) = 1 := by
  have hfn : PowerSeries.constantCoeff (-f) = 0 := by rw [map_neg, hf, neg_zero]
  apply ps_eq_of_deriv_eq
  · rw [Derivation.leibniz, PowerSeries.derivative_one, derivative_exp_subst hf,
      derivative_exp_subst hfn, map_neg]
    simp only [smul_eq_mul]
    ring
  · rw [map_mul, map_one, constantCoeff_exp_subst hf, constantCoeff_exp_subst hfn, mul_one]

theorem exp_subst_add {f g : PowerSeries A}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp A).subst (f + g) =
      (PowerSeries.exp A).subst f * (PowerSeries.exp A).subst g := by
  have hfg : PowerSeries.constantCoeff (f + g) = 0 := by rw [map_add, hf, hg, add_zero]
  have hfgn : PowerSeries.constantCoeff (-(f + g)) = 0 := by rw [map_neg, hfg, neg_zero]
  have hprod :
      ((PowerSeries.exp A).subst f * (PowerSeries.exp A).subst g) *
        (PowerSeries.exp A).subst (-(f + g)) = 1 := by
    apply ps_eq_of_deriv_eq
    · rw [Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_one,
        derivative_exp_subst hf, derivative_exp_subst hg, derivative_exp_subst hfgn, map_neg,
        map_add]
      simp only [smul_eq_mul]
      ring
    · rw [map_mul, map_mul, map_one, constantCoeff_exp_subst hf, constantCoeff_exp_subst hg,
        constantCoeff_exp_subst hfgn, mul_one, mul_one]
  calc
    (PowerSeries.exp A).subst (f + g)
      = 1 * (PowerSeries.exp A).subst (f + g) := (one_mul _).symm
    _ = (((PowerSeries.exp A).subst f * (PowerSeries.exp A).subst g) *
          (PowerSeries.exp A).subst (-(f + g))) * (PowerSeries.exp A).subst (f + g) := by
          rw [hprod]
    _ = ((PowerSeries.exp A).subst f * (PowerSeries.exp A).subst g) *
          ((PowerSeries.exp A).subst (f + g) * (PowerSeries.exp A).subst (-(f + g))) := by ring
    _ = (PowerSeries.exp A).subst f * (PowerSeries.exp A).subst g := by
          rw [exp_subst_neg_mul hfg, mul_one]

theorem exp_subst_nsmul {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 0) (k : ℕ) :
    (PowerSeries.exp A).subst ((k : ℚ) • f) = ((PowerSeries.exp A).subst f) ^ k := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_smul, pow_zero]
    ext n
    rw [PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp, PowerSeries.coeff_one]
    cases n <;> simp
  | succ k ih =>
    have hkf : PowerSeries.constantCoeff ((k : ℚ) • f) = 0 := by
      rw [Algebra.smul_def, map_mul, hf, mul_zero]
    rw [Nat.cast_succ, add_smul, one_smul, exp_subst_add hkf hf, ih, pow_succ]

theorem logOf_exp_subst {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.logOf ((PowerSeries.exp A).subst f) = f := by
  have he1 : PowerSeries.constantCoeff ((PowerSeries.exp A).subst f) = 1 :=
    constantCoeff_exp_subst hf
  have hunit : IsUnit ((PowerSeries.exp A).subst f) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [he1]; exact isUnit_one)
  apply ps_eq_of_deriv_eq
  · apply cancel_isUnit_left hunit
    rw [derivative_logOf_mul he1, derivative_exp_subst hf]
  · rw [PowerSeries.constantCoeff_logOf he1, hf]

theorem exp_subst_logOf {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1) :
    (PowerSeries.exp A).subst (PowerSeries.logOf f) = f := by
  have hlog0 : PowerSeries.constantCoeff (PowerSeries.logOf f) = 0 :=
    PowerSeries.constantCoeff_logOf hf
  have hunit : IsUnit f :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hf]; exact isUnit_one)
  rcases hunit with ⟨u, hu⟩
  have hprod : (PowerSeries.exp A).subst (PowerSeries.logOf f) * (u⁻¹ : (PowerSeries A)ˣ).val = 1 := by
    apply ps_eq_of_deriv_eq
    · have hdu : f * PowerSeries.derivative A (u⁻¹ : (PowerSeries A)ˣ).val +
          (u⁻¹ : (PowerSeries A)ˣ).val * PowerSeries.derivative A f = 0 := by
        have h0 : PowerSeries.derivative A (f * (u⁻¹ : (PowerSeries A)ˣ).val) = 0 := by
          rw [← hu, Units.mul_inv, PowerSeries.derivative_one]
        simpa [Derivation.leibniz, smul_eq_mul, mul_comm] using h0
      rw [PowerSeries.derivative_one]
      apply cancel_isUnit_left ⟨u, hu⟩
      rw [mul_zero, Derivation.leibniz, derivative_exp_subst hlog0]
      simp only [smul_eq_mul]
      calc
        f * ((PowerSeries.exp A).subst (PowerSeries.logOf f) *
              PowerSeries.derivative A (u⁻¹ : (PowerSeries A)ˣ).val +
            (u⁻¹ : (PowerSeries A)ˣ).val *
              ((PowerSeries.exp A).subst (PowerSeries.logOf f) *
                PowerSeries.derivative A (PowerSeries.logOf f)))
          = (PowerSeries.exp A).subst (PowerSeries.logOf f) *
              (f * PowerSeries.derivative A (u⁻¹ : (PowerSeries A)ˣ).val +
                (u⁻¹ : (PowerSeries A)ˣ).val *
                  (f * PowerSeries.derivative A (PowerSeries.logOf f))) := by ring
        _ = (PowerSeries.exp A).subst (PowerSeries.logOf f) *
              (f * PowerSeries.derivative A (u⁻¹ : (PowerSeries A)ˣ).val +
                (u⁻¹ : (PowerSeries A)ˣ).val * PowerSeries.derivative A f) := by
            rw [derivative_logOf_mul hf]
        _ = 0 := by rw [hdu, mul_zero]
    · rw [map_mul, map_one, constantCoeff_exp_subst hlog0, one_mul]
      have h1 := congrArg PowerSeries.constantCoeff (Units.mul_inv u)
      rw [map_mul, map_one, hu, hf, one_mul] at h1
      exact h1
  calc
    (PowerSeries.exp A).subst (PowerSeries.logOf f)
      = ((PowerSeries.exp A).subst (PowerSeries.logOf f) * (u⁻¹ : (PowerSeries A)ˣ).val) * f := by
          rw [mul_assoc, ← hu, Units.inv_mul, mul_one]
    _ = f := by rw [hprod, one_mul]

omit [Algebra ℚ A] in
theorem coeff_pow_eq_zero_of_lt {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 0) :
    ∀ {k n : ℕ}, n < k → PowerSeries.coeff n (f ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum : ab.1 + ab.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases h1 : ab.1 < k
    · rw [ih h1, zero_mul]
    · have h2 : ab.2 = 0 := by omega
      rw [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, mul_zero]

/-- `PowerSeries.map φ` commutes with `PowerSeries.logOf` for any ring hom between `ℚ`-algebras. -/
theorem ps_map_logOf {B : Type*} [CommRing B] [Algebra ℚ B]
    (φ : A →+* B) {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.map φ (PowerSeries.logOf f) = PowerSeries.logOf (PowerSeries.map φ f) := by
  have hf1 : PowerSeries.constantCoeff (f - 1) = 0 := by rw [map_sub, map_one, hf, sub_self]
  have hmf1 : PowerSeries.constantCoeff (PowerSeries.map φ f - 1) = 0 := by
    rw [map_sub, map_one, constantCoeff_map_gen, hf, map_one, sub_self]
  have hhs1 : PowerSeries.HasSubst (f - 1) := PowerSeries.HasSubst.of_constantCoeff_zero' hf1
  have hhs2 : PowerSeries.HasSubst (PowerSeries.map φ f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hmf1
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_map, PowerSeries.logOf_eq, PowerSeries.logOf_eq,
    PowerSeries.coeff_subst' hhs1, PowerSeries.coeff_subst' hhs2]
  rw [finsum_eq_sum_of_support_subset _ (s := range (n + 1)),
    finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [PowerSeries.coeff_log, PowerSeries.coeff_log]
    split_ifs with hd
    · simp
    · rw [smul_eq_mul, smul_eq_mul, map_mul, RingHom.map_rat_algebraMap]
      congr 1
      rw [← PowerSeries.coeff_map, map_pow, map_sub, map_one]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hge; push Not at hge
    exact hd (by rw [coeff_pow_eq_zero_of_lt hmf1 (by omega), smul_zero])
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hge; push Not at hge
    exact hd (by rw [coeff_pow_eq_zero_of_lt hf1 (by omega), smul_zero])

end PowerSeriesCalculus

/-! ## Part A: The Implicit Curve `W^u - u^2 W = A` in `(ℚ[[u]])[[x]]` -/

/-- `W(x, u) = 1 + x + G(x, u)` in `(ℚ[[u]])[[x]]`. -/
noncomputable def WSeries : PowerSeries (PowerSeries ℚ) :=
  1 + PowerSeries.X + GSeries

/-- `A(x, u) = (1 - u)(1 + u + u x)` in `(ℚ[[u]])[[x]]`. -/
noncomputable def ASeries : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.C (1 - PowerSeries.X) *
    (PowerSeries.C (1 + PowerSeries.X) + PowerSeries.C PowerSeries.X * PowerSeries.X)

/-- Formal power `W(x, u)^u := exp(u * log W(x, u))` in `(ℚ[[u]])[[x]]`. -/
noncomputable def powU (W : PowerSeries (PowerSeries ℚ)) : PowerSeries (PowerSeries ℚ) :=
  (PowerSeries.exp (PowerSeries ℚ)).subst (PowerSeries.C PowerSeries.X * PowerSeries.logOf W)

theorem constantCoeff_WSeries : PowerSeries.constantCoeff WSeries = 1 := by
  simp [WSeries]

theorem psDerivX_WSeries : psDerivX WSeries = 1 + psDerivX GSeries := by
  simp [WSeries, psDerivX_add, psDerivX_one, psDerivX_X]

theorem psDerivX_ASeries :
    psDerivX ASeries = PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X)) := by
  unfold ASeries
  rw [psDerivX_mul, psDerivX_C, mul_zero, add_zero, psDerivX_add, psDerivX_C, zero_add,
    psDerivX_mul, psDerivX_C, mul_zero, add_zero, psDerivX_X, mul_one, ← map_mul]
  congr 1
  ring

theorem constantCoeff_ASeries :
    PowerSeries.constantCoeff ASeries = 1 - PowerSeries.X ^ 2 := by
  simp only [ASeries, map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    mul_zero, add_zero]
  ring

/-- Implicit algebraic-exponential curve `W^u - u^2 W = (1 - u)(1 + u + u x)` in `(ℚ[[u]])[[x]]`. -/
theorem implicit_curve :
    powU WSeries - PowerSeries.C (PowerSeries.X ^ 2) * WSeries = ASeries := by
  set Φ : PowerSeries (PowerSeries ℚ) :=
    powU WSeries - PowerSeries.C (PowerSeries.X ^ 2) * WSeries - ASeries
  have hlog0 : PowerSeries.constantCoeff (PowerSeries.logOf WSeries) = 0 :=
    PowerSeries.constantCoeff_logOf constantCoeff_WSeries
  have harg0 : PowerSeries.constantCoeff (PowerSeries.C PowerSeries.X * PowerSeries.logOf WSeries) = 0 := by
    rw [map_mul, hlog0, mul_zero]
  have hpowU_const : PowerSeries.constantCoeff (powU WSeries) = 1 :=
    constantCoeff_exp_subst harg0
  have hΦ_const : PowerSeries.constantCoeff Φ = 0 := by
    dsimp only [Φ]
    rw [map_sub, map_sub, map_mul, hpowU_const, PowerSeries.constantCoeff_C, constantCoeff_WSeries,
      mul_one, constantCoeff_ASeries]
    ring
  have hW_powU :
      WSeries * psDerivX (powU WSeries) =
        PowerSeries.C PowerSeries.X * powU WSeries * psDerivX WSeries := by
    unfold powU psDerivX
    rw [derivative_exp_subst harg0]
    have hleib : PowerSeries.derivative (PowerSeries ℚ)
        (PowerSeries.C PowerSeries.X * PowerSeries.logOf WSeries) =
        PowerSeries.C PowerSeries.X * PowerSeries.derivative (PowerSeries ℚ) (PowerSeries.logOf WSeries) := by
      have h1 := psDerivX_mul (PowerSeries.C PowerSeries.X) (PowerSeries.logOf WSeries)
      rw [psDerivX_C, mul_zero, add_zero] at h1
      exact h1
    rw [hleib]
    calc
      WSeries * ((PowerSeries.exp (PowerSeries ℚ)).subst
          (PowerSeries.C PowerSeries.X * PowerSeries.logOf WSeries) *
          (PowerSeries.C PowerSeries.X *
            PowerSeries.derivative (PowerSeries ℚ) (PowerSeries.logOf WSeries)))
        = PowerSeries.C PowerSeries.X *
            (PowerSeries.exp (PowerSeries ℚ)).subst
              (PowerSeries.C PowerSeries.X * PowerSeries.logOf WSeries) *
            (WSeries * PowerSeries.derivative (PowerSeries ℚ) (PowerSeries.logOf WSeries)) := by ring
      _ = PowerSeries.C PowerSeries.X *
            (PowerSeries.exp (PowerSeries ℚ)).subst
              (PowerSeries.C PowerSeries.X * PowerSeries.logOf WSeries) *
            PowerSeries.derivative (PowerSeries ℚ) WSeries := by
          rw [derivative_logOf_mul constantCoeff_WSeries]
  have hode : WSeries * psDerivX Φ = PowerSeries.C PowerSeries.X * Φ * psDerivX WSeries := by
    have hpowU_eq : powU WSeries = Φ + PowerSeries.C (PowerSeries.X ^ 2) * WSeries + ASeries := by
      dsimp only [Φ]; ring
    have hΦ_deriv : psDerivX Φ = psDerivX (powU WSeries) -
        PowerSeries.C (PowerSeries.X ^ 2) * psDerivX WSeries -
        PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X)) := by
      dsimp only [Φ]
      rw [psDerivX_sub, psDerivX_sub, psDerivX_mul, psDerivX_C, mul_zero, add_zero, psDerivX_ASeries]
    have hpde := quasilinear_pde
    have hbrack :
        psDerivX WSeries * (ASeries - PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X)) * WSeries) -
          PowerSeries.C (1 - PowerSeries.X) * WSeries = 0 := by
      have hA_sub :
          ASeries - PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X)) * WSeries =
            PowerSeries.C (1 - PowerSeries.X) * (1 - PowerSeries.C PowerSeries.X * GSeries) := by
        unfold ASeries WSeries
        simp only [map_mul, map_sub, map_add, map_one]
        ring
      rw [hA_sub, psDerivX_WSeries]
      unfold WSeries
      have hfactor :
          (1 + psDerivX GSeries) *
              (PowerSeries.C (1 - PowerSeries.X) * (1 - PowerSeries.C PowerSeries.X * GSeries)) -
            PowerSeries.C (1 - PowerSeries.X) * (1 + PowerSeries.X + GSeries) =
          PowerSeries.C (1 - PowerSeries.X) *
            ((1 - PowerSeries.C PowerSeries.X * GSeries) * psDerivX GSeries -
              (PowerSeries.X + PowerSeries.C (1 + PowerSeries.X) * GSeries)) := by
        simp only [map_add, map_sub, map_one]
        ring
      rw [hfactor, hpde, sub_self, mul_zero]
    rw [hΦ_deriv, mul_sub, mul_sub, hW_powU, hpowU_eq]
    have halg :
        PowerSeries.C PowerSeries.X *
            (Φ + PowerSeries.C (PowerSeries.X ^ 2) * WSeries + ASeries) * psDerivX WSeries -
          WSeries * (PowerSeries.C (PowerSeries.X ^ 2) * psDerivX WSeries) -
          WSeries * PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X)) =
        PowerSeries.C PowerSeries.X * Φ * psDerivX WSeries +
          PowerSeries.C PowerSeries.X *
            (psDerivX WSeries *
                (ASeries - PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X)) * WSeries) -
              PowerSeries.C (1 - PowerSeries.X) * WSeries) := by
      simp only [map_mul, map_sub, map_one, map_pow]
      ring
    rw [halg, hbrack, mul_zero, add_zero]
  have hΦ_zero : Φ = 0 := by
    apply PowerSeries.ext; intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hΦ_const, map_zero]
      | succ m =>
        have h := congrArg (PowerSeries.coeff m) hode
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at h
        have hR : ∑ p ∈ antidiagonal m,
            PowerSeries.coeff p.1 (PowerSeries.C PowerSeries.X * Φ) *
              PowerSeries.coeff p.2 (psDerivX WSeries) = 0 := by
          refine Finset.sum_eq_zero fun ab hab => ?_
          have h1 : ab.1 ≤ m := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab; omega
          rw [PowerSeries.coeff_C_mul, ih ab.1 (Nat.lt_succ_of_le h1), map_zero, mul_zero, zero_mul]
        have hL : ∑ p ∈ antidiagonal m,
            PowerSeries.coeff p.1 WSeries * PowerSeries.coeff p.2 (psDerivX Φ) =
            PowerSeries.coeff (m + 1) Φ * ((m : PowerSeries ℚ) + 1) := by
          rw [Finset.sum_eq_single (0, m)]
          · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_WSeries, one_mul,
              coeff_psDerivX]
          · intro ab hab hne
            have hsum : ab.1 + ab.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            have h2 : ab.2 < m := by
              by_contra hge
              have : ab.2 = m := by omega
              have : ab.1 = 0 := by omega
              exact hne (Prod.ext ‹ab.1 = 0› ‹ab.2 = m›)
            rw [coeff_psDerivX, ih (ab.2 + 1) (by omega), map_zero, zero_mul, mul_zero]
          · intro hnot
            exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)) hnot
        rw [hL, hR] at h
        have hinv : ((m : PowerSeries ℚ) + 1) * PowerSeries.C (1 / ((m : ℚ) + 1)) = 1 := by
          have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
          have hcast : ((m : PowerSeries ℚ) + 1) = PowerSeries.C ((m : ℚ) + 1) := by simp
          rw [hcast, ← map_mul, mul_one_div_cancel hm, map_one]
        rw [map_zero]
        calc
          PowerSeries.coeff (m + 1) Φ
            = PowerSeries.coeff (m + 1) Φ *
                (((m : PowerSeries ℚ) + 1) * PowerSeries.C (1 / ((m : ℚ) + 1))) := by
                rw [hinv, mul_one]
          _ = (PowerSeries.coeff (m + 1) Φ * ((m : PowerSeries ℚ) + 1)) *
                PowerSeries.C (1 / ((m : ℚ) + 1)) := by rw [mul_assoc]
          _ = 0 := by rw [h, zero_mul]
  exact sub_eq_zero.mp hΦ_zero

/-! ## Part B: Homogenized Lagrange Inversion in `(ℚ[u])[[z]]` -/

/-- Homogenized binomial series `Ψ_{u, t}(z) = ∑_{n ≥ 0} (∏_{r=0}^{n-1} (t - r u)) z^n / n!`
    in `(ℚ[u])[[z]]` (zero negative powers of `u`). -/
noncomputable def psiUt (t : ℕ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n =>
    ((n.factorial : ℚ)⁻¹) •
      ∏ r ∈ range n, (Polynomial.C (t : ℚ) - Polynomial.C (r : ℚ) * Polynomial.X)

/-- `Ψ_u(z) := Ψ_{u, 1}(z) = (1 + u z)^{1/u}` in `(ℚ[u])[[z]]`. -/
noncomputable def psiU : PowerSeries (Polynomial ℚ) :=
  psiUt 1

@[simp]
theorem constantCoeff_psiUt (t : ℕ) : PowerSeries.constantCoeff (psiUt t) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [psiUt]

@[simp]
theorem constantCoeff_psiU : PowerSeries.constantCoeff psiU = 1 :=
  constantCoeff_psiUt 1

theorem ode_psiUt (t : ℕ) :
    (1 + PowerSeries.C Polynomial.X * PowerSeries.X) *
      PowerSeries.derivative (Polynomial ℚ) (psiUt t) =
      PowerSeries.C (Polynomial.C (t : ℚ)) * psiUt t := by
  apply PowerSeries.ext; intro n
  rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative]
  have h1 :
      PowerSeries.coeff (n + 1) (psiUt t) * ((n : Polynomial ℚ) + 1) =
        ((n.factorial : ℚ)⁻¹) •
          ((Polynomial.C (t : ℚ) - Polynomial.C (n : ℚ) * Polynomial.X) *
            ∏ r ∈ range n, (Polynomial.C (t : ℚ) - Polynomial.C (r : ℚ) * Polynomial.X)) := by
    simp only [psiUt, PowerSeries.coeff_mk, Finset.prod_range_succ, Nat.factorial_succ,
      Nat.cast_mul, mul_inv_rev]
    have hcast : ((n : Polynomial ℚ) + 1) = Polynomial.C ((n : ℚ) + 1) := by simp
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    rw [hcast, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
    have hc : Polynomial.C ((n.factorial : ℚ)⁻¹ * ((n : ℚ) + 1)⁻¹) * Polynomial.C ((n : ℚ) + 1) =
        Polynomial.C ((n.factorial : ℚ)⁻¹) := by
      rw [← map_mul]; congr 1; field_simp
    calc
      Polynomial.C ((n.factorial : ℚ)⁻¹ * ((n + 1 : ℕ) : ℚ)⁻¹) *
          ((∏ r ∈ range n, (Polynomial.C (t : ℚ) - Polynomial.C (r : ℚ) * Polynomial.X)) *
            (Polynomial.C (t : ℚ) - Polynomial.C (n : ℚ) * Polynomial.X)) *
          Polynomial.C ((n : ℚ) + 1)
        = (Polynomial.C ((n.factorial : ℚ)⁻¹ * ((n : ℚ) + 1)⁻¹) * Polynomial.C ((n : ℚ) + 1)) *
            ((Polynomial.C (t : ℚ) - Polynomial.C (n : ℚ) * Polynomial.X) *
              ∏ r ∈ range n, (Polynomial.C (t : ℚ) - Polynomial.C (r : ℚ) * Polynomial.X)) := by
          push_cast; ring
      _ = _ := by rw [hc]
  have h2 :
      Polynomial.X * PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative (Polynomial ℚ) (psiUt t)) =
        ((n.factorial : ℚ)⁻¹) •
          ((Polynomial.C (n : ℚ) * Polynomial.X) *
            ∏ r ∈ range n, (Polynomial.C (t : ℚ) - Polynomial.C (r : ℚ) * Polynomial.X)) := by
    cases n with
    | zero =>
      rw [coeff_zero_X_mul_gen, mul_zero]
      simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [psiUt, PowerSeries.coeff_mk, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
      have hcast : ((m : Polynomial ℚ) + 1) = Polynomial.C ((m : ℚ) + 1) := by simp
      have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
      rw [hcast, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
      have hc : Polynomial.C ((m.factorial : ℚ)⁻¹ * ((m : ℚ) + 1)⁻¹) * Polynomial.C ((m : ℚ) + 1) =
          Polynomial.C ((m.factorial : ℚ)⁻¹) := by
        rw [← map_mul]; congr 1; field_simp
      calc
        Polynomial.X * (Polynomial.C ((m.factorial : ℚ)⁻¹ * ((m + 1 : ℕ) : ℚ)⁻¹) *
            (∏ r ∈ range (m + 1), (Polynomial.C (t : ℚ) - Polynomial.C (r : ℚ) * Polynomial.X)) *
            Polynomial.C ((m : ℚ) + 1))
          = (Polynomial.C ((m.factorial : ℚ)⁻¹ * ((m : ℚ) + 1)⁻¹) * Polynomial.C ((m : ℚ) + 1)) *
              (Polynomial.X *
                ∏ r ∈ range (m + 1), (Polynomial.C (t : ℚ) - Polynomial.C (r : ℚ) * Polynomial.X)) := by
            push_cast; ring
        _ = Polynomial.C ((m.factorial : ℚ)⁻¹) *
              (Polynomial.X *
                ∏ r ∈ range (m + 1), (Polynomial.C (t : ℚ) - Polynomial.C (r : ℚ) * Polynomial.X)) := by
            rw [hc]
        _ = Polynomial.C ((m.factorial : ℚ)⁻¹ * ((m + 1 : ℕ) : ℚ)⁻¹) *
              (Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.X *
                ∏ r ∈ range (m + 1), (Polynomial.C (t : ℚ) - Polynomial.C (r : ℚ) * Polynomial.X)) := by
            rw [← hc]; push_cast; ring
  rw [h1, h2]
  simp only [psiUt, PowerSeries.coeff_mk, Polynomial.smul_eq_C_mul]
  ring

private theorem linear_ode_unique_polyU {t : ℕ} {F H : PowerSeries (Polynomial ℚ)}
    (hF : (1 + PowerSeries.C Polynomial.X * PowerSeries.X) *
      PowerSeries.derivative (Polynomial ℚ) F = PowerSeries.C (Polynomial.C (t : ℚ)) * F)
    (hH : (1 + PowerSeries.C Polynomial.X * PowerSeries.X) *
      PowerSeries.derivative (Polynomial ℚ) H = PowerSeries.C (Polynomial.C (t : ℚ)) * H)
    (hc : PowerSeries.constantCoeff F = PowerSeries.constantCoeff H) :
    F = H := by
  have hdiff : (1 + PowerSeries.C Polynomial.X * PowerSeries.X) *
      PowerSeries.derivative (Polynomial ℚ) (F - H) =
      PowerSeries.C (Polynomial.C (t : ℚ)) * (F - H) := by
    rw [map_sub, mul_sub, mul_sub, hF, hH]
  have hconst : PowerSeries.constantCoeff (F - H) = 0 := by rw [map_sub, hc, sub_self]
  suffices h0 : F - H = 0 from sub_eq_zero.mp h0
  apply PowerSeries.ext; intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hconst, map_zero]
    | succ m =>
      have h := congrArg (PowerSeries.coeff m) hdiff
      rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_derivative] at h
      have hR : PowerSeries.coeff m (F - H) = 0 := by
        simpa using ih m (Nat.lt_succ_self m)
      have hX : PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative (Polynomial ℚ) (F - H)) = 0 := by
        cases m with
        | zero => exact coeff_zero_X_mul_gen _
        | succ k =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
          have hk : PowerSeries.coeff (k + 1) (F - H) = 0 := by
            simpa using ih (k + 1) (Nat.lt_succ_self (k + 1))
          rw [hk, zero_mul]
      rw [hX, mul_zero, add_zero, hR, mul_zero] at h
      have hcast : ((m : Polynomial ℚ) + 1) = Polynomial.C ((m : ℚ) + 1) := by simp
      have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
      rw [hcast] at h
      rw [map_zero]
      exact (mul_eq_zero.mp h).resolve_right (Polynomial.C_ne_zero.mpr hm)

theorem psiU_pow (t : ℕ) : psiU ^ t = psiUt t := by
  apply linear_ode_unique_polyU (t := t)
  · induction t with
    | zero =>
      rw [pow_zero, PowerSeries.derivative_one, mul_zero, Nat.cast_zero, map_zero, map_zero,
        zero_mul]
    | succ k ih =>
      rw [pow_succ, ps_derivative_mul]
      have h1 : (1 + PowerSeries.C Polynomial.X * PowerSeries.X) *
          PowerSeries.derivative (Polynomial ℚ) psiU = psiU := by
        have h := ode_psiUt 1
        rw [Nat.cast_one, map_one, map_one, one_mul] at h
        exact h
      calc
        (1 + PowerSeries.C Polynomial.X * PowerSeries.X) *
            (psiU ^ k * PowerSeries.derivative (Polynomial ℚ) psiU +
              psiU * PowerSeries.derivative (Polynomial ℚ) (psiU ^ k))
          = psiU ^ k * ((1 + PowerSeries.C Polynomial.X * PowerSeries.X) *
              PowerSeries.derivative (Polynomial ℚ) psiU) +
            psiU * ((1 + PowerSeries.C Polynomial.X * PowerSeries.X) *
              PowerSeries.derivative (Polynomial ℚ) (psiU ^ k)) := by ring
        _ = psiU ^ k * psiU + psiU * (PowerSeries.C (Polynomial.C (k : ℚ)) * psiU ^ k) := by
              rw [h1, ih]
        _ = PowerSeries.C (Polynomial.C ((k + 1 : ℕ) : ℚ)) * (psiU ^ k * psiU) := by
              rw [Nat.cast_add, Nat.cast_one, map_add, map_one, map_add, map_one]; ring
  · exact ode_psiUt t
  · rw [map_pow, constantCoeff_psiU, one_pow, constantCoeff_psiUt]

/-- Fundamental log identity in `(ℚ[u])[[z]]`: `u * log(Ψ_u(z)) = log(1 + u z)`. -/
theorem mul_logOf_psiU :
    PowerSeries.C Polynomial.X * PowerSeries.logOf psiU =
      PowerSeries.logOf (1 + PowerSeries.C Polynomial.X * PowerSeries.X) := by
  have h1 : PowerSeries.constantCoeff
      (1 + PowerSeries.C Polynomial.X * PowerSeries.X : PowerSeries (Polynomial ℚ)) = 1 := by
    rw [map_add, map_one, map_mul, PowerSeries.constantCoeff_X, mul_zero, add_zero]
  have hunit : IsUnit ((1 + PowerSeries.C Polynomial.X * PowerSeries.X) * psiU) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [map_mul, h1, constantCoeff_psiU, mul_one]; exact isUnit_one)
  apply ps_eq_of_deriv_eq
  · apply cancel_isUnit_left hunit
    have hC0 : PowerSeries.derivative (Polynomial ℚ) (PowerSeries.C Polynomial.X) = 0 := by
      apply PowerSeries.ext; intro n
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n), zero_mul, map_zero]
    rw [ps_derivative_mul, hC0, mul_zero, add_zero]
    have hLHS :
        ((1 + PowerSeries.C Polynomial.X * PowerSeries.X) * psiU) *
          (PowerSeries.C Polynomial.X * PowerSeries.derivative (Polynomial ℚ) (PowerSeries.logOf psiU)) =
        PowerSeries.C Polynomial.X * psiU := by
      calc
        ((1 + PowerSeries.C Polynomial.X * PowerSeries.X) * psiU) *
            (PowerSeries.C Polynomial.X * PowerSeries.derivative (Polynomial ℚ) (PowerSeries.logOf psiU))
          = PowerSeries.C Polynomial.X *
              ((1 + PowerSeries.C Polynomial.X * PowerSeries.X) *
                (psiU * PowerSeries.derivative (Polynomial ℚ) (PowerSeries.logOf psiU))) := by ring
        _ = PowerSeries.C Polynomial.X *
              ((1 + PowerSeries.C Polynomial.X * PowerSeries.X) *
                PowerSeries.derivative (Polynomial ℚ) psiU) := by
              rw [derivative_logOf_mul constantCoeff_psiU]
        _ = PowerSeries.C Polynomial.X * (PowerSeries.C (Polynomial.C (1 : ℚ)) * psiU) := by
              rw [psiU, ode_psiUt 1]; simp only [Nat.cast_one]
        _ = PowerSeries.C Polynomial.X * psiU := by rw [map_one, map_one, one_mul]
    have hRHS :
        ((1 + PowerSeries.C Polynomial.X * PowerSeries.X) * psiU) *
          PowerSeries.derivative (Polynomial ℚ)
            (PowerSeries.logOf (1 + PowerSeries.C Polynomial.X * PowerSeries.X)) =
        PowerSeries.C Polynomial.X * psiU := by
      calc
        ((1 + PowerSeries.C Polynomial.X * PowerSeries.X) * psiU) *
            PowerSeries.derivative (Polynomial ℚ)
              (PowerSeries.logOf (1 + PowerSeries.C Polynomial.X * PowerSeries.X))
          = psiU * ((1 + PowerSeries.C Polynomial.X * PowerSeries.X) *
              PowerSeries.derivative (Polynomial ℚ)
                (PowerSeries.logOf (1 + PowerSeries.C Polynomial.X * PowerSeries.X))) := by ring
        _ = psiU * PowerSeries.derivative (Polynomial ℚ)
              (1 + PowerSeries.C Polynomial.X * PowerSeries.X) := by
              rw [derivative_logOf_mul h1]
        _ = psiU * PowerSeries.C Polynomial.X := by
              rw [map_add, PowerSeries.derivative_one, zero_add, ps_derivative_mul, hC0,
                PowerSeries.derivative_X, mul_one, mul_zero, add_zero]
        _ = PowerSeries.C Polynomial.X * psiU := by ring
    rw [hLHS, hRHS]
  · rw [map_mul, PowerSeries.constantCoeff_logOf constantCoeff_psiU, mul_zero,
      PowerSeries.constantCoeff_logOf h1]

/-- Prefactor polynomial `Φ_t(u) = ∏_{r=1}^{t-2} (1 - (r/t) u)` in `ℚ[u]` (Eq. (19)). -/
noncomputable def PhiPoly (t : ℕ) : Polynomial ℚ :=
  ∏ r ∈ Finset.Ico 1 (t - 1), (1 - Polynomial.C ((r : ℚ) / (t : ℚ)) * Polynomial.X)

/-- Unique Lagrange-inverted series `Z_0 ∈ (ℚ[u])[[z]]` solving `Z_0 = z * Ψ_u(Z_0)`. -/
noncomputable def Z0Series : PowerSeries (Polynomial ℚ) :=
  (formal_lagrange_inversion psiU constantCoeff_psiU).choose

theorem Z0Series_spec :
    PowerSeries.constantCoeff Z0Series = 0 ∧
    Z0Series = PowerSeries.X * psiU.subst Z0Series ∧
    (∀ t : ℕ, 1 ≤ t →
      (t : Polynomial ℚ) * PowerSeries.coeff t Z0Series =
        PowerSeries.coeff (t - 1) (psiU ^ t)) :=
  (formal_lagrange_inversion psiU constantCoeff_psiU).choose_spec.1

theorem coeff_Z0Series (t : ℕ) (ht : 1 ≤ t) :
    PowerSeries.coeff t Z0Series =
      ((t : ℚ) ^ (t - 1) / (t.factorial : ℚ)) • PhiPoly t := by
  have h := Z0Series_spec.2.2 t ht
  rw [psiU_pow t] at h
  simp only [psiUt, PowerSeries.coeff_mk] at h
  have ht0 : (t : ℚ) ≠ 0 := by positivity
  have hcast : (t : Polynomial ℚ) = Polynomial.C (t : ℚ) := by simp
  have hprod :
      ∏ r ∈ range (t - 1), (Polynomial.C (t : ℚ) - Polynomial.C (r : ℚ) * Polynomial.X) =
        ((t : ℚ) ^ (t - 1)) • PhiPoly t := by
    cases t with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        simp [PhiPoly]
      | succ k =>
        have hrange : range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
          ext r
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        have h0not : (0 : ℕ) ∉ Finset.Ico 1 (k + 1) := by simp
        change ∏ r ∈ range (k + 1),
            (Polynomial.C ((k + 2 : ℕ) : ℚ) - Polynomial.C (r : ℚ) * Polynomial.X) =
          (((k + 2 : ℕ) : ℚ) ^ (k + 1)) • PhiPoly (k + 2)
        rw [hrange, Finset.prod_insert h0not]
        simp only [Nat.cast_zero, map_zero, zero_mul, sub_zero]
        unfold PhiPoly
        have hsub : k + 2 - 1 = k + 1 := by omega
        rw [hsub]
        have hfac :
            ∏ r ∈ Finset.Ico 1 (k + 1),
              (Polynomial.C ((k + 2 : ℕ) : ℚ) - Polynomial.C (r : ℚ) * Polynomial.X) =
            ∏ r ∈ Finset.Ico 1 (k + 1),
              (Polynomial.C ((k + 2 : ℕ) : ℚ) *
                (1 - Polynomial.C ((r : ℚ) / ((k + 2 : ℕ) : ℚ)) * Polynomial.X)) := by
          refine Finset.prod_congr rfl fun r _ => ?_
          have hnz : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
          rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hnz]
        rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
          show k + 1 - 1 = k by omega, ← map_pow]
        rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, ← pow_succ']
  rw [hprod, smul_smul, hcast] at h
  have hmul := congrArg (fun P => Polynomial.C ((t : ℚ)⁻¹) * P) h
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ht0, map_one, one_mul] at hmul
  rw [hmul, ← Polynomial.smul_eq_C_mul, smul_smul]
  congr 1
  have htfac : (t.factorial : ℚ) = (t : ℚ) * ((t - 1).factorial : ℚ) := by
    cases t with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  rw [htfac]
  field_simp

/-! ## Part C: Explicit Exponential-Polynomial Formula for `g_j` and `f_j` -/

/-- Logarithmic coefficients `ℓ_m(x) = ((-1)^{m-1} (1 + x)^m - 1) / m` in `ℚ[x]`. -/
noncomputable def ellPoly (m : ℕ) : Polynomial ℚ :=
  if m = 0 then 0
  else ((m : ℚ)⁻¹) • (((-1 : ℚ) ^ (m - 1)) • (1 + Polynomial.X) ^ m - 1)

@[simp]
theorem ellPoly_zero : ellPoly 0 = 0 := by simp [ellPoly]

theorem ellPoly_one : ellPoly 1 = Polynomial.X := by
  simp [ellPoly]

/-- `A(x, u) = (1 - u)(1 + (1 + x) u)` viewed in `(ℚ[x])[[u]]`. -/
noncomputable def A_polyU : PowerSeries (Polynomial ℚ) :=
  (1 - PowerSeries.X) * (1 + PowerSeries.C (1 + Polynomial.X) * PowerSeries.X)

theorem constantCoeff_A_polyU : PowerSeries.constantCoeff A_polyU = 1 := by
  simp [A_polyU]

private theorem logOf_one_sub_X_poly :
    PowerSeries.logOf (1 - PowerSeries.X : PowerSeries (Polynomial ℚ)) =
      PowerSeries.mk fun m => if m = 0 then 0 else Polynomial.C (-(m : ℚ)⁻¹) := by
  have h1 : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries (Polynomial ℚ)) = 1 := by simp
  have hunit : IsUnit (1 - PowerSeries.X : PowerSeries (Polynomial ℚ)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [h1]; exact isUnit_one)
  apply ps_eq_of_deriv_eq
  · apply cancel_isUnit_left hunit
    rw [derivative_logOf_mul h1, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X,
      zero_sub]
    apply PowerSeries.ext; intro n
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative]
    cases n with
    | zero =>
      rw [coeff_zero_X_mul_gen, sub_zero, PowerSeries.coeff_mk]
      simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), neg_zero]
      have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hm2 : m + 1 + 1 ≠ 0 := Nat.succ_ne_zero (m + 1)
      rw [if_neg hm2, if_neg hm1]
      have hcast1 : ((m : Polynomial ℚ) + 1) = Polynomial.C ((m + 1 : ℕ) : ℚ) := by simp
      have hcast2 : (((m + 1 : ℕ) : Polynomial ℚ) + 1) = Polynomial.C ((m + 1 + 1 : ℕ) : ℚ) := by
        simp
      rw [hcast1, hcast2, ← map_mul, ← map_mul, ← map_sub]
      have hq1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hq2 : ((m + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [neg_mul, neg_mul, inv_mul_cancel₀ hq2, inv_mul_cancel₀ hq1, sub_self, map_zero]
  · rw [PowerSeries.constantCoeff_logOf h1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mk, if_pos rfl]

private theorem logOf_one_add_C_mul_X_poly (P : Polynomial ℚ) :
    PowerSeries.logOf (1 + PowerSeries.C P * PowerSeries.X : PowerSeries (Polynomial ℚ)) =
      PowerSeries.mk fun m =>
        if m = 0 then 0 else ((m : ℚ)⁻¹) • (((-1 : ℚ) ^ (m - 1)) • P ^ m) := by
  have h2 : PowerSeries.constantCoeff
      (1 + PowerSeries.C P * PowerSeries.X : PowerSeries (Polynomial ℚ)) = 1 := by simp
  have hunit : IsUnit (1 + PowerSeries.C P * PowerSeries.X : PowerSeries (Polynomial ℚ)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [h2]; exact isUnit_one)
  have hC0 : PowerSeries.derivative (Polynomial ℚ) (PowerSeries.C P) = 0 := by
    apply PowerSeries.ext; intro n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n), zero_mul, map_zero]
  apply ps_eq_of_deriv_eq
  · apply cancel_isUnit_left hunit
    rw [derivative_logOf_mul h2, map_add, PowerSeries.derivative_one, zero_add,
      ps_derivative_mul, hC0, PowerSeries.derivative_X, mul_one, mul_zero, add_zero]
    apply PowerSeries.ext; intro n
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative]
    cases n with
    | zero =>
      rw [coeff_zero_X_mul_gen, mul_zero, add_zero, PowerSeries.coeff_mk, PowerSeries.coeff_zero_C]
      simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero m)]
      have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hm2 : m + 1 + 1 ≠ 0 := Nat.succ_ne_zero (m + 1)
      rw [if_neg hm2, if_neg hm1]
      have hcast1 : ((m : Polynomial ℚ) + 1) = Polynomial.C ((m + 1 : ℕ) : ℚ) := by simp
      have hcast2 : (((m + 1 : ℕ) : Polynomial ℚ) + 1) = Polynomial.C ((m + 1 + 1 : ℕ) : ℚ) := by
        simp
      rw [hcast1, hcast2]
      simp only [Nat.add_sub_cancel, Polynomial.smul_eq_C_mul]
      have hq1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hq2 : ((m + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hk1 : Polynomial.C (((m + 1 + 1 : ℕ) : ℚ)⁻¹) * Polynomial.C ((m + 1 + 1 : ℕ) : ℚ) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hq2, map_one]
      have hk2 : Polynomial.C (((m + 1 : ℕ) : ℚ)⁻¹) * Polynomial.C ((m + 1 : ℕ) : ℚ) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hq1, map_one]
      have hterm1 :
          Polynomial.C (((m + 1 + 1 : ℕ) : ℚ)⁻¹) *
              (Polynomial.C ((-1 : ℚ) ^ (m + 1)) * P ^ (m + 1 + 1)) *
              Polynomial.C ((m + 1 + 1 : ℕ) : ℚ) =
            -(Polynomial.C ((-1 : ℚ) ^ m) * P ^ (m + 1 + 1)) := by
        calc
          Polynomial.C (((m + 1 + 1 : ℕ) : ℚ)⁻¹) *
              (Polynomial.C ((-1 : ℚ) ^ (m + 1)) * P ^ (m + 1 + 1)) *
              Polynomial.C ((m + 1 + 1 : ℕ) : ℚ)
            = (Polynomial.C (((m + 1 + 1 : ℕ) : ℚ)⁻¹) * Polynomial.C ((m + 1 + 1 : ℕ) : ℚ)) *
                (Polynomial.C ((-1 : ℚ) ^ (m + 1)) * P ^ (m + 1 + 1)) := by ring
          _ = Polynomial.C ((-1 : ℚ) ^ m * (-1)) * P ^ (m + 1 + 1) := by
                rw [hk1, one_mul, pow_succ]
          _ = -(Polynomial.C ((-1 : ℚ) ^ m) * P ^ (m + 1 + 1)) := by
                rw [map_mul, map_neg, map_one]; ring
      have hterm2 :
          P * (Polynomial.C (((m + 1 : ℕ) : ℚ)⁻¹) *
              (Polynomial.C ((-1 : ℚ) ^ m) * P ^ (m + 1)) *
              Polynomial.C ((m + 1 : ℕ) : ℚ)) =
            Polynomial.C ((-1 : ℚ) ^ m) * P ^ (m + 1 + 1) := by
        calc
          P * (Polynomial.C (((m + 1 : ℕ) : ℚ)⁻¹) *
              (Polynomial.C ((-1 : ℚ) ^ m) * P ^ (m + 1)) *
              Polynomial.C ((m + 1 : ℕ) : ℚ))
            = (Polynomial.C (((m + 1 : ℕ) : ℚ)⁻¹) * Polynomial.C ((m + 1 : ℕ) : ℚ)) *
                (Polynomial.C ((-1 : ℚ) ^ m) * (P ^ (m + 1) * P)) := by ring
          _ = Polynomial.C ((-1 : ℚ) ^ m) * P ^ (m + 1 + 1) := by
                rw [hk2, one_mul, ← pow_succ]
      rw [hterm1, hterm2, neg_add_cancel]
  · rw [PowerSeries.constantCoeff_logOf h2, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mk, if_pos rfl]

theorem logOf_A_polyU : PowerSeries.logOf A_polyU = PowerSeries.mk ellPoly := by
  have h1 : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries (Polynomial ℚ)) = 1 := by simp
  have h2 : PowerSeries.constantCoeff
      (1 + PowerSeries.C (1 + Polynomial.X) * PowerSeries.X : PowerSeries (Polynomial ℚ)) = 1 := by
    simp
  rw [A_polyU, logOf_mul h1 h2, logOf_one_sub_X_poly, logOf_one_add_C_mul_X_poly (1 + Polynomial.X)]
  apply PowerSeries.ext; intro m
  rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  cases m with
  | zero => simp [ellPoly]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, ellPoly, Polynomial.smul_eq_C_mul]
    rw [map_neg]
    ring

/-- `E_1(x, u) = (1/u) ln A(x, u) - x = ∑_{m ≥ 1} ℓ_{m+1}(x) u^m` in `(ℚ[x])[[u]]`. -/
noncomputable def E1_polyU : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun m => if m = 0 then 0 else ellPoly (m + 1)

@[simp]
theorem constantCoeff_E1_polyU : PowerSeries.constantCoeff E1_polyU = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [E1_polyU]

theorem mul_E1_polyU :
    PowerSeries.C Polynomial.X * PowerSeries.X + PowerSeries.X * E1_polyU =
      PowerSeries.logOf A_polyU := by
  rw [logOf_A_polyU]
  apply PowerSeries.ext; intro m
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  cases m with
  | zero =>
    rw [coeff_zero_X_mul_gen, add_zero]
    simp [ellPoly]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
    cases k with
    | zero =>
      simp [E1_polyU, ellPoly_one]
    | succ r =>
      simp [E1_polyU]

/-- `B(x, u) = exp(E_1(x, u) - ln A(x, u))` in `(ℚ[x])[[u]]`. -/
noncomputable def B_polyU : PowerSeries (Polynomial ℚ) :=
  (PowerSeries.exp (Polynomial ℚ)).subst (E1_polyU - PowerSeries.logOf A_polyU)

theorem constantCoeff_B_polyU : PowerSeries.constantCoeff B_polyU = 1 :=
  constantCoeff_exp_subst (by rw [map_sub, constantCoeff_E1_polyU, PowerSeries.constantCoeff_logOf constantCoeff_A_polyU, sub_self])

/-- `E_t(x, u) = t E_1(x, u) - (t - 1) ln A(x, u)` in `(ℚ[x])[[u]]` (Eq. (19)/(21)). -/
noncomputable def Et_polyU (t : ℕ) : PowerSeries (Polynomial ℚ) :=
  (t : ℚ) • E1_polyU - ((t - 1 : ℕ) : ℚ) • PowerSeries.logOf A_polyU

private theorem coeff_rat_smul_polyU (c : ℚ) (f : PowerSeries (Polynomial ℚ)) (m : ℕ) :
    PowerSeries.coeff m (c • f) = c • PowerSeries.coeff m f :=
  PowerSeries.coeff_smul m f c

private theorem constantCoeff_rat_smul_polyU (c : ℚ) (f : PowerSeries (Polynomial ℚ)) :
    PowerSeries.constantCoeff (c • f) = c • PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_rat_smul_polyU c f 0

@[simp]
theorem constantCoeff_Et_polyU (t : ℕ) : PowerSeries.constantCoeff (Et_polyU t) = 0 := by
  unfold Et_polyU
  rw [map_sub, constantCoeff_rat_smul_polyU, constantCoeff_rat_smul_polyU, constantCoeff_E1_polyU,
    PowerSeries.constantCoeff_logOf constantCoeff_A_polyU, smul_zero, smul_zero, sub_self]

theorem exp_Et_polyU (t : ℕ) (ht : 1 ≤ t) :
    (PowerSeries.exp (Polynomial ℚ)).subst (Et_polyU t) = A_polyU * B_polyU ^ t := by
  have hlog0 : PowerSeries.constantCoeff (PowerSeries.logOf A_polyU) = 0 :=
    PowerSeries.constantCoeff_logOf constantCoeff_A_polyU
  have hdiff0 : PowerSeries.constantCoeff (E1_polyU - PowerSeries.logOf A_polyU) = 0 := by
    rw [map_sub, constantCoeff_E1_polyU, hlog0, sub_self]
  have hsplit : Et_polyU t = PowerSeries.logOf A_polyU +
      (t : ℚ) • (E1_polyU - PowerSeries.logOf A_polyU) := by
    unfold Et_polyU
    rw [smul_sub]
    have ht1 : ((t - 1 : ℕ) : ℚ) = (t : ℚ) - 1 := by
      cases t with
      | zero => omega
      | succ k => simp
    rw [ht1, sub_smul, one_smul]
    abel
  rw [hsplit, exp_subst_add hlog0 (by rw [constantCoeff_rat_smul_polyU, hdiff0, smul_zero]),
    exp_subst_logOf constantCoeff_A_polyU, exp_subst_nsmul hdiff0 t, B_polyU]

theorem coeff_Et_polyU (t m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff m (Et_polyU t) =
      (t : ℚ) • ellPoly (m + 1) - ((t - 1 : ℕ) : ℚ) • ellPoly m := by
  unfold Et_polyU
  rw [map_sub, coeff_rat_smul_polyU, coeff_rat_smul_polyU, logOf_A_polyU, PowerSeries.coeff_mk]
  simp [E1_polyU, Nat.ne_of_gt hm]

/-- Lift a `u`-polynomial `P ∈ ℚ[u]` into `(ℚ[x])[[u]]`. -/
noncomputable def liftU (P : Polynomial ℚ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => Polynomial.C (P.coeff n)

/-- Candidate `u^j`-coefficient of `W(x, u)` in `ExpPoly = (ℚ[x])[Y]`. -/
noncomputable def W_cand_coeff (j : ℕ) : ExpPoly :=
  ∑ t ∈ Finset.Icc 1 (j + 1),
    Polynomial.monomial t
      (((t : ℚ) ^ (t - 1) / (t.factorial : ℚ)) •
        PowerSeries.coeff (j + 1 - t)
          (liftU (PhiPoly t) * (PowerSeries.exp (Polynomial ℚ)).subst (Et_polyU t)))

/-- Candidate exponential polynomial representation of `g_j(x)` for every `j ≥ 0`. -/
noncomputable def g_cand_exp (j : ℕ) : ExpPoly :=
  W_cand_coeff j - if j = 0 then Polynomial.C (1 + Polynomial.X) else 0

/-- Exact `Y^t`-coefficient of `g_cand_exp (s + t - 1)` for `t ≥ 1`. -/
theorem coeff_g_cand_exp (s t : ℕ) (ht : 1 ≤ t) :
    (g_cand_exp (s + t - 1)).coeff t =
      ((t : ℚ) ^ (t - 1) / (t.factorial : ℚ)) •
        PowerSeries.coeff s
          (liftU (PhiPoly t) * (PowerSeries.exp (Polynomial ℚ)).subst (Et_polyU t)) := by
  unfold g_cand_exp W_cand_coeff
  rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
  have hsub0 : (if s + t - 1 = 0 then Polynomial.C (1 + Polynomial.X) else (0 : ExpPoly)).coeff t = 0 := by
    split_ifs
    · rw [Polynomial.coeff_C, if_neg (Nat.ne_of_gt ht)]
    · simp
  rw [hsub0, sub_zero]
  rw [Finset.sum_eq_single t]
  · rw [Polynomial.coeff_monomial, if_pos rfl]
    have hidx : s + t - 1 + 1 - t = s := by omega
    rw [hidx]
  · intro r _ hne
    rw [Polynomial.coeff_monomial, if_neg hne]
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨ht, by omega⟩) hnot

/-! ### Evaluation Bridge `evalUZ : (ℚ[u])[[z]] →+* (ℚ[[x]])[[u]]` -/

/-- Target ring `S = (ℚ[[x]])[[u]]`. -/
private abbrev S_ux := PowerSeries (PowerSeries ℚ)

/-- Canonical `ℚ`-algebra homomorphism sending `u ∈ ℚ[u]` to `X_u ∈ (ℚ[[x]])[[u]]`. -/
private noncomputable def uPolyToS : Polynomial ℚ →+* S_ux :=
  Polynomial.eval₂RingHom (PowerSeries.C.comp PowerSeries.C) PowerSeries.X

private theorem coeff_uPolyToS (P : Polynomial ℚ) (j : ℕ) :
    PowerSeries.coeff j (uPolyToS P) = PowerSeries.C (P.coeff j) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m a =>
    simp only [uPolyToS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      RingHom.comp_apply, Polynomial.coeff_monomial, PowerSeries.coeff_C_mul_X_pow]
    split_ifs with h1 h2
    · subst h1; rfl
    · omega
    · omega
    · simp

private theorem map_polyToPS_liftU (P : Polynomial ℚ) :
    PowerSeries.map polyToPS (liftU P) = uPolyToS P := by
  apply PowerSeries.ext; intro j
  rw [PowerSeries.coeff_map, liftU, PowerSeries.coeff_mk, coeff_uPolyToS]
  simp [polyToPS]

/-- Evaluation map `(ℚ[u])[[z]] → (ℚ[[x]])[[u]]` sending `u ↦ X_u` and `z ↦ tau` (where `tau(0) = 0`). -/
private noncomputable def evalUZ (tau : S_ux) (f : PowerSeries (Polynomial ℚ)) : S_ux :=
  PowerSeries.mk fun j =>
    ∑ t ∈ range (j + 1), PowerSeries.coeff j (uPolyToS (PowerSeries.coeff t f) * tau ^ t)

private theorem coeff_evalUZ_eq_sum {tau : S_ux} (htau : PowerSeries.constantCoeff tau = 0)
    (f : PowerSeries (Polynomial ℚ)) (j N : ℕ) (hN : j ≤ N) :
    PowerSeries.coeff j (evalUZ tau f) =
      ∑ t ∈ range (N + 1), PowerSeries.coeff j (uPolyToS (PowerSeries.coeff t f) * tau ^ t) := by
  simp only [evalUZ, PowerSeries.coeff_mk]
  have hsub : range (j + 1) ⊆ range (N + 1) := Finset.range_mono (Nat.succ_le_succ hN)
  refine Finset.sum_subset hsub fun t _ hnot => ?_
  rw [Finset.mem_range, not_lt] at hnot
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have h2 : ab.2 < t := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab; omega
  rw [coeff_pow_eq_zero_of_lt htau h2, mul_zero]

private theorem evalUZ_add (tau : S_ux) (f g : PowerSeries (Polynomial ℚ)) :
    evalUZ tau (f + g) = evalUZ tau f + evalUZ tau g := by
  apply PowerSeries.ext; intro j
  simp only [evalUZ, PowerSeries.coeff_mk, map_add, add_mul, Finset.sum_add_distrib]

private theorem evalUZ_sub (tau : S_ux) (f g : PowerSeries (Polynomial ℚ)) :
    evalUZ tau (f - g) = evalUZ tau f - evalUZ tau g := by
  apply PowerSeries.ext; intro j
  simp only [evalUZ, PowerSeries.coeff_mk, map_sub, sub_mul, Finset.sum_sub_distrib]

private theorem evalUZ_C (tau : S_ux) (P : Polynomial ℚ) :
    evalUZ tau (PowerSeries.C P) = uPolyToS P := by
  apply PowerSeries.ext; intro j
  simp only [evalUZ, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro t _ ht
    rw [PowerSeries.coeff_C, if_neg ht, map_zero, zero_mul, map_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ j)) hnot

private theorem evalUZ_one (tau : S_ux) : evalUZ tau 1 = 1 := by
  rw [show (1 : PowerSeries (Polynomial ℚ)) = PowerSeries.C 1 from (map_one PowerSeries.C).symm,
    evalUZ_C, map_one]

private theorem evalUZ_X {tau : S_ux} (htau : PowerSeries.constantCoeff tau = 0) :
    evalUZ tau PowerSeries.X = tau := by
  apply PowerSeries.ext; intro j
  rw [coeff_evalUZ_eq_sum htau PowerSeries.X j (max j 1) (le_max_left _ _)]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro t _ ht
    rw [PowerSeries.coeff_X, if_neg ht, map_zero, zero_mul, map_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private theorem evalUZ_mul {tau : S_ux} (htau : PowerSeries.constantCoeff tau = 0)
    (f g : PowerSeries (Polynomial ℚ)) :
    evalUZ tau (f * g) = evalUZ tau f * evalUZ tau g := by
  apply PowerSeries.ext; intro j
  have hR :
      PowerSeries.coeff j (evalUZ tau f * evalUZ tau g) =
      PowerSeries.coeff j
          ((∑ a ∈ range (j + 1), uPolyToS (PowerSeries.coeff a f) * tau ^ a) *
           (∑ b ∈ range (j + 1), uPolyToS (PowerSeries.coeff b g) * tau ^ b)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy => ?_
    have hx : xy.1 ≤ j := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy; omega
    have hy : xy.2 ≤ j := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy; omega
    rw [coeff_evalUZ_eq_sum htau f xy.1 j hx, coeff_evalUZ_eq_sum htau g xy.2 j hy, map_sum, map_sum]
  rw [hR, Finset.sum_mul_sum, map_sum]
  simp_rw [map_sum]
  have hLHS :
      PowerSeries.coeff j (evalUZ tau (f * g)) =
      ∑ t ∈ range (j + 1), ∑ ab ∈ antidiagonal t,
        PowerSeries.coeff j ((uPolyToS (PowerSeries.coeff ab.1 f) * tau ^ ab.1) *
          (uPolyToS (PowerSeries.coeff ab.2 g) * tau ^ ab.2)) := by
    simp only [evalUZ, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfg : uPolyToS (PowerSeries.coeff t (f * g)) * tau ^ t =
        ∑ ab ∈ antidiagonal t,
          (uPolyToS (PowerSeries.coeff ab.1 f) * tau ^ ab.1) *
            (uPolyToS (PowerSeries.coeff ab.2 g) * tau ^ ab.2) := by
      rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hsum : ab.1 + ab.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [map_mul, ← hsum, pow_add]
      ring
    rw [hfg, map_sum]
  rw [hLHS, Finset.sum_sigma']
  have hsub : (range (j + 1) ×ˢ range (j + 1)).filter (fun p => p.1 + p.2 ≤ j) ⊆
      range (j + 1) ×ˢ range (j + 1) := Finset.filter_subset _ _
  have hR_filt :
      ∑ a ∈ range (j + 1), ∑ b ∈ range (j + 1),
        PowerSeries.coeff j ((uPolyToS (PowerSeries.coeff a f) * tau ^ a) *
          (uPolyToS (PowerSeries.coeff b g) * tau ^ b)) =
      ∑ p ∈ (range (j + 1) ×ˢ range (j + 1)).filter (fun p => p.1 + p.2 ≤ j),
        PowerSeries.coeff j ((uPolyToS (PowerSeries.coeff p.1 f) * tau ^ p.1) *
          (uPolyToS (PowerSeries.coeff p.2 g) * tau ^ p.2)) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset hsub fun p hp hnot => ?_
    rw [Finset.mem_filter, not_and, not_le] at hnot
    have hgt : j < p.1 + p.2 := hnot hp
    have hmul : (uPolyToS (PowerSeries.coeff p.1 f) * tau ^ p.1) *
        (uPolyToS (PowerSeries.coeff p.2 g) * tau ^ p.2) =
        (uPolyToS (PowerSeries.coeff p.1 f) * uPolyToS (PowerSeries.coeff p.2 g)) *
          tau ^ (p.1 + p.2) := by rw [pow_add]; ring
    rw [hmul, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv => ?_
    have hv : uv.2 < p.1 + p.2 := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp huv; omega
    rw [coeff_pow_eq_zero_of_lt htau hv, mul_zero]
  rw [hR_filt]
  refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
    have hfst : x₁.1 = x₂.1 := by rw [← hx₁.2, ← hx₂.2, heq]
    exact Sigma.ext hfst (by simp [heq])
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    refine ⟨⟨p.1 + p.2, p⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
    dsimp only
    exact ⟨by omega, rfl⟩
  · intro x _
    rfl

private theorem evalUZ_pow {tau : S_ux} (htau : PowerSeries.constantCoeff tau = 0)
    (f : PowerSeries (Polynomial ℚ)) (k : ℕ) :
    evalUZ tau (f ^ k) = (evalUZ tau f) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, evalUZ_one]
  | succ k ih => rw [pow_succ, pow_succ, evalUZ_mul htau, ih]

private theorem constantCoeff_evalUZ {tau : S_ux}
    (f : PowerSeries (Polynomial ℚ)) :
    PowerSeries.constantCoeff (evalUZ tau f) =
      PowerSeries.C ((PowerSeries.constantCoeff f).coeff 0) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [evalUZ, PowerSeries.coeff_mk, Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one]
  rw [coeff_uPolyToS, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem evalUZ_subst {tau : S_ux} (htau : PowerSeries.constantCoeff tau = 0)
    (F G : PowerSeries (Polynomial ℚ)) (hG : PowerSeries.constantCoeff G = 0) :
    evalUZ tau (F.subst G) = evalUZ (evalUZ tau G) F := by
  have hG_hs : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero' hG
  have hg0 : PowerSeries.constantCoeff (evalUZ tau G) = 0 := by
    rw [constantCoeff_evalUZ, hG, Polynomial.coeff_zero, map_zero]
  apply PowerSeries.ext; intro j
  let P : PowerSeries (Polynomial ℚ) :=
    ∑ t ∈ range (j + 1), PowerSeries.C (PowerSeries.coeff t F) * PowerSeries.X ^ t
  let Q : PowerSeries (Polynomial ℚ) :=
    PowerSeries.mk fun m => PowerSeries.coeff (m + (j + 1)) F
  have hF : F = P + PowerSeries.X ^ (j + 1) * Q := by
    apply PowerSeries.ext; intro k
    rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
    simp_rw [PowerSeries.coeff_C_mul_X_pow]
    by_cases hk : k < j + 1
    · rw [if_neg (by omega), add_zero, Finset.sum_eq_single k]
      · simp
      · intro n _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [if_pos (by omega), PowerSeries.coeff_mk]
      have h0 : ∑ n ∈ range (j + 1), (if k = n then PowerSeries.coeff n F else 0) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [Finset.mem_range] at hn
        simp [show k ≠ n by omega]
      rw [h0, zero_add, Nat.sub_add_cancel (by omega)]
  have hP_eval : evalUZ tau (P.subst G) = evalUZ (evalUZ tau G) P := by
    have hP_subst : P.subst G =
        ∑ t ∈ range (j + 1), PowerSeries.C (PowerSeries.coeff t F) * G ^ t := by
      dsimp only [P]
      rw [← PowerSeries.coe_substAlgHom hG_hs, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, map_pow, PowerSeries.substAlgHom_X]
      congr 1
      rw [PowerSeries.coe_substAlgHom hG_hs]
      exact PowerSeries.subst_C (PowerSeries.coeff t F)
    have hlin : ∀ (s : Finset ℕ) (u : ℕ → PowerSeries (Polynomial ℚ)) (t' : S_ux),
        evalUZ t' (∑ n ∈ s, u n) = ∑ n ∈ s, evalUZ t' (u n) := by
      intro s u t'
      induction s using Finset.induction_on with
      | empty =>
        apply PowerSeries.ext; intro k; simp [evalUZ]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, evalUZ_add, ih]
    rw [hP_subst, hlin, hlin]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [evalUZ_mul htau, evalUZ_C, evalUZ_pow htau, evalUZ_mul hg0, evalUZ_C, evalUZ_pow hg0,
      evalUZ_X hg0]
  have hLHS :
      PowerSeries.coeff j (evalUZ tau (F.subst G)) = PowerSeries.coeff j (evalUZ tau (P.subst G)) := by
    rw [hF, PowerSeries.subst_add hG_hs, PowerSeries.subst_mul hG_hs, PowerSeries.subst_pow hG_hs,
      PowerSeries.subst_X hG_hs, evalUZ_add, evalUZ_mul htau, evalUZ_pow htau, map_add]
    have htail : PowerSeries.coeff j ((evalUZ tau G) ^ (j + 1) * evalUZ tau (Q.subst G)) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have h1 : ab.1 < j + 1 := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab; omega
      rw [coeff_pow_eq_zero_of_lt hg0 h1, zero_mul]
    rw [htail, add_zero]
  have hRHS :
      PowerSeries.coeff j (evalUZ (evalUZ tau G) F) = PowerSeries.coeff j (evalUZ (evalUZ tau G) P) := by
    rw [hF, evalUZ_add, evalUZ_mul hg0, evalUZ_pow hg0, evalUZ_X hg0, map_add]
    have htail : PowerSeries.coeff j ((evalUZ tau G) ^ (j + 1) * evalUZ (evalUZ tau G) Q) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have h1 : ab.1 < j + 1 := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab; omega
      rw [coeff_pow_eq_zero_of_lt hg0 h1, zero_mul]
    rw [htail, add_zero]
  rw [hLHS, hRHS, hP_eval]

private theorem evalUZ_log {h : S_ux} (hh : PowerSeries.constantCoeff h = 0) :
    evalUZ h (PowerSeries.log (Polynomial ℚ)) = (PowerSeries.log (PowerSeries ℚ)).subst h := by
  have hhs : PowerSeries.HasSubst h := PowerSeries.HasSubst.of_constantCoeff_zero' hh
  apply PowerSeries.ext; intro j
  rw [PowerSeries.coeff_subst' hhs]
  simp only [evalUZ, PowerSeries.coeff_mk]
  rw [finsum_eq_sum_of_support_subset _ (s := range (j + 1))]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [PowerSeries.coeff_log, PowerSeries.coeff_log]
    split_ifs with ht
    · simp
    · have hC : uPolyToS (algebraMap ℚ (Polynomial ℚ) ((-1 : ℚ) ^ (t + 1) / (t : ℚ))) =
          PowerSeries.C (PowerSeries.C ((-1 : ℚ) ^ (t + 1) / (t : ℚ))) := by
        simp [uPolyToS]
      rw [hC, PowerSeries.coeff_C_mul]
      rfl
  · intro t ht
    rw [Function.mem_support] at ht
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hge; push Not at hge
    exact ht (by rw [coeff_pow_eq_zero_of_lt hh (by omega), smul_zero])

/-- Coefficientwise `x`-derivative of `logOf` in `(ℚ[[x]])[[u]]`: `H * psDerivU (logOf H) = psDerivU H`. -/
private theorem psDerivU_logOf_mul {H : S_ux} (hH : PowerSeries.constantCoeff H = 1) :
    H * psDerivU (PowerSeries.logOf H) = psDerivU H := by
  have hH1 : PowerSeries.constantCoeff (H - 1) = 0 := by rw [map_sub, map_one, hH, sub_self]
  have hhs : PowerSeries.HasSubst (H - 1) := PowerSeries.HasSubst.of_constantCoeff_zero' hH1
  have h1 : H * (geomAlt (PowerSeries ℚ)).subst (H - 1) = 1 := by
    have hsub := congrArg (PowerSeries.substAlgHom (R := PowerSeries ℚ) hhs)
      (one_add_X_mul_geomAlt (A := PowerSeries ℚ))
    rw [map_mul, map_add, map_one, PowerSeries.substAlgHom_X, add_sub_cancel,
      PowerSeries.coe_substAlgHom hhs] at hsub
    exact hsub
  have hderiv : psDerivU (PowerSeries.logOf H) =
      (geomAlt (PowerSeries ℚ)).subst (H - 1) * psDerivU H := by
    apply PowerSeries.ext; intro j
    rw [coeff_psDerivU, PowerSeries.logOf_eq, PowerSeries.coeff_subst' hhs]
    rw [finsum_eq_sum_of_support_subset _ (s := range (j + 1))]
    · rw [map_sum]
      have hterm :
          ∑ d ∈ range (j + 1),
            PowerSeries.derivative ℚ (PowerSeries.coeff d (PowerSeries.log (PowerSeries ℚ)) •
              PowerSeries.coeff j ((H - 1) ^ d)) =
          ∑ d ∈ range j,
            PowerSeries.coeff j
              (PowerSeries.C (algebraMap ℚ (PowerSeries ℚ) ((-1 : ℚ) ^ d)) *
                (H - 1) ^ d * psDerivU H) := by
        rw [Finset.sum_range_succ']
        simp only [PowerSeries.coeff_log, ↓reduceIte, zero_smul, map_zero, add_zero]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hd0 : d + 1 ≠ 0 := Nat.succ_ne_zero d
        rw [if_neg hd0]
        set c : ℚ := (-1 : ℚ) ^ (d + 1 + 1) / ((d + 1 : ℕ) : ℚ)
        have hsmul : (algebraMap ℚ (PowerSeries ℚ) c) • PowerSeries.coeff j ((H - 1) ^ (d + 1)) =
            c • PowerSeries.coeff j ((H - 1) ^ (d + 1)) := by
          rw [Algebra.smul_def, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
        rw [hsmul, (PowerSeries.derivative ℚ).map_smul]
        have hder : PowerSeries.derivative ℚ (PowerSeries.coeff j ((H - 1) ^ (d + 1))) =
            PowerSeries.coeff j (psDerivU ((H - 1) ^ (d + 1))) := (coeff_psDerivU _ j).symm
        rw [hder, psDerivU_pow, Nat.add_sub_cancel, psDerivU_sub, psDerivU_one, sub_zero]
        have hcast : ((d + 1 : ℕ) : S_ux) = PowerSeries.C (algebraMap ℚ (PowerSeries ℚ) ((d + 1 : ℕ) : ℚ)) := by
          simp
        rw [hcast, mul_assoc, PowerSeries.coeff_C_mul]
        rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
        have hq : c * ((d + 1 : ℕ) : ℚ) = (-1 : ℚ) ^ d := by
          dsimp only [c]
          have hd' : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          rw [div_mul_cancel₀ _ hd', pow_succ, pow_succ]; ring
        rw [hq, mul_assoc, PowerSeries.coeff_C_mul]
      rw [hterm, ← map_sum, ← Finset.sum_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hsum : ab.1 + ab.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases hab2 : ab.2 = 0
      · have h0 : PowerSeries.coeff 0 (psDerivU H) = 0 := by
          rw [coeff_psDerivU, PowerSeries.coeff_zero_eq_constantCoeff_apply, hH,
            PowerSeries.derivative_one]
        rw [hab2, h0, mul_zero, mul_zero]
      · have hab1 : ab.1 < j := by omega
        congr 1
        rw [PowerSeries.coeff_subst' hhs, map_sum]
        rw [finsum_eq_sum_of_support_subset _ (s := range j)]
        · refine Finset.sum_congr rfl fun d _ => ?_
          rw [PowerSeries.coeff_C_mul]
          simp [geomAlt]
        · intro d hd
          rw [Function.mem_support] at hd
          rw [Finset.coe_range, Set.mem_Iio]
          by_contra hge; push Not at hge
          exact hd (by rw [coeff_pow_eq_zero_of_lt hH1 (by omega), smul_zero])
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge; push Not at hge
      exact hd (by rw [coeff_pow_eq_zero_of_lt hH1 (by omega), smul_zero])
  rw [hderiv, ← mul_assoc, h1, one_mul]

/-- Solution uniqueness at `x = 0`: `u * log(c) = log(1 + u^2 (c - 1))` with `c(0) = 1` forces `c = 1`. -/
private theorem eq_one_of_mul_logOf_eq_logOf {c : PowerSeries ℚ}
    (hc : PowerSeries.constantCoeff c = 1)
    (heq : PowerSeries.X * PowerSeries.logOf c =
      PowerSeries.logOf (1 + PowerSeries.X ^ 2 * (c - 1))) : c = 1 := by
  have hc1 : PowerSeries.constantCoeff (c - 1) = 0 := by rw [map_sub, map_one, hc, sub_self]
  have hhs1 : PowerSeries.HasSubst (c - 1) := PowerSeries.HasSubst.of_constantCoeff_zero' hc1
  have h20 : PowerSeries.constantCoeff (PowerSeries.X ^ 2 * (c - 1)) = 0 := by
    rw [map_mul, hc1, mul_zero]
  have hhs2 : PowerSeries.HasSubst (PowerSeries.X ^ 2 * (c - 1)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' h20
  suffices h0 : c - 1 = 0 from sub_eq_zero.mp h0
  apply PowerSeries.ext; intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc1, map_zero]
    | succ m =>
      have hlt : ∀ k < m + 1, PowerSeries.coeff k (c - 1) = 0 := fun k hk => by
        simpa using ih k hk
      have hpow_ge2 : ∀ d : ℕ, 2 ≤ d → PowerSeries.coeff (m + 1) ((c - 1) ^ d) = 0 := by
        intro d hd
        have hstep : ∀ r : ℕ, ∀ k < r * (m + 1), PowerSeries.coeff k ((c - 1) ^ r) = 0 := by
          intro r
          induction r with
          | zero => intro k hk; omega
          | succ r ihr =>
            intro k hk
            rw [pow_succ, PowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun ab hab => ?_
            have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            by_cases h1 : ab.1 < r * (m + 1)
            · rw [ihr ab.1 h1, zero_mul]
            · have h2 : ab.2 < m + 1 := by nlinarith
              rw [hlt ab.2 h2, mul_zero]
        exact hstep d (m + 1) (by nlinarith)
      have hL : PowerSeries.coeff (m + 2) (PowerSeries.X * PowerSeries.logOf c) =
          PowerSeries.coeff (m + 1) (c - 1) := by
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.logOf_eq, PowerSeries.coeff_subst' hhs1]
        rw [finsum_eq_single _ 1]
        · simp [PowerSeries.coeff_log]
        · intro d hd
          cases d with
          | zero => simp [PowerSeries.coeff_log]
          | succ r =>
            cases r with
            | zero => exact absurd rfl hd
            | succ r' => rw [hpow_ge2 (r' + 2) (by omega), smul_zero]
      have hR : PowerSeries.coeff (m + 2) (PowerSeries.logOf (1 + PowerSeries.X ^ 2 * (c - 1))) = 0 := by
        rw [PowerSeries.logOf_eq, add_sub_cancel_left, PowerSeries.coeff_subst' hhs2]
        rw [finsum_eq_zero_of_forall_eq_zero]
        intro d
        cases d with
        | zero => simp [PowerSeries.coeff_log]
        | succ r =>
          have hpow0 : PowerSeries.coeff (m + 2) ((PowerSeries.X ^ 2 * (c - 1)) ^ (r + 1)) = 0 := by
            rw [mul_pow, ← pow_mul, PowerSeries.coeff_X_pow_mul']
            split_ifs with hle
            · have hle' : m + 2 - 2 * (r + 1) < m + 1 := by omega
              have hvan : ∀ k < m + 1, PowerSeries.coeff k ((c - 1) ^ (r + 1)) = 0 := by
                intro k hk
                rw [pow_succ, PowerSeries.coeff_mul]
                refine Finset.sum_eq_zero fun ab hab => ?_
                have h2 : ab.2 < m + 1 := by
                  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab; omega
                rw [hlt ab.2 h2, mul_zero]
              exact hvan _ hle'
            · rfl
          rw [hpow0, smul_zero]
      have heq_coeff := congrArg (PowerSeries.coeff (m + 2)) heq
      rw [hL, hR] at heq_coeff
      rw [map_zero]
      exact heq_coeff

/-- Main identity of Theorem 3: `expPolyToPS (g_cand_exp j) = gSeries j` for all `j ≥ 0`. -/
theorem expPolyToPS_g_cand_exp (j : ℕ) : expPolyToPS (g_cand_exp j) = gSeries j := by
  let W_cand_ps : S_ux := PowerSeries.mk fun n => expPolyToPS (W_cand_coeff n)
  let A_ps : S_ux := PowerSeries.map polyToPS A_polyU
  let B_ps : S_ux := PowerSeries.map polyToPS B_polyU
  let tau : S_ux := PowerSeries.X * B_ps * PowerSeries.C (expScaled 1)
  have htau : PowerSeries.constantCoeff tau = 0 := by simp [tau]
  have hA_const : PowerSeries.constantCoeff A_ps = 1 := by
    rw [constantCoeff_map_gen, constantCoeff_A_polyU, map_one]
  have hB_const : PowerSeries.constantCoeff B_ps = 1 := by
    rw [constantCoeff_map_gen, constantCoeff_B_polyU, map_one]
  let Z_eval : S_ux := evalUZ tau Z0Series
  have hZ_eval_const : PowerSeries.constantCoeff Z_eval = 0 := by
    rw [constantCoeff_evalUZ, Z0Series_spec.1, Polynomial.coeff_zero, map_zero]
  -- Step 1: `X * W_cand_ps = A_ps * Z_eval`
  have hXW : PowerSeries.X * W_cand_ps = A_ps * Z_eval := by
    apply PowerSeries.ext; intro n
    cases n with
    | zero =>
      rw [coeff_zero_X_mul_gen, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        hZ_eval_const, mul_zero]
    | succ j' =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [W_cand_ps, PowerSeries.coeff_mk, W_cand_coeff, map_sum]
      have hZ_sum :
          PowerSeries.coeff (j' + 1) (A_ps * Z_eval) =
            ∑ t ∈ Finset.Icc 1 (j' + 1),
              PowerSeries.coeff (j' + 1) (A_ps * (uPolyToS (PowerSeries.coeff t Z0Series) * tau ^ t)) := by
        have hZ_trunc :
            PowerSeries.coeff (j' + 1) (A_ps * Z_eval) =
              PowerSeries.coeff (j' + 1)
                (A_ps * ∑ t ∈ range (j' + 2), uPolyToS (PowerSeries.coeff t Z0Series) * tau ^ t) := by
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun ab hab => ?_
          have hb : ab.2 ≤ j' + 1 := by
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab; omega
          congr 1
          rw [coeff_evalUZ_eq_sum htau Z0Series ab.2 (j' + 1) hb, map_sum]
        rw [hZ_trunc, Finset.mul_sum, map_sum, Finset.sum_range_succ']
        have h0 : PowerSeries.coeff 0 Z0Series = 0 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, Z0Series_spec.1]
        rw [h0, map_zero, zero_mul, mul_zero, map_zero, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro k₁ _ k₂ _ h; omega
        · intro t ht; rw [Finset.mem_Icc] at ht; exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
      rw [hZ_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have htle : t ≤ j' + 1 := (Finset.mem_Icc.mp ht).2
      rw [expPolyToPS_monomial, coeff_Z0Series t ht1, ← map_polyToPS_liftU]
      have htau_pow : tau ^ t = PowerSeries.X ^ t * B_ps ^ t * PowerSeries.C (expScaled t) := by
        dsimp only [tau]
        rw [mul_pow, mul_pow, ← map_pow (PowerSeries.C), ← expScaled_eq_pow t]
      have hexp_t : A_ps * B_ps ^ t = PowerSeries.map polyToPS ((PowerSeries.exp (Polynomial ℚ)).subst (Et_polyU t)) := by
        dsimp only [A_ps, B_ps]
        rw [← map_pow, ← map_mul, exp_Et_polyU t ht1]
      have hsmul_lift : liftU (((t : ℚ) ^ (t - 1) / (t.factorial : ℚ)) • PhiPoly t) =
          PowerSeries.C (Polynomial.C ((t : ℚ) ^ (t - 1) / (t.factorial : ℚ))) * liftU (PhiPoly t) := by
        apply PowerSeries.ext; intro m
        rw [PowerSeries.coeff_C_mul]
        simp [liftU, Polynomial.smul_eq_C_mul]
      rw [htau_pow, hsmul_lift, map_mul (PowerSeries.map polyToPS)]
      have hrearr :
          A_ps * (PowerSeries.map polyToPS (PowerSeries.C (Polynomial.C ((t : ℚ) ^ (t - 1) / (t.factorial : ℚ)))) *
              PowerSeries.map polyToPS (liftU (PhiPoly t)) *
              (PowerSeries.X ^ t * B_ps ^ t * PowerSeries.C (expScaled t))) =
          PowerSeries.X ^ t *
            (PowerSeries.C (PowerSeries.C ((t : ℚ) ^ (t - 1) / (t.factorial : ℚ))) *
              PowerSeries.map polyToPS (liftU (PhiPoly t) * (PowerSeries.exp (Polynomial ℚ)).subst (Et_polyU t)) *
              PowerSeries.C (expScaled t)) := by
        rw [map_mul, ← hexp_t]
        have hCC : PowerSeries.map polyToPS (PowerSeries.C (Polynomial.C ((t : ℚ) ^ (t - 1) / (t.factorial : ℚ)))) =
            PowerSeries.C (PowerSeries.C ((t : ℚ) ^ (t - 1) / (t.factorial : ℚ))) := by
          rw [PowerSeries.map_C]
          simp [polyToPS]
        rw [hCC]
        ring
      rw [hrearr, PowerSeries.coeff_X_pow_mul', if_pos htle, mul_assoc, PowerSeries.coeff_C_mul,
        mul_comm _ (PowerSeries.C (expScaled t)), PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
      rw [Polynomial.smul_eq_C_mul, map_mul]
      have hCpoly : polyToPS (Polynomial.C ((t : ℚ) ^ (t - 1) / (t.factorial : ℚ))) =
          PowerSeries.C ((t : ℚ) ^ (t - 1) / (t.factorial : ℚ)) := by simp [polyToPS]
      rw [hCpoly]
      ring
  -- Step 2: `W_cand_ps = C (expScaled 1) * W_tilde`
  let P_eval : S_ux := evalUZ Z_eval psiU
  have hP_const : PowerSeries.constantCoeff P_eval = 1 := by
    rw [constantCoeff_evalUZ, constantCoeff_psiU, Polynomial.coeff_one_zero, map_one]
  have hZ_fix : Z_eval = tau * P_eval := by
    dsimp only [Z_eval, P_eval]
    conv_lhs => rw [Z0Series_spec.2.1]
    rw [evalUZ_mul htau, evalUZ_X htau, evalUZ_subst htau psiU Z0Series Z0Series_spec.1]
  let W_tilde : S_ux := A_ps * B_ps * P_eval
  have hW_tilde_const : PowerSeries.constantCoeff W_tilde = 1 := by
    simp [W_tilde, hA_const, hB_const, hP_const]
  have hW_factor : W_cand_ps = PowerSeries.C (expScaled 1) * W_tilde := by
    have hX_eq : PowerSeries.X * W_cand_ps =
        PowerSeries.X * (PowerSeries.C (expScaled 1) * W_tilde) := by
      rw [hXW, hZ_fix]
      dsimp only [W_tilde, tau]
      ring
    apply PowerSeries.ext; intro n
    have h := congrArg (PowerSeries.coeff (n + 1)) hX_eq
    rwa [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at h
  -- Step 3: Core log identity `X * C x + X * logOf W_tilde = logOf (A_ps + X^2 * W_cand_ps)`
  have hlog_P : PowerSeries.X * PowerSeries.logOf P_eval =
      PowerSeries.logOf (1 + PowerSeries.X * Z_eval) := by
    have h := congrArg (evalUZ Z_eval) mul_logOf_psiU
    rw [evalUZ_mul hZ_eval_const, evalUZ_C] at h
    have hu : uPolyToS Polynomial.X = PowerSeries.X := by simp [uPolyToS]
    rw [hu, PowerSeries.logOf_eq, PowerSeries.logOf_eq] at h
    have hpsi1 : PowerSeries.constantCoeff (psiU - 1) = 0 := by
      rw [map_sub, map_one, constantCoeff_psiU, sub_self]
    have h1u : PowerSeries.constantCoeff
        (PowerSeries.C Polynomial.X * PowerSeries.X : PowerSeries (Polynomial ℚ)) = 0 := by simp
    rw [add_sub_cancel_left, evalUZ_subst hZ_eval_const _ _ hpsi1,
      evalUZ_subst hZ_eval_const _ _ h1u] at h
    have he1 : evalUZ Z_eval (psiU - 1) = P_eval - 1 := by rw [evalUZ_sub, evalUZ_one]
    have he2 : evalUZ Z_eval (PowerSeries.C Polynomial.X * PowerSeries.X) =
        PowerSeries.X * Z_eval := by
      rw [evalUZ_mul hZ_eval_const, evalUZ_C, hu, evalUZ_X hZ_eval_const]
    rw [he1, he2] at h
    rw [evalUZ_log (by rw [map_sub, map_one, hP_const, sub_self]),
      evalUZ_log (by rw [map_mul, hZ_eval_const, mul_zero])] at h
    simpa [PowerSeries.logOf_eq] using h
  have hlog_AB : PowerSeries.X * PowerSeries.C PowerSeries.X + PowerSeries.X * PowerSeries.logOf (A_ps * B_ps) =
      PowerSeries.logOf A_ps := by
    have hAB_poly : A_polyU * B_polyU = (PowerSeries.exp (Polynomial ℚ)).subst E1_polyU := by
      have h := exp_Et_polyU 1 le_rfl
      simpa [Et_polyU] using h.symm
    have hlog_poly : PowerSeries.logOf (A_polyU * B_polyU) = E1_polyU := by
      rw [hAB_poly, logOf_exp_subst constantCoeff_E1_polyU]
    have h1 := congrArg (PowerSeries.map polyToPS) mul_E1_polyU
    rw [map_add, map_mul, map_mul, PowerSeries.map_C, PowerSeries.map_X, ← hlog_poly,
      ps_map_logOf polyToPS (by rw [map_mul, constantCoeff_A_polyU, constantCoeff_B_polyU, mul_one]),
      ps_map_logOf polyToPS constantCoeff_A_polyU, map_mul] at h1
    have hx : polyToPS Polynomial.X = PowerSeries.X := by simp [polyToPS]
    rw [hx] at h1
    calc
      PowerSeries.X * PowerSeries.C PowerSeries.X + PowerSeries.X * PowerSeries.logOf (A_ps * B_ps)
        = PowerSeries.C PowerSeries.X * PowerSeries.X + PowerSeries.X * PowerSeries.logOf (A_ps * B_ps) := by ring
      _ = PowerSeries.logOf A_ps := h1
  have hlog_master :
      PowerSeries.X * PowerSeries.C PowerSeries.X + PowerSeries.X * PowerSeries.logOf W_tilde =
        PowerSeries.logOf (A_ps + PowerSeries.X ^ 2 * W_cand_ps) := by
    have hAB_const : PowerSeries.constantCoeff (A_ps * B_ps) = 1 := by
      rw [map_mul, hA_const, hB_const, mul_one]
    have h1XZ_const : PowerSeries.constantCoeff (1 + PowerSeries.X * Z_eval) = 1 := by simp
    have hprod : A_ps * (1 + PowerSeries.X * Z_eval) = A_ps + PowerSeries.X ^ 2 * W_cand_ps := by
      calc
        A_ps * (1 + PowerSeries.X * Z_eval)
          = A_ps + PowerSeries.X * (A_ps * Z_eval) := by ring
        _ = A_ps + PowerSeries.X * (PowerSeries.X * W_cand_ps) := by rw [← hXW]
        _ = A_ps + PowerSeries.X ^ 2 * W_cand_ps := by ring
    rw [← hprod, logOf_mul hA_const h1XZ_const, ← hlog_AB, ← hlog_P]
    dsimp only [W_tilde]
    rw [logOf_mul hAB_const hP_const]
    ring
  -- Step 4: Differentiate `hlog_master` with `psDerivU` to get PDE for `G_cand := W_cand_ps - 1 - C x`
  let G_cand : S_ux := W_cand_ps - 1 - PowerSeries.C PowerSeries.X
  have hA_ps_eq : A_ps = (1 - PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X * PowerSeries.C PowerSeries.X) := by
    dsimp only [A_ps, A_polyU]
    simp only [map_mul, map_sub, map_add, map_one, PowerSeries.map_X, PowerSeries.map_C]
    have hx : polyToPS Polynomial.X = PowerSeries.X := by simp [polyToPS]
    rw [hx]
    ring
  have hDA : psDerivU A_ps = PowerSeries.X * (1 - PowerSeries.X) := by
    rw [hA_ps_eq, psDerivU_mul, psDerivU_sub, psDerivU_one, psDerivU_X, sub_zero, zero_mul,
      zero_add, psDerivU_add, psDerivU_add, psDerivU_one, psDerivU_X, psDerivU_mul, psDerivU_X,
      zero_mul, zero_add, psDerivU_C, PowerSeries.derivative_X, map_one, mul_one]
    ring
  have hDW : psDerivU W_cand_ps =
      PowerSeries.C (expScaled 1) * (W_tilde + psDerivU W_tilde) := by
    rw [hW_factor, psDerivU_mul, psDerivU_C, derivative_expScaled 1]
    simp only [Nat.cast_one, one_smul]
    ring
  have hPDE_G : (1 - PowerSeries.X * G_cand) * psDerivU G_cand =
      PowerSeries.C PowerSeries.X + (1 + PowerSeries.X) * G_cand := by
    have hD := congrArg psDerivU hlog_master
    rw [psDerivU_add, psDerivU_mul, psDerivU_X, zero_mul, zero_add, psDerivU_C,
      PowerSeries.derivative_X, map_one, mul_one, psDerivU_mul, psDerivU_X, zero_mul, zero_add] at hD
    have hRHS_const : PowerSeries.constantCoeff (A_ps + PowerSeries.X ^ 2 * W_cand_ps) = 1 := by
      simp [hA_const]
    have hmul := congrArg (fun Y => PowerSeries.C (expScaled 1) * W_tilde *
        (A_ps + PowerSeries.X ^ 2 * W_cand_ps) * Y) hD
    have hL :
        PowerSeries.C (expScaled 1) * W_tilde * (A_ps + PowerSeries.X ^ 2 * W_cand_ps) *
          (PowerSeries.X + PowerSeries.X * psDerivU (PowerSeries.logOf W_tilde)) =
        PowerSeries.X * (A_ps + PowerSeries.X ^ 2 * W_cand_ps) * psDerivU W_cand_ps := by
      calc
        PowerSeries.C (expScaled 1) * W_tilde * (A_ps + PowerSeries.X ^ 2 * W_cand_ps) *
            (PowerSeries.X + PowerSeries.X * psDerivU (PowerSeries.logOf W_tilde))
          = PowerSeries.X * (A_ps + PowerSeries.X ^ 2 * W_cand_ps) *
              (PowerSeries.C (expScaled 1) * (W_tilde + W_tilde * psDerivU (PowerSeries.logOf W_tilde))) := by
            ring
        _ = PowerSeries.X * (A_ps + PowerSeries.X ^ 2 * W_cand_ps) * psDerivU W_cand_ps := by
            rw [psDerivU_logOf_mul hW_tilde_const, ← hDW]
    have hR :
        PowerSeries.C (expScaled 1) * W_tilde * (A_ps + PowerSeries.X ^ 2 * W_cand_ps) *
          psDerivU (PowerSeries.logOf (A_ps + PowerSeries.X ^ 2 * W_cand_ps)) =
        W_cand_ps * (PowerSeries.X * (1 - PowerSeries.X) + PowerSeries.X ^ 2 * psDerivU W_cand_ps) := by
      rw [mul_assoc, psDerivU_logOf_mul hRHS_const, ← hW_factor, psDerivU_add, hDA, psDerivU_mul,
        psDerivU_pow, psDerivU_X, mul_zero, zero_mul, zero_add]
    rw [hL, hR] at hmul
    have hX_cancel :
        (A_ps + PowerSeries.X ^ 2 * W_cand_ps) * psDerivU W_cand_ps =
          W_cand_ps * ((1 - PowerSeries.X) + PowerSeries.X * psDerivU W_cand_ps) := by
      have hX_eq : PowerSeries.X * ((A_ps + PowerSeries.X ^ 2 * W_cand_ps) * psDerivU W_cand_ps) =
          PowerSeries.X * (W_cand_ps * ((1 - PowerSeries.X) + PowerSeries.X * psDerivU W_cand_ps)) := by
        linear_combination hmul
      apply PowerSeries.ext; intro n
      have h := congrArg (PowerSeries.coeff (n + 1)) hX_eq
      rwa [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at h
    have h1X_unit : IsUnit (1 - PowerSeries.X : S_ux) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    have h1X_mul :
        (1 - PowerSeries.X) *
          ((1 - PowerSeries.X * G_cand) * psDerivU G_cand -
            (PowerSeries.C PowerSeries.X + (1 + PowerSeries.X) * G_cand)) = 0 := by
      have hW_eq : W_cand_ps = 1 + PowerSeries.C PowerSeries.X + G_cand := by
        dsimp only [G_cand]; ring
      have hDW_G : psDerivU W_cand_ps = 1 + psDerivU G_cand := by
        rw [hW_eq, psDerivU_add, psDerivU_add, psDerivU_one, psDerivU_C,
          PowerSeries.derivative_X, map_one, zero_add]
      rw [hDW_G, hA_ps_eq, hW_eq] at hX_cancel
      linear_combination hX_cancel
    have hsub0 : (1 - PowerSeries.X * G_cand) * psDerivU G_cand -
        (PowerSeries.C PowerSeries.X + (1 + PowerSeries.X) * G_cand) = 0 :=
      cancel_isUnit_left h1X_unit (by rw [mul_zero]; exact h1X_mul)
    exact sub_eq_zero.mp hsub0
  -- Step 5: Initial condition `∀ n, constantCoeff (coeff n G_cand) = 0` via `x = 0` evaluation
  have hG_init : ∀ n : ℕ, PowerSeries.constantCoeff (PowerSeries.coeff n G_cand) = 0 := by
    let ev0 : PowerSeries ℚ →+* ℚ := PowerSeries.constantCoeff
    let W0 : PowerSeries ℚ := PowerSeries.map ev0 W_cand_ps
    have hW0_tilde : PowerSeries.map ev0 W_tilde = W0 := by
      have h := congrArg (PowerSeries.map ev0) hW_factor
      rw [map_mul, PowerSeries.map_C] at h
      have he0 : ev0 (expScaled 1) = 1 := by simp [ev0, expScaled_one_eq_exp]
      rw [he0, map_one, one_mul] at h
      exact h.symm
    have hA0 : PowerSeries.map ev0 A_ps = 1 - PowerSeries.X ^ 2 := by
      rw [hA_ps_eq, map_mul, map_sub, map_add, map_add, map_one, PowerSeries.map_X, map_mul,
        PowerSeries.map_C]
      have hx0 : ev0 PowerSeries.X = 0 := PowerSeries.constantCoeff_X
      rw [hx0, map_zero, mul_zero, add_zero]
      ring
    have hW0_const : PowerSeries.constantCoeff W0 = 1 := by
      rw [← hW0_tilde, constantCoeff_map_gen, hW_tilde_const, map_one]
    have hlog0 := congrArg (PowerSeries.map ev0) hlog_master
    rw [map_add, map_mul, map_mul, PowerSeries.map_X, PowerSeries.map_C,
      show ev0 PowerSeries.X = 0 from PowerSeries.constantCoeff_X, map_zero, mul_zero, zero_add,
      ps_map_logOf ev0 hW_tilde_const, hW0_tilde,
      ps_map_logOf ev0 (by simp [hA_const]),
      map_add, hA0, map_mul, map_pow, PowerSeries.map_X] at hlog0
    have hW0_eq : W0 = 1 := eq_one_of_mul_logOf_eq_logOf hW0_const (by
      convert hlog0 using 2; ring)
    intro n
    have h1 := congrArg (PowerSeries.coeff n) hW0_eq
    rw [PowerSeries.coeff_map] at h1
    dsimp only [G_cand]
    rw [map_sub, map_sub, map_sub, map_sub]
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_one, ↓reduceIte, PowerSeries.coeff_zero_C,
        PowerSeries.constantCoeff_X, sub_zero, map_one] at h1 ⊢
      have h0' : PowerSeries.constantCoeff (PowerSeries.coeff 0 W_cand_ps) = 1 := h1
      rw [h0', sub_self]
    | succ k =>
      simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_C,
        map_zero, sub_zero] at h1 ⊢
      exact h1
  -- Step 6: Uniqueness of the quasilinear PDE gives `G_cand = GSeriesU`!
  have hEq : G_cand = GSeriesU := quasilinear_pdeU_unique hG_init hPDE_G
  have hj := congrArg (PowerSeries.coeff j) hEq
  rw [coeff_GSeriesU] at hj
  dsimp only [G_cand, W_cand_ps] at hj
  rw [map_sub, map_sub, PowerSeries.coeff_mk] at hj
  rw [← hj]
  unfold g_cand_exp
  rw [map_sub]
  cases j with
  | zero =>
    simp only [↓reduceIte, PowerSeries.coeff_one, PowerSeries.coeff_zero_C]
    have h1x : expPolyToPS (Polynomial.C (1 + Polynomial.X)) = 1 + PowerSeries.X := by
      simp [expPolyToPS]
    rw [h1x]
    ring
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, map_zero, PowerSeries.coeff_one, PowerSeries.coeff_C]
    ring

/-- Candidate exponential polynomial representation of `f_j(x)` for every `j ≥ 0`. -/
noncomputable def f_cand_exp (j : ℕ) : ExpPoly :=
  expPolyDeriv^[j] (g_cand_exp j)

theorem expPolyToPS_f_cand_exp (j : ℕ) : expPolyToPS (f_cand_exp j) = fSeries j := by
  have hiter : ∀ k (E : ExpPoly),
      expPolyToPS (expPolyDeriv^[k] E) = (PowerSeries.derivative ℚ)^[k] (expPolyToPS E) := by
    intro k
    induction k with
    | zero => intro E; rfl
    | succ k ih =>
      intro E
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', expPolyToPS_expPolyDeriv, ih]
  have hdg : ∀ k (h : PowerSeries ℚ), (PowerSeries.derivative ℚ)^[k] (psInt^[k] h) = h := by
    intro k
    induction k with
    | zero => intro h; rfl
    | succ k ih =>
      intro h
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', derivative_psInt, ih]
  unfold f_cand_exp
  rw [hiter, expPolyToPS_g_cand_exp, gSeries, hdg]

/-- Existence and uniqueness of the exponential polynomial representation of `f_j` for all `j`. -/
theorem fSeries_isExpPoly (j : ℕ) : ∃! E : ExpPoly, expPolyToPS E = fSeries j :=
  ⟨f_cand_exp j, expPolyToPS_f_cand_exp j, fun _ h => expPolyToPS_injective (h.trans (expPolyToPS_f_cand_exp j).symm)⟩

/-- Exact Theorem 3 formula for `[e^{t x}] f_{s+t-1}(x)` in `ℚ[x]`. -/
theorem coeff_f_cand_exp (s t : ℕ) (ht : 1 ≤ t) :
    (f_cand_exp (s + t - 1)).coeff t =
      (shiftDeriv (t : ℚ))^[s + t - 1]
        (((t : ℚ) ^ (t - 1) / (t.factorial : ℚ)) •
          PowerSeries.coeff s
            (liftU (PhiPoly t) * (PowerSeries.exp (Polynomial ℚ)).subst (Et_polyU t))) := by
  unfold f_cand_exp
  rw [coeff_iterate_expPolyDeriv, coeff_g_cand_exp s t ht]

end ReaddyModuli
