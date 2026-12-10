import ReaddyModuli.KeelRecursion
import ReaddyModuli.ExpPoly
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

namespace ReaddyModuli

open Finset PowerSeries

private theorem coeff_zero_X_mul_ps {A : Type*} [CommSemiring A] (f : PowerSeries A) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- `g_0(x) = e^x - 1 - x` in `ℚ[[x]]`. -/
theorem gSeries_zero : gSeries 0 = expScaled 1 - 1 - PowerSeries.X := by
  ext n
  match n with
  | 0 =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_gSeries]
    rw [map_sub, map_sub, coeff_expScaled]
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
  | 1 =>
    simp [gSeries, coeff_expScaled]
  | i + 2 =>
    have h1 : PowerSeries.coeff (i + 2) (1 : PowerSeries ℚ) = 0 := by
      simp [PowerSeries.coeff_one]
    have h2 : PowerSeries.coeff (i + 2) (PowerSeries.X : PowerSeries ℚ) = 0 := by
      simp [PowerSeries.coeff_X]
    simp [gSeries, coeff_expScaled, h1, h2]

/-- Base ODE: `g_0'(x) = x + g_0(x)`. -/
theorem deriv_gSeries_zero :
    PowerSeries.derivative ℚ (gSeries 0) = PowerSeries.X + gSeries 0 := by
  rw [gSeries_zero, map_sub, map_sub, derivative_expScaled, PowerSeries.derivative_one,
    PowerSeries.derivative_X]
  simp

/-- Convolution symmetry: `∑_{q=0}^j g'_q g_{j-q} = ∑_{q=0}^j g_q g'_{j-q}`. -/
private theorem sum_deriv_mul_symm (j : ℕ) :
    ∑ q ∈ range (j + 1), PowerSeries.derivative ℚ (gSeries q) * gSeries (j - q) =
      ∑ q ∈ range (j + 1), gSeries q * PowerSeries.derivative ℚ (gSeries (j - q)) := by
  rw [← Finset.sum_range_reflect (fun q => gSeries q * PowerSeries.derivative ℚ (gSeries (j - q))) (j + 1)]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_range] at hq
  have h1 : j + 1 - 1 - q = j - q := by omega
  have h2 : j - (j - q) = q := by omega
  rw [h1, h2, mul_comm]

/-- First-order ODE hierarchy for `g_j = I^j(f_j)` (Eq. (16) of the paper). -/
theorem deriv_gSeries_succ (j : ℕ) :
    PowerSeries.derivative ℚ (gSeries (j + 1)) =
      gSeries (j + 1) + gSeries j +
        ∑ q ∈ range (j + 1), gSeries q * PowerSeries.derivative ℚ (gSeries (j - q)) := by
  have hrec : gSeries (j + 1) =
      psInt (gSeries (j + 1)) + psInt (gSeries j) +
        (1 / 2 : ℚ) • ∑ q ∈ range (j + 1), gSeries q * gSeries (j - q) := by
    have h0 := readdy_lemma23 j
    simpa only [gSeries, Function.iterate_succ_apply'] using h0
  have h := congrArg (PowerSeries.derivative ℚ) hrec
  rw [h, map_add, map_add, derivative_psInt, derivative_psInt,
    (PowerSeries.derivative ℚ).map_smul, map_sum]
  have hsum :
      ∑ q ∈ range (j + 1), PowerSeries.derivative ℚ (gSeries q * gSeries (j - q)) =
        (2 : ℚ) • ∑ q ∈ range (j + 1), gSeries q * PowerSeries.derivative ℚ (gSeries (j - q)) := by
    have hleib :
        ∑ q ∈ range (j + 1), PowerSeries.derivative ℚ (gSeries q * gSeries (j - q)) =
          (∑ q ∈ range (j + 1), PowerSeries.derivative ℚ (gSeries q) * gSeries (j - q)) +
          (∑ q ∈ range (j + 1), gSeries q * PowerSeries.derivative ℚ (gSeries (j - q))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    rw [hleib, sum_deriv_mul_symm j, two_smul]
  rw [hsum, smul_smul]
  norm_num

/-- Uniqueness of the linear ODE `y' = y` with `y(0) = 0` in `ℚ[[x]]`. -/
theorem ps_eq_zero_of_deriv_eq_self {y : PowerSeries ℚ}
    (hderiv : PowerSeries.derivative ℚ y = y) (h0 : PowerSeries.constantCoeff y = 0) :
    y = 0 := by
  ext n
  induction n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]
  | succ n ih =>
    have h := congrArg (PowerSeries.coeff n) hderiv
    rw [PowerSeries.coeff_derivative, ih, map_zero] at h
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    rw [map_zero]
    exact (mul_eq_zero.mp h).resolve_right hn

/-- Formal `x`-derivative on `(ℚ[[u]])[[x]]`. -/
noncomputable def psDerivX (F : PowerSeries (PowerSeries ℚ)) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.derivative (PowerSeries ℚ) F

@[simp]
theorem coeff_psDerivX (F : PowerSeries (PowerSeries ℚ)) (n : ℕ) :
    PowerSeries.coeff n (psDerivX F) = PowerSeries.coeff (n + 1) F * ((n : PowerSeries ℚ) + 1) := by
  exact PowerSeries.coeff_derivative F n

theorem psDerivX_add (F H : PowerSeries (PowerSeries ℚ)) :
    psDerivX (F + H) = psDerivX F + psDerivX H :=
  map_add (PowerSeries.derivative (PowerSeries ℚ)) F H

theorem psDerivX_sub (F H : PowerSeries (PowerSeries ℚ)) :
    psDerivX (F - H) = psDerivX F - psDerivX H :=
  map_sub (PowerSeries.derivative (PowerSeries ℚ)) F H

theorem psDerivX_mul (F H : PowerSeries (PowerSeries ℚ)) :
    psDerivX (F * H) = F * psDerivX H + H * psDerivX F := by
  simp [psDerivX, Derivation.leibniz]

theorem psDerivX_C (c : PowerSeries ℚ) : psDerivX (PowerSeries.C c) = 0 := by
  apply PowerSeries.ext; intro n
  rw [coeff_psDerivX, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n), zero_mul, map_zero]

theorem psDerivX_one : psDerivX (1 : PowerSeries (PowerSeries ℚ)) = 0 :=
  PowerSeries.derivative_one

theorem psDerivX_X : psDerivX (PowerSeries.X : PowerSeries (PowerSeries ℚ)) = 1 :=
  PowerSeries.derivative_X

/-- Bivariate generating function `G(x, u) = ∑_{j ≥ 0} g_j(x) u^j` viewed in `(ℚ[[u]])[[x]]`. -/
noncomputable def GSeries : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun n => PowerSeries.mk fun j => PowerSeries.coeff n (gSeries j)

@[simp]
theorem coeff_GSeries (n j : ℕ) :
    PowerSeries.coeff j (PowerSeries.coeff n GSeries) = PowerSeries.coeff n (gSeries j) := by
  simp [GSeries]

@[simp]
theorem constantCoeff_GSeries : PowerSeries.constantCoeff GSeries = 0 := by
  apply PowerSeries.ext; intro j
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_GSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_gSeries, map_zero]

/-- Coefficient formula for `psDerivX GSeries`: `[u^j][x^n] G_x = [x^n] g_j'`. -/
theorem coeff_psDerivX_GSeries (n j : ℕ) :
    PowerSeries.coeff j (PowerSeries.coeff n (psDerivX GSeries)) =
      PowerSeries.coeff n (PowerSeries.derivative ℚ (gSeries j)) := by
  rw [coeff_psDerivX, PowerSeries.coeff_derivative]
  have hcast : ((n : PowerSeries ℚ) + 1) = PowerSeries.C ((n : ℚ) + 1) := by simp
  rw [hcast, mul_comm, PowerSeries.coeff_C_mul, coeff_GSeries, mul_comm]

/-- Quasilinear PDE for `G(x, u) = ∑_{j ≥ 0} I^j(f_j)(x) u^j` in `(ℚ[[u]])[[x]]`. -/
theorem quasilinear_pde :
    (1 - PowerSeries.C PowerSeries.X * GSeries) * psDerivX GSeries =
      PowerSeries.X + PowerSeries.C (1 + PowerSeries.X) * GSeries := by
  ext n j
  rw [sub_mul, one_mul, map_sub, map_sub, map_add, map_add]
  rw [coeff_psDerivX_GSeries]
  have hmul :
      PowerSeries.coeff j (PowerSeries.coeff n (PowerSeries.C PowerSeries.X * GSeries * psDerivX GSeries)) =
        match j with
        | 0 => 0
        | k + 1 =>
          PowerSeries.coeff n (∑ q ∈ range (k + 1), gSeries q * PowerSeries.derivative ℚ (gSeries (k - q))) := by
    rw [mul_assoc, PowerSeries.coeff_C_mul]
    cases j with
    | zero =>
      exact coeff_zero_X_mul_ps _
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, map_sum]
      change ∑ x ∈ antidiagonal n, PowerSeries.coeff k (PowerSeries.coeff x.1 GSeries * PowerSeries.coeff x.2 (psDerivX GSeries)) =
        PowerSeries.coeff n (∑ q ∈ range (k + 1), gSeries q * PowerSeries.derivative ℚ (gSeries (k - q)))
      rw [map_sum]
      simp_rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [coeff_GSeries, coeff_psDerivX_GSeries]
  have hX :
      PowerSeries.coeff j (PowerSeries.coeff n (PowerSeries.X : PowerSeries (PowerSeries ℚ))) =
        if j = 0 then PowerSeries.coeff n (PowerSeries.X : PowerSeries ℚ) else 0 := by
    rw [PowerSeries.coeff_X, PowerSeries.coeff_X]
    split_ifs with h1 h2 h2
    · subst h2; simp
    · simp [PowerSeries.coeff_one, h2]
    · simp
    · simp
  have hCG :
      PowerSeries.coeff j (PowerSeries.coeff n (PowerSeries.C (1 + PowerSeries.X) * GSeries)) =
        match j with
        | 0 => PowerSeries.coeff n (gSeries 0)
        | k + 1 => PowerSeries.coeff n (gSeries (k + 1)) + PowerSeries.coeff n (gSeries k) := by
    rw [PowerSeries.coeff_C_mul, add_mul, one_mul, map_add]
    cases j with
    | zero =>
      rw [coeff_GSeries, coeff_zero_X_mul_ps, add_zero]
    | succ k =>
      rw [coeff_GSeries, PowerSeries.coeff_succ_X_mul, coeff_GSeries]
  rw [hmul, hX, hCG]
  cases j with
  | zero =>
    simp only [↓reduceIte, sub_zero]
    exact congrArg (PowerSeries.coeff n) deriv_gSeries_zero
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
    have hd := congrArg (PowerSeries.coeff n) (deriv_gSeries_succ k)
    simp only [map_add] at hd
    linarith

/-- Bivariate generating function viewed in `(ℚ[[x]])[[u]]`, where `[u^j] GSeriesU = gSeries j`. -/
noncomputable def GSeriesU : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk gSeries

@[simp]
theorem coeff_GSeriesU (j : ℕ) : PowerSeries.coeff j GSeriesU = gSeries j := by
  simp [GSeriesU]

/-- Coefficientwise `x`-derivative on `(ℚ[[x]])[[u]]`. -/
noncomputable def psDerivU (F : PowerSeries (PowerSeries ℚ)) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun j => PowerSeries.derivative ℚ (PowerSeries.coeff j F)

@[simp]
theorem coeff_psDerivU (F : PowerSeries (PowerSeries ℚ)) (j : ℕ) :
    PowerSeries.coeff j (psDerivU F) = PowerSeries.derivative ℚ (PowerSeries.coeff j F) := by
  simp [psDerivU]

theorem psDerivU_add (F H : PowerSeries (PowerSeries ℚ)) :
    psDerivU (F + H) = psDerivU F + psDerivU H := by
  apply PowerSeries.ext; intro j
  simp [coeff_psDerivU]

theorem psDerivU_sub (F H : PowerSeries (PowerSeries ℚ)) :
    psDerivU (F - H) = psDerivU F - psDerivU H := by
  apply PowerSeries.ext; intro j
  simp [coeff_psDerivU]

theorem psDerivU_mul (F H : PowerSeries (PowerSeries ℚ)) :
    psDerivU (F * H) = psDerivU F * H + F * psDerivU H := by
  apply PowerSeries.ext; intro j
  simp only [coeff_psDerivU, map_add, PowerSeries.coeff_mul, map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem psDerivU_C (f : PowerSeries ℚ) :
    psDerivU (PowerSeries.C f) = PowerSeries.C (PowerSeries.derivative ℚ f) := by
  apply PowerSeries.ext; intro j
  rw [coeff_psDerivU, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem psDerivU_X : psDerivU (PowerSeries.X : PowerSeries (PowerSeries ℚ)) = 0 := by
  apply PowerSeries.ext; intro j
  rw [coeff_psDerivU, PowerSeries.coeff_X]
  split_ifs <;> simp

theorem psDerivU_one : psDerivU (1 : PowerSeries (PowerSeries ℚ)) = 0 := by
  rw [show (1 : PowerSeries (PowerSeries ℚ)) = PowerSeries.C 1 from (map_one PowerSeries.C).symm,
    psDerivU_C, PowerSeries.derivative_one, map_zero]

theorem psDerivU_pow (F : PowerSeries (PowerSeries ℚ)) (k : ℕ) :
    psDerivU (F ^ k) = (k : PowerSeries (PowerSeries ℚ)) * F ^ (k - 1) * psDerivU F := by
  induction k with
  | zero => simp [psDerivU_one]
  | succ k ih =>
    rw [pow_succ, psDerivU_mul, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      rw [pow_succ]
      ring

/-- Quasilinear PDE in `(ℚ[[x]])[[u]]` form. -/
theorem quasilinear_pdeU :
    (1 - PowerSeries.X * GSeriesU) * psDerivU GSeriesU =
      PowerSeries.C PowerSeries.X + (1 + PowerSeries.X) * GSeriesU := by
  apply PowerSeries.ext; intro j
  rw [sub_mul, one_mul, map_sub, map_add, add_mul, one_mul, map_add, coeff_psDerivU, coeff_GSeriesU]
  cases j with
  | zero =>
    rw [mul_assoc, coeff_zero_X_mul_ps, coeff_zero_X_mul_ps,
      PowerSeries.coeff_zero_C, sub_zero, add_zero]
    exact deriv_gSeries_zero
  | succ k =>
    rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero k), zero_add, coeff_GSeriesU]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [coeff_psDerivU, coeff_GSeriesU]
    rw [deriv_gSeries_succ k]
    ring

/-- Uniqueness of the quasilinear PDE in `(ℚ[[x]])[[u]]`. -/
theorem quasilinear_pdeU_unique {H : PowerSeries (PowerSeries ℚ)}
    (h0 : ∀ j : ℕ, PowerSeries.constantCoeff (PowerSeries.coeff j H) = 0)
    (hpde : (1 - PowerSeries.X * H) * psDerivU H =
      PowerSeries.C PowerSeries.X + (1 + PowerSeries.X) * H) :
    H = GSeriesU := by
  apply PowerSeries.ext; intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [coeff_GSeriesU]
    have hcoeff := congrArg (PowerSeries.coeff j) hpde
    rw [sub_mul, one_mul, map_sub, map_add, add_mul, one_mul, map_add, coeff_psDerivU] at hcoeff
    cases j with
    | zero =>
      rw [mul_assoc, coeff_zero_X_mul_ps, coeff_zero_X_mul_ps,
        PowerSeries.coeff_zero_C, sub_zero, add_zero] at hcoeff
      have hdiff : PowerSeries.derivative ℚ (PowerSeries.coeff 0 H - gSeries 0) =
          PowerSeries.coeff 0 H - gSeries 0 := by
        rw [map_sub, hcoeff, deriv_gSeries_zero]
        ring
      have hconst : PowerSeries.constantCoeff (PowerSeries.coeff 0 H - gSeries 0) = 0 := by
        rw [map_sub, h0 0, constantCoeff_gSeries, sub_self]
      exact sub_eq_zero.mp (ps_eq_zero_of_deriv_eq_self hdiff hconst)
    | succ k =>
      rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero k), zero_add] at hcoeff
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
      have hsum :
          ∑ q ∈ range (k + 1),
            PowerSeries.coeff q H * PowerSeries.coeff (k - q) (psDerivU H) =
          ∑ q ∈ range (k + 1), gSeries q * PowerSeries.derivative ℚ (gSeries (k - q)) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.mem_range] at hq
        rw [coeff_psDerivU, ih q (by omega), ih (k - q) (by omega), coeff_GSeriesU, coeff_GSeriesU]
      have hk : PowerSeries.coeff k H = gSeries k := by
        simpa [coeff_GSeriesU] using ih k (Nat.lt_succ_self k)
      rw [hsum, hk] at hcoeff
      have hdiff : PowerSeries.derivative ℚ (PowerSeries.coeff (k + 1) H - gSeries (k + 1)) =
          PowerSeries.coeff (k + 1) H - gSeries (k + 1) := by
        rw [map_sub, deriv_gSeries_succ k]
        linear_combination hcoeff
      have hconst : PowerSeries.constantCoeff (PowerSeries.coeff (k + 1) H - gSeries (k + 1)) = 0 := by
        rw [map_sub, h0 (k + 1), constantCoeff_gSeries, sub_self]
      exact sub_eq_zero.mp (ps_eq_zero_of_deriv_eq_self hdiff hconst)

/-- Uniqueness of the quasilinear PDE in `(ℚ[[u]])[[x]]`. -/
theorem quasilinear_pde_unique {H : PowerSeries (PowerSeries ℚ)}
    (h0 : PowerSeries.constantCoeff H = 0)
    (hpde : (1 - PowerSeries.C PowerSeries.X * H) * psDerivX H =
      PowerSeries.X + PowerSeries.C (1 + PowerSeries.X) * H) :
    H = GSeries := by
  let HU : PowerSeries (PowerSeries ℚ) :=
    PowerSeries.mk fun j => PowerSeries.mk fun n => PowerSeries.coeff j (PowerSeries.coeff n H)
  have hHU0 : ∀ j : ℕ, PowerSeries.constantCoeff (PowerSeries.coeff j HU) = 0 := by
    intro j
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [HU, PowerSeries.coeff_mk]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]
  have hHU_pde : (1 - PowerSeries.X * HU) * psDerivU HU =
      PowerSeries.C PowerSeries.X + (1 + PowerSeries.X) * HU := by
    ext j n
    have h := congrArg (fun F => PowerSeries.coeff j (PowerSeries.coeff n F)) hpde
    simp only [sub_mul, one_mul, map_sub, map_add] at h ⊢
    have hD : ∀ j' n', PowerSeries.coeff n' (PowerSeries.coeff j' (psDerivU HU)) =
        PowerSeries.coeff j' (PowerSeries.coeff n' (psDerivX H)) := by
      intro j' n'
      rw [coeff_psDerivU, PowerSeries.coeff_derivative, coeff_psDerivX]
      have hcast : ((n' : PowerSeries ℚ) + 1) = PowerSeries.C ((n' : ℚ) + 1) := by simp
      rw [hcast, mul_comm (PowerSeries.coeff (n' + 1) H), PowerSeries.coeff_C_mul]
      simp only [HU, PowerSeries.coeff_mk]
      ring
    have hmul :
        PowerSeries.coeff n (PowerSeries.coeff j (PowerSeries.X * HU * psDerivU HU)) =
        PowerSeries.coeff j (PowerSeries.coeff n (PowerSeries.C PowerSeries.X * H * psDerivX H)) := by
      rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul]
      cases j with
      | zero =>
        rw [coeff_zero_X_mul_ps, coeff_zero_X_mul_ps, map_zero]
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum, map_sum]
        simp_rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hD (k - q) (n - a)]
        simp only [HU, PowerSeries.coeff_mk]
    have hX :
        PowerSeries.coeff n (PowerSeries.coeff j (PowerSeries.C (PowerSeries.X : PowerSeries ℚ))) =
        PowerSeries.coeff j (PowerSeries.coeff n (PowerSeries.X : PowerSeries (PowerSeries ℚ))) := by
      rw [PowerSeries.coeff_C, PowerSeries.coeff_X]
      split_ifs with h1 h2 h2
      · subst h1 h2; simp [PowerSeries.coeff_X]
      · simp [PowerSeries.coeff_X, h2]
      · subst h2; simp [PowerSeries.coeff_one, h1]
      · simp
    have hR :
        PowerSeries.coeff n (PowerSeries.coeff j ((1 + PowerSeries.X) * HU)) =
        PowerSeries.coeff j (PowerSeries.coeff n (PowerSeries.C (1 + PowerSeries.X) * H)) := by
      rw [PowerSeries.coeff_C_mul, add_mul, add_mul, one_mul, one_mul, map_add, map_add, map_add]
      cases j with
      | zero =>
        rw [coeff_zero_X_mul_ps, coeff_zero_X_mul_ps, map_zero]
        simp [HU]
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
        simp [HU]
    rw [hD j n, hmul, hX, hR]
    simpa [map_add] using h
  have hEq : HU = GSeriesU := quasilinear_pdeU_unique hHU0 hHU_pde
  ext n j
  have h1 := congrArg (fun F => PowerSeries.coeff n (PowerSeries.coeff j F)) hEq
  simpa [HU, GSeries, GSeriesU] using h1

end ReaddyModuli
