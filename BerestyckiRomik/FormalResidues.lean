module

public import BerestyckiRomik.Defs
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

@[expose] public section

open Finset PowerSeries

namespace BerestyckiRomik

noncomputable section

/-!
# Formal Residue & Change-of-Variables Engine in `ℚ⟦X⟧`

Purely algebraic formal power series engine powering Lemma 3 (eqs. 5, 6, 7):
1. `coeff_X_mul_deriv_sub_nsmul`: exact-derivative vanishing `[u^K](u G' - K G) = 0`.
2. `coeff_subst_change_of_var`: formal Lagrange–Bürmann residue invariance
   `[w^N] f(w) = [u^N] (f(u ψ(u)) * ψ(u)^{-(N+1)} * (u ψ(u))')`.
3. `binomialSeries` algebra: derivative, half-integer powers, uniqueness of unit square roots,
   and half-integer binomial-Catalan identity `4^j * choose (1/2) j = (-1)^(j-1) * 2 * C_{j-1}`.
4. Catalan generating function `M_series` and shifted Euler operator identity:
   `X * X_a(D) M + (2/3) X_a(-1) = (1/3) P_a^*(X) * (1 + X)^{-5/2}`.
-/

/-- Fundamental exact-derivative vanishing lemma: for any `K : ℕ` and `G : ℚ⟦X⟧`,
`[X^K] (X * G' - K * G) = 0`. -/
lemma coeff_X_mul_deriv_sub_nsmul (K : ℕ) (G : ℚ⟦X⟧) :
    PowerSeries.coeff K (PowerSeries.X * d⁄dX G - C (K : ℚ) * G) = 0 := by
  rw [map_sub, PowerSeries.coeff_C_mul]
  cases K with
  | zero =>
    simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- Uniqueness of square roots with constant term `1` in `ℚ⟦X⟧`. -/
lemma eq_of_sq_eq_of_constantCoeff_eq_one {f g : ℚ⟦X⟧}
    (hsq : f ^ 2 = g ^ 2) (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    f = g := by
  have hmul : (f - g) * (f + g) = 0 := by
    calc
      (f - g) * (f + g) = f ^ 2 - g ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  have hcc : constantCoeff (f + g) ≠ 0 := by
    rw [map_add, hf, hg]; norm_num
  have h0 : f - g = 0 := by
    calc
      f - g = (f - g) * 1 := (mul_one _).symm
      _ = (f - g) * ((f + g) * (f + g)⁻¹) := by rw [PowerSeries.mul_inv_cancel _ hcc]
      _ = ((f - g) * (f + g)) * (f + g)⁻¹ := by ring
      _ = 0 := by rw [hmul, zero_mul]
  exact sub_eq_zero.mp h0

/-- Derivative of an inverse power `(ψ⁻¹) ^ m`. -/
lemma derivative_inv_pow (ψ : ℚ⟦X⟧) (m : ℕ) :
    d⁄dX (ψ⁻¹ ^ m) = -(C (m : ℚ)) * ψ⁻¹ ^ (m + 1) * d⁄dX ψ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, (PowerSeries.derivative (R := ℚ)).leibniz, ih, PowerSeries.derivative_inv']
    simp only [smul_eq_mul, map_add, map_one, Nat.cast_add, Nat.cast_one]
    have hpow : ψ⁻¹ ^ (m + 1 + 1) = ψ⁻¹ ^ (m + 1) * ψ⁻¹ := pow_succ _ _
    have hpow2 : ψ⁻¹ ^ (m + 1) = ψ⁻¹ ^ m * ψ⁻¹ := pow_succ _ _
    rw [hpow, hpow2]
    ring

/-- Auxiliary lemma: `coeff N (X ^ k * f) = 0` whenever `N < k`. -/
lemma coeff_X_pow_mul_eq_zero_of_lt {N k : ℕ} (h : N < k) (f : ℚ⟦X⟧) :
    PowerSeries.coeff N (PowerSeries.X ^ k * f) = 0 := by
  induction k generalizing N with
  | zero => omega
  | succ k ih =>
    cases N with
    | zero =>
      rw [pow_succ, mul_assoc]
      simp
    | succ n =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]
      exact ih (by omega)

/-- Auxiliary lemma: `coeff N (X ^ k * f) = coeff (N - k) f` whenever `k ≤ N`. -/
lemma coeff_X_pow_mul_of_le {N k : ℕ} (h : k ≤ N) (f : ℚ⟦X⟧) :
    PowerSeries.coeff N (PowerSeries.X ^ k * f) = PowerSeries.coeff (N - k) f := by
  induction k generalizing N with
  | zero => simp
  | succ k ih =>
    cases N with
    | zero => omega
    | succ n =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, ih (by omega), Nat.succ_sub_succ]

/-- Formal residue invariance for monomials `w ^ k` under `w = X * ψ`. -/
private lemma coeff_change_of_var_monomial (N k : ℕ) {ψ : ℚ⟦X⟧} (hψ : constantCoeff ψ ≠ 0) :
    PowerSeries.coeff N
      ((PowerSeries.X * ψ) ^ k * ψ⁻¹ ^ (N + 1) * d⁄dX (PowerSeries.X * ψ)) =
      if k = N then 1 else 0 := by
  have hmul_inv : ψ * ψ⁻¹ = 1 := PowerSeries.mul_inv_cancel ψ hψ
  have hderiv : d⁄dX (PowerSeries.X * ψ) = ψ + PowerSeries.X * d⁄dX ψ := by
    rw [(PowerSeries.derivative (R := ℚ)).leibniz, PowerSeries.derivative_X]
    simp [smul_eq_mul, add_comm]
  rw [mul_pow, hderiv]
  by_cases hlt : N < k
  · rw [ite_eq_right (by omega)]
    rw [mul_assoc, mul_assoc]
    exact coeff_X_pow_mul_eq_zero_of_lt hlt _
  · by_cases heq : k = N
    · subst heq
      rw [ite_eq_left rfl, mul_assoc, mul_assoc, coeff_X_pow_mul_of_le le_rfl, Nat.sub_self]
      have hcancel : ψ ^ k * (ψ⁻¹ ^ (k + 1) * (ψ + PowerSeries.X * d⁄dX ψ)) =
          1 + PowerSeries.X * (ψ⁻¹ * d⁄dX ψ) := by
        have h1 : ψ ^ k * ψ⁻¹ ^ k = 1 := by rw [← mul_pow, hmul_inv, one_pow]
        calc
          ψ ^ k * (ψ⁻¹ ^ (k + 1) * (ψ + PowerSeries.X * d⁄dX ψ))
              = (ψ ^ k * ψ⁻¹ ^ k) * (ψ * ψ⁻¹ + PowerSeries.X * (ψ⁻¹ * d⁄dX ψ)) := by
                rw [pow_succ]; ring
          _ = 1 + PowerSeries.X * (ψ⁻¹ * d⁄dX ψ) := by rw [h1, hmul_inv, one_mul]
      rw [hcancel]
      simp
    · have hkN : k < N := by omega
      rw [ite_eq_right heq, mul_assoc, mul_assoc, coeff_X_pow_mul_of_le (by omega)]
      set m : ℕ := N - k with hm_def
      have hm_pos : 1 ≤ m := by omega
      have hN1 : N + 1 = k + (m + 1) := by omega
      have hcancel : ψ ^ k * (ψ⁻¹ ^ (N + 1) * (ψ + PowerSeries.X * d⁄dX ψ)) =
          ψ⁻¹ ^ m + PowerSeries.X * (ψ⁻¹ ^ (m + 1) * d⁄dX ψ) := by
        have h1 : ψ ^ k * ψ⁻¹ ^ k = 1 := by rw [← mul_pow, hmul_inv, one_pow]
        calc
          ψ ^ k * (ψ⁻¹ ^ (N + 1) * (ψ + PowerSeries.X * d⁄dX ψ))
              = (ψ ^ k * ψ⁻¹ ^ k) * (ψ⁻¹ ^ (m + 1) * (ψ + PowerSeries.X * d⁄dX ψ)) := by
                rw [hN1, pow_add]; ring
          _ = ψ⁻¹ ^ m * (ψ * ψ⁻¹) + PowerSeries.X * (ψ⁻¹ ^ (m + 1) * d⁄dX ψ) := by
                rw [h1, one_mul, pow_succ]; ring
          _ = ψ⁻¹ ^ m + PowerSeries.X * (ψ⁻¹ ^ (m + 1) * d⁄dX ψ) := by
                rw [hmul_inv, mul_one]
      rw [hcancel]
      have hd := derivative_inv_pow ψ m
      have hsub : C (-(m : ℚ)) * (ψ⁻¹ ^ m + PowerSeries.X * (ψ⁻¹ ^ (m + 1) * d⁄dX ψ)) =
          PowerSeries.X * d⁄dX (ψ⁻¹ ^ m) - C (m : ℚ) * ψ⁻¹ ^ m := by
        rw [hd]
        simp only [map_neg]
        ring
      have hzero := coeff_X_mul_deriv_sub_nsmul m (ψ⁻¹ ^ m)
      rw [← hsub, PowerSeries.coeff_C_mul] at hzero
      have hm_ne : -(m : ℚ) ≠ 0 := by
        have : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        exact neg_ne_zero.mpr this
      exact (mul_eq_zero.mp hzero).resolve_left hm_ne

/-- **Formal Change of Variables for Coefficient Extraction in `ℚ⟦X⟧`**:
If `φ = X * ψ` with `constantCoeff ψ ≠ 0`, then for every `f : ℚ⟦X⟧` and `N : ℕ`,
`[w^N] f(w) = [u^N] (f(φ(u)) * ψ(u)^{-(N+1)} * φ'(u))`. -/
theorem coeff_subst_change_of_var (N : ℕ) (f : ℚ⟦X⟧) {ψ : ℚ⟦X⟧} (hψ : constantCoeff ψ ≠ 0) :
    PowerSeries.coeff N f =
      PowerSeries.coeff N (f.subst (PowerSeries.X * ψ) * ψ⁻¹ ^ (N + 1) *
        d⁄dX (PowerSeries.X * ψ)) := by
  have hhas : HasSubst (PowerSeries.X * ψ) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  -- Truncate `f` at `N + 1`: higher terms vanish in `coeff N` after substitution
  set p : Polynomial ℚ := PowerSeries.trunc (N + 1) f
  have htr_sub : f = (p : ℚ⟦X⟧) + PowerSeries.X ^ (N + 1) *
      PowerSeries.mk (fun k => PowerSeries.coeff (k + (N + 1)) f) := by
    ext k
    rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hk
    · rw [coeff_X_pow_mul_eq_zero_of_lt hk, add_zero]
    · rw [coeff_X_pow_mul_of_le (by omega), PowerSeries.coeff_mk, zero_add]
      rw [Nat.sub_add_cancel (by omega)]
  set rest : ℚ⟦X⟧ := PowerSeries.mk (fun k => PowerSeries.coeff (k + (N + 1)) f)
  have hsubst_split : f.subst (PowerSeries.X * ψ) =
      (p : ℚ⟦X⟧).subst (PowerSeries.X * ψ) +
        (PowerSeries.X * ψ) ^ (N + 1) * rest.subst (PowerSeries.X * ψ) := by
    conv_lhs => rw [htr_sub]
    rw [PowerSeries.subst_add hhas, PowerSeries.subst_mul hhas, PowerSeries.subst_pow hhas,
      PowerSeries.subst_X hhas]
  rw [hsubst_split, add_mul, add_mul, map_add]
  have hrest_zero : PowerSeries.coeff N
      ((PowerSeries.X * ψ) ^ (N + 1) * rest.subst (PowerSeries.X * ψ) *
        ψ⁻¹ ^ (N + 1) * d⁄dX (PowerSeries.X * ψ)) = 0 := by
    rw [mul_pow, mul_assoc, mul_assoc, mul_assoc]
    exact coeff_X_pow_mul_eq_zero_of_lt (Nat.lt_succ_self N) _
  rw [hrest_zero, add_zero]
  -- Expand `(p : ℚ⟦X⟧).subst (X * ψ)` as a finite sum over `k ∈ range (N + 1)`
  have hp_eq : (p : ℚ⟦X⟧) = ∑ k ∈ Finset.range (N + 1),
      C (PowerSeries.coeff k f) * PowerSeries.X ^ k := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, map_sum]
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (N + 1)) n]
    simp [Finset.mem_range]
  rw [hp_eq, ← PowerSeries.coe_substAlgHom hhas, map_sum]
  simp only [PowerSeries.coe_substAlgHom hhas, PowerSeries.subst_mul hhas, PowerSeries.subst_C,
    PowerSeries.subst_pow hhas, PowerSeries.subst_X hhas]
  change PowerSeries.coeff N f =
    PowerSeries.coeff N ((∑ x ∈ Finset.range (N + 1),
      C (PowerSeries.coeff x f) * (PowerSeries.X * ψ) ^ x) * ψ⁻¹ ^ (N + 1) *
      d⁄dX (PowerSeries.X * ψ))
  rw [Finset.sum_mul, Finset.sum_mul, map_sum]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      PowerSeries.coeff N
        (C (PowerSeries.coeff k f) * (PowerSeries.X * ψ) ^ k * ψ⁻¹ ^ (N + 1) *
          d⁄dX (PowerSeries.X * ψ)) =
        if k = N then PowerSeries.coeff N f else 0 := by
    intro k _
    rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, ← mul_assoc,
      coeff_change_of_var_monomial N k hψ]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hterm]
  simp

/-! ### `binomialSeries` properties and half-integer Catalan formula -/

lemma derivative_binomialSeries (r : ℚ) :
    d⁄dX (binomialSeries ℚ r) = C r * binomialSeries ℚ (r - 1) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, binomialSeries_coeff,
    binomialSeries_coeff]
  simp only [smul_eq_mul, mul_one]
  rw [Ring_choose_eq_descFact_div, Ring_choose_eq_descFact_div, descFact_succ', Nat.factorial_succ]
  have hne1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hne2 : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hne1, hne2]

lemma binomialSeries_sub (r s : ℚ) :
    binomialSeries ℚ (r - s) = binomialSeries ℚ r * (binomialSeries ℚ s)⁻¹ := by
  have hcc : constantCoeff (binomialSeries ℚ s) ≠ 0 := by simp
  have h1 : binomialSeries ℚ (r - s) * binomialSeries ℚ s = binomialSeries ℚ r := by
    rw [← binomialSeries_add, sub_add_cancel]
  calc
    binomialSeries ℚ (r - s) = binomialSeries ℚ (r - s) * 1 := (mul_one _).symm
    _ = binomialSeries ℚ (r - s) * (binomialSeries ℚ s * (binomialSeries ℚ s)⁻¹) := by
      rw [PowerSeries.mul_inv_cancel _ hcc]
    _ = (binomialSeries ℚ (r - s) * binomialSeries ℚ s) * (binomialSeries ℚ s)⁻¹ := by ring
    _ = binomialSeries ℚ r * (binomialSeries ℚ s)⁻¹ := by rw [h1]

lemma binomialSeries_neg (r : ℚ) :
    binomialSeries ℚ (-r) = (binomialSeries ℚ r)⁻¹ := by
  simpa using binomialSeries_sub 0 r

lemma binomialSeries_nsmul (n : ℕ) (r : ℚ) :
    binomialSeries ℚ ((n : ℚ) * r) = binomialSeries ℚ r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, binomialSeries_add, ih, pow_succ]

lemma binomialSeries_half_sq :
    binomialSeries ℚ (1 / 2 : ℚ) ^ 2 = 1 + PowerSeries.X := by
  rw [← binomialSeries_nsmul]
  have h1 : ((2 : ℕ) : ℚ) * (1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
  rw [h1, binomialSeries_nat]
  simp

lemma binomialSeries_neg_five_halves :
    binomialSeries ℚ (-5 / 2 : ℚ) = (binomialSeries ℚ (1 / 2 : ℚ) ^ 5)⁻¹ := by
  rw [show (-5 / 2 : ℚ) = -(5 * (1 / 2 : ℚ)) by norm_num, binomialSeries_neg,
    ← binomialSeries_nsmul]
  norm_num

lemma binomialSeries_neg_three_halves :
    binomialSeries ℚ (-3 / 2 : ℚ) = (binomialSeries ℚ (1 / 2 : ℚ) ^ 3)⁻¹ := by
  rw [show (-3 / 2 : ℚ) = -(3 * (1 / 2 : ℚ)) by norm_num, binomialSeries_neg,
    ← binomialSeries_nsmul]
  norm_num

lemma binomialSeries_neg_half :
    binomialSeries ℚ (-1 / 2 : ℚ) = (binomialSeries ℚ (1 / 2 : ℚ))⁻¹ := by
  rw [show (-1 / 2 : ℚ) = -(1 / 2 : ℚ) by norm_num, binomialSeries_neg]

/-- Exact formula `4 ^ j * choose (1 / 2) j = (-1) ^ (j - 1) * 2 * C_{j - 1}` for `j ≥ 1`. -/
lemma four_pow_choose_half (j : ℕ) (hj : 1 ≤ j) :
    (4 : ℚ) ^ j * Ring.choose (1 / 2 : ℚ) j = (-1 : ℚ) ^ (j - 1) * 2 * (catalan (j - 1) : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  clear hj
  change (4 : ℚ) ^ (m + 1) * Ring.choose (1 / 2 : ℚ) (m + 1) =
    (-1 : ℚ) ^ m * 2 * (catalan m : ℚ)
  induction m with
  | zero =>
    rw [Ring_choose_eq_descFact_div]
    norm_num [descFact, catalan_zero]
  | succ m ih =>
    have hstep : Ring.choose (1 / 2 : ℚ) (m + 2) =
        Ring.choose (1 / 2 : ℚ) (m + 1) * ((1 / 2 : ℚ) - ((m + 1 : ℕ) : ℚ)) /
          ((m + 2 : ℕ) : ℚ) := by
      rw [Ring_choose_eq_descFact_div, Ring_choose_eq_descFact_div, descFact_succ,
        Nat.factorial_succ (m + 1)]
      have hne1 : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp [hne1, hne2]; ring
    rw [hstep, pow_succ]
    have hr := catalan_succ_ratio m
    have hne : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    calc
      (4 : ℚ) ^ (m + 1) * 4 *
          (Ring.choose (1 / 2 : ℚ) (m + 1) * (1 / 2 - ↑(m + 1)) / ↑(m + 2))
          = ((4 : ℚ) ^ (m + 1) * Ring.choose (1 / 2 : ℚ) (m + 1)) *
            (4 * (1 / 2 - ↑(m + 1)) / ↑(m + 2)) := by ring
      _ = ((-1 : ℚ) ^ m * 2 * (catalan m : ℚ)) * (4 * (1 / 2 - ↑(m + 1)) / ↑(m + 2)) := by
            rw [ih]
      _ = (-1 : ℚ) ^ (m + 1) * 2 * (2 * (2 * (m : ℚ) + 1) * (catalan m : ℚ)) / ↑(m + 2) := by
            push_cast; rw [pow_succ]; ring
      _ = (-1 : ℚ) ^ (m + 1) * 2 * (↑(m + 2) * (catalan (m + 1) : ℚ)) / ↑(m + 2) := by
            rw [← hr]
      _ = (-1 : ℚ) ^ (m + 1) * 2 * (catalan (m + 1) : ℚ) := by
            field_simp [hne]

/-- Exact formula `choose (-1 / 2) n = (-1) ^ n * (2n choose n) / 4 ^ n`. -/
lemma choose_neg_half (n : ℕ) :
    Ring.choose (-1 / 2 : ℚ) n = (-1 : ℚ) ^ n * ((Nat.centralBinom n : ℕ) : ℚ) / (4 : ℚ) ^ n := by
  induction n with
  | zero =>
    rw [Ring_choose_eq_descFact_div]
    norm_num [descFact, Nat.centralBinom_zero]
  | succ n ih =>
    have hstep : Ring.choose (-1 / 2 : ℚ) (n + 1) =
        Ring.choose (-1 / 2 : ℚ) n * ((-1 / 2 : ℚ) - (n : ℚ)) / ((n + 1 : ℕ) : ℚ) := by
      rw [Ring_choose_eq_descFact_div, Ring_choose_eq_descFact_div, descFact_succ,
        Nat.factorial_succ n]
      have hne1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp [hne1, hne2]
    have hcb : ((n + 1 : ℕ) : ℚ) * (Nat.centralBinom (n + 1) : ℚ) =
        2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) := by
      have hnat := Nat.succ_mul_centralBinom_succ n
      have hq : ((n + 1 : ℕ) : ℚ) * (Nat.centralBinom (n + 1) : ℚ) =
          ((2 * (2 * n + 1) : ℕ) : ℚ) * (Nat.centralBinom n : ℚ) := by exact_mod_cast hnat
      push_cast at hq ⊢; linarith
    have hne1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hne2 : (4 : ℚ) ^ n ≠ 0 := by positivity
    rw [hstep, ih, pow_succ (-1 : ℚ), pow_succ (4 : ℚ)]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc
      (-1 : ℚ) ^ n * ↑n.centralBinom / 4 ^ n * (-1 / 2 - ↑n) * (4 ^ n * 4)
          = (-1 : ℚ) ^ n * (-1) * (2 * (2 * (n : ℚ) + 1) * ↑n.centralBinom) := by
            field_simp [hne2]; ring
      _ = (-1 : ℚ) ^ n * (-1) * (↑(n + 1) * ↑(n + 1).centralBinom) := by rw [← hcb]
      _ = (-1 : ℚ) ^ n * -1 * ↑(n + 1).centralBinom * ↑(n + 1) := by ring

/-! ### Catalan generating series `M_series`, `p_i`, `P_star`, and Euler operator -/

/-- Catalan series `M(v) = ∑_{j ≥ 1} (j C_j / (2j - 1)) (-v/4)^j`. -/
def M_series : ℚ⟦X⟧ :=
  PowerSeries.mk fun j =>
    if j = 0 then 0
    else (-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) / ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1))

/-- Exact closed form `3 * X * M(X) = -2 + (2 - X) * (1 + X)^{1/2}`. -/
lemma three_mul_X_mul_M_series :
    C (3 : ℚ) * (PowerSeries.X * M_series) =
      C (-2 : ℚ) + (C (2 : ℚ) - PowerSeries.X) * binomialSeries ℚ (1 / 2 : ℚ) := by
  ext n
  cases n with
  | zero =>
    simp
  | succ m =>
    cases m with
    | zero =>
      simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_add, map_sub,
        PowerSeries.coeff_C, M_series, PowerSeries.coeff_mk, ↓reduceIte, mul_zero,
        zero_add, sub_mul, binomialSeries_coeff, smul_eq_mul]
      rw [Ring.choose_one_right, Ring.choose_zero_right]
      norm_num
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hlin := catalan_linear_comb (k + 1) hk1
      simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_add, sub_mul, map_sub,
        PowerSeries.coeff_C, M_series, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
        zero_add, binomialSeries_coeff, smul_eq_mul, mul_one]
      have h1 := four_pow_choose_half (k + 2) (by omega)
      have h2 := four_pow_choose_half (k + 1) (by omega)
      have hsub1 : k + 2 - 1 = k + 1 := by omega
      have hsub2 : k + 1 - 1 = k := by omega
      rw [hsub1] at h1
      rw [hsub2] at h2 hlin
      have h4ne1 : (4 : ℚ) ^ (k + 2) ≠ 0 := by positivity
      have h4ne2 : (4 : ℚ) ^ (k + 1) ≠ 0 := by positivity
      have hc1 : Ring.choose (1 / 2 : ℚ) (k + 2) =
          (-1 : ℚ) ^ (k + 1) * 2 * (catalan (k + 1) : ℚ) / (4 : ℚ) ^ (k + 2) := by
        rw [eq_div_iff h4ne1, mul_comm]; exact h1
      have hc2 : Ring.choose (1 / 2 : ℚ) (k + 1) =
          (-1 : ℚ) ^ k * 2 * (catalan k : ℚ) / (4 : ℚ) ^ (k + 1) := by
        rw [eq_div_iff h4ne2, mul_comm]; exact h2
      rw [hc1, hc2]
      have h2k : 2 * ((k + 1 : ℕ) : ℚ) - 1 ≠ 0 := by push_cast; linarith
      have hcomb : 3 * (((k + 1 : ℕ) : ℚ) * (catalan (k + 1) : ℚ) / (2 * ((k + 1 : ℕ) : ℚ) - 1)) =
          (catalan (k + 1) : ℚ) + 2 * (catalan k : ℚ) := by
        rw [hlin]; ring
      calc
        3 * ((-1 : ℚ) ^ (k + 1) * ↑(k + 1) * ↑(catalan (k + 1)) /
            (4 ^ (k + 1) * (2 * ↑(k + 1) - 1)))
            = (-1 : ℚ) ^ (k + 1) / (4 : ℚ) ^ (k + 1) *
              (3 * (↑(k + 1) * ↑(catalan (k + 1)) / (2 * ↑(k + 1) - 1))) := by
              field_simp [h4ne2, h2k]
        _ = (-1 : ℚ) ^ (k + 1) / (4 : ℚ) ^ (k + 1) *
              ((catalan (k + 1) : ℚ) + 2 * (catalan k : ℚ)) := by rw [hcomb]
        _ = 2 * ((-1 : ℚ) ^ (k + 1) * 2 * ↑(catalan (k + 1)) / 4 ^ (k + 2)) -
              (-1 : ℚ) ^ k * 2 * ↑(catalan k) / 4 ^ (k + 1) := by
            rw [pow_succ (4 : ℚ), pow_succ (-1 : ℚ)]
            field_simp [h4ne2]; ring

/-- Euler operator `D f = X * f'` on `ℚ⟦X⟧`. -/
def eulerOp (f : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.X * d⁄dX f

lemma coeff_eulerOp (f : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (eulerOp f) = (n : ℚ) * PowerSeries.coeff n f := by
  unfold eulerOp
  cases n with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; ring

lemma coeff_iterate_eulerOp (i : ℕ) (f : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (eulerOp^[i] f) = (n : ℚ) ^ i * PowerSeries.coeff n f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', coeff_eulerOp, ih, pow_succ']
    ring

/-- Shifted Euler operator `(D - 1) f = X * f' - f`. -/
def shiftEulerOp (f : ℚ⟦X⟧) : ℚ⟦X⟧ := eulerOp f - f

lemma X_mul_eulerOp (f : ℚ⟦X⟧) :
    PowerSeries.X * eulerOp f = shiftEulerOp (PowerSeries.X * f) := by
  unfold shiftEulerOp eulerOp
  rw [(PowerSeries.derivative (R := ℚ)).leibniz, PowerSeries.derivative_X]
  simp only [smul_eq_mul, mul_one]
  ring

lemma X_mul_iterate_eulerOp (i : ℕ) (f : ℚ⟦X⟧) :
    PowerSeries.X * (eulerOp^[i] f) = shiftEulerOp^[i] (PowerSeries.X * f) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', X_mul_eulerOp, ih]

lemma shiftEulerOp_C (c : ℚ) : shiftEulerOp (C c) = -C c := by
  simp [shiftEulerOp, eulerOp]

lemma iterate_shiftEulerOp_C (i : ℕ) (c : ℚ) :
    shiftEulerOp^[i] (C c) = C ((-1 : ℚ) ^ i * c) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, shiftEulerOp_C, pow_succ']
    simp [map_mul, map_neg]

lemma shiftEulerOp_add (f g : ℚ⟦X⟧) :
    shiftEulerOp (f + g) = shiftEulerOp f + shiftEulerOp g := by
  simp only [shiftEulerOp, eulerOp, map_add, mul_add]
  ring

lemma iterate_shiftEulerOp_add (i : ℕ) (f g : ℚ⟦X⟧) :
    shiftEulerOp^[i] (f + g) = shiftEulerOp^[i] f + shiftEulerOp^[i] g := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, shiftEulerOp_add]

lemma shiftEulerOp_C_mul (c : ℚ) (f : ℚ⟦X⟧) :
    shiftEulerOp (C c * f) = C c * shiftEulerOp f := by
  simp only [shiftEulerOp, eulerOp, (PowerSeries.derivative (R := ℚ)).leibniz, PowerSeries.derivative_C, smul_eq_mul,
    mul_zero, add_zero]
  ring

lemma iterate_shiftEulerOp_C_mul (i : ℕ) (c : ℚ) (f : ℚ⟦X⟧) :
    shiftEulerOp^[i] (C c * f) = C c * shiftEulerOp^[i] f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, shiftEulerOp_C_mul]

/-- Recurrence polynomials `p_i(v)` from eq. (3) of `DYADIC-KERNEL.md`. -/
def pRec : ℕ → Polynomial ℚ
  | 0 => Polynomial.C 2 - Polynomial.X
  | i + 1 =>
    (1 + Polynomial.X) * (Polynomial.X * Polynomial.derivative (pRec i) - pRec i) +
      Polynomial.C ((1 / 2 : ℚ) - (i : ℚ)) * Polynomial.X * pRec i

/-- Polynomial `P_a^*(v) = ∑_{i=0}^3 x_i(a) (1 + v)^{3 - i} p_i(v)` from eq. (3). -/
def P_star (a : ℚ) : Polynomial ℚ :=
  ∑ i : Fin 4, Polynomial.C (xCoeff a i) * (1 + Polynomial.X) ^ (3 - (i : ℕ)) * pRec i

/-- Action of `(D - 1)` on `p_i(v) * (1 + v)^{1/2 - i}`. -/
lemma shiftEulerOp_pRec_mul_binom (i : ℕ) :
    shiftEulerOp ((pRec i : ℚ⟦X⟧) * binomialSeries ℚ ((1 / 2 : ℚ) - (i : ℚ))) =
      (pRec (i + 1) : ℚ⟦X⟧) * binomialSeries ℚ ((1 / 2 : ℚ) - ((i + 1 : ℕ) : ℚ)) := by
  unfold shiftEulerOp eulerOp
  rw [(PowerSeries.derivative (R := ℚ)).leibniz, PowerSeries.derivative_coe, derivative_binomialSeries]
  have hexp : ((1 / 2 : ℚ) - (i : ℚ)) - 1 = (1 / 2 : ℚ) - ((i + 1 : ℕ) : ℚ) := by
    push_cast; ring
  rw [hexp]
  have hQ : binomialSeries ℚ ((1 / 2 : ℚ) - (i : ℚ)) =
      (1 + PowerSeries.X) * binomialSeries ℚ ((1 / 2 : ℚ) - ((i + 1 : ℕ) : ℚ)) := by
    have h1 : binomialSeries ℚ (1 : ℚ) = 1 + PowerSeries.X := by
      simpa using binomialSeries_nat (R := ℚ) (A := ℚ) 1
    rw [← h1, ← binomialSeries_add]
    congr 1; push_cast; ring
  rw [hQ]
  simp only [pRec, smul_eq_mul, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C]
  ring

lemma iterate_shiftEulerOp_p0 (i : ℕ) :
    shiftEulerOp^[i] ((pRec 0 : ℚ⟦X⟧) * binomialSeries ℚ (1 / 2 : ℚ)) =
      (pRec i : ℚ⟦X⟧) * binomialSeries ℚ ((1 / 2 : ℚ) - (i : ℚ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, shiftEulerOp_pRec_mul_binom]

/-- `X_a(D) M(v)` as a power series in `ℚ⟦X⟧`. -/
def Xa_D_M (a : ℚ) : ℚ⟦X⟧ :=
  ∑ i : Fin 4, C (xCoeff a i) * (eulerOp^[i] M_series)

lemma coeff_Xa_D_M (a : ℚ) (j : ℕ) :
    PowerSeries.coeff j (Xa_D_M a) =
      if j = 0 then 0
      else (-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 a j /
        ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) := by
  unfold Xa_D_M
  rw [map_sum]
  simp only [PowerSeries.coeff_C_mul, coeff_iterate_eulerOp]
  have hsum : ∑ i : Fin 4, xCoeff a i * ((j : ℚ) ^ (i : ℕ) * PowerSeries.coeff j M_series) =
      (∑ i : Fin 4, xCoeff a i * (j : ℚ) ^ (i : ℕ)) * PowerSeries.coeff j M_series := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, ← X1_eq_sum_xCoeff]
  unfold M_series
  rw [PowerSeries.coeff_mk]
  split_ifs with h
  · simp
  · ring

/-- **Master Pole-Free Identity in `ℚ⟦X⟧`**:
`X * X_a(D) M(X) + (2/3) X_a(-1) = (1/3) * P_a^*(X) * (1 + X)^{-5/2}`. -/
theorem X_mul_Xa_D_M_add_const (a : ℚ) :
    PowerSeries.X * Xa_D_M a + C ((2 / 3 : ℚ) * X1 a (-1)) =
      C (1 / 3 : ℚ) * (P_star a : ℚ⟦X⟧) * binomialSeries ℚ (-5 / 2 : ℚ) := by
  have hM3 : PowerSeries.X * M_series =
      C (1 / 3 : ℚ) * (C (-2 : ℚ) + (pRec 0 : ℚ⟦X⟧) * binomialSeries ℚ (1 / 2 : ℚ)) := by
    have h := three_mul_X_mul_M_series
    have h0 : (pRec 0 : ℚ⟦X⟧) = C (2 : ℚ) - PowerSeries.X := by
      simp [pRec]
    rw [h0]
    calc
      PowerSeries.X * M_series = C (1 / 3 : ℚ) * (C (3 : ℚ) * (PowerSeries.X * M_series)) := by
        rw [← mul_assoc, ← map_mul]; norm_num
      _ = C (1 / 3 : ℚ) * (C (-2 : ℚ) + (C 2 - PowerSeries.X) * binomialSeries ℚ (1 / 2 : ℚ)) := by
        rw [h]
  unfold Xa_D_M
  rw [Finset.mul_sum]
  have hterm : ∀ i : Fin 4,
      PowerSeries.X * (C (xCoeff a i) * eulerOp^[i] M_series) =
        C (1 / 3 : ℚ) * (C (xCoeff a i) *
          (C ((-1 : ℚ) ^ (i : ℕ) * (-2)) +
            (pRec i : ℚ⟦X⟧) * binomialSeries ℚ ((1 / 2 : ℚ) - ((i : ℕ) : ℚ)))) := by
    intro i
    calc
      PowerSeries.X * (C (xCoeff a i) * eulerOp^[i] M_series)
          = C (xCoeff a i) * (PowerSeries.X * eulerOp^[i] M_series) := by ring
      _ = C (xCoeff a i) * shiftEulerOp^[i] (PowerSeries.X * M_series) := by
          rw [X_mul_iterate_eulerOp]
      _ = C (xCoeff a i) * (C (1 / 3 : ℚ) *
          (shiftEulerOp^[i] (C (-2 : ℚ)) +
            shiftEulerOp^[i] ((pRec 0 : ℚ⟦X⟧) * binomialSeries ℚ (1 / 2 : ℚ)))) := by
          rw [hM3, iterate_shiftEulerOp_C_mul, iterate_shiftEulerOp_add]
      _ = C (1 / 3 : ℚ) * (C (xCoeff a i) *
          (C ((-1 : ℚ) ^ (i : ℕ) * (-2)) +
            (pRec i : ℚ⟦X⟧) * binomialSeries ℚ ((1 / 2 : ℚ) - ((i : ℕ) : ℚ)))) := by
          rw [iterate_shiftEulerOp_C, iterate_shiftEulerOp_p0]
          ring
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  have hsplit : (∑ i : Fin 4, C (1 / 3 : ℚ) * (C (xCoeff a i) *
        (C ((-1 : ℚ) ^ (i : ℕ) * (-2)) +
          (pRec i : ℚ⟦X⟧) * binomialSeries ℚ ((1 / 2 : ℚ) - ((i : ℕ) : ℚ))))) =
      C (1 / 3 : ℚ) * (∑ i : Fin 4, C (xCoeff a i * (-1 : ℚ) ^ (i : ℕ) * (-2))) +
      C (1 / 3 : ℚ) * (∑ i : Fin 4, C (xCoeff a i) * (pRec i : ℚ⟦X⟧) *
        binomialSeries ℚ ((1 / 2 : ℚ) - ((i : ℕ) : ℚ))) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul]
    ring
  rw [hsplit]
  have hconst : C (1 / 3 : ℚ) * (∑ i : Fin 4, C (xCoeff a i * (-1 : ℚ) ^ (i : ℕ) * (-2))) +
      C ((2 / 3 : ℚ) * X1 a (-1)) = 0 := by
    rw [← map_sum, ← map_mul, ← map_add]
    have hval : (1 / 3 : ℚ) * (∑ i : Fin 4, xCoeff a i * (-1 : ℚ) ^ (i : ℕ) * (-2)) +
        (2 / 3 : ℚ) * X1 a (-1) = 0 := by
      rw [X1_eq_sum_xCoeff, ← Finset.sum_mul]
      ring
    rw [hval, map_zero]
  have hmain : (∑ i : Fin 4, C (xCoeff a i) * (pRec i : ℚ⟦X⟧) *
        binomialSeries ℚ ((1 / 2 : ℚ) - ((i : ℕ) : ℚ))) =
      (P_star a : ℚ⟦X⟧) * binomialSeries ℚ (-5 / 2 : ℚ) := by
    have hPcoe : (P_star a : ℚ⟦X⟧) =
        ∑ i : Fin 4, ((Polynomial.C (xCoeff a i) * (1 + Polynomial.X) ^ (3 - (i : ℕ)) *
          pRec i : Polynomial ℚ) : ℚ⟦X⟧) := by
      unfold P_star
      ext n
      rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, map_sum]
      exact Finset.sum_congr rfl fun i _ => (Polynomial.coeff_coe _ n).symm
    rw [hPcoe, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ 3 := Nat.lt_succ_iff.mp i.isLt
    have hexp : (1 / 2 : ℚ) - ((i : ℕ) : ℚ) = ((3 - (i : ℕ) : ℕ) : ℚ) + (-5 / 2 : ℚ) := by
      rw [Nat.cast_sub hi]; push_cast; ring
    rw [hexp, binomialSeries_add, binomialSeries_nat]
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add,
      Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C]
    ring
  calc
    C (1 / 3 : ℚ) * (∑ i : Fin 4, C (xCoeff a i * (-1 : ℚ) ^ (i : ℕ) * (-2))) +
        C (1 / 3 : ℚ) * (∑ i : Fin 4, C (xCoeff a i) * (pRec i : ℚ⟦X⟧) *
          binomialSeries ℚ ((1 / 2 : ℚ) - ((i : ℕ) : ℚ))) +
        C ((2 / 3 : ℚ) * X1 a (-1))
        = (C (1 / 3 : ℚ) * (∑ i : Fin 4, C (xCoeff a i * (-1 : ℚ) ^ (i : ℕ) * (-2))) +
            C ((2 / 3 : ℚ) * X1 a (-1))) +
          C (1 / 3 : ℚ) * (∑ i : Fin 4, C (xCoeff a i) * (pRec i : ℚ⟦X⟧) *
            binomialSeries ℚ ((1 / 2 : ℚ) - ((i : ℕ) : ℚ))) := by ring
    _ = C (1 / 3 : ℚ) * (P_star a : ℚ⟦X⟧) * binomialSeries ℚ (-5 / 2 : ℚ) := by
        rw [hconst, zero_add, hmain, mul_assoc]

/-- Coefficient extraction of `(1 + w)^e * [w(1+w) * (X_a(D) M)(w(1+w)) + (2/3) X_a(-1)]`
gives the exact finite sum plus rational term used in Lemma 3 (5), (6), (7). -/
theorem coeff_subst_w_one_add_w (a e : ℚ) (N : ℕ) (hN : 1 ≤ N) :
    PowerSeries.coeff N
      (binomialSeries ℚ e *
        (C (1 / 3 : ℚ) * (P_star a : ℚ⟦X⟧) * binomialSeries ℚ (-5 / 2 : ℚ)).subst
          (PowerSeries.X * (1 + PowerSeries.X))) =
      (∑ j ∈ Finset.Icc 1 (N - 1),
        (-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 a j /
          ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
          Ring.choose (e + (j : ℚ) + 1) (N - 1 - j)) +
      (2 / 3 : ℚ) * X1 a (-1) * Ring.choose e N := by
  have hhas : HasSubst (PowerSeries.X * (1 + PowerSeries.X) : ℚ⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  rw [← X_mul_Xa_D_M_add_const a, PowerSeries.subst_add hhas, PowerSeries.subst_C,
    mul_add, map_add]
  have hconst : PowerSeries.coeff N (binomialSeries ℚ e * C ((2 / 3 : ℚ) * X1 a (-1))) =
      (2 / 3 : ℚ) * X1 a (-1) * Ring.choose e N := by
    rw [mul_comm, PowerSeries.coeff_C_mul, binomialSeries_coeff]
    simp [smul_eq_mul]
  change PowerSeries.coeff N
      (binomialSeries ℚ e * (PowerSeries.X * Xa_D_M a).subst (PowerSeries.X * (1 + PowerSeries.X))) +
      PowerSeries.coeff N (binomialSeries ℚ e * C ((2 / 3 : ℚ) * X1 a (-1))) = _
  rw [hconst]
  congr 1
  -- Truncate `X * Xa_D_M a` at `N + 1`
  set f : ℚ⟦X⟧ := PowerSeries.X * Xa_D_M a
  set p : Polynomial ℚ := PowerSeries.trunc (N + 1) f
  set rest : ℚ⟦X⟧ := PowerSeries.mk (fun k => PowerSeries.coeff (k + (N + 1)) f)
  have hf_eq : f = (p : ℚ⟦X⟧) + PowerSeries.X ^ (N + 1) * rest := by
    ext k
    rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hk
    · rw [coeff_X_pow_mul_eq_zero_of_lt hk, add_zero]
    · rw [coeff_X_pow_mul_of_le (by omega), PowerSeries.coeff_mk, zero_add]
      rw [Nat.sub_add_cancel (by omega)]
  set g : ℚ⟦X⟧ := PowerSeries.X * (1 + PowerSeries.X)
  have hsub : f.subst g =
      (p : ℚ⟦X⟧).subst g + g ^ (N + 1) * rest.subst g := by
    conv_lhs => rw [hf_eq]
    rw [PowerSeries.subst_add hhas, PowerSeries.subst_mul hhas, PowerSeries.subst_pow hhas,
      PowerSeries.subst_X hhas]
  rw [hsub, mul_add, map_add]
  have hrest0 : PowerSeries.coeff N
      (binomialSeries ℚ e * (g ^ (N + 1) * rest.subst g)) = 0 := by
    dsimp only [g]
    rw [mul_pow]
    have hre : binomialSeries ℚ e *
        (PowerSeries.X ^ (N + 1) * (1 + PowerSeries.X) ^ (N + 1) *
          rest.subst (PowerSeries.X * (1 + PowerSeries.X))) =
        PowerSeries.X ^ (N + 1) *
          (binomialSeries ℚ e * (1 + PowerSeries.X) ^ (N + 1) *
            rest.subst (PowerSeries.X * (1 + PowerSeries.X))) := by ring
    rw [hre]
    exact coeff_X_pow_mul_eq_zero_of_lt (Nat.lt_succ_self N) _
  rw [hrest0, add_zero]
  have hp_eq : (p : ℚ⟦X⟧) = ∑ k ∈ Finset.range (N + 1),
      C (PowerSeries.coeff k f) * PowerSeries.X ^ k := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, map_sum]
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (N + 1)) n]
    simp [Finset.mem_range]
  rw [hp_eq, ← PowerSeries.coe_substAlgHom hhas, map_sum]
  simp only [PowerSeries.coe_substAlgHom hhas, PowerSeries.subst_mul hhas, PowerSeries.subst_C,
    PowerSeries.subst_pow hhas, PowerSeries.subst_X hhas]
  change PowerSeries.coeff N
      (binomialSeries ℚ e * ∑ x ∈ Finset.range (N + 1),
        C (PowerSeries.coeff x f) * (PowerSeries.X * (1 + PowerSeries.X)) ^ x) = _
  rw [Finset.mul_sum, map_sum]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      PowerSeries.coeff N
        (binomialSeries ℚ e * (C (PowerSeries.coeff k f) *
          (PowerSeries.X * (1 + PowerSeries.X)) ^ k)) =
        PowerSeries.coeff k f * Ring.choose (e + (k : ℚ)) (N - k) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [mul_pow]
    have hre : binomialSeries ℚ e *
        (C (PowerSeries.coeff k f) * (PowerSeries.X ^ k * (1 + PowerSeries.X) ^ k)) =
        C (PowerSeries.coeff k f) *
          (PowerSeries.X ^ k * (binomialSeries ℚ e * (1 + PowerSeries.X) ^ k)) := by ring
    rw [hre, PowerSeries.coeff_C_mul, coeff_X_pow_mul_of_le (by omega),
      ← binomialSeries_nat (R := ℚ) (A := ℚ) k, ← binomialSeries_add, binomialSeries_coeff]
    simp [smul_eq_mul]
  rw [Finset.sum_congr rfl hterm]
  -- Drop `k = 0` and `k = 1` (since `coeff 0 f = 0` and `coeff 1 f = coeff 0 (Xa_D_M a) = 0`)
  -- and reindex `k = j + 1` for `j ∈ Icc 1 (N - 1)`
  have h0 : PowerSeries.coeff 0 f = 0 := by simp [f]
  have h1 : PowerSeries.coeff 1 f = 0 := by
    simp [f, coeff_Xa_D_M]
  cases N with
  | zero => omega
  | succ M =>
    cases M with
    | zero =>
      simp [Finset.sum_range_succ, h0, h1]
    | succ M' =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ', h0, h1]
      simp only [zero_mul, add_zero]
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
      · intro i1 _ i2 _ h; omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        refine ⟨j - 1, ?_, ?_⟩
        · simp only [Finset.mem_range]; omega
        · omega
      · intro i hi
        simp only [Finset.mem_range] at hi
        have hcf : PowerSeries.coeff (i + 1 + 1) f =
            (-1 : ℚ) ^ (i + 1) * ((i + 1 : ℕ) : ℚ) * (catalan (i + 1) : ℚ) * X1 a ((i + 1 : ℕ) : ℚ) /
              ((4 : ℚ) ^ (i + 1) * (2 * ((i + 1 : ℕ) : ℚ) - 1)) := by
          dsimp only [f]
          rw [PowerSeries.coeff_succ_X_mul, coeff_Xa_D_M]
          simp
        rw [hcf]
        have heq1 : e + ((i + 1 + 1 : ℕ) : ℚ) = e + ((i + 1 : ℕ) : ℚ) + 1 := by
          push_cast; ring
        have heq2 : M' + 1 + 1 - (i + 1 + 1) = M' + 1 + 1 - 1 - (i + 1) := by omega
        rw [heq1, heq2]

end

end BerestyckiRomik
