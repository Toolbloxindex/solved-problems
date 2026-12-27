module

public import BrakMooreASEP.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Rational Identities for the Five-Parameter ASEP Operators

This file proves all scalar rational identities needed for the five-diagonal bulk
commutator `sd * se - q • (se * sd) = (1 - q) • 1` and both boundary equations
over an arbitrary field `K` satisfying `NonDeg q a b c d`.

The main diagonal identity uses the `(S1, S2, p1, p2)` quadratic splitting with
three-variable polynomials `alpha` and `beta`, reducing the cleared numerator to
three tiny 3-variable identities in `(q, X, p)` without invoking `1 - P q^(-3)`
at `k = 0`.
-/

@[expose] public section

namespace BrakMooreASEP

variable {K : Type*} [Field K]

/-- Auxiliary 3-variable polynomial `α(q, X, p)` for the quadratic splitting of `d'` and `e'`. -/
def alpha (q X p : K) : K := q - q * X - q ^ 2 * X + p * X ^ 2

/-- Auxiliary 3-variable polynomial `β(q, X, p)` for the quadratic splitting of `d'` and `e'`. -/
def beta (q X p : K) : K := q ^ 2 - p * X - p * q * X + p * q * X ^ 2

section ZPowHelpers

private lemma zpow_two_mul_nat (q : K) (k : ℕ) : q ^ (2 * (k : ℤ)) = (q ^ k) ^ 2 := by
  rw [mul_comm, zpow_mul, zpow_natCast, zpow_ofNat]

private lemma zpow_nat_sub_one {q : K} (hq : q ≠ 0) (k : ℕ) :
    q ^ ((k : ℤ) - 1) = q ^ k / q := by
  rw [zpow_sub₀ hq, zpow_natCast, zpow_one]

private lemma zpow_nat_add_one {q : K} (hq : q ≠ 0) (k : ℕ) :
    q ^ ((k : ℤ) + 1) = q ^ k * q := by
  rw [zpow_add₀ hq, zpow_natCast, zpow_one]

private lemma zpow_two_mul_sub_two {q : K} (hq : q ≠ 0) (k : ℕ) :
    q ^ (2 * (k : ℤ) - 2) = (q ^ k) ^ 2 / q ^ 2 := by
  rw [zpow_sub₀ hq, zpow_two_mul_nat, zpow_ofNat]

private lemma zpow_two_mul_sub_one {q : K} (hq : q ≠ 0) (k : ℕ) :
    q ^ (2 * (k : ℤ) - 1) = (q ^ k) ^ 2 / q := by
  rw [zpow_sub₀ hq, zpow_two_mul_nat, zpow_one]

private lemma zpow_two_mul_add_one {q : K} (hq : q ≠ 0) (k : ℕ) :
    q ^ (2 * (k : ℤ) + 1) = (q ^ k) ^ 2 * q := by
  rw [zpow_add₀ hq, zpow_two_mul_nat, zpow_one]

private lemma pow_two_mul_eq (q : K) (k : ℕ) : q ^ (2 * k) = (q ^ k) ^ 2 := by
  rw [mul_comm, pow_mul]

end ZPowHelpers

section NonDegHelpers

lemma NonDeg.q_pow_ne_zero {q a b c d : K} (hnd : NonDeg q a b c d) (k : ℕ) :
    q ^ k ≠ 0 :=
  pow_ne_zero k hnd.q_ne_zero

lemma NonDeg.denom_P {q a b c d : K} (hnd : NonDeg q a b c d) (m : ℤ) (hm : -2 ≤ m) :
    1 - P a b c d * q ^ m ≠ 0 :=
  hnd.denom_ne_zero m hm

lemma NonDeg.q2_sub_p_X2_ne_zero {q a b c d : K} (hnd : NonDeg q a b c d) (k : ℕ) :
    q ^ 2 - P a b c d * (q ^ k) ^ 2 ≠ 0 := by
  have hq : q ≠ 0 := hnd.q_ne_zero
  have hd : 1 - P a b c d * q ^ (2 * (k : ℤ) - 2) ≠ 0 := hnd.denom_P (2 * k - 2) (by omega)
  have heq : q ^ 2 - P a b c d * (q ^ k) ^ 2 =
      q ^ 2 * (1 - P a b c d * q ^ (2 * (k : ℤ) - 2)) := by
    rw [zpow_two_mul_sub_two hq]
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
    field_simp [hq2]
  rw [heq]
  exact mul_ne_zero (pow_ne_zero 2 hq) hd

lemma NonDeg.q_sub_p_X2_ne_zero {q a b c d : K} (hnd : NonDeg q a b c d) (k : ℕ) :
    q - P a b c d * (q ^ k) ^ 2 ≠ 0 := by
  have hq : q ≠ 0 := hnd.q_ne_zero
  have hd : 1 - P a b c d * q ^ (2 * (k : ℤ) - 1) ≠ 0 := hnd.denom_P (2 * k - 1) (by omega)
  have heq : q - P a b c d * (q ^ k) ^ 2 =
      q * (1 - P a b c d * q ^ (2 * (k : ℤ) - 1)) := by
    rw [zpow_two_mul_sub_one hq]
    field_simp [hq]
  rw [heq]
  exact mul_ne_zero hq hd

lemma NonDeg.one_sub_p_X2_ne_zero {q a b c d : K} (hnd : NonDeg q a b c d) (k : ℕ) :
    1 - P a b c d * (q ^ k) ^ 2 ≠ 0 := by
  have hd : 1 - P a b c d * q ^ (2 * (k : ℤ)) ≠ 0 := hnd.denom_P (2 * k) (by omega)
  rw [zpow_two_mul_nat] at hd
  exact hd

end NonDegHelpers

section SplittingForms

/-- Cleared-`zpow` rational form of `d'_k` in terms of `X = q^k`, `alpha`, and `beta`. -/
lemma d'_eq_split {q a b c d : K} (hnd : NonDeg q a b c d) (k : ℕ) :
    d' q a b c d k =
      q ^ k * (b * d * alpha q (q ^ k) (P a b c d) * (a + c) +
          beta q (q ^ k) (P a b c d) * (b + d)) /
        ((q ^ 2 - P a b c d * (q ^ k) ^ 2) * (1 - P a b c d * (q ^ k) ^ 2)) := by
  have hq : q ≠ 0 := hnd.q_ne_zero
  have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hq2 : q ^ 2 - P a b c d * (q ^ k) ^ 2 ≠ 0 := hnd.q2_sub_p_X2_ne_zero k
  have h1 : 1 - P a b c d * (q ^ k) ^ 2 ≠ 0 := hnd.one_sub_p_X2_ne_zero k
  unfold d' alpha beta
  dsimp only
  rw [zpow_nat_sub_one hq, zpow_two_mul_sub_two hq, zpow_two_mul_nat, zpow_two_mul_sub_one hq,
    pow_succ q k, pow_two_mul_eq]
  have hd1 : 1 - P a b c d * ((q ^ k) ^ 2 / q ^ 2) ≠ 0 := by
    rw [← zpow_two_mul_sub_two hq]
    exact hnd.denom_P (2 * k - 2) (by omega)
  have hfac : a * b ^ 2 * c * d ^ 2 = P a b c d * (b * d) := by unfold P; ring
  rw [hfac]
  set X := q ^ k
  set p := P a b c d
  have hden1 : (1 - p * (X ^ 2 / q ^ 2)) * (1 - p * X ^ 2) ≠ 0 := mul_ne_zero hd1 h1
  have hden2 : (q ^ 2 - p * X ^ 2) * (1 - p * X ^ 2) ≠ 0 := mul_ne_zero hq2 h1
  have hden_eq : 1 - p * (X ^ 2 / q ^ 2) = (q ^ 2 - p * X ^ 2) / q ^ 2 := by
    rw [eq_div_iff hq2_ne]
    field_simp [hq2_ne]
  rw [hden_eq] at hden1 ⊢
  rw [div_mul_eq_mul_div, div_eq_div_iff hden1 hden2]
  apply mul_left_cancel₀ hq2_ne
  have hlhs : q ^ 2 * (X / q *
        (b * d * (a + c) + (b + d) * q - p * (b + d) * (X / q) -
          (b * d * (a + c) + p * (b + d)) * X - b * d * (a + c) * (X * q) +
          p * (b * d) * (a + c) * (X ^ 2 / q) + p * (b + d) * X ^ 2) *
        ((q ^ 2 - p * X ^ 2) * (1 - p * X ^ 2))) =
      X * (b * d * (q - q * X - q ^ 2 * X + p * X ^ 2) * (a + c) +
          (q ^ 2 - p * X - p * q * X + p * q * X ^ 2) * (b + d)) *
        ((q ^ 2 - p * X ^ 2) * (1 - p * X ^ 2)) := by
    field_simp [hq]
    ring
  have hrhs : q ^ 2 * (X * (b * d * (q - q * X - q ^ 2 * X + p * X ^ 2) * (a + c) +
          (q ^ 2 - p * X - p * q * X + p * q * X ^ 2) * (b + d)) *
        ((q ^ 2 - p * X ^ 2) / q ^ 2 * (1 - p * X ^ 2))) =
      X * (b * d * (q - q * X - q ^ 2 * X + p * X ^ 2) * (a + c) +
          (q ^ 2 - p * X - p * q * X + p * q * X ^ 2) * (b + d)) *
        ((q ^ 2 - p * X ^ 2) * (1 - p * X ^ 2)) := by
    field_simp [hq2_ne]
  rw [hlhs, hrhs]

/-- Cleared-`zpow` rational form of `e'_k` in terms of `X = q^k`, `alpha`, and `beta`. -/
lemma e'_eq_split {q a b c d : K} (hnd : NonDeg q a b c d) (k : ℕ) :
    e' q a b c d k =
      q ^ k * (beta q (q ^ k) (P a b c d) * (a + c) +
          a * c * alpha q (q ^ k) (P a b c d) * (b + d)) /
        ((q ^ 2 - P a b c d * (q ^ k) ^ 2) * (1 - P a b c d * (q ^ k) ^ 2)) := by
  rw [e'_eq_d'_swap, d'_eq_split hnd.symm k, P_swap]
  ring

/-- Closed-form evaluation `d'_0` (Lemma 2.2). -/
lemma d'_zero {q a b c d : K} (hnd : NonDeg q a b c d) :
    d' q a b c d 0 = ((b + d) - b * d * (a + c)) / (1 - P a b c d) := by
  rw [d'_eq_split hnd 0]
  have hq2 : q ^ 2 - P a b c d ≠ 0 := by
    simpa using hnd.q2_sub_p_X2_ne_zero 0
  have h1 : 1 - P a b c d ≠ 0 := by
    simpa [P] using hnd.denom_ne_zero 0 (by omega)
  simp only [pow_zero, one_pow, mul_one, one_mul]
  unfold alpha beta
  rw [div_eq_div_iff (mul_ne_zero hq2 h1) h1]
  ring

/-- Closed-form evaluation `e'_0` (Lemma 2.2). -/
lemma e'_zero {q a b c d : K} (hnd : NonDeg q a b c d) :
    e' q a b c d 0 = ((a + c) - a * c * (b + d)) / (1 - P a b c d) := by
  rw [e'_eq_d'_swap, d'_zero hnd.symm, P_swap]

/-- Right boundary scalar identity at `k = 0`: `d'_0 + b * d * e'_0 - (b + d) = 0`. -/
lemma right_bdry_k0 {q a b c d : K} (hnd : NonDeg q a b c d) :
    d' q a b c d 0 + b * d * e' q a b c d 0 - (b + d) = 0 := by
  rw [d'_zero hnd, e'_zero hnd]
  have h1 : 1 - P a b c d ≠ 0 := by
    simpa [P] using hnd.denom_ne_zero 0 (by omega)
  have hp : b * d * (a * c) = P a b c d := by unfold P; ring
  apply mul_right_cancel₀ h1
  rw [zero_mul, sub_mul, add_mul, div_mul_cancel₀ _ h1, mul_div_assoc', div_mul_cancel₀ _ h1]
  rw [← hp]
  ring

/-- Left boundary scalar identity at `k = 0`: `e'_0 + a * c * d'_0 - (a + c) = 0`. -/
lemma left_bdry_k0 {q a b c d : K} (hnd : NonDeg q a b c d) :
    e' q a b c d 0 + a * c * d' q a b c d 0 - (a + c) = 0 := by
  have h := right_bdry_k0 hnd.symm
  rw [← e'_eq_d'_swap q a b c d 0, ← d'_eq_e'_swap q a b c d 0] at h
  exact h

end SplittingForms

section LinearCombinations

private lemma lin_factor_beta_one (q X p : K) :
    beta q X p + p * X * alpha q X p = (q ^ 2 - p * X) * (1 - p * X ^ 2) := by
  unfold alpha beta; ring

private lemma lin_factor_alpha_one (q X p : K) :
    alpha q X p + X * beta q X p = q * (1 - X) * (1 - p * X ^ 2) := by
  unfold alpha beta; ring

private lemma lin_factor_beta_q (q X p : K) :
    q * beta q X p + p * X * alpha q X p = (q - p * X) * (q ^ 2 - p * X ^ 2) := by
  unfold alpha beta; ring

private lemma lin_factor_alpha_q (q X p : K) :
    q * alpha q X p + X * beta q X p = (1 - q * X) * (q ^ 2 - p * X ^ 2) := by
  unfold alpha beta; ring

/-- Linear-combination factorization canceling `1 - P * q^(2k)` (Proposition 3.1(a), Eq. (3.7)). -/
lemma e'_add_ac_X_d' {q a b c d : K} (hnd : NonDeg q a b c d) (k : ℕ) :
    e' q a b c d k + a * c * q ^ k * d' q a b c d k =
      q ^ k * ((q ^ 2 - P a b c d * q ^ k) * (a + c) +
          a * c * q * (1 - q ^ k) * (b + d)) /
        (q ^ 2 - P a b c d * (q ^ k) ^ 2) := by
  rw [e'_eq_split hnd k, d'_eq_split hnd k]
  have hq2 : q ^ 2 - P a b c d * (q ^ k) ^ 2 ≠ 0 := hnd.q2_sub_p_X2_ne_zero k
  have h1 : 1 - P a b c d * (q ^ k) ^ 2 ≠ 0 := hnd.one_sub_p_X2_ne_zero k
  set X := q ^ k
  set p := P a b c d
  have hp : a * c * (b * d) = p := by simp [p, P]; ring
  have hden : (q ^ 2 - p * X ^ 2) * (1 - p * X ^ 2) ≠ 0 := mul_ne_zero hq2 h1
  apply mul_right_cancel₀ hden
  rw [add_mul, div_mul_cancel₀ _ hden, mul_div_assoc', div_mul_cancel₀ _ hden,
    ← mul_assoc (_ / _), div_mul_cancel₀ _ hq2]
  have hcomb :
      X * (beta q X p * (a + c) + a * c * alpha q X p * (b + d)) +
        a * c * X * (X * (b * d * alpha q X p * (a + c) + beta q X p * (b + d))) =
      X * ((beta q X p + p * X * alpha q X p) * (a + c) +
        a * c * (alpha q X p + X * beta q X p) * (b + d)) := by
    rw [← hp]; ring
  calc
    X * (beta q X p * (a + c) + a * c * alpha q X p * (b + d)) +
        a * c * X * (X * (b * d * alpha q X p * (a + c) + beta q X p * (b + d)))
      = X * ((beta q X p + p * X * alpha q X p) * (a + c) +
          a * c * (alpha q X p + X * beta q X p) * (b + d)) := hcomb
    _ = X * ((q ^ 2 - p * X) * (a + c) + a * c * q * (1 - X) * (b + d)) * (1 - p * X ^ 2) := by
          rw [lin_factor_beta_one, lin_factor_alpha_one]; ring

/-- Linear-combination factorization canceling `q^2 - P * q^(2k)` (Proposition 3.1(a), Eq. (3.8)). -/
lemma q_e'_add_ac_X_d' {q a b c d : K} (hnd : NonDeg q a b c d) (k : ℕ) :
    q * e' q a b c d k + a * c * q ^ k * d' q a b c d k =
      q ^ k * ((q - P a b c d * q ^ k) * (a + c) +
          a * c * (1 - q * q ^ k) * (b + d)) /
        (1 - P a b c d * (q ^ k) ^ 2) := by
  rw [e'_eq_split hnd k, d'_eq_split hnd k]
  have hq2 : q ^ 2 - P a b c d * (q ^ k) ^ 2 ≠ 0 := hnd.q2_sub_p_X2_ne_zero k
  have h1 : 1 - P a b c d * (q ^ k) ^ 2 ≠ 0 := hnd.one_sub_p_X2_ne_zero k
  set X := q ^ k
  set p := P a b c d
  have hp : a * c * (b * d) = p := by simp [p, P]; ring
  have hden : (q ^ 2 - p * X ^ 2) * (1 - p * X ^ 2) ≠ 0 := mul_ne_zero hq2 h1
  apply mul_right_cancel₀ hden
  rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hden, mul_div_assoc', div_mul_cancel₀ _ hden,
    mul_comm (q ^ 2 - p * X ^ 2), ← mul_assoc (_ / _), div_mul_cancel₀ _ h1]
  have hcomb :
      q * (X * (beta q X p * (a + c) + a * c * alpha q X p * (b + d))) +
        a * c * X * (X * (b * d * alpha q X p * (a + c) + beta q X p * (b + d))) =
      X * ((q * beta q X p + p * X * alpha q X p) * (a + c) +
        a * c * (q * alpha q X p + X * beta q X p) * (b + d)) := by
    rw [← hp]; ring
  calc
    q * (X * (beta q X p * (a + c) + a * c * alpha q X p * (b + d))) +
        a * c * X * (X * (b * d * alpha q X p * (a + c) + beta q X p * (b + d)))
      = X * ((q * beta q X p + p * X * alpha q X p) * (a + c) +
          a * c * (q * alpha q X p + X * beta q X p) * (b + d)) := hcomb
    _ = X * ((q - p * X) * (a + c) + a * c * (1 - q * X) * (b + d)) * (q ^ 2 - p * X ^ 2) := by
          rw [lin_factor_beta_q, lin_factor_alpha_q]; ring

/-- Superdiagonal (`+1`) scalar identity for the bulk commutator `sd * se - q * se * sd`. -/
lemma diag_plus_one_id {q a b c d : K} (hnd : NonDeg q a b c d) (k : ℕ) :
    (e' q a b c d (k + 1) + a * c * q ^ (k + 1) * d' q a b c d (k + 1)) -
      (q * e' q a b c d k + a * c * q ^ k * d' q a b c d k) = 0 := by
  rw [e'_add_ac_X_d' hnd (k + 1), q_e'_add_ac_X_d' hnd k, sub_eq_zero]
  have hq2 : q ^ 2 - P a b c d * (q ^ (k + 1)) ^ 2 ≠ 0 := hnd.q2_sub_p_X2_ne_zero (k + 1)
  have h1 : 1 - P a b c d * (q ^ k) ^ 2 ≠ 0 := hnd.one_sub_p_X2_ne_zero k
  rw [div_eq_div_iff hq2 h1, pow_succ']
  ring

/-- Subdiagonal (`-1`) scalar identity for the bulk commutator `sd * se - q * se * sd`,
obtained directly from `diag_plus_one_id` by `(a, c) ↔ (b, d)` symmetry. -/
lemma diag_minus_one_id {q a b c d : K} (hnd : NonDeg q a b c d) (k : ℕ) :
    (d' q a b c d (k + 1) + b * d * q ^ (k + 1) * e' q a b c d (k + 1)) -
      (q * d' q a b c d k + b * d * q ^ k * e' q a b c d k) = 0 := by
  have h := diag_plus_one_id hnd.symm k
  rw [← d'_eq_e'_swap q a b c d (k + 1), ← e'_eq_d'_swap q a b c d (k + 1),
    ← d'_eq_e'_swap q a b c d k, ← e'_eq_d'_swap q a b c d k] at h
  exact h

end LinearCombinations

section MainDiagonal

private lemma four_factor_split (a b c d X : K) :
    (1 - a * b * X) * (1 - b * c * X) * (1 - a * d * X) * (1 - c * d * X) =
      (1 - P a b c d * X ^ 2) ^ 2
        - X * (1 + P a b c d * X ^ 2) * ((a + c) * (b + d))
        + b * d * X ^ 2 * (a + c) ^ 2
        + a * c * X ^ 2 * (b + d) ^ 2 := by
  unfold P
  ring

private lemma four_factor_split_scaled (q a b c d X : K) :
    (q - a * b * X) * (q - b * c * X) * (q - a * d * X) * (q - c * d * X) =
      (q ^ 2 - P a b c d * X ^ 2) ^ 2
        - q * X * (q ^ 2 + P a b c d * X ^ 2) * ((a + c) * (b + d))
        + b * d * q ^ 2 * X ^ 2 * (a + c) ^ 2
        + a * c * q ^ 2 * X ^ 2 * (b + d) ^ 2 := by
  unfold P
  ring

private lemma coeff_C0 (q X p : K) :
    (q - p * X) * (1 - q * X) - (q ^ 2 - p * X) * (1 - X) - (1 - q) * (q - p * X ^ 2) = 0 := by
  ring

private lemma coeff_C11 (q X p : K) :
    (1 - q) * alpha q X p * beta q X p * (q - p * X ^ 2)
      + (q - p * X) * (1 - q * X) * (q ^ 2 - p * X ^ 2) ^ 2
      - (q ^ 2 - p * X) * (1 - X) * q ^ 2 * (1 - p * X ^ 2) ^ 2 = 0 := by
  unfold alpha beta
  ring

private lemma coeff_C12 (q X p : K) :
    (1 - q) * X * (p * alpha q X p ^ 2 + beta q X p ^ 2) * (q - p * X ^ 2)
      - (q - p * X) * (1 - q * X) * (1 + p * X ^ 2) * (q ^ 2 - p * X ^ 2) ^ 2
      + (q ^ 2 - p * X) * (1 - X) * q * (q ^ 2 + p * X ^ 2) * (1 - p * X ^ 2) ^ 2 = 0 := by
  unfold alpha beta
  ring

/-- Cleared form of `(1 - P * q^(2k+1)) * g_k`. -/
lemma cancel_gCurr {q a b c d : K} (hnd : NonDeg q a b c d) (k : ℕ) :
    (1 - P a b c d * q ^ (2 * (k : ℤ) + 1)) * g q a b c d k =
      (q - P a b c d * q ^ k) * (1 - q * q ^ k) *
        ((1 - a * b * q ^ k) * (1 - b * c * q ^ k) * (1 - a * d * q ^ k) * (1 - c * d * q ^ k)) /
        ((q - P a b c d * (q ^ k) ^ 2) * (1 - P a b c d * (q ^ k) ^ 2) ^ 2) := by
  have hq : q ≠ 0 := hnd.q_ne_zero
  have hd1 : 1 - P a b c d * q ^ (2 * (k : ℤ) - 1) ≠ 0 := hnd.denom_P (2 * k - 1) (by omega)
  have hd2 : 1 - P a b c d * q ^ (2 * (k : ℤ)) ≠ 0 := hnd.denom_P (2 * k) (by omega)
  have hd3 : 1 - P a b c d * q ^ (2 * (k : ℤ) + 1) ≠ 0 := hnd.denom_P (2 * k + 1) (by omega)
  have hqm : q - P a b c d * (q ^ k) ^ 2 ≠ 0 := hnd.q_sub_p_X2_ne_zero k
  have h1 : 1 - P a b c d * (q ^ k) ^ 2 ≠ 0 := hnd.one_sub_p_X2_ne_zero k
  unfold g gInt
  have hden_g : (1 - P a b c d * q ^ (2 * (k : ℤ) - 1)) *
      (1 - P a b c d * q ^ (2 * (k : ℤ))) ^ 2 *
      (1 - P a b c d * q ^ (2 * (k : ℤ) + 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hd1 (pow_ne_zero 2 hd2)) hd3
  have hden_rhs : (q - P a b c d * (q ^ k) ^ 2) * (1 - P a b c d * (q ^ k) ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero hqm (pow_ne_zero 2 h1)
  rw [mul_div_assoc', div_eq_div_iff hden_g hden_rhs]
  rw [zpow_nat_sub_one hq, zpow_nat_add_one hq, zpow_natCast, zpow_two_mul_sub_one hq,
    zpow_two_mul_nat, zpow_two_mul_add_one hq]
  apply mul_left_cancel₀ hq
  field_simp [hq]

/-- Cleared form of `(P * q^(2k-2) - q) * gInt (k - 1)`, unifying `k = 0` and `k ≥ 1`
without ever invoking `1 - P * q^(-3) ≠ 0` at `k = 0`. -/
lemma cancel_gPrev {q a b c d : K} (hnd : NonDeg q a b c d) (k : ℕ) :
    (P a b c d * q ^ (2 * (k : ℤ) - 2) - q) * gInt q a b c d ((k : ℤ) - 1) =
      -((q ^ 2 - P a b c d * q ^ k) * (1 - q ^ k) *
        ((q - a * b * q ^ k) * (q - b * c * q ^ k) *
          (q - a * d * q ^ k) * (q - c * d * q ^ k))) /
        ((q ^ 2 - P a b c d * (q ^ k) ^ 2) ^ 2 * (q - P a b c d * (q ^ k) ^ 2)) := by
  cases k with
  | zero =>
      simp only [Nat.cast_zero, zero_sub, gInt_neg_one, mul_zero, pow_zero, sub_self,
        zero_mul, neg_zero, zero_div]
  | succ k' =>
      have hq : q ≠ 0 := hnd.q_ne_zero
      have hsub1 : ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) := by omega
      have hsub2 : 2 * ((k' + 1 : ℕ) : ℤ) - 2 = 2 * (k' : ℤ) := by omega
      have hd1 : 1 - P a b c d * q ^ (2 * (k' : ℤ) - 1) ≠ 0 := hnd.denom_P _ (by omega)
      have hd2 : 1 - P a b c d * q ^ (2 * (k' : ℤ)) ≠ 0 := hnd.denom_P _ (by omega)
      have hd3 : 1 - P a b c d * q ^ (2 * (k' : ℤ) + 1) ≠ 0 := hnd.denom_P _ (by omega)
      have hq2 : q ^ 2 - P a b c d * (q ^ (k' + 1)) ^ 2 ≠ 0 := hnd.q2_sub_p_X2_ne_zero (k' + 1)
      have hqm : q - P a b c d * (q ^ (k' + 1)) ^ 2 ≠ 0 := hnd.q_sub_p_X2_ne_zero (k' + 1)
      rw [hsub1, hsub2]
      unfold gInt
      have hden_g : (1 - P a b c d * q ^ (2 * (k' : ℤ) - 1)) *
          (1 - P a b c d * q ^ (2 * (k' : ℤ))) ^ 2 *
          (1 - P a b c d * q ^ (2 * (k' : ℤ) + 1)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hd1 (pow_ne_zero 2 hd2)) hd3
      have hden_rhs : (q ^ 2 - P a b c d * (q ^ (k' + 1)) ^ 2) ^ 2 *
          (q - P a b c d * (q ^ (k' + 1)) ^ 2) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hq2) hqm
      rw [mul_div_assoc', div_eq_div_iff hden_g hden_rhs]
      rw [zpow_nat_sub_one hq, zpow_nat_add_one hq, zpow_natCast, zpow_two_mul_sub_one hq,
        zpow_two_mul_nat, zpow_two_mul_add_one hq, pow_succ']
      apply mul_left_cancel₀ hq
      field_simp [hq]
      ring

/-- Main diagonal (`0`) scalar identity unifying `k = 0` and all `k ≥ 1`. -/
lemma diag_zero_id {q a b c d : K} (hnd : NonDeg q a b c d) (k : ℕ) :
    (1 - q) * d' q a b c d k * e' q a b c d k
      + (1 - P a b c d * q ^ (2 * (k : ℤ) + 1)) * g q a b c d k
      + (P a b c d * q ^ (2 * (k : ℤ) - 2) - q) * gInt q a b c d ((k : ℤ) - 1) = 1 - q := by
  rw [d'_eq_split hnd k, e'_eq_split hnd k, cancel_gCurr hnd k, cancel_gPrev hnd k]
  have hq2 : q ^ 2 - P a b c d * (q ^ k) ^ 2 ≠ 0 := hnd.q2_sub_p_X2_ne_zero k
  have hqm : q - P a b c d * (q ^ k) ^ 2 ≠ 0 := hnd.q_sub_p_X2_ne_zero k
  have h1 : 1 - P a b c d * (q ^ k) ^ 2 ≠ 0 := hnd.one_sub_p_X2_ne_zero k
  set X := q ^ k
  set p := P a b c d
  set S1 := a + c
  set S2 := b + d
  set p1 := a * c
  set p2 := b * d
  have hp : p1 * p2 = p := by simp [p1, p2, p, P]; ring
  rw [four_factor_split a b c d X, four_factor_split_scaled q a b c d X]
  have hD : (q ^ 2 - p * X ^ 2) ^ 2 * (q - p * X ^ 2) * (1 - p * X ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq2) hqm) (pow_ne_zero 2 h1)
  have hD1 : (q ^ 2 - p * X ^ 2) * (1 - p * X ^ 2) ≠ 0 := mul_ne_zero hq2 h1
  have hD2 : (q - p * X ^ 2) * (1 - p * X ^ 2) ^ 2 ≠ 0 := mul_ne_zero hqm (pow_ne_zero 2 h1)
  have hD3 : (q ^ 2 - p * X ^ 2) ^ 2 * (q - p * X ^ 2) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hq2) hqm
  apply mul_right_cancel₀ hD
  have hT1 :
      (1 - q) *
          (X * (p2 * alpha q X p * S1 + beta q X p * S2) / ((q ^ 2 - p * X ^ 2) * (1 - p * X ^ 2))) *
          (X * (beta q X p * S1 + p1 * alpha q X p * S2) / ((q ^ 2 - p * X ^ 2) * (1 - p * X ^ 2))) *
          ((q ^ 2 - p * X ^ 2) ^ 2 * (q - p * X ^ 2) * (1 - p * X ^ 2) ^ 2) =
      (1 - q) * X ^ 2 * (p2 * alpha q X p * S1 + beta q X p * S2) *
          (beta q X p * S1 + p1 * alpha q X p * S2) * (q - p * X ^ 2) := by
    set D1 := (q ^ 2 - p * X ^ 2) * (1 - p * X ^ 2)
    have hsplit : (q ^ 2 - p * X ^ 2) ^ 2 * (q - p * X ^ 2) * (1 - p * X ^ 2) ^ 2 =
        D1 * D1 * (q - p * X ^ 2) := by simp only [D1]; ring
    rw [hsplit]
    calc
      (1 - q) * (X * (p2 * alpha q X p * S1 + beta q X p * S2) / D1) *
          (X * (beta q X p * S1 + p1 * alpha q X p * S2) / D1) * (D1 * D1 * (q - p * X ^ 2))
        = (1 - q) * ((X * (p2 * alpha q X p * S1 + beta q X p * S2) / D1) * D1) *
            ((X * (beta q X p * S1 + p1 * alpha q X p * S2) / D1) * D1) * (q - p * X ^ 2) := by
            ring
      _ = (1 - q) * (X * (p2 * alpha q X p * S1 + beta q X p * S2)) *
            (X * (beta q X p * S1 + p1 * alpha q X p * S2)) * (q - p * X ^ 2) := by
            rw [div_mul_cancel₀ _ hD1, div_mul_cancel₀ _ hD1]
      _ = (1 - q) * X ^ 2 * (p2 * alpha q X p * S1 + beta q X p * S2) *
            (beta q X p * S1 + p1 * alpha q X p * S2) * (q - p * X ^ 2) := by
            ring
  have hT2 :
      (q - p * X) * (1 - q * X) *
          ((1 - p * X ^ 2) ^ 2 - X * (1 + p * X ^ 2) * (S1 * S2) + p2 * X ^ 2 * S1 ^ 2 +
            p1 * X ^ 2 * S2 ^ 2) / ((q - p * X ^ 2) * (1 - p * X ^ 2) ^ 2) *
          ((q ^ 2 - p * X ^ 2) ^ 2 * (q - p * X ^ 2) * (1 - p * X ^ 2) ^ 2) =
      (q - p * X) * (1 - q * X) *
          ((1 - p * X ^ 2) ^ 2 - X * (1 + p * X ^ 2) * (S1 * S2) + p2 * X ^ 2 * S1 ^ 2 +
            p1 * X ^ 2 * S2 ^ 2) * (q ^ 2 - p * X ^ 2) ^ 2 := by
    have hsplit : (q ^ 2 - p * X ^ 2) ^ 2 * (q - p * X ^ 2) * (1 - p * X ^ 2) ^ 2 =
        ((q - p * X ^ 2) * (1 - p * X ^ 2) ^ 2) * (q ^ 2 - p * X ^ 2) ^ 2 := by ring
    rw [hsplit, ← mul_assoc, div_mul_cancel₀ _ hD2]
  have hT3 :
      -((q ^ 2 - p * X) * (1 - X) *
          ((q ^ 2 - p * X ^ 2) ^ 2 - q * X * (q ^ 2 + p * X ^ 2) * (S1 * S2) +
            p2 * q ^ 2 * X ^ 2 * S1 ^ 2 + p1 * q ^ 2 * X ^ 2 * S2 ^ 2)) /
          ((q ^ 2 - p * X ^ 2) ^ 2 * (q - p * X ^ 2)) *
          ((q ^ 2 - p * X ^ 2) ^ 2 * (q - p * X ^ 2) * (1 - p * X ^ 2) ^ 2) =
      -((q ^ 2 - p * X) * (1 - X) *
          ((q ^ 2 - p * X ^ 2) ^ 2 - q * X * (q ^ 2 + p * X ^ 2) * (S1 * S2) +
            p2 * q ^ 2 * X ^ 2 * S1 ^ 2 + p1 * q ^ 2 * X ^ 2 * S2 ^ 2) * (1 - p * X ^ 2) ^ 2) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hD3, neg_mul]
  rw [add_mul, add_mul, hT1, hT2, hT3, ← sub_eq_zero]
  have hnum :
      (1 - q) * X ^ 2 * (p2 * alpha q X p * S1 + beta q X p * S2) *
          (beta q X p * S1 + p1 * alpha q X p * S2) * (q - p * X ^ 2)
        + (q - p * X) * (1 - q * X) *
          ((1 - p * X ^ 2) ^ 2 - X * (1 + p * X ^ 2) * (S1 * S2) + p2 * X ^ 2 * S1 ^ 2 +
            p1 * X ^ 2 * S2 ^ 2) * (q ^ 2 - p * X ^ 2) ^ 2
        + -((q ^ 2 - p * X) * (1 - X) *
          ((q ^ 2 - p * X ^ 2) ^ 2 - q * X * (q ^ 2 + p * X ^ 2) * (S1 * S2) +
            p2 * q ^ 2 * X ^ 2 * S1 ^ 2 + p1 * q ^ 2 * X ^ 2 * S2 ^ 2) * (1 - p * X ^ 2) ^ 2)
        - (1 - q) * ((q ^ 2 - p * X ^ 2) ^ 2 * (q - p * X ^ 2) * (1 - p * X ^ 2) ^ 2)
      =
      (q ^ 2 - p * X ^ 2) ^ 2 * (1 - p * X ^ 2) ^ 2 *
          ((q - p * X) * (1 - q * X) - (q ^ 2 - p * X) * (1 - X) - (1 - q) * (q - p * X ^ 2))
        + X * (S1 * S2) *
          ((1 - q) * X * (p * alpha q X p ^ 2 + beta q X p ^ 2) * (q - p * X ^ 2)
            - (q - p * X) * (1 - q * X) * (1 + p * X ^ 2) * (q ^ 2 - p * X ^ 2) ^ 2
            + (q ^ 2 - p * X) * (1 - X) * q * (q ^ 2 + p * X ^ 2) * (1 - p * X ^ 2) ^ 2)
        + (p2 * S1 ^ 2 + p1 * S2 ^ 2) * X ^ 2 *
          ((1 - q) * alpha q X p * beta q X p * (q - p * X ^ 2)
            + (q - p * X) * (1 - q * X) * (q ^ 2 - p * X ^ 2) ^ 2
            - (q ^ 2 - p * X) * (1 - X) * q ^ 2 * (1 - p * X ^ 2) ^ 2) := by
    rw [← hp]
    ring
  rw [hnum, coeff_C0, coeff_C12, coeff_C11]
  ring

/-- Specialized `k = 0` main-diagonal identity (without `g_{-1}`). -/
lemma diag_zero_k0 {q a b c d : K} (hnd : NonDeg q a b c d) :
    (1 - q) * d' q a b c d 0 * e' q a b c d 0 + (1 - P a b c d * q) * g q a b c d 0 = 1 - q := by
  have h := diag_zero_id hnd 0
  simpa [gInt_neg_one] using h

/-- Specialized `k + 1` main-diagonal identity in natural-number exponents. -/
lemma diag_zero_succ {q a b c d : K} (hnd : NonDeg q a b c d) (k : ℕ) :
    (1 - q) * d' q a b c d (k + 1) * e' q a b c d (k + 1)
      + (1 - P a b c d * q ^ (2 * k + 3)) * g q a b c d (k + 1)
      + (P a b c d * q ^ (2 * k) - q) * g q a b c d k = 1 - q := by
  have h := diag_zero_id hnd (k + 1)
  have h1 : 2 * ((k + 1 : ℕ) : ℤ) + 1 = ((2 * k + 3 : ℕ) : ℤ) := by omega
  have h2 : 2 * ((k + 1 : ℕ) : ℤ) - 2 = ((2 * k : ℕ) : ℤ) := by omega
  have h3 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
  rw [h1, h2, h3, zpow_natCast, zpow_natCast] at h
  exact h

end MainDiagonal

end BrakMooreASEP
