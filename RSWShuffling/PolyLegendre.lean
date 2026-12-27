module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic

@[expose] public section

/-!
# Algebraic Polynomial Integration, Shifted Legendre Polynomials, and Green's Identity

This module provides a 100% purely algebraic theory over `Polynomial ℚ` (requiring zero
measure theory) of:
- formal polynomial integration `polyInt01`, `polyInt0u`, `polyIntu1` on `[0, 1]`, FTC,
  integration by parts, and exact Beta integrals;
- shifted Legendre polynomials `shiftLeg n : Polynomial ℚ` normalized by `shiftLeg n (1) = 1`;
- orthogonality `polyInt01 (shiftLeg m * shiftLeg n) = δ_{m,n} / (2n + 1)` and strict
  positivity `0 < polyInt01 (P * P)` for `P ≠ 0`;
- the shifted Legendre ODE, its `l`-th derivative, and the exact polynomial Green's function
  identity `eq:L5` (`greenInt l (derivative^[l] (shiftLeg s)) = (l / (s(s+1))) • (A^l * derivative^[l] (shiftLeg s))`);
- Bonnet's 3-term recurrence and Adams' exact factorial formula for triple-Legendre integrals
  (yielding strict positivity for all even-sum triangle-inequality triples).
-/

namespace RSWShuffling

open Finset BigOperators Polynomial

/-! ### Formal Polynomial Integration on `[0, 1]` -/

/-- Formal polynomial antiderivative with constant term `0` (i.e., `∫_0^u P(v) dv`). -/
noncomputable def polyInt0u (P : Polynomial ℚ) : Polynomial ℚ :=
  ∑ k ∈ P.support, Polynomial.C (P.coeff k / ((k + 1 : ℕ) : ℚ)) * Polynomial.X ^ (k + 1)

/-- Formal definite integral `∫_0^1 P(u) du` over `ℚ`. -/
noncomputable def polyInt01 (P : Polynomial ℚ) : ℚ :=
  (polyInt0u P).eval 1

/-- Formal upper integral `∫_u^1 P(v) dv = ∫_0^1 P - ∫_0^u P`. -/
noncomputable def polyIntu1 (P : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.C (polyInt01 P) - polyInt0u P

lemma polyInt0u_coeff (P : Polynomial ℚ) (n : ℕ) :
    (polyInt0u P).coeff n = if n = 0 then 0 else P.coeff (n - 1) / (n : ℚ) := by
  unfold polyInt0u
  rw [Polynomial.finsetSum_coeff]
  cases n with
  | zero =>
    simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm
        simp [hkm.symm]
      · intro h; exact absurd hm h
    · have h0 : P.coeff m = 0 := Polynomial.notMem_support_iff.mp hm
      rw [h0, zero_div]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkm : k ≠ m := fun h => hm (h ▸ hk)
      simp [hkm.symm]

lemma polyInt0u_eval_zero (P : Polynomial ℚ) : (polyInt0u P).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, polyInt0u_coeff]; simp

lemma polyIntu1_eval_one (P : Polynomial ℚ) : (polyIntu1 P).eval 1 = 0 := by
  simp [polyIntu1, polyInt01]

lemma polyInt0u_add (P Q : Polynomial ℚ) :
    polyInt0u (P + Q) = polyInt0u P + polyInt0u Q := by
  ext n
  simp only [Polynomial.coeff_add, polyInt0u_coeff]
  split_ifs <;> ring

lemma polyInt0u_smul (c : ℚ) (P : Polynomial ℚ) :
    polyInt0u (c • P) = c • polyInt0u P := by
  ext n
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, polyInt0u_coeff]
  split_ifs <;> ring

lemma polyInt0u_sub (P Q : Polynomial ℚ) :
    polyInt0u (P - Q) = polyInt0u P - polyInt0u Q := by
  ext n
  simp only [Polynomial.coeff_sub, polyInt0u_coeff]
  split_ifs <;> ring

lemma polyInt0u_zero : polyInt0u 0 = 0 := by
  ext n; simp [polyInt0u_coeff]

lemma polyInt01_zero : polyInt01 0 = 0 := by
  simp [polyInt01, polyInt0u_zero]

lemma polyInt01_add (P Q : Polynomial ℚ) : polyInt01 (P + Q) = polyInt01 P + polyInt01 Q := by
  simp [polyInt01, polyInt0u_add]

lemma polyInt01_sub (P Q : Polynomial ℚ) : polyInt01 (P - Q) = polyInt01 P - polyInt01 Q := by
  simp [polyInt01, polyInt0u_sub]

lemma polyInt01_smul (c : ℚ) (P : Polynomial ℚ) : polyInt01 (c • P) = c * polyInt01 P := by
  simp [polyInt01, polyInt0u_smul]

lemma polyInt01_C_mul (c : ℚ) (P : Polynomial ℚ) :
    polyInt01 (Polynomial.C c * P) = c * polyInt01 P := by
  simpa [Polynomial.smul_eq_C_mul] using polyInt01_smul c P

lemma polyInt01_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    polyInt01 (∑ i ∈ s, f i) = ∑ i ∈ s, polyInt01 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyInt01_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, polyInt01_add, ih]

lemma derivative_polyInt0u (P : Polynomial ℚ) :
    Polynomial.derivative (polyInt0u P) = P := by
  ext n
  rw [Polynomial.coeff_derivative, polyInt0u_coeff]
  simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at hne ⊢
  field_simp

lemma derivative_polyIntu1 (P : Polynomial ℚ) :
    Polynomial.derivative (polyIntu1 P) = -P := by
  unfold polyIntu1
  rw [Polynomial.derivative_sub, Polynomial.derivative_C, zero_sub, derivative_polyInt0u]

lemma polyInt0u_derivative (P : Polynomial ℚ) :
    polyInt0u (Polynomial.derivative P) = P - Polynomial.C (P.eval 0) := by
  ext n
  rw [polyInt0u_coeff, Polynomial.coeff_sub, Polynomial.coeff_C]
  cases n with
  | zero =>
    simp [← Polynomial.coeff_zero_eq_eval_zero]
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Polynomial.coeff_derivative, sub_zero]
    have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast at hne ⊢
    field_simp

lemma polyIntu1_derivative (P : Polynomial ℚ) :
    polyIntu1 (Polynomial.derivative P) = Polynomial.C (P.eval 1) - P := by
  unfold polyIntu1 polyInt01
  rw [polyInt0u_derivative]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, map_sub]
  ring

lemma polyInt01_derivative (P : Polynomial ℚ) :
    polyInt01 (Polynomial.derivative P) = P.eval 1 - P.eval 0 := by
  unfold polyInt01
  rw [polyInt0u_derivative]
  simp

lemma polyInt01_ibp (P Q : Polynomial ℚ) :
    polyInt01 (P * Polynomial.derivative Q) =
      (P * Q).eval 1 - (P * Q).eval 0 - polyInt01 (Polynomial.derivative P * Q) := by
  have h := polyInt01_derivative (P * Q)
  rw [Polynomial.derivative_mul, polyInt01_add] at h
  linarith

lemma polyInt01_X_pow (k : ℕ) : polyInt01 (Polynomial.X ^ k) = 1 / ((k + 1 : ℕ) : ℚ) := by
  have h := polyInt01_derivative (Polynomial.C (1 / ((k + 1 : ℕ) : ℚ)) * Polynomial.X ^ (k + 1))
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel] at h
  have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hsimp : Polynomial.C (1 / ((k + 1 : ℕ) : ℚ)) * (Polynomial.C ((k + 1 : ℕ) : ℚ) * Polynomial.X ^ k) =
      Polynomial.X ^ k := by
    rw [← mul_assoc, ← map_mul, one_div_mul_cancel hne, map_one, one_mul]
  rw [hsimp] at h
  simp [h]

lemma polyInt01_beta (a b : ℕ) :
    polyInt01 (Polynomial.X ^ a * (1 - Polynomial.X) ^ b) =
      ((a.factorial * b.factorial : ℕ) : ℚ) / (((a + b + 1).factorial : ℕ) : ℚ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, add_zero, polyInt01_X_pow]
    rw [Nat.factorial_succ]
    push_cast
    have ha : (a.factorial : ℚ) ≠ 0 := by positivity
    have ha1 : ((a : ℚ) + 1) ≠ 0 := by positivity
    field_simp
  | succ b ih =>
    have hderiv : Polynomial.derivative (Polynomial.X ^ (a + 1)) =
        Polynomial.C ((a + 1 : ℕ) : ℚ) * Polynomial.X ^ a := by
      rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel]
    have hderiv2 : Polynomial.derivative ((1 - Polynomial.X : Polynomial ℚ) ^ (b + 1)) =
        -Polynomial.C ((b + 1 : ℕ) : ℚ) * (1 - Polynomial.X) ^ b := by
      rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X, Nat.add_sub_cancel]
      simp [Nat.cast_add, Nat.cast_one]
      ring
    have hibp := polyInt01_ibp ((1 - Polynomial.X : Polynomial ℚ) ^ (b + 1)) (Polynomial.X ^ (a + 1))
    rw [hderiv, hderiv2] at hibp
    have he1 : ((1 - Polynomial.X : Polynomial ℚ) ^ (b + 1) * Polynomial.X ^ (a + 1)).eval 1 = 0 := by simp
    have he0 : ((1 - Polynomial.X : Polynomial ℚ) ^ (b + 1) * Polynomial.X ^ (a + 1)).eval 0 = 0 := by simp
    rw [he1, he0, sub_zero, zero_sub] at hibp
    have hL : (1 - Polynomial.X) ^ (b + 1) * (Polynomial.C ((a + 1 : ℕ) : ℚ) * Polynomial.X ^ a) =
        Polynomial.C ((a + 1 : ℕ) : ℚ) * (Polynomial.X ^ a * (1 - Polynomial.X) ^ (b + 1)) := by ring
    have hR : -Polynomial.C ((b + 1 : ℕ) : ℚ) * (1 - Polynomial.X) ^ b * Polynomial.X ^ (a + 1) =
        Polynomial.C (-((b + 1 : ℕ) : ℚ)) * (Polynomial.X ^ (a + 1) * (1 - Polynomial.X) ^ b) := by
      simp only [map_neg]; ring
    rw [hL, hR, polyInt01_C_mul, polyInt01_C_mul, ih (a + 1)] at hibp
    have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hfact1 : (a + 1).factorial = (a + 1) * a.factorial := Nat.factorial_succ a
    have hfact2 : (b + 1).factorial = (b + 1) * b.factorial := Nat.factorial_succ b
    have hsum : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hsum, hfact1] at hibp
    rw [hfact2]
    push_cast at hibp ⊢
    have hden : (((a + (b + 1) + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp at hibp ⊢
    linarith

lemma polyInt01_comp_one_sub (P : Polynomial ℚ) :
    polyInt01 (P.comp (1 - Polynomial.X)) = polyInt01 P := by
  let Q := -(polyInt0u P).comp (1 - Polynomial.X)
  have hQ : Polynomial.derivative Q = P.comp (1 - Polynomial.X) := by
    dsimp only [Q]
    rw [Polynomial.derivative_neg, Polynomial.derivative_comp, derivative_polyInt0u,
      Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X]
    ring
  rw [← hQ, polyInt01_derivative]
  dsimp only [Q]
  simp [Polynomial.eval_comp, polyInt0u_eval_zero, polyInt01]

/-- Polynomial Green's function integral operator:
`greenInt l P (u) = (1 - u)^l ∫_0^u v^l P(v) dv + u^l ∫_u^1 (1 - v)^l P(v) dv`. -/
noncomputable def greenInt (l : ℕ) (P : Polynomial ℚ) : Polynomial ℚ :=
  (1 - Polynomial.X) ^ l * polyInt0u (Polynomial.X ^ l * P) +
    Polynomial.X ^ l * polyIntu1 ((1 - Polynomial.X) ^ l * P)

/-! ### Shifted Legendre Polynomials Normalized by `shiftLeg n (1) = 1` -/

/-- Shifted Legendre polynomial `L_n(u) = P_n(2u - 1) ∈ ℚ[X]`, normalized by `L_n(1) = 1`. -/
noncomputable def shiftLeg (n : ℕ) : Polynomial ℚ :=
  Polynomial.C ((-1 : ℚ) ^ n) * (Polynomial.shiftedLegendre n).map (Int.castRingHom ℚ)

/-- The weight polynomial `A(u) = u(1 - u)`. -/
noncomputable def weightA : Polynomial ℚ := Polynomial.X * (1 - Polynomial.X)

lemma shiftLeg_rodrigues (n : ℕ) :
    Polynomial.C ((n.factorial : ℕ) : ℚ) * shiftLeg n =
      Polynomial.derivative^[n] (Polynomial.X ^ n * (Polynomial.X - 1) ^ n) := by
  have hZ := Polynomial.factorial_mul_shiftedLegendre_eq n
  have hQ := congrArg (Polynomial.map (Int.castRingHom ℚ)) hZ
  have hmap_iter : ∀ (k : ℕ) (p : Polynomial ℤ),
      (Polynomial.derivative^[k] p).map (Int.castRingHom ℚ) =
        Polynomial.derivative^[k] (p.map (Int.castRingHom ℚ)) := by
    intro k
    induction k with
    | zero => intro p; rfl
    | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ← Polynomial.derivative_map]
  rw [Polynomial.map_mul, hmap_iter] at hQ
  simp only [Polynomial.map_natCast, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X] at hQ
  have hsign : (Polynomial.X - 1 : Polynomial ℚ) ^ n =
      Polynomial.C ((-1 : ℚ) ^ n) * (1 - Polynomial.X) ^ n := by
    have : (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * (1 - Polynomial.X) := by
      simp
    rw [this, mul_pow, ← map_pow]
  have hiter_C : ∀ (k : ℕ) (c : ℚ) (p : Polynomial ℚ),
      Polynomial.derivative^[k] (Polynomial.C c * p) = Polynomial.C c * Polynomial.derivative^[k] p := by
    intro k c
    induction k with
    | zero => intro p; rfl
    | succ k ih =>
      intro p
      simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul]
  rw [hsign, mul_left_comm, hiter_C]
  unfold shiftLeg
  rw [← mul_assoc, mul_comm (Polynomial.C ((n.factorial : ℕ) : ℚ)), mul_assoc, ← hQ]
  simp

lemma shiftLeg_natDegree (n : ℕ) : (shiftLeg n).natDegree = n := by
  unfold shiftLeg
  have hne : ((-1 : ℚ) ^ n) ≠ 0 := by positivity
  rw [Polynomial.natDegree_C_mul hne]
  have hmap : ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℚ)).natDegree =
      (Polynomial.shiftedLegendre n).natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
  rw [hmap, Polynomial.natDegree_shiftedLegendre]

lemma shiftLeg_coeff (n k : ℕ) :
    (shiftLeg n).coeff k =
      (-1 : ℚ) ^ (n + k) * (n.choose k : ℚ) * ((n + k).choose n : ℚ) := by
  unfold shiftLeg
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre]
  simp only [Int.coe_castRingHom]
  push_cast
  rw [pow_add]
  ring

lemma shiftLeg_leadingCoeff (n : ℕ) :
    (shiftLeg n).leadingCoeff = ((2 * n).choose n : ℚ) := by
  rw [Polynomial.leadingCoeff, shiftLeg_natDegree, shiftLeg_coeff, Nat.choose_self]
  have heven : (-1 : ℚ) ^ (n + n) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  rw [heven, two_mul]
  simp

lemma shiftLeg_symm (n : ℕ) :
    (shiftLeg n).comp (1 - Polynomial.X) = Polynomial.C ((-1 : ℚ) ^ n) * shiftLeg n := by
  have hZ := Polynomial.neg_one_pow_mul_shiftedLegendre_comp_one_sub_X_eq n
  have hQ := congrArg (Polynomial.map (Int.castRingHom ℚ)) hZ
  rw [Polynomial.map_mul, Polynomial.map_comp] at hQ
  simp only [Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_sub,
    Polynomial.map_X] at hQ
  unfold shiftLeg
  rw [Polynomial.mul_comp, Polynomial.C_comp]
  have h1 : ((-1 : Polynomial ℚ) ^ n) = Polynomial.C ((-1 : ℚ) ^ n) := by simp
  rw [h1] at hQ
  calc Polynomial.C ((-1 : ℚ) ^ n) * ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℚ)).comp (1 - Polynomial.X)
      = (Polynomial.shiftedLegendre n).map (Int.castRingHom ℚ) := hQ
    _ = Polynomial.C ((-1 : ℚ) ^ n) * (Polynomial.C ((-1 : ℚ) ^ n) *
          (Polynomial.shiftedLegendre n).map (Int.castRingHom ℚ)) := by
        rw [← mul_assoc, ← map_mul, ← mul_pow]; simp

lemma shiftLeg_eval_one (n : ℕ) : (shiftLeg n).eval 1 = 1 := by
  have hsym := congrArg (Polynomial.eval 0) (shiftLeg_symm n)
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    sub_zero, Polynomial.eval_mul, Polynomial.eval_C] at hsym
  have h0 : (shiftLeg n).eval 0 = (-1 : ℚ) ^ n := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, shiftLeg_coeff]; simp
  rw [h0] at hsym
  rw [hsym, ← mul_pow]; norm_num

lemma shiftLeg_zero : shiftLeg 0 = 1 := by
  ext k; rw [shiftLeg_coeff, Polynomial.coeff_one]; cases k <;> simp

lemma shiftLeg_one : shiftLeg 1 = 2 * Polynomial.X - 1 := by
  ext k; rw [shiftLeg_coeff]
  match k with
  | 0 => norm_num [Polynomial.coeff_one, Polynomial.coeff_X]
  | 1 => norm_num [Nat.choose, Polynomial.coeff_one, Polynomial.coeff_X]
  | k + 2 =>
    simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2), Polynomial.coeff_one, Polynomial.coeff_X]

lemma shiftLeg_two : shiftLeg 2 = 6 * Polynomial.X ^ 2 - 6 * Polynomial.X + 1 := by
  ext k; rw [shiftLeg_coeff]
  match k with
  | 0 => norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
  | 1 => norm_num [Nat.choose, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
  | 2 => norm_num [Nat.choose, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
  | k + 3 =>
    simp [Nat.choose_eq_zero_of_lt (by omega : 2 < k + 3), Polynomial.coeff_X_pow,
      Polynomial.coeff_one, Polynomial.coeff_X]

lemma shiftLeg_three :
    shiftLeg 3 = 20 * Polynomial.X ^ 3 - 30 * Polynomial.X ^ 2 + 12 * Polynomial.X - 1 := by
  ext k; rw [shiftLeg_coeff]
  match k with
  | 0 => norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
  | 1 => norm_num [Nat.choose, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
  | 2 => norm_num [Nat.choose, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
  | 3 => norm_num [Nat.choose, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
  | k + 4 =>
    simp [Nat.choose_eq_zero_of_lt (by omega : 3 < k + 4), Polynomial.coeff_X_pow,
      Polynomial.coeff_one, Polynomial.coeff_X]

/-! ### Iterated Integration by Parts & Orthogonality -/

lemma polyInt01_iter_ibp (m : ℕ) :
    ∀ (F G : Polynomial ℚ),
      (∀ j < m, (Polynomial.derivative^[j] F).eval 0 = 0 ∧ (Polynomial.derivative^[j] F).eval 1 = 0) →
      polyInt01 (Polynomial.derivative^[m] F * G) =
        (-1 : ℚ) ^ m * polyInt01 (F * Polynomial.derivative^[m] G) := by
  induction m with
  | zero => intro F G _; simp
  | succ m ih =>
    intro F G hbd
    have hstep : Polynomial.derivative^[m + 1] F * G =
        G * Polynomial.derivative (Polynomial.derivative^[m] F) := by
      rw [Function.iterate_succ_apply', mul_comm]
    rw [hstep, polyInt01_ibp]
    have hm := hbd m (Nat.lt_succ_self m)
    simp only [Polynomial.eval_mul, hm.1, hm.2, mul_zero, sub_zero, zero_sub]
    rw [mul_comm (Polynomial.derivative G)]
    have hbd' : ∀ j < m, (Polynomial.derivative^[j] F).eval 0 = 0 ∧
        (Polynomial.derivative^[j] F).eval 1 = 0 := fun j hj => hbd j (Nat.lt_succ_of_lt hj)
    rw [ih F (Polynomial.derivative G) hbd']
    rw [← Function.iterate_succ_apply Polynomial.derivative m G, pow_succ']
    ring

lemma deriv_pow_mul_vanish (a b j : ℕ) (hja : j < a) (hjb : j < b) :
    (Polynomial.derivative^[j] (Polynomial.X ^ a * (Polynomial.X - 1 : Polynomial ℚ) ^ b)).eval 0 = 0 ∧
    (Polynomial.derivative^[j] (Polynomial.X ^ a * (Polynomial.X - 1 : Polynomial ℚ) ^ b)).eval 1 = 0 := by
  have hdiv : ∀ (k : ℕ) (r : ℚ) (p : Polynomial ℚ),
      ∀ t ≤ k, (Polynomial.X - Polynomial.C r) ^ (k - t) ∣
        Polynomial.derivative^[t] ((Polynomial.X - Polynomial.C r) ^ k * p) := by
    intro k r p t
    induction t with
    | zero => intro _; exact dvd_mul_right _ _
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply']
      rcases ih (by omega) with ⟨q, hq⟩
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      have hsub : k - t = (k - (t + 1)) + 1 := by omega
      rw [hsub]
      refine dvd_add ?_ ?_
      · rw [Nat.add_sub_cancel]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _
      · rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  constructor
  · have hd := hdiv a 0 ((Polynomial.X - 1) ^ b) j (by omega)
    simp only [map_zero, sub_zero] at hd
    rcases hd with ⟨q, hq⟩
    rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (by omega), zero_mul]
  · have hd := hdiv b 1 (Polynomial.X ^ a) j (by omega)
    rw [mul_comm (Polynomial.X ^ a)]
    simp only [map_one] at hd
    rcases hd with ⟨q, hq⟩
    rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, sub_self, zero_pow (by omega), zero_mul]

lemma polyInt01_rodrigues_general (m a b : ℕ) (hma : m ≤ a) (hmb : m ≤ b) (G : Polynomial ℚ) :
    polyInt01 (Polynomial.derivative^[m] (Polynomial.X ^ a * (Polynomial.X - 1) ^ b) * G) =
      (-1 : ℚ) ^ m * polyInt01 (Polynomial.X ^ a * (Polynomial.X - 1) ^ b * Polynomial.derivative^[m] G) :=
  polyInt01_iter_ibp m _ G (fun j hj => deriv_pow_mul_vanish a b j (by omega) (by omega))

lemma iterate_derivative_eq_zero_of_natDegree_lt (m : ℕ) (P : Polynomial ℚ) (hP : P.natDegree < m) :
    Polynomial.derivative^[m] P = 0 := by
  induction m generalizing P with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : P.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
      clear ih h0 hP P
      induction m with
      | zero => rfl
      | succ k ihk => simp [Function.iterate_succ_apply', ihk]
    · apply ih
      have := Polynomial.natDegree_derivative_lt (p := P) (by omega)
      omega

lemma polyInt01_shiftLeg_mul_of_natDegree_lt (n : ℕ) (P : Polynomial ℚ) (hP : P.natDegree < n) :
    polyInt01 (shiftLeg n * P) = 0 := by
  have hfact : ((n.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hfact
  rw [mul_zero, ← polyInt01_C_mul, ← mul_assoc, shiftLeg_rodrigues,
    polyInt01_rodrigues_general n n n (le_refl n) (le_refl n),
    iterate_derivative_eq_zero_of_natDegree_lt n P hP, mul_zero, polyInt01_zero, mul_zero]

lemma polyInt01_shiftLeg_mul_self (n : ℕ) :
    polyInt01 (shiftLeg n * shiftLeg n) = 1 / (2 * (n : ℚ) + 1) := by
  have hfact : ((n.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hfact
  rw [← polyInt01_C_mul, ← mul_assoc, shiftLeg_rodrigues,
    polyInt01_rodrigues_general n n n (le_refl n) (le_refl n)]
  have hiter_L : Polynomial.derivative^[n] (shiftLeg n) =
      Polynomial.C (((n.factorial : ℕ) : ℚ) * ((2 * n).choose n : ℚ)) := by
    have hdeg := shiftLeg_natDegree n
    have hlc := shiftLeg_leadingCoeff n
    have hgen : ∀ (k : ℕ) (p : Polynomial ℚ), p.natDegree = k →
        Polynomial.derivative^[k] p = Polynomial.C (((k.factorial : ℕ) : ℚ) * p.leadingCoeff) := by
      intro k
      induction k with
      | zero =>
        intro p hp
        rw [Polynomial.eq_C_of_natDegree_eq_zero hp]
        simp
      | succ k ih =>
        intro p hp
        have hdecomp : p = Polynomial.C p.leadingCoeff * Polynomial.X ^ (k + 1) + p.eraseLead := by
          ext m
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.eraseLead_coeff]
          by_cases hm : m = k + 1
          · subst hm; simp [Polynomial.leadingCoeff, hp]
          · have hm' : m ≠ p.natDegree := by omega
            simp [hm, hm']
        have herase : p.eraseLead.natDegree < k + 1 := by
          refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_)
          rw [Polynomial.eraseLead_coeff]
          split_ifs with h
          · rfl
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hiter_add : ∀ (t : ℕ) (a b : Polynomial ℚ),
            Polynomial.derivative^[t] (a + b) = Polynomial.derivative^[t] a + Polynomial.derivative^[t] b := by
          intro t a b; induction t with
          | zero => rfl
          | succ t iht => simp [Function.iterate_succ_apply', iht]
        have hiter_C : ∀ (t : ℕ) (c : ℚ) (q : Polynomial ℚ),
            Polynomial.derivative^[t] (Polynomial.C c * q) = Polynomial.C c * Polynomial.derivative^[t] q := by
          intro t c q; induction t with
          | zero => rfl
          | succ t iht => simp [Function.iterate_succ_apply', iht]
        conv_lhs => rw [hdecomp]
        rw [hiter_add, iterate_derivative_eq_zero_of_natDegree_lt (k + 1) _ herase,
          add_zero, hiter_C, Polynomial.iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_self,
          Nat.sub_self, pow_zero, mul_one, ← map_mul, mul_comm]
    rw [hgen n (shiftLeg n) hdeg, hlc]
  rw [hiter_L]
  have hsign : (Polynomial.X - 1 : Polynomial ℚ) ^ n =
      Polynomial.C ((-1 : ℚ) ^ n) * (1 - Polynomial.X) ^ n := by
    have : (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * (1 - Polynomial.X) := by
      simp
    rw [this, mul_pow, ← map_pow]
  rw [hsign]
  have hrew : Polynomial.X ^ n * (Polynomial.C ((-1 : ℚ) ^ n) * (1 - Polynomial.X) ^ n) *
      Polynomial.C (((n.factorial : ℕ) : ℚ) * ((2 * n).choose n : ℚ)) =
      Polynomial.C ((-1 : ℚ) ^ n * (((n.factorial : ℕ) : ℚ) * ((2 * n).choose n : ℚ))) *
      (Polynomial.X ^ n * (1 - Polynomial.X) ^ n) := by
    simp only [map_mul]; ring
  rw [hrew, polyInt01_C_mul, polyInt01_beta n n]
  have hchoose : (2 * n).choose n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at this
    linarith
  have hchooseQ : ((2 * n).choose n : ℚ) * ((n.factorial : ℚ) * (n.factorial : ℚ)) =
      ((2 * n).factorial : ℚ) := by exact_mod_cast hchoose
  have hfact2n : (n + n + 1).factorial = (2 * n + 1) * (2 * n).factorial := by
    rw [show n + n + 1 = (2 * n) + 1 by omega, Nat.factorial_succ]
  rw [hfact2n]
  push_cast
  have h1 : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hden1 : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  have hden2 : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
  calc (-1 : ℚ) ^ n * ((-1 : ℚ) ^ n * ((n.factorial : ℚ) * ((2 * n).choose n : ℚ)) *
        ((n.factorial : ℚ) * (n.factorial : ℚ) / ((2 * (n : ℚ) + 1) * ((2 * n).factorial : ℚ))))
      = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * (n.factorial : ℚ) *
          ((((2 * n).choose n : ℚ) * ((n.factorial : ℚ) * (n.factorial : ℚ))) /
            ((2 * (n : ℚ) + 1) * ((2 * n).factorial : ℚ))) := by ring
    _ = (n.factorial : ℚ) * (((2 * n).factorial : ℚ) / ((2 * (n : ℚ) + 1) * ((2 * n).factorial : ℚ))) := by
          rw [h1, one_mul, hchooseQ]
    _ = (n.factorial : ℚ) * (1 / (2 * (n : ℚ) + 1)) := by field_simp

theorem polyInt01_shiftLeg_orth (m n : ℕ) :
    polyInt01 (shiftLeg m * shiftLeg n) = if m = n then 1 / (2 * (n : ℚ) + 1) else 0 := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [ite_eq_right (ne_of_lt hlt), mul_comm]
    exact polyInt01_shiftLeg_mul_of_natDegree_lt n (shiftLeg m) (by rw [shiftLeg_natDegree]; exact hlt)
  · rw [ite_eq_left rfl]; exact polyInt01_shiftLeg_mul_self m
  · rw [ite_eq_right (ne_of_gt hgt)]
    exact polyInt01_shiftLeg_mul_of_natDegree_lt m (shiftLeg n) (by rw [shiftLeg_natDegree]; exact hgt)

lemma shiftLeg_coeff_self (n : ℕ) :
    (shiftLeg n).coeff n = ((2 * n).choose n : ℚ) := by
  have h := shiftLeg_leadingCoeff n
  rw [Polynomial.leadingCoeff, shiftLeg_natDegree] at h
  exact h

/-- Every polynomial `P ∈ ℚ[X]` of `natDegree ≤ N` is a linear combination of `shiftLeg 0, ..., shiftLeg N`. -/
lemma exists_shiftLeg_expansion (N : ℕ) :
    ∀ P : Polynomial ℚ, P.natDegree ≤ N →
      ∃ c : Fin (N + 1) → ℚ, P = ∑ k : Fin (N + 1), Polynomial.C (c k) * shiftLeg k.val := by
  induction N with
  | zero =>
    intro P hP
    refine ⟨fun _ => P.coeff 0, ?_⟩
    rw [Fin.sum_univ_one, Fin.val_zero, shiftLeg_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)
  | succ N ih =>
    intro P hP
    let α : ℚ := P.coeff (N + 1) / ((2 * (N + 1)).choose (N + 1) : ℚ)
    let R : Polynomial ℚ := P - Polynomial.C α * shiftLeg (N + 1)
    have hRdeg : R.natDegree ≤ N := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hkeq : k = N + 1
      · subst hkeq
        have hlc := shiftLeg_coeff_self (N + 1)
        have hne : ((2 * (N + 1)).choose (N + 1) : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (show N + 1 ≤ 2 * (N + 1) by omega)).ne'
        rw [hlc]; dsimp only [α]; field_simp; ring
      · have hgt : N + 1 < k := by omega
        have h1 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have h2 : (shiftLeg (N + 1)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [shiftLeg_natDegree]; exact hgt)
        rw [h1, h2, mul_zero, sub_zero]
    rcases ih R hRdeg with ⟨cR, hcR⟩
    refine ⟨fun k => if h : k.val ≤ N then cR ⟨k.val, by omega⟩ else α, ?_⟩
    rw [Fin.sum_univ_castSucc]
    dsimp only
    have hlast : (if h : (Fin.last (N + 1)).val ≤ N then cR ⟨(Fin.last (N + 1)).val, by omega⟩ else α) = α := by
      simp
    rw [hlast, Fin.val_last]
    have hinit : (∑ x : Fin (N + 1), Polynomial.C
        (if h : x.castSucc.val ≤ N then cR ⟨x.castSucc.val, by omega⟩ else α) *
        shiftLeg x.castSucc.val) = R := by
      rw [hcR]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Fin.val_castSucc, show x.val ≤ N by omega]
    rw [hinit]
    simp [R]

/-- Purely algebraic strict positivity of `∫_0^1 P(u)^2 du > 0` for every nonzero `P ∈ ℚ[X]`. -/
theorem polyInt01_sq_pos {P : Polynomial ℚ} (hP : P ≠ 0) : 0 < polyInt01 (P * P) := by
  rcases exists_shiftLeg_expansion P.natDegree P (le_refl _) with ⟨c, hc⟩
  have hsum : polyInt01 (P * P) = ∑ k : Fin (P.natDegree + 1), c k ^ 2 / (2 * (k.val : ℚ) + 1) := by
    conv_lhs => rw [hc]
    rw [Finset.sum_mul, polyInt01_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, polyInt01_sum]
    rw [Finset.sum_eq_single k]
    · have hrew : Polynomial.C (c k) * shiftLeg k.val * (Polynomial.C (c k) * shiftLeg k.val) =
          Polynomial.C (c k ^ 2) * (shiftLeg k.val * shiftLeg k.val) := by simp [sq]; ring
      rw [hrew, polyInt01_C_mul, polyInt01_shiftLeg_mul_self]; ring
    · intro j _ hjk
      have hrew : Polynomial.C (c k) * shiftLeg k.val * (Polynomial.C (c j) * shiftLeg j.val) =
          Polynomial.C (c k * c j) * (shiftLeg k.val * shiftLeg j.val) := by simp; ring
      rw [hrew, polyInt01_C_mul, polyInt01_shiftLeg_orth, ite_eq_right (fun h => hjk (Fin.ext h.symm)),
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hsum]
  have hex : ∃ k : Fin (P.natDegree + 1), c k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP
    rw [hc]
    exact Finset.sum_eq_zero fun k _ => by rw [hall k, map_zero, zero_mul]
  rcases hex with ⟨k0, hk0⟩
  have hpos0 : 0 < c k0 ^ 2 / (2 * (k0.val : ℚ) + 1) := by
    have h1 : 0 < c k0 ^ 2 := sq_pos_of_ne_zero hk0
    have h2 : (0 : ℚ) < 2 * (k0.val : ℚ) + 1 := by positivity
    exact div_pos h1 h2
  exact Finset.sum_pos' (fun k _ => div_nonneg (sq_nonneg _) (by positivity))
    ⟨k0, Finset.mem_univ k0, hpos0⟩

/-! ### Shifted Legendre ODE and Exact Polynomial Green's Function Identity (`eq:L5`) -/

/-- The shifted Legendre ODE: `(u(1 - u) L_s'(u))' = -s(s + 1) L_s(u)`. -/
theorem shiftLeg_ode (s : ℕ) :
    Polynomial.derivative (weightA * Polynomial.derivative (shiftLeg s)) =
      Polynomial.C (-((s * (s + 1) : ℕ) : ℚ)) * shiftLeg s := by
  let Q := Polynomial.derivative (weightA * Polynomial.derivative (shiftLeg s))
  have hQdeg : Q.natDegree ≤ s := by
    have h1 : (Polynomial.derivative (shiftLeg s)).natDegree ≤ s - 1 := by
      have := Polynomial.natDegree_derivative_le (shiftLeg s)
      rw [shiftLeg_natDegree] at this; exact this
    have hAdeg : weightA.natDegree ≤ 2 := by
      unfold weightA
      calc (Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ).natDegree
          ≤ (Polynomial.X : Polynomial ℚ).natDegree + (1 - Polynomial.X : Polynomial ℚ).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + 1 := by
            have h1 : (1 - Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by
              calc (1 - Polynomial.X : Polynomial ℚ).natDegree
                  ≤ max (1 : Polynomial ℚ).natDegree (Polynomial.X : Polynomial ℚ).natDegree :=
                    Polynomial.natDegree_sub_le _ _
                _ ≤ 1 := by simp
            rw [Polynomial.natDegree_X]; omega
    have h2 : (weightA * Polynomial.derivative (shiftLeg s)).natDegree ≤ s + 1 := by
      by_cases hs0 : s = 0
      · subst hs0; rw [shiftLeg_zero, Polynomial.derivative_one, mul_zero]; simp
      · calc (weightA * Polynomial.derivative (shiftLeg s)).natDegree
            ≤ weightA.natDegree + (Polynomial.derivative (shiftLeg s)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 2 + (s - 1) := Nat.add_le_add hAdeg h1
          _ = s + 1 := by omega
    calc Q.natDegree ≤ (weightA * Polynomial.derivative (shiftLeg s)).natDegree - 1 :=
          Polynomial.natDegree_derivative_le _
      _ ≤ (s + 1) - 1 := Nat.sub_le_sub_right h2 1
      _ = s := by omega
  -- Prove Q is orthogonal to all shiftLeg k with k < s
  have horth : ∀ k < s, polyInt01 (Q * shiftLeg k) = 0 := by
    intro k hk
    have h1 := polyInt01_ibp (shiftLeg k) (weightA * Polynomial.derivative (shiftLeg s))
    have he1 : (shiftLeg k * (weightA * Polynomial.derivative (shiftLeg s))).eval 1 = 0 := by
      simp [weightA]
    have he0 : (shiftLeg k * (weightA * Polynomial.derivative (shiftLeg s))).eval 0 = 0 := by
      simp [weightA]
    rw [he1, he0, sub_zero, zero_sub] at h1
    have h2 := polyInt01_ibp (weightA * Polynomial.derivative (shiftLeg k)) (shiftLeg s)
    have he1' : (weightA * Polynomial.derivative (shiftLeg k) * shiftLeg s).eval 1 = 0 := by
      simp [weightA]
    have he0' : (weightA * Polynomial.derivative (shiftLeg k) * shiftLeg s).eval 0 = 0 := by
      simp [weightA]
    rw [he1', he0', sub_zero, zero_sub] at h2
    have hcomm : Polynomial.derivative (shiftLeg k) * (weightA * Polynomial.derivative (shiftLeg s)) =
        weightA * Polynomial.derivative (shiftLeg k) * Polynomial.derivative (shiftLeg s) := by ring
    rw [mul_comm Q, h1, hcomm, h2, neg_neg, mul_comm _ (shiftLeg s)]
    apply polyInt01_shiftLeg_mul_of_natDegree_lt
    -- deg(derivative (weightA * derivative (shiftLeg k))) ≤ k < s
    have hdk : (Polynomial.derivative (shiftLeg k)).natDegree ≤ k - 1 := by
      have := Polynomial.natDegree_derivative_le (shiftLeg k)
      rw [shiftLeg_natDegree] at this; exact this
    have hAdeg : weightA.natDegree ≤ 2 := by
      unfold weightA
      calc (Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ).natDegree
          ≤ (Polynomial.X : Polynomial ℚ).natDegree + (1 - Polynomial.X : Polynomial ℚ).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + 1 := by
            have h1' : (1 - Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by
              calc (1 - Polynomial.X : Polynomial ℚ).natDegree
                  ≤ max (1 : Polynomial ℚ).natDegree (Polynomial.X : Polynomial ℚ).natDegree :=
                    Polynomial.natDegree_sub_le _ _
                _ ≤ 1 := by simp
            rw [Polynomial.natDegree_X]; omega
    by_cases hk0 : k = 0
    · subst hk0; rw [shiftLeg_zero, Polynomial.derivative_one, mul_zero, Polynomial.derivative_zero]
      simp; omega
    · have hprod : (weightA * Polynomial.derivative (shiftLeg k)).natDegree ≤ k + 1 := by
        calc (weightA * Polynomial.derivative (shiftLeg k)).natDegree
            ≤ weightA.natDegree + (Polynomial.derivative (shiftLeg k)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 2 + (k - 1) := Nat.add_le_add hAdeg hdk
          _ = k + 1 := by omega
      have hfin : (Polynomial.derivative (weightA * Polynomial.derivative (shiftLeg k))).natDegree ≤ k := by
        calc (Polynomial.derivative (weightA * Polynomial.derivative (shiftLeg k))).natDegree
            ≤ (weightA * Polynomial.derivative (shiftLeg k)).natDegree - 1 := Polynomial.natDegree_derivative_le _
          _ ≤ (k + 1) - 1 := Nat.sub_le_sub_right hprod 1
          _ = k := by omega
      omega
  rcases exists_shiftLeg_expansion s Q hQdeg with ⟨c, hc⟩
  have hc_zero : ∀ k : Fin (s + 1), k.val < s → c k = 0 := by
    intro k hk
    have hdot := horth k.val hk
    rw [hc, Finset.sum_mul, polyInt01_sum] at hdot
    rw [Finset.sum_eq_single k] at hdot
    · rw [mul_assoc, polyInt01_C_mul, polyInt01_shiftLeg_mul_self] at hdot
      have hpos : (1 / (2 * (k.val : ℚ) + 1)) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hdot).resolve_right hpos
    · intro j _ hjk
      rw [mul_assoc, polyInt01_C_mul, polyInt01_shiftLeg_orth,
        ite_eq_right (fun h => hjk (Fin.ext h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hQeq : Q = Polynomial.C (c (Fin.last s)) * shiftLeg s := by
    rw [hc, Finset.sum_eq_single (Fin.last s)]
    · simp
    · intro j _ hjs
      have hjlt : j.val < s := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
        (fun h => hjs (Fin.ext h))
      rw [hc_zero j hjlt, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Identify c (Fin.last s) by comparing the coeff of X^s!
  have hcoeff : Q.coeff s = -((s * (s + 1) : ℕ) : ℚ) * (shiftLeg s).coeff s := by
    have hAexp : weightA = Polynomial.X - Polynomial.X ^ 2 := by unfold weightA; ring
    have hQexp : Q = Polynomial.derivative ((Polynomial.X - Polynomial.X ^ 2) *
        Polynomial.derivative (shiftLeg s)) := by simp [Q, hAexp]
    rw [hQexp, Polynomial.coeff_derivative, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
    have hX2 : (Polynomial.X ^ 2 * Polynomial.derivative (shiftLeg s)).coeff (s + 1) =
        (Polynomial.derivative (shiftLeg s)).coeff (s - 1) := by
      cases s with
      | zero => simp [shiftLeg_zero]
      | succ s' =>
        rw [show s' + 1 + 1 = (s' + 1 - 1) + 2 by omega, mul_comm, Polynomial.coeff_mul_X_pow]
    have h0 : (Polynomial.derivative (shiftLeg s)).coeff s = 0 := by
      rw [Polynomial.coeff_derivative]
      have : (shiftLeg s).coeff (s + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [shiftLeg_natDegree]; omega)
      simp [this]
    rw [h0, hX2, zero_sub]
    cases s with
    | zero => simp [shiftLeg_zero]
    | succ s' =>
      simp only [Nat.succ_sub_one, Polynomial.coeff_derivative]
      push_cast; ring
  have hcoeff2 := congrArg (fun p => p.coeff s) hQeq
  rw [Polynomial.coeff_C_mul, hcoeff] at hcoeff2
  have hlc_ne : (shiftLeg s).coeff s ≠ 0 := by
    rw [shiftLeg_coeff_self]
    exact_mod_cast (Nat.choose_pos (show s ≤ 2 * s by omega)).ne'
  have hceq : c (Fin.last s) = -((s * (s + 1) : ℕ) : ℚ) :=
    mul_right_cancel₀ hlc_ne hcoeff2.symm
  rw [hceq] at hQeq
  exact hQeq

/-- Expanded `l`-th derivative of the shifted Legendre ODE. -/
lemma shiftLeg_ode_iter (s l : ℕ) :
    weightA * Polynomial.derivative^[l + 2] (shiftLeg s) +
      Polynomial.C ((l + 1 : ℕ) : ℚ) * ((1 - 2 * Polynomial.X) * Polynomial.derivative^[l + 1] (shiftLeg s)) +
      Polynomial.C (((s * (s + 1) : ℤ) - (l * (l + 1) : ℤ) : ℤ) : ℚ) * Polynomial.derivative^[l] (shiftLeg s) = 0 := by
  induction l with
  | zero =>
    have h := shiftLeg_ode s
    rw [Polynomial.derivative_mul] at h
    have hA' : Polynomial.derivative weightA = 1 - 2 * Polynomial.X := by
      unfold weightA; rw [Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X]; ring
    rw [hA'] at h
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply',
      Nat.zero_add, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one, map_one, one_mul]
    have h1 : Polynomial.C (((s * (s + 1) : ℤ) : ℚ)) * shiftLeg s =
        - (Polynomial.C (-((s * (s + 1) : ℕ) : ℚ)) * shiftLeg s) := by
      simp only [map_neg]; push_cast; ring
    rw [h1, ← h]; ring
  | succ l ih =>
    have hd := congrArg Polynomial.derivative ih
    rw [Polynomial.derivative_zero, Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
      Polynomial.derivative_C_mul] at hd
    have hA' : Polynomial.derivative weightA = 1 - 2 * Polynomial.X := by
      unfold weightA; rw [Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X]; ring
    have hB' : Polynomial.derivative (1 - 2 * Polynomial.X : Polynomial ℚ) = -2 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_mul,
        Polynomial.derivative_ofNat, Polynomial.derivative_X]; ring
    rw [hA', hB'] at hd
    simp only [← Function.iterate_succ_apply' Polynomial.derivative] at hd
    have hC1 : Polynomial.C ((l + 1 + 1 : ℕ) : ℚ) = Polynomial.C ((l + 1 : ℕ) : ℚ) + 1 := by
      push_cast; simp
    have hC2 : Polynomial.C (((s * (s + 1) : ℤ) - (((l + 1 : ℕ) : ℤ) * (((l + 1 : ℕ) : ℤ) + 1)) : ℤ) : ℚ) =
        Polynomial.C (((s * (s + 1) : ℤ) - (l * (l + 1) : ℤ) : ℤ) : ℚ) -
        2 * Polynomial.C ((l + 1 : ℕ) : ℚ) := by
      have : (((s * (s + 1) : ℤ) - (((l + 1 : ℕ) : ℤ) * (((l + 1 : ℕ) : ℤ) + 1)) : ℤ) : ℚ) =
          (((s * (s + 1) : ℤ) - (l * (l + 1) : ℤ) : ℤ) : ℚ) - 2 * ((l + 1 : ℕ) : ℚ) := by
        push_cast; ring
      rw [this, map_sub, map_mul, map_ofNat]
    rw [hC1, hC2]
    linear_combination hd

/-- **Exact Polynomial Green's Function Identity (`eq:L5` in `paper.tex`):**
For all integers `1 ≤ l ≤ s`,
`∫_0^1 K(u, v)^l L_s^{(l)}(v) dv = (l / (s(s+1))) * A(u)^l L_s^{(l)}(u)`. -/
theorem greenInt_shiftLeg_deriv (s l : ℕ) (hl : 1 ≤ l) (hs : 1 ≤ s) :
    greenInt l (Polynomial.derivative^[l] (shiftLeg s)) =
      Polynomial.C ((l : ℚ) / ((s * (s + 1) : ℕ) : ℚ)) *
        (weightA ^ l * Polynomial.derivative^[l] (shiftLeg s)) := by
  set D0 := Polynomial.derivative^[l] (shiftLeg s)
  set D1 := Polynomial.derivative^[l + 1] (shiftLeg s)
  set D2 := Polynomial.derivative^[l + 2] (shiftLeg s)
  have hD0' : Polynomial.derivative D0 = D1 := by
    dsimp only [D0, D1]; rw [Function.iterate_succ_apply']
  have hD1' : Polynomial.derivative D1 = D2 := by
    dsimp only [D1, D2]; rw [Function.iterate_succ_apply' Polynomial.derivative (l + 1)]
  have hode := shiftLeg_ode_iter s l
  change weightA * D2 + Polynomial.C ((l + 1 : ℕ) : ℚ) * ((1 - 2 * Polynomial.X) * D1) +
      Polynomial.C (((s * (s + 1) : ℤ) - (l * (l + 1) : ℤ) : ℤ) : ℚ) * D0 = 0 at hode
  -- Explicit antiderivative for F(u) = ∫_0^u v^l D0(v) dv
  let F_ant := Polynomial.X ^ (l + 1) * (Polynomial.C (l : ℚ) * D0 - (1 - Polynomial.X) * D1)
  have hF' : Polynomial.derivative F_ant =
      Polynomial.C ((s * (s + 1) : ℕ) : ℚ) * (Polynomial.X ^ l * D0) := by
    dsimp only [F_ant]
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, Polynomial.derivative_sub,
      Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_one, Polynomial.derivative_X, hD0', hD1']
    have hA : weightA = Polynomial.X * (1 - Polynomial.X) := rfl
    have hCeq : Polynomial.C (((s * (s + 1) : ℤ) - (l * (l + 1) : ℤ) : ℤ) : ℚ) =
        Polynomial.C ((s * (s + 1) : ℕ) : ℚ) - Polynomial.C (l : ℚ) * Polynomial.C ((l + 1 : ℕ) : ℚ) := by
      have : (((s * (s + 1) : ℤ) - (l * (l + 1) : ℤ) : ℤ) : ℚ) =
          ((s * (s + 1) : ℕ) : ℚ) - (l : ℚ) * ((l + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [this, map_sub, map_mul]
    rw [hCeq, hA] at hode
    have hpow : (Polynomial.X : Polynomial ℚ) ^ (l + 1) = (Polynomial.X : Polynomial ℚ) ^ l * Polynomial.X := by
      rw [pow_succ]
    have hCl1 : Polynomial.C ((l + 1 : ℕ) : ℚ) = Polynomial.C (l : ℚ) + 1 := by push_cast; simp
    rw [hpow, Nat.add_sub_cancel, hCl1]
    rw [hCl1] at hode
    linear_combination -Polynomial.X ^ l * hode
  have hF0 : F_ant.eval 0 = 0 := by simp [F_ant]
  have hF_int : Polynomial.C ((s * (s + 1) : ℕ) : ℚ) * polyInt0u (Polynomial.X ^ l * D0) = F_ant := by
    have h1 := polyInt0u_derivative F_ant
    rw [hF', hF0, map_zero, sub_zero, ← Polynomial.smul_eq_C_mul, polyInt0u_smul,
      Polynomial.smul_eq_C_mul] at h1
    exact h1
  -- Explicit antiderivative for G(u) = ∫_u^1 (1 - v)^l D0(v) dv
  let G_ant := (1 - Polynomial.X) ^ (l + 1) * (Polynomial.C (l : ℚ) * D0 + Polynomial.X * D1)
  have hG' : Polynomial.derivative (-G_ant) =
      Polynomial.C ((s * (s + 1) : ℕ) : ℚ) * ((1 - Polynomial.X) ^ l * D0) := by
    dsimp only [G_ant]
    rw [Polynomial.derivative_neg, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
      Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X, hD0', hD1']
    have hA : weightA = Polynomial.X * (1 - Polynomial.X) := rfl
    have hCeq : Polynomial.C (((s * (s + 1) : ℤ) - (l * (l + 1) : ℤ) : ℤ) : ℚ) =
        Polynomial.C ((s * (s + 1) : ℕ) : ℚ) - Polynomial.C (l : ℚ) * Polynomial.C ((l + 1 : ℕ) : ℚ) := by
      have : (((s * (s + 1) : ℤ) - (l * (l + 1) : ℤ) : ℤ) : ℚ) =
          ((s * (s + 1) : ℕ) : ℚ) - (l : ℚ) * ((l + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [this, map_sub, map_mul]
    rw [hCeq, hA] at hode
    have hpow : (1 - Polynomial.X : Polynomial ℚ) ^ (l + 1) =
        (1 - Polynomial.X : Polynomial ℚ) ^ l * (1 - Polynomial.X : Polynomial ℚ) := by
      rw [pow_succ]
    have hCl1 : Polynomial.C ((l + 1 : ℕ) : ℚ) = Polynomial.C (l : ℚ) + 1 := by push_cast; simp
    rw [hpow, Nat.add_sub_cancel, hCl1]
    rw [hCl1] at hode
    linear_combination -(1 - Polynomial.X) ^ l * hode
  have hG1 : (-G_ant).eval 1 = 0 := by simp [G_ant]
  have hG_int : Polynomial.C ((s * (s + 1) : ℕ) : ℚ) * polyIntu1 ((1 - Polynomial.X) ^ l * D0) = G_ant := by
    have h1 := polyIntu1_derivative (-G_ant)
    rw [hG', hG1, map_zero, zero_sub, neg_neg] at h1
    have hsmul : ∀ (c : ℚ) (P : Polynomial ℚ),
        polyIntu1 (Polynomial.C c * P) = Polynomial.C c * polyIntu1 P := by
      intro c P; unfold polyIntu1; rw [polyInt01_C_mul, ← Polynomial.smul_eq_C_mul,
        polyInt0u_smul, Polynomial.smul_eq_C_mul, map_mul]; ring
    rw [hsmul] at h1
    exact h1
  -- Combine F_ant and G_ant!
  have hs0 : ((s * (s + 1) : ℕ) : ℚ) ≠ 0 := by positivity
  have hC0 : Polynomial.C ((s * (s + 1) : ℕ) : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hs0
  apply mul_left_cancel₀ hC0
  have hLHS : Polynomial.C ((s * (s + 1) : ℕ) : ℚ) * greenInt l D0 =
      (1 - Polynomial.X) ^ l * F_ant + Polynomial.X ^ l * G_ant := by
    unfold greenInt
    rw [mul_add, mul_left_comm _ ((1 - Polynomial.X) ^ l), mul_left_comm _ (Polynomial.X ^ l),
      hF_int, hG_int]
  have hRHS : Polynomial.C ((s * (s + 1) : ℕ) : ℚ) *
      (Polynomial.C ((l : ℚ) / ((s * (s + 1) : ℕ) : ℚ)) * (weightA ^ l * D0)) =
      Polynomial.C (l : ℚ) * (weightA ^ l * D0) := by
    rw [← mul_assoc, ← map_mul]; congr 1; congr 1; field_simp
  rw [hLHS, hRHS]
  dsimp only [F_ant, G_ant, weightA]
  rw [mul_pow, pow_succ Polynomial.X l, pow_succ (1 - Polynomial.X) l]
  ring

/-! ### Bonnet's 3-Term Recurrence and Adams' Triple-Legendre Positivity -/

lemma central_binom_succ (m : ℕ) :
    (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have h1 := Nat.add_one_mul_choose_eq (2 * m + 1) m
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega)]; congr 1; omega
  have h3 := Nat.add_one_mul_choose_eq (2 * m) m
  rw [hsym] at h3
  have h2m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
  have h4 : (m + 1) * ((2 * (m + 1)).choose (m + 1) * (m + 1)) =
      (m + 1) * (2 * (2 * m + 1) * (2 * m).choose m) := by
    rw [h2m, ← h1]
    calc (m + 1) * ((2 * m + 1 + 1) * (2 * m + 1).choose m)
        = (2 * m + 1 + 1) * ((2 * m + 1).choose m * (m + 1)) := by ring
      _ = (2 * m + 1 + 1) * ((2 * m + 1) * (2 * m).choose m) := by rw [← h3]
      _ = (m + 1) * (2 * (2 * m + 1) * (2 * m).choose m) := by ring
  have h5 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h4
  linarith

/-- Bonnet's 3-term recurrence for shifted Legendre polynomials (`n ≥ 1`):
`(n + 1) L_{n+1} = (2n + 1)(2X - 1) L_n - n L_{n-1}`. -/
theorem shiftLeg_bonnet (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.C ((n + 1 : ℕ) : ℚ) * shiftLeg (n + 1) =
      Polynomial.C ((2 * n + 1 : ℕ) : ℚ) * ((2 * Polynomial.X - 1) * shiftLeg n) -
      Polynomial.C (n : ℚ) * shiftLeg (n - 1) := by
  let Q := Polynomial.C ((2 * n + 1 : ℕ) : ℚ) * ((2 * Polynomial.X - 1) * shiftLeg n) -
    Polynomial.C ((n + 1 : ℕ) : ℚ) * shiftLeg (n + 1) -
    Polynomial.C (n : ℚ) * shiftLeg (n - 1)
  have hQdeg : Q.natDegree ≤ n + 1 := by
    have h1 : ((2 * Polynomial.X - 1) * shiftLeg n).natDegree ≤ n + 1 := by
      have hlin : (2 * Polynomial.X - 1 : Polynomial ℚ).natDegree ≤ 1 := by
        calc (2 * Polynomial.X - 1 : Polynomial ℚ).natDegree
            ≤ max (2 * Polynomial.X : Polynomial ℚ).natDegree (1 : Polynomial ℚ).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ 1 := by simp
      calc ((2 * Polynomial.X - 1) * shiftLeg n).natDegree
          ≤ (2 * Polynomial.X - 1 : Polynomial ℚ).natDegree + (shiftLeg n).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + n := Nat.add_le_add hlin (by rw [shiftLeg_natDegree])
        _ = n + 1 := by omega
    have hA : (Polynomial.C ((2 * n + 1 : ℕ) : ℚ) * ((2 * Polynomial.X - 1) * shiftLeg n)).natDegree ≤ n + 1 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) h1
    have hB : (Polynomial.C ((n + 1 : ℕ) : ℚ) * shiftLeg (n + 1)).natDegree ≤ n + 1 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [shiftLeg_natDegree])
    have hC : (Polynomial.C (n : ℚ) * shiftLeg (n - 1)).natDegree ≤ n + 1 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [shiftLeg_natDegree]; omega)
    exact le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hA hB)) hC)
  -- Show Q is orthogonal to EVERY shiftLeg k for k ≤ n + 1!
  have horth : ∀ k ≤ n + 1, polyInt01 (Q * shiftLeg k) = 0 := by
    intro k hk
    have hQmul : Q * shiftLeg k =
        Polynomial.C ((2 * n + 1 : ℕ) : ℚ) * (shiftLeg n * ((2 * Polynomial.X - 1) * shiftLeg k)) -
        Polynomial.C ((n + 1 : ℕ) : ℚ) * (shiftLeg (n + 1) * shiftLeg k) -
        Polynomial.C (n : ℚ) * (shiftLeg (n - 1) * shiftLeg k) := by
      dsimp only [Q]; ring
    rw [hQmul, polyInt01_sub, polyInt01_sub, polyInt01_C_mul, polyInt01_C_mul, polyInt01_C_mul]
    by_cases hk1 : k + 1 < n
    · have hdeg : ((2 * Polynomial.X - 1) * shiftLeg k).natDegree < n := by
        have hlin : (2 * Polynomial.X - 1 : Polynomial ℚ).natDegree ≤ 1 := by
          calc (2 * Polynomial.X - 1 : Polynomial ℚ).natDegree
              ≤ max (2 * Polynomial.X : Polynomial ℚ).natDegree (1 : Polynomial ℚ).natDegree :=
                Polynomial.natDegree_sub_le _ _
            _ ≤ 1 := by simp
        calc ((2 * Polynomial.X - 1) * shiftLeg k).natDegree
            ≤ (2 * Polynomial.X - 1 : Polynomial ℚ).natDegree + (shiftLeg k).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 1 + k := Nat.add_le_add hlin (by rw [shiftLeg_natDegree])
          _ < n := by omega
      rw [polyInt01_shiftLeg_mul_of_natDegree_lt n _ hdeg,
        polyInt01_shiftLeg_orth (n + 1) k, ite_eq_right (by omega),
        polyInt01_shiftLeg_orth (n - 1) k, ite_eq_right (by omega)]
      ring
    · -- Only 3 cases remain: k = n - 1, k = n, k = n + 1!
      have hcases : k = n - 1 ∨ k = n ∨ k = n + 1 := by omega
      rcases hcases with hk_eq | hk_eq | hk_eq
      · rw [hk_eq]
        rw [polyInt01_shiftLeg_orth (n + 1) (n - 1), ite_eq_right (by omega),
          polyInt01_shiftLeg_orth (n - 1) (n - 1), ite_eq_left rfl]
        have hlead : polyInt01 (shiftLeg n * ((2 * Polynomial.X - 1) * shiftLeg (n - 1))) =
            ((n : ℚ) / ((2 * (n : ℚ) - 1) * (2 * (n : ℚ) + 1))) := by
          set c0 : ℚ := 2 * ((2 * (n - 1)).choose (n - 1) : ℚ) / ((2 * n).choose n : ℚ)
          have hrem_deg : ((2 * Polynomial.X - 1) * shiftLeg (n - 1) - Polynomial.C c0 * shiftLeg n).natDegree < n := by
            have hle : ((2 * Polynomial.X - 1) * shiftLeg (n - 1) - Polynomial.C c0 * shiftLeg n).natDegree ≤ n := by
              have hlin : (2 * Polynomial.X - 1 : Polynomial ℚ).natDegree ≤ 1 := by
                calc (2 * Polynomial.X - 1 : Polynomial ℚ).natDegree
                    ≤ max (2 * Polynomial.X : Polynomial ℚ).natDegree (1 : Polynomial ℚ).natDegree :=
                      Polynomial.natDegree_sub_le _ _
                  _ ≤ 1 := by simp
              refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
              · calc ((2 * Polynomial.X - 1) * shiftLeg (n - 1)).natDegree
                    ≤ (2 * Polynomial.X - 1 : Polynomial ℚ).natDegree + (shiftLeg (n - 1)).natDegree :=
                      Polynomial.natDegree_mul_le
                  _ ≤ 1 + (n - 1) := Nat.add_le_add hlin (by rw [shiftLeg_natDegree])
                  _ = n := by omega
              · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [shiftLeg_natDegree])
            refine lt_of_le_of_ne hle fun heq => ?_
            have hcoeff0 : ((2 * Polynomial.X - 1) * shiftLeg (n - 1) - Polynomial.C c0 * shiftLeg n).coeff n = 0 := by
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_mul, one_mul,
                Polynomial.coeff_sub,
                show (2 * Polynomial.X : Polynomial ℚ) = Polynomial.C 2 * Polynomial.X by rw [map_ofNat],
                mul_assoc, Polynomial.coeff_C_mul]
              have hX : (Polynomial.X * shiftLeg (n - 1)).coeff n = (shiftLeg (n - 1)).coeff (n - 1) := by
                cases n with
                | zero => omega
                | succ m => simp [Polynomial.coeff_X_mul]
              have h0 : (shiftLeg (n - 1)).coeff n = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [shiftLeg_natDegree]; omega)
              have hlc1 := shiftLeg_coeff_self (n - 1)
              have hlc2 := shiftLeg_coeff_self n
              have hne : ((2 * n).choose n : ℚ) ≠ 0 := by
                exact_mod_cast (Nat.choose_pos (show n ≤ 2 * n by omega)).ne'
              rw [hX, h0, hlc1, hlc2, sub_zero]
              dsimp only [c0]; field_simp; ring
            have hne : ((2 * Polynomial.X - 1) * shiftLeg (n - 1) - Polynomial.C c0 * shiftLeg n).leadingCoeff ≠ 0 :=
              Polynomial.leadingCoeff_ne_zero.mpr (by intro h; rw [h] at heq; simp at heq; omega)
            rw [Polynomial.leadingCoeff, heq] at hne
            exact hne hcoeff0
          have h0 := polyInt01_shiftLeg_mul_of_natDegree_lt n _ hrem_deg
          rw [mul_sub, polyInt01_sub, mul_left_comm (shiftLeg n) (Polynomial.C c0),
            polyInt01_C_mul, polyInt01_shiftLeg_mul_self] at h0
          have heq_int : polyInt01 (shiftLeg n * ((2 * Polynomial.X - 1) * shiftLeg (n - 1))) =
              c0 * (1 / (2 * (n : ℚ) + 1)) := by linarith
          rw [heq_int]
          have hratio : n * (2 * n).choose n = 2 * (2 * n - 1) * (2 * (n - 1)).choose (n - 1) := by
            cases n with
            | zero => omega
            | succ m =>
              simp only [Nat.succ_sub_one, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
              exact central_binom_succ m
          have hratioQ : (n : ℚ) * ((2 * n).choose n : ℚ) =
              2 * (2 * (n : ℚ) - 1) * ((2 * (n - 1)).choose (n - 1) : ℚ) := by
            have hsub : ((2 * n - 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
            have hcast : ((n * (2 * n).choose n : ℕ) : ℚ) =
                ((2 * (2 * n - 1) * (2 * (n - 1)).choose (n - 1) : ℕ) : ℚ) := by exact_mod_cast hratio
            push_cast [hsub] at hcast; exact hcast
          have hne1 : ((2 * n).choose n : ℚ) ≠ 0 := by
            exact_mod_cast (Nat.choose_pos (show n ≤ 2 * n by omega)).ne'
          have hne2 : 2 * (n : ℚ) - 1 ≠ 0 := by
            have : (1 : ℚ) ≤ n := by exact_mod_cast hn
            linarith
          have hne3 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
          dsimp only [c0]
          field_simp
          linarith
        rw [hlead]
        have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub hn]; simp
        have hsub2 : 2 * ((n : ℚ) - 1) + 1 = 2 * (n : ℚ) - 1 := by ring
        rw [hsub, hsub2]
        have hne1 : 2 * (n : ℚ) - 1 ≠ 0 := by
          have : (1 : ℚ) ≤ n := by exact_mod_cast hn
          linarith
        have hne2 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
        push_cast; field_simp; ring
      · rw [hk_eq]
        rw [polyInt01_shiftLeg_orth (n + 1) n, ite_eq_right (by omega),
          polyInt01_shiftLeg_orth (n - 1) n, ite_eq_right (by omega)]
        have hsym0 : polyInt01 (shiftLeg n * ((2 * Polynomial.X - 1) * shiftLeg n)) = 0 := by
          have h := polyInt01_comp_one_sub (shiftLeg n * ((2 * Polynomial.X - 1) * shiftLeg n))
          rw [Polynomial.mul_comp, Polynomial.mul_comp, shiftLeg_symm] at h
          have hlin : (2 * Polynomial.X - 1 : Polynomial ℚ).comp (1 - Polynomial.X) =
              -(2 * Polynomial.X - 1) := by
            simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.ofNat_comp,
              Polynomial.X_comp, Polynomial.one_comp]; ring
          rw [hlin] at h
          have hrew : Polynomial.C ((-1 : ℚ) ^ n) * shiftLeg n *
              (-(2 * Polynomial.X - 1) * (Polynomial.C ((-1 : ℚ) ^ n) * shiftLeg n)) =
              Polynomial.C (-((-1 : ℚ) ^ n * (-1 : ℚ) ^ n)) *
                (shiftLeg n * ((2 * Polynomial.X - 1) * shiftLeg n)) := by
            simp only [map_neg, map_mul]; ring
          rw [hrew, polyInt01_C_mul] at h
          have h1 : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by rw [← mul_pow]; norm_num
          rw [h1] at h; linarith
        rw [hsym0]; ring
      · rw [hk_eq]
        rw [polyInt01_shiftLeg_orth (n + 1) (n + 1), ite_eq_left rfl,
          polyInt01_shiftLeg_orth (n - 1) (n + 1), ite_eq_right (by omega)]
        have hlead : polyInt01 (shiftLeg n * ((2 * Polynomial.X - 1) * shiftLeg (n + 1))) =
            (((n + 1 : ℕ) : ℚ) / ((2 * (n : ℚ) + 1) * (2 * (n : ℚ) + 3))) := by
          rw [mul_left_comm, mul_comm (shiftLeg n)]
          set c0 : ℚ := 2 * ((2 * n).choose n : ℚ) / ((2 * (n + 1)).choose (n + 1) : ℚ)
          have hrem_deg : ((2 * Polynomial.X - 1) * shiftLeg n - Polynomial.C c0 * shiftLeg (n + 1)).natDegree < n + 1 := by
            have hle : ((2 * Polynomial.X - 1) * shiftLeg n - Polynomial.C c0 * shiftLeg (n + 1)).natDegree ≤ n + 1 := by
              have hlin : (2 * Polynomial.X - 1 : Polynomial ℚ).natDegree ≤ 1 := by
                calc (2 * Polynomial.X - 1 : Polynomial ℚ).natDegree
                    ≤ max (2 * Polynomial.X : Polynomial ℚ).natDegree (1 : Polynomial ℚ).natDegree :=
                      Polynomial.natDegree_sub_le _ _
                  _ ≤ 1 := by simp
              refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
              · calc ((2 * Polynomial.X - 1) * shiftLeg n).natDegree
                    ≤ (2 * Polynomial.X - 1 : Polynomial ℚ).natDegree + (shiftLeg n).natDegree :=
                      Polynomial.natDegree_mul_le
                  _ ≤ 1 + n := Nat.add_le_add hlin (by rw [shiftLeg_natDegree])
                  _ = n + 1 := by omega
              · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [shiftLeg_natDegree])
            refine lt_of_le_of_ne hle fun heq => ?_
            have hcoeff0 : ((2 * Polynomial.X - 1) * shiftLeg n - Polynomial.C c0 * shiftLeg (n + 1)).coeff (n + 1) = 0 := by
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_mul, one_mul,
                Polynomial.coeff_sub,
                show (2 * Polynomial.X : Polynomial ℚ) = Polynomial.C 2 * Polynomial.X by rw [map_ofNat],
                mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
              have h0 : (shiftLeg n).coeff (n + 1) = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [shiftLeg_natDegree]; omega)
              have hlc1 := shiftLeg_coeff_self n
              have hlc2 := shiftLeg_coeff_self (n + 1)
              have hne : ((2 * (n + 1)).choose (n + 1) : ℚ) ≠ 0 := by
                exact_mod_cast (Nat.choose_pos (show n + 1 ≤ 2 * (n + 1) by omega)).ne'
              rw [h0, hlc1, hlc2, sub_zero]
              dsimp only [c0]; field_simp; ring
            have hne : ((2 * Polynomial.X - 1) * shiftLeg n - Polynomial.C c0 * shiftLeg (n + 1)).leadingCoeff ≠ 0 :=
              Polynomial.leadingCoeff_ne_zero.mpr (by intro h; rw [h] at heq; simp at heq)
            rw [Polynomial.leadingCoeff, heq] at hne
            exact hne hcoeff0
          have h0 := polyInt01_shiftLeg_mul_of_natDegree_lt (n + 1) _ hrem_deg
          rw [mul_sub, polyInt01_sub, mul_left_comm (shiftLeg (n + 1)) (Polynomial.C c0),
            polyInt01_C_mul, polyInt01_shiftLeg_mul_self] at h0
          have heq_int : polyInt01 (shiftLeg (n + 1) * ((2 * Polynomial.X - 1) * shiftLeg n)) =
              c0 * (1 / (2 * ((n + 1 : ℕ) : ℚ) + 1)) := by linarith
          rw [show (2 * Polynomial.X - 1) * (shiftLeg (n + 1) * shiftLeg n) =
              shiftLeg (n + 1) * ((2 * Polynomial.X - 1) * shiftLeg n) by ring, heq_int]
          have hratio := central_binom_succ n
          have hratioQ : ((n + 1 : ℕ) : ℚ) * ((2 * (n + 1)).choose (n + 1) : ℚ) =
              2 * (2 * (n : ℚ) + 1) * ((2 * n).choose n : ℚ) := by exact_mod_cast hratio
          have hne1 : ((2 * (n + 1)).choose (n + 1) : ℚ) ≠ 0 := by
            exact_mod_cast (Nat.choose_pos (show n + 1 ≤ 2 * (n + 1) by omega)).ne'
          have hne2 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
          have hne3 : 2 * (n : ℚ) + 3 ≠ 0 := by positivity
          dsimp only [c0]
          push_cast at hratioQ ⊢
          have h23 : 2 * ((n : ℚ) + 1) + 1 = 2 * (n : ℚ) + 3 := by ring
          rw [h23]
          field_simp
          linear_combination -hratioQ
        rw [hlead]
        have hne1 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
        have hne2 : 2 * (n : ℚ) + 3 ≠ 0 := by positivity
        push_cast; field_simp; ring
  -- Since Q has degree ≤ n + 1 and is orthogonal to all shiftLeg k (k ≤ n + 1), Q = 0!
  rcases exists_shiftLeg_expansion (n + 1) Q hQdeg with ⟨c, hc⟩
  have hQ0 : Q = 0 := by
    rw [hc]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hdot := horth k.val (Nat.lt_succ_iff.mp k.isLt)
    rw [hc, Finset.sum_mul, polyInt01_sum] at hdot
    rw [Finset.sum_eq_single k] at hdot
    · rw [mul_assoc, polyInt01_C_mul, polyInt01_shiftLeg_mul_self] at hdot
      have hpos : (1 / (2 * (k.val : ℚ) + 1)) ≠ 0 := by positivity
      rw [(mul_eq_zero.mp hdot).resolve_right hpos, map_zero, zero_mul]
    · intro j _ hjk
      rw [mul_assoc, polyInt01_C_mul, polyInt01_shiftLeg_orth,
        ite_eq_right (fun h => hjk (Fin.ext h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  dsimp only [Q] at hQ0
  linear_combination -hQ0

/-- Central binomial ratio `A_adams m = C(2m, m) / 4^m`. -/
def adamsA (m : ℕ) : ℚ := ((2 * m).choose m : ℚ) / (4 : ℚ) ^ m

lemma adamsA_pos (m : ℕ) : 0 < adamsA m := by
  unfold adamsA
  have h1 : (0 : ℚ) < ((2 * m).choose m : ℚ) := by
    exact_mod_cast Nat.choose_pos (show m ≤ 2 * m by omega)
  have h2 : (0 : ℚ) < (4 : ℚ) ^ m := by positivity
  exact div_pos h1 h2

lemma adamsA_succ (m : ℕ) : adamsA (m + 1) = (2 * (m : ℚ) + 1) / (2 * (m : ℚ) + 2) * adamsA m := by
  unfold adamsA
  have hratio := central_binom_succ m
  have hratioQ : ((m : ℚ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℚ) =
      2 * (2 * (m : ℚ) + 1) * ((2 * m).choose m : ℚ) := by exact_mod_cast hratio
  rw [pow_succ]
  have h1 : (4 : ℚ) ^ m ≠ 0 := by positivity
  have h2 : 2 * (m : ℚ) + 2 ≠ 0 := by positivity
  field_simp
  linarith

/-- Adams' closed form for `∫_0^1 L_a L_b L_c` (0 outside the even-sum triangle-inequality domain). -/
def adamsTriple (a b c : ℕ) : ℚ :=
  if (a + b + c) % 2 = 0 ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b then
    let g := (a + b + c) / 2
    adamsA (g - a) * adamsA (g - b) * adamsA (g - c) / ((2 * (g : ℚ) + 1) * adamsA g)
  else 0

/-- Rational Bonnet recurrence satisfied by `adamsTriple`. -/
lemma adamsTriple_rec (a b m : ℕ) :
    ((2 * (m + 1) + 1 : ℕ) : ℚ) *
        ((((a + 1 : ℕ) : ℚ) / (2 * (a : ℚ) + 1)) * adamsTriple (a + 1) b (m + 1) +
          if a = 0 then 0 else ((a : ℚ) / (2 * (a : ℚ) + 1)) * adamsTriple (a - 1) b (m + 1)) -
      ((m + 1 : ℕ) : ℚ) * adamsTriple a b m =
    ((m + 2 : ℕ) : ℚ) * adamsTriple a b (m + 2) := by
  by_cases hpar : (a + b + (m + 2)) % 2 ≠ 0
  · have h0 : adamsTriple a b (m + 2) = 0 := by unfold adamsTriple; rw [ite_eq_right (by omega)]
    have h1 : adamsTriple (a + 1) b (m + 1) = 0 := by unfold adamsTriple; rw [ite_eq_right (by omega)]
    have h2 : adamsTriple a b m = 0 := by unfold adamsTriple; rw [ite_eq_right (by omega)]
    have h3 : (if a = 0 then (0 : ℚ) else ((a : ℚ) / (2 * (a : ℚ) + 1)) * adamsTriple (a - 1) b (m + 1)) = 0 := by
      split_ifs with ha0
      · rfl
      · have : adamsTriple (a - 1) b (m + 1) = 0 := by unfold adamsTriple; rw [ite_eq_right (by omega)]
        rw [this, mul_zero]
    rw [h0, h1, h2, h3]; ring
  · push Not at hpar
    set g := (a + b + (m + 2)) / 2
    have hg2 : 2 * g = a + b + (m + 2) := by omega
    by_cases htri : a ≤ b + (m + 2) ∧ b ≤ a + (m + 2) ∧ m + 2 ≤ a + b
    · have hx : a ≤ g := by omega
      have hy : b ≤ g := by omega
      have hz : m + 2 ≤ g := by omega
      set x := g - a
      set y := g - b
      set z := g - (m + 2)
      have hxyz : x + y + z = g := by omega
      have ha_eq : a = y + z := by omega
      have hm_eq : m + 2 = x + y := by omega
      have hA_g : adamsA g ≠ 0 := (adamsA_pos g).ne'
      have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
      have hT0 : adamsTriple a b (m + 2) =
          adamsA x * adamsA y * adamsA z / ((2 * (g : ℚ) + 1) * adamsA g) := by
        unfold adamsTriple; rw [ite_eq_left ⟨hpar, htri⟩]
      have hT1 : adamsTriple (a + 1) b (m + 1) =
          (2 * (x : ℚ)) / (2 * (x : ℚ) - 1) * ((2 * (z : ℚ) + 1) / (2 * (z : ℚ) + 2)) *
            (adamsA x * adamsA y * adamsA z / ((2 * (g : ℚ) + 1) * adamsA g)) := by
        by_cases hx0 : x = 0
        · have hnot : ¬ ((a + 1 + b + (m + 1)) % 2 = 0 ∧ a + 1 ≤ b + (m + 1) ∧
              b ≤ a + 1 + (m + 1) ∧ m + 1 ≤ a + 1 + b) := by omega
          unfold adamsTriple; rw [ite_eq_right hnot]; simp [hx0]
        · have hok : (a + 1 + b + (m + 1)) % 2 = 0 ∧ a + 1 ≤ b + (m + 1) ∧
              b ≤ a + 1 + (m + 1) ∧ m + 1 ≤ a + 1 + b := by omega
          unfold adamsTriple; rw [ite_eq_left hok]; dsimp only
          have hg1 : (a + 1 + b + (m + 1)) / 2 = g := by omega
          have hs1 : g - (a + 1) = x - 1 := by omega
          have hs2 : g - b = y := by omega
          have hs3 : g - (m + 1) = z + 1 := by omega
          rw [hg1, hs1, hs2, hs3, adamsA_succ z]
          have hx1 : x = (x - 1) + 1 := by omega
          have hAx := adamsA_succ (x - 1); rw [← hx1] at hAx
          have hsub : ((x - 1 : ℕ) : ℚ) = (x : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
          have hAx' : adamsA x = (2 * (x : ℚ) - 1) / (2 * (x : ℚ)) * adamsA (x - 1) := by
            rw [hAx, hsub]; congr 1; ring
          have hx0' : (x : ℚ) ≠ 0 := by exact_mod_cast hx0
          have hne1 : 2 * (x : ℚ) - 1 ≠ 0 := by
            have : (1 : ℚ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
            linarith
          have hne3 : 2 * (z : ℚ) + 2 ≠ 0 := by positivity
          have hne4 : 2 * (g : ℚ) + 1 ≠ 0 := by positivity
          rw [hAx']; field_simp
      have hT2 : (if a = 0 then (0 : ℚ) else ((a : ℚ) / (2 * (a : ℚ) + 1)) * adamsTriple (a - 1) b (m + 1)) =
          ((a : ℚ) / (2 * (a : ℚ) + 1)) *
            ((2 * (y : ℚ)) / (2 * (y : ℚ) - 1) * ((2 * (g : ℚ) + 1) / (2 * (g : ℚ))) *
              (adamsA x * adamsA y * adamsA z / ((2 * (g : ℚ) + 1) * adamsA g))) := by
        by_cases ha0 : a = 0
        · rw [ite_eq_left ha0]; simp [ha0]
        · rw [ite_eq_right ha0]
          by_cases hy0 : y = 0
          · have hnot : ¬ ((a - 1 + b + (m + 1)) % 2 = 0 ∧ a - 1 ≤ b + (m + 1) ∧
                b ≤ a - 1 + (m + 1) ∧ m + 1 ≤ a - 1 + b) := by omega
            unfold adamsTriple; rw [ite_eq_right hnot]; simp [hy0]
          · have hok : (a - 1 + b + (m + 1)) % 2 = 0 ∧ a - 1 ≤ b + (m + 1) ∧
                b ≤ a - 1 + (m + 1) ∧ m + 1 ≤ a - 1 + b := by omega
            unfold adamsTriple; rw [ite_eq_left hok]; dsimp only
            have hg1 : (a - 1 + b + (m + 1)) / 2 = g - 1 := by omega
            have hs1 : g - 1 - (a - 1) = x := by omega
            have hs2 : g - 1 - b = y - 1 := by omega
            have hs3 : g - 1 - (m + 1) = z := by omega
            rw [hg1, hs1, hs2, hs3]
            have hy1 : y = (y - 1) + 1 := by omega
            have hg1' : g = (g - 1) + 1 := by omega
            have hAy := adamsA_succ (y - 1); rw [← hy1] at hAy
            have hAg := adamsA_succ (g - 1); rw [← hg1'] at hAg
            have hsuby : ((y - 1 : ℕ) : ℚ) = (y : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
            have hsubg : ((g - 1 : ℕ) : ℚ) = (g : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
            have hAy' : adamsA y = (2 * (y : ℚ) - 1) / (2 * (y : ℚ)) * adamsA (y - 1) := by
              rw [hAy, hsuby]; congr 1; ring
            have hAg' : adamsA g = (2 * (g : ℚ) - 1) / (2 * (g : ℚ)) * adamsA (g - 1) := by
              rw [hAg, hsubg]; congr 1; ring
            have hsubg2 : 2 * ((g : ℚ) - 1) + 1 = 2 * (g : ℚ) - 1 := by ring
            rw [hsubg, hsubg2]
            have hAgm1 : adamsA (g - 1) ≠ 0 := (adamsA_pos (g - 1)).ne'
            have hy0' : (y : ℚ) ≠ 0 := by exact_mod_cast hy0
            have hne1 : 2 * (y : ℚ) - 1 ≠ 0 := by
              have : (1 : ℚ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
              linarith
            have hne2 : 2 * (g : ℚ) - 1 ≠ 0 := by
              have : (2 : ℚ) ≤ g := by exact_mod_cast (by omega : 2 ≤ g)
              linarith
            have hne3 : 2 * (g : ℚ) + 1 ≠ 0 := by positivity
            have hne5 : 2 * (a : ℚ) + 1 ≠ 0 := by positivity
            rw [hAy', hAg']; field_simp
      have hT3 : adamsTriple a b m =
          ((2 * (x : ℚ)) / (2 * (x : ℚ) - 1)) * ((2 * (y : ℚ)) / (2 * (y : ℚ) - 1)) *
            ((2 * (z : ℚ) + 1) / (2 * (z : ℚ) + 2)) *
            ((2 * (g : ℚ) + 1) / (2 * (g : ℚ))) *
            (adamsA x * adamsA y * adamsA z / ((2 * (g : ℚ) + 1) * adamsA g)) := by
        by_cases hxy0 : x = 0 ∨ y = 0
        · have hnot : ¬ ((a + b + m) % 2 = 0 ∧ a ≤ b + m ∧ b ≤ a + m ∧ m ≤ a + b) := by omega
          unfold adamsTriple; rw [ite_eq_right hnot]
          rcases hxy0 with hx0 | hy0
          · simp [hx0]
          · simp [hy0]
        · push Not at hxy0
          have hok : (a + b + m) % 2 = 0 ∧ a ≤ b + m ∧ b ≤ a + m ∧ m ≤ a + b := by omega
          unfold adamsTriple; rw [ite_eq_left hok]; dsimp only
          have hg1 : (a + b + m) / 2 = g - 1 := by omega
          have hs1 : g - 1 - a = x - 1 := by omega
          have hs2 : g - 1 - b = y - 1 := by omega
          have hs3 : g - 1 - m = z + 1 := by omega
          rw [hg1, hs1, hs2, hs3, adamsA_succ z]
          have hx1 : x = (x - 1) + 1 := by omega
          have hy1 : y = (y - 1) + 1 := by omega
          have hg1' : g = (g - 1) + 1 := by omega
          have hAx := adamsA_succ (x - 1); rw [← hx1] at hAx
          have hAy := adamsA_succ (y - 1); rw [← hy1] at hAy
          have hAg := adamsA_succ (g - 1); rw [← hg1'] at hAg
          have hsubx : ((x - 1 : ℕ) : ℚ) = (x : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
          have hsuby : ((y - 1 : ℕ) : ℚ) = (y : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
          have hsubg : ((g - 1 : ℕ) : ℚ) = (g : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
          have hAx' : adamsA x = (2 * (x : ℚ) - 1) / (2 * (x : ℚ)) * adamsA (x - 1) := by
            rw [hAx, hsubx]; congr 1; ring
          have hAy' : adamsA y = (2 * (y : ℚ) - 1) / (2 * (y : ℚ)) * adamsA (y - 1) := by
            rw [hAy, hsuby]; congr 1; ring
          have hAg' : adamsA g = (2 * (g : ℚ) - 1) / (2 * (g : ℚ)) * adamsA (g - 1) := by
            rw [hAg, hsubg]; congr 1; ring
          have hsubg2 : 2 * ((g : ℚ) - 1) + 1 = 2 * (g : ℚ) - 1 := by ring
          rw [hsubg, hsubg2]
          have hAgm1 : adamsA (g - 1) ≠ 0 := (adamsA_pos (g - 1)).ne'
          have hx0' : (x : ℚ) ≠ 0 := by exact_mod_cast hxy0.1
          have hy0' : (y : ℚ) ≠ 0 := by exact_mod_cast hxy0.2
          have hne1 : 2 * (x : ℚ) - 1 ≠ 0 := by
            have : (1 : ℚ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
            linarith
          have hne2 : 2 * (y : ℚ) - 1 ≠ 0 := by
            have : (1 : ℚ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
            linarith
          have hne3 : 2 * (g : ℚ) - 1 ≠ 0 := by
            have : (2 : ℚ) ≤ g := by exact_mod_cast (by omega : 2 ≤ g)
            linarith
          have hne4 : 2 * (g : ℚ) + 1 ≠ 0 := by positivity
          have hne5 : 2 * (z : ℚ) + 2 ≠ 0 := by positivity
          rw [hAx', hAy', hAg']; field_simp
      rw [hT0, hT1, hT2, hT3]
      generalize adamsA x * adamsA y * adamsA z / ((2 * (g : ℚ) + 1) * adamsA g) = B
      have haQ : (a : ℚ) = (y : ℚ) + (z : ℚ) := by exact_mod_cast ha_eq
      have hmQ : (m : ℚ) + 2 = (x : ℚ) + (y : ℚ) := by exact_mod_cast hm_eq
      have hgQ : (g : ℚ) = (x : ℚ) + (y : ℚ) + (z : ℚ) := by exact_mod_cast hxyz.symm
      have hne_x : 2 * (x : ℚ) - 1 ≠ 0 := by
        intro h0; have : 2 * (x : ℤ) = 1 := by exact_mod_cast (by linarith : 2 * (x : ℚ) = 1)
        omega
      have hne_y : 2 * (y : ℚ) - 1 ≠ 0 := by
        intro h0; have : 2 * (y : ℤ) = 1 := by exact_mod_cast (by linarith : 2 * (y : ℚ) = 1)
        omega
      have hne_a : 2 * (a : ℚ) + 1 ≠ 0 := by positivity
      have hne_z : 2 * (z : ℚ) + 2 ≠ 0 := by positivity
      have hm1 : (m : ℚ) = (x : ℚ) + (y : ℚ) - 2 := by linarith
      push_cast
      field_simp
      rw [haQ, hgQ, hm1]
      ring
    · have h0 : adamsTriple a b (m + 2) = 0 := by unfold adamsTriple; rw [ite_eq_right (fun h => htri h.2)]
      rw [h0, mul_zero]
      by_cases hbound : m = a + b
      · subst hbound
        have hT2 : (if a = 0 then (0 : ℚ) else ((a : ℚ) / (2 * (a : ℚ) + 1)) * adamsTriple (a - 1) b (a + b + 1)) = 0 := by
          split_ifs with ha0
          · rfl
          · have : adamsTriple (a - 1) b (a + b + 1) = 0 := by unfold adamsTriple; rw [ite_eq_right (by omega)]
            rw [this, mul_zero]
        have hT1 : adamsTriple (a + 1) b (a + b + 1) =
            adamsA b * adamsA (a + 1) / ((2 * ((a + b + 1 : ℕ) : ℚ) + 1) * adamsA (a + b + 1)) := by
          unfold adamsTriple
          have hok : (a + 1 + b + (a + b + 1)) % 2 = 0 ∧ a + 1 ≤ b + (a + b + 1) ∧
              b ≤ a + 1 + (a + b + 1) ∧ a + b + 1 ≤ a + 1 + b := by omega
          rw [ite_eq_left hok]; dsimp only
          have hg1 : (a + 1 + b + (a + b + 1)) / 2 = a + b + 1 := by omega
          have hs1 : a + b + 1 - (a + 1) = b := by omega
          have hs2 : a + b + 1 - b = a + 1 := by omega
          have hs3 : a + b + 1 - (a + b + 1) = 0 := by omega
          have hA0 : adamsA 0 = 1 := by simp [adamsA]
          rw [hg1, hs1, hs2, hs3, hA0, mul_one]
        have hT3 : adamsTriple a b (a + b) =
            adamsA b * adamsA a / ((2 * ((a + b : ℕ) : ℚ) + 1) * adamsA (a + b)) := by
          unfold adamsTriple
          have hok : (a + b + (a + b)) % 2 = 0 ∧ a ≤ b + (a + b) ∧
              b ≤ a + (a + b) ∧ a + b ≤ a + b := by omega
          rw [ite_eq_left hok]; dsimp only
          have hg1 : (a + b + (a + b)) / 2 = a + b := by omega
          have hs1 : a + b - a = b := by omega
          have hs2 : a + b - b = a := by omega
          have hs3 : a + b - (a + b) = 0 := by omega
          have hA0 : adamsA 0 = 1 := by simp [adamsA]
          rw [hg1, hs1, hs2, hs3, hA0, mul_one]
        rw [hT2, add_zero, hT1, hT3, adamsA_succ a, adamsA_succ (a + b)]
        have hAab : adamsA (a + b) ≠ 0 := (adamsA_pos (a + b)).ne'
        have hd1 : 2 * (a : ℚ) + 1 ≠ 0 := by positivity
        have hd2 : 2 * (a : ℚ) + 2 ≠ 0 := by positivity
        have hd3 : 2 * ((a + b : ℕ) : ℚ) + 1 ≠ 0 := by positivity
        have hd4 : 2 * ((a + b : ℕ) : ℚ) + 2 ≠ 0 := by positivity
        have hd5 : 2 * ((a + b + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
        push_cast at hd3 hd4 hd5 ⊢
        field_simp
        ring
      · have h1 : adamsTriple (a + 1) b (m + 1) = 0 := by unfold adamsTriple; rw [ite_eq_right (by omega)]
        have h2 : adamsTriple a b m = 0 := by unfold adamsTriple; rw [ite_eq_right (by omega)]
        have h3 : (if a = 0 then (0 : ℚ) else ((a : ℚ) / (2 * (a : ℚ) + 1)) * adamsTriple (a - 1) b (m + 1)) = 0 := by
          split_ifs with ha0
          · rfl
          · have : adamsTriple (a - 1) b (m + 1) = 0 := by unfold adamsTriple; rw [ite_eq_right (by omega)]
            rw [this, mul_zero]
        rw [h1, h2, h3]; ring

/-- **Adams' Triple-Legendre Integral Formula (Wigner `3j` square):**
`∫_0^1 L_a(u) L_b(u) L_c(u) du = adamsTriple a b c`. -/
theorem polyInt01_shiftLeg_triple (c : ℕ) :
    ∀ a b : ℕ, polyInt01 (shiftLeg a * shiftLeg b * shiftLeg c) = adamsTriple a b c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro a b
    match c with
    | 0 =>
      rw [shiftLeg_zero, mul_one, polyInt01_shiftLeg_orth]
      unfold adamsTriple
      by_cases hab : a = b
      · subst hab
        have hcond : (a + a + 0) % 2 = 0 ∧ a ≤ a + 0 ∧ a ≤ a + 0 ∧ 0 ≤ a + a := by omega
        rw [ite_eq_left rfl, ite_eq_left hcond]
        have hg : (a + a + 0) / 2 = a := by omega
        simp only [hg, Nat.sub_self, Nat.sub_zero, adamsA, Nat.choose_zero_right, pow_zero, div_one]
        have hC : ((2 * a).choose a : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (show a ≤ 2 * a by omega)).ne'
        have h4 : (4 : ℚ) ^ a ≠ 0 := by positivity
        have h2a : 2 * (a : ℚ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      · rw [ite_eq_right hab]
        have hnot : ¬ ((a + b + 0) % 2 = 0 ∧ a ≤ b + 0 ∧ b ≤ a + 0 ∧ 0 ≤ a + b) := by omega
        rw [ite_eq_right hnot]
    | 1 =>
      -- (2X - 1) * L_a = ((a + 1)/(2a + 1)) L_{a+1} + (a/(2a + 1)) L_{a-1}
      rw [shiftLeg_one]
      have hbon : (2 * Polynomial.X - 1) * shiftLeg a =
          Polynomial.C (((a + 1 : ℕ) : ℚ) / (2 * (a : ℚ) + 1)) * shiftLeg (a + 1) +
          if a = 0 then 0 else Polynomial.C ((a : ℚ) / (2 * (a : ℚ) + 1)) * shiftLeg (a - 1) := by
        cases a with
        | zero => simp [shiftLeg_zero, shiftLeg_one]
        | succ a' =>
          have h := shiftLeg_bonnet (a' + 1) (by omega)
          simp only [Nat.succ_sub_one] at h
          have hne : (2 * ((a' + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
          have hC : Polynomial.C ((2 * (a' + 1) + 1 : ℕ) : ℚ) ≠ 0 := by
            intro h0; exact hne (by simpa using congrArg (Polynomial.eval 0) h0)
          apply mul_left_cancel₀ hC
          simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
          rw [mul_add (Polynomial.C ((2 * (a' + 1) + 1 : ℕ) : ℚ))]
          have hc1 : Polynomial.C ((2 * (a' + 1) + 1 : ℕ) : ℚ) *
              Polynomial.C (((a' + 1 + 1 : ℕ) : ℚ) / (2 * ((a' + 1 : ℕ) : ℚ) + 1)) =
              Polynomial.C ((a' + 1 + 1 : ℕ) : ℚ) := by
            rw [← map_mul]; congr 1; push_cast; field_simp
          have hc2 : Polynomial.C ((2 * (a' + 1) + 1 : ℕ) : ℚ) *
              Polynomial.C (((a' + 1 : ℕ) : ℚ) / (2 * ((a' + 1 : ℕ) : ℚ) + 1)) =
              Polynomial.C ((a' + 1 : ℕ) : ℚ) := by
            rw [← map_mul]; congr 1; push_cast; field_simp
          rw [← mul_assoc (Polynomial.C ((2 * (a' + 1) + 1 : ℕ) : ℚ)) (Polynomial.C _), hc1,
            ← mul_assoc (Polynomial.C ((2 * (a' + 1) + 1 : ℕ) : ℚ)) (Polynomial.C _), hc2]
          linear_combination -h
      have hrew : shiftLeg a * shiftLeg b * (2 * Polynomial.X - 1) =
          ((2 * Polynomial.X - 1) * shiftLeg a) * shiftLeg b := by ring
      rw [hrew, hbon, add_mul, polyInt01_add, mul_assoc, polyInt01_C_mul, polyInt01_shiftLeg_orth]
      by_cases h1 : b = a + 1
      · subst h1
        rw [ite_eq_left rfl]
        have h2 : polyInt01 ((if a = 0 then 0 else Polynomial.C ((a : ℚ) / (2 * (a : ℚ) + 1)) * shiftLeg (a - 1)) *
            shiftLeg (a + 1)) = 0 := by
          split_ifs with ha0
          · simp [polyInt01_zero]
          · rw [mul_assoc, polyInt01_C_mul, polyInt01_shiftLeg_orth, ite_eq_right (by omega), mul_zero]
        rw [h2, add_zero]
        unfold adamsTriple
        have hcond : (a + (a + 1) + 1) % 2 = 0 ∧ a ≤ a + 1 + 1 ∧ a + 1 ≤ a + 1 ∧ 1 ≤ a + (a + 1) := by omega
        rw [ite_eq_left hcond]
        have hg : (a + (a + 1) + 1) / 2 = a + 1 := by omega
        have hsub1 : a + 1 - a = 1 := by omega
        have hsub2 : a + 1 - (a + 1) = 0 := by omega
        have hsub3 : a + 1 - 1 = a := by omega
        simp only [hg, hsub1, hsub2, hsub3, adamsA_succ a]
        have hA0 : adamsA 0 = 1 := by simp [adamsA]
        have hA1 : adamsA 1 = 1 / 2 := by norm_num [adamsA, Nat.choose]
        rw [hA0, hA1]
        have ha_pos : adamsA a ≠ 0 := (adamsA_pos a).ne'
        have hd1 : 2 * (a : ℚ) + 1 ≠ 0 := by positivity
        have hd2 : 2 * (a : ℚ) + 2 ≠ 0 := by positivity
        have hd3 : 2 * ((a + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
        push_cast; field_simp
      · by_cases h2 : a = b + 1
        · subst h2
          rw [ite_eq_right (by omega), mul_zero, zero_add]
          simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, mul_assoc, polyInt01_C_mul,
            polyInt01_shiftLeg_orth, ite_true]
          unfold adamsTriple
          have hcond : (b + 1 + b + 1) % 2 = 0 ∧ b + 1 ≤ b + 1 ∧ b ≤ b + 1 + 1 ∧ 1 ≤ b + 1 + b := by omega
          rw [ite_eq_left hcond]
          have hg : (b + 1 + b + 1) / 2 = b + 1 := by omega
          have hsub1 : b + 1 - (b + 1) = 0 := by omega
          have hsub2 : b + 1 - b = 1 := by omega
          have hsub3 : b + 1 - 1 = b := by omega
          simp only [hg, hsub1, hsub2, hsub3, adamsA_succ b]
          have hA0 : adamsA 0 = 1 := by simp [adamsA]
          have hA1 : adamsA 1 = 1 / 2 := by norm_num [adamsA, Nat.choose]
          rw [hA0, hA1]
          have hb_pos : adamsA b ≠ 0 := (adamsA_pos b).ne'
          have hd1 : 2 * (b : ℚ) + 1 ≠ 0 := by positivity
          have hd2 : 2 * (b : ℚ) + 2 ≠ 0 := by positivity
          have hd3 : 2 * ((b + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
          push_cast; field_simp
        · rw [ite_eq_right (by omega), mul_zero, zero_add]
          have h3 : polyInt01 ((if a = 0 then 0 else Polynomial.C ((a : ℚ) / (2 * (a : ℚ) + 1)) * shiftLeg (a - 1)) *
              shiftLeg b) = 0 := by
            split_ifs with ha0
            · simp [polyInt01_zero]
            · rw [mul_assoc, polyInt01_C_mul, polyInt01_shiftLeg_orth, ite_eq_right (by omega), mul_zero]
          rw [h3]
          unfold adamsTriple
          have hnot : ¬ ((a + b + 1) % 2 = 0 ∧ a ≤ b + 1 ∧ b ≤ a + 1 ∧ 1 ≤ a + b) := by omega
          rw [ite_eq_right hnot]
    | m + 2 =>
      -- Use Bonnet on c = m + 2 = (m + 1) + 1!
      have hbonC := shiftLeg_bonnet (m + 1) (by omega)
      simp only [Nat.succ_sub_one] at hbonC
      -- Also Bonnet on (2X - 1) * L_a!
      have hLHS : ((m + 2 : ℕ) : ℚ) * polyInt01 (shiftLeg a * shiftLeg b * shiftLeg (m + 2)) =
          ((2 * (m + 1) + 1 : ℕ) : ℚ) * polyInt01 (((2 * Polynomial.X - 1) * shiftLeg a) * shiftLeg b * shiftLeg (m + 1)) -
          ((m + 1 : ℕ) : ℚ) * polyInt01 (shiftLeg a * shiftLeg b * shiftLeg m) := by
        have hmul : Polynomial.C ((m + 2 : ℕ) : ℚ) * (shiftLeg a * shiftLeg b * shiftLeg (m + 2)) =
            Polynomial.C ((2 * (m + 1) + 1 : ℕ) : ℚ) * (((2 * Polynomial.X - 1) * shiftLeg a) * shiftLeg b * shiftLeg (m + 1)) -
            Polynomial.C ((m + 1 : ℕ) : ℚ) * (shiftLeg a * shiftLeg b * shiftLeg m) := by
          have := congrArg (fun p => shiftLeg a * shiftLeg b * p) hbonC
          linear_combination this
        have hi := congrArg polyInt01 hmul
        rw [polyInt01_C_mul, polyInt01_sub, polyInt01_C_mul, polyInt01_C_mul] at hi
        exact hi
      -- Expand (2X - 1) * shiftLeg a via Bonnet (or a = 0)!
      have hbonA : (2 * Polynomial.X - 1) * shiftLeg a =
          Polynomial.C (((a + 1 : ℕ) : ℚ) / (2 * (a : ℚ) + 1)) * shiftLeg (a + 1) +
          if a = 0 then 0 else Polynomial.C ((a : ℚ) / (2 * (a : ℚ) + 1)) * shiftLeg (a - 1) := by
        cases a with
        | zero => simp [shiftLeg_zero, shiftLeg_one]
        | succ a' =>
          have h := shiftLeg_bonnet (a' + 1) (by omega)
          simp only [Nat.succ_sub_one] at h
          have hne : (2 * ((a' + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
          have hC : Polynomial.C ((2 * (a' + 1) + 1 : ℕ) : ℚ) ≠ 0 := by
            intro h0; exact hne (by simpa using congrArg (Polynomial.eval 0) h0)
          apply mul_left_cancel₀ hC
          simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
          rw [mul_add (Polynomial.C ((2 * (a' + 1) + 1 : ℕ) : ℚ))]
          have hc1 : Polynomial.C ((2 * (a' + 1) + 1 : ℕ) : ℚ) *
              Polynomial.C (((a' + 1 + 1 : ℕ) : ℚ) / (2 * ((a' + 1 : ℕ) : ℚ) + 1)) =
              Polynomial.C ((a' + 1 + 1 : ℕ) : ℚ) := by
            rw [← map_mul]; congr 1; push_cast; field_simp
          have hc2 : Polynomial.C ((2 * (a' + 1) + 1 : ℕ) : ℚ) *
              Polynomial.C (((a' + 1 : ℕ) : ℚ) / (2 * ((a' + 1 : ℕ) : ℚ) + 1)) =
              Polynomial.C ((a' + 1 : ℕ) : ℚ) := by
            rw [← map_mul]; congr 1; push_cast; field_simp
          rw [← mul_assoc (Polynomial.C ((2 * (a' + 1) + 1 : ℕ) : ℚ)) (Polynomial.C _), hc1,
            ← mul_assoc (Polynomial.C ((2 * (a' + 1) + 1 : ℕ) : ℚ)) (Polynomial.C _), hc2]
          linear_combination -h
      rw [hbonA, add_mul, add_mul, polyInt01_add] at hLHS
      have ht1 : polyInt01 (Polynomial.C (((a + 1 : ℕ) : ℚ) / (2 * (a : ℚ) + 1)) * shiftLeg (a + 1) *
          shiftLeg b * shiftLeg (m + 1)) =
          (((a + 1 : ℕ) : ℚ) / (2 * (a : ℚ) + 1)) * adamsTriple (a + 1) b (m + 1) := by
        rw [mul_assoc, mul_assoc, polyInt01_C_mul, ← mul_assoc, ih (m + 1) (by omega)]
      have ht2 : polyInt01 ((if a = 0 then 0 else Polynomial.C ((a : ℚ) / (2 * (a : ℚ) + 1)) * shiftLeg (a - 1)) *
          shiftLeg b * shiftLeg (m + 1)) =
          if a = 0 then 0 else ((a : ℚ) / (2 * (a : ℚ) + 1)) * adamsTriple (a - 1) b (m + 1) := by
        split_ifs with ha0
        · simp [polyInt01_zero]
        · rw [mul_assoc, mul_assoc, polyInt01_C_mul, ← mul_assoc, ih (m + 1) (by omega)]
      rw [ht1, ht2, ih m (by omega)] at hLHS
      have hm2pos : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hm2pos
      rw [hLHS]
      exact adamsTriple_rec a b m

/-- Strict positivity of the triple-Legendre integral for every even-sum triangle-inequality triple. -/
theorem polyInt01_shiftLeg_triple_pos (a b c : ℕ)
    (hpar : (a + b + c) % 2 = 0) (hab : a ≤ b + c) (hba : b ≤ a + c) (hca : c ≤ a + b) :
    0 < polyInt01 (shiftLeg a * shiftLeg b * shiftLeg c) := by
  rw [polyInt01_shiftLeg_triple, adamsTriple, ite_eq_left ⟨hpar, hab, hba, hca⟩]
  have h1 := adamsA_pos ((a + b + c) / 2 - a)
  have h2 := adamsA_pos ((a + b + c) / 2 - b)
  have h3 := adamsA_pos ((a + b + c) / 2 - c)
  have h4 := adamsA_pos ((a + b + c) / 2)
  have h5 : (0 : ℚ) < 2 * (((a + b + c) / 2 : ℕ) : ℚ) + 1 := by positivity
  positivity

end RSWShuffling
