module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Tactic

@[expose] public section

namespace ReaddyModuli

open Finset PowerSeries

theorem poly_ext {R : Type*} [Semiring R] {p q : Polynomial R}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q :=
  AddMonoidAlgebra.ext (DFunLike.ext _ _ h)

/-- Formal exponential series `exp(t * x) = ∑_{n ≥ 0} t^n x^n / n!` in `ℚ[[x]]`. -/
noncomputable def expScaled (t : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((t : ℚ) ^ n) / (n.factorial : ℚ)

@[simp]
theorem coeff_expScaled (t n : ℕ) :
    PowerSeries.coeff n (expScaled t) = ((t : ℚ) ^ n) / (n.factorial : ℚ) := by
  simp [expScaled]

theorem expScaled_one_eq_exp : expScaled 1 = PowerSeries.exp ℚ := by
  ext n
  simp [expScaled, PowerSeries.coeff_exp]

theorem expScaled_eq_pow (t : ℕ) : expScaled t = (expScaled 1) ^ t := by
  rw [expScaled_one_eq_exp, PowerSeries.exp_pow_eq_rescale_exp]
  ext n
  simp [expScaled, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]

theorem derivative_expScaled (t : ℕ) :
    PowerSeries.derivative (expScaled t) = (t : ℚ) • expScaled t := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_expScaled, map_smul, coeff_expScaled, smul_eq_mul]
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Ring of exponential polynomials `∑_t P_t(x) e^{t x}` represented as `(ℚ[x])[Y]`,
    where `Y` stands for `e^x`. -/
abbrev ExpPoly := Polynomial (Polynomial ℚ)

/-- Canonical embedding `ℚ[x] →+* ℚ[[x]]`. -/
noncomputable def polyToPS : Polynomial ℚ →+* PowerSeries ℚ :=
  Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X

@[simp]
theorem coeff_polyToPS (P : Polynomial ℚ) (n : ℕ) :
    PowerSeries.coeff n (polyToPS P) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial m a =>
    simp only [polyToPS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.coeff_monomial_apply, PowerSeries.coeff_C_mul_X_pow]
    split_ifs with h1 h2 <;> first | rfl | omega

theorem polyToPS_injective : Function.Injective polyToPS := by
  intro P Q h
  ext n
  rw [← coeff_polyToPS, ← coeff_polyToPS, h]

theorem derivative_polyToPS (P : Polynomial ℚ) :
    PowerSeries.derivative (polyToPS P) = polyToPS P.derivative := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_polyToPS, coeff_polyToPS, Polynomial.coeff_derivative]

/-- Canonical `ℚ`-algebra homomorphism sending `∑_t P_t(x) Y^t` to `∑_t P_t(x) exp(t x)` in `ℚ[[x]]`. -/
noncomputable def expPolyToPS : ExpPoly →+* PowerSeries ℚ :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X)
    (expScaled 1)

theorem expPolyToPS_monomial (t : ℕ) (P : Polynomial ℚ) :
    expPolyToPS (Polynomial.monomial t P) = polyToPS P * expScaled t := by
  rw [expScaled_eq_pow]
  simp [expPolyToPS, polyToPS]

/-- Coefficient extraction `[x^m e^{t x}] E` on an exponential polynomial. -/
noncomputable def expPolyCoeff (E : ExpPoly) (m t : ℕ) : ℚ :=
  (E.coeff t).coeff m

/-- Unambiguous predicate: `f` is represented by a (proved unique) exponential polynomial
    whose `[x^m e^{t x}]` coefficient equals `c`. -/
def HasExpPolyCoeff (f : PowerSeries ℚ) (m t : ℕ) (c : ℚ) : Prop :=
  ∃ E : ExpPoly, expPolyToPS E = f ∧ expPolyCoeff E m t = c

/-- Shifted differentiation operator `(∂_x + c)` on `ℚ[x]`. -/
noncomputable def shiftDeriv (c : ℚ) (P : Polynomial ℚ) : Polynomial ℚ :=
  P.derivative + Polynomial.C c * P

theorem shiftDeriv_zero (c : ℚ) : shiftDeriv c 0 = 0 := by
  simp [shiftDeriv]

theorem shiftDeriv_add (c : ℚ) (P Q : Polynomial ℚ) :
    shiftDeriv c (P + Q) = shiftDeriv c P + shiftDeriv c Q := by
  simp [shiftDeriv, mul_add]
  ring

theorem shiftDeriv_smul (c a : ℚ) (P : Polynomial ℚ) :
    shiftDeriv c (a • P) = a • shiftDeriv c P := by
  simp only [shiftDeriv, smul_add, Polynomial.smul_eq_C_mul, Polynomial.derivative_C_mul]
  ring

theorem shiftDeriv_zero_param (P : Polynomial ℚ) : shiftDeriv 0 P = P.derivative := by
  simp [shiftDeriv]

private theorem derivative_eq_zero_of_natDegree_zero {P : Polynomial ℚ} (h : P.natDegree = 0) :
    P.derivative = 0 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.derivative_C]

theorem shiftDeriv_eq_zero_iff {c : ℚ} (hc : c ≠ 0) (P : Polynomial ℚ) :
    shiftDeriv c P = 0 ↔ P = 0 := by
  constructor
  · intro h
    by_contra hP
    have hdeg_C : (Polynomial.C c * P).natDegree = P.natDegree := by
      rw [Polynomial.natDegree_C_mul hc]
    by_cases hd0 : P.natDegree = 0
    · have hder : P.derivative = 0 := derivative_eq_zero_of_natDegree_zero hd0
      rw [shiftDeriv, hder, zero_add] at h
      have hC : Polynomial.C c ≠ 0 := Polynomial.C_ne_zero.mpr hc
      exact hP ((mul_eq_zero.mp h).resolve_left hC)
    · have hlt : P.derivative.natDegree < (Polynomial.C c * P).natDegree := by
        rw [hdeg_C]
        exact Polynomial.natDegree_derivative_lt hd0
      have hne : P.derivative + Polynomial.C c * P ≠ 0 := by
        intro hsum
        have heq : Polynomial.C c * P = -P.derivative := eq_neg_of_add_eq_zero_right hsum
        have hdeg_eq : (Polynomial.C c * P).natDegree = P.derivative.natDegree := by
          rw [heq, Polynomial.natDegree_neg]
        omega
      exact hne h
  · rintro rfl
    exact shiftDeriv_zero c

theorem iterate_shiftDeriv_eq_zero_iff {c : ℚ} (hc : c ≠ 0) (k : ℕ) (P : Polynomial ℚ) :
    (shiftDeriv c)^[k] P = 0 ↔ P = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', shiftDeriv_eq_zero_iff hc, ih]

private theorem iterate_derivative_zero (k : ℕ) : Polynomial.derivative^[k] (0 : Polynomial ℚ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp

theorem iterate_derivative_eq_zero_of_natDegree_lt (P : Polynomial ℚ) :
    ∀ {k : ℕ}, P.natDegree < k → Polynomial.derivative^[k] P = 0 := by
  intro k
  induction k generalizing P with
  | zero => intro h; omega
  | succ k ih =>
    intro h
    rw [Function.iterate_succ_apply]
    by_cases hd : P.natDegree = 0
    · rw [derivative_eq_zero_of_natDegree_zero hd]
      exact iterate_derivative_zero k
    · have hlt : P.derivative.natDegree < k := by
        have := Polynomial.natDegree_derivative_lt hd
        omega
      exact ih P.derivative hlt

/-- Formal `x`-differentiation operator on `ExpPoly`: `∑ P_t Y^t ↦ ∑ (P_t' + t P_t) Y^t`. -/
noncomputable def expPolyDeriv (E : ExpPoly) : ExpPoly :=
  E.sum fun t P => Polynomial.monomial t (shiftDeriv (t : ℚ) P)

@[simp]
theorem coeff_expPolyDeriv (E : ExpPoly) (t : ℕ) :
    (expPolyDeriv E).coeff t = shiftDeriv (t : ℚ) (E.coeff t) := by
  unfold expPolyDeriv
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with ht
  · rfl
  · rw [Polynomial.notMem_support_iff.mp ht, shiftDeriv_zero]

theorem expPolyDeriv_monomial (t : ℕ) (P : Polynomial ℚ) :
    expPolyDeriv (Polynomial.monomial t P) = Polynomial.monomial t (shiftDeriv (t : ℚ) P) := by
  apply poly_ext
  intro s
  rw [coeff_expPolyDeriv, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
  split_ifs with h
  · subst h; rfl
  · exact shiftDeriv_zero s

theorem expPolyDeriv_add (E₁ E₂ : ExpPoly) :
    expPolyDeriv (E₁ + E₂) = expPolyDeriv E₁ + expPolyDeriv E₂ := by
  apply poly_ext
  intro t
  simp [coeff_expPolyDeriv, shiftDeriv_add]

theorem expPolyDeriv_smul (c : ℚ) (E : ExpPoly) :
    expPolyDeriv (Polynomial.C (Polynomial.C c) * E) =
      Polynomial.C (Polynomial.C c) * expPolyDeriv E := by
  apply poly_ext
  intro t
  simp only [Polynomial.coeff_C_mul, coeff_expPolyDeriv]
  rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, shiftDeriv_smul]

theorem expPolyToPS_expPolyDeriv (E : ExpPoly) :
    expPolyToPS (expPolyDeriv E) = PowerSeries.derivative (expPolyToPS E) := by
  induction E using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [expPolyDeriv_add, map_add, map_add, map_add, hp, hq]
  | monomial t P =>
    rw [expPolyDeriv_monomial, expPolyToPS_monomial, expPolyToPS_monomial]
    rw [Derivation.leibniz, derivative_polyToPS, derivative_expScaled]
    simp only [shiftDeriv, map_add, map_mul, polyToPS, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, smul_eq_mul]
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    ring

theorem coeff_iterate_expPolyDeriv (n : ℕ) (E : ExpPoly) (t : ℕ) :
    (expPolyDeriv^[n] E).coeff t = (shiftDeriv (t : ℚ))^[n] (E.coeff t) := by
  induction n generalizing E with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coeff_expPolyDeriv, ih]

/-- Shifted operator `E ↦ expPolyDeriv E - c * E` on `ExpPoly`. -/
noncomputable def expPolyShiftOp (c : ℚ) (E : ExpPoly) : ExpPoly :=
  expPolyDeriv E - Polynomial.C (Polynomial.C c) * E

theorem coeff_expPolyShiftOp (c : ℚ) (E : ExpPoly) (t : ℕ) :
    (expPolyShiftOp c E).coeff t = shiftDeriv ((t : ℚ) - c) (E.coeff t) := by
  simp only [expPolyShiftOp, Polynomial.coeff_sub, coeff_expPolyDeriv, Polynomial.coeff_C_mul,
    shiftDeriv, map_sub]
  ring

theorem coeff_iterate_expPolyShiftOp (c : ℚ) (k : ℕ) (E : ExpPoly) (t : ℕ) :
    ((expPolyShiftOp c)^[k] E).coeff t = (shiftDeriv ((t : ℚ) - c))^[k] (E.coeff t) := by
  induction k generalizing E with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coeff_expPolyShiftOp, ih]

theorem expPolyToPS_expPolyShiftOp (c : ℚ) (E : ExpPoly) :
    expPolyToPS (expPolyShiftOp c E) =
      PowerSeries.derivative (expPolyToPS E) - PowerSeries.C c * expPolyToPS E := by
  simp only [expPolyShiftOp, map_sub, map_mul, expPolyToPS_expPolyDeriv]
  congr 2
  simp [expPolyToPS]

theorem expPolyToPS_iterate_expPolyShiftOp_eq_zero {c : ℚ} {E : ExpPoly}
    (hE : expPolyToPS E = 0) (k : ℕ) :
    expPolyToPS ((expPolyShiftOp c)^[k] E) = 0 := by
  induction k with
  | zero => simpa using hE
  | succ k ih =>
    rw [Function.iterate_succ_apply', expPolyToPS_expPolyShiftOp, ih, map_zero, mul_zero, sub_zero]

private theorem expPolyToPS_eq_zero_aux :
    ∀ n : ℕ, ∀ E : ExpPoly, E.support.card ≤ n → expPolyToPS E = 0 → E = 0
  | 0, E, hcard, _ => by
    have h0 : E.support = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    exact Polynomial.support_eq_empty.mp h0
  | n + 1, E, hcard, hE => by
    by_cases hzero : E = 0
    · exact hzero
    · set t0 := E.natDegree
      have ht0_mem : t0 ∈ E.support := Polynomial.natDegree_mem_support_of_ne_zero hzero
      set P0 := E.coeff t0
      set k := P0.natDegree + 1
      set E' := (expPolyShiftOp (t0 : ℚ))^[k] E
      have hE'_zero : expPolyToPS E' = 0 := expPolyToPS_iterate_expPolyShiftOp_eq_zero hE k
      have hE'_t0 : E'.coeff t0 = 0 := by
        rw [coeff_iterate_expPolyShiftOp, sub_self]
        have hsd : (shiftDeriv (0 : ℚ))^[k] P0 = Polynomial.derivative^[k] P0 := by
          have : shiftDeriv (0 : ℚ) = Polynomial.derivative := funext shiftDeriv_zero_param
          rw [this]
        rw [hsd]
        exact iterate_derivative_eq_zero_of_natDegree_lt P0 (Nat.lt_succ_self _)
      have hE'_supp : E'.support ⊆ E.support.erase t0 := by
        intro t ht
        rw [Polynomial.mem_support_iff] at ht
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro heq
          rw [heq] at ht
          exact ht hE'_t0
        · rw [Polynomial.mem_support_iff]
          intro hEt
          rw [coeff_iterate_expPolyShiftOp, hEt] at ht
          have hiter0 : ∀ m : ℕ, (shiftDeriv ((t : ℚ) - (t0 : ℚ)))^[m] 0 = 0 := by
            intro m
            induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply', ihm, shiftDeriv_zero]
          exact ht (hiter0 k)
      have hcard' : E'.support.card ≤ n := by
        have h1 : E'.support.card ≤ (E.support.erase t0).card := Finset.card_le_card hE'_supp
        have h2 : (E.support.erase t0).card = E.support.card - 1 := Finset.card_erase_of_mem ht0_mem
        omega
      have hE'_eq : E' = 0 := expPolyToPS_eq_zero_aux n E' hcard' hE'_zero
      have hother : ∀ t, t ≠ t0 → E.coeff t = 0 := by
        intro t ht
        have hcoeff : E'.coeff t = 0 := by rw [hE'_eq]; simp
        rw [coeff_iterate_expPolyShiftOp] at hcoeff
        have hne : (t : ℚ) - (t0 : ℚ) ≠ 0 := by
          intro heq
          exact ht (by exact_mod_cast sub_eq_zero.mp heq)
        exact (iterate_shiftDeriv_eq_zero_iff hne k (E.coeff t)).mp hcoeff
      have hE_mono : E = Polynomial.monomial t0 P0 := by
        apply poly_ext
        intro t
        rw [Polynomial.coeff_monomial_apply]
        split_ifs with h
        · subst h; rfl
        · exact hother t (Ne.symm h)
      rw [hE_mono, expPolyToPS_monomial, expScaled_eq_pow, expScaled_one_eq_exp] at hE
      have hunit : IsUnit ((PowerSeries.exp ℚ) ^ t0) := (PowerSeries.isUnit_exp ℚ).pow t0
      have hP0_ps : polyToPS P0 = 0 := by
        rcases hunit with ⟨u, hu⟩
        rw [← hu] at hE
        have := congrArg (fun x : PowerSeries ℚ => x * (u⁻¹ : (PowerSeries ℚ)ˣ).val) hE
        simpa [mul_assoc] using this
      have hP0_zero : P0 = 0 := polyToPS_injective (by simpa using hP0_ps)
      exact absurd hP0_zero (Polynomial.mem_support_iff.mp ht0_mem)

/-- Injectivity of `expPolyToPS`: exponential polynomial representations in `ℚ[[x]]` are unique. -/
theorem expPolyToPS_injective : Function.Injective expPolyToPS := by
  intro E₁ E₂ h
  have hsub : expPolyToPS (E₁ - E₂) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (expPolyToPS_eq_zero_aux (E₁ - E₂).support.card (E₁ - E₂) le_rfl hsub)

/-- Uniqueness of extracted exponential-polynomial coefficients. -/
theorem HasExpPolyCoeff.unique {f : PowerSeries ℚ} {m t : ℕ} {c₁ c₂ : ℚ}
    (h₁ : HasExpPolyCoeff f m t c₁) (h₂ : HasExpPolyCoeff f m t c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨E₁, rfl, rfl⟩
  rcases h₂ with ⟨E₂, hE, rfl⟩
  have hEq : E₂ = E₁ := expPolyToPS_injective hE
  rw [hEq]

/-- Binomial expansion of `(∂_x + c)^n` on `ℚ[x]`. -/
theorem iterate_shiftDeriv_eq_sum (c : ℚ) (n : ℕ) (P : Polynomial ℚ) :
    (shiftDeriv c)^[n] P =
      ∑ d ∈ range (n + 1),
        ((Nat.choose n d : ℚ) * c ^ (n - d)) • (Polynomial.derivative^[d] P) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hlin : ∀ s : Finset ℕ, ∀ f : ℕ → Polynomial ℚ,
        shiftDeriv c (∑ d ∈ s, f d) = ∑ d ∈ s, shiftDeriv c (f d) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [shiftDeriv_zero]
      | insert a s ha ihs => simp [Finset.sum_insert ha, shiftDeriv_add, ihs]
    rw [hlin]
    simp_rw [shiftDeriv_smul, shiftDeriv, smul_add]
    rw [Finset.sum_add_distrib]
    have h1 :
        ∑ d ∈ range (n + 1),
          ((Nat.choose n d : ℚ) * c ^ (n - d)) • (Polynomial.derivative^[d] P).derivative =
        ∑ d ∈ range (n + 1),
          ((Nat.choose n d : ℚ) * c ^ (n - d)) • (Polynomial.derivative^[d + 1] P) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Function.iterate_succ_apply']
    have h2 :
        ∑ d ∈ range (n + 1),
          ((Nat.choose n d : ℚ) * c ^ (n - d)) • (Polynomial.C c * Polynomial.derivative^[d] P) =
        ∑ d ∈ range (n + 1),
          ((Nat.choose n d : ℚ) * c ^ (n + 1 - d)) • (Polynomial.derivative^[d] P) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd' : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      rw [← Polynomial.smul_eq_C_mul, smul_smul]
      congr 1
      have hsub : n + 1 - d = (n - d) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [h1, h2]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      pow_zero, Nat.sub_zero, one_smul]
    have hmid :
        (∑ k ∈ range n,
          ((Nat.choose n k : ℚ) * c ^ (n - k)) • Polynomial.derivative^[k + 1] P) +
        (∑ k ∈ range n,
          ((Nat.choose n (k + 1) : ℚ) * c ^ (n + 1 - (k + 1))) • Polynomial.derivative^[k + 1] P) =
        ∑ k ∈ range n,
          ((Nat.choose (n + 1) (k + 1) : ℚ) * c ^ (n + 1 - (k + 1))) •
            Polynomial.derivative^[k + 1] P := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_smul]
      congr 1
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [Finset.sum_range_succ (fun k => ((Nat.choose (n + 1) (k + 1) : ℚ) * c ^ (n + 1 - (k + 1))) •
      Polynomial.derivative^[k + 1] P) n]
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_smul]
    rw [← hmid]
    abel

/-- Explicit coefficient formula for `Polynomial.derivative^[d] P`. -/
theorem coeff_iterate_derivative_poly (P : Polynomial ℚ) (d m : ℕ) :
    (Polynomial.derivative^[d] P).coeff m =
      ((Nat.descFactorial (m + d) d : ℚ)) * P.coeff (m + d) := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (m + 1)]
    have hadd : m + 1 + d = m + (d + 1) := by omega
    rw [hadd]
    have hdf : Nat.descFactorial (m + (d + 1)) (d + 1) =
        (m + 1) * Nat.descFactorial (m + 1 + d) d := by
      rw [hadd, Nat.descFactorial_succ]
      have : m + (d + 1) - d = m + 1 := by omega
      rw [this]
    rw [hdf, hadd, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

end ReaddyModuli
