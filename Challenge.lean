module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Fintype.Pi

/-!
# Bounded-torsion Freiman-Ruzsa estimates and quadratic Fourier correlation

Based on [Tomás Correia's paper](https://doi.org/10.5281/zenodo.25110264).
The coset estimates isolate the logarithmic dependence on the torsion bound.
In the inverse statements `𝔼` denotes the uniform average. The average of
squared second-derivative means is the eighth power of the Gowers U³ norm.
The phase uses the negative sign and the least nonnegative representative.
-/

@[expose] public section

open scoped BigOperators Pointwise ComplexConjugate
open scoped Classical

set_option warn.sorry false

/-- Either a small sumset or a small difference set gives a finite subgroup cover. -/
theorem pfr_logm_covering {m : ℕ} (hm : 2 ≤ m)
    {G : Type} [grp : AddCommGroup G] [dec : DecidableEq G]
    (ht : ∀ g : G, m • g = 0)
    {A : Finset G} (ha : A.Nonempty) {K : ℝ}
    (hd : ((A + A).card : ℝ) ≤ K * A.card ∨ ((A - A).card : ℝ) ≤ K * A.card) :
    ∃ (H : AddSubgroup G) (X : Finset G), Finite H ∧ Nat.card H ≤ A.card ∧
      (X.card : ℝ) ≤ m * K ^ (188 * (Nat.clog 2 m : ℝ) - 72) ∧
      ∀ a ∈ A, ∃ x ∈ X, a - x ∈ H := by sorry

/-- For exponent dividing three the covering exponent improves to 15.94. -/
theorem pfr_ternary_covering {G : Type} [grp : AddCommGroup G] [dec : DecidableEq G]
    (ht : ∀ g : G, (3 : ℕ) • g = 0) {A : Finset G} (ha : A.Nonempty) {K : ℝ}
    (hd : ((A + A).card : ℝ) ≤ K * A.card ∨ ((A - A).card : ℝ) ≤ K * A.card) :
    ∃ (H : AddSubgroup G) (X : Finset G), Finite H ∧ Nat.card H ≤ A.card ∧
      (X.card : ℝ) ≤ 3 * K ^ (797 / 50 : ℝ) ∧
      ∀ a ∈ A, ∃ x ∈ X, a - x ∈ H := by sorry

/-- In a finite group some coset meets A in at least √(|A||H| / K^b) points. -/
theorem pfr_logm_coset {m : ℕ} (hm : 2 ≤ m)
    {G : Type} [grp : AddCommGroup G] [fin : Fintype G] [dec : DecidableEq G]
    (ht : ∀ g : G, m • g = 0)
    {A : Finset G} (ha : A.Nonempty) {K : ℝ} (hk : 1 ≤ K)
    (hd : ((A + A).card : ℝ) ≤ K * A.card ∨ ((A - A).card : ℝ) ≤ K * A.card) :
    ∃ (H : AddSubgroup G) (t : G), (A.card : ℝ) * Nat.card H ≤
      K ^ (188 * (Nat.clog 2 m : ℝ) - 73) * ((A.filter fun a => a - t ∈ H).card : ℝ)^2 := by sorry

/-- Even on the cyclic group, the coset exponent at doubling two must grow logarithmically. -/
theorem universal_lower_bound {m : ℕ} (hm : 2 ≤ m) {b : ℝ}
    (hb : ∀ A : Finset (ZMod m), A.Nonempty →
      (A + A).card < 2 * A.card → (A - A).card < 2 * A.card →
      ∃ (H : AddSubgroup (ZMod m)) (t : ZMod m), (A.card : ℝ) * Nat.card H ≤
        (2 : ℝ)^b * ((A.filter fun a => a - t ∈ H).card : ℝ)^2) :
    Real.logb 2 (Nat.sqrt m) ≤ b := by sorry

/-- Quadratic inverse theorem for odd primes, with exponent logarithmic in the prime. -/
theorem u3_inverse_logp {p n : ℕ} [prime : Fact p.Prime] (hp : 3 ≤ p)
    {η : ℝ} (hη : 0 < η) {f : (Fin n → ZMod p) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (hu : let Δ := fun (g : (Fin n → ZMod p) → ℂ) h x => g (x + h) * conj (g x)
          η ≤ 𝔼 h, 𝔼 k, ‖𝔼 x, Δ (Δ f h) k x‖ ^ 2) :
    ∃ Q : MvPolynomial (Fin n) (ZMod p), Q.totalDegree ≤ 2 ∧
      η ^ (360965 * (Nat.clog 2 p : ℝ) - 138093) ≤
        ‖𝔼 x, f x * Complex.exp
          (2 * Real.pi * Complex.I * (-(MvPolynomial.eval x Q).val : ℂ) / p)‖ := by sorry

/-- Quadratic inverse theorem with the sharper exponent in characteristic three. -/
theorem u3_inverse_three {n : ℕ}
    {η : ℝ} (hη : 0 < η) {f : (Fin n → ZMod 3) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (hu : let Δ := fun (g : (Fin n → ZMod 3) → ℂ) h x => g (x + h) * conj (g x)
          η ≤ 𝔼 h, 𝔼 k, ‖𝔼 x, Δ (Δ f h) k x‖ ^ 2) :
    ∃ Q : MvPolynomial (Fin n) (ZMod 3), Q.totalDegree ≤ 2 ∧
      η ^ (153809 / 5 : ℝ) ≤
        ‖𝔼 x, f x * Complex.exp
          (2 * Real.pi * Complex.I * (-(MvPolynomial.eval x Q).val : ℂ) / 3)‖ := by sorry
