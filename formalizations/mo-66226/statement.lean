import Mathlib

/-!
# Quasi-algebraic closure

Source: https://mathoverflow.net/questions/66226 (David, 2011-05-27; CC BY-SA).
Credit: @Toolbloxindex

The question asks for a field that satisfies the homogeneous-polynomial condition but fails
the condition for arbitrary polynomials with zero constant coefficient. The source asks,
“Is there any $C_1$ field which is not $strongly$ $C_1$?”

Conventions: Fields use Mathlib's `Field` on a type in an arbitrary universe. A polynomial
in `n : ℕ` variables is an `MvPolynomial (Fin n) F`, with variable indices from zero
through `n - 1` when `n > 0`. The polynomial may omit some of the declared variables.
Degree means `MvPolynomial.totalDegree`. Positive total
degree expresses nonconstancy, and `MvPolynomial.IsHomogeneous` is taken at that degree.
Having no constant term means `MvPolynomial.constantCoeff P = 0`. A nontrivial zero is a
tuple different from the zero tuple at which `MvPolynomial.eval` vanishes. The zero
polynomial has total degree zero.

Not stated here: The examples involving `K(X)`, `K((X))`, and finite fields.
-/

namespace OMA.S_mo_66226

universe u

/-- Every homogeneous polynomial of positive total degree less than the number of
variables has a zero other than the zero tuple. -/
def IsC1 (F : Type u) [Field F] : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) F),
    ((P.IsHomogeneous P.totalDegree ∧ 0 < P.totalDegree ∧ P.totalDegree < n) →
      ∃ x : Fin n → F, x ≠ 0 ∧ MvPolynomial.eval x P = 0)

/-- Every polynomial with zero constant coefficient and total degree less than the
number of variables has a zero other than the zero tuple. -/
def IsStronglyC1 (F : Type u) [Field F] : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) F),
    ((MvPolynomial.constantCoeff P = 0 ∧ P.totalDegree < n) →
      ∃ x : Fin n → F, x ≠ 0 ∧ MvPolynomial.eval x P = 0)

theorem main :
    ∃ (F : Type u) (fieldF : Field F),
      (letI : Field F := fieldF
       IsC1 F ∧ ¬ IsStronglyC1 F) := by
  sorry

end OMA.S_mo_66226
