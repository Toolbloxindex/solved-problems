import Mathlib

/-!
# Decidability of real-rootedness throughout a polynomial recurrence

Source: https://mathoverflow.net/questions/486445 (Per Alexandersson, 2025-01-22; CC BY-SA).
Credit: @Toolbloxindex

Given such a recursion and initial conditions, is it a decidable problem to figure out if all polynomials in the sequence have only real roots?
The inputs consist of rational initial polynomials and a finite linear recurrence whose coefficients are polynomials in the variable and the index over the rationals.

Conventions: A nonempty finite list gives the length k and pairs the jth initial polynomial with the coefficient of lag j. A univariate polynomial is encoded by a list of rational coefficients in ascending degree. A recurrence coefficient uses such lists for the coefficients of successive powers of the index, starting at index power zero. Lean's natural index i denotes the source's term P_{i+1}, and the recurrence applies at source indices n ≥ k + 1. Terms are Mathlib polynomials over ℚ. A term has only real roots when every complex root after coefficient extension to ℂ has zero imaginary part. Nonzero constants satisfy this condition and the zero polynomial fails it. Decidability means Mathlib's ComputablePred on the type of finite recurrence inputs.

Not stated here: Decidability of the all-nonzero problem and computation of limit sets of zeros for recurrences with constant coefficients, both mentioned in the comments.
-/

namespace OMA.S_mo_486445

/-- An initial polynomial followed by the coefficient of the matching lag.
The coefficient's outer list is in ascending powers of the index, and each inner
list is in ascending powers of the polynomial variable. -/
abbrev RecurrenceEntry := List ℚ × List (List ℚ)

/-- The first entry and the remaining entries, in order of increasing lag.
The number of entries is both the recurrence length and the number of initial terms. -/
abbrev RecurrenceCode := RecurrenceEntry × List RecurrenceEntry

/-- Evaluate a list of coefficients, listed in ascending powers of the argument. -/
def evalCoefficients {A R : Type} [Semiring R] (coefficient : A → R)
    (argument : R) (coefficients : List A) : R :=
  coefficients.foldr (fun a value => coefficient a + argument * value) 0

/-- Convert the initial values and recurrence coefficients into a semiring and
evaluate the recurrence there. Index zero gives the first initial value. -/
def sequenceAt {R : Type} [Semiring R] (code : RecurrenceCode) (embed : ℚ → R)
    (x : R) (index : ℕ) : R :=
  let entries := code.1 :: code.2
  let evalX := evalCoefficients embed x
  let start := (evalX code.1.1, code.2.map (fun entry => evalX entry.1), ([] : List R))
  let state : R × List R × List R := Nat.rec start (fun i (current, pending, past) =>
    let history := current :: past
    match pending with
    | next :: rest => (next, rest, history)
    | [] =>
      let evalCoefficient := evalCoefficients evalX ((i + 2 : ℕ) : R)
      let next := ((entries.zip history).map fun (entry, earlier) =>
        evalCoefficient entry.2 * earlier).sum
      (next, [], history)) index
  state.1

/-- The polynomial at zero-based index i, obtained using the indeterminate X. -/
noncomputable def sequence (code : RecurrenceCode) (i : ℕ) : Polynomial ℚ :=
  sequenceAt code Polynomial.C Polynomial.X i

/-- Every complex root of the rational polynomial lies on the real axis. -/
def hasOnlyRealRoots (p : Polynomial ℚ) : Prop :=
  ∀ z : ℂ, (Polynomial.IsRoot (p.map (Rat.castHom ℂ)) z → z.im = 0)

theorem main : ComputablePred (fun code : RecurrenceCode =>
    ∀ i : ℕ, hasOnlyRealRoots (sequence code i)) := by sorry

end OMA.S_mo_486445
