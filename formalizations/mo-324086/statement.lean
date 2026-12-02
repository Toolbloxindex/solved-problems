import Mathlib

/-!
# Computing the minimum number of multiplication steps

Source: https://mathoverflow.net/questions/324086 (HenrikRüping, 2019-02-25; CC BY-SA).
Credit: @Toolbloxindex

Is there an algorithm that computes for a given finite subset $S$ the minimal number $n$ of steps needed such that there is a choice of $V_1,\ldots,V_n$ with $S\subset V_n$?

Conventions: The variable count m and the step count are natural numbers, with zero allowed.
The variables are indexed by Fin m, and MvPolynomial (Fin m) ℚ is the rational polynomial ring.
V₀ is the rational Submodule.span of 1 and the variables. Each step takes the supremum of
the current submodule and the rational span of the singleton containing the product of two
of its elements. One algorithm works uniformly in m and the finite set S. Its input is
Mathlib's Encodable code for m paired with a list of polynomials. Each polynomial is a
list of terms, and each term is a list of variable factors paired with a rational coefficient.
The empty product is 1 and the empty sum is 0. The polynomial list gives a Finset, so order
and repetitions do not change S. Nat.Partrec expresses ordinary computability, with a
required output on every such code. IsLeast requires the output to be attainable and no
greater than any attainable step count.

Not stated here: The example for $x^2+x+1$, the seven-step matrix multiplication example,
and the author's remark on whether such an algorithm is known.
-/

namespace OMA.S_mo_324086

/-- A list of polynomials, each given as a sum of rational multiples of products of variables. -/
abbrev PolynomialInput (m : ℕ) := List (List (List (Fin m) × ℚ))

/-- The finite set of rational polynomials given by an input list. -/
noncomputable def targetPolynomials (m : ℕ) (expressions : PolynomialInput m) :
    Finset (MvPolynomial (Fin m) ℚ) :=
  (expressions.map fun terms =>
    (terms.map fun (indices, coefficient) =>
      MvPolynomial.C coefficient * (indices.map MvPolynomial.X).prod).sum).toFinset

/-- The rational span of the constant 1 and all the variables. -/
noncomputable def initialSpace (m : ℕ) : Submodule ℚ (MvPolynomial (Fin m) ℚ) :=
  Submodule.span ℚ (insert 1 (Set.range MvPolynomial.X))

/-- Submodules obtainable from the initial space in exactly the specified number of steps. -/
inductive Reachable (m : ℕ) : ℕ → Submodule ℚ (MvPolynomial (Fin m) ℚ) → Prop
  | initial : Reachable m 0 (initialSpace m)
  | step {k : ℕ} {V : Submodule ℚ (MvPolynomial (Fin m) ℚ)}
      (previous : Reachable m k V) (a b : V) :
      Reachable m (k + 1)
        (V ⊔ Submodule.span ℚ
          {(a : MvPolynomial (Fin m) ℚ) * (b : MvPolynomial (Fin m) ℚ)})

theorem main :
    ∃ algorithm : ℕ →. ℕ, Nat.Partrec algorithm ∧
      ∀ (m : ℕ) (expressions : PolynomialInput m),
        ∃ k : ℕ,
          k ∈ algorithm (Encodable.encode (⟨m, expressions⟩ : Σ r : ℕ, PolynomialInput r)) ∧
          IsLeast {j : ℕ | ∃ V, Reachable m j V ∧
            (↑(targetPolynomials m expressions) : Set (MvPolynomial (Fin m) ℚ)) ⊆
              (V : Set (MvPolynomial (Fin m) ℚ))} k := by
  sorry

end OMA.S_mo_324086
