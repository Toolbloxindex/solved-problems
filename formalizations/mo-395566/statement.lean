import Mathlib

/-!
# Schwartz approximation with nonnegative Laguerre coefficients

Source: https://mathoverflow.net/questions/395566 (Plussoyeur, 2021-06-17; CC BY-SA).
Credit: @Toolbloxindex

The question asks, “can I approximate a nonnegative $L^2$ function on $\mathbb{R}_+$ with nonnegative coefficients $\{ f_n \}$ by a nonnegative Schwartz function on $\mathbb{R}_+$ with again nonnegative coefficients?” The approximation is in the $L^2$ norm, and both functions have nonnegative coefficients at every Laguerre index.

Conventions: The half-line is $[0,\infty)$ with Lebesgue measure, represented by restriction of volume on $\mathbb{R}$. The functions are real valued. The target is represented by a function satisfying Mathlib's MemLp at exponent 2 and is nonnegative almost everywhere. The approximants are restrictions of real SchwartzMap functions, using the Schwartz class smooth up to zero, with pointwise nonnegativity on the half-line. The Laguerre index runs over $\mathbb{N}$ starting at zero. The ordinary Laguerre polynomial is given by its rational monomial coefficients, cast to $\mathbb{R}$, and the basis function has the factor $e^{-x/2}$. The coordinates are Lebesgue integrals against these basis functions. Approximation uses eLpNorm at exponent 2 with arbitrary positive real tolerance.

Not stated here: The background density, basis and rapid-decay facts as separate claims, the remarks about zero and strictly positive coefficients, the suggested heat-operator approach, or the variants discussed in the answers and comments.
-/

namespace OMA.S_mo_395566

open MeasureTheory
open scoped BigOperators

/-- Lebesgue measure restricted to the nonnegative real half-line. -/
noncomputable def halfLineMeasure : Measure ℝ :=
  volume.restrict (Set.Ici (0 : ℝ))

/-- The coefficient of the monomial of degree k in the ordinary Laguerre polynomial of degree n. -/
def laguerrePolynomialCoeff (n k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k * (n.choose k : ℚ) / (k.factorial : ℚ)

/-- The n-th Laguerre function, used here on the nonnegative half-line. -/
noncomputable def laguerreFunction (n : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), (laguerrePolynomialCoeff n k : ℝ) * x ^ k) *
    Real.exp (-x / 2)

/-- The n-th Laguerre coordinate, given by the real L² inner product on the half-line. -/
noncomputable def laguerreCoefficient (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x, f x * laguerreFunction n x ∂halfLineMeasure

theorem main :
    ∀ f : ℝ → ℝ,
      (MemLp f 2 halfLineMeasure →
        (∀ᵐ x ∂halfLineMeasure, 0 ≤ f x) →
        (∀ n : ℕ, 0 ≤ laguerreCoefficient f n) →
        ∀ ε : ℝ, (0 < ε →
          ∃ g : SchwartzMap ℝ ℝ,
            (∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g x) ∧
            (∀ n : ℕ, 0 ≤ laguerreCoefficient g n) ∧
            eLpNorm (fun x => f x - g x) 2 halfLineMeasure < ENNReal.ofReal ε)) := by
  sorry

end OMA.S_mo_395566
