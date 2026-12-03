import Mathlib

/-!
# Density of rational functions in open Stein sets

Source: https://mathoverflow.net/questions/176074 (Mauro Porta, 2014-07-14; CC BY-SA).
Credit: @Toolbloxindex

The catalogue gives this question. *if $U \subset \mathbb C^n$ is an open Stein and I denote by $\mathcal R(U)$ the set of rational functions on $\mathbb C^n$ whose restriction to $U$ is holomorphic, is it true that the natural inclusion $\mathcal R(U) \to \mathcal H(U)$ is dense?* Here $\mathcal H(U)$ has the topology of uniform convergence on compact subsets of $U$.

Conventions: The dimension is a natural number, and `Fin n → ℂ` has the finite product topology. `IsOpen` describes the open set `U`. For such a set the coordinate functions give holomorphic separation and local coordinates, and second countability is inherited from the ambient space. The Stein condition is thus compactness of the holomorphic hull in `U` of every compact subset of `U`. Holomorphy is `DifferentiableOn ℂ` on `U`, with ambient functions read only on `U`. A holomorphic rational restriction is a holomorphic function that agrees with a quotient of two `MvPolynomial`s over `ℂ` wherever its nonzero denominator polynomial evaluates to a nonzero value in `U`. Compactness is `IsCompact`, and compact-open density is expressed using uniform norm error on each compact subset of `U` for every positive real tolerance.

Not stated here: The one-dimensional Runge theorem, the auxiliary approximation question for functions holomorphic near a compact set and its suggested implication for density, the remarks on polynomial Runge domains, and the cohomological characterization of Stein spaces from the comment.
-/

namespace OMA.S_mo_176074

/-- Compact subsets have compact hulls in `U` under all holomorphic functions on `U`.
The inequalities defining the hull use every real upper bound on the norm of the
function on the compact set. -/
def IsHolomorphicallyConvex {n : ℕ} (U : Set (Fin n → ℂ)) : Prop :=
  ∀ K : Set (Fin n → ℂ), (IsCompact K → K ⊆ U →
    IsCompact {x | x ∈ U ∧
      ∀ f : (Fin n → ℂ) → ℂ, (DifferentiableOn ℂ f U →
        ∀ M : ℝ, ((∀ y ∈ K, ‖f y‖ ≤ M) → ‖f x‖ ≤ M))})

/-- The function on `U` is holomorphic and agrees with a rational function on
the part of `U` where the denominator of its polynomial presentation is nonzero. -/
def IsHolomorphicRationalRestriction {n : ℕ} (U : Set (Fin n → ℂ))
    (g : (Fin n → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ g U ∧
    ∃ p q : MvPolynomial (Fin n) ℂ, q ≠ 0 ∧
      ∀ x ∈ U, (MvPolynomial.eval x q ≠ 0 →
        g x = MvPolynomial.eval x p / MvPolynomial.eval x q)

theorem main :
    ∀ (n : ℕ) (U : Set (Fin n → ℂ)), (IsOpen U → IsHolomorphicallyConvex U →
      ∀ f : (Fin n → ℂ) → ℂ, (DifferentiableOn ℂ f U →
        ∀ K : Set (Fin n → ℂ), (IsCompact K → K ⊆ U →
          ∀ ε : ℝ, (0 < ε →
            ∃ g : (Fin n → ℂ) → ℂ, IsHolomorphicRationalRestriction U g ∧
              ∀ x ∈ K, ‖g x - f x‖ < ε)))) := by
  sorry

end OMA.S_mo_176074
