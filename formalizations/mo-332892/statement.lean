import Mathlib

/-!
# Runge Fatou-Bieberbach subdomains

Source: https://mathoverflow.net/questions/332892 (wellfedgremlin, 2019-05-30; CC BY-SA).
Credit: @Toolbloxindex

“Given a Fatou-Bieberbach domain $\Omega$, does there exists a Runge Fatou-Bieberbach domain $\Omega^\prime$ such that $\Omega^\prime \subseteq \Omega$?” The proposition asserts this existence for every Fatou-Bieberbach domain in every dimension.

Conventions: The dimension `n` ranges over `ℕ`, and `Fin n → ℂ` models `ℂ^n` for both domains. A domain is open and connected, with nonemptiness included in `IsConnected`. A Fatou-Bieberbach domain is a proper subset of the ambient space and the range of an entire map with a holomorphic inverse on that range. Complex Fréchet differentiability expresses holomorphicity through `Differentiable` and `DifferentiableOn`. Functions on domains are represented by ambient functions restricted to those domains. Runge approximation uses complex-valued holomorphic functions, `IsCompact` subsets of the domain, and sequences indexed by `ℕ` of `MvPolynomial (Fin n) ℂ` polynomials evaluated at the ambient coordinates. `TendstoUniformlyOn` with `Filter.atTop` expresses uniform convergence on the chosen compact set. The containment of the two domains allows equality.

Not stated here: Wold's existence result for non-Runge Fatou-Bieberbach domains, the comment's question about larger Fatou-Bieberbach domains, or the cited example of exhaustion by non-Runge Fatou-Bieberbach domains.
-/

namespace OMA.S_mo_332892

/-- A proper open connected subset of complex coordinate space biholomorphic to the whole space. -/
def IsFatouBieberbach {n : ℕ} (Ω : Set (Fin n → ℂ)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Ω ≠ Set.univ ∧
    ∃ (f g : (Fin n → ℂ) → (Fin n → ℂ)),
      Differentiable ℂ f ∧ DifferentiableOn ℂ g Ω ∧
        Set.range f = Ω ∧ Function.LeftInverse g f

/-- On each compact subset, each holomorphic function admits uniform approximation by polynomials. -/
def HasRungeApproximation {n : ℕ} (Ω : Set (Fin n → ℂ)) : Prop :=
  ∀ f : (Fin n → ℂ) → ℂ, (DifferentiableOn ℂ f Ω →
    ∀ K : Set (Fin n → ℂ), (IsCompact K ∧ K ⊆ Ω →
      ∃ p : ℕ → MvPolynomial (Fin n) ℂ,
        TendstoUniformlyOn (fun k z => MvPolynomial.eval z (p k)) f Filter.atTop K))

theorem main :
    ∀ (n : ℕ) (Ω : Set (Fin n → ℂ)), (IsFatouBieberbach Ω →
      ∃ Ω' : Set (Fin n → ℂ), IsFatouBieberbach Ω' ∧ HasRungeApproximation Ω' ∧ Ω' ⊆ Ω) := by
  sorry

end OMA.S_mo_332892
