module

public import Mathlib

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Noetherianity of the degree zero part of the enveloping algebra of the Witt algebra

Source: https://arxiv.org/abs/2510.00756

Credit: Sudharsan Rajendiran

arXiv:2510.00756 (orbit homomorphisms for the Witt algebra). The abstract proves that the
degree zero subring of the image B_n of the n-th orbit homomorphism is left and right Noetherian,
and conjectures that the same holds for U(W_{≥ -1}): the degree zero subring of the universal
enveloping algebra of the Witt algebra W_{≥ -1} is left and right Noetherian.

Conventions: W_{≥ -1} is the Lie algebra of algebraic vector fields on the line, i.e. the
Lie algebra of ℂ-derivations of ℂ[t], with basis e_n = t^(n+1) d/dt (n ≥ -1) and
[e_m, e_n] = (n - m) e_(m+n). The grading of U(W_{≥ -1}) gives e_n degree n; the degree n part
is exactly the n-eigenspace of the commutator with e_0 = t d/dt (in characteristic zero), so the
degree zero subring is the centralizer of e_0 in U(W_{≥ -1}). Left Noetherian is
IsNoetherianRing; right Noetherian is IsNoetherianRing of the opposite ring.
-/

namespace OMA.S_arxiv_2510_00756

open Polynomial

/-- The Witt algebra W_{≥ -1}: derivations of the polynomial ring ℂ[t]. -/
abbrev Witt : Type := Derivation ℂ ℂ[X] ℂ[X]

/-- The universal enveloping algebra U(W_{≥ -1}). -/
abbrev U : Type := UniversalEnvelopingAlgebra ℂ Witt

/-- The Euler vector field e_0 = t d/dt. -/
noncomputable def e0 : Witt := (X : ℂ[X]) • Polynomial.derivative'

/-- The degree zero subring of U(W_{≥ -1}): the centralizer of e_0. -/
noncomputable def degZero : Subalgebra ℂ U :=
  Subalgebra.centralizer ℂ {UniversalEnvelopingAlgebra.ι ℂ e0}

abbrev claim : Prop :=
    IsNoetherianRing degZero ∧ IsNoetherianRing (MulOpposite degZero)

end OMA.S_arxiv_2510_00756


/-!
# A Noetherianity counterexample for the degree-zero Witt enveloping algebra

The degree-zero subalgebra of the universal enveloping algebra of the complex Witt algebra of polynomial vector fields on the line fails to be both left and right Noetherian because it has an infinite strictly increasing chain of left ideals.

Mathematical source: https://arxiv.org/abs/2510.00756
-/

theorem OMA.disproof : ¬ (@OMA.S_arxiv_2510_00756.claim) := by
  sorry
