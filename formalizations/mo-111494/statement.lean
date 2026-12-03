import Mathlib

/-!
# Straightening a nowhere-vanishing area-preserving vector field on the two-torus

Source: https://mathoverflow.net/questions/111494 (Josh Burby, 2012-11-04; CC BY-SA).
Credit: @Toolbloxindex

Let $X$ be a nowhere vanishing vector field preserving the standard area $\mu=d\theta\wedge d\zeta$
on the two-torus. Write $i_X\mu=dh+ad\theta+bd\zeta$ for a smooth function $h$ and real constants $a,b$.
“Is there a diffeomorphism $\phi$ of the 2-torus such that $\phi^*X$ is a (re-scaling of) the constant vector field $Y=b\frac{\partial}{\partial\theta}-a\frac{\partial}{\partial\zeta}$?”

Conventions: Both angles have period one, so the torus is the product of two real unit
`AddCircle`s. Functions on it and vector fields in its global coordinate frame are represented by
periodic lifts on $\mathbb R\times\mathbb R$. Smoothness is `ContDiff ℝ ∞`, coordinate
derivatives are `fderiv`, and area preservation means the coordinate divergence vanishes.
The real constants $a,b$ are the coefficients of the given decomposition, which is an equality
on every tangent vector for some periodic $h$. A torus diffeomorphism is represented by a
Mathlib `Diffeomorph` of the plane whose forward and inverse maps descend through the quotient.
Pullback is `VectorField.pullback` on these lifts. Re-scaling means multiplication by a smooth,
nowhere-zero real function on the torus, with either sign allowed.

Not stated here: The progress discussion's observation about $a,b$ being not both zero, its
sufficient conditions and proposed map for the $b=0$ case, its strong isotopy assertion, and
the answer's assertions about measured foliations.
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_111494

/-- The real coordinate plane, viewed as the universal cover of the torus. -/
abbrev Plane := ℝ × ℝ

/-- Reduction of both real coordinates modulo one. -/
def torusProjection (p : Plane) : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
  (p.1, p.2)

/-- A function takes equal values at points representing the same point of the torus. -/
def TorusPeriodic {α : Type*} (f : Plane → α) : Prop :=
  ∀ p q, (torusProjection p = torusProjection q → f p = f q)

/-- Divergence in the standard flat coordinates on the covering plane. -/
noncomputable def divergence (X : Plane → Plane) (p : Plane) : ℝ :=
  (fderiv ℝ X p (1, 0)).1 + (fderiv ℝ X p (0, 1)).2

/-- The contraction of the standard area form with the field, evaluated on a tangent vector. -/
def areaContraction (X : Plane → Plane) (p v : Plane) : ℝ :=
  (X p).1 * v.2 - (X p).2 * v.1

theorem main :
    ∀ X : Plane → Plane,
      ContDiff ℝ ∞ X →
      TorusPeriodic X →
      (∀ p, X p ≠ 0) →
      (∀ p, divergence X p = 0) →
      ∀ a b : ℝ,
        (∃ h : Plane → ℝ, ContDiff ℝ ∞ h ∧ TorusPeriodic h ∧
          (∀ p v, areaContraction X p v = fderiv ℝ h p v + a * v.1 + b * v.2)) →
        ∃ (φ : Diffeomorph (𝓘(ℝ, Plane)) (𝓘(ℝ, Plane)) Plane Plane ∞) (r : Plane → ℝ),
          TorusPeriodic (torusProjection ∘ φ) ∧
          TorusPeriodic (torusProjection ∘ φ.symm) ∧
          ContDiff ℝ ∞ r ∧ TorusPeriodic r ∧ (∀ p, r p ≠ 0) ∧
          (∀ p, VectorField.pullback ℝ φ X p = r p • ((b, -a) : Plane)) := by
  sorry

end OMA.S_mo_111494
