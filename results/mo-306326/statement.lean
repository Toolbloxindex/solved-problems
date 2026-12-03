import Mathlib

/-!
# Uniform local bound for critical points of spherical harmonics

Source: https://mathoverflow.net/questions/306326 (un umile appassionato, 2018-07-18; CC BY-SA).
Credit: @Toolbloxindex

Is there an upper bound, independent of d, to the number of critical points of $y_d$ contained in the spherical disk? The bound is uniform over spherical harmonics of positive degree $d$ on the unit two-sphere and over centers of disks of radius $1/d^2$.

Conventions: The degree and bound are natural numbers, with positive degree required by the radius. The unit two-sphere is Mathlib's `Metric.sphere` in real Euclidean three-space. A real spherical harmonic of degree $d$ is the restriction of a nonzero homogeneous real polynomial of degree $d$ whose Euclidean Laplacian vanishes, expressed using `MvPolynomial.IsHomogeneous` and `MvPolynomial.pderiv`. The open spherical disk uses Mathlib's angle between the unit radius vectors as geodesic distance in radians. A point is critical when the ambient polynomial gradient is a scalar multiple of its radius vector, so the differential of the restriction vanishes. `Set.encard` counts distinct critical points and includes infinite sets.

Not stated here: The cited global construction attaining the maximum number of critical points and the commenters' suggested construction of clusters along an equator.
-/

namespace OMA.S_mo_306326

open scoped BigOperators

/-- Real Euclidean three-space, with coordinates indexed by `Fin 3`. -/
abbrev Ambient := EuclideanSpace ℝ (Fin 3)

/-- The unit two-sphere in real Euclidean three-space. -/
abbrev UnitSphere : Type := Metric.sphere (0 : Ambient) 1

/-- The polynomials whose restrictions are spherical harmonics of exact degree `d`. -/
def IsSphericalHarmonicPolynomial (d : ℕ) (p : MvPolynomial (Fin 3) ℝ) : Prop :=
  p ≠ 0 ∧ p.IsHomogeneous d ∧
    (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) = 0

/-- The ambient polynomial gradient at a sphere point is normal to the tangent plane. -/
def IsCriticalPoint (p : MvPolynomial (Fin 3) ℝ) (x : UnitSphere) : Prop :=
  ∃ radial : ℝ, ∀ i : Fin 3,
    MvPolynomial.eval (fun j => (x : Ambient) j) (MvPolynomial.pderiv i p) =
      radial * (x : Ambient) i

theorem main : ∃ bound : ℕ,
    ∀ (d : ℕ) (_ : 0 < d) (p : MvPolynomial (Fin 3) ℝ)
      (_ : IsSphericalHarmonicPolynomial d p) (center : UnitSphere),
      {x : UnitSphere | InnerProductGeometry.angle (x : Ambient) (center : Ambient) <
        1 / (d : ℝ) ^ 2 ∧ IsCriticalPoint p x}.encard ≤ (bound : ENat) := by
  sorry

end OMA.S_mo_306326
