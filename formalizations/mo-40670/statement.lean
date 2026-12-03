import Mathlib

/-!
# Solvability of a non-elliptic PDE on compact complex surfaces

Source: https://mathoverflow.net/questions/40670 (Vamsi, 2010-09-30; CC BY-SA).
Credit: @Toolbloxindex

I wish to know if this PDE can be solved (for a real smooth function $\rho$) on a compact complex surface X :
$\bar{\partial}\partial \rho \wedge \bar{\partial}\partial \rho + \bar{\partial}\partial \rho \wedge \bar{\partial}\partial \sigma + \bar{\partial}\partial \sigma \wedge \bar{\partial}\partial \sigma = 0$ where $\sigma$ is a given smooth real function on X.

Conventions: X is nonempty and uses Mathlib's CompactSpace and T2Space, with
ChartedSpace model Fin 2 → ℂ and IsManifold at complex analytic order ω. Charts
take values in open sets with no boundary. Disconnected surfaces are allowed.
Real smoothness is ContMDiff of order ∞ using the same charts over ℝ. In the
preferred chart at each point, two applications of fderiv over ℝ give the Hessian.
The mixed Dolbeault derivative is represented by a 2-by-2 complex Matrix using
unscaled Wirtinger derivatives and the basis ordered with the barred differential
first. The wedge equation sets the sum of its three coefficients in the
corresponding top-degree basis equal to zero.

Not stated here: The real-analytic case mentioned on ℂ², the observation about the
linearisation, and the motivation involving Chern character forms.
-/

namespace OMA.S_mo_40670

open scoped Manifold ContDiff

universe u

/-- The coefficient matrix of the mixed Dolbeault derivative in complex coordinates.
Entry i, j multiplies the wedge of the barred j differential with the i differential. -/
noncomputable def dolbeaultMatrix (f : (Fin 2 → ℂ) → ℝ) (z : Fin 2 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    let x (k : Fin 2) : Fin 2 → ℂ := Pi.single k 1
    let y (k : Fin 2) : Fin 2 → ℂ := Pi.single k Complex.I
    let hessian := fderiv ℝ (fderiv ℝ f) z
    let h (v w : Fin 2 → ℂ) : ℂ := Complex.ofReal (hessian v w)
    h (x j) (x i) + h (y j) (y i) +
      Complex.I * (h (y j) (x i) - h (x j) (y i))

/-- The coefficient of the wedge of two mixed forms in the volume basis ordered
as the barred 0, unbarred 0, barred 1, and unbarred 1 differentials. -/
def wedgeCoefficient {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) : R :=
  A 0 0 * B 1 1 + A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [Nonempty X] [CompactSpace X]
      [ChartedSpace (Fin 2 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω X] (σ : X → ℝ),
      (ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, ℝ) ∞ σ →
        ∃ ρ : X → ℝ,
          ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, ℝ) ∞ ρ ∧
            ∀ p : X,
              let e := chartAt (Fin 2 → ℂ) p
              let A := dolbeaultMatrix (ρ ∘ e.symm) (e p)
              let B := dolbeaultMatrix (σ ∘ e.symm) (e p)
              wedgeCoefficient A A + wedgeCoefficient A B + wedgeCoefficient B B = 0) := by
  sorry

end OMA.S_mo_40670
