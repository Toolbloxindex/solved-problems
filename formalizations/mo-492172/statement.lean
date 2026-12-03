import Mathlib

/-!
# Bad approximate unit in the Fourier algebra

Source: https://mathoverflow.net/questions/492172 (P. P. Tuong, 2025-05-06; CC BY-SA).
Credit: @Toolbloxindex

For an arbitrary locally compact group $G$, write $A(G)$ for its Fourier algebra.
Is there necessarily a net $(u_i)$ in $A(G)$ such that for every $f\in A(G)$, the net $(u_if)$ converges weakly in $A(G)$ to $f$?

Conventions: Groups are Hausdorff with their Borel measurable structure and Mathlib's left
Haar measure. The complex Fourier algebra is formed using `Submodule.span` on the
left regular coefficients, with coefficient at $g$ given by integrating
$\xi(g^{-1}x)\overline{\eta(x)}$ for $\xi,\eta$ in Mathlib's complex $L^2$.
The Fourier-norm continuous dual consists of the complex-linear functionals bounded on
these coefficients by a common constant times the product of the $L^2$ norms.
Weak convergence uses scalar `Filter.Tendsto` against each such functional. Products are
pointwise. Nets have nonempty directed preorder indices in the group's universe and use
`Filter.atTop`. The finite sets of weak tests and a precision index fit in that universe.
The net has no boundedness hypothesis.

Not stated here: The comments on the open status, including for $SL(3,\mathbb Z)$ and
$SL(3,K)$, and the author's comment about proceeding without such a net.
-/

namespace OMA.S_mo_492172

open MeasureTheory Filter
open scoped ENNReal Topology

universe u

variable {G : Type u} [Group G] [MeasurableSpace G]

/-- A coefficient of the left regular representation when the measure is left Haar. -/
noncomputable def fourierCoefficient (μ : Measure G) (ξ η : Lp ℂ 2 μ) : G → ℂ :=
  fun g => ∫ x, ξ (g⁻¹ * x) * star (η x) ∂μ

/-- The submodule spanned by the coefficients of the left regular representation. -/
noncomputable def fourierAlgebra (μ : Measure G) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range fun p : Lp ℂ 2 μ × Lp ℂ 2 μ =>
    fourierCoefficient μ p.1 p.2)

/-- A regular coefficient viewed as an element of the Fourier algebra. -/
noncomputable def coefficientInAlgebra (μ : Measure G) (ξ η : Lp ℂ 2 μ) :
    fourierAlgebra μ :=
  ⟨fourierCoefficient μ ξ η, Submodule.subset_span (Set.mem_range_self (ξ, η))⟩

/-- Continuity of a complex-linear functional for the Fourier algebra norm. -/
def IsFourierContinuous (μ : Measure G) (φ : fourierAlgebra μ →ₗ[ℂ] ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ η : Lp ℂ 2 μ,
    ‖φ (coefficientInAlgebra μ ξ η)‖ ≤ C * (‖ξ‖ * ‖η‖)

/-- An ambient function net taking values in the Fourier algebra and converging
against every Fourier-norm continuous linear functional. -/
def WeaklyConverges {ι : Type u} [Preorder ι] (μ : Measure G)
    (v : ι → G → ℂ) (f : fourierAlgebra μ) : Prop :=
  ∃ a : ι → fourierAlgebra μ,
    (∀ i, (a i : G → ℂ) = v i) ∧
      ∀ φ : fourierAlgebra μ →ₗ[ℂ] ℂ,
        (IsFourierContinuous μ φ → Tendsto (fun i => φ (a i)) atTop (𝓝 (φ f)))

theorem main :
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G],
      let μ : Measure G := Measure.haar
      ∃ (ι : Type u) (order : Preorder ι),
        letI := order
        Nonempty ι ∧ IsDirectedOrder ι ∧
          ∃ a : ι → fourierAlgebra μ,
            ∀ f : fourierAlgebra μ,
              WeaklyConverges μ (fun i => (a i : G → ℂ) * (f : G → ℂ)) f := by
  sorry

end OMA.S_mo_492172
