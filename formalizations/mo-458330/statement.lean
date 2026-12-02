import Mathlib

/-!
# Time derivative of the squared spatial L² norm

Source: https://mathoverflow.net/questions/458330 (Isaac, 2023-11-13; CC BY-SA).
Credit: @Toolbloxindex

For finite exponents 1 < p' < 2 < p with 1/p + 1/p' = 1 and q, q' > 1 with
1/q + 1/q' > 1, assume f belongs to L^q in time with values in spatial L^p and
to W^{1,q'} in time with values in spatial L^{p'}, and its squared spatial L² norm
is absolutely continuous. The asserted a.e. identity is the one asked for below.
Then, is it true that
\begin{equation}
\frac{d}{dt}\lVert f(\cdot,t) \rVert_{L^2_x}^2= 2\int_{S^1} f(x,t) \partial_t f(x,t) dx
\end{equation}
for a.e. $t \in [0,\infty)$?

Conventions: The unit circle is `AddCircle` of period 2π with its arc-length measure.
Time is real with Lebesgue measure restricted to [0,∞), and the values of real-time
extensions at negative times are immaterial. The four exponents are real and their
`ENNReal.ofReal` images are used for `Lp` and `MemLp`. Mixed Bochner spaces are
expressed by time-dependent spatial `Lp` classes agreeing almost everywhere with
the spatial sections for almost every time. The weak derivative is tested by
smooth functions compactly supported in (0,∞), with the integration-by-parts
identity in spatial L^{p'}. Absolute continuity uses a single ε–δ condition
over finite families of disjoint time intervals in the half-line. The squared norm
is the integral of the square of each L² section. `HasDerivWithinAt` expresses
the a.e. derivative identity on [0,∞).

Not stated here: The variant with p' ≥ 2 and the answer's claims about dropping
absolute continuity and global time integrability.
-/

namespace OMA.S_mo_458330

open MeasureTheory Set
open scoped ENNReal

/-- The angular model of the unit circle, with angles identified modulo 2π. -/
abbrev SpatialCircle := AddCircle (2 * Real.pi)

/-- Arc-length measure on the unit circle. -/
noncomputable def spatialMeasure : Measure SpatialCircle :=
  letI : Fact (0 < (2 * Real.pi : ℝ)) := ⟨mul_pos two_pos Real.pi_pos⟩
  volume

/-- Lebesgue measure restricted to the nonnegative time axis. -/
noncomputable def timeMeasure : Measure ℝ := volume.restrict (Ici 0)

/-- A time-integrable family of spatial classes representing the given slices. -/
def IsBochnerRepresentative (f : SpatialCircle → ℝ → ℝ) {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (q : ℝ≥0∞) (F : ℝ → Lp ℝ r spatialMeasure) : Prop :=
  MemLp F q timeMeasure ∧
    ∀ᵐ t ∂timeMeasure, (fun x => f x t) =ᵐ[spatialMeasure] (F t : SpatialCircle → ℝ)

/-- The weak time derivative identity in a real normed space, tested in the open
positive-time interval. Both test integrands must be Bochner integrable. -/
def HasWeakTimeDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : ℝ → E) : Prop :=
  ∀ φ : ℝ → ℝ, ((ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioi 0) →
    (Integrable (fun t => deriv φ t • F t) timeMeasure ∧
      Integrable (fun t => φ t • G t) timeMeasure ∧
      (∫ t, deriv φ t • F t ∂timeMeasure) = -(∫ t, φ t • G t ∂timeMeasure)))

/-- Absolute continuity on the half-line, with one modulus for all finite
families of intervals with pairwise disjoint interiors. -/
def AbsolutelyContinuousOnHalfLine (u : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, (0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (a b : Fin n → ℝ),
        (((∀ i, 0 ≤ a i ∧ a i ≤ b i) ∧
          Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) ∧
          (∑ i, (b i - a i)) < δ) →
          (∑ i, |u (b i) - u (a i)|) < ε))

/-- The square of the spatial L² norm at time t, evaluated on L² sections. -/
noncomputable def energy (f : SpatialCircle → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (f x t) ^ 2 ∂spatialMeasure

theorem main :
    ∀ (f : SpatialCircle → ℝ → ℝ) (p p' q q' : ℝ)
      (hp' : 1 < p') (_ : p' < 2) (hp : 2 < p)
      (_ : 1 / p + 1 / p' = 1) (_ : 1 < q) (_ : 1 < q')
      (_ : 1 / q + 1 / q' > 1),
      letI : Fact (1 ≤ ENNReal.ofReal p) :=
        ⟨ENNReal.one_le_ofReal.mpr (le_trans (one_le_two : (1 : ℝ) ≤ 2) hp.le)⟩
      letI : Fact (1 ≤ ENNReal.ofReal p') := ⟨ENNReal.one_le_ofReal.mpr hp'.le⟩
      ∀ (g : SpatialCircle → ℝ → ℝ),
        ((∃ F : ℝ → Lp ℝ (ENNReal.ofReal p) spatialMeasure,
            IsBochnerRepresentative f (ENNReal.ofReal q) F) →
          (∃ F G : ℝ → Lp ℝ (ENNReal.ofReal p') spatialMeasure,
            IsBochnerRepresentative f (ENNReal.ofReal q') F ∧
            IsBochnerRepresentative g (ENNReal.ofReal q') G ∧
            HasWeakTimeDerivative F G) →
          ((∀ t ∈ Ici (0 : ℝ), MemLp (fun x => f x t) 2 spatialMeasure) ∧
            AbsolutelyContinuousOnHalfLine (energy f)) →
          ∀ᵐ t ∂timeMeasure,
            HasDerivWithinAt (energy f)
              (2 * (∫ x, f x t * g x t ∂spatialMeasure)) (Ici 0) t) := by
  sorry

end OMA.S_mo_458330
