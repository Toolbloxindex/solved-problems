module

public import Mathlib

/-!
# No bounded Hilbert transform extension below exponent one

For exponents p and q strictly between zero and one there is no complex-linear map from Lp to Lq with a uniform norm bound that agrees almost everywhere with the Hilbert transform on the input intersection with L².

Mathematical source: https://mathoverflow.net/questions/262378
-/

@[expose] public section

namespace OMA.S_mo_262378

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

/-- The output `v` of the sign Fourier multiplier on the `L²` input `u`. -/
def IsHilbertTransform (u v : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ᵐ ξ ∂(volume : Measure ℝ), (𝓕 v) ξ = (Real.sign ξ : ℂ) * (𝓕 u) ξ

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∃ p q : ℝ≥0∞, 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧
      ∃ (T : Lp ℂ p (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ q volume) (C : ℝ≥0),
        (∀ u : Lp ℂ p volume,
          eLpNorm (T u : ℝ → ℂ) q volume ≤ (C : ℝ≥0∞) * eLpNorm (u : ℝ → ℂ) p volume) ∧
        (∀ (u : Lp ℂ 2 volume) (hu : MemLp (u : ℝ → ℂ) p volume),
          ∃ v : Lp ℂ 2 volume,
            IsHilbertTransform u v ∧ (T (hu.toLp (u : ℝ → ℂ)) : ℝ → ℂ) =ᵐ[volume] (v : ℝ → ℂ))

end OMA.S_mo_262378

theorem OMA.disproof : ¬ (@OMA.S_mo_262378.claim) := by
  sorry
