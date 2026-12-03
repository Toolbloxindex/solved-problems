import Mathlib

/-!
# Hilbert transform boundedness below exponent one

Source: https://mathoverflow.net/questions/262378 (Bazin, 2017-02-16; CC BY-SA).
Credit: @Toolbloxindex

The Hilbert transform on the real line is given by the sign Fourier multiplier.
Bazin asks *are there some boundedness results of $\mathscr H$ from $L^p$ to $L^q$ for some values of $p,q\in (0,1)$?*

Conventions: The spaces are Mathlib's complex-valued `MeasureTheory.Lp` spaces on ℝ
with Lebesgue measure. The strict bounds on the extended nonnegative real exponents
select the real interval `(0, 1)`. Boundedness means a complex-linear extension to
all of `Lp` at exponent `p` with values in `Lp` at exponent `q`. One finite nonnegative
constant bounds the output `eLpNorm` by that constant times the input `eLpNorm`.
Agreement on the entire input intersection with `L²` uses almost-everywhere equality
and Mathlib's `L²` Fourier transform with forward exponential $e^{-2\pi i x\xi}$.
The multiplier is `Real.sign` coerced to ℂ. With this Fourier convention the printed
principal-value kernel has the opposite overall sign, which gives the same boundedness question.

Not stated here: The background operator identities and bounds, the principal-value
representation, and the source comments about nonexistence and interpolation.
-/

namespace OMA.S_mo_262378

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

/-- The output `v` of the sign Fourier multiplier on the `L²` input `u`. -/
def IsHilbertTransform (u v : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ᵐ ξ ∂(volume : Measure ℝ), (𝓕 v) ξ = (Real.sign ξ : ℂ) * (𝓕 u) ξ

theorem main :
    ∃ p q : ℝ≥0∞, 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧
      ∃ (T : Lp ℂ p (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ q volume) (C : ℝ≥0),
        (∀ u : Lp ℂ p volume,
          eLpNorm (T u : ℝ → ℂ) q volume ≤ (C : ℝ≥0∞) * eLpNorm (u : ℝ → ℂ) p volume) ∧
        (∀ (u : Lp ℂ 2 volume) (hu : MemLp (u : ℝ → ℂ) p volume),
          ∃ v : Lp ℂ 2 volume,
            IsHilbertTransform u v ∧ (T (hu.toLp (u : ℝ → ℂ)) : ℝ → ℂ) =ᵐ[volume] (v : ℝ → ℂ)) := by
  sorry

end OMA.S_mo_262378
