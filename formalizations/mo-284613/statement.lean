import Mathlib

/-!
# Fourier integrability without multiplier boundedness

Source: https://mathoverflow.net/questions/284613 (PhoemueX, 2017-10-28; CC BY-SA).
Credit: @Toolbloxindex

Is there some $n \in \Bbb{N}$, and a set $A \subset \Bbb{R}^n$ of finite measure such that the Fourier transform $\widehat{1_A}$ of its indicator function satisfies $\widehat{1_A} \in \bigcap_{q > 1} L^q$, but such that there is some $p \in (1,\infty)$ such that $1_A$ is not a Fourier multiplier for $L^p$, i.e., such that the map $L^p \to L^p, g \mapsto g \ast \widehat{1_A}$ is not bounded (and thus not even well-defined).

Conventions: The dimension is a natural number, and EuclideanSpace ℝ (Fin n) is ℝⁿ with its
usual Lebesgue volume. NullMeasurableSet expresses measurability for the completion of that
volume, and finite measure means volume A < ⊤. The indicator takes complex values, and 𝓕 is
Mathlib's Euclidean Fourier transform with the negative sign and the 2π convention. The
exponents q and p are real and finite, represented in MemLp and eLpNorm by ENNReal.ofReal.
Bounded convolution means that convolution using complex multiplication and Lebesgue volume
maps every Lᵖ input into Lᵖ and satisfies a uniform Lᵖ norm bound with a finite constant.
This is expressed for function representatives, with membership and norms taken almost
everywhere. For the kernels in the question, Hölder's inequality with q = p/(p−1) gives
pointwise integrability of the convolution for every Lᵖ input.

Not stated here: The general convolution counterexample, the examples and regularity
claims about domains, the comments about transference, and the Parseval frame motivation.
-/

namespace OMA.S_mo_284613

open MeasureTheory
open scoped FourierTransform Convolution ENNReal NNReal

/-- Convolution with the kernel k maps Lᵖ into itself with a uniform finite norm bound. -/
def IsBoundedConvolution {n : ℕ} (p : ℝ≥0∞) (k : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∃ C : ℝ≥0, ∀ g : EuclideanSpace ℝ (Fin n) → ℂ,
    (MemLp g p volume →
      let h := g ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] k
      MemLp h p volume ∧ eLpNorm h p volume ≤ (C : ℝ≥0∞) * eLpNorm g p volume)

theorem main :
    ∃ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))),
      NullMeasurableSet A volume ∧
      volume A < ⊤ ∧
      (let k := 𝓕 (A.indicator (fun _ => (1 : ℂ)))
       (∀ q : ℝ, (1 < q → MemLp k (ENNReal.ofReal q) volume)) ∧
       ∃ p : ℝ, 1 < p ∧ ¬ IsBoundedConvolution (ENNReal.ofReal p) k) := by
  sorry

end OMA.S_mo_284613
