import Mathlib

/-!
# A converse for approximate identities

Source: https://mathoverflow.net/questions/359854 (nickkatz2018, 2020-05-09; CC BY-SA).
Credit: @Toolbloxindex

Let a positive kernel of integral one generate an approximate identity by dilation.
Suppose the convolution of each dilated kernel with a measurable function $f$
is finite at every point and the integrated squared difference between these
convolutions and an $L^2$ function $g$ tends to zero.
Does it follow that $$g(x) = f(x) $$
almost everywhere?

Publication title: Approximate identities: a converse question

Formal reading: For every strictly positive, integrable kernel on the real line with
integral one, take any Lebesgue-measurable real-valued function whose convolution
with each positive dilation of the kernel exists at every real point. Every
square-integrable real-valued function approached by those convolutions in
integrated squared error as the scale tends to positive infinity agrees with
the original function Lebesgue-almost everywhere.

Conventions: The domain and function values are real, and the measure is Lebesgue
measure throughout. Scale is a positive real number with its inherited order,
and dilation sends the kernel $K$ to $x \mapsto s K(sx)$ at scale $s$.
Measurability uses an almost-everywhere Borel representative, as appropriate for
Lebesgue measurability. Convolution uses real multiplication and Mathlib's
pointwise integrability condition for the convolution integrand. Square
integrability uses Mathlib's $L^2$ membership predicate for functions. The
nonnegative squared error is integrated in the extended nonnegative reals,
allowing infinite error at some scales and requiring finite error eventually
through convergence to zero.

Not stated here: The optional locally integrable special case as a separate
assertion, and the comments on defining convolution for measurable functions
and on convergence for bounded distributions.
-/

namespace OMA.S_mo_359854

open Filter MeasureTheory
open scoped ENNReal

/-- Dilate a kernel at a positive scale, multiplying its height by the same scale. -/
def dilatedKernel (K : ℝ → ℝ) (s : {s : ℝ // 0 < s}) (x : ℝ) : ℝ :=
  (s : ℝ) * K ((s : ℝ) * x)

theorem main :
    ∀ K : ℝ → ℝ,
      (∀ x, 0 < K x) →
      Integrable K volume →
      ((∫ x, K x ∂volume) = 1) →
    ∀ f : ℝ → ℝ,
      AEMeasurable f volume →
      (∀ (s : {s : ℝ // 0 < s}) (x : ℝ),
        ConvolutionExistsAt (dilatedKernel K s) f x (ContinuousLinearMap.mul ℝ ℝ) volume) →
    ∀ g : ℝ → ℝ,
      MemLp g 2 volume →
      Tendsto (fun s : {s : ℝ // 0 < s} =>
        ∫⁻ x, ENNReal.ofReal
          ((convolution (dilatedKernel K s) f (ContinuousLinearMap.mul ℝ ℝ) volume x - g x) ^ 2)
          ∂volume) atTop (nhds 0) →
      (g =ᵐ[volume] f) := by
  sorry

end OMA.S_mo_359854
