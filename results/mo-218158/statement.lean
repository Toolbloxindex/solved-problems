import Mathlib

/-!
# Root Polylogarithm Dominance on the Cube-Root Ray

Source: https://mathoverflow.net/questions/218158 (Daniel Parry, 2015-09-12; CC BY-SA).
Credit: @Toolbloxindex

I am trying to prove that if $c_2\approx 1.03$ is the unique solution to $f_1(e^{\frac{2\pi i}{3}};s) = f_3(1;s)$ then for $s>c_2,$ and $r\in (0,1),$
$$
f_1(re^{\frac{2\pi i }{3}};s)>f_3(re^{\frac{2\pi i }{3}};s)
$$

Conventions: The threshold, order parameter, and radius are real, and the polylogarithm argument is complex. The series uses Mathlib's `tsum` over natural indices `n`, with source index `n + 1` and denominator given by `Real.rpow`. The threshold equation is considered for positive `s`, the domain where the defining series at `1` converges. The threshold is specified by that equation and uniqueness on this domain. The quoted decimal describes its approximate location. The index `k` is natural and takes values `1` and `3` here. The radical is the principal `Complex.cpow` with real exponent `1 / (s + 1)` cast to `ℂ`, followed by `Complex.re` and scaling by `1 / k`. The ray is given by `Complex.exp` at `2πi/3` and the radius ranges over `Set.Ioo 0 1`.

Not stated here: The motivating description of zero attractors during the deformation between partition and plane partition polynomials.
-/

namespace OMA.S_mo_218158

/-- The polylogarithm series of real order `p`, used here for `p > 1` and `‖z‖ ≤ 1`. -/
noncomputable def polylog (p : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (n + 1) / Complex.ofReal (Real.rpow ((n + 1 : ℕ) : ℝ) p)

/-- The real part of the principal polylogarithm root, scaled by the reciprocal of `k`. -/
noncomputable def rootPolylog (k : ℕ) (z : ℂ) (s : ℝ) : ℝ :=
  (1 / (k : ℝ)) * (Complex.cpow (polylog (s + 1) (z ^ k))
    (Complex.ofReal (1 / (s + 1)))).re

/-- The cube root of unity at angle `2π/3`. -/
noncomputable def cubeRootOfUnity : ℂ :=
  Complex.exp (Complex.ofReal (2 * Real.pi / 3) * Complex.I)

theorem main :
    ∀ c₂ : ℝ,
      ((0 < c₂ ∧ rootPolylog 1 cubeRootOfUnity c₂ = rootPolylog 3 1 c₂ ∧
        ∀ t : ℝ, ((0 < t ∧ rootPolylog 1 cubeRootOfUnity t = rootPolylog 3 1 t) →
          t = c₂)) →
        ∀ s : ℝ, (c₂ < s → ∀ r : ℝ, (r ∈ Set.Ioo 0 1 →
          rootPolylog 1 ((r : ℂ) * cubeRootOfUnity) s >
            rootPolylog 3 ((r : ℂ) * cubeRootOfUnity) s))) := by
  sorry

end OMA.S_mo_218158
