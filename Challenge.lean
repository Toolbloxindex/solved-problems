module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quantitative Sendov bounds and a single-arc dual barrier

Theorem 1 of [the manuscript](https://doi.org/10.5281/zenodo.25094553)
bounds the distance from a real zero to the nearest critical point through
the gap constant `c_n`. The first result gives a counterexample to Miller's
Conjecture 13. The last concerns the separate single-arc optimization problem.
-/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial Complex Metric Set Filter

namespace SendovGap

/-- The Sendov class `S_n(a)` of monic degree-`n` complex polynomials with a zero at `a`
and all zeros in the closed unit disk `{z : ℂ | ‖z‖ ≤ 1}`. -/
def IsSendovPoly (n : ℕ) (a : ℝ) (p : ℂ[X]) : Prop :=
  p.Monic ∧ p.natDegree = n ∧ p.eval (a : ℂ) = 0 ∧ ∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ 1

/-- The strict class requires a monic polynomial of degree `n` with `p(a) = 0`
and every root in the open unit disk `‖z‖ < 1`. -/
def IsStrictSendovPoly (n : ℕ) (a : ℝ) (p : ℂ[X]) : Prop :=
  p.Monic ∧ p.natDegree = n ∧ p.eval (a : ℂ) = 0 ∧ ∀ z : ℂ, p.eval z = 0 → ‖z‖ < 1

/-- A complex polynomial has at most 3 distinct critical points. -/
def HasAtMostThreeCritPts (p : ℂ[X]) : Prop :=
  (Polynomial.derivative p).roots.toFinset.card ≤ 3

/-- Distance from a zero `a ∈ ℝ` to the nearest complex critical point of `p`. -/
noncomputable def critDist (p : ℂ[X]) (a : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ w : ℂ, (Polynomial.derivative p).eval w = 0 ∧ r = ‖w - (a : ℂ)‖}

/-- Extremal Sendov radius `r_n(a) := sup_{p ∈ S_n(a)} d(p, a)`. -/
noncomputable def sendovRadius (n : ℕ) (a : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ p : ℂ[X], IsSendovPoly n a p ∧ r = critDist p a}

/-- Extremal 3-critical-point Sendov radius `r_n^(3-crit)(a)`. -/
noncomputable def sendovRadius3Crit (n : ℕ) (a : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ p : ℂ[X], IsSendovPoly n a p ∧ HasAtMostThreeCritPts p ∧ r = critDist p a}

/-- Miller's Sendov critical-gap constant `c_n := inf_{0 < a < 1} (1 - r_n(a)) / (a (1 - a))`. -/
noncomputable def sendovGapConst (n : ℕ) : ℝ :=
  sInf {c : ℝ | ∃ a ∈ Set.Ioo (0 : ℝ) 1, c = (1 - sendovRadius n a) / (a * (1 - a))}

/-- 3-critical-point Sendov critical-gap constant `c_n^(3-crit)`. -/
noncomputable def sendovGapConst3Crit (n : ℕ) : ℝ :=
  sInf {c : ℝ | ∃ a ∈ Set.Ioo (0 : ℝ) 1, c = (1 - sendovRadius3Crit n a) / (a * (1 - a))}

section
open scoped ENNReal
open MeasureTheory

/-- Squared unit-circle modulus `|e^{2iθ} - 2u e^{iθ} + 2u|^2` at `x = cos θ` along the Sendov
boundary arc `Γ = {w ∈ D̄ : |1 - w| = 1, Im w ≥ 0}` (`r = 2u`). -/
def gDual (x u : ℝ) : ℝ :=
  8 * (1 - x) * u ^ 2 - 4 * (1 - x) * (1 + 2 * x) * u + 1

/-- Nonnegative shifted logarithmic kernel `max(0, (log 9 - log g_{cos θ}(u)) / 2)` in `ℝ≥0∞`,
taking value `⊤` whenever `g_{cos θ}(u) ≤ 0`. -/
noncomputable def dualKernelPos (θ u : ℝ) : ℝ≥0∞ :=
  if gDual (Real.cos θ) u ≤ 0 then ⊤
  else ENNReal.ofReal ((Real.log 9 - Real.log (gDual (Real.cos θ) u)) / 2)

/-- The Rouché potential `Φ_μ(θ)` from equation (1.6). Only the restriction of `μ`
to `(0, 1/2]` enters the potential. -/
noncomputable def Phi_mu (μ : Measure ℝ) (θ : ℝ) : EReal :=
  ((-Real.cos θ - (Real.log 9 / 2) * (μ (Ioc (0 : ℝ) (1 / 2))).toReal : ℝ) : EReal) +
    ((∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos θ u ∂μ : ℝ≥0∞) : EReal)

/-- Extremal potential `t(μ) := sup_{θ ∈ [0, π]} Φ_μ(θ) ∈ (-∞, +∞]`. -/
noncomputable def t_mu (μ : Measure ℝ) : EReal :=
  ⨆ (θ : ℝ) (_h : θ ∈ Icc (0 : ℝ) Real.pi), Phi_mu μ θ

/-- The map `t ↦ t / (t + 1)` extended by `⊤ ↦ 1` and `⊥ ↦ 0`. -/
noncomputable def cOfT (t : EReal) : ℝ :=
  if t = ⊤ then 1
  else if t = ⊥ then 0
  else t.toReal / (t.toReal + 1)

/-- Single-arc Rouche-balayage constant `c(μ) := t(μ) / (t(μ) + 1)` for a finite Borel measure `μ`. -/
noncomputable def c_mu (μ : Measure ℝ) : ℝ :=
  cOfT (t_mu μ)

/-- Class infimum `c_bal := inf_{μ ≥ 0} c(μ)` over all finite nonnegative Borel measures `μ`. -/
noncomputable def c_bal : ℝ :=
  sInf {c : ℝ | ∃ (μ : Measure ℝ), IsFiniteMeasure μ ∧ c = c_mu μ}

end

end SendovGap

open SendovGap

set_option warn.sorry false

/-- An upper bound in every sufficiently large degree, its limiting bound, and
a strict counterexample to the constant 0.233 in Miller's Conjecture 13. -/
theorem sendov_asymptotic_miller_disproof :
    (∀ n : ℕ, 495926561231892393 ≤ n →
      sendovGapConst n ≤ (29545 : ℝ) / (127912 * (1 - 255824 / (10000 * (n : ℝ)))) ∧
      (29545 : ℝ) / (127912 * (1 - 255824 / (10000 * (n : ℝ)))) < 231 / 1000 ∧
      (231 / 1000 : ℝ) < 233 / 1000) ∧
    Filter.limsup (fun n => (sendovGapConst n : EReal)) Filter.atTop ≤
      ((29545 / 127912 : ℝ) : EReal) ∧
    ∃ n : ℕ, 2 ≤ n ∧ ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ p : ℂ[X],
      IsStrictSendovPoly n a p ∧ 1 - (233 / 1000 : ℝ) * (a * (1 - a)) < critDist p a := by sorry

/-- A degree-30 polynomial with all roots in the open unit disk certifies the bound. -/
theorem sendov_c30_record :
    sendovGapConst 30 ≤ 235458217 / 835523196 ∧
    (235458217 / 835523196 : ℝ) < 141 / 500 ∧
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ p : ℂ[X], IsStrictSendovPoly 30 a p ∧
      a = 45399 / 50000 ∧ critDist p a ^ 2 = 1191828453 / 1250000000 ∧
      (1 - critDist p a) / (a * (1 - a)) ≤ 235458217 / 835523196 := by sorry

/-- A degree-9 polynomial with all roots in the open unit disk certifies the bound. -/
theorem sendov_c9_record :
    sendovGapConst 9 ≤ 739995707 / 2224539591 ∧
    (739995707 / 2224539591 : ℝ) < 1 / 3 ∧
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ p : ℂ[X], IsStrictSendovPoly 9 a p ∧
      a = 66597 / 100000 ∧ critDist p a ^ 2 = 8574767951 / 10000000000 ∧
      (1 - critDist p a) / (a * (1 - a)) ≤ 739995707 / 2224539591 := by sorry

/-- Uniform and limiting bounds for polynomials with at most three distinct critical points. -/
theorem sendov_three_crit_pts :
    (∀ n : ℕ, 2397560 ≤ n → sendovGapConst3Crit n < 2667 / 10000) ∧
    Filter.limsup (fun n => (sendovGapConst3Crit n : EReal)) Filter.atTop ≤
      ((31971 / 119878 : ℝ) : EReal) := by sorry

/-- The lower and upper bounds for the single-arc class differ by less than 0.000875. -/
theorem sendov_dual_barrier :
    (23 / 100 : ℝ) < 5977559 / 25977559 ∧
    (5977559 / 25977559 : ℝ) ≤ c_bal ∧
    c_bal ≤ 29545 / 127912 ∧
    (29545 / 127912 : ℝ) - 5977559 / 25977559 < 875 / 1000000 := by sorry
