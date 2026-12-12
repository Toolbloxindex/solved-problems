module

public import SendovGap.Defs
public import SendovGap.PosDyadic
public import SendovGap.SchurCohn
public import SendovGap.RoucheCore
public import SendovGap.RoucheBalayage
public import SendovGap.DualBarrier

/-!
# Main Theorem Assembly: Quantitative Sendov Critical-Gap Bounds and Single-Arc Dual Barrier

This module assembles all four parts of Theorem 1 together with the 14-term strict rational
chain of eq. (1.8), the unconditional refutation of Miller's Conjecture 13 (`c = 0.233`), and
the certified primal-dual width `< 0.000875` on the single-arc Rouche-balayage class.
-/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial Complex Filter MeasureTheory Set

namespace SendovGap

/-- **14-term strict rational chain (eq. (1.8))**, including the certified primal-dual bracket
`5977559/25977559 ≤ c_bal ≤ 29545/127912` and primal-dual width `< 0.000875`. -/
theorem master_rational_chain :
    (23 / 100 : ℝ) < 5977559 / 25977559 ∧
    (5977559 / 25977559 : ℝ) ≤ c_bal ∧
    c_bal ≤ 29545 / 127912 ∧
    (29545 / 127912 : ℝ) < 231 / 1000 ∧
    (231 / 1000 : ℝ) < 233 / 1000 ∧
    (233 / 1000 : ℝ) < 4 / 15 ∧
    (4 / 15 : ℝ) < 31971 / 119878 ∧
    (31971 / 119878 : ℝ) < 2667 / 10000 ∧
    (2667 / 10000 : ℝ) < 235458217 / 835523196 ∧
    (235458217 / 835523196 : ℝ) < 141 / 500 ∧
    (141 / 500 : ℝ) < 7600 / 26477 ∧
    (7600 / 26477 : ℝ) < 3 / 10 ∧
    (3 / 10 : ℝ) < 739995707 / 2224539591 ∧
    (739995707 / 2224539591 : ℝ) < 1 / 3 ∧
    (29545 / 127912 : ℝ) - 5977559 / 25977559 < 875 / 1000000 := by
  have h4 := theorem_1_part4_dual_barrier
  refine ⟨by norm_num, h4.2.1, h4.2.2.2.1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, h4.2.2.2.2⟩

/-- **Theorem 1 (Quantitative Sendov critical-gap bounds and single-arc dual barrier)**:
Unified statement combining all four parts of Theorem 1 verbatim:
1. All-large-degree upper bound (`n ≥ 495926561231892393`), `inf_{n ≥ 2} c_n ≤ limsup c_n ≤ 29545/127912 < 231/1000 < 233/1000`, and unconditional refutation of `c = 0.233` (and every `c > 29545/127912`) in Miller's Conjecture 13.
2. Certified finite-degree Schur-Cohn records `c_30 ≤ 235458217/835523196 < 141/500 < 7600/26477` and `c_9 ≤ 739995707/2224539591 < 1/3`.
3. All-large-degree 3-critical-point bound (`n ≥ 2397560`, `< 2667/10000`, `limsup c_n^(3-crit) ≤ 31971/119878`, within `3 * 10^{-5}` of `4/15`).
4. Matching dual lower barrier `c_bal ≥ 5977559/25977559 > 23/100` (with matching upper bound `c_bal ≤ 29545/127912` and primal-dual width `< 0.000875`). -/
theorem theorem_1_sendov_critical_gap :
    -- Part (1): All-large-degree bound, limsup, and refutation of Miller's Conjecture 13
    ((∀ n : ℕ, 495926561231892393 ≤ n →
        IsStrictSendovPoly n (part1Family.a n) (part1Family.p n) ∧
          critDist (part1Family.p n) (part1Family.a n) = 1 - (5909 / 1000 : ℝ) / (n : ℝ) ∧
          sendovGapConst n ≤ (29545 : ℝ) / (127912 * (1 - (255824 : ℝ) / (10000 * (n : ℝ)))) ∧
          (29545 : ℝ) / (127912 * (1 - (255824 : ℝ) / (10000 * (n : ℝ)))) < 231 / 1000) ∧
      (⨅ (n : {n : ℕ // 2 ≤ n}), (sendovGapConst n.1 : EReal)) ≤
          Filter.limsup (fun n => (sendovGapConst n : EReal)) Filter.atTop ∧
      Filter.limsup (fun n => (sendovGapConst n : EReal)) Filter.atTop ≤
          ((29545 / 127912 : ℝ) : EReal) ∧
      (∀ c : ℝ, (29545 / 127912 : ℝ) < c →
        ∃ n : ℕ, 2 ≤ n ∧ ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ p : ℂ[X],
          IsStrictSendovPoly n a p ∧ 1 - c * (a * (1 - a)) < critDist p a)) ∧
    -- Part (2): Certified finite-degree Schur-Cohn records at n = 30 and n = 9
    ((IsStrictSendovPoly 30 (45399 / 50000) p30_poly ∧
        critDist p30_poly (45399 / 50000) ^ 2 = 1191828453 / 1250000000 ∧
        sendovGapConst 30 ≤ 235458217 / 835523196 ∧
        (235458217 / 835523196 : ℝ) < 141 / 500 ∧
        (141 / 500 : ℝ) < 7600 / 26477) ∧
      (IsStrictSendovPoly 9 (66597 / 100000) p9_poly ∧
        critDist p9_poly (66597 / 100000) ^ 2 = 8574767951 / 10000000000 ∧
        sendovGapConst 9 ≤ 739995707 / 2224539591 ∧
        (739995707 / 2224539591 : ℝ) < 1 / 3)) ∧
    -- Part (3): Explicit all-large-degree 3-critical-point bound
    ((∀ n : ℕ, 2397560 ≤ n →
        IsStrictSendovPoly n (part3Family.a n) (part3Family.p n) ∧
          HasAtMostThreeCritPts (part3Family.p n) ∧
          critDist (part3Family.p n) (part3Family.a n) = 1 - (31971 / 100000 : ℝ) / (n : ℝ) ∧
          sendovGapConst3Crit n ≤ (31971 : ℝ) / (119878 * (1 - (119878 : ℝ) / (100000 * (n : ℝ)))) ∧
          (31971 : ℝ) / (119878 * (1 - (119878 : ℝ) / (100000 * (n : ℝ)))) < 2667 / 10000) ∧
      Filter.limsup (fun n => (sendovGapConst3Crit n : EReal)) Filter.atTop ≤
          ((31971 / 119878 : ℝ) : EReal)) ∧
    -- Part (4): Matching dual lower barrier and primal-dual bracket on the single-arc class
    ((∀ (μ : Measure ℝ), IsFiniteMeasure μ → (5977559 / 25977559 : ℝ) ≤ c_mu μ) ∧
      (5977559 / 25977559 : ℝ) ≤ c_bal ∧
      (23 / 100 : ℝ) < 5977559 / 25977559 ∧
      c_bal ≤ 29545 / 127912 ∧
      (29545 / 127912 : ℝ) - 5977559 / 25977559 < 875 / 1000000) := by
  have h1 := theorem_1_part1_asymptotic_bound
  have hr := refute_miller_conjecture_13
  have h2a := theorem_1_part2a_c30
  have h2b := theorem_1_part2b_c9
  have h3 := theorem_1_part3_three_critical_points
  have h4 := theorem_1_part4_dual_barrier
  exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, hr.1⟩, ⟨h2a, h2b⟩, ⟨h3.1, h3.2.2.1⟩, h4⟩

end SendovGap
