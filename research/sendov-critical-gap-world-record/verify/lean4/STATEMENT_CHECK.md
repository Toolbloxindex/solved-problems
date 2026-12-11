# Statement Check: Quantitative Sendov Critical-Gap Bounds and Single-Arc Dual Barrier (`SendovGap`)

Target: Theorem 1 (Parts 1 to 4) and Lemmas 2.1 to 2.7, 3.1, 4.1, 4.2 of *"Quantitative Sendov Critical-Gap Bounds: Exact Rouche-Balayage Asymptotics, Certified Finite-Degree Witnesses, and a Matching Dual Barrier"* (Tomás Correia, 2026), unconditionally disproving Miller's Conjecture 13 (`c = 0.233`) via pure-kernel Lean 4.33.1 / Mathlib proofs.

## Verbatim Lean 4 Declarations (`SendovGap`, standard axioms only)

```lean
def IsSendovPoly (n : ℕ) (a : ℝ) (p : ℂ[X]) : Prop :=
  p.Monic ∧ p.natDegree = n ∧ p.eval (a : ℂ) = 0 ∧ ∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ 1
def IsStrictSendovPoly (n : ℕ) (a : ℝ) (p : ℂ[X]) : Prop :=
  p.Monic ∧ p.natDegree = n ∧ p.eval (a : ℂ) = 0 ∧ ∀ z : ℂ, p.eval z = 0 → ‖z‖ < 1
def HasAtMostThreeCritPts (p : ℂ[X]) : Prop := (Polynomial.derivative p).roots.toFinset.card ≤ 3
noncomputable def critDist (p : ℂ[X]) (a : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ w : ℂ, (Polynomial.derivative p).eval w = 0 ∧ r = ‖w - (a : ℂ)‖}
noncomputable def sendovRadius (n : ℕ) (a : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ p : ℂ[X], IsSendovPoly n a p ∧ r = critDist p a}
noncomputable def sendovGapConst (n : ℕ) : ℝ :=
  sInf {c : ℝ | ∃ a ∈ Set.Ioo (0 : ℝ) 1, c = (1 - sendovRadius n a) / (a * (1 - a))}
noncomputable def sendovGapConst3Crit (n : ℕ) : ℝ :=
  sInf {c : ℝ | ∃ a ∈ Set.Ioo (0 : ℝ) 1, c = (1 - sendovRadius3Crit n a) / (a * (1 - a))}
def gDual (x u : ℝ) : ℝ := 8 * (1 - x) * u ^ 2 - 4 * (1 - x) * (1 + 2 * x) * u + 1
noncomputable def Phi_mu (μ : Measure ℝ) (θ : ℝ) : EReal :=
  ((-Real.cos θ - (Real.log 9 / 2) * (μ (Ioc (0 : ℝ) (1 / 2))).toReal : ℝ) : EReal) +
    ((∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos θ u ∂μ : ℝ≥0∞) : EReal)
noncomputable def t_mu (μ : Measure ℝ) : EReal := ⨆ θ ∈ Icc (0 : ℝ) Real.pi, Phi_mu μ θ
noncomputable def c_mu (μ : Measure ℝ) : ℝ := cOfT (t_mu μ)
noncomputable def c_bal : ℝ := sInf {c : ℝ | ∃ (μ : Measure ℝ), IsFiniteMeasure μ ∧ c = c_mu μ}

theorem theorem_1_part1_asymptotic_bound :
    (∀ n : ℕ, 495926561231892393 ≤ n →
      IsStrictSendovPoly n (part1Family.a n) (part1Family.p n) ∧
        critDist (part1Family.p n) (part1Family.a n) = 1 - (5909 / 1000 : ℝ) / (n : ℝ) ∧
        sendovGapConst n ≤ (29545 : ℝ) / (127912 * (1 - (255824 : ℝ) / (10000 * (n : ℝ)))) ∧
        (29545 : ℝ) / (127912 * (1 - (255824 : ℝ) / (10000 * (n : ℝ)))) < 231 / 1000) ∧
    (⨅ (n : {n : ℕ // 2 ≤ n}), (sendovGapConst n.1 : EReal)) ≤ Filter.limsup (fun n => (sendovGapConst n : EReal)) Filter.atTop ∧
    Filter.limsup (fun n => (sendovGapConst n : EReal)) Filter.atTop ≤ ((29545 / 127912 : ℝ) : EReal) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, sendovGapConst n < 29545 / 127912 + ε) ∧
    ((29545 / 127912 : ℝ) < 231 / 1000 ∧ (231 / 1000 : ℝ) < 233 / 1000 ∧ (233 / 1000 : ℝ) < 7600 / 26477)

theorem theorem_1_part2a_c30 :
    IsStrictSendovPoly 30 (45399 / 50000) p30_poly ∧ critDist p30_poly (45399 / 50000) ^ 2 = 1191828453 / 1250000000 ∧
      sendovGapConst 30 ≤ 235458217 / 835523196 ∧ (235458217 / 835523196 : ℝ) < 141 / 500 ∧ (141 / 500 : ℝ) < 7600 / 26477
theorem theorem_1_part2b_c9 :
    IsStrictSendovPoly 9 (66597 / 100000) p9_poly ∧ critDist p9_poly (66597 / 100000) ^ 2 = 8574767951 / 10000000000 ∧
      sendovGapConst 9 ≤ 739995707 / 2224539591 ∧ (739995707 / 2224539591 : ℝ) < 1 / 3

theorem theorem_1_part3_three_critical_points : -- n >= 2397560, 3 crit pts, < 2667/10000, limsup <= 31971/119878
theorem theorem_1_part4_dual_barrier :
    (∀ (μ : Measure ℝ), IsFiniteMeasure μ → (5977559 / 25977559 : ℝ) ≤ c_mu μ) ∧
    (5977559 / 25977559 : ℝ) ≤ c_bal ∧ (23 / 100 : ℝ) < 5977559 / 25977559 ∧
    c_bal ≤ 29545 / 127912 ∧ (29545 / 127912 : ℝ) - 5977559 / 25977559 < 875 / 1000000
```

## Fidelity Map to Manuscript
- **Definitions & Rouche (`Defs.lean`):** `isSendovPoly_iff_prod`, `sendov_quotient_lower_bound`, `sendovGapConst_eq_sSup_valid`, and `rouche_unitDisc_of_degree_le` (Maximum Modulus Principle on reciprocal polynomials).
- **Analytic framework & certificates (`PosDyadic.lean`, `RoucheCore.lean`, `RoucheBalayage.lean`):** Lemmas 2.1 to 2.7, zero-GCD `PosDyadic` outward rounding, 87-interval Part (1) (`refute_miller_conjecture_13`) and 26-interval Part (3) pure-kernel certificates.
- **Schur-Cohn & Dual Barrier (`SchurCohn.lean`, `DualBarrier.lean`, `Main.lean`):** Lemma 3.1 + Bareiss-divided integer Schur-Cohn tables for `p_30` and `p_9`; Lemmas 4.1, 4.2 + 18-atom / 118-interval dual barrier and 5-atom upper bracket (`master_rational_chain`, `theorem_1_sendov_critical_gap`).
