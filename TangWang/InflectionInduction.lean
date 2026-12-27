module

public import TangWang.PositiveChain

/-!
# InflectionInduction: Third-Order Inflection Sign Theorem (Lemma 2)

This module formalizes Section 3 (Lemma 2) of `ALL-ODD-ORDERS.md`:
for every odd `n ≥ 3`, every positive `P : ChainParams n`, and every `t₀ ∈ P.domChain`,
if `G''(t₀) = 0` then `G'''(t₀) > 0`, where `G = P.terminalLoss`.

Structure:
1. Pure algebraic induction on normalized third-order Taylor invariants `(a, b, v, j)`
   and polynomial expressions `T, E₀, E₁, F₀, F₁`, matching the eight exact identities
   and case analysis of `ALL-ODD-ORDERS.md` Section 3.
2. Rescaled functions `Z_i(s)` and `K_i(s)` around an arbitrary anchor `t₀ ∈ P.domChain`,
   proving `HasDeriv3On` (reusing `HasDeriv3On` and `hasDeriv3On_mul` from `CrntCore.lean`),
   exact 3rd-order Taylor jet recurrence, and exact chain-rule relation to `G', G'', G'''`.
3. `terminalLoss_third_deriv_pos_of_second_deriv_zero`: Lemma 2 for all odd `n ≥ 3`.
-/

@[expose] public section

namespace TangWang

/-! ## 1. Pure Algebraic Cone Invariants and Step Lemma -/

namespace InflectionAlg

/-- Polynomial invariant `T = v - 2 a^2 + a`. -/
def TExpr (a v : ℝ) : ℝ := v - 2 * a ^ 2 + a

/-- Polynomial invariant `E₀ = j + b (1 - a - b)` on `b ≥ 0`. -/
def E0Expr (a b j : ℝ) : ℝ := j + b * (1 - a - b)

/-- Polynomial invariant `E₁ = (1 - a) j + b (v + 1 - 2 a)` on `b ≥ 0`. -/
def E1Expr (a b v j : ℝ) : ℝ := (1 - a) * j + b * (v + 1 - 2 * a)

/-- Polynomial invariant `F₀ = j - b (a + b)` on `b ≤ 0`. -/
def F0Expr (a b j : ℝ) : ℝ := j - b * (a + b)

/-- Polynomial invariant `F₁ = a j - b v` on `b ≤ 0`. -/
def F1Expr (a b v j : ℝ) : ℝ := a * j - b * v

/-- Inductive invariant at step `i`, with `strict = True` for `i ≥ 1` and `strict = False` at `i = 0`. -/
structure ConeInv (strict : Prop) (a b v j : ℝ) : Prop where
  ha_nonneg : 0 ≤ a
  ha_lt_one : a < 1
  hδ_nonneg : 0 ≤ a - b
  hδ_lt_one : a - b < 1
  hT_nonneg : 0 ≤ TExpr a v
  hT_pos : strict → 0 < TExpr a v
  hE0_nonneg : 0 ≤ b → 0 ≤ E0Expr a b j
  hE1_nonneg : 0 ≤ b → 0 ≤ E1Expr a b v j
  hE0_pos : strict → 0 ≤ b → 0 < E0Expr a b j
  hE1_pos : strict → 0 ≤ b → 0 < E1Expr a b v j
  hF0_nonneg : b ≤ 0 → 0 ≤ F0Expr a b j
  hF1_nonneg : b ≤ 0 → 0 ≤ F1Expr a b v j
  hb_pos_imp_strict : 0 < b → strict

lemma coneInv_base : ConeInv False 0 0 0 0 where
  ha_nonneg := le_rfl
  ha_lt_one := zero_lt_one
  hδ_nonneg := by norm_num
  hδ_lt_one := by norm_num
  hT_nonneg := by norm_num [TExpr]
  hT_pos := False.elim
  hE0_nonneg := fun _ => by norm_num [E0Expr]
  hE1_nonneg := fun _ => by norm_num [E1Expr]
  hE0_pos := fun h => h.elim
  hE1_pos := fun h => h.elim
  hF0_nonneg := fun _ => by norm_num [F0Expr]
  hF1_nonneg := fun _ => by norm_num [F1Expr]
  hb_pos_imp_strict := fun h => by linarith

/-- Exact concave combination identity for `E₀` along a fixed-`(A, V)` segment. -/
private lemma E0Expr_convex (A V b₁ j₁ b₂ j₂ θ : ℝ) :
    let _ := V
    E0Expr A ((1 - θ) * b₁ + θ * b₂) ((1 - θ) * j₁ + θ * j₂) =
      (1 - θ) * E0Expr A b₁ j₁ + θ * E0Expr A b₂ j₂ + θ * (1 - θ) * (b₁ - b₂) ^ 2 := by
  dsimp only [E0Expr]
  ring

/-- Exact concave combination identity for `F₀` along a fixed-`(A, V)` segment. -/
private lemma F0Expr_convex (A b₁ j₁ b₂ j₂ θ : ℝ) :
    F0Expr A ((1 - θ) * b₁ + θ * b₂) ((1 - θ) * j₁ + θ * j₂) =
      (1 - θ) * F0Expr A b₁ j₁ + θ * F0Expr A b₂ j₂ + θ * (1 - θ) * (b₁ - b₂) ^ 2 := by
  dsimp only [F0Expr]
  ring

/-- Exact affine combination identity for `E₁` along a fixed-`(A, V)` segment. -/
private lemma E1Expr_affine (A V b₁ j₁ b₂ j₂ θ : ℝ) :
    E1Expr A ((1 - θ) * b₁ + θ * b₂) V ((1 - θ) * j₁ + θ * j₂) =
      (1 - θ) * E1Expr A b₁ V j₁ + θ * E1Expr A b₂ V j₂ := by
  dsimp only [E1Expr]
  ring

/-- Exact affine combination identity for `F₁` along a fixed-`(A, V)` segment. -/
private lemma F1Expr_affine (A V b₁ j₁ b₂ j₂ θ : ℝ) :
    F1Expr A ((1 - θ) * b₁ + θ * b₂) V ((1 - θ) * j₁ + θ * j₂) =
      (1 - θ) * F1Expr A b₁ V j₁ + θ * F1Expr A b₂ V j₂ := by
  dsimp only [F1Expr]
  ring

/-- Main algebraic induction step: preserves all invariants and establishes strict positivity
for `T, E₀, E₁` at the next step. -/
theorem coneInv_step {strict : Prop} {a b v j μ w : ℝ}
    (hinv : ConeInv strict a b v j)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hw0 : 0 < w) (hw1 : w < 1) :
    let M := μ * a + (1 - μ) * b
    let A := μ * (1 - M)
    let V := μ ^ 2 * (μ * v + (1 - μ) * j + 1 - M - a)
    let B := -(μ * b)
    let J := μ ^ 2 * j
    let b' := w * B + (1 - w) * A
    let j' := w * J + (1 - w) * V
    ConeInv True A b' V j' := by
  intro M A V B J b' j'
  set δ : ℝ := a - b
  have ha0 : 0 ≤ a := hinv.ha_nonneg
  have ha1 : a < 1 := hinv.ha_lt_one
  have hδ0 : 0 ≤ δ := hinv.hδ_nonneg
  have hδ1 : δ < 1 := hinv.hδ_lt_one
  -- Step 1: Bounds on `A`, `A - B`, and `A - b'`.
  have hM_eq : M = a - (1 - μ) * δ := by
    dsimp only [M, δ]; ring
  have h1mM_pos : 0 < 1 - M := by
    rw [hM_eq]
    have hprod : 0 ≤ (1 - μ) * δ := mul_nonneg (by linarith) hδ0
    linarith
  have hA_pos : 0 < A := mul_pos hμ0 h1mM_pos
  have hA_lt_one : A < 1 := by
    have hdiff : 1 - A = (1 - μ) ^ 2 + μ * a + μ * (1 - μ) * (1 - δ) := by
      dsimp only [A, M, δ]; ring
    have h1 : 0 < (1 - μ) ^ 2 := sq_pos_of_pos (by linarith)
    have h2 : 0 ≤ μ * a := mul_nonneg hμ0.le ha0
    have h3 : 0 < μ * (1 - μ) * (1 - δ) := by
      have : 0 < 1 - μ := by linarith
      have : 0 < 1 - δ := by linarith
      positivity
    linarith
  have hAB_eq : A - B = μ * (1 - μ * δ) := by
    dsimp only [A, B, M, δ]; ring
  have hμδ_lt_one : μ * δ < 1 := by
    have h1 : μ * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hμ1.le hδ0
    linarith
  have h1mμδ_pos : 0 < 1 - μ * δ := by linarith
  have hAB_pos : 0 < A - B := by
    rw [hAB_eq]
    exact mul_pos hμ0 h1mμδ_pos
  have hAB_lt_one : A - B < 1 := by
    rw [hAB_eq]
    have h1 : 1 - μ * δ ≤ 1 := by
      have : 0 ≤ μ * δ := mul_nonneg hμ0.le hδ0
      linarith
    have h2 : μ * (1 - μ * δ) ≤ μ * 1 := mul_le_mul_of_nonneg_left h1 hμ0.le
    linarith
  have hδ'_eq : A - b' = w * (A - B) := by
    dsimp only [b']; ring
  have hδ'_nonneg : 0 ≤ A - b' := by
    rw [hδ'_eq]; exact mul_nonneg hw0.le hAB_pos.le
  have hδ'_lt_one : A - b' < 1 := by
    rw [hδ'_eq]
    have h1 : w * (A - B) ≤ w * 1 := mul_le_mul_of_nonneg_left hAB_lt_one.le hw0.le
    linarith
  -- Step 2: Strict positivity of `T' = V - 2 A^2 + A`.
  have hT'_pos : 0 < TExpr A V := by
    set rem : ℝ := 1 - a + (1 - 2 * μ) * δ + 2 * μ ^ 2 * δ ^ 2 + μ * (j - 2 * b ^ 2 + b)
    have hid2 : TExpr A V = μ ^ 3 * TExpr a v + μ * (1 - μ) * rem := by
      dsimp only [TExpr, A, V, M, δ, rem]; ring
    have hrem_pos : 0 < rem := by
      rcases le_or_gt 0 b with hb | hb
      · have hE0 : 0 ≤ E0Expr a b j := hinv.hE0_nonneg hb
        have hid3 : rem - μ * E0Expr a b j =
            (1 - a) * (1 - μ * δ) + (1 - μ) * δ + μ * (2 * μ - 1) * δ ^ 2 := by
          dsimp only [rem, E0Expr, δ]; ring
        have hterm1 : 0 < (1 - a) * (1 - μ * δ) := mul_pos (by linarith) h1mμδ_pos
        have hterm23 : 0 ≤ (1 - μ) * δ + μ * (2 * μ - 1) * δ ^ 2 := by
          rcases le_or_gt (1 / 2 : ℝ) μ with hμ_half | hμ_half
          · have : 0 ≤ 2 * μ - 1 := by linarith
            have : 0 ≤ 1 - μ := by linarith
            positivity
          · have hfac : 0 < 1 - μ + μ * (2 * μ - 1) * δ := by
              have h1 : 0 < 1 - 2 * μ := by linarith
              have h2 : μ * (1 - 2 * μ) * δ ≤ μ * (1 - 2 * μ) * 1 :=
                mul_le_mul_of_nonneg_left hδ1.le (mul_pos hμ0 h1).le
              have h3 : 1 - μ + μ * (2 * μ - 1) * δ =
                  1 - μ - μ * (1 - 2 * μ) * δ := by ring
              have h4 : 1 - μ - μ * (1 - 2 * μ) * 1 = (1 - μ) ^ 2 + μ ^ 2 := by ring
              have h5 : 0 < (1 - μ) ^ 2 + μ ^ 2 := by positivity
              linarith
            have hfac_eq : (1 - μ) * δ + μ * (2 * μ - 1) * δ ^ 2 =
                δ * (1 - μ + μ * (2 * μ - 1) * δ) := by ring
            rw [hfac_eq]
            exact mul_nonneg hδ0 hfac.le
        have hμE0 : 0 ≤ μ * E0Expr a b j := mul_nonneg hμ0.le hE0
        linarith
      · have hF0 : 0 ≤ F0Expr a b j := hinv.hF0_nonneg hb.le
        have hid4 : rem - μ * F0Expr a b j =
            (1 - μ * δ) * (1 - (2 * μ - 1) * δ) + a * (μ - 1 + μ * δ) := by
          dsimp only [rem, F0Expr, δ]; ring
        have h1m2 : 0 < 1 - (2 * μ - 1) * δ := by
          have heq : 1 - (2 * μ - 1) * δ = (1 - μ * δ) + (1 - μ) * δ := by ring
          rw [heq]
          have : 0 ≤ (1 - μ) * δ := mul_nonneg (by linarith) hδ0
          linarith
        have hprod : 0 < (1 - μ * δ) * (1 - (2 * μ - 1) * δ) := mul_pos h1mμδ_pos h1m2
        have hbound : 0 < (1 - μ * δ) * (1 - (2 * μ - 1) * δ) + a * (μ - 1 + μ * δ) := by
          rcases le_or_gt 0 (μ - 1 + μ * δ) with hcoeff | hcoeff
          · have : 0 ≤ a * (μ - 1 + μ * δ) := mul_nonneg ha0 hcoeff
            linarith
          · have ha_mul : 1 * (μ - 1 + μ * δ) < a * (μ - 1 + μ * δ) :=
              mul_lt_mul_of_neg_right ha1 hcoeff
            have hsimp : (1 - μ * δ) * (1 - (2 * μ - 1) * δ) + (μ - 1 + μ * δ) =
                μ - (2 * μ - 1) * δ * (1 - μ * δ) := by ring
            have hnn : 0 < μ - (2 * μ - 1) * δ * (1 - μ * δ) := by
              rcases le_or_gt (1 / 2 : ℝ) μ with hμ_half | hμ_half
              · have h1 : 0 ≤ 2 * μ - 1 := by linarith
                have h1mμδ_le : 1 - μ * δ ≤ 1 := by
                  have : 0 ≤ μ * δ := mul_nonneg hμ0.le hδ0
                  linarith
                have h2 : δ * (1 - μ * δ) ≤ 1 := by
                  have h2a : δ * (1 - μ * δ) ≤ δ * 1 := mul_le_mul_of_nonneg_left h1mμδ_le hδ0
                  linarith
                have h3 : (2 * μ - 1) * (δ * (1 - μ * δ)) ≤ (2 * μ - 1) * 1 :=
                  mul_le_mul_of_nonneg_left h2 h1
                have hassoc : (2 * μ - 1) * δ * (1 - μ * δ) = (2 * μ - 1) * (δ * (1 - μ * δ)) := by
                  ring
                linarith
              · have h1 : 0 < 1 - 2 * μ := by linarith
                have h2 : 0 ≤ (1 - 2 * μ) * δ * (1 - μ * δ) := by
                  have := h1mμδ_pos.le
                  positivity
                have h3 : μ - (2 * μ - 1) * δ * (1 - μ * δ) =
                    μ + (1 - 2 * μ) * δ * (1 - μ * δ) := by ring
                linarith
            linarith
        have hμF0 : 0 ≤ μ * F0Expr a b j := mul_nonneg hμ0.le hF0
        linarith
    rw [hid2]
    have h1 : 0 ≤ μ ^ 3 * TExpr a v := mul_nonneg (pow_nonneg hμ0.le 3) hinv.hT_nonneg
    have h2 : 0 < μ * (1 - μ) * rem := by
      have : 0 < 1 - μ := by linarith
      positivity
    linarith
  -- Endpoint `(A, V)` values of `E₀` and `E₁`.
  have hE0_AV : E0Expr A A V = TExpr A V := by dsimp only [E0Expr, TExpr]; ring
  have hE1_AV : E1Expr A A V V = TExpr A V := by dsimp only [E1Expr, TExpr]; ring
  -- Step 3: Mixing inequalities by sign of `b` (hence sign of `B = -μ * b`).
  have hmix :
      (0 ≤ b' → 0 < E0Expr A b' j' ∧ 0 < E1Expr A b' V j') ∧
      (b' ≤ 0 → 0 ≤ F0Expr A b' j' ∧ 0 ≤ F1Expr A b' V j') := by
    rcases le_or_gt b 0 with hb_le | hb_pos
    · -- `b ≤ 0`, so `B = -μ * b ≥ 0`, hence `b' = w * B + (1 - w) * A > 0`.
      have hB_nonneg : 0 ≤ B := by
        dsimp only [B]
        have : μ * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ0.le hb_le
        linarith
      have hb'_pos : 0 < b' := by
        dsimp only [b']
        have h1 : 0 ≤ w * B := mul_nonneg hw0.le hB_nonneg
        have h2 : 0 < (1 - w) * A := mul_pos (by linarith) hA_pos
        linarith
      -- Provisional inequalities `E0Expr A B J ≥ 0` and `E1Expr A B V J ≥ 0`.
      set Cμ : ℝ := 1 - μ + μ ^ 2 * a + μ * (2 - μ) * b
      have hC_diff : Cμ - μ * (a + b) = (1 - μ) * (1 - μ * δ) := by
        dsimp only [Cμ, δ]; ring
      have hC_diff_pos : 0 < Cμ - μ * (a + b) := by
        rw [hC_diff]; exact mul_pos (by linarith) h1mμδ_pos
      have hjC_nonneg : 0 ≤ μ * j - b * Cμ := by
        have heq : μ * j - b * Cμ = μ * F0Expr a b j + (-b) * (Cμ - μ * (a + b)) := by
          dsimp only [F0Expr]; ring
        rw [heq]
        have h1 : 0 ≤ μ * F0Expr a b j := mul_nonneg hμ0.le (hinv.hF0_nonneg hb_le)
        have h2 : 0 ≤ (-b) * (Cμ - μ * (a + b)) := mul_nonneg (by linarith) hC_diff_pos.le
        linarith
      have hid7 : E0Expr A B J = μ * (μ * j - b * Cμ) := by
        dsimp only [E0Expr, A, B, J, M, Cμ]; ring
      have hid8 : E1Expr A B V J = μ ^ 4 * F1Expr a b v j + μ * (1 - μ) * (μ * j - b * Cμ) := by
        dsimp only [E1Expr, F1Expr, A, B, V, J, M, Cμ]; ring
      have hE0_B : 0 ≤ E0Expr A B J := by rw [hid7]; exact mul_nonneg hμ0.le hjC_nonneg
      have hE1_B : 0 ≤ E1Expr A B V J := by
        rw [hid8]
        have h1 : 0 ≤ μ ^ 4 * F1Expr a b v j := mul_nonneg (pow_nonneg hμ0.le 4) (hinv.hF1_nonneg hb_le)
        have h2 : 0 ≤ μ * (1 - μ) * (μ * j - b * Cμ) := by
          have : 0 ≤ 1 - μ := by linarith
          positivity
        linarith
      -- Convex combination on `[(B, J), (A, V)]` with parameter `θ = 1 - w ∈ (0, 1)`.
      have hb'_comb : b' = (1 - (1 - w)) * B + (1 - w) * A := by dsimp only [b']; ring
      have hj'_comb : j' = (1 - (1 - w)) * J + (1 - w) * V := by dsimp only [j']; ring
      refine ⟨fun _ => ⟨?_, ?_⟩, fun hle => by linarith⟩
      · rw [hb'_comb, hj'_comb, E0Expr_convex A V B J A V (1 - w), hE0_AV]
        have h1 : 0 ≤ (1 - (1 - w)) * E0Expr A B J := mul_nonneg (by linarith) hE0_B
        have h2 : 0 < (1 - w) * TExpr A V := mul_pos (by linarith) hT'_pos
        have h3 : 0 ≤ (1 - w) * (1 - (1 - w)) * (B - A) ^ 2 := by
          have : 0 ≤ 1 - w := by linarith
          have : 0 ≤ 1 - (1 - w) := by linarith
          positivity
        linarith
      · rw [hb'_comb, hj'_comb, E1Expr_affine A V B J A V (1 - w), hE1_AV]
        have h1 : 0 ≤ (1 - (1 - w)) * E1Expr A B V J := mul_nonneg (by linarith) hE1_B
        have h2 : 0 < (1 - w) * TExpr A V := mul_pos (by linarith) hT'_pos
        linarith
    · -- `b > 0`, so `strict` holds, `B = -μ * b < 0`, and `F₁(A, B, V, J) > 0`.
      have hstrict : strict := hinv.hb_pos_imp_strict hb_pos
      have hE0_pos : 0 < E0Expr a b j := hinv.hE0_pos hstrict hb_pos.le
      have hE1_pos : 0 < E1Expr a b v j := hinv.hE1_pos hstrict hb_pos.le
      have hB_neg : B < 0 := by
        dsimp only [B]
        have : 0 < μ * b := mul_pos hμ0 hb_pos
        linarith
      have hid5 : F0Expr A B J = μ ^ 2 * (E0Expr a b j + b * (1 - μ) * δ) := by
        dsimp only [F0Expr, E0Expr, A, B, J, M, δ]; ring
      have hid6 : F1Expr A B V J = μ ^ 3 * ((1 - μ) * E0Expr a b j + μ * E1Expr a b v j) := by
        dsimp only [F1Expr, E0Expr, E1Expr, A, B, V, J, M]; ring
      have hF0_B : 0 < F0Expr A B J := by
        rw [hid5]
        have h1 : 0 ≤ b * (1 - μ) * δ := by
          have : 0 ≤ 1 - μ := by linarith
          positivity
        exact mul_pos (sq_pos_of_pos hμ0) (by linarith)
      have hF1_B : 0 < F1Expr A B V J := by
        rw [hid6]
        have h1 : 0 < (1 - μ) * E0Expr a b j := mul_pos (by linarith) hE0_pos
        have h2 : 0 < μ * E1Expr a b v j := mul_pos hμ0 hE1_pos
        exact mul_pos (pow_pos hμ0 3) (by linarith)
      -- Crossing height `j₀ = F₁(A, B, V, J) / (A - B) > 0` at `b = 0`.
      set j₀ : ℝ := F1Expr A B V J / (A - B)
      have hj₀_pos : 0 < j₀ := div_pos hF1_B hAB_pos
      have hE0_0 : E0Expr A 0 j₀ = j₀ := by dsimp only [E0Expr]; ring
      have hE1_0 : E1Expr A 0 V j₀ = (1 - A) * j₀ := by dsimp only [E1Expr]; ring
      have hF0_0 : F0Expr A 0 j₀ = j₀ := by dsimp only [F0Expr]; ring
      have hF1_0 : F1Expr A 0 V j₀ = A * j₀ := by dsimp only [F1Expr]; ring
      constructor
      · -- Subsegment `b' ≥ 0`: convex combination of `(0, j₀)` and `(A, V)` with `θ = b' / A`.
        intro hb'_ge
        set θ : ℝ := b' / A
        have hθ0 : 0 ≤ θ := div_nonneg hb'_ge hA_pos.le
        have h1mθ : 1 - θ = w * (A - B) / A := by
          dsimp only [θ, b']; field_simp [hA_pos.ne']; ring
        have h1mθ_pos : 0 < 1 - θ := by
          rw [h1mθ]; exact div_pos (mul_pos hw0 hAB_pos) hA_pos
        have hb'_comb : b' = (1 - θ) * 0 + θ * A := by
          dsimp only [θ]; field_simp [hA_pos.ne']; ring
        have hj'_comb : j' = (1 - θ) * j₀ + θ * V := by
          dsimp only [θ, j₀, F1Expr, b', j']
          field_simp [hA_pos.ne', hAB_pos.ne']
          ring
        constructor
        · rw [hb'_comb, hj'_comb, E0Expr_convex A V 0 j₀ A V θ, hE0_0, hE0_AV]
          have h1 : 0 < (1 - θ) * j₀ := mul_pos h1mθ_pos hj₀_pos
          have h2 : 0 ≤ θ * TExpr A V := mul_nonneg hθ0 hT'_pos.le
          have h3 : 0 ≤ θ * (1 - θ) * (0 - A) ^ 2 := by positivity
          linarith
        · rw [hb'_comb, hj'_comb, E1Expr_affine A V 0 j₀ A V θ, hE1_0, hE1_AV]
          have h1 : 0 < (1 - θ) * ((1 - A) * j₀) :=
            mul_pos h1mθ_pos (mul_pos (by linarith) hj₀_pos)
          have h2 : 0 ≤ θ * TExpr A V := mul_nonneg hθ0 hT'_pos.le
          linarith
      · -- Subsegment `b' ≤ 0`: convex combination of `(B, J)` and `(0, j₀)` with `θ = (b' - B) / (-B)`.
        intro hb'_le
        set θ : ℝ := (b' - B) / (-B)
        have hnegB_pos : 0 < -B := by linarith
        have hθ_eq : θ = (1 - w) * (A - B) / (-B) := by
          dsimp only [θ, b']; field_simp [hnegB_pos.ne']; ring
        have hθ_pos : 0 < θ := by
          rw [hθ_eq]; exact div_pos (mul_pos (by linarith) hAB_pos) hnegB_pos
        have h1mθ_eq : 1 - θ = b' / B := by
          dsimp only [θ]; field_simp [hB_neg.ne, hnegB_pos.ne']; ring
        have h1mθ_nonneg : 0 ≤ 1 - θ := by
          rw [h1mθ_eq]; exact div_nonneg_of_nonpos hb'_le hB_neg.le
        have hb'_comb : b' = (1 - θ) * B + θ * 0 := by
          rw [h1mθ_eq]; field_simp [hB_neg.ne]; ring
        have hj'_comb : j' = (1 - θ) * J + θ * j₀ := by
          rw [h1mθ_eq, hθ_eq]
          dsimp only [j₀, F1Expr, b', j']
          field_simp [hB_neg.ne, hnegB_pos.ne', hAB_pos.ne']
          ring
        constructor
        · rw [hb'_comb, hj'_comb, F0Expr_convex A B J 0 j₀ θ, hF0_0]
          have h1 : 0 ≤ (1 - θ) * F0Expr A B J := mul_nonneg h1mθ_nonneg hF0_B.le
          have h2 : 0 < θ * j₀ := mul_pos hθ_pos hj₀_pos
          have h3 : 0 ≤ θ * (1 - θ) * (B - 0) ^ 2 := by positivity
          linarith
        · rw [hb'_comb, hj'_comb, F1Expr_affine A V B J 0 j₀ θ, hF1_0]
          have h1 : 0 ≤ (1 - θ) * F1Expr A B V J := mul_nonneg h1mθ_nonneg hF1_B.le
          have h2 : 0 < θ * (A * j₀) := mul_pos hθ_pos (mul_pos hA_pos hj₀_pos)
          linarith
  exact {
    ha_nonneg := hA_pos.le
    ha_lt_one := hA_lt_one
    hδ_nonneg := hδ'_nonneg
    hδ_lt_one := hδ'_lt_one
    hT_nonneg := hT'_pos.le
    hT_pos := fun _ => hT'_pos
    hE0_nonneg := fun h => (hmix.1 h).1.le
    hE1_nonneg := fun h => (hmix.1 h).2.le
    hE0_pos := fun _ h => (hmix.1 h).1
    hE1_pos := fun _ h => (hmix.1 h).2
    hF0_nonneg := fun h => (hmix.2 h).1
    hF1_nonneg := fun h => (hmix.2 h).2
    hb_pos_imp_strict := fun _ => trivial
  }

end InflectionAlg

/-! ## 2. Third-Order Taylor Jets and Chain Recurrence at an Anchor `t₀ ∈ I` -/

noncomputable section

/-- First, second, and third Taylor coefficients `(f'(0), f''(0)/2, f'''(0)/6)` at `0`. -/
def jet1 (f : ℝ → ℝ) : ℝ := deriv f 0
def jet2 (f : ℝ → ℝ) : ℝ := deriv (deriv f) 0 / 2
def jet3 (f : ℝ → ℝ) : ℝ := deriv (deriv (deriv f)) 0 / 6

/-- Two functions agreeing on an open set `U` containing `0` have identical derivatives
up to order 3 at `0`. -/
lemma eq_deriv3_at_zero_of_eqOn {U : Set ℝ} (hopen : IsOpen U) (h0 : (0 : ℝ) ∈ U)
    {f g : ℝ → ℝ} (heq : ∀ s ∈ U, f s = g s) :
    deriv f 0 = deriv g 0 ∧
    deriv (deriv f) 0 = deriv (deriv g) 0 ∧
    deriv (deriv (deriv f)) 0 = deriv (deriv (deriv g)) 0 := by
  have h1 : ∀ s ∈ U, deriv f s = deriv g s := by
    intro s hs
    have hfg : f =ᶠ[nhds s] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hopen.mem_nhds hs, heq⟩
    exact hfg.deriv_eq
  have h2 : ∀ s ∈ U, deriv (deriv f) s = deriv (deriv g) s := by
    intro s hs
    have hfg : deriv f =ᶠ[nhds s] deriv g :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hopen.mem_nhds hs, h1⟩
    exact hfg.deriv_eq
  have h3 : deriv (deriv (deriv f)) 0 = deriv (deriv (deriv g)) 0 := by
    have hfg : deriv (deriv f) =ᶠ[nhds 0] deriv (deriv g) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hopen.mem_nhds h0, h2⟩
    exact hfg.deriv_eq
  exact ⟨h1 0 h0, h2 0 h0, h3⟩

/-- Linear-combination Taylor jet rules from `HasDeriv3On` on an open neighborhood `U` of `0`. -/
lemma jet_add_const_mul {U : Set ℝ} (hopen : IsOpen U) (h0 : (0 : ℝ) ∈ U)
    {f g : ℝ → ℝ} (c : ℝ)
    (hf : HasDeriv3On f (deriv f) (deriv (deriv f)) (deriv (deriv (deriv f))) U)
    (hg : HasDeriv3On g (deriv g) (deriv (deriv g)) (deriv (deriv (deriv g))) U) :
    jet1 (fun s => f s + c * g s) = jet1 f + c * jet1 g ∧
    jet2 (fun s => f s + c * g s) = jet2 f + c * jet2 g ∧
    jet3 (fun s => f s + c * g s) = jet3 f + c * jet3 g := by
  have hd1 : ∀ s ∈ U, deriv (fun x => f x + c * g x) s = deriv f s + c * deriv g s := by
    intro s hs
    exact ((hf.deriv1 s hs).add ((hg.deriv1 s hs).const_mul c)).deriv
  have hd2 : ∀ s ∈ U, deriv (deriv (fun x => f x + c * g x)) s =
      deriv (deriv f) s + c * deriv (deriv g) s := by
    intro s hs
    have hcongr : deriv (fun x => f x + c * g x) =ᶠ[nhds s] fun x => deriv f x + c * deriv g x :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hopen.mem_nhds hs, hd1⟩
    rw [hcongr.deriv_eq]
    exact ((hf.deriv2 s hs).add ((hg.deriv2 s hs).const_mul c)).deriv
  have hd3 : deriv (deriv (deriv (fun x => f x + c * g x))) 0 =
      deriv (deriv (deriv f)) 0 + c * deriv (deriv (deriv g)) 0 := by
    have hcongr : deriv (deriv (fun x => f x + c * g x)) =ᶠ[nhds 0]
        fun x => deriv (deriv f) x + c * deriv (deriv g) x :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hopen.mem_nhds h0, hd2⟩
    rw [hcongr.deriv_eq]
    exact ((hf.deriv3 0 h0).add ((hg.deriv3 0 h0).const_mul c)).deriv
  refine ⟨hd1 0 h0, ?_, ?_⟩
  · unfold jet2; rw [hd2 0 h0]; ring
  · unfold jet3; rw [hd3]; ring

/-- Product-recurrence jet extraction (reusing `hasDeriv3On_mul` from `CrntCore.lean`):
if `(1 + c * f s) * g s = h s` on an open neighborhood `U` of `0` with `f 0 = 0` and `g 0 = 0`,
then the first three Taylor coefficients of `g` satisfy the exact normalized recurrence. -/
lemma jet_of_one_add_mul {U : Set ℝ} (hopen : IsOpen U) (h0 : (0 : ℝ) ∈ U)
    {f g h : ℝ → ℝ} (c : ℝ)
    (hf : HasDeriv3On f (deriv f) (deriv (deriv f)) (deriv (deriv (deriv f))) U)
    (hg : HasDeriv3On g (deriv g) (deriv (deriv g)) (deriv (deriv (deriv g))) U)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (heq : ∀ s ∈ U, (1 + c * f s) * g s = h s) :
    jet1 g = jet1 h ∧
    jet2 g = jet2 h - c * jet1 f * jet1 g ∧
    jet3 g = jet3 h - c * (jet1 f * jet2 g + jet2 f * jet1 g) := by
  have h1cf : HasDeriv3On
      (fun s => 1 + c * f s)
      (fun s => c * deriv f s)
      (fun s => c * deriv (deriv f) s)
      (fun s => c * deriv (deriv (deriv f)) s) U := {
    deriv1 := fun s hs => ((hf.deriv1 s hs).const_mul c).const_add 1
    deriv2 := fun s hs => (hf.deriv2 s hs).const_mul c
    deriv3 := fun s hs => (hf.deriv3 s hs).const_mul c
  }
  have hprod := hasDeriv3On_mul h1cf hg
  have hd1 : ∀ s ∈ U, deriv h s =
      c * deriv f s * g s + (1 + c * f s) * deriv g s := by
    intro s hs
    have hfg : h =ᶠ[nhds s] fun x => (1 + c * f x) * g x :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hopen.mem_nhds hs, fun x hx => (heq x hx).symm⟩
    rw [hfg.deriv_eq]
    exact (hprod.deriv1 s hs).deriv
  have hd2 : ∀ s ∈ U, deriv (deriv h) s =
      c * deriv (deriv f) s * g s + 2 * (c * deriv f s) * deriv g s +
      (1 + c * f s) * deriv (deriv g) s := by
    intro s hs
    have hfg : deriv h =ᶠ[nhds s]
        fun x => c * deriv f x * g x + (1 + c * f x) * deriv g x :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hopen.mem_nhds hs, hd1⟩
    rw [hfg.deriv_eq]
    exact (hprod.deriv2 s hs).deriv
  have hd3 : deriv (deriv (deriv h)) 0 =
      c * deriv (deriv (deriv f)) 0 * g 0 +
      3 * (c * deriv (deriv f) 0) * deriv g 0 +
      3 * (c * deriv f 0) * deriv (deriv g) 0 +
      (1 + c * f 0) * deriv (deriv (deriv g)) 0 := by
    have hfg : deriv (deriv h) =ᶠ[nhds 0]
        fun x => c * deriv (deriv f) x * g x + 2 * (c * deriv f x) * deriv g x +
          (1 + c * f x) * deriv (deriv g) x :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hopen.mem_nhds h0, hd2⟩
    rw [hfg.deriv_eq]
    exact (hprod.deriv3 0 h0).deriv
  have h1_0 := hd1 0 h0
  have h2_0 := hd2 0 h0
  rw [hf0, hg0] at h1_0 h2_0 hd3
  unfold jet1 jet2 jet3
  refine ⟨by linarith, by linarith, by linarith⟩

namespace ChainParams

variable {n : ℕ} (P : ChainParams n)

/-- Rescaled concentration function `Z_i(s) = σ_i (x_i(t₀(1 + s)) / x_i(t₀) - 1)`. -/
def rescaledZ (t₀ : ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  σ i * (P.chainX i (t₀ * (1 + s)) / P.chainX i t₀ - 1)

/-- Rescaled cumulative loss `K_i(s) = ∑_{k=0}^{i} d_k x_k(t₀) Z_k(s)`. -/
def rescaledK (t₀ : ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (i + 1), (P.dVal k * P.chainX k t₀) * P.rescaledZ t₀ k s

/-- Rescaled open neighborhood `U(t₀) = {s | t₀ (1 + s) ∈ domChain}`. -/
def rescaledDom (t₀ : ℝ) : Set ℝ :=
  {s : ℝ | t₀ * (1 + s) ∈ P.domChain}

lemma isOpen_rescaledDom (t₀ : ℝ) : IsOpen (P.rescaledDom t₀) := by
  have hcont : Continuous (fun s : ℝ => t₀ * (1 + s)) :=
    continuous_const.mul (continuous_const.add continuous_id)
  exact P.isOpen_domChain.preimage hcont

lemma zero_mem_rescaledDom {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain) : (0 : ℝ) ∈ P.rescaledDom t₀ := by
  simpa [rescaledDom] using ht₀

lemma rescaledZ_at_zero (hn : 1 ≤ n) {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain) {i : ℕ} (hi : i < n) :
    P.rescaledZ t₀ i 0 = 0 := by
  unfold rescaledZ
  have hx : 0 < P.chainX i t₀ := P.chainX_pos_of_mem_domChain hn hi ht₀
  simp [hx.ne']

lemma rescaledZ_zero {t₀ : ℝ} (ht₀ : 0 < t₀) (s : ℝ) :
    P.rescaledZ t₀ 0 s = s := by
  unfold rescaledZ
  rw [σ_zero, chainX_zero, chainX_zero]
  field_simp [ht₀.ne']
  ring

lemma rescaledK_zero (t₀ s : ℝ) :
    P.rescaledK t₀ 0 s = (P.dVal 0 * P.chainX 0 t₀) * P.rescaledZ t₀ 0 s := by
  simp [rescaledK]

lemma rescaledK_succ (t₀ : ℝ) (i : ℕ) (s : ℝ) :
    P.rescaledK t₀ (i + 1) s =
      P.rescaledK t₀ i s + (P.dVal (i + 1) * P.chainX (i + 1) t₀) * P.rescaledZ t₀ (i + 1) s := by
  unfold rescaledK
  rw [Finset.sum_range_succ]

lemma contDiffOn_rescaledZ {t₀ : ℝ} {i : ℕ} (hi : i < n) :
    ContDiffOn ℝ ⊤ (P.rescaledZ t₀ i) (P.rescaledDom t₀) := by
  unfold rescaledZ
  have haff : ContDiffOn ℝ ⊤ (fun s : ℝ => t₀ * (1 + s)) (P.rescaledDom t₀) :=
    contDiffOn_const.mul (contDiffOn_const.add contDiffOn_id)
  have hcomp : ContDiffOn ℝ ⊤ (fun s => P.chainX i (t₀ * (1 + s))) (P.rescaledDom t₀) :=
    (P.contDiffOn_chainX hi).comp haff (fun _ hs => hs)
  exact contDiffOn_const.mul ((hcomp.div_const (P.chainX i t₀)).sub contDiffOn_const)

lemma contDiffOn_rescaledK {t₀ : ℝ} {i : ℕ} (hi : i < n) :
    ContDiffOn ℝ ⊤ (P.rescaledK t₀ i) (P.rescaledDom t₀) := by
  induction i with
  | zero =>
    have hfn : P.rescaledK t₀ 0 = fun s => (P.dVal 0 * P.chainX 0 t₀) * P.rescaledZ t₀ 0 s := by
      ext s; exact P.rescaledK_zero t₀ s
    rw [hfn]
    exact contDiffOn_const.mul (P.contDiffOn_rescaledZ hi)
  | succ i ih =>
    have hfn : P.rescaledK t₀ (i + 1) =
        fun s => P.rescaledK t₀ i s +
          (P.dVal (i + 1) * P.chainX (i + 1) t₀) * P.rescaledZ t₀ (i + 1) s := by
      ext s; exact P.rescaledK_succ t₀ i s
    rw [hfn]
    exact (ih (by omega)).add (contDiffOn_const.mul (P.contDiffOn_rescaledZ hi))

lemma hasDeriv3On_rescaledZ {t₀ : ℝ} {i : ℕ} (hi : i < n) :
    HasDeriv3On (P.rescaledZ t₀ i)
      (deriv (P.rescaledZ t₀ i))
      (deriv (deriv (P.rescaledZ t₀ i)))
      (deriv (deriv (deriv (P.rescaledZ t₀ i))))
      (P.rescaledDom t₀) :=
  hasDeriv3On_of_contDiffOn_top (P.isOpen_rescaledDom t₀) (P.contDiffOn_rescaledZ hi)

lemma hasDeriv3On_rescaledK {t₀ : ℝ} {i : ℕ} (hi : i < n) :
    HasDeriv3On (P.rescaledK t₀ i)
      (deriv (P.rescaledK t₀ i))
      (deriv (deriv (P.rescaledK t₀ i)))
      (deriv (deriv (deriv (P.rescaledK t₀ i))))
      (P.rescaledDom t₀) :=
  hasDeriv3On_of_contDiffOn_top (P.isOpen_rescaledDom t₀) (P.contDiffOn_rescaledK hi)

/-- Subtracting prefix equations gives `y_i(t₀(1 + s)) - y_i(t₀) = -σ_i K_i(s)`. -/
lemma chainY_sub_eq_neg_sigma_K (hn : 2 ≤ n) {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain)
    {i : ℕ} (hi : i < n - 1) (s : ℝ) :
    P.chainY i (t₀ * (1 + s)) - P.chainY i t₀ = -σ i * P.rescaledK t₀ i s := by
  induction i with
  | zero =>
    rw [chainY_zero, chainY_zero, P.rescaledK_zero, σ_zero]
    have ht₀_pos : 0 < t₀ := by
      simpa [chainX_zero] using P.chainX_pos_of_mem_domChain (by omega) (j := 0) (by omega) ht₀
    rw [P.rescaledZ_zero ht₀_pos, chainX_zero]
    ring
  | succ i ih =>
    rw [chainY_succ, chainY_succ, P.rescaledK_succ]
    have hprev := ih (by omega)
    have hx_pos : 0 < P.chainX (i + 1) t₀ := P.chainX_pos_of_mem_domChain (by omega) (by omega) ht₀
    have hx_diff : P.chainX (i + 1) (t₀ * (1 + s)) - P.chainX (i + 1) t₀ =
        σ (i + 1) * P.chainX (i + 1) t₀ * P.rescaledZ t₀ (i + 1) s := by
      unfold rescaledZ
      have hsq : σ (i + 1) * σ (i + 1) = 1 := σ_sq (i + 1)
      field_simp [hx_pos.ne']
      rw [pow_two, hsq]
      ring
    have hσ : σ (i + 1) = -σ i := σ_succ i
    calc P.bVal (i + 1) - P.dVal (i + 1) * P.chainX (i + 1) (t₀ * (1 + s)) -
            P.chainY i (t₀ * (1 + s)) -
            (P.bVal (i + 1) - P.dVal (i + 1) * P.chainX (i + 1) t₀ - P.chainY i t₀)
        = -P.dVal (i + 1) * (P.chainX (i + 1) (t₀ * (1 + s)) - P.chainX (i + 1) t₀) -
            (P.chainY i (t₀ * (1 + s)) - P.chainY i t₀) := by ring
      _ = -P.dVal (i + 1) * (σ (i + 1) * P.chainX (i + 1) t₀ * P.rescaledZ t₀ (i + 1) s) -
            (-σ i * P.rescaledK t₀ i s) := by rw [hx_diff, hprev]
      _ = -σ (i + 1) * (P.rescaledK t₀ i s +
            P.dVal (i + 1) * P.chainX (i + 1) t₀ * P.rescaledZ t₀ (i + 1) s) := by
          rw [hσ]; ring

/-- Exact rational recurrence in cleared product form:
`(1 + σ_i Z_i(s)) * Z_{i+1}(s) = Z_i(s) + K_i(s) / y_i(t₀)` for all `s ∈ U(t₀)`. -/
lemma rescaledZ_mul_recurrence (hn : 2 ≤ n) {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain)
    {i : ℕ} (hi : i < n - 1) {s : ℝ} (hs : s ∈ P.rescaledDom t₀) :
    (1 + σ i * P.rescaledZ t₀ i s) * P.rescaledZ t₀ (i + 1) s =
      P.rescaledZ t₀ i s + (P.chainY i t₀)⁻¹ * P.rescaledK t₀ i s := by
  have hx0_pos : 0 < P.chainX i t₀ := P.chainX_pos_of_mem_domChain (by omega) (by omega) ht₀
  have hx1_pos : 0 < P.chainX (i + 1) t₀ := P.chainX_pos_of_mem_domChain (by omega) (by omega) ht₀
  have hy0_pos : 0 < P.chainY i t₀ := P.chainY_pos_of_mem_domChain hi ht₀
  have hx0s_pos : 0 < P.chainX i (t₀ * (1 + s)) :=
    P.chainX_pos_of_mem_domChain (by omega) (by omega) hs
  have ha_pos : 0 < P.aVal i := P.aVal_pos i
  have h1 : 1 + σ i * P.rescaledZ t₀ i s = P.chainX i (t₀ * (1 + s)) / P.chainX i t₀ := by
    unfold rescaledZ
    have hsq := σ_sq i
    calc 1 + σ i * (σ i * (P.chainX i (t₀ * (1 + s)) / P.chainX i t₀ - 1))
        = 1 + (σ i * σ i) * (P.chainX i (t₀ * (1 + s)) / P.chainX i t₀ - 1) := by ring
      _ = P.chainX i (t₀ * (1 + s)) / P.chainX i t₀ := by rw [hsq]; ring
  have h2 : 1 + σ (i + 1) * P.rescaledZ t₀ (i + 1) s =
      P.chainX (i + 1) (t₀ * (1 + s)) / P.chainX (i + 1) t₀ := by
    unfold rescaledZ
    have hsq := σ_sq (i + 1)
    calc 1 + σ (i + 1) * (σ (i + 1) * (P.chainX (i + 1) (t₀ * (1 + s)) / P.chainX (i + 1) t₀ - 1))
        = 1 + (σ (i + 1) * σ (i + 1)) *
            (P.chainX (i + 1) (t₀ * (1 + s)) / P.chainX (i + 1) t₀ - 1) := by ring
      _ = P.chainX (i + 1) (t₀ * (1 + s)) / P.chainX (i + 1) t₀ := by rw [hsq]; ring
  have hprod_y : (P.chainX i (t₀ * (1 + s)) / P.chainX i t₀) *
      (P.chainX (i + 1) (t₀ * (1 + s)) / P.chainX (i + 1) t₀) =
      P.chainY i (t₀ * (1 + s)) / P.chainY i t₀ := by
    rw [P.chainX_succ i (t₀ * (1 + s)), P.chainX_succ i t₀]
    field_simp [ha_pos.ne', hx0_pos.ne', hx0s_pos.ne', hy0_pos.ne']
  have hprod_eq : (1 + σ i * P.rescaledZ t₀ i s) * (1 + σ (i + 1) * P.rescaledZ t₀ (i + 1) s) =
      1 - σ i * ((P.chainY i t₀)⁻¹ * P.rescaledK t₀ i s) := by
    rw [h1, h2, hprod_y]
    have hy_diff := P.chainY_sub_eq_neg_sigma_K hn ht₀ hi s
    have hys : P.chainY i (t₀ * (1 + s)) = P.chainY i t₀ - σ i * P.rescaledK t₀ i s := by
      linarith
    rw [hys]
    field_simp [hy0_pos.ne']
  rw [σ_succ] at hprod_eq
  have hmul_σ : σ i * ((1 + σ i * P.rescaledZ t₀ i s) * P.rescaledZ t₀ (i + 1) s) =
      σ i * (P.rescaledZ t₀ i s + (P.chainY i t₀)⁻¹ * P.rescaledK t₀ i s) := by
    linarith
  exact mul_left_cancel₀ (σ_ne_zero i) hmul_σ

/-- For odd `n ≥ 3`, `G(t₀(1 + s)) - G(t₀) = K_{n-1}(s)`. -/
lemma terminalLoss_sub_eq_rescaledK_last (hn_odd : Odd n) (hn3 : 3 ≤ n)
    {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain) (s : ℝ) :
    P.terminalLoss (t₀ * (1 + s)) - P.terminalLoss t₀ = P.rescaledK t₀ (n - 1) s := by
  unfold terminalLoss
  have hsub : n - 2 + 1 = n - 1 := by omega
  have hK : P.rescaledK t₀ (n - 1) s =
      P.rescaledK t₀ (n - 2) s +
        (P.dVal (n - 1) * P.chainX (n - 1) t₀) * P.rescaledZ t₀ (n - 1) s := by
    rw [← hsub, P.rescaledK_succ, hsub]
  rw [hK]
  have hy := P.chainY_sub_eq_neg_sigma_K (by omega) ht₀ (i := n - 2) (by omega) s
  rw [σ_prev_last_of_odd hn_odd hn3] at hy
  have hx_pos : 0 < P.chainX (n - 1) t₀ := P.chainX_pos_of_mem_domChain (by omega) (by omega) ht₀
  have hZ_last : P.chainX (n - 1) t₀ * P.rescaledZ t₀ (n - 1) s =
      P.chainX (n - 1) (t₀ * (1 + s)) - P.chainX (n - 1) t₀ := by
    unfold rescaledZ
    rw [σ_last_of_odd hn_odd (by omega)]
    field_simp [hx_pos.ne']
  calc P.dVal (n - 1) * P.chainX (n - 1) (t₀ * (1 + s)) + P.chainY (n - 2) (t₀ * (1 + s)) -
          (P.dVal (n - 1) * P.chainX (n - 1) t₀ + P.chainY (n - 2) t₀)
      = P.dVal (n - 1) * (P.chainX (n - 1) (t₀ * (1 + s)) - P.chainX (n - 1) t₀) +
          (P.chainY (n - 2) (t₀ * (1 + s)) - P.chainY (n - 2) t₀) := by ring
    _ = P.dVal (n - 1) * (P.chainX (n - 1) t₀ * P.rescaledZ t₀ (n - 1) s) +
          (- -1 * P.rescaledK t₀ (n - 2) s) := by rw [← hZ_last, hy]
    _ = P.rescaledK t₀ (n - 2) s +
          P.dVal (n - 1) * P.chainX (n - 1) t₀ * P.rescaledZ t₀ (n - 1) s := by ring

/-- Exact Taylor jet recurrence for `(Z_i, K_i)` at `s = 0`. -/
lemma jet_rescaledZ_zero {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain) (hn : 2 ≤ n) :
    jet1 (P.rescaledZ t₀ 0) = 1 ∧
    jet2 (P.rescaledZ t₀ 0) = 0 ∧
    jet3 (P.rescaledZ t₀ 0) = 0 := by
  have ht₀_pos : 0 < t₀ := by
    simpa [chainX_zero] using P.chainX_pos_of_mem_domChain (by omega) (j := 0) (by omega) ht₀
  have hfun : P.rescaledZ t₀ 0 = fun s => s := by
    ext s; exact P.rescaledZ_zero ht₀_pos s
  rw [hfun]
  have hd1 : deriv (fun s : ℝ => s) = fun _ => (1 : ℝ) := by
    ext s; exact (hasDerivAt_id s).deriv
  have hd2 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => (0 : ℝ) := by
    ext s; exact (hasDerivAt_const s (1 : ℝ)).deriv
  have hd3 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
    ext s; exact (hasDerivAt_const s (0 : ℝ)).deriv
  simp [jet1, jet2, jet3, hd1, hd2, hd3]

lemma jet_rescaledK_zero {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain) (hn : 2 ≤ n) :
    jet1 (P.rescaledK t₀ 0) = P.dVal 0 * P.chainX 0 t₀ ∧
    jet2 (P.rescaledK t₀ 0) = 0 ∧
    jet3 (P.rescaledK t₀ 0) = 0 := by
  have ht₀_pos : 0 < t₀ := by
    simpa [chainX_zero] using P.chainX_pos_of_mem_domChain (by omega) (j := 0) (by omega) ht₀
  have hfun : P.rescaledK t₀ 0 = fun s => (P.dVal 0 * P.chainX 0 t₀) * s := by
    ext s; rw [P.rescaledK_zero, P.rescaledZ_zero ht₀_pos]
  rw [hfun]
  set c : ℝ := P.dVal 0 * P.chainX 0 t₀
  have hd1 : deriv (fun s : ℝ => c * s) = fun _ => c := by
    ext s; exact (((hasDerivAt_id s).const_mul c).congr_deriv (mul_one c)).deriv
  have hd2 : deriv (fun _ : ℝ => c) = fun _ => (0 : ℝ) := by
    ext s; exact (hasDerivAt_const s c).deriv
  have hd3 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
    ext s; exact (hasDerivAt_const s (0 : ℝ)).deriv
  simp [jet1, jet2, jet3, hd1, hd2, hd3]

lemma jet_rescaledZ_succ (hn : 2 ≤ n) {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain)
    {i : ℕ} (hi : i < n - 1) :
    let l := jet1 (P.rescaledZ t₀ i)
    let q := jet2 (P.rescaledZ t₀ i)
    let r := jet3 (P.rescaledZ t₀ i)
    let P_c := jet1 (P.rescaledK t₀ i)
    let Q_c := jet2 (P.rescaledK t₀ i)
    let R_c := jet3 (P.rescaledK t₀ i)
    let y₀ := P.chainY i t₀
    let l' := jet1 (P.rescaledZ t₀ (i + 1))
    let q' := jet2 (P.rescaledZ t₀ (i + 1))
    let r' := jet3 (P.rescaledZ t₀ (i + 1))
    l' = l + P_c / y₀ ∧
    q' = q + Q_c / y₀ - σ i * l * l' ∧
    r' = r + R_c / y₀ - σ i * (l * q' + q * l') := by
  intro l q r P_c Q_c R_c y₀ l' q' r'
  have hopen := P.isOpen_rescaledDom t₀
  have h0 := P.zero_mem_rescaledDom ht₀
  have hmul := jet_of_one_add_mul hopen h0 (σ i)
    (P.hasDeriv3On_rescaledZ (by omega))
    (P.hasDeriv3On_rescaledZ (by omega))
    (P.rescaledZ_at_zero (by omega) ht₀ (by omega))
    (P.rescaledZ_at_zero (by omega) ht₀ (by omega))
    (fun s hs => P.rescaledZ_mul_recurrence hn ht₀ hi hs)
  have hlin := jet_add_const_mul hopen h0 y₀⁻¹
    (P.hasDeriv3On_rescaledZ (i := i) (by omega))
    (P.hasDeriv3On_rescaledK (i := i) (by omega))
  rcases hmul with ⟨hm1, hm2, hm3⟩
  rcases hlin with ⟨hl1, hl2, hl3⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [l', l, P_c, y₀]
    rw [hm1, hl1]; ring
  · dsimp only [q', q, Q_c, y₀, l, l']
    rw [hm2, hl2]; ring
  · dsimp only [r', r, R_c, y₀, l, q, l', q']
    rw [hm3, hl3]; ring

lemma jet_rescaledK_succ (hn : 2 ≤ n) {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain)
    {i : ℕ} (hi : i < n - 1) :
    let dHat := P.dVal (i + 1) * P.chainX (i + 1) t₀
    jet1 (P.rescaledK t₀ (i + 1)) = jet1 (P.rescaledK t₀ i) + dHat * jet1 (P.rescaledZ t₀ (i + 1)) ∧
    jet2 (P.rescaledK t₀ (i + 1)) = jet2 (P.rescaledK t₀ i) + dHat * jet2 (P.rescaledZ t₀ (i + 1)) ∧
    jet3 (P.rescaledK t₀ (i + 1)) = jet3 (P.rescaledK t₀ i) + dHat * jet3 (P.rescaledZ t₀ (i + 1)) := by
  intro dHat
  have hopen := P.isOpen_rescaledDom t₀
  have h0 := P.zero_mem_rescaledDom ht₀
  have hfun : P.rescaledK t₀ (i + 1) =
      fun s => P.rescaledK t₀ i s + dHat * P.rescaledZ t₀ (i + 1) s := by
    ext s; exact P.rescaledK_succ t₀ i s
  rw [hfun]
  exact jet_add_const_mul hopen h0 dHat
    (P.hasDeriv3On_rescaledK (by omega))
    (P.hasDeriv3On_rescaledZ (by omega))

/-- Chain-rule relation between the Taylor jet of `K_{n-1}` at `0` and the first three
derivatives of `G = P.terminalLoss` at `t₀`. -/
lemma jet_rescaledK_last_eq_terminalLoss (hn_odd : Odd n) (hn3 : 3 ≤ n)
    {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain) :
    jet1 (P.rescaledK t₀ (n - 1)) = t₀ * deriv P.terminalLoss t₀ ∧
    jet2 (P.rescaledK t₀ (n - 1)) = t₀ ^ 2 * deriv (deriv P.terminalLoss) t₀ / 2 ∧
    jet3 (P.rescaledK t₀ (n - 1)) = t₀ ^ 3 * deriv (deriv (deriv P.terminalLoss)) t₀ / 6 := by
  have hopen := P.isOpen_rescaledDom t₀
  have h0 := P.zero_mem_rescaledDom ht₀
  have hG3 := P.hasDeriv3On_terminalLoss (by omega)
  have haff : ∀ s : ℝ, HasDerivAt (fun x : ℝ => t₀ * (1 + x)) t₀ s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 s := (hasDerivAt_id s).const_add 1
    exact (h1.const_mul t₀).congr_deriv (mul_one t₀)
  have hd1 : ∀ s ∈ P.rescaledDom t₀,
      deriv (P.rescaledK t₀ (n - 1)) s = t₀ * deriv P.terminalLoss (t₀ * (1 + s)) := by
    intro s hs
    have hcongr : P.rescaledK t₀ (n - 1) =ᶠ[nhds s]
        fun x => P.terminalLoss (t₀ * (1 + x)) - P.terminalLoss t₀ :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨P.rescaledDom t₀, hopen.mem_nhds hs,
          fun x _ => (P.terminalLoss_sub_eq_rescaledK_last hn_odd hn3 ht₀ x).symm⟩
    rw [hcongr.deriv_eq]
    have hc : HasDerivAt (fun x => P.terminalLoss (t₀ * (1 + x)) - P.terminalLoss t₀)
        (deriv P.terminalLoss (t₀ * (1 + s)) * t₀) s := by
      have hcomp := HasDerivAt.comp s (hG3.deriv1 (t₀ * (1 + s)) hs) (haff s)
      simpa [Function.comp_def] using hcomp.sub_const (P.terminalLoss t₀)
    rw [hc.deriv]; ring
  have hd2 : ∀ s ∈ P.rescaledDom t₀,
      deriv (deriv (P.rescaledK t₀ (n - 1))) s =
        t₀ ^ 2 * deriv (deriv P.terminalLoss) (t₀ * (1 + s)) := by
    intro s hs
    have hcongr : deriv (P.rescaledK t₀ (n - 1)) =ᶠ[nhds s]
        fun x => t₀ * deriv P.terminalLoss (t₀ * (1 + x)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨P.rescaledDom t₀, hopen.mem_nhds hs, hd1⟩
    rw [hcongr.deriv_eq]
    have hc : HasDerivAt (fun x => t₀ * deriv P.terminalLoss (t₀ * (1 + x)))
        (t₀ * (deriv (deriv P.terminalLoss) (t₀ * (1 + s)) * t₀)) s := by
      have hcomp := HasDerivAt.comp s (hG3.deriv2 (t₀ * (1 + s)) hs) (haff s)
      simpa [Function.comp_def] using hcomp.const_mul t₀
    rw [hc.deriv]; ring
  have hd3 : deriv (deriv (deriv (P.rescaledK t₀ (n - 1)))) 0 =
      t₀ ^ 3 * deriv (deriv (deriv P.terminalLoss)) t₀ := by
    have hcongr : deriv (deriv (P.rescaledK t₀ (n - 1))) =ᶠ[nhds 0]
        fun x => t₀ ^ 2 * deriv (deriv P.terminalLoss) (t₀ * (1 + x)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨P.rescaledDom t₀, hopen.mem_nhds h0, hd2⟩
    rw [hcongr.deriv_eq]
    have hc : HasDerivAt (fun x => t₀ ^ 2 * deriv (deriv P.terminalLoss) (t₀ * (1 + x)))
        (t₀ ^ 2 * (deriv (deriv (deriv P.terminalLoss)) (t₀ * (1 + 0)) * t₀)) 0 := by
      have hcomp := HasDerivAt.comp 0 (hG3.deriv3 (t₀ * (1 + 0)) (by simpa using ht₀)) (haff 0)
      simpa [Function.comp_def] using hcomp.const_mul (t₀ ^ 2)
    rw [hc.deriv]
    simp only [add_zero, mul_one]
    ring
  have h1 := hd1 0 h0
  have h2 := hd2 0 h0
  simp only [add_zero, mul_one] at h1 h2
  unfold jet1 jet2 jet3
  rw [h1, h2, hd3]
  exact ⟨rfl, rfl, rfl⟩

/-! ## 3. Main Induction Along the Chain and Lemma 2 -/

/-- Full induction along the chain `0 ≤ i < n`: `l_i > 0`, `P_i > 0`, and the normalized
coefficients `(a, b, v, j)` satisfy `InflectionAlg.ConeInv (0 < i)`. -/
theorem rescaled_cone_invariant (hn : 2 ≤ n) {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain)
    {i : ℕ} (hi : i < n) :
    let l := jet1 (P.rescaledZ t₀ i)
    let q := jet2 (P.rescaledZ t₀ i)
    let r := jet3 (P.rescaledZ t₀ i)
    let P_c := jet1 (P.rescaledK t₀ i)
    let Q_c := jet2 (P.rescaledK t₀ i)
    let R_c := jet3 (P.rescaledK t₀ i)
    0 < l ∧ 0 < P_c ∧
    InflectionAlg.ConeInv (0 < i)
      (σ i * q / l ^ 2)
      (σ i * Q_c / (P_c * l))
      (r / l ^ 3)
      (R_c / (P_c * l ^ 2)) := by
  induction i with
  | zero =>
    obtain ⟨hl, hq, hr⟩ := P.jet_rescaledZ_zero ht₀ hn
    obtain ⟨hP, hQ, hR⟩ := P.jet_rescaledK_zero ht₀ hn
    have hP_pos : 0 < P.dVal 0 * P.chainX 0 t₀ :=
      mul_pos (P.dVal_pos 0) (P.chainX_pos_of_mem_domChain (by omega) (by omega) ht₀)
    dsimp only
    rw [hl, hq, hr, hP, hQ, hR]
    refine ⟨zero_lt_one, hP_pos, ?_⟩
    simpa using InflectionAlg.coneInv_base
  | succ i ih =>
    obtain ⟨hl_pos, hP_pos, hinv⟩ := ih (by omega)
    set l := jet1 (P.rescaledZ t₀ i)
    set q := jet2 (P.rescaledZ t₀ i)
    set r := jet3 (P.rescaledZ t₀ i)
    set P_c := jet1 (P.rescaledK t₀ i)
    set Q_c := jet2 (P.rescaledK t₀ i)
    set R_c := jet3 (P.rescaledK t₀ i)
    set y₀ := P.chainY i t₀
    set dHat := P.dVal (i + 1) * P.chainX (i + 1) t₀
    have hy₀_pos : 0 < y₀ := P.chainY_pos_of_mem_domChain (by omega) ht₀
    have hdHat_pos : 0 < dHat :=
      mul_pos (P.dVal_pos (i + 1)) (P.chainX_pos_of_mem_domChain (by omega) hi ht₀)
    obtain ⟨hl', hq', hr'⟩ := P.jet_rescaledZ_succ hn ht₀ (i := i) (by omega)
    obtain ⟨hP', hQ', hR'⟩ := P.jet_rescaledK_succ hn ht₀ (i := i) (by omega)
    set l' := jet1 (P.rescaledZ t₀ (i + 1))
    set q' := jet2 (P.rescaledZ t₀ (i + 1))
    set r' := jet3 (P.rescaledZ t₀ (i + 1))
    set P' := jet1 (P.rescaledK t₀ (i + 1))
    set Q' := jet2 (P.rescaledK t₀ (i + 1))
    set R' := jet3 (P.rescaledK t₀ (i + 1))
    change l' = l + P_c / y₀ at hl'
    change q' = q + Q_c / y₀ - σ i * l * l' at hq'
    change r' = r + R_c / y₀ - σ i * (l * q' + q * l') at hr'
    change P' = P_c + dHat * l' at hP'
    change Q' = Q_c + dHat * q' at hQ'
    change R' = R_c + dHat * r' at hR'
    have hl'_pos : 0 < l' := by
      rw [hl']
      have : 0 < P_c / y₀ := div_pos hP_pos hy₀_pos
      linarith
    have hP'_pos : 0 < P' := by
      rw [hP']
      have : 0 < dHat * l' := mul_pos hdHat_pos hl'_pos
      linarith
    set μ : ℝ := l / l'
    set w : ℝ := P_c / P'
    have hμ0 : 0 < μ := div_pos hl_pos hl'_pos
    have hμ1 : μ < 1 := by
      rw [div_lt_one hl'_pos, hl']
      have : 0 < P_c / y₀ := div_pos hP_pos hy₀_pos
      linarith
    have hw0 : 0 < w := div_pos hP_pos hP'_pos
    have hw1 : w < 1 := by
      rw [div_lt_one hP'_pos, hP']
      have : 0 < dHat * l' := mul_pos hdHat_pos hl'_pos
      linarith
    have h1mμ : 1 - μ = (P_c / y₀) / l' := by
      dsimp only [μ]
      have hdiff : l' - l = P_c / y₀ := by linarith [hl']
      rw [← hdiff]
      field_simp [hl'_pos.ne']
    have h1mw : 1 - w = dHat * l' / P' := by
      dsimp only [w]
      field_simp [hP'_pos.ne']
      linarith [hP']
    set a := σ i * q / l ^ 2
    set b := σ i * Q_c / (P_c * l)
    set v := r / l ^ 3
    set j := R_c / (P_c * l ^ 2)
    have hstep := InflectionAlg.coneInv_step hinv hμ0 hμ1 hw0 hw1
    -- Match next normalized coordinates with the step outputs `(A, b', V, j')`.
    have hσ_succ : σ (i + 1) = -σ i := σ_succ i
    have hA_eq : σ (i + 1) * q' / l' ^ 2 = μ * (1 - (μ * a + (1 - μ) * b)) := by
      rcases σ_eq_one_or_neg_one i with hσ | hσ
      · rw [hq', hσ_succ, h1mμ]
        dsimp only [a, b, μ]
        rw [hσ]
        field_simp [hl_pos.ne', hl'_pos.ne', hP_pos.ne', hy₀_pos.ne']
        ring
      · rw [hq', hσ_succ, h1mμ]
        dsimp only [a, b, μ]
        rw [hσ]
        field_simp [hl_pos.ne', hl'_pos.ne', hP_pos.ne', hy₀_pos.ne']
        ring
    have hV_eq : r' / l' ^ 3 =
        μ ^ 2 * (μ * v + (1 - μ) * j + 1 - (μ * a + (1 - μ) * b) - a) := by
      rcases σ_eq_one_or_neg_one i with hσ | hσ
      · rw [hr', hq', h1mμ]
        dsimp only [a, b, v, j, μ]
        rw [hσ]
        field_simp [hl_pos.ne', hl'_pos.ne', hP_pos.ne', hy₀_pos.ne']
        ring
      · rw [hr', hq', h1mμ]
        dsimp only [a, b, v, j, μ]
        rw [hσ]
        field_simp [hl_pos.ne', hl'_pos.ne', hP_pos.ne', hy₀_pos.ne']
        ring
    have hb'_eq : σ (i + 1) * Q' / (P' * l') =
        w * (-(μ * b)) + (1 - w) * (σ (i + 1) * q' / l' ^ 2) := by
      rw [hQ', hσ_succ, h1mw]
      dsimp only [w, μ, b]
      field_simp [hP_pos.ne', hP'_pos.ne', hl_pos.ne', hl'_pos.ne']
      ring
    have hj'_eq : R' / (P' * l' ^ 2) = w * (μ ^ 2 * j) + (1 - w) * (r' / l' ^ 3) := by
      rw [hR', h1mw]
      dsimp only [w, μ, j]
      field_simp [hP_pos.ne', hP'_pos.ne', hl_pos.ne', hl'_pos.ne']
    rw [hA_eq] at hb'_eq
    rw [hV_eq] at hj'_eq
    dsimp only
    refine ⟨hl'_pos, hP'_pos, ?_⟩
    rw [hA_eq, hb'_eq, hV_eq, hj'_eq]
    exact {
      ha_nonneg := hstep.ha_nonneg
      ha_lt_one := hstep.ha_lt_one
      hδ_nonneg := hstep.hδ_nonneg
      hδ_lt_one := hstep.hδ_lt_one
      hT_nonneg := hstep.hT_nonneg
      hT_pos := fun _ => hstep.hT_pos trivial
      hE0_nonneg := hstep.hE0_nonneg
      hE1_nonneg := hstep.hE1_nonneg
      hE0_pos := fun _ => hstep.hE0_pos trivial
      hE1_pos := fun _ => hstep.hE1_pos trivial
      hF0_nonneg := hstep.hF0_nonneg
      hF1_nonneg := hstep.hF1_nonneg
      hb_pos_imp_strict := fun _ => Nat.succ_pos i
    }

/-- **Lemma 2 (`ALL-ODD-ORDERS.md` Section 3):**
For every odd `n ≥ 3`, every positive `P : ChainParams n`, and every `t₀ ∈ P.domChain`,
if `G''(t₀) = 0` then `G'''(t₀) > 0`. -/
theorem terminalLoss_third_deriv_pos_of_second_deriv_zero
    (hn_odd : Odd n) (hn3 : 3 ≤ n) {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain)
    (hG2 : deriv (deriv P.terminalLoss) t₀ = 0) :
    0 < deriv (deriv (deriv P.terminalLoss)) t₀ := by
  have ht₀_pos : 0 < t₀ := by
    simpa [chainX_zero] using P.chainX_pos_of_mem_domChain (by omega) (j := 0) (by omega) ht₀
  obtain ⟨hl_pos, hP_pos, hinv⟩ := P.rescaled_cone_invariant (by omega) ht₀ (i := n - 1) (by omega)
  obtain ⟨_, hK2, hK3⟩ := P.jet_rescaledK_last_eq_terminalLoss hn_odd hn3 ht₀
  have hQ_zero : jet2 (P.rescaledK t₀ (n - 1)) = 0 := by
    rw [hK2, hG2]; ring
  have hb_zero : σ (n - 1) * jet2 (P.rescaledK t₀ (n - 1)) /
      (jet1 (P.rescaledK t₀ (n - 1)) * jet1 (P.rescaledZ t₀ (n - 1))) = 0 := by
    rw [hQ_zero]; ring
  have hE0_pos := hinv.hE0_pos (by omega) (by rw [hb_zero])
  rw [hb_zero] at hE0_pos
  unfold InflectionAlg.E0Expr at hE0_pos
  have hj_pos : 0 < jet3 (P.rescaledK t₀ (n - 1)) /
      (jet1 (P.rescaledK t₀ (n - 1)) * jet1 (P.rescaledZ t₀ (n - 1)) ^ 2) := by
    linarith
  have hden_pos : 0 < jet1 (P.rescaledK t₀ (n - 1)) * jet1 (P.rescaledZ t₀ (n - 1)) ^ 2 :=
    mul_pos hP_pos (sq_pos_of_pos hl_pos)
  have hR_pos : 0 < jet3 (P.rescaledK t₀ (n - 1)) := (div_pos_iff_of_pos_right hden_pos).mp hj_pos
  rw [hK3] at hR_pos
  have ht₀3_pos : 0 < t₀ ^ 3 := pow_pos ht₀_pos 3
  nlinarith

end ChainParams

end

end TangWang
