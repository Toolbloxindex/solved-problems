module

public import FeliuHelmer.FluxReduction
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# MainTheorem: Complete Resolution of Feliu and Helmer's Conjecture 4.1

This module combines `CrntCore` and `FluxReduction` to prove Theorem 1 of the manuscript:

- **Part A (`feliu_helmer_conjecture_4_1_upper_bound`):** For every `n : ℕ`, every
  `a, b : Fin n → ℕ`, every `k_pos, k_neg > 0`, and every `p, q : Fin n → ℝ` with
  `p_i > 0, q_i > 0`, the set `S = posSteadyStates a b k_pos k_neg p q` of positive
  mass-action steady states is finite and satisfies `S.ncard ≤ 3`, with no nondegeneracy
  assumptions.
- **Explicit Corollary (`no_four_distinct_positive_steady_states`):** No 4 pairwise distinct
  positive mass-action steady states can exist.
- **Part B (`feliu_helmer_bound_attained`):** For `n = 1`, `a_0 = 2`, `b_0 = 3`,
  `k_pos = 6`, `k_neg = 1`, `p_0 = 6`, `q_0 = 11`, the exact set of positive steady states
  is `{x_0 = 1, 2, 3}`, giving 3 pairwise distinct positive steady states and `S.ncard = 3`.
-/

@[expose] public section

namespace FeliuHelmer

namespace OpenReactionData

variable {n : ℕ} (D : OpenReactionData n)

/-- Third-order derivative nonnegativity of `w(t) = (k_- / k_+) ∏_i x_i(t)^(b_i - a_i)` on `J`. -/
lemma nonnegDeriv3On_w_on_J : NonnegDeriv3On D.w D.J := by
  have hconst : NonnegDeriv3On (fun _ => D.k_neg / D.k_pos) D.J :=
    nonnegDeriv3On_const (div_pos D.hk_neg D.hk_pos).le D.J
  have hprod : NonnegDeriv3On (fun t => ∏ i : Fin n, (D.xLine t i) ^ (D.stoich i)) D.J := by
    refine nonnegDeriv3On_finset_prod Finset.univ fun i _ => ?_
    exact nonnegDeriv3On_affine_zpow (D.stoich_mul_s_nonneg i) (fun t ht => ht.1 i)
  exact nonnegDeriv3On_mul hconst hprod

/-- Expanded logarithmic flux function on `J`:
`H(t) = log k_+ + ∑_i a_i log(x_i(t)) + log(1 - w(t)) - log t = log(A(t)(1 - w(t)) / t)`. -/
noncomputable def logFlux (t : ℝ) : ℝ :=
  Real.log D.k_pos + (∑ i : Fin n, (D.a i : ℝ) * Real.log (D.xLine t i)) +
    Real.log (1 - D.w t) - Real.log t

lemma logFlux_eq_log {t : ℝ} (ht : t ∈ D.J) :
    D.logFlux t = Real.log (D.A t * (1 - D.w t) / t) := by
  have htI : t ∈ D.I := ht.1
  have ht_pos : 0 < t := ht.2.1
  have h1mw_pos : 0 < 1 - D.w t := sub_pos.mpr ht.2.2
  have hA_pos : 0 < D.A t := D.A_pos htI
  have hmon_pos : 0 < monomial (D.xLine t) D.a := monomial_pos htI D.a
  have hlog_mon : Real.log (monomial (D.xLine t) D.a) =
      ∑ i : Fin n, (D.a i : ℝ) * Real.log (D.xLine t i) := by
    unfold monomial
    rw [Real.log_prod fun i _ => (pow_pos (htI i) (D.a i)).ne']
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Real.log_pow (D.xLine t i) (D.a i)
  have hlog_A : Real.log (D.A t) =
      Real.log D.k_pos + ∑ i : Fin n, (D.a i : ℝ) * Real.log (D.xLine t i) := by
    unfold A
    rw [Real.log_mul D.hk_pos.ne' hmon_pos.ne', hlog_mon]
  rw [Real.log_div (mul_pos hA_pos h1mw_pos).ne' ht_pos.ne',
      Real.log_mul hA_pos.ne' h1mw_pos.ne', hlog_A]
  rfl

lemma logFlux_eq_zero_iff {t : ℝ} (ht : t ∈ D.J) :
    D.logFlux t = 0 ↔ t = D.A t * (1 - D.w t) := by
  have ht_pos : 0 < t := ht.2.1
  have h1mw_pos : 0 < 1 - D.w t := sub_pos.mpr ht.2.2
  have hA_pos : 0 < D.A t := D.A_pos ht.1
  have hratio_pos : 0 < D.A t * (1 - D.w t) / t :=
    div_pos (mul_pos hA_pos h1mw_pos) ht_pos
  rw [D.logFlux_eq_log ht, Real.log_eq_zero]
  constructor
  · rintro (h0 | h1 | hm1)
    · exact absurd h0 hratio_pos.ne'
    · exact ((div_eq_one_iff_eq ht_pos.ne').mp h1).symm
    · linarith
  · intro heq
    right; left
    rw [← heq, div_self ht_pos.ne']

/-- Core upper bound in the localized regime `a ≠ b` and `w(0) < 1`:
`fluxRoots` is finite with at most 3 elements. -/
theorem fluxRoots_finite_and_ncard_le_three_of_w_zero_lt_one
    (hne : ∃ i, D.a i ≠ D.b i) (hw0 : D.w 0 < 1) :
    D.fluxRoots.Finite ∧ D.fluxRoots.ncard ≤ 3 := by
  -- Step 1: Extract `w', w'', w''' ≥ 0` on `J` and identify `w' = D.wDeriv > 0`.
  rcases D.nonnegDeriv3On_w_on_J with ⟨w1, w2, w3, hw3, _, _, hw2_nn, hw3_nn⟩
  have hw1_eq : ∀ t ∈ D.J, w1 t = D.wDeriv t :=
    fun t ht => (hw3.deriv1 t ht).unique (D.hasDerivAt_w ht.1)
  have hw1_pos : ∀ t ∈ D.J, 0 < w1 t := by
    intro t ht
    rw [hw1_eq t ht]
    exact D.wDeriv_pos hne ht.1
  -- Step 2: Apply the log-barrier derivative lemma to `h = w' / (1 - w)` and `V = t * h`.
  have hbar := logBarrier_derivs hw3 (fun t ht => ht.2.2) hw1_pos hw2_nn hw3_nn
  dsimp only at hbar
  rcases hbar with ⟨_, _, _, _, hV_d1, hV_d2, hV2_pos⟩
  let h : ℝ → ℝ := fun t => w1 t / (1 - D.w t)
  let h1 : ℝ → ℝ := fun t => w2 t / (1 - D.w t) + (w1 t) ^ 2 / (1 - D.w t) ^ 2
  let h2 : ℝ → ℝ := fun t =>
    w3 t / (1 - D.w t) + 3 * w1 t * w2 t / (1 - D.w t) ^ 2 +
      2 * (w1 t) ^ 3 / (1 - D.w t) ^ 3
  let V : ℝ → ℝ := fun t => t * h t
  let V1 : ℝ → ℝ := fun t => h t + t * h1 t
  let V2 : ℝ → ℝ := fun t => 2 * h1 t + t * h2 t
  -- Step 3: Define `U(t) = ∑_i a_i s_i t / x_i(t)` and compute `U'`, `U'' ≤ 0`.
  let U : ℝ → ℝ := fun t => ∑ i : Fin n, (D.a i : ℝ) * (D.s i * t / D.xLine t i)
  let U1 : ℝ → ℝ := fun t => ∑ i : Fin n, (D.a i : ℝ) * (D.r i * D.s i / (D.xLine t i) ^ 2)
  let U2 : ℝ → ℝ := fun t =>
    ∑ i : Fin n, (D.a i : ℝ) * (-2 * D.r i * (D.s i) ^ 2 / (D.xLine t i) ^ 3)
  have hU_d1 : ∀ t ∈ D.J, HasDerivAt U (U1 t) t := by
    intro t ht
    exact HasDerivAt.fun_sum fun i _ =>
      (hasDerivAt_affine_ratio_deriv1 (ht.1 i).ne').const_mul (D.a i : ℝ)
  have hU_d2 : ∀ t ∈ D.J, HasDerivAt U1 (U2 t) t := by
    intro t ht
    exact HasDerivAt.fun_sum fun i _ =>
      (hasDerivAt_affine_ratio_deriv2 (ht.1 i).ne').const_mul (D.a i : ℝ)
  have hU2_nonpos : ∀ t ∈ D.J, U2 t ≤ 0 := by
    intro t ht
    refine Finset.sum_nonpos fun i _ => ?_
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (affine_ratio_second_deriv_nonpos (D.r_pos i) (ht.1 i))
  -- Step 4: Scaled logarithmic derivative `G(t) = U(t) - 1 - V(t)` satisfies `G'' < 0` on `J`.
  let G : ℝ → ℝ := fun t => U t - 1 - V t
  let G1 : ℝ → ℝ := fun t => U1 t - V1 t
  let G2 : ℝ → ℝ := fun t => U2 t - V2 t
  have hG_d1 : ∀ t ∈ D.J, HasDerivAt G (G1 t) t := by
    intro t ht
    have h1' : HasDerivAt (fun x => U x - 1) (U1 t) t :=
      ((hU_d1 t ht).sub (hasDerivAt_const t (1 : ℝ))).congr_deriv (sub_zero _)
    exact h1'.sub (hV_d1 t ht)
  have hG_d2 : ∀ t ∈ D.J, HasDerivAt G1 (G2 t) t :=
    fun t ht => (hU_d2 t ht).sub (hV_d2 t ht)
  have hG2_neg : ∀ t ∈ D.J, G2 t < 0 := by
    intro t ht
    have hu := hU2_nonpos t ht
    have hv := hV2_pos t ht ht.2.1
    dsimp only [G2, V2]
    linarith
  -- Step 5: Compute `H'(t)` on `J` and verify `t * H'(t) = G(t)`.
  let H1 : ℝ → ℝ := fun t =>
    (∑ i : Fin n, (D.a i : ℝ) * (D.s i / D.xLine t i)) - h t - 1 / t
  have hH_d1 : ∀ t ∈ D.J, HasDerivAt D.logFlux (H1 t) t := by
    intro t ht
    have hsum : HasDerivAt (fun x => ∑ i : Fin n, (D.a i : ℝ) * Real.log (D.xLine x i))
        (∑ i : Fin n, (D.a i : ℝ) * (D.s i / D.xLine t i)) t := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hlogi : HasDerivAt (fun x => Real.log (D.xLine x i)) (D.s i / D.xLine t i) t :=
        (hasDerivAt_affine (D.r i) (D.s i) t).log (ht.1 i).ne'
      exact hlogi.const_mul (D.a i : ℝ)
    have h1mw_ne : 1 - D.w t ≠ 0 := (sub_pos.mpr ht.2.2).ne'
    have hlog_w : HasDerivAt (fun x => Real.log (1 - D.w x)) ((-w1 t) / (1 - D.w t)) t :=
      ((hw3.deriv1 t ht).const_sub (1 : ℝ)).log h1mw_ne
    have hlog_t : HasDerivAt (fun x => Real.log x) t⁻¹ t :=
      Real.hasDerivAt_log ht.2.1.ne'
    have hcomb := (((hasDerivAt_const t (Real.log D.k_pos)).add hsum).add hlog_w).sub hlog_t
    refine hcomb.congr_deriv ?_
    dsimp only [H1, h]
    ring
  have hG_eq_mul_H1 : ∀ t ∈ D.J, G t = t * H1 t := by
    intro t ht
    have ht_ne : t ≠ 0 := ht.2.1.ne'
    dsimp only [G, U, V, H1]
    rw [mul_sub, mul_sub, Finset.mul_sum]
    have hsum_eq : ∑ i : Fin n, (D.a i : ℝ) * (D.s i * t / D.xLine t i) =
        ∑ i : Fin n, t * ((D.a i : ℝ) * (D.s i / D.xLine t i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum_eq, mul_one_div_cancel ht_ne]
    ring
  -- Step 6: Strict concavity of `G` gives ≤ 2 zeros of `G` (hence of `H'`), and Rolle gives ≤ 3 of `H`.
  have hJ_conv : Convex ℝ D.J := D.convex_J hne
  have hG_zeros := zeros_ncard_le_two_of_second_deriv_neg hJ_conv hG_d1 hG_d2 hG2_neg
  have hH1_eq_G : {t ∈ D.J | H1 t = 0} = {t ∈ D.J | G t = 0} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨htJ, h0⟩
      exact ⟨htJ, by rw [hG_eq_mul_H1 t htJ, h0, mul_zero]⟩
    · rintro ⟨htJ, h0⟩
      refine ⟨htJ, ?_⟩
      rw [hG_eq_mul_H1 t htJ] at h0
      exact (mul_eq_zero.mp h0).resolve_left htJ.2.1.ne'
  have hH1_zeros : {t ∈ D.J | H1 t = 0}.Finite ∧ {t ∈ D.J | H1 t = 0}.ncard ≤ 2 := by
    rw [hH1_eq_G]
    exact hG_zeros
  have hH_zeros := rolle_ncard_le hJ_conv hH_d1 hH1_zeros.1 hH1_zeros.2
  have hroots_eq : D.fluxRoots = {t ∈ D.J | D.logFlux t = 0} := by
    rw [D.fluxRoots_eq_J_roots_of_w_zero_lt_one hne hw0]
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨htJ, hEq⟩
      exact ⟨htJ, (D.logFlux_eq_zero_iff htJ).mpr hEq⟩
    · rintro ⟨htJ, h0⟩
      exact ⟨htJ, (D.logFlux_eq_zero_iff htJ).mp h0⟩
  rw [hroots_eq]
  exact hH_zeros

/-- Complete upper bound for bundled `OpenReactionData n`, covering all cases
(`a = b`, `w(0) = 1`, `w(0) < 1`, and `w(0) > 1` via reaction orientation swap). -/
theorem posSteadyStates_finite_and_ncard_le_three :
    let S := posSteadyStates D.a D.b D.k_pos D.k_neg D.p D.q
    S.Finite ∧ S.ncard ≤ 3 := by
  by_cases hab : ∀ i, D.a i = D.b i
  · rw [D.steadyStates_eq_singleton_of_stoich_zero hab]
    exact ⟨Set.finite_singleton D.r, by simp⟩
  · have hne : ∃ i, D.a i ≠ D.b i := by
      by_contra hall
      exact hab fun i => by
        by_contra h
        exact hall ⟨i, h⟩
    rcases lt_trichotomy (D.w 0) 1 with hlt | heq | hgt
    · have hroots := D.fluxRoots_finite_and_ncard_le_three_of_w_zero_lt_one hne hlt
      exact finite_and_ncard_le_of_bijOn (D.flux_bijOn hne) hroots.1 hroots.2
    · have hroots_eq := D.fluxRoots_eq_singleton_zero_of_w_zero_eq_one hne heq
      have hroots : D.fluxRoots.Finite ∧ D.fluxRoots.ncard ≤ 3 := by
        rw [hroots_eq]
        exact ⟨Set.finite_singleton 0, by simp⟩
      exact finite_and_ncard_le_of_bijOn (D.flux_bijOn hne) hroots.1 hroots.2
    · have hne_swap : ∃ i, D.swap.a i ≠ D.swap.b i := by
        rcases hne with ⟨i, hi⟩
        exact ⟨i, hi.symm⟩
      have hlt_swap : D.swap.w 0 < 1 := D.swap_w_zero_lt_one hgt
      have hroots := D.swap.fluxRoots_finite_and_ncard_le_three_of_w_zero_lt_one hne_swap hlt_swap
      have hswap_res := finite_and_ncard_le_of_bijOn (D.swap.flux_bijOn hne_swap) hroots.1 hroots.2
      change (posSteadyStates D.b D.a D.k_neg D.k_pos D.p D.q).Finite ∧
        (posSteadyStates D.b D.a D.k_neg D.k_pos D.p D.q).ncard ≤ 3 at hswap_res
      rwa [posSteadyStates_swap] at hswap_res

end OpenReactionData

/-! ## Headline Theorem Part A: Universal Upper Bound (No Nondegeneracy Assumptions) -/

/-- **Theorem 1 (Part A), resolving Feliu and Helmer's Conjecture 4.1:**
For every `n : ℕ`, every `a, b : Fin n → ℕ`, every `k_pos, k_neg > 0`, and every
`p, q : Fin n → ℝ` with `p_i > 0, q_i > 0`, the set `S` of positive mass-action steady states
of the fully open single-reversible-reaction network is finite and satisfies `S.ncard ≤ 3`. -/
theorem feliu_helmer_conjecture_4_1_upper_bound
    {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (hk_pos : 0 < k_pos) (hk_neg : 0 < k_neg)
    (p q : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    let S := posSteadyStates a b k_pos k_neg p q
    S.Finite ∧ S.ncard ≤ 3 :=
  (OpenReactionData.mk a b k_pos k_neg p q hk_pos hk_neg hp hq).posSteadyStates_finite_and_ncard_le_three

/-- **Explicit Four-Point Corollary:** No four pairwise distinct positive mass-action steady
states exist for any fully open single-reversible-reaction network with positive rate constants. -/
theorem no_four_distinct_positive_steady_states
    {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (hk_pos : 0 < k_pos) (hk_neg : 0 < k_neg)
    (p q : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (x₁ x₂ x₃ x₄ : Fin n → ℝ)
    (h1 : IsPosSteadyState a b k_pos k_neg p q x₁)
    (h2 : IsPosSteadyState a b k_pos k_neg p q x₂)
    (h3 : IsPosSteadyState a b k_pos k_neg p q x₃)
    (h4 : IsPosSteadyState a b k_pos k_neg p q x₄)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) : False := by
  have h := feliu_helmer_conjecture_4_1_upper_bound a b k_pos k_neg hk_pos hk_neg p q hp hq
  exact no_four_distinct_of_ncard_le_three h.1 h.2 h1 h2 h3 h4 h12 h13 h14 h23 h24 h34

/-! ## Headline Theorem Part B: Sharpness / Attainment for `n = 1` -/

/-- Exact characterization of the positive steady states for the 1-species network
`2X <-> 3X` with `k_+ = 6, k_- = 1, p_0 = 6, q_0 = 11`: the steady states are precisely
`x_0 = 1, 2, 3`. -/
lemma attainment_steadyStates_eq (a b : Fin 1 → ℕ) (p q : Fin 1 → ℝ)
    (ha : a 0 = 2) (hb : b 0 = 3) (hp : p 0 = 6) (hq : q 0 = 11) :
    posSteadyStates a b 6 1 p q = {fun _ => (1 : ℝ), fun _ => (2 : ℝ), fun _ => (3 : ℝ)} := by
  ext x
  simp only [posSteadyStates, Set.mem_ofPred_eq, IsPosSteadyState, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, heq⟩
    have h0 := heq 0
    simp only [monomial, Fin.prod_univ_one, ha, hb, hp, hq] at h0
    have hfac : -(x 0 - 1) * (x 0 - 2) * (x 0 - 3) = 0 := by
      have hcast : ((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) = 1 := by norm_num
      rw [hcast] at h0
      linarith [show -(x 0 - 1) * (x 0 - 2) * (x 0 - 3) =
        1 * (6 * x 0 ^ 2 - 1 * x 0 ^ 3) + 6 - 11 * x 0 by ring]
    have hmul : (x 0 - 1) * (x 0 - 2) * (x 0 - 3) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; funext i; rw [Fin.eq_zero i]; linarith
      · right; left; funext i; rw [Fin.eq_zero i]; linarith
    · right; right; funext i; rw [Fin.eq_zero i]; linarith
  · rintro (rfl | rfl | rfl)
    · refine ⟨fun _ => by norm_num, fun i => ?_⟩
      rw [Fin.eq_zero i]
      simp only [monomial, Fin.prod_univ_one, ha, hb, hp, hq]
      norm_num
    · refine ⟨fun _ => by norm_num, fun i => ?_⟩
      rw [Fin.eq_zero i]
      simp only [monomial, Fin.prod_univ_one, ha, hb, hp, hq]
      norm_num
    · refine ⟨fun _ => by norm_num, fun i => ?_⟩
      rw [Fin.eq_zero i]
      simp only [monomial, Fin.prod_univ_one, ha, hb, hp, hq]
      norm_num

/-- **Theorem 1 (Part B), Sharpness / Attainment:**
For `n = 1`, `a_0 = 2`, `b_0 = 3`, `k_pos = 6`, `k_neg = 1`, `p_0 = 6`, `q_0 = 11`,
there exist 3 pairwise distinct positive steady states (`x_0 = 1, 2, 3`), and the steady-state
set `S` is finite with `S.ncard = 3`. -/
theorem feliu_helmer_bound_attained (a b : Fin 1 → ℕ) (p q : Fin 1 → ℝ)
    (ha : a 0 = 2) (hb : b 0 = 3) (hp : p 0 = 6) (hq : q 0 = 11) :
    let S := posSteadyStates a b 6 1 p q
    (∃ x₁ x₂ x₃ : Fin 1 → ℝ, x₁ ∈ S ∧ x₂ ∈ S ∧ x₃ ∈ S ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
    S.Finite ∧ S.ncard = 3 := by
  intro S
  have hS : S = {fun _ => (1 : ℝ), fun _ => (2 : ℝ), fun _ => (3 : ℝ)} :=
    attainment_steadyStates_eq a b p q ha hb hp hq
  let x₁ : Fin 1 → ℝ := fun _ => 1
  let x₂ : Fin 1 → ℝ := fun _ => 2
  let x₃ : Fin 1 → ℝ := fun _ => 3
  have h12 : x₁ ≠ x₂ := fun h => by have := congrFun h 0; norm_num [x₁, x₂] at this
  have h13 : x₁ ≠ x₃ := fun h => by have := congrFun h 0; norm_num [x₁, x₃] at this
  have h23 : x₂ ≠ x₃ := fun h => by have := congrFun h 0; norm_num [x₂, x₃] at this
  refine ⟨⟨x₁, x₂, x₃, ?_, ?_, ?_, h12, h13, h23⟩, ?_, ?_⟩
  · rw [hS]; simp [x₁]
  · rw [hS]; simp [x₂]
  · rw [hS]; simp [x₃]
  · rw [hS]; exact (Set.finite_singleton x₃).insert x₂ |>.insert x₁
  · rw [hS]
    have hnot1 : x₁ ∉ ({x₂, x₃} : Set (Fin 1 → ℝ)) := by simp [h12, h13]
    have hnot2 : x₂ ∉ ({x₃} : Set (Fin 1 → ℝ)) := by simp [h23]
    have hfin2 : ({x₂, x₃} : Set (Fin 1 → ℝ)).Finite := (Set.finite_singleton x₃).insert x₂
    rw [Set.ncard_insert_of_notMem hnot1 hfin2,
        Set.ncard_insert_of_notMem hnot2 (Set.finite_singleton x₃),
        Set.ncard_singleton]

/-- Concrete specialization of `feliu_helmer_bound_attained` with explicit functions
`a = fun _ => 2`, `b = fun _ => 3`, `p = fun _ => 6`, `q = fun _ => 11`. -/
theorem feliu_helmer_bound_attained_concrete :
    let a : Fin 1 → ℕ := fun _ => 2
    let b : Fin 1 → ℕ := fun _ => 3
    let p : Fin 1 → ℝ := fun _ => 6
    let q : Fin 1 → ℝ := fun _ => 11
    let S := posSteadyStates a b 6 1 p q
    (∃ x₁ x₂ x₃ : Fin 1 → ℝ, x₁ ∈ S ∧ x₂ ∈ S ∧ x₃ ∈ S ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
    S.Finite ∧ S.ncard = 3 :=
  feliu_helmer_bound_attained (fun _ => 2) (fun _ => 3) (fun _ => 6) (fun _ => 11)
    rfl rfl rfl rfl

end FeliuHelmer
