module

public import WooltortonMabk.QuantumBound

/-!
# Headline Theorems: Exact Even-Party MABK Parity Boundary and Resolution of WBC Conjectures 1 & 2

This module assembles the trigonometric, variational, information-theoretic, and operator-algebraic
results from `Trigonometry`, `Boundary`, and `QuantumBound` into the headline theorems of the paper:

- `WooltortonMabk.theorem_1_parity_boundary`: Exact quantum MABK score vs. parity boundary
  `-F(-γ) ≤ ⟨M_N⟩ ≤ F(γ)` for ALL even `N ≥ 2` and ALL finite-dimensional tensor-product quantum
  strategies, strict concavity and exact derivative of `F`, exact shifted-norm duality, exact pure
  `N`-qubit GHZ attainability of every point on the upper boundary, and exact attainability of the
  entire bounded region.
- `WooltortonMabk.theorem_2_conjectures_1_and_2`: Complete resolution of Wooltorton-Brown-Colbeck
  Conjectures 1 and 2 (`arXiv:2308.07030v3`) for ALL even `N ≥ 2`: exact maximum uniform-output
  score `m_N^* = s_N(0) = F(0)`, and exact maximum joint Shannon entropy at input `0^N` for EVERY
  nonlocal score `s ∈ (1, S]` (plateau `N` bits on `(1, m_N^*]` and curved branch
  `(N - 1) + H_bin((1 - sin(N φ_s)) / 2) = (N - 1) + H_bin((1 + γ_s) / 2)` on `(m_N^*, S]`),
  with exact pure `N`-qubit GHZ attainability throughout.
- Concrete verified controls `control_N2` (CHSH: `S = √2`, `m_2^* = 3√3 / 4`, `F_2(1) = 5/4`,
  `F_2(-1) = 1`), `control_N4` (`S = 2√2`, exact `m_4^*` and bracket `2.65 < m_4^* < 2.67`), and
  `control_N6` (`S = 4√2`, exact `m_6^*` and bracket `5.40 < m_6^* < 5.42`).
-/

@[expose] public section

open scoped BigOperators Real

namespace WooltortonMabk

-- ============================================================================
-- Section 1: Theorem 1 (Exact Quantum Parity-Score Boundary)
-- ============================================================================

/-- **Theorem 1 (Exact Quantum Parity-Score Boundary for All Even `N ≥ 2`):**
For every even integer `N ≥ 2`:
1. Every finite-dimensional `N`-party tensor-product quantum strategy `S` satisfies
   `-1 ≤ S.parityExp ≤ 1` and `-F(-S.parityExp) ≤ S.mabkScore ≤ F(S.parityExp)`.
2. Every point `(γ, F(γ))` on the upper boundary (`γ ∈ [-1, 1]`) is attained by an explicit
   pure projective `N`-qubit GHZ strategy with Born distribution
   `p(a | 0^N) = (1 + (-1)^{|a|} γ) / 2^N`.
3. Every point `(γ, s)` in the closed region `{(γ, s) : γ ∈ [-1, 1], -F(-γ) ≤ s ≤ F(γ)}` is
   attained by an explicit finite-dimensional `N`-party quantum strategy.
4. `F` is strictly concave on `[-1, 1]`, attains its global maximum `S = 2^{(N-1)/2}` at
   `γ = δ / √2`, and has exact derivative `F'(γ) = S δ q(arccos(δ γ))` on `(-1, 1)`.
5. Exact shifted torus norm duality holds for every `ψ ∈ (0, π)`. -/
theorem theorem_1_parity_boundary (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    (∀ S : QuantumStrategy N,
      -1 ≤ S.parityExp ∧ S.parityExp ≤ 1 ∧
      -mabkF N (-S.parityExp) ≤ S.mabkScore ∧ S.mabkScore ≤ mabkF N S.parityExp) ∧
    (∀ γ : ℝ, -1 ≤ γ → γ ≤ 1 →
      ∃ S : QuantumStrategy N,
        S.IsProjective ∧ (∀ k, S.dim k = 2) ∧
        S.parityExp = γ ∧ S.mabkScore = mabkF N γ ∧
        (∀ a : Fin N → Bool, S.prob (fun _ => false) a = (1 + paritySign a * γ) / (2 : ℝ) ^ N)) ∧
    (∀ γ s : ℝ, -1 ≤ γ → γ ≤ 1 → -mabkF N (-γ) ≤ s → s ≤ mabkF N γ →
      ∃ S : QuantumStrategy N, S.parityExp = γ ∧ S.mabkScore = s) ∧
    StrictConcaveOn ℝ (Set.Icc (-1) 1) (mabkF N) ∧
    (∀ γ : ℝ, -1 < γ → γ < 1 →
      HasDerivAt (mabkF N) (mabkS N * mabkDelta N * mabkQ N (Real.arccos (mabkDelta N * γ))) γ) ∧
    mabkF N (mabkDelta N / Real.sqrt 2) = mabkS N ∧
    (∀ γ : ℝ, mabkF N γ ≤ mabkS N) ∧
    (∀ ψ : ℝ, 0 < ψ → ψ < Real.pi →
      (∀ w : Fin N → ℂ, (∀ k, ‖w k‖ = 1) →
        ‖mabkP N w - ((mabkS N * mabkDelta N * mabkQ N ψ : ℝ) : ℂ)‖ ≤
          mabkS N * (mabkH N (mabkU N ψ) - mabkQ N ψ * Real.cos ψ)) ∧
      ‖mabkP N (fun _ => Complex.exp (Complex.I * (alphaDiag N (mabkU N ψ) : ℂ))) -
          ((mabkS N * mabkDelta N * mabkQ N ψ : ℝ) : ℂ)‖ =
        mabkS N * (mabkH N (mabkU N ψ) - mabkQ N ψ * Real.cos ψ)) := by
  refine ⟨?_, ?_, ?_, mabkF_strictConcaveOn N hNeven hN,
    fun γ h1 h2 => hasDerivAt_mabkF N hNeven hN h1 h2,
    mabkF_at_max_parity N hNeven hN,
    mabkF_le_mabkS N hNeven hN,
    fun ψ h0 hpi => shifted_torus_bound N hNeven hN h0 hpi⟩
  · intro S
    have habs := abs_le.mp S.abs_parityExp_le_one
    exact ⟨habs.1, habs.2,
      quantum_parity_boundary_lower N hNeven hN S,
      quantum_parity_boundary_upper N hNeven hN S⟩
  · intro γ hlo hhi
    exact ⟨upperBoundaryStrategy N hN γ, upperBoundaryStrategy_spec N hNeven hN hlo hhi⟩
  · intro γ s hlo hhi hs_lo hs_hi
    exact exists_strategy_of_mem_region N hNeven hN hlo hhi hs_lo hs_hi

-- ============================================================================
-- Section 2: Helper Lemma for Entropy Bound in the Curved Regime
-- ============================================================================

lemma parityExp_of_uniform_prob {N : ℕ} (hN : 1 ≤ N) (S : QuantumStrategy N)
    (hunif : ∀ a : Fin N → Bool, S.prob (fun _ => false) a = 1 / (2 : ℝ) ^ N) :
    S.parityExp = 0 := by
  rw [S.parityExp_eq_sum_prob]
  simp_rw [hunif]
  set E := Finset.univ.filter fun a : Fin N → Bool => decide (Even (hammingWeight a)) = true
  set O := Finset.univ.filter fun a : Fin N → Bool => decide (Even (hammingWeight a)) = false
  have hE_card : E.card = 2 ^ (N - 1) := card_parity_class N hN true
  have hO_card : O.card = 2 ^ (N - 1) := card_parity_class N hN false
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases h2
  have hunion : E ∪ O = Finset.univ := by
    ext a; simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases decide (Even (hammingWeight a)) <;> simp
  rw [← hunion, Finset.sum_union hdisj]
  have h1 : ∑ a ∈ E, paritySign a * (1 / (2 : ℝ) ^ N) = (E.card : ℝ) * (1 / (2 : ℝ) ^ N) := by
    trans ∑ _a ∈ E, (1 / (2 : ℝ) ^ N)
    · refine Finset.sum_congr rfl fun a ha => ?_
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ha
      unfold paritySign; rw [ha.neg_one_pow, one_mul]
    · rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ a ∈ O, paritySign a * (1 / (2 : ℝ) ^ N) = -((O.card : ℝ) * (1 / (2 : ℝ) ^ N)) := by
    trans ∑ _a ∈ O, -(1 / (2 : ℝ) ^ N)
    · refine Finset.sum_congr rfl fun a ha => ?_
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
        Nat.not_even_iff_odd] at ha
      unfold paritySign; rw [ha.neg_one_pow]; ring
    · rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [h1, h2, hE_card, hO_card]; ring

lemma quantum_jointEntropy_le_wbc_bound (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {s φ_s : ℝ} (hs_gt : mStar N < s) (hφ_mem : φ_s ∈ wbcSegment N) (hφ_score : wbcScore N φ_s = s)
    (S : QuantumStrategy N) (hS_score : s ≤ S.mabkScore) :
    jointEntropy N (S.prob (fun _ => false)) ≤
      ((N : ℝ) - 1) + binEntropy ((1 - Real.sin ((N : ℝ) * φ_s)) / 2) := by
  have habs := abs_le.mp S.abs_parityExp_le_one
  have hF : s ≤ mabkF N S.parityExp :=
    hS_score.trans (quantum_parity_boundary_upper N hNeven hN S)
  have hpar_lb : |Real.sin ((N : ℝ) * φ_s)| ≤ mabkDelta N * S.parityExp :=
    parity_lb_of_score_gt_mStar N hNeven hN habs.1 habs.2 hF hs_gt hφ_mem hφ_score
  have habs_le_abs : |Real.sin ((N : ℝ) * φ_s)| ≤ |S.parityExp| := by
    have h1 : |mabkDelta N * S.parityExp| = |S.parityExp| := by
      rw [abs_mul, abs_mabkDelta N hNeven hN, one_mul]
    linarith [le_abs_self (mabkDelta N * S.parityExp)]
  have hchain := jointEntropy_le_parity_bound N (by omega)
    (fun a => S.prob_nonneg (fun _ => false) a) (S.sum_prob (fun _ => false))
  rw [← S.parityExp_eq_sum_prob] at hchain
  have hbin_symm : binEntropy ((1 + S.parityExp) / 2) = binEntropy ((1 - |S.parityExp|) / 2) := by
    rcases le_total 0 S.parityExp with h | h
    · rw [abs_of_nonneg h, ← binEntropy_symm]
      congr 1; ring
    · rw [abs_of_nonpos h]
      congr 1; ring
  have hbin_sin : binEntropy ((1 - |Real.sin ((N : ℝ) * φ_s)|) / 2) =
      binEntropy ((1 - Real.sin ((N : ℝ) * φ_s)) / 2) := by
    rcases le_total 0 (Real.sin ((N : ℝ) * φ_s)) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, ← binEntropy_symm]
      congr 1; ring
  have hmono : binEntropy ((1 - |S.parityExp|) / 2) ≤
      binEntropy ((1 - |Real.sin ((N : ℝ) * φ_s)|) / 2) :=
    binEntropy_anti_on_abs (abs_nonneg _) habs_le_abs S.abs_parityExp_le_one
  linarith

-- ============================================================================
-- Section 3: Theorem 2 (Resolution of Wooltorton-Brown-Colbeck Conjectures 1 & 2)
-- ============================================================================

/-- **Theorem 2 (Complete Resolution of Wooltorton-Brown-Colbeck Conjectures 1 and 2
for ALL Even `N ≥ 2`):**
1. **Conjecture 1 (Uniform-output threshold `m_N^*`):**
   - `1 < m_N^* < S = 2^{(N-1)/2}` and `m_N^* = s_N(0) = F(0) = S H(π / (4(N + 1)))`.
   - Every finite-dimensional quantum strategy with uniform output at `0^N` (or zero parity
     expectation `⟨A_0⟩ = 0`) satisfies `⟨M_N⟩ ≤ m_N^*`.
   - The pure `N`-qubit Wooltorton-Brown-Colbeck Eq. (31) strategy at `φ = 0` attains
     `⟨M_N⟩ = m_N^*` with exact uniform output `p(a | 0^N) = 2^{-N}` and joint entropy `N` bits.
2. **Conjecture 2 (Exact maximum joint Shannon entropy at input `0^N` for all `s ∈ (1, S]`):**
   - **Plateau regime `s ∈ (1, m_N^*]`:** Every quantum strategy has `H(A | 0^N) ≤ N`, and an
     explicit pure `N`-qubit GHZ strategy attains `⟨M_N⟩ = s` and `H(A | 0^N) = N` bits
     (with uniform outputs `2^{-N}`).
   - **Curved regime `s ∈ (m_N^*, S]`:** There is a unique `φ_s ∈ I_N` with `s_N(φ_s) = s`;
     setting `γ_s = -sin(N φ_s) ∈ [-1, 1]`, we have `F(γ_s) = s`, EVERY finite-dimensional
     quantum strategy with `⟨M_N⟩ ≥ s` satisfies
     `H(A | 0^N) ≤ (N - 1) + H_bin((1 - sin(N φ_s)) / 2) = (N - 1) + H_bin((1 + γ_s) / 2)`,
     and the literal pure `N`-qubit Wooltorton-Brown-Colbeck Eq. (31) strategy `wbcStrategy N _ φ_s`
     attains `⟨M_N⟩ = s`, `⟨A_0⟩ = γ_s`, and exact equality in the entropy bound. -/
theorem theorem_2_conjectures_1_and_2 (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    -- Part 1: Conjecture 1 (Exact maximum uniform-output MABK score m_N^*)
    (1 < mStar N ∧ mStar N < mabkS N ∧
      mStar N = mabkF N 0 ∧
      mStar N = mabkS N * mabkH N (Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) ∧
      (∀ S : QuantumStrategy N,
        (∀ a : Fin N → Bool, S.prob (fun _ => false) a = 1 / (2 : ℝ) ^ N) →
        S.mabkScore ≤ mStar N) ∧
      (∀ S : QuantumStrategy N, S.parityExp = 0 → S.mabkScore ≤ mStar N) ∧
      ((wbcStrategy N (by omega) 0).IsProjective ∧
        (∀ k, (wbcStrategy N (by omega) 0).dim k = 2) ∧
        (wbcStrategy N (by omega) 0).mabkScore = mStar N ∧
        (wbcStrategy N (by omega) 0).parityExp = 0 ∧
        (∀ a : Fin N → Bool,
          (wbcStrategy N (by omega) 0).prob (fun _ => false) a = 1 / (2 : ℝ) ^ N) ∧
        jointEntropy N ((wbcStrategy N (by omega) 0).prob (fun _ => false)) = (N : ℝ))) ∧
    -- Part 2(a): Conjecture 2, plateau regime s ∈ (1, m_N^*]
    (∀ s : ℝ, 1 < s → s ≤ mStar N →
      (∀ S : QuantumStrategy N, S.mabkScore = s →
        jointEntropy N (S.prob (fun _ => false)) ≤ (N : ℝ)) ∧
      (∃ S : QuantumStrategy N,
        S.IsProjective ∧ (∀ k, S.dim k = 2) ∧
        S.mabkScore = s ∧ S.parityExp = 0 ∧
        (∀ a : Fin N → Bool, S.prob (fun _ => false) a = 1 / (2 : ℝ) ^ N) ∧
        jointEntropy N (S.prob (fun _ => false)) = (N : ℝ))) ∧
    -- Part 2(b): Conjecture 2, curved regime s ∈ (m_N^*, S]
    (∀ s : ℝ, mStar N < s → s ≤ mabkS N →
      ∃! φ_s : ℝ, φ_s ∈ wbcSegment N ∧ wbcScore N φ_s = s ∧
        let γ_s := -Real.sin ((N : ℝ) * φ_s)
        (-1 ≤ γ_s ∧ γ_s ≤ 1) ∧
        mabkF N γ_s = s ∧
        (∀ S : QuantumStrategy N, s ≤ S.mabkScore →
          jointEntropy N (S.prob (fun _ => false)) ≤
            ((N : ℝ) - 1) + binEntropy ((1 - Real.sin ((N : ℝ) * φ_s)) / 2) ∧
          jointEntropy N (S.prob (fun _ => false)) ≤
            ((N : ℝ) - 1) + binEntropy ((1 + γ_s) / 2)) ∧
        ((wbcStrategy N (by omega) φ_s).IsProjective ∧
          (∀ k, (wbcStrategy N (by omega) φ_s).dim k = 2) ∧
          (wbcStrategy N (by omega) φ_s).mabkScore = s ∧
          (wbcStrategy N (by omega) φ_s).parityExp = γ_s ∧
          jointEntropy N ((wbcStrategy N (by omega) φ_s).prob (fun _ => false)) =
            ((N : ℝ) - 1) + binEntropy ((1 - Real.sin ((N : ℝ) * φ_s)) / 2))) := by
  have hm_eq := mStar_eq_F_zero N hNeven hN
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Conjecture 1
    have hwbc0 := wbcStrategy_spec N (by omega) 0
    refine ⟨one_lt_mStar N hNeven hN, mStar_lt_mabkS N hNeven hN, hm_eq.1, hm_eq.2, ?_, ?_, ?_⟩
    · intro S hunif
      have hpar0 : S.parityExp = 0 := parityExp_of_uniform_prob (by omega) S hunif
      have hup := quantum_parity_boundary_upper N hNeven hN S
      rw [hpar0, ← hm_eq.1] at hup
      exact hup
    · intro S hpar0
      have hup := quantum_parity_boundary_upper N hNeven hN S
      rw [hpar0, ← hm_eq.1] at hup
      exact hup
    · refine ⟨hwbc0.1, hwbc0.2.1, ?_, ?_, ?_, ?_⟩
      · rw [hwbc0.2.2.2.1]; rfl
      · rw [hwbc0.2.2.1]; simp
      · intro a; rw [hwbc0.2.2.2.2.1 a]; simp
      · rw [hwbc0.2.2.2.2.2, mul_zero, Real.sin_zero, sub_zero, binEntropy_half]; ring
  · -- Part 2(a): Conjecture 2 plateau regime s ∈ (1, m_N^*]
    intro s hs1 hsm
    refine ⟨?_, ?_⟩
    · intro S _
      exact jointEntropy_le_N N (fun a => S.prob_nonneg _ a) (S.sum_prob _)
    · obtain ⟨α, hα⟩ := exists_uniform_ghzStrategy N hNeven hN (by linarith) hsm
      exact ⟨ghzStrategy N (by omega) (Real.pi / 2) (fun _ => 0) (fun _ => α), hα⟩
  · -- Part 2(b): Conjecture 2 curved regime s ∈ (m_N^*, S]
    intro s hsm hsS
    obtain ⟨φ_s, ⟨hφ_mem, hφ_score⟩, hφ_uniq⟩ :=
      existsUnique_wbcPhi N hNeven hN hsm.le hsS
    have hwbc := wbcStrategy_spec N (by omega) φ_s
    refine ⟨φ_s, ⟨hφ_mem, hφ_score, ?_, ?_, ?_, ?_⟩, ?_⟩
    · constructor
      · linarith [Real.sin_le_one ((N : ℝ) * φ_s)]
      · linarith [Real.neg_one_le_sin ((N : ℝ) * φ_s)]
    · rw [← (wbcScore_eq_mabkH N hNeven hN hφ_mem).2, hφ_score]
    · intro S hS_score
      have hle := quantum_jointEntropy_le_wbc_bound N hNeven hN hsm hφ_mem hφ_score S hS_score
      refine ⟨hle, ?_⟩
      simpa only [sub_eq_add_neg] using hle
    · refine ⟨hwbc.1, hwbc.2.1, ?_, hwbc.2.2.1, hwbc.2.2.2.2.2⟩
      rw [hwbc.2.2.2.1, hφ_score]
    · rintro φ' ⟨hφ'_mem, hφ'_score, _⟩
      exact hφ_uniq φ' ⟨hφ'_mem, hφ'_score⟩

-- ============================================================================
-- Section 4: Concrete Verified Controls for N = 2 (CHSH), N = 4, and N = 6
-- ============================================================================

lemma sin_ge_sub_cube_div_six {x : ℝ} (hx0 : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let g : ℝ → ℝ := fun t => Real.sin t - t + t ^ 3 / 6
  let g' : ℝ → ℝ := fun t => Real.cos t - 1 + t ^ 2 / 2
  have hg'_nonneg : ∀ t : ℝ, 0 ≤ g' t := fun t => by
    dsimp only [g']; linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    dsimp only [g, g']
    have h1 := (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s => s ^ 3 / 6) (t ^ 2 / 2) t := by
      have hpow := hasDerivAt_pow 3 t
      exact (hpow.div_const 6).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by ring)
  have hmono : Monotone g := monotone_of_deriv_nonneg
    (fun t => (hg_deriv t).differentiableAt)
    (fun t => by rw [(hg_deriv t).deriv]; exact hg'_nonneg t)
  have h0 : g 0 ≤ g x := hmono hx0
  dsimp only [g] at h0
  rw [Real.sin_zero] at h0
  linarith

lemma cos_le_one_sub_sq_div_two_add_quad {x : ℝ} (hx0 : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let g : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.sin t - (t - t ^ 3 / 6)) t := by
    intro t
    dsimp only [g]
    have h1 : HasDerivAt (fun s => (1 : ℝ) - s ^ 2 / 2) (-t) t := by
      have hsq := (hasDerivAt_pow 2 t).div_const 2
      exact ((hasDerivAt_const t (1 : ℝ)).sub hsq).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s => s ^ 4 / 24) (t ^ 3 / 6) t := by
      exact ((hasDerivAt_pow 4 t).div_const 24).congr_deriv (by ring)
    exact ((h1.add h2).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · dsimp only [g]; fun_prop
    · intro t _; exact (hg_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      rw [(hg_deriv t).deriv]
      linarith [sin_ge_sub_cube_div_six ht.le]
  have h0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx0) hx0
  dsimp only [g] at h0
  rw [Real.cos_zero] at h0
  linarith

/-- Concrete verified control for `N = 2` (CHSH):
`S = √2`, `K = 3`, `η = 1`, `δ = 1`, exact threshold `m_2^* = F_2(0) = 3√3 / 4 ∈ (1.299, 1.300)`,
maximum quantum score `F_2(1 / √2) = √2`, and exact deterministic-parity endpoints
`F_2(-1) = 1` and `F_2(1) = 5 / 4`. -/
theorem control_N2 :
    mabkS 2 = Real.sqrt 2 ∧
    mabkK 2 = 3 ∧
    mabkEta 2 = 1 ∧
    mabkDelta 2 = 1 ∧
    mStar 2 = 3 * Real.sqrt 3 / 4 ∧
    mabkF 2 0 = 3 * Real.sqrt 3 / 4 ∧
    mabkF 2 (1 / Real.sqrt 2) = Real.sqrt 2 ∧
    mabkF 2 (-1) = 1 ∧
    mabkF 2 1 = 5 / 4 ∧
    (1299 : ℝ) / 1000 < mStar 2 ∧ mStar 2 < 1300 / 1000 := by
  have hS2 : mabkS 2 = Real.sqrt 2 := by
    rw [mabkS_eq_pow_mul_sqrt_two 2 ⟨1, rfl⟩ le_rfl]; norm_num
  have hη2 : mabkEta 2 = 1 := by unfold mabkEta; norm_num
  have hδ2 : mabkDelta 2 = 1 := by
    unfold mabkDelta mabkBeta
    have h1 : (((2 : ℕ) : ℝ) - 1) * Real.pi / 4 = Real.pi / 4 := by norm_num
    rw [h1, Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hsc_prod : Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12) = 1 / 4 := by
    have hsin2 : Real.sin (Real.pi / 6) = 2 * Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12) := by
      have : Real.pi / 6 = 2 * (Real.pi / 12) := by ring
      rw [this, Real.sin_two_mul]
    rw [Real.sin_pi_div_six] at hsin2; linarith
  have hcpos : 0 < Real.cos (Real.pi / 12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hspos : 0 < Real.sin (Real.pi / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hm2 : mStar 2 = 3 * Real.sqrt 3 / 4 := by
    rw [(mStar_eq_F_zero 2 ⟨1, rfl⟩ le_rfl).2, hS2]
    have harg : Real.pi / (4 * ((2 + 1 : ℕ) : ℝ)) = Real.pi / 12 := by push_cast; ring
    rw [harg]
    unfold mabkH; rw [hη2, one_mul]
    have hsum_sq : (Real.cos (Real.pi / 12) + Real.sin (Real.pi / 12)) ^ 2 = 3 / 2 := by
      have hsc := Real.sin_sq_add_cos_sq (Real.pi / 12); nlinarith
    have hsum : Real.cos (Real.pi / 12) + Real.sin (Real.pi / 12) = Real.sqrt (3 / 2) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ Real.cos (Real.pi / 12) + Real.sin (Real.pi / 12)),
        hsum_sq]
    have hcube : (Real.cos (Real.pi / 12)) ^ 3 + (Real.sin (Real.pi / 12)) ^ 3 =
        (Real.cos (Real.pi / 12) + Real.sin (Real.pi / 12)) *
          (1 - Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12)) := by
      have hsc := Real.sin_sq_add_cos_sq (Real.pi / 12); nlinarith
    have h21 : (2 + 1 : ℕ) = 3 := rfl
    rw [h21, hcube, hsum, hsc_prod]
    have hmul_sqrt : Real.sqrt 2 * Real.sqrt (3 / 2) = Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    calc
      Real.sqrt 2 * (Real.sqrt (3 / 2) * (1 - 1 / 4))
        = (Real.sqrt 2 * Real.sqrt (3 / 2)) * (3 / 4) := by ring
      _ = Real.sqrt 3 * (3 / 4) := by rw [hmul_sqrt]
      _ = 3 * Real.sqrt 3 / 4 := by ring
  have hF0 : mabkF 2 0 = 3 * Real.sqrt 3 / 4 := by
    rw [← (mStar_eq_F_zero 2 ⟨1, rfl⟩ le_rfl).1, hm2]
  have hFmax : mabkF 2 (1 / Real.sqrt 2) = Real.sqrt 2 := by
    have h := mabkF_at_max_parity 2 ⟨1, rfl⟩ le_rfl
    rwa [hδ2, hS2] at h
  have hFm1 : mabkF 2 (-1) = 1 := by
    unfold mabkF mabkU mabkH
    rw [hS2, hδ2, hη2, mul_neg, mul_one, Real.arccos_neg_one, one_mul]
    have harg : (Real.pi - Real.pi / 4) / ((2 + 1 : ℕ) : ℝ) = Real.pi / 4 := by push_cast; ring
    have h21 : (2 + 1 : ℕ) = 3 := rfl
    rw [harg, h21, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      Real.sqrt 2 * ((Real.sqrt 2 / 2) ^ 3 + (Real.sqrt 2 / 2) ^ 3)
        = (Real.sqrt 2 ^ 2) ^ 2 / 4 := by ring
      _ = 1 := by rw [hsq]; norm_num
  have hFp1 : mabkF 2 1 = 5 / 4 := by
    unfold mabkF mabkU mabkH
    rw [hS2, hδ2, hη2, mul_one, Real.arccos_one, one_mul]
    have harg : (0 - Real.pi / 4) / ((2 + 1 : ℕ) : ℝ) = -(Real.pi / 12) := by push_cast; ring
    have h21 : (2 + 1 : ℕ) = 3 := rfl
    rw [harg, h21, Real.cos_neg, Real.sin_neg]
    have hdiff_nonneg : 0 ≤ Real.cos (Real.pi / 12) - Real.sin (Real.pi / 12) := by
      have h := abs_sin_lt_cos_of_mem_Ioo (u := Real.pi / 12)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rw [abs_of_pos hspos] at h; linarith
    have hdiff_sq : (Real.cos (Real.pi / 12) - Real.sin (Real.pi / 12)) ^ 2 = 1 / 2 := by
      have hsc := Real.sin_sq_add_cos_sq (Real.pi / 12); nlinarith
    have hdiff : Real.cos (Real.pi / 12) - Real.sin (Real.pi / 12) = Real.sqrt (1 / 2) := by
      rw [← Real.sqrt_sq hdiff_nonneg, hdiff_sq]
    have hcube : (Real.cos (Real.pi / 12)) ^ 3 + (-Real.sin (Real.pi / 12)) ^ 3 =
        (Real.cos (Real.pi / 12) - Real.sin (Real.pi / 12)) *
          (1 + Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12)) := by
      have hsc := Real.sin_sq_add_cos_sq (Real.pi / 12); nlinarith
    rw [hcube, hdiff, hsc_prod]
    have hmul_sqrt : Real.sqrt 2 * Real.sqrt (1 / 2) = 1 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    calc
      Real.sqrt 2 * (Real.sqrt (1 / 2) * (1 + 1 / 4))
        = (Real.sqrt 2 * Real.sqrt (1 / 2)) * (5 / 4) := by ring
      _ = 5 / 4 := by rw [hmul_sqrt, one_mul]
  have hlo2 : (1299 : ℝ) / 1000 < mStar 2 := by
    rw [hm2]
    have hsq : ((1299 : ℝ) / 1000) ^ 2 < (3 * Real.sqrt 3 / 4) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hhi2 : mStar 2 < 1300 / 1000 := by
    rw [hm2]
    have hsq : (3 * Real.sqrt 3 / 4) ^ 2 < ((1300 : ℝ) / 1000) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  exact ⟨hS2, rfl, hη2, hδ2, hm2, hF0, hFmax, hFm1, hFp1, hlo2, hhi2⟩

/-- Concrete verified control for `N = 4`:
`S = 2√2`, `K = 5`, `η = -1`, `δ = -1`, exact threshold
`m_4^* = 2√2 (cos^5(π/20) - sin^5(π/20)) ∈ (2.65, 2.67)`, and `F_4(-1/√2) = 2√2`. -/
theorem control_N4 :
    mabkS 4 = 2 * Real.sqrt 2 ∧
    mabkK 4 = 5 ∧
    mabkEta 4 = -1 ∧
    mabkDelta 4 = -1 ∧
    mStar 4 = 2 * Real.sqrt 2 * ((Real.cos (Real.pi / 20)) ^ 5 - (Real.sin (Real.pi / 20)) ^ 5) ∧
    mabkF 4 (-1 / Real.sqrt 2) = 2 * Real.sqrt 2 ∧
    (265 : ℝ) / 100 < mStar 4 ∧ mStar 4 < 267 / 100 := by
  have hS4 : mabkS 4 = 2 * Real.sqrt 2 := by
    rw [mabkS_eq_pow_mul_sqrt_two 4 ⟨2, rfl⟩ (by norm_num)]; norm_num
  have hη4 : mabkEta 4 = -1 := by unfold mabkEta; norm_num
  have hδ4 : mabkDelta 4 = -1 := by
    unfold mabkDelta mabkBeta
    have h1 : (((4 : ℕ) : ℝ) - 1) * Real.pi / 4 = Real.pi - Real.pi / 4 := by push_cast; ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hm4 : mStar 4 = 2 * Real.sqrt 2 * ((Real.cos (Real.pi / 20)) ^ 5 - (Real.sin (Real.pi / 20)) ^ 5) := by
    rw [(mStar_eq_F_zero 4 ⟨2, rfl⟩ (by norm_num)).2, hS4]
    have harg : Real.pi / (4 * ((4 + 1 : ℕ) : ℝ)) = Real.pi / 20 := by push_cast; ring
    have h41 : (4 + 1 : ℕ) = 5 := rfl
    rw [harg]
    unfold mabkH; rw [h41, hη4]; ring
  have hFmax : mabkF 4 (-1 / Real.sqrt 2) = 2 * Real.sqrt 2 := by
    have h := mabkF_at_max_parity 4 ⟨2, rfl⟩ (by norm_num)
    rwa [hδ4, hS4] at h
  have hsqrt2_lo : (14142 : ℝ) / 10000 < Real.sqrt 2 := by
    have hsq : ((14142 : ℝ) / 10000) ^ 2 < 2 := by norm_num
    have h := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by positivity)] at h
  have hsqrt2_hi : Real.sqrt 2 < 14143 / 10000 := by
    have hsq : (2 : ℝ) < ((14143 : ℝ) / 10000) ^ 2 := by norm_num
    have h := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by positivity)] at h
  set x := Real.pi / 20
  have hx_lo : (157 : ℝ) / 1000 < x := by dsimp only [x]; linarith [Real.pi_gt_d2]
  have hx_hi : x < 1575 / 10000 := by dsimp only [x]; linarith [Real.pi_lt_d2]
  have hx0 : 0 < x := by linarith
  have hlo4 : (265 : ℝ) / 100 < mStar 4 := by
    rw [hm4]
    have hcos5 : (9379 : ℝ) / 10000 < (Real.cos x) ^ 5 := by
      have hx2 : x ^ 2 < (1575 / 10000 : ℝ) ^ 2 := by nlinarith
      have h1 : 1 - (5 : ℝ) * (x ^ 2 / 2) ≤ (Real.cos x) ^ 5 := by
        calc
          1 - (5 : ℝ) * (x ^ 2 / 2) ≤ (1 - x ^ 2 / 2) ^ 5 := by
            have := bernoulli_sub 5 (show x ^ 2 / 2 ≤ 1 by nlinarith)
            simpa using this
          _ ≤ (Real.cos x) ^ 5 :=
            pow_le_pow_left₀ (by nlinarith) Real.one_sub_sq_div_two_le_cos 5
      nlinarith
    have hsin5 : (Real.sin x) ^ 5 < 2 / 10000 := by
      have hsin_nn : 0 ≤ Real.sin x :=
        Real.sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith [Real.pi_gt_three])
      have h1 : (Real.sin x) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ hsin_nn (Real.sin_le hx0.le) 5
      have h2 : x ^ 5 < (1575 / 10000 : ℝ) ^ 5 := pow_lt_pow_left₀ hx_hi hx0.le (by norm_num)
      have h3 : (1575 / 10000 : ℝ) ^ 5 < 2 / 10000 := by norm_num
      linarith
    have hH : (9377 : ℝ) / 10000 < (Real.cos x) ^ 5 - (Real.sin x) ^ 5 := by linarith
    nlinarith
  have hhi4 : mStar 4 < 267 / 100 := by
    rw [hm4]
    have hcos_le : Real.cos x ≤ 9878 / 10000 := by
      have h1 := cos_le_one_sub_sq_div_two_add_quad hx0.le
      have hx2_lo : (157 / 1000 : ℝ) ^ 2 < x ^ 2 := by nlinarith
      have hx4_hi : x ^ 4 < (1575 / 10000 : ℝ) ^ 4 := pow_lt_pow_left₀ hx_hi hx0.le (by norm_num)
      have hnum : 1 - (157 / 1000 : ℝ) ^ 2 / 2 + (1575 / 10000 : ℝ) ^ 4 / 24 ≤ 9878 / 10000 := by
        norm_num
      linarith
    have hcos_nn : 0 ≤ Real.cos x :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    have hcos5 : (Real.cos x) ^ 5 ≤ 9405 / 10000 := by
      calc
        (Real.cos x) ^ 5 ≤ (9878 / 10000 : ℝ) ^ 5 := pow_le_pow_left₀ hcos_nn hcos_le 5
        _ ≤ 9405 / 10000 := by norm_num
    have hsin5_nn : 0 ≤ (Real.sin x) ^ 5 :=
      pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith [Real.pi_gt_three])) 5
    have hH : (Real.cos x) ^ 5 - (Real.sin x) ^ 5 ≤ 9405 / 10000 := by linarith
    nlinarith
  exact ⟨hS4, rfl, hη4, hδ4, hm4, hFmax, hlo4, hhi4⟩

/-- Concrete verified control for `N = 6`:
`S = 4√2`, `K = 7`, `η = 1`, `δ = -1`, exact threshold
`m_6^* = 4√2 (cos^7(π/28) + sin^7(π/28)) ∈ (5.40, 5.42)`, and `F_6(-1/√2) = 4√2`. -/
theorem control_N6 :
    mabkS 6 = 4 * Real.sqrt 2 ∧
    mabkK 6 = 7 ∧
    mabkEta 6 = 1 ∧
    mabkDelta 6 = -1 ∧
    mStar 6 = 4 * Real.sqrt 2 * ((Real.cos (Real.pi / 28)) ^ 7 + (Real.sin (Real.pi / 28)) ^ 7) ∧
    mabkF 6 (-1 / Real.sqrt 2) = 4 * Real.sqrt 2 ∧
    (540 : ℝ) / 100 < mStar 6 ∧ mStar 6 < 542 / 100 := by
  have hS6 : mabkS 6 = 4 * Real.sqrt 2 := by
    rw [mabkS_eq_pow_mul_sqrt_two 6 ⟨3, rfl⟩ (by norm_num)]; norm_num
  have hη6 : mabkEta 6 = 1 := by unfold mabkEta; norm_num
  have hδ6 : mabkDelta 6 = -1 := by
    unfold mabkDelta mabkBeta
    have h1 : (((6 : ℕ) : ℝ) - 1) * Real.pi / 4 = Real.pi + Real.pi / 4 := by push_cast; ring
    rw [h1, add_comm Real.pi, Real.cos_add_pi, Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hm6 : mStar 6 = 4 * Real.sqrt 2 * ((Real.cos (Real.pi / 28)) ^ 7 + (Real.sin (Real.pi / 28)) ^ 7) := by
    rw [(mStar_eq_F_zero 6 ⟨3, rfl⟩ (by norm_num)).2, hS6]
    have harg : Real.pi / (4 * ((6 + 1 : ℕ) : ℝ)) = Real.pi / 28 := by push_cast; ring
    have h61 : (6 + 1 : ℕ) = 7 := rfl
    rw [harg]
    unfold mabkH; rw [h61, hη6]; ring
  have hFmax : mabkF 6 (-1 / Real.sqrt 2) = 4 * Real.sqrt 2 := by
    have h := mabkF_at_max_parity 6 ⟨3, rfl⟩ (by norm_num)
    rwa [hδ6, hS6] at h
  have hsqrt2_lo : (14142 : ℝ) / 10000 < Real.sqrt 2 := by
    have hsq : ((14142 : ℝ) / 10000) ^ 2 < 2 := by norm_num
    have h := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by positivity)] at h
  have hsqrt2_hi : Real.sqrt 2 < 14143 / 10000 := by
    have hsq : (2 : ℝ) < ((14143 : ℝ) / 10000) ^ 2 := by norm_num
    have h := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by positivity)] at h
  set x := Real.pi / 28
  have hx_lo : (1121 : ℝ) / 10000 < x := by dsimp only [x]; linarith [Real.pi_gt_d2]
  have hx_hi : x < 1125 / 10000 := by dsimp only [x]; linarith [Real.pi_lt_d2]
  have hx0 : 0 < x := by linarith
  have hlo6 : (540 : ℝ) / 100 < mStar 6 := by
    rw [hm6]
    have hcos7 : (9557 : ℝ) / 10000 < (Real.cos x) ^ 7 := by
      have hx2 : x ^ 2 < (1125 / 10000 : ℝ) ^ 2 := by nlinarith
      have h1 : 1 - (7 : ℝ) * (x ^ 2 / 2) ≤ (Real.cos x) ^ 7 := by
        calc
          1 - (7 : ℝ) * (x ^ 2 / 2) ≤ (1 - x ^ 2 / 2) ^ 7 := by
            have := bernoulli_sub 7 (show x ^ 2 / 2 ≤ 1 by nlinarith)
            simpa using this
          _ ≤ (Real.cos x) ^ 7 :=
            pow_le_pow_left₀ (by nlinarith) Real.one_sub_sq_div_two_le_cos 7
      nlinarith
    have hsin7_nn : 0 ≤ (Real.sin x) ^ 7 :=
      pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith [Real.pi_gt_three])) 7
    have hH : (9557 : ℝ) / 10000 < (Real.cos x) ^ 7 + (Real.sin x) ^ 7 := by linarith
    nlinarith
  have hhi6 : mStar 6 < 542 / 100 := by
    rw [hm6]
    have hcos_le : Real.cos x ≤ 99375 / 100000 := by
      have h1 := cos_le_one_sub_sq_div_two_add_quad hx0.le
      have hx2_lo : (1121 / 10000 : ℝ) ^ 2 < x ^ 2 := by nlinarith
      have hx4_hi : x ^ 4 < (1125 / 10000 : ℝ) ^ 4 := pow_lt_pow_left₀ hx_hi hx0.le (by norm_num)
      have hnum : 1 - (1121 / 10000 : ℝ) ^ 2 / 2 + (1125 / 10000 : ℝ) ^ 4 / 24 ≤ 99375 / 100000 := by
        norm_num
      linarith
    have hcos_nn : 0 ≤ Real.cos x :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    have hcos7 : (Real.cos x) ^ 7 ≤ 9571 / 10000 := by
      calc
        (Real.cos x) ^ 7 ≤ (99375 / 100000 : ℝ) ^ 7 := pow_le_pow_left₀ hcos_nn hcos_le 7
        _ ≤ 9571 / 10000 := by norm_num
    have hsin7 : (Real.sin x) ^ 7 < 1 / 10000 := by
      have hsin_nn : 0 ≤ Real.sin x :=
        Real.sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith [Real.pi_gt_three])
      have h1 : (Real.sin x) ^ 7 ≤ x ^ 7 := pow_le_pow_left₀ hsin_nn (Real.sin_le hx0.le) 7
      have h2 : x ^ 7 < (1125 / 10000 : ℝ) ^ 7 := pow_lt_pow_left₀ hx_hi hx0.le (by norm_num)
      have h3 : (1125 / 10000 : ℝ) ^ 7 < 1 / 10000 := by norm_num
      linarith
    have hH : (Real.cos x) ^ 7 + (Real.sin x) ^ 7 < 9572 / 10000 := by linarith
    nlinarith
  exact ⟨hS6, rfl, hη6, hδ6, hm6, hFmax, hlo6, hhi6⟩

end WooltortonMabk
