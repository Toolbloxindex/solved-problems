module

public import WooltortonMabk

/-!
# Exact Maximum Joint Shannon Entropy at Every Nonlocal Even-Party MABK Score

Complete proofs of the five exported results from Zenodo DOI 10.5281/zenodo.25019050,
delegating to the `WooltortonMabk` library.
-/

@[expose] public section

open scoped BigOperators Real ComplexConjugate Matrix ComplexOrder
open Matrix WooltortonMabk

/-- Theorem 1: Exact quantum parity-score boundary `-F(-γ) ≤ ⟨M_N⟩ ≤ F(γ)` for all even `N ≥ 2`
and all finite-dimensional tensor-product quantum strategies, with pure projective `N`-qubit
upper-boundary attainment, full region attainment, strict concavity, derivative, maximum, and
exact shifted torus norm duality. -/
theorem wooltorton_theorem1_parity_boundary (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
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
        mabkS N * (mabkH N (mabkU N ψ) - mabkQ N ψ * Real.cos ψ)) :=
  theorem_1_parity_boundary N hNeven hN

/-- Wooltorton-Brown-Colbeck Conjecture 1 (all even `N ≥ 2`): exact maximum uniform-output
MABK score `m_N^* = F(0) = S H(π / (4(N + 1)))`, universal bound over all uniform-output and
zero-parity quantum strategies, and exact pure projective `N`-qubit attainment. -/
theorem wooltorton_conjecture1_uniform_threshold (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    1 < mStar N ∧ mStar N < mabkS N ∧
    mStar N = mabkF N 0 ∧
    mStar N = mabkS N * mabkH N (Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) ∧
    (∀ S : QuantumStrategy N,
      (∀ a : Fin N → Bool, S.prob (fun _ => false) a = 1 / (2 : ℝ) ^ N) →
      S.mabkScore ≤ mStar N) ∧
    (∀ S : QuantumStrategy N, S.parityExp = 0 → S.mabkScore ≤ mStar N) ∧
    (∃ S : QuantumStrategy N,
      S.IsProjective ∧ (∀ k, S.dim k = 2) ∧
      S.mabkScore = mStar N ∧ S.parityExp = 0 ∧
      (∀ a : Fin N → Bool, S.prob (fun _ => false) a = 1 / (2 : ℝ) ^ N) ∧
      jointEntropy N (S.prob (fun _ => false)) = (N : ℝ)) := by
  have h := (theorem_2_conjectures_1_and_2 N hNeven hN).1
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    ⟨wbcStrategy N (by omega) 0, h.2.2.2.2.2.2⟩⟩

/-- Wooltorton-Brown-Colbeck Conjecture 2, plateau regime `s ∈ (1, m_N^*]` (all even `N ≥ 2`):
every quantum strategy of score `s` has joint entropy at most `N` bits at input `0^N`, and a
projective `N`-qubit strategy attains score `s` with uniform outputs and `N` bits of entropy. -/
theorem wooltorton_conjecture2_plateau (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    ∀ s : ℝ, 1 < s → s ≤ mStar N →
      (∀ S : QuantumStrategy N, S.mabkScore = s →
        jointEntropy N (S.prob (fun _ => false)) ≤ (N : ℝ)) ∧
      (∃ S : QuantumStrategy N,
        S.IsProjective ∧ (∀ k, S.dim k = 2) ∧
        S.mabkScore = s ∧ S.parityExp = 0 ∧
        (∀ a : Fin N → Bool, S.prob (fun _ => false) a = 1 / (2 : ℝ) ^ N) ∧
        jointEntropy N (S.prob (fun _ => false)) = (N : ℝ)) :=
  (theorem_2_conjectures_1_and_2 N hNeven hN).2.1

/-- Wooltorton-Brown-Colbeck Conjecture 2, curved regime `s ∈ (m_N^*, S]` (all even `N ≥ 2`):
unique `φ_s ∈ I_N` with `wbcScore N φ_s = s`, universal joint-entropy upper bound
`(N - 1) + H_bin((1 - sin(N φ_s)) / 2)` for all quantum strategies with `⟨M_N⟩ ≥ s`, and exact
projective `N`-qubit attainment. -/
theorem wooltorton_conjecture2_curved (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    ∀ s : ℝ, mStar N < s → s ≤ mabkS N →
      ∃! φ_s : ℝ, φ_s ∈ wbcSegment N ∧ wbcScore N φ_s = s ∧
        let γ_s := -Real.sin ((N : ℝ) * φ_s)
        (-1 ≤ γ_s ∧ γ_s ≤ 1) ∧
        mabkF N γ_s = s ∧
        (∀ S : QuantumStrategy N, s ≤ S.mabkScore →
          jointEntropy N (S.prob (fun _ => false)) ≤
            ((N : ℝ) - 1) + binEntropy ((1 - Real.sin ((N : ℝ) * φ_s)) / 2) ∧
          jointEntropy N (S.prob (fun _ => false)) ≤
            ((N : ℝ) - 1) + binEntropy ((1 + γ_s) / 2)) ∧
        (∃ S : QuantumStrategy N,
          S.IsProjective ∧ (∀ k, S.dim k = 2) ∧
          S.mabkScore = s ∧ S.parityExp = γ_s ∧
          jointEntropy N (S.prob (fun _ => false)) =
            ((N : ℝ) - 1) + binEntropy ((1 - Real.sin ((N : ℝ) * φ_s)) / 2)) := by
  intro s hsm hsS
  obtain ⟨φ_s, hφ, huniq⟩ := (theorem_2_conjectures_1_and_2 N hNeven hN).2.2 s hsm hsS
  refine ⟨φ_s, ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2.1,
    ⟨wbcStrategy N (by omega) φ_s, hφ.2.2.2.2.2⟩⟩, ?_⟩
  intro ψ hψ
  exact (existsUnique_wbcPhi N hNeven hN hsm.le hsS).unique ⟨hψ.1, hψ.2.1⟩ ⟨hφ.1, hφ.2.1⟩

/-- Exact verified controls for `N = 2` (CHSH: `m_2^* = 3√3 / 4`, `F_2(-1) = 1`, `F_2(1) = 5/4`),
`N = 4` (`2.65 < m_4^* < 2.67`), and `N = 6` (`5.40 < m_6^* < 5.42`). -/
theorem wooltorton_controls_N2_N4_N6 :
    (mabkS 2 = Real.sqrt 2 ∧ mStar 2 = 3 * Real.sqrt 3 / 4 ∧
      mabkF 2 (-1) = 1 ∧ mabkF 2 1 = 5 / 4 ∧
      (1299 : ℝ) / 1000 < mStar 2 ∧ mStar 2 < 1300 / 1000) ∧
    (mabkS 4 = 2 * Real.sqrt 2 ∧
      mStar 4 = 2 * Real.sqrt 2 * ((Real.cos (Real.pi / 20)) ^ 5 - (Real.sin (Real.pi / 20)) ^ 5) ∧
      (265 : ℝ) / 100 < mStar 4 ∧ mStar 4 < 267 / 100) ∧
    (mabkS 6 = 4 * Real.sqrt 2 ∧
      mStar 6 = 4 * Real.sqrt 2 * ((Real.cos (Real.pi / 28)) ^ 7 + (Real.sin (Real.pi / 28)) ^ 7) ∧
      (540 : ℝ) / 100 < mStar 6 ∧ mStar 6 < 542 / 100) := by
  rcases control_N2 with ⟨hS2, _, _, _, hm2, _, _, hFm1, hFp1, hlo2, hhi2⟩
  rcases control_N4 with ⟨hS4, _, _, _, hm4, _, hlo4, hhi4⟩
  rcases control_N6 with ⟨hS6, _, _, _, hm6, _, hlo6, hhi6⟩
  exact ⟨⟨hS2, hm2, hFm1, hFp1, hlo2, hhi2⟩,
    ⟨hS4, hm4, hlo4, hhi4⟩,
    ⟨hS6, hm6, hlo6, hhi6⟩⟩

#print axioms wooltorton_theorem1_parity_boundary
#print axioms wooltorton_conjecture1_uniform_threshold
#print axioms wooltorton_conjecture2_plateau
#print axioms wooltorton_conjecture2_curved
#print axioms wooltorton_controls_N2_N4_N6
