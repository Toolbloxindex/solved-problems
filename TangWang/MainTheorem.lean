module

public import TangWang.SteadyStates

/-!
# MainTheorem: Tang-Wang Sequestration Network Conjecture 1 (All Odd Orders)

This module exports the headline theorems settling Conjecture 1 of Xiaoxian Tang and Jie Wang
(*Discrete Contin. Dyn. Syst. Ser. B* 26(3), 2021, 1337-1357) unconditionally for EVERY
odd `n ≥ 3`, EVERY integer `m ≥ 2`, and EVERY strictly positive mass-action rate vector
of the fully open sequestration network `\widetilde K_{m,n}` (`ALL-ODD-ORDERS.md`,
DOI `10.5281/zenodo.25004673`):

- **Part A (`tang_wang_at_most_three_steady_states`, `no_four_distinct_steady_states`):**
  The set `S` of positive mass-action steady states is finite and satisfies `S.ncard ≤ 3`.
- **Part B (`tang_wang_three_implies_all_nondegenerate`):**
  Whenever `S.ncard = 3`, every `x ∈ S` is nondegenerate (`det (Df(x)) ≠ 0`).
- **Part C (`tang_wang_three_stability_signs`, `tang_wang_three_spectral_stability`):**
  When three distinct positive steady states occur, ordered by increasing first coordinate
  `t₁ < t₂ < t₃`, the residual derivatives satisfy `c - G'(t₁) < 0`, `c - G'(t₂) > 0`,
  `c - G'(t₃) < 0`; every complex eigenvalue of `Df(x(t₁))` and `Df(x(t₃))` has strictly
  negative real part (locally exponentially stable / Hurwitz), while `Df(x(t₂))` has a
  strictly positive real eigenvalue (linearly unstable).
- **Part D (`tang_wang_sublevel_convex`):**
  Corollary 3: for any anchor `t₀ ∈ I`, every strict lower sublevel set of the extended
  anchored secant slope `H(t) = (G(t) - G(t₀)) / (t - t₀)` (`H(t₀) = G'(t₀)`) is convex
  (empty or an interval).
- **Part E (`tang_wang_three_attained_all_odd`, `tang_wang_three_attained_n3`):**
  For every odd `n ≥ 3` and every `m ≥ 2` (and in particular `n = 3, m = 2`), there exists
  an explicit positive physical mass-action rate vector attaining exactly three distinct
  nondegenerate positive steady states with stability pattern (stable, unstable, stable).
-/

@[expose] public section

namespace TangWang

open scoped Matrix

/-- Exact Jacobian matrix `Df(x)` for a physical `SequestrationNetwork n m`. -/
def SequestrationNetwork.jacobian {n m : ℕ} (N : SequestrationNetwork n m) (hm : 1 ≤ m)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (N.toChainParams hm).jacobian x

/-- Hurwitz stability predicate: every complex eigenvalue of `M` has strictly negative real part. -/
def IsHurwitz {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (μ : ℂ) (u : Fin n → ℂ), u ≠ 0 → M.map Complex.ofReal *ᵥ u = μ • u → μ.re < 0

/-- Linear instability predicate: `M` admits a strictly positive real eigenvalue. -/
def HasPosRealEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (μ : ℝ) (u : Fin n → ℝ), 0 < μ ∧ u ≠ 0 ∧ M *ᵥ u = μ • u

/-! ## Part A: Sharp Upper Bound of Three Positive Steady States -/

/-- **Part A (Headline Theorem, Physical Network Form):**
For every odd `n ≥ 3`, every integer `m ≥ 2`, and every positive rate vector
`N : SequestrationNetwork n m`, the set `S` of positive mass-action steady states
is finite and satisfies `S.ncard ≤ 3`. -/
theorem tang_wang_at_most_three_steady_states
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (N : SequestrationNetwork n m) :
    let S := N.posSteadyStates (by omega)
    S.Finite ∧ S.ncard ≤ 3 :=
  (N.toChainParams (by omega)).seqSteadyStates_finite_and_ncard_le_three hn_odd hn3

/-- **Part A (General Rate Form):**
Same sharp upper bound `S.Finite ∧ S.ncard ≤ 3` for arbitrary positive `P : ChainParams n`. -/
theorem tang_wang_at_most_three_steady_states_general
    {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (P : ChainParams n) :
    P.seqSteadyStates.Finite ∧ P.seqSteadyStates.ncard ≤ 3 :=
  P.seqSteadyStates_finite_and_ncard_le_three hn_odd hn3

/-- **Part A Corollary:** No four pairwise distinct positive mass-action steady states exist
for any odd `n ≥ 3`, integer `m ≥ 2`, and positive rate vector `N : SequestrationNetwork n m`. -/
theorem no_four_distinct_steady_states
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (N : SequestrationNetwork n m)
    {x₁ x₂ x₃ x₄ : Fin n → ℝ}
    (h1 : x₁ ∈ N.posSteadyStates (by omega))
    (h2 : x₂ ∈ N.posSteadyStates (by omega))
    (h3 : x₃ ∈ N.posSteadyStates (by omega))
    (h4 : x₄ ∈ N.posSteadyStates (by omega))
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) : False :=
  (N.toChainParams (by omega)).no_four_distinct_seqSteadyStates hn_odd hn3
    h1 h2 h3 h4 h12 h13 h14 h23 h24 h34

/-! ## Part B: Automatic Nondegeneracy at Maximum -/

/-- **Part B (Headline Theorem):**
Whenever a fully open odd-order sequestration network `\widetilde K_{m,n}` (`n ≥ 3` odd, `m ≥ 2`)
attains three positive steady states (`S.ncard = 3`), EVERY steady state `x ∈ S` is nondegenerate:
`det (Df(x)) ≠ 0`. -/
theorem tang_wang_three_implies_all_nondegenerate
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (N : SequestrationNetwork n m)
    (hcard : (N.posSteadyStates (by omega)).ncard = 3) :
    ∀ x ∈ N.posSteadyStates (by omega), (N.jacobian (by omega) x).det ≠ 0 :=
  (N.toChainParams (by omega)).three_implies_all_nondegenerate hn_odd hn3 hcard

/-! ## Part C: Endpoint Signs (`-`, `+`, `-`) and Full Spectral Stability Pattern -/

/-- **Part C (Residual Derivative Signs `-`, `+`, `-`):**
When three distinct positive steady states occur, ordered by increasing first coordinate
`t₁ < t₂ < t₃` in `I = P.domChain`, the scalar residual derivatives satisfy
`c - G'(t₁) < 0`, `c - G'(t₂) > 0`, and `c - G'(t₃) < 0`. -/
theorem tang_wang_three_stability_signs
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (N : SequestrationNetwork n m)
    (hcard : (N.posSteadyStates (by omega)).ncard = 3) :
    let P := N.toChainParams (by omega)
    ∃ t₁ t₂ t₃ : ℝ,
      t₁ ∈ P.domChain ∧ t₂ ∈ P.domChain ∧ t₃ ∈ P.domChain ∧
      t₁ < t₂ ∧ t₂ < t₃ ∧
      N.posSteadyStates (by omega) = {P.chainVec t₁, P.chainVec t₂, P.chainVec t₃} ∧
      P.c - deriv P.terminalLoss t₁ < 0 ∧
      0 < P.c - deriv P.terminalLoss t₂ ∧
      P.c - deriv P.terminalLoss t₃ < 0 := by
  intro P
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, h12, h23, hr₁, hr₂, hr₃, _, hS⟩ :=
    P.exists_three_ordered_roots_of_ncard_eq_three hn_odd hn3 hcard
  obtain ⟨hs₁, hs₂, hs₃⟩ :=
    P.three_roots_residual_deriv_signs hn_odd hn3 ht₁ ht₂ ht₃ h12 h23 hr₁ hr₂ hr₃
  exact ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, h12, h23, hS, hs₁, hs₂, hs₃⟩

/-- **Part C (Full Spectral Stability Pattern):**
When three distinct positive steady states occur, ordered by increasing first coordinate
`x₁ 0 < x₂ 0 < x₃ 0`, all three are nondegenerate (`det (Df(x)) ≠ 0`), the outer two
`x₁, x₃` are Hurwitz stable (`∀ λ ∈ spec(Df), λ.re < 0`), and the middle state `x₂` is
linearly unstable (`∃ λ > 0, λ ∈ spec(Df)`). -/
theorem tang_wang_three_spectral_stability
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (N : SequestrationNetwork n m)
    (hcard : (N.posSteadyStates (by omega)).ncard = 3) :
    ∃ x₁ x₂ x₃ : Fin n → ℝ,
      x₁ ⟨0, by omega⟩ < x₂ ⟨0, by omega⟩ ∧
      x₂ ⟨0, by omega⟩ < x₃ ⟨0, by omega⟩ ∧
      N.posSteadyStates (by omega) = {x₁, x₂, x₃} ∧
      (N.jacobian (by omega) x₁).det ≠ 0 ∧
      (N.jacobian (by omega) x₂).det ≠ 0 ∧
      (N.jacobian (by omega) x₃).det ≠ 0 ∧
      IsHurwitz (N.jacobian (by omega) x₁) ∧
      HasPosRealEigenvalue (N.jacobian (by omega) x₂) ∧
      IsHurwitz (N.jacobian (by omega) x₃) := by
  let P := N.toChainParams (by omega)
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, h12, h23, hr₁, hr₂, hr₃, _, hS⟩ :=
    P.exists_three_ordered_roots_of_ncard_eq_three hn_odd hn3 hcard
  obtain ⟨hs₁, hs₂, hs₃⟩ :=
    P.three_roots_residual_deriv_signs hn_odd hn3 ht₁ ht₂ ht₃ h12 h23 hr₁ hr₂ hr₃
  refine ⟨P.chainVec t₁, P.chainVec t₂, P.chainVec t₃, h12, h23, hS, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (P.det_jacobian_ne_zero_iff hn_odd hn3 ht₁).mpr hs₁.ne
  · exact (P.det_jacobian_ne_zero_iff hn_odd hn3 ht₂).mpr hs₂.ne'
  · exact (P.det_jacobian_ne_zero_iff hn_odd hn3 ht₃).mpr hs₃.ne
  · intro μ u hu heig
    exact P.jacobian_hurwitz_of_residual_deriv_neg hn_odd hn3 ht₁ hs₁ hu heig
  · exact P.jacobian_exists_pos_eigenvalue_of_residual_deriv_pos hn_odd hn3 ht₂ hs₂
  · intro μ u hu heig
    exact P.jacobian_hurwitz_of_residual_deriv_neg hn_odd hn3 ht₃ hs₃ hu heig

/-! ## Part D: Corollary 3 (Convexity of Anchored Secant Sublevel Sets) -/

/-- **Part D (Corollary 3 of `ALL-ODD-ORDERS.md`):**
For any odd `n ≥ 3`, positive `P : ChainParams n`, anchor `t₀ ∈ P.domChain`, and real level `γ`,
the strict lower sublevel set `{t ∈ P.domChain | P.anchoredSecant t₀ t < γ}` is convex
(hence empty or an interval in `ℝ`). -/
theorem tang_wang_sublevel_convex
    {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (P : ChainParams n)
    {t₀ : ℝ} (ht₀ : t₀ ∈ P.domChain) (γ : ℝ) :
    Convex ℝ {t ∈ P.domChain | P.anchoredSecant t₀ t < γ} :=
  P.anchoredSecant_sublevel_convex hn_odd hn3 ht₀ γ

/-! ## Part E: Constructive Attainment (All Odd `n ≥ 3`, All `m ≥ 2`, and Concrete `n = 3, m = 2`) -/

/-- **Part E (Unconditional Attainment for ALL Odd `n ≥ 3` and ALL `m ≥ 2`):**
For every odd `n ≥ 3` and every integer `m ≥ 2`, there exists a positive mass-action rate
vector `N : SequestrationNetwork n m` attaining exactly 3 distinct nondegenerate positive
steady states `x₁, x₂, x₃` (`x₁ 0 < x₂ 0 < x₃ 0`) with stability pattern
(Hurwitz stable, linearly unstable, Hurwitz stable). -/
theorem tang_wang_three_attained_all_odd
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m) :
    ∃ (N : SequestrationNetwork n m) (x₁ x₂ x₃ : Fin n → ℝ),
      (N.posSteadyStates (by omega)).Finite ∧
      (N.posSteadyStates (by omega)).ncard = 3 ∧
      x₁ ⟨0, by omega⟩ < x₂ ⟨0, by omega⟩ ∧
      x₂ ⟨0, by omega⟩ < x₃ ⟨0, by omega⟩ ∧
      N.posSteadyStates (by omega) = {x₁, x₂, x₃} ∧
      (N.jacobian (by omega) x₁).det ≠ 0 ∧
      (N.jacobian (by omega) x₂).det ≠ 0 ∧
      (N.jacobian (by omega) x₃).det ≠ 0 ∧
      IsHurwitz (N.jacobian (by omega) x₁) ∧
      HasPosRealEigenvalue (N.jacobian (by omega) x₂) ∧
      IsHurwitz (N.jacobian (by omega) x₃) := by
  let N := witnessNetwork n m hn3 hm2
  obtain ⟨hfin, hcard⟩ := witnessNetwork_ncard_eq_three hn_odd hn3 hm2
  obtain ⟨x₁, x₂, x₃, h12, h23, hS, hd₁, hd₂, hd₃, hst₁, hst₂, hst₃⟩ :=
    tang_wang_three_spectral_stability hn_odd hn3 hm2 N hcard
  exact ⟨N, x₁, x₂, x₃, hfin, hcard, h12, h23, hS, hd₁, hd₂, hd₃, hst₁, hst₂, hst₃⟩

/-- **Part E (Concrete `n = 3, m = 2` Attainment):**
Explicit instantiation for the minimal odd order `n = 3` and minimal production factor `m = 2`. -/
theorem tang_wang_three_attained_n3 :
    ∃ (N : SequestrationNetwork 3 2) (x₁ x₂ x₃ : Fin 3 → ℝ),
      (N.posSteadyStates (by omega)).Finite ∧
      (N.posSteadyStates (by omega)).ncard = 3 ∧
      x₁ ⟨0, by omega⟩ < x₂ ⟨0, by omega⟩ ∧
      x₂ ⟨0, by omega⟩ < x₃ ⟨0, by omega⟩ ∧
      N.posSteadyStates (by omega) = {x₁, x₂, x₃} ∧
      (N.jacobian (by omega) x₁).det ≠ 0 ∧
      (N.jacobian (by omega) x₂).det ≠ 0 ∧
      (N.jacobian (by omega) x₃).det ≠ 0 ∧
      IsHurwitz (N.jacobian (by omega) x₁) ∧
      HasPosRealEigenvalue (N.jacobian (by omega) x₂) ∧
      IsHurwitz (N.jacobian (by omega) x₃) :=
  tang_wang_three_attained_all_odd (n := 3) (m := 2) ⟨1, rfl⟩ le_rfl le_rfl

/-- **Complete Theorem 1 of `ALL-ODD-ORDERS.md` (All Clauses Combined):**
For every odd `n ≥ 3` and every integer `m ≥ 2`:
1. Every positive rate vector admits at most three distinct positive steady states.
2. Whenever three occur, all three are nondegenerate and, ordered by increasing first coordinate,
   are Hurwitz stable, linearly unstable, and Hurwitz stable.
3. There exist positive rates attaining all three steady states with this exact stability pattern. -/
theorem tang_wang_theorem_1
    {n m : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m) :
    (∀ N : SequestrationNetwork n m,
      (N.posSteadyStates (by omega)).Finite ∧ (N.posSteadyStates (by omega)).ncard ≤ 3) ∧
    (∀ N : SequestrationNetwork n m, (N.posSteadyStates (by omega)).ncard = 3 →
      ∃ x₁ x₂ x₃ : Fin n → ℝ,
        x₁ ⟨0, by omega⟩ < x₂ ⟨0, by omega⟩ ∧
        x₂ ⟨0, by omega⟩ < x₃ ⟨0, by omega⟩ ∧
        N.posSteadyStates (by omega) = {x₁, x₂, x₃} ∧
        (N.jacobian (by omega) x₁).det ≠ 0 ∧
        (N.jacobian (by omega) x₂).det ≠ 0 ∧
        (N.jacobian (by omega) x₃).det ≠ 0 ∧
        IsHurwitz (N.jacobian (by omega) x₁) ∧
        HasPosRealEigenvalue (N.jacobian (by omega) x₂) ∧
        IsHurwitz (N.jacobian (by omega) x₃)) ∧
    (∃ N : SequestrationNetwork n m, (N.posSteadyStates (by omega)).ncard = 3) := by
  refine ⟨fun N => tang_wang_at_most_three_steady_states hn_odd hn3 hm2 N,
    fun N hcard => tang_wang_three_spectral_stability hn_odd hn3 hm2 N hcard, ?_⟩
  obtain ⟨N, _, _, _, _, hcard, _⟩ := tang_wang_three_attained_all_odd hn_odd hn3 hm2
  exact ⟨N, hcard⟩

end TangWang
