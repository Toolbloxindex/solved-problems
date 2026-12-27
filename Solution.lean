module

public import SantaClaus134

/-!
# A Configuration LP Integrality Gap of 13/4 for the Santa Claus Problem

Complete proofs of the three exported main results from
[A Configuration LP Integrality Gap of 13/4 for the Santa Claus Problem](https://doi.org/10.5281/zenodo.25384559),
delegating to the `SantaClaus134` library.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open SantaClaus134

/-- Theorem 1 (`thm:main`): For every finite player set `P`, finite item set `R`,
nonnegative item values `v`, desired subsets `R_p`, and positive CLP-feasible threshold `T`,
there exist pairwise disjoint subsets `A_p ⊆ R_p` with `v(A_p) ≥ (4/13) * T` for every `p`. -/
theorem santa_claus_clp_gap_13_4
    {P R : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
    (R_p : P → Finset R) (v : R → ℝ) (hv : ∀ i, 0 ≤ v i)
    {T : ℝ} (hT : 0 < T) (hCLP : CLPFeasible R_p v T) :
    HasIntegralAllocation R_p v ((4 / 13 : ℝ) * T) :=
  SantaClaus134.santa_claus_clp_gap_13_4 R_p v hv hT hCLP

/-- Proposition 7.1 (`prop:lp`): In the six-row factor-revealing pricing LP with
`M = 5/2` and `q = 5/4`, every feasible nonnegative solution `(a, b, c, u, d, x)` satisfies
`x ≥ 1/4`, attained with all six constraints tight at `(9/8, 17/16, 1, 1/2, 3/8, 1/4)`,
giving gap `3 + 1/4 = 13/4` and improving `17/5` by `3/20`. -/
theorem santa_claus_six_row_lp_optimal :
    (∀ a b c u d x : ℝ,
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ u → 0 ≤ d → 0 ≤ x →
      4 * a + u ≤ 2 * (5 / 2 : ℝ) →
      (5 / 2 : ℝ) ≤ 2 * c + u →
      5 * c ≤ 2 * (5 / 2 : ℝ) →
      2 * b + d ≤ (5 / 2 : ℝ) →
      (5 / 2 : ℝ) ≤ a + c + d →
      (5 / 2 : ℝ) ≤ a + b + (5 / 4 : ℝ) * x →
      (1 / 4 : ℝ) ≤ x) ∧
    (4 * (9 / 8 : ℝ) + (1 / 2 : ℝ) = 2 * (5 / 2 : ℝ) ∧
     (5 / 2 : ℝ) = 2 * (1 : ℝ) + (1 / 2 : ℝ) ∧
     5 * (1 : ℝ) = 2 * (5 / 2 : ℝ) ∧
     2 * (17 / 16 : ℝ) + (3 / 8 : ℝ) = (5 / 2 : ℝ) ∧
     (5 / 2 : ℝ) = (9 / 8 : ℝ) + (1 : ℝ) + (3 / 8 : ℝ) ∧
     (5 / 2 : ℝ) = (9 / 8 : ℝ) + (17 / 16 : ℝ) + (5 / 4 : ℝ) * (1 / 4 : ℝ) ∧
     (3 : ℝ) + (1 / 4 : ℝ) = 13 / 4 ∧
     (17 / 5 : ℝ) - (3 + (1 / 4 : ℝ)) = 3 / 20) := by
  refine ⟨fun a b c u d x ha hb hc hu hd hx h1 h2 h3 h4 h5 h6 =>
      six_row_lp_optimal.1 a b c u d x ⟨ha, hb, hc, hu, hd, hx, h1, h2, h3, h4, h5, h6⟩, ?_⟩
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := six_row_lp_tight_attainment
  obtain ⟨_, _, hgap, himp⟩ := six_row_lp_optimal
  exact ⟨h1, h2, h3, h4, h5, h6, hgap, himp⟩

/-- Gap-2 witness (Section 7): There exists a 4-player, 6-item nonnegative instance
that is CLP-feasible at threshold `T = 2`, admits an integral allocation of value `1`,
and admits no integral allocation of value strictly greater than `1`. -/
theorem santa_claus_gap2_witness :
    ∃ (R_p : Fin 4 → Finset (Fin 6)) (v : Fin 6 → ℝ),
      (∀ i, 0 ≤ v i) ∧
      CLPFeasible R_p v 2 ∧
      HasIntegralAllocation R_p v 1 ∧
      ∀ τ, HasIntegralAllocation R_p v τ → τ ≤ 1 :=
  ⟨gap2Wants, gap2Val, gap2Val_nonneg, gap2_clp_feasible, gap2_integral_one,
    fun _ h => gap2_integral_le_one h⟩

#print axioms _root_.santa_claus_clp_gap_13_4
#print axioms santa_claus_six_row_lp_optimal
#print axioms santa_claus_gap2_witness
