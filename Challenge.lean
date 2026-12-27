module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# A Configuration LP Integrality Gap of 13/4 for the Santa Claus Problem

Challenge interface for the main theorems of
[A Configuration LP Integrality Gap of 13/4 for the Santa Claus Problem](https://doi.org/10.5281/zenodo.25384559):
- Theorem 1 (`santa_claus_clp_gap_13_4`): Configuration LP integrality gap at most `13/4`.
- Proposition 7.1 (`santa_claus_six_row_lp_optimal`): exact Farkas optimality of the six-row
  factor-revealing pricing LP.
- Gap-2 witness (`santa_claus_gap2_witness`): 4-player, 6-item instance with CLP value `2`
  and integral optimum `1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace SantaClaus134

section CoreDefs

variable {P R : Type*}

/-- Sum of item values over a finite set of items. -/
def setVal (v : R → ℝ) (S : Finset R) : ℝ :=
  ∑ i ∈ S, v i

/-- Valid configurations for player `p` at threshold `T`. -/
noncomputable def validConfigs [DecidableEq R]
    (R_p : P → Finset R) (v : R → ℝ) (T : ℝ) (p : P) : Finset (Finset R) :=
  letI := Classical.decPred (fun C : Finset R => T ≤ setVal v C)
  (R_p p).powerset.filter (fun C => T ≤ setVal v C)

/-- Feasibility of the Configuration Linear Program at threshold `T`. -/
def CLPFeasible [Fintype P] [DecidableEq R]
    (R_p : P → Finset R) (v : R → ℝ) (T : ℝ) : Prop :=
  ∃ x : P → Finset R → ℝ,
    (∀ p C, 0 ≤ x p C) ∧
    (∀ p, (1 : ℝ) ≤ ∑ C ∈ validConfigs R_p v T p, x p C) ∧
    (∀ i : R, ∑ p : P, ∑ C ∈ (validConfigs R_p v T p).filter (i ∈ ·), x p C ≤ 1)

/-- Existence of a disjoint integral allocation giving every player value at least `τ`. -/
def HasIntegralAllocation [DecidableEq R]
    (R_p : P → Finset R) (v : R → ℝ) (τ : ℝ) : Prop :=
  ∃ A : P → Finset R,
    (∀ p, A p ⊆ R_p p) ∧
    (∀ p q, p ≠ q → Disjoint (A p) (A q)) ∧
    (∀ p, τ ≤ setVal v (A p))

end CoreDefs

end SantaClaus134

end

open SantaClaus134

set_option warn.sorry false

/-- Theorem 1 (`thm:main`): For every finite player set `P`, finite item set `R`,
nonnegative item values `v`, desired subsets `R_p`, and positive CLP-feasible threshold `T`,
there exist pairwise disjoint subsets `A_p ⊆ R_p` with `v(A_p) ≥ (4/13) * T` for every `p`. -/
theorem santa_claus_clp_gap_13_4
    {P R : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
    (R_p : P → Finset R) (v : R → ℝ) (hv : ∀ i, 0 ≤ v i)
    {T : ℝ} (hT : 0 < T) (hCLP : CLPFeasible R_p v T) :
    HasIntegralAllocation R_p v ((4 / 13 : ℝ) * T) := by sorry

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
     (17 / 5 : ℝ) - (3 + (1 / 4 : ℝ)) = 3 / 20) := by sorry

/-- Gap-2 witness (Section 7): There exists a 4-player, 6-item nonnegative instance
that is CLP-feasible at threshold `T = 2`, admits an integral allocation of value `1`,
and admits no integral allocation of value strictly greater than `1`. -/
theorem santa_claus_gap2_witness :
    ∃ (R_p : Fin 4 → Finset (Fin 6)) (v : Fin 6 → ℝ),
      (∀ i, 0 ≤ v i) ∧
      CLPFeasible R_p v 2 ∧
      HasIntegralAllocation R_p v 1 ∧
      ∀ τ, HasIntegralAllocation R_p v τ → τ ≤ 1 := by sorry
