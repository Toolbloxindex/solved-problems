module

public import SantaClaus134.Defs
public import SantaClaus134.Topology
public import SantaClaus134.Phases
public import SantaClaus134.ProductLemma
public import SantaClaus134.TheoremMain
public import SantaClaus134.FarkasLP

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace SantaClaus134

/-- Master summary theorem bundling the complete formalization of the `13/4` Configuration LP
integrality gap for the Santa Claus problem:
1. Theorem 1 (`thm:main`): CLP integrality gap upper bound `13/4` (allocation value `≥ (4/13) * T`).
2. Proposition 7.1 (`prop:lp`): Exact Farkas optimality `x ≥ 1/4` of the six-row factor-revealing LP,
   attained tightly at `(A, B, C_0, U_0, D, 1/4)`, improving `17/5` by `3/20`.
3. Standard 4-player gap-2 lower-bound witness (`CLPFeasible` at `T = 2`, integral optimum `1`). -/
theorem santa_claus_13_4_master :
    (∀ (P R : Type) [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
        (R_p : P → Finset R) (v : R → ℝ),
        (∀ i, 0 ≤ v i) → ∀ {T : ℝ}, 0 < T → CLPFeasible R_p v T →
        HasIntegralAllocation R_p v ((4 / 13 : ℝ) * T)) ∧
    ((∀ a b c u d x, SixRowLPFeasible a b c u d x → (1 / 4 : ℝ) ≤ x) ∧
      SixRowLPFeasible A_const B_const C_const U_const D_const (1 / 4) ∧
      (3 : ℝ) + t_const = 13 / 4 ∧
      (17 / 5 : ℝ) - (3 + t_const) = 3 / 20) ∧
    (CLPFeasible gap2Wants gap2Val 2 ∧
      (∀ τ, HasIntegralAllocation gap2Wants gap2Val τ → τ ≤ 1) ∧
      HasIntegralAllocation gap2Wants gap2Val 1) :=
  ⟨fun _ _ _ _ _ _ R_p v hv _ hT hCLP => santa_claus_clp_gap_13_4 R_p v hv hT hCLP,
   six_row_lp_optimal,
   ⟨gap2_clp_feasible, fun _ h => gap2_integral_le_one h, gap2_integral_one⟩⟩

end SantaClaus134

end
