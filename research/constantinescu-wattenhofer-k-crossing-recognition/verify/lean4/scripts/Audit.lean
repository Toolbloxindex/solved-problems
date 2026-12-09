import KCrossing

/-!
# Independent Audit Script for the `k`-Switch Matrix & `k`-Crossing Election Formalization

Checks the exact types of every headline theorem and concrete separator certificate, and runs
`#print axioms` on every major theorem across all four library modules. Every declaration must
depend strictly on a subset of the three standard Lean 4 kernel foundations
`[propext, Classical.choice, Quot.sound]`.
-/

namespace KCrossing.Audit

-- ============================================================================
-- 1. Headline Theorems (`KCrossing.MainTheorem`)
-- ============================================================================

#print axioms KCrossing.main_theorem_constantinescu_wattenhofer_conjectures_5_and_9
#print axioms KCrossing.unified_k_switch_reduction
#print axioms KCrossing.unified_k_crossing_reduction
#print axioms KCrossing.theorem_even_bounds
#print axioms KCrossing.theorem_odd_bounds
#print axioms KCrossing.guard_column_counts_small
#print axioms KCrossing.separator_M5_10
#print axioms KCrossing.separator_M4_6

-- ============================================================================
-- 2. Core Theorems Across Modules (`Switches`, `OddGuard`, `Election`)
-- ============================================================================

#print axioms KCrossing.linearSwitches_add_endpoints
#print axioms KCrossing.circularSwitches_eq_two_mul_circularOneRuns_of_nonconst
#print axioms KCrossing.linearSwitches_le_two_mul_iff_circularOneRuns_le
#print axioms KCrossing.hasLinearSwitchOrder_two_mul_iff_hasCircularOneRunOrder
#print axioms KCrossing.hasLinearOneRunOrder_iff_hasCircularOneRunOrder_appendZeroRow
#print axioms KCrossing.even_switch_reduction

#print axioms KCrossing.endpoint_guard_sufficiency
#print axioms KCrossing.exists_violating_guard_of_interior
#print axioms KCrossing.endpoint_guard_necessity
#print axioms KCrossing.endpoint_guard_iff
#print axioms KCrossing.card_guardColIndex
#print axioms KCrossing.odd_switch_reduction

#print axioms KCrossing.Election.pairReversals_eq_card_adjacent_reversals
#print axioms KCrossing.matrixToElection_order_iff
#print axioms KCrossing.hasLinearSwitchOrder_iff_isKCrossing_matrixToElection
#print axioms KCrossing.isKCrossing_iff_hasLinearSwitchOrder_electionToMatrix

-- ============================================================================
-- 3. Explicit Statement & Type Verification Checks
-- ============================================================================

/-- Check unified headline theorem (Conjectures 5 and 9 for every fixed `k ≥ 4`). -/
example (k : ℕ) (hk : 4 ≤ k) :
    2 ≤ k / 2 ∧
    (∀ {n m : ℕ} (M : BinaryMatrix n m),
      (HasLinearOneRunOrder M (k / 2) ↔ HasLinearSwitchOrder (unifiedSwitchMatrix k M) k) ∧
      (HasLinearOneRunOrder M (k / 2) ↔ IsKCrossing (unifiedCrossingElection k M) k) ∧
      unifiedRows k n ≤ n + 2 * (k / 2) + 5 ∧
      unifiedCols k m ≤ m + 2 * Nat.choose (2 * (k / 2) + 3) (k / 2)) :=
  main_theorem_constantinescu_wattenhofer_conjectures_5_and_9 k hk

/-- Check Endpoint-Guard Lemma (Lemma 4) exact iff statement. -/
example {r N : ℕ} (hN : 0 < N) {s t : Fin N} (hst : s ≠ t) {Q : Finset (Fin N)}
    (hsQ : s ∉ Q) (htQ : t ∉ Q) (hQ : Q.card = 2 * r + 3) (π : Equiv.Perm (Fin N)) :
    (∀ a ∈ ({s, t} : Finset (Fin N)), ∀ S ⊆ Q, S.card = r →
      linearSwitches (fun i => guardColumn a S (π i)) ≤ 2 * r + 1) ↔
    placesAtEndpoints hN s t π :=
  endpoint_guard_iff hN hst hsQ htQ hQ π

/-- Check odd-switch reduction exact dimensions and equivalence. -/
example (r : ℕ) (hr : 2 ≤ r) {n m : ℕ} (M : BinaryMatrix n m) :
    (HasLinearOneRunOrder M r ↔ HasLinearSwitchOrder (oddGuardMatrix r M) (2 * r + 1)) ∧
    (HasLinearOneRunOrder M r ↔ IsKCrossing (matrixToElection (oddGuardMatrix r M)) (2 * r + 1)) ∧
    oddGuardRows r n = max n (2 * r + 3) + 2 ∧
    oddGuardCols r m = m + 2 * Nat.choose (2 * r + 3) r :=
  theorem_odd_bounds r hr M

/-- Check even-switch & circular-one-run reduction exact equivalence (Conjectures 5, 9, 12). -/
example (r : ℕ) (hr : 2 ≤ r) {n m : ℕ} (M : BinaryMatrix n m) :
    (HasLinearOneRunOrder M r ↔ HasCircularOneRunOrder (appendZeroRow M) r) ∧
    (HasLinearOneRunOrder M r ↔ HasLinearSwitchOrder (appendZeroRow M) (2 * r)) ∧
    (HasLinearOneRunOrder M r ↔ IsKCrossing (matrixToElection (appendZeroRow M)) (2 * r)) :=
  theorem_even_bounds r hr M

/-- Check exact matrix-to-election equivalence for all `k ≥ 1`. -/
example {n m : ℕ} (M : BinaryMatrix n m) (k : ℕ) (_hk : 1 ≤ k) :
    HasLinearSwitchOrder M k ↔ IsKCrossing (matrixToElection M) k :=
  hasLinearSwitchOrder_iff_isKCrossing_matrixToElection M k

/-- Check concrete `M_{5,10}` separator and NO-witness at `k = 4, 5`. -/
example :
    HasLinearOneRunOrder mat5_10 3 ∧ ¬ HasLinearOneRunOrder mat5_10 2 ∧
    HasCircularOneRunOrder mat5_10 2 ∧ ¬ HasCircularOneRunOrder mat5_10 1 ∧
    HasLinearSwitchOrder mat5_10 4 ∧ ¬ HasLinearSwitchOrder mat5_10 3 ∧
    HasCircularOneRunOrder (appendZeroRow mat5_10) 3 ∧
      ¬ HasCircularOneRunOrder (appendZeroRow mat5_10) 2 ∧
    IsKCrossing (matrixToElection mat5_10) 4 ∧ ¬ IsKCrossing (matrixToElection mat5_10) 3 ∧
    ¬ HasLinearSwitchOrder (unifiedSwitchMatrix 4 mat5_10) 4 ∧
      ¬ IsKCrossing (unifiedCrossingElection 4 mat5_10) 4 ∧
    ¬ HasLinearSwitchOrder (unifiedSwitchMatrix 5 mat5_10) 5 ∧
      ¬ IsKCrossing (unifiedCrossingElection 5 mat5_10) 5 :=
  separator_M5_10

/-- Check concrete `M_{4,6}` separator and YES-witness at `k = 4, 5`. -/
example :
    HasLinearOneRunOrder mat4_6 2 ∧ ¬ HasLinearOneRunOrder mat4_6 1 ∧
    HasCircularOneRunOrder mat4_6 2 ∧ ¬ HasCircularOneRunOrder mat4_6 1 ∧
    HasLinearSwitchOrder mat4_6 3 ∧ ¬ HasLinearSwitchOrder mat4_6 2 ∧
    HasCircularOneRunOrder (appendZeroRow mat4_6) 2 ∧
      ¬ HasCircularOneRunOrder (appendZeroRow mat4_6) 1 ∧
    IsKCrossing (matrixToElection mat4_6) 3 ∧ ¬ IsKCrossing (matrixToElection mat4_6) 2 ∧
    HasLinearSwitchOrder (unifiedSwitchMatrix 4 mat4_6) 4 ∧
      IsKCrossing (unifiedCrossingElection 4 mat4_6) 4 ∧
    HasLinearSwitchOrder (unifiedSwitchMatrix 5 mat4_6) 5 ∧
      IsKCrossing (unifiedCrossingElection 5 mat4_6) 5 :=
  separator_M4_6

/-- Check exact small guard column counts `2 * choose (2r+3) r` for `r = 1, 2, 3`. -/
example : oddGuardColCount 1 = 10 ∧ oddGuardColCount 2 = 42 ∧ oddGuardColCount 3 = 168 :=
  guard_column_counts_small

end KCrossing.Audit
