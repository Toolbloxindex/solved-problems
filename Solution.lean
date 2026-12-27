module

public import KCrossing

/-!
# NP-completeness of k-switch matrix and k-crossing election recognition for every fixed k >= 4

This module proves the five headline theorems matching `Challenge.lean`, backed by the
complete `KCrossing` library formalizing [the manuscript](https://doi.org/10.5281/zenodo.25018894).
-/

@[expose] public section

open KCrossing

/-- Unified Main Theorem (Constantinescu-Wattenhofer Conjectures 5 and 9). -/
theorem constantinescu_wattenhofer_conjectures_5_and_9
    (k : ℕ) (hk : 4 ≤ k) :
    2 ≤ k / 2 ∧
    (∀ {n m : ℕ} (M : BinaryMatrix n m),
      (HasLinearOneRunOrder M (k / 2) ↔ HasLinearSwitchOrder (unifiedSwitchMatrix k M) k) ∧
      (HasLinearOneRunOrder M (k / 2) ↔ IsKCrossing (unifiedCrossingElection k M) k) ∧
      unifiedRows k n ≤ n + 2 * (k / 2) + 5 ∧
      unifiedCols k m ≤ m + 2 * Nat.choose (2 * (k / 2) + 3) (k / 2)) :=
  KCrossing.main_theorem_constantinescu_wattenhofer_conjectures_5_and_9 k hk

/-- Even-bound reduction (`k = 2 * r`, `r ≥ 2`). -/
theorem k_crossing_even_bounds (r : ℕ) (hr : 2 ≤ r) {n m : ℕ} (M : BinaryMatrix n m) :
    (HasLinearOneRunOrder M r ↔ HasCircularOneRunOrder (appendZeroRow M) r) ∧
    (HasLinearOneRunOrder M r ↔ HasLinearSwitchOrder (appendZeroRow M) (2 * r)) ∧
    (HasLinearOneRunOrder M r ↔ IsKCrossing (matrixToElection (appendZeroRow M)) (2 * r)) :=
  KCrossing.theorem_even_bounds r hr M

/-- Odd-bound reduction (`k = 2 * r + 1`, `r ≥ 2`). -/
theorem k_crossing_odd_bounds (r : ℕ) (hr : 2 ≤ r) {n m : ℕ} (M : BinaryMatrix n m) :
    (HasLinearOneRunOrder M r ↔ HasLinearSwitchOrder (oddGuardMatrix r M) (2 * r + 1)) ∧
    (HasLinearOneRunOrder M r ↔ IsKCrossing (matrixToElection (oddGuardMatrix r M)) (2 * r + 1)) ∧
    oddGuardRows r n = max n (2 * r + 3) + 2 ∧
    oddGuardCols r m = m + 2 * Nat.choose (2 * r + 3) r :=
  KCrossing.theorem_odd_bounds r hr M

/-- Endpoint-Guard Lemma (Lemma 4). -/
theorem endpoint_guard_lemma {r N : ℕ} (hN : 0 < N)
    {s t : Fin N} (hst : s ≠ t) {Q : Finset (Fin N)}
    (hsQ : s ∉ Q) (htQ : t ∉ Q) (hQ : Q.card = 2 * r + 3)
    (π : Equiv.Perm (Fin N)) :
    (∀ a ∈ ({s, t} : Finset (Fin N)), ∀ S ⊆ Q, S.card = r →
      linearSwitches (fun i => guardColumn a S (π i)) ≤ 2 * r + 1) ↔
    placesAtEndpoints hN s t π :=
  KCrossing.endpoint_guard_iff hN hst hsQ htQ hQ π

/-- Paired-candidate matrix-to-election equivalence (Constantinescu-Wattenhofer Lemma 10). -/
theorem matrix_to_election_equivalence {n m : ℕ} (M : BinaryMatrix n m) (k : ℕ) :
    HasLinearSwitchOrder M k ↔ IsKCrossing (matrixToElection M) k :=
  KCrossing.hasLinearSwitchOrder_iff_isKCrossing_matrixToElection M k

#print axioms constantinescu_wattenhofer_conjectures_5_and_9
#print axioms k_crossing_even_bounds
#print axioms k_crossing_odd_bounds
#print axioms endpoint_guard_lemma
#print axioms matrix_to_election_equivalence
