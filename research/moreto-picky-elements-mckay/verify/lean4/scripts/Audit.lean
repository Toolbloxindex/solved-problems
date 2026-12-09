import MoretoPicky

/-!
# Axiom Audit & Non-Vacuity Verification for `MoretoPicky`

This standalone audit script verifies:
1. Exact `#print axioms` for every core definition and exported theorem across all modules —
   all must depend exclusively on `[propext, Classical.choice, Quot.sound]`.
2. Non-vacuity and concrete instantiation checks (`m = 1`, `m = 3`, exact group orders
   `|G_1| = 30,233,088`, `|N_{G_1}(P_1)| = 41,472`, `|P_1| = 512`, pairwise non-isomorphism,
   exact character counts `0, 932, 1040, 1100` vs `0, 932, 1040, 1148`).
-/

-- Definitions & Master Character Completeness Engine (`Defs.lean`)
#print axioms MoretoPicky.IsPicky.orderOf_eq_prime_pow
#print axioms MoretoPicky.moretoConjecture24_imp_solvable
#print axioms MoretoPicky.moretoConjecture25_imp_24
#print axioms MoretoPicky.mem_Irr_iff_exists_rep
#print axioms MoretoPicky.mem_Irr_iff_exists_fdRep
#print axioms MoretoPicky.card_IrrX_congr
#print axioms MoretoPicky.sum_sq_charDeg_le_card
#print axioms MoretoPicky.Irr_eq_range_of_sum_sq_eq_card
#print axioms MoretoPicky.card_IrrX_of_complete_orthonormal

-- Group Construction & Pickiness (`Groups.lean`)
#print axioms MoretoPicky.card_groupG
#print axioms MoretoPicky.card_groupH
#print axioms MoretoPicky.groupG_non_isomorphic
#print axioms MoretoPicky.card_sylowPSub
#print axioms MoretoPicky.sylow_eq_heis_smul
#print axioms MoretoPicky.isPicky_of_all_ne_one
#print axioms MoretoPicky.sylowP_not_normal
#print axioms MoretoPicky.range_groupHEmbed_eq_normalizer
#print axioms MoretoPicky.witnessSubG_isPicky
#print axioms MoretoPicky.card_witnessSetG
#print axioms MoretoPicky.image_normalizerPEquiv_witnessSubG

-- Wreath-Product Character Engine (`WreathChars.lean`)
#print axioms MoretoPicky.wreathMatHom_orthonormal
#print axioms MoretoPicky.sum_sq_card_wreathBasis
#print axioms MoretoPicky.three_mul_card_IrrX_wreath3_base

-- Factor Character Tables (`FactorChars.lean`)
#print axioms MoretoPicky.q8MatHom_orthonormal
#print axioms MoretoPicky.sum_sq_card_q8Basis
#print axioms MoretoPicky.factorBMatHom_orthonormal
#print axioms MoretoPicky.sum_sq_card_factorBBasis
#print axioms MoretoPicky.sum_weil1Plus_plane
#print axioms MoretoPicky.sum_weilPlus_heis
#print axioms MoretoPicky.factorTMatHom_orthonormal
#print axioms MoretoPicky.sum_sq_card_factorTBasis
#print axioms MoretoPicky.trace_factorTMatHom_inl_witness
#print axioms MoretoPicky.trace_factorTMatHom_inr_witness

-- Main Disproof Theorems (`MainTheorem.lean`)
#print axioms MoretoPicky.card_IrrX_groupH
#print axioms MoretoPicky.card_IrrX_normalizer
#print axioms MoretoPicky.card_IrrX_groupG
#print axioms MoretoPicky.card_IrrX_groupG_full
#print axioms MoretoPicky.card_IrrX_normalizer_full
#print axioms MoretoPicky.theorem1_moreto_counterexample
#print axioms MoretoPicky.infinite_solvable_counterexamples
#print axioms MoretoPicky.not_moretoConjecture24_solvable
#print axioms MoretoPicky.not_moretoConjecture24
#print axioms MoretoPicky.not_moretoConjecture25

section NonVacuity

open MoretoPicky

/-- Concrete smallest witness `m = 1`: `|G_1| = 30,233,088`, `|N_{G_1}(P_1)| = 41,472`,
`|P_1| = 512`, `|X_1| = 3`, `|Irr_{X_1}(G_1)| = 1100 ≠ 1148 = |Irr_{X_1}(N_{G_1}(P_1))|`. -/
example :
    Group.IsSolvable (GroupG 1) ∧
    Fintype.card (GroupG 1) = 30233088 ∧
    Fintype.card GroupH = 41472 ∧
    Nat.card (sylowPSub 1) = 512 ∧
    ¬ (sylowP 1 : Subgroup (GroupG 1)).Normal ∧
    Nat.card (witnessSetG 1) = 3 ∧
    (∀ x ∈ witnessSetG 1, IsPicky 2 (sylowP 1) x) ∧
    Nat.card (IrrX (GroupG 1) (witnessSetG 1)) = 1100 ∧
    Nat.card (IrrX (sylowNormalizer (sylowP 1)) (liftToNormalizer (sylowP 1) (witnessSetG 1))) = 1148 := by
  have h1 := theorem1_moreto_counterexample 1 ⟨0, rfl⟩
  refine ⟨h1.1, ?_, card_groupH, ?_, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2⟩
  · rw [h1.2.1]; norm_num
  · rw [card_sylowPSub 1]; norm_num

/-- Concrete proper-subset counts (`|Y| = 0, 1, 2`) for `G_1` and `N_{G_1}(P_1)`: `0, 932, 1040`. -/
example :
    Nat.card (IrrX (GroupG 1) (witnessSubG 1 ∅)) = 0 ∧
    Nat.card (IrrX (GroupG 1) (witnessSubG 1 {0})) = 932 ∧
    Nat.card (IrrX (GroupG 1) (witnessSubG 1 {0, 1})) = 1040 ∧
    Nat.card (IrrX (sylowNormalizer (sylowP 1)) (liftToNormalizer (sylowP 1) (witnessSubG 1 ∅))) = 0 ∧
    Nat.card (IrrX (sylowNormalizer (sylowP 1)) (liftToNormalizer (sylowP 1) (witnessSubG 1 {0}))) = 932 ∧
    Nat.card (IrrX (sylowNormalizer (sylowP 1)) (liftToNormalizer (sylowP 1) (witnessSubG 1 {0, 1}))) = 1040 := by
  have hodd : Odd 1 := ⟨0, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_IrrX_groupG 1 hodd ∅]; simp
  · rw [card_IrrX_groupG 1 hodd {0}]; simp
  · rw [card_IrrX_groupG 1 hodd {0, 1}]; simp
  · rw [card_IrrX_normalizer 1 ∅]; simp
  · rw [card_IrrX_normalizer 1 {0}]; simp
  · rw [card_IrrX_normalizer 1 {0, 1}]; simp

/-- Distinct members `m = 1` and `m = 3` are non-isomorphic solvable counterexamples. -/
example :
    Group.IsSolvable (GroupG 3) ∧
    IsEmpty (GroupG 1 ≃* GroupG 3) ∧
    Nat.card (IrrX (GroupG 3) (witnessSetG 3)) = 1100 ∧
    Nat.card (IrrX (sylowNormalizer (sylowP 3)) (liftToNormalizer (sylowP 3) (witnessSetG 3))) = 1148 := by
  have h3 := theorem1_moreto_counterexample 3 ⟨1, rfl⟩
  exact ⟨h3.1, groupG_non_isomorphic (by decide), h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2⟩

end NonVacuity
