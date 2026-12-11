import PFRTorsion

/-!
# Independent Axiom, Signature, and Non-Vacuity Audit for `PFRTorsion`

Checks exact theorem signatures, non-vacuity witnesses, and Lean 4 kernel axiom dependencies
across every headline theorem and core supporting lemma in all 5 library submodules of `PFRTorsion`.
Every checked declaration must depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace PFRTorsion.Audit

open scoped Pointwise

-- ============================================================================
-- 1. Headline Theorems (Theorems 1 & 2, All Corollaries)
-- ============================================================================

#print axioms PFRTorsion.theorem_1_prime_factorization_asym
#print axioms PFRTorsion.theorem_1_prime_factorization
#print axioms PFRTorsion.corollary_prime_power
#print axioms PFRTorsion.corollary_prime_factorization
#print axioms PFRTorsion.corollary_two_groups
#print axioms PFRTorsion.corollary_two_groups_B2_eight
#print axioms PFRTorsion.corollary_two_groups_covering_diff
#print axioms PFRTorsion.corollary_two_groups_covering_add
#print axioms PFRTorsion.corollary_two_group_lower_bound
#print axioms PFRTorsion.theorem_2_odd_torsion_multi
#print axioms PFRTorsion.theorem_2_odd_torsion_pfr
#print axioms PFRTorsion.theorem_2_odd_torsion_covering
#print axioms PFRTorsion.theorem_2_odd_prime_covering
#print axioms PFRTorsion.corollary_f3_world_record
#print axioms PFRTorsion.corollary_unified_all_torsion

-- ============================================================================
-- 2. Core Supporting Lemmas Across All Submodules
-- ============================================================================

#print axioms PFRTorsion.DKL_nonneg
#print axioms PFRTorsion.H_chain_rule
#print axioms PFRTorsion.I_cmut_nonneg
#print axioms PFRTorsion.H_submodularity
#print axioms PFRTorsion.ruzsaDist_nonneg
#print axioms PFRTorsion.ruzsaDist_fibring_identity
#print axioms PFRTorsion.ruzsaDist_map_le
#print axioms PFRTorsion.ruzsaDist_fibres_le
#print axioms PFRTorsion.ruzsa_submodularity
#print axioms PFRTorsion.kvm_sum
#print axioms PFRTorsion.hom_sum_contraction
#print axioms PFRTorsion.zero_multiDist_eq_uniform_coset
#print axioms PFRTorsion.entropic_bsg
#print axioms PFRTorsion.bukh_self_dilate
#print axioms PFRTorsion.bukhF_closed_form
#print axioms PFRTorsion.exists_min_phi
#print axioms PFRTorsion.tauA_twoSidedAdmissible
#print axioms PFRTorsion.tauA_uniformSubgroup
#print axioms PFRTorsion.exists_shrunk_subgroup
#print axioms PFRTorsion.covering_of_tauA_bound
#print axioms PFRTorsion.chain_power_ensemble
#print axioms PFRTorsion.multidistance_chain_rule
#print axioms PFRTorsion.balanced_dilate_bound

-- ============================================================================
-- 3. Verbatim Headline Signature Checks
-- ============================================================================

/-- Verbatim signature check: Theorem 1 (Prime-Factorization Theorem). -/
example {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {B₁ B₂ : ℝ} (hB₁ : ValidDiagBound.{0} m₁ B₁) (hB₂ : ValidDiagBound.{0} m₂ B₂) :
    ValidDiagBound.{0} (m₁ * m₂) (B₁ + B₂ + 2 + (bukhF (min m₁ m₂) : ℝ)) :=
  theorem_1_prime_factorization hm₁ hm₂ hB₁ hB₂

/-- Verbatim signature check: Corollary 1.1(a) for 2-groups with B(2) <= 8. -/
example {a : ℕ} (ha : 1 ≤ a) (hB₂ : ValidDiagBound.{0} 2 8) :
    ValidDiagBound.{0} (2 ^ a) (13 * (a : ℝ) - 5) :=
  corollary_two_groups_B2_eight ha hB₂

/-- Verbatim signature check: Corollary 1.1(c) matching Omega(log m) lower bound. -/
example {h : ℕ} (hh : 1 ≤ h) :
    let m := 2 ^ (2 * h)
    let A := lowerBoundSet h
    let hA := lowerBoundSet_nonempty h
    A.card = 2 ^ h ∧
    (A + A).card = 2 ^ (h + 1) - 1 ∧
    (A - A).card = 2 ^ (h + 1) - 1 ∧
    ruzsaDist (Dist.uniform A hA) (Dist.uniform A hA) < 1 ∧
    ruzsaDist (Dist.uniform A hA) (Dist.uniform A hA).neg < 1 ∧
    (∀ H : AddSubgroup (ZMod m), (h : ℝ) ≤ 2 * tauA A hA (Dist.uniformSubgroup H)) ∧
    (∀ B : ℝ, ValidDiagBound.{0} m B → (h : ℝ) ≤ B) ∧
    (∀ B : ℝ, ValidSumBound.{0} m B → (h : ℝ) ≤ B) ∧
    (∀ (H : AddSubgroup (ZMod m)) (X : Finset (ZMod m)),
      (Dist.subgroupFinset H).card ≤ A.card →
      (∀ a ∈ A, ∃ x ∈ X, a - x ∈ H) →
      2 ^ h ≤ X.card) :=
  corollary_two_group_lower_bound hh

/-- Verbatim signature check: Theorem 2(a) unconditional O(p^2) odd-torsion PFR. -/
example {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) :
    ValidDiagBound.{0} p (oddTorsionBound p) ∧
    oddTorsionBound p ≤ 10 * (p : ℝ) ^ 2 - 12 * (p : ℝ) ∧
    oddTorsionBound p < 10 * (p : ℝ) ^ 2 ∧
    ValidSumBound.{0} p (oddTorsionSumBound p) ∧
    1 + oddTorsionSumBound p < 10 * (p : ℝ) ^ 2 :=
  theorem_2_odd_torsion_pfr hp3 hodd

/-- Verbatim signature check: Theorem 2(c) unconditional F_3^n world record. -/
example :
    oddTorsionL 3 = 0 ∧
    oddTorsionEta 3 = 1 / 24 ∧
    oddTorsionBound 3 = 48 ∧
    oddTorsionSumBound 3 = 32 ∧
    ValidDiagBound.{0} 3 48 ∧
    ValidSumBound.{0} 3 32 ∧
    (∀ (n : ℕ) (A : Finset (Fin n → ZMod 3)) (_hA : A.Nonempty) (K : ℝ),
      1 ≤ K → ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →
      ∃ (H' : AddSubgroup (Fin n → ZMod 3)) (X : Finset (Fin n → ZMod 3)),
        (Dist.subgroupFinset H').card ≤ A.card ∧
        (X.card : ℝ) ≤ 3 * K ^ (33 : ℝ) ∧
        ∀ a ∈ A, ∃ x ∈ X, a - x ∈ H') :=
  corollary_f3_world_record

/-- Verbatim signature check: Corollary 2.1 unified O(m^2) bound for all m >= 2. -/
example (hB₂ : ValidDiagBound.{0} 2 8) {m : ℕ} (hm : 2 ≤ m) :
    ∃ B_m : ℝ,
      ValidDiagBound.{0} m B_m ∧
      B_m < 10 * (m : ℝ) ^ 2 ∧
      (¬ m.Prime → B_m < 5 * (m : ℝ) ^ 2) ∧
      1 + 2 * B_m < 20 * (m : ℝ) ^ 2 ∧
      (∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
        HasTorsion m G →
        ∀ (A : Finset G) (_hA : A.Nonempty) (K : ℝ),
          1 ≤ K → ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →
          ∃ (H' : AddSubgroup G) (X : Finset G),
            (Dist.subgroupFinset H').card ≤ A.card ∧
            (X.card : ℝ) ≤ (m : ℝ) * K ^ (20 * (m : ℝ) ^ 2) ∧
            ∀ a ∈ A, ∃ x ∈ X, a - x ∈ H') :=
  corollary_unified_all_torsion hB₂ hm

-- ============================================================================
-- 4. Concrete Non-Vacuity Witnesses
-- ============================================================================

/-- Non-vacuity: `ZMod 3` has torsion 3, and Theorem 2 + Theorem 1 yield an
unconditional finite bound for torsion 9 (e.g., `ZMod 9` or `ZMod 3 x ZMod 3`). -/
theorem nonvacuity_torsion_9 :
    HasTorsion 3 (ZMod 3) ∧
    HasTorsion 9 (ZMod 9) ∧
    ValidDiagBound.{0} 9 (48 + 48 + 2 + (bukhF 3 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · intro x; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · have h3 : ValidDiagBound.{0} 3 48 := corollary_f3_world_record.2.2.2.2.1
    have h9 := theorem_1_prime_factorization (m₁ := 3) (m₂ := 3) (by omega) (by omega) h3 h3
    simpa only [min_self] using h9

/-- Non-vacuity: Concrete covering instantiation in `F_3^2` for `A = {0}`. -/
theorem nonvacuity_f3_covering :
    ∃ (H' : AddSubgroup (Fin 2 → ZMod 3)) (X : Finset (Fin 2 → ZMod 3)),
      (Dist.subgroupFinset H').card ≤ ({0} : Finset (Fin 2 → ZMod 3)).card ∧
      (X.card : ℝ) ≤ 3 * (1 : ℝ) ^ (33 : ℝ) ∧
      ∀ a ∈ ({0} : Finset (Fin 2 → ZMod 3)), ∃ x ∈ X, a - x ∈ H' := by
  have hcov := corollary_f3_world_record.{0}.2.2.2.2.2.2 2 {0} (Finset.singleton_nonempty 0) 1 le_rfl
  refine hcov ?_
  have hadd : ({0} : Finset (Fin 2 → ZMod 3)) + {0} = {0} := by simp
  rw [hadd]
  norm_num

#print axioms PFRTorsion.Audit.nonvacuity_torsion_9
#print axioms PFRTorsion.Audit.nonvacuity_f3_covering

end PFRTorsion.Audit
