import Kanakubo
import Mathlib.Data.Rat.Defs

/-!
# Standalone Audit & Non-Vacuity Witnesses for `Kanakubo`

1. Prints exact axioms for every major theorem across all 7 library modules (confirming strictly
   `[propext, Classical.choice, Quot.sound]`).
2. Instantiates `kanakubo_conjecture_4_1` on concrete non-symmetric symmetrizable GCMs across all
   three Kac–Moody regimes (finite `B₂`, twisted affine `A₂⁽²⁾`, and hyperbolic/indefinite
   `[[2, -3], [-2, 2]]`) to verify non-vacuity of every hypothesis.
-/

open Kanakubo

-- 1. Axiom audit of all 24 headline declarations
#print axioms Kanakubo.GCM.hasNatSymmetrizer_of_field
#print axioms Kanakubo.betaSingle_eq_betaDouble
#print axioms Kanakubo.betaDouble_sum_eq_zero_iff
#print axioms Kanakubo.nzOp_eq_iterate_unitAction
#print axioms Kanakubo.kanakubo_lemma_3_2_1
#print axioms Kanakubo.kanakubo_lemma_3_2_2
#print axioms Kanakubo.kanakubo_lemma_3_2_3
#print axioms Kanakubo.lemma3_orbit_eq
#print axioms Kanakubo.R_P_comp_L_P_succ
#print axioms Kanakubo.ker_R_P_zero
#print axioms Kanakubo.ker_R_P_succ
#print axioms Kanakubo.range_R_P_ne
#print axioms Kanakubo.finrank_coker_R_P
#print axioms Kanakubo.symmetric_proposition4
#print axioms Kanakubo.symmetric_orbit_summary
#print axioms Kanakubo.foldForm_beta
#print axioms Kanakubo.symmetrizable_criterion_21_nat
#print axioms Kanakubo.kanakubo_criterion_21
#print axioms Kanakubo.evalForm_betaSingle
#print axioms Kanakubo.fTildeZ_eTildeZ
#print axioms Kanakubo.range_kashiwara_embedding_eq
#print axioms Kanakubo.imKashiwara_eq_sigmaPrime
#print axioms Kanakubo.kanakubo_conjecture_4_1
#print axioms Kanakubo.kanakubo_conjecture_4_1_embedding

-- 2. Non-vacuity witnesses across finite, affine, and indefinite non-symmetric types

namespace AuditWitnesses

/-- Generic rank-2 GCM `[[2, -p], [-q, 2]]` for positive integers `p, q`. -/
def rank2GCM (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : GCM (Fin 2) where
  entry i j :=
    if i = j then 2
    else if i = 0 then -(p : ℤ)
    else -(q : ℤ)
  diag i := by simp
  off_diag_nonpos i j hne := by
    fin_cases i <;> fin_cases j <;> simp_all
  zero_symm i j := by
    fin_cases i <;> fin_cases j <;> simp <;> omega

lemma rank2GCM_symm (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (rank2GCM p q hp hq).IsSymmetrizableOver ℚ := by
  refine ⟨fun i => if i = 0 then (q : ℚ) else (p : ℚ), ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> exact Nat.cast_pos.mpr (by assumption)
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [rank2GCM] <;> ring

def altSeq (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt n (by decide)⟩

lemma altSeq_valid : IsValidSeq altSeq where
  adj_ne n h := by
    have hv := congrArg Fin.val h
    simp [altSeq] at hv
    omega
  inf_many i N := by
    fin_cases i
    · refine ⟨2 * N, by omega, ?_⟩; apply Fin.ext; simp [altSeq]
    · refine ⟨2 * N + 1, by omega, ?_⟩; apply Fin.ext; simp [altSeq]

lemma altSeq_adapted (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    IsAdapted (rank2GCM p q hp hq) altSeq where
  valid := altSeq_valid
  alt i j hneg r₁ r₂ hlt _ _ hmid := by
    have hdiff : r₂ = r₁ + 1 := by
      by_contra hne
      have hm1 : r₁ < r₁ + 1 := by omega
      have hm2 : r₁ + 1 < r₂ := by omega
      have hnot := hmid (r₁ + 1) hm1 hm2
      have hne_ij : i ≠ j := by
        rintro rfl
        simp [rank2GCM] at hneg
      have h01 : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
        fin_cases i <;> fin_cases j <;> simp_all
      have hval : altSeq (r₁ + 1) = 0 ∨ altSeq (r₁ + 1) = 1 := by
        rcases Fin.exists_fin_two.mp ⟨altSeq (r₁ + 1), rfl⟩ with h | h <;> simp [h]
      rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hval with h | h
        · exact hnot.1 h
        · exact hnot.2 h
      · rcases hval with h | h
        · exact hnot.2 h
        · exact hnot.1 h
    subst hdiff
    exact altSeq_valid.adj_ne r₁

/-- Witness 1 (Finite non-symmetric type `B₂`): `A = [[2, -2], [-1, 2]]`. -/
theorem witness_finite_B2 :
    {a | ImKashiwara (rank2GCM 2 1 (by decide) (by decide)) altSeq altSeq_valid a} =
      MonomialCone (rank2GCM 2 1 (by decide) (by decide)) altSeq altSeq_valid :=
  (kanakubo_conjecture_4_1 (rank2GCM_symm 2 1 (by decide) (by decide))
    (altSeq_adapted 2 1 (by decide) (by decide))).1

/-- Witness 2 (Twisted affine non-symmetric type `A₂⁽²⁾`): `A = [[2, -4], [-1, 2]]`. -/
theorem witness_twisted_affine_A2_2 :
    {a | ImKashiwara (rank2GCM 4 1 (by decide) (by decide)) altSeq altSeq_valid a} =
      MonomialCone (rank2GCM 4 1 (by decide) (by decide)) altSeq altSeq_valid :=
  (kanakubo_conjecture_4_1 (rank2GCM_symm 4 1 (by decide) (by decide))
    (altSeq_adapted 4 1 (by decide) (by decide))).1

/-- Witness 3 (Hyperbolic / indefinite non-symmetric type): `A = [[2, -3], [-2, 2]]`. -/
theorem witness_indefinite_hyperbolic :
    {a | ImKashiwara (rank2GCM 3 2 (by decide) (by decide)) altSeq altSeq_valid a} =
      MonomialCone (rank2GCM 3 2 (by decide) (by decide)) altSeq altSeq_valid :=
  (kanakubo_conjecture_4_1 (rank2GCM_symm 3 2 (by decide) (by decide))
    (altSeq_adapted 3 2 (by decide) (by decide))).1

end AuditWitnesses

#print axioms AuditWitnesses.witness_finite_B2
#print axioms AuditWitnesses.witness_twisted_affine_A2_2
#print axioms AuditWitnesses.witness_indefinite_hyperbolic
