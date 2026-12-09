import CrampeFrappatVinet

/-!
# Audit: Axiom Inspection and Concrete Non-Vacuity Witnesses (`n = 1, 2, 7, 22`)
-/

open CrampeFrappatVinet

-- 1. Axiom audits for every headline theorem and structural isomorphism.
#print axioms CrampeFrappatVinet.centralizerEquiv
#print axioms CrampeFrappatVinet.finrank_C_n
#print axioms CrampeFrappatVinet.φ_n
#print axioms CrampeFrappatVinet.φ_n_surjective
#print axioms CrampeFrappatVinet.φ_n_F_n
#print axioms CrampeFrappatVinet.finite_D_n
#print axioms CrampeFrappatVinet.quotientEquivCentralizer
#print axioms CrampeFrappatVinet.crampe_frappat_vinet_theorem_1
#print axioms CrampeFrappatVinet.crampe_frappat_vinet_theorem_2
#print axioms CrampeFrappatVinet.crampe_frappat_vinet_n7_counterexample

-- 2. Concrete non-vacuity checks at `n = 1, 2, 7` and `m = 2` (`n = 22`).
example : Module.finrank ℂ (C_n 1) = 15 := by
  rw [finrank_C_n 1]; norm_num

example : Module.finrank ℂ (C_n 2) = 65 := by
  rw [finrank_C_n 2]; norm_num

example : Module.finrank ℂ (C_n 7) = 1695 := by
  rw [finrank_C_n 7]; norm_num

example : Function.Surjective (φ_n 1) ∧
    TwoSidedIdeal.ker (φ_n 1) = TwoSidedIdeal.span ({F_n 1} : Set (D_n 1)) := by
  have h := crampe_frappat_vinet_theorem_1 1 (by decide)
  exact ⟨h.1, h.2.2.1⟩

example : Function.Surjective (φ_n 2) ∧
    TwoSidedIdeal.ker (φ_n 2) = TwoSidedIdeal.span ({F_n 2} : Set (D_n 2)) := by
  have h := crampe_frappat_vinet_theorem_1 2 (by decide)
  exact ⟨h.1, h.2.2.1⟩

example : ¬ Function.Bijective (φ_n 7) ∧ 1696 ≤ Module.finrank ℂ (D_n 7) := by
  have h := crampe_frappat_vinet_n7_counterexample
  exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

example : ¬ Function.Bijective (φ_n 22) ∧ 45585 ≤ Module.finrank ℂ (D_n 22) := by
  obtain ⟨_, _, _, _, _, _, _, _, hnbij, _, hdim⟩ := crampe_frappat_vinet_theorem_2 2 (by decide)
  have hD : (22 + 1) ^ 4 - 22 ^ 4 + 1 ≤ Module.finrank ℂ (D_n 22) := hdim
  exact ⟨hnbij, by omega⟩
