import CzabarkaDaryTree

/-!
# Independent Axiom and Statement Fidelity Audit Script

Verifies exact theorem signatures, concrete non-vacuity control evaluations, and kernel
axiom dependencies across all major exported theorems of `CzabarkaDaryTree`. Every
declaration must depend strictly on standard Lean 4 kernel axioms
`[propext, Classical.choice, Quot.sound]` (or a subset thereof).
-/

namespace CzabarkaDaryTree.Audit

-- ============================================================================
-- 1. Headline Theorems (`CzabarkaDaryTree.Inducibility`)
-- ============================================================================

#print axioms CzabarkaDaryTree.theorem_1_main
#print axioms CzabarkaDaryTree.inducibility_E63_exact
#print axioms CzabarkaDaryTree.disproof_CDSW20_conj1
#print axioms CzabarkaDaryTree.affirmative_DW19_question2

-- ============================================================================
-- 2. Core Theorems Across All Library Modules
-- ============================================================================

-- TopoTree
#print axioms CzabarkaDaryTree.TopoTree.card_leaf
#print axioms CzabarkaDaryTree.TopoTree.restrictOpt_isSome_iff
#print axioms CzabarkaDaryTree.TopoTree.restrictOpt_leafCount
#print axioms CzabarkaDaryTree.TopoTree.restrictOpt_univ
#print axioms CzabarkaDaryTree.TopoTree.Iso.copyCount_eq
#print axioms CzabarkaDaryTree.TopoTree.Iso.density_eq

-- Recursion
#print axioms CzabarkaDaryTree.TopoTree.copyCount_E63_node
#print axioms CzabarkaDaryTree.TopoTree.copyCount_E63_of_isBinary
#print axioms CzabarkaDaryTree.TopoTree.copyCount_E63_of_isStar

-- Inequality
#print axioms CzabarkaDaryTree.merging_lemma
#print axioms CzabarkaDaryTree.six_orbit_sos_identity
#print axioms CzabarkaDaryTree.six_orbit_amgm
#print axioms CzabarkaDaryTree.six_orbit_amgm_eq_iff
#print axioms CzabarkaDaryTree.homog_degree6_bound
#print axioms CzabarkaDaryTree.homog_degree6_eq_iff

-- UpperBound
#print axioms CzabarkaDaryTree.univ_copyCount_bound_int
#print axioms CzabarkaDaryTree.univ_copyCount_bound_int_strict
#print axioms CzabarkaDaryTree.univ_copyCount_bound_nat
#print axioms CzabarkaDaryTree.univ_copyCount_bound
#print axioms CzabarkaDaryTree.univ_copyCount_bound_strict
#print axioms CzabarkaDaryTree.density_E63_le_finite
#print axioms CzabarkaDaryTree.density_E63_le_asymptotic

-- LowerBound
#print axioms CzabarkaDaryTree.completeTernary_copyCount_exact
#print axioms CzabarkaDaryTree.completeTernary_density_asymp
#print axioms CzabarkaDaryTree.completeTernary_density_tendsto
#print axioms CzabarkaDaryTree.augTree_isStrictlyDAry
#print axioms CzabarkaDaryTree.augTree_copyCount_lower
#print axioms CzabarkaDaryTree.augTree_density_lower
#print axioms CzabarkaDaryTree.augTree_density_tendsto

-- Inducibility and Sharpness
#print axioms CzabarkaDaryTree.topoInducibility_E63_le
#print axioms CzabarkaDaryTree.strictInducibility_E63_ge
#print axioms CzabarkaDaryTree.strictInducibility_two_E63
#print axioms CzabarkaDaryTree.dAryInducibility_two_E63

-- NonVacuity Controls
#print axioms CzabarkaDaryTree.copyCount_E63_self
#print axioms CzabarkaDaryTree.density_E63_self
#print axioms CzabarkaDaryTree.copyCount_E63_T2
#print axioms CzabarkaDaryTree.density_E63_T2
#print axioms CzabarkaDaryTree.copyCount_E63_T3
#print axioms CzabarkaDaryTree.copyCount_E63_star6
#print axioms CzabarkaDaryTree.augTree_d4_h2_control
#print axioms CzabarkaDaryTree.treeFilter_neBot_all

-- ============================================================================
-- 3. Explicit Statement Signature & Concrete Non-Vacuity Control Checks
-- ============================================================================

/-- Check Theorem 1(a) in `ℕ` and `ℝ` (including strictness for `|T| >= 2`). -/
example (T : TopoTree) :
    5808 * TopoTree.copyCount .E63 T ≤ T.leafCount ^ 6 - T.leafCount ∧
    (TopoTree.copyCount .E63 T : ℝ) ≤ ((T.leafCount : ℝ) ^ 6 - (T.leafCount : ℝ)) / 5808 ∧
    (2 ≤ T.leafCount →
      (TopoTree.copyCount .E63 T : ℝ) < ((T.leafCount : ℝ) ^ 6 - (T.leafCount : ℝ)) / 5808) :=
  ⟨univ_copyCount_bound_nat T, univ_copyCount_bound T, univ_copyCount_bound_strict⟩

/-- Check Theorem 1(b): closed form, `O(3^(-2h))` asymptotics, and convergence to `15/121`. -/
example :
    (∀ h : ℕ,
      let n : ℝ := (3 : ℝ) ^ h
      (TopoTree.copyCount .E63 (completeTernary h) : ℝ) =
        (n ^ 6 - n) / 5808 - (n ^ 5 - n) / 640 + (n ^ 4 - n) / 208 - (n ^ 3 - n) / 192) ∧
    ((fun h : ℕ => TopoTree.density .E63 (completeTernary h) -
      (15 / 121 + (711 / 968) * (3 : ℝ) ^ (-(h : ℤ))))
      =O[Filter.atTop] (fun h : ℕ => (3 : ℝ) ^ (-(2 * (h : ℤ))))) ∧
    Filter.Tendsto (fun h : ℕ => TopoTree.density .E63 (completeTernary h))
      Filter.atTop (nhds (15 / 121)) :=
  ⟨completeTernary_copyCount_exact, completeTernary_density_asymp, completeTernary_density_tendsto⟩

/-- Check strictly `d`-ary augmentation lower bound and convergence for every `d >= 3`. -/
example (d : ℕ) (hd : 3 ≤ d) :
    (∀ h : ℕ, (augTree d hd h).IsStrictlyDAry d) ∧
    (∀ h : ℕ, 2 ≤ h → 15 / 121 - 1440 / (3 : ℝ) ^ h ≤ TopoTree.density .E63 (augTree d hd h)) ∧
    Filter.Tendsto (fun h : ℕ => TopoTree.density .E63 (augTree d hd h))
      Filter.atTop (nhds (15 / 121)) :=
  ⟨augTree_isStrictlyDAry d hd, fun _ hh => augTree_density_lower d hd hh, augTree_density_tendsto d hd⟩

/-- Check Theorem 1(c): `i_d(E_6^3) = I_d(E_6^3) = J(E_6^3) = 15/121` for all `d >= 3`. -/
example (d : ℕ) (hd : 3 ≤ d) :
    strictInducibility d .E63 = 15 / 121 ∧
    dAryInducibility d .E63 = 15 / 121 ∧
    topoInducibility .E63 = 15 / 121 :=
  inducibility_E63_exact hd

/-- Check Corollary 1: disproof of Conjecture 1 of Czabarka et al. (2020) for all `d >= 3`. -/
example (d : ℕ) (hd : 3 ≤ d) :
    ¬ (∀ D : TopoTree, D.IsDAry d →
        (∀ k, d ≤ k → strictInducibility k D = strictInducibility d D) →
        D.IsBinary) :=
  disproof_CDSW20_conj1 hd

/-- Check Corollary 2: affirmative resolution of Question 2 of Dossou-Olory and Wagner (2019). -/
example :
    ∃ S : TopoTree, ¬ S.IsStar ∧ ¬ S.IsBinary ∧ topoInducibility S = 15 / 121 :=
  affirmative_DW19_question2

/-- Check concrete non-vacuity and sharpness controls. -/
example :
    TopoTree.copyCount .E63 .E63 = 1 ∧
    TopoTree.density .E63 .E63 = 1 ∧
    TopoTree.copyCount .E63 (completeTernary 2) = 27 ∧
    TopoTree.density .E63 (completeTernary 2) = 9 / 28 ∧
    TopoTree.copyCount .E63 (completeTernary 3) = 46737 ∧
    TopoTree.copyCount .E63 (.star 6 (by omega)) = 0 ∧
    strictInducibility 2 .E63 = 0 ∧
    strictInducibility 2 .E63 ≠ 15 / 121 ∧
    (augTree 4 (by omega) 2).IsStrictlyDAry 4 ∧
    (augTree 4 (by omega) 2).leafCount = 13 ∧
    TopoTree.copyCount .E63 (augTree 4 (by omega) 2) = 216 :=
  ⟨copyCount_E63_self, density_E63_self, copyCount_E63_T2, density_E63_T2,
   copyCount_E63_T3, copyCount_E63_star6, strictInducibility_two_E63_ne.1,
   strictInducibility_two_E63_ne.2, augTree_d4_h2_control.1,
   augTree_d4_h2_control.2.1, augTree_d4_h2_control.2.2⟩

/-- Check `NeBot` for all three tree filters at every `d >= 3`. -/
example (d : ℕ) (hd : 3 ≤ d) :
    (treeFilter (TopoTree.IsStrictlyDAry d)).NeBot ∧
    (treeFilter (TopoTree.IsDAry d)).NeBot ∧
    (treeFilter (fun _ => True)).NeBot :=
  treeFilter_neBot_all hd

end CzabarkaDaryTree.Audit
