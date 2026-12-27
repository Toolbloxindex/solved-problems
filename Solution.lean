module

public import CzabarkaDaryTree

/-!
# Exact Topological Inducibility of `E_6^3` and Disproof of the Arity-Dependence Conjecture

Complete proofs of the five exported results from Zenodo DOI 10.5281/zenodo.25052232,
delegating to the `CzabarkaDaryTree` library.
-/

@[expose] public section

open CzabarkaDaryTree

/-- Theorem 1(a): Universal copy-count bound `5808 * c(E_6^3, T) <= |T|^6 - |T|`, strict for
`|T| >= 2`. -/
theorem czabarka_univ_copyCount_bound (T : TopoTree) :
    5808 * TopoTree.copyCount .E63 T ≤ T.leafCount ^ 6 - T.leafCount ∧
    (TopoTree.copyCount .E63 T : ℝ) ≤ ((T.leafCount : ℝ) ^ 6 - (T.leafCount : ℝ)) / 5808 ∧
    (2 ≤ T.leafCount →
      (TopoTree.copyCount .E63 T : ℝ) < ((T.leafCount : ℝ) ^ 6 - (T.leafCount : ℝ)) / 5808) :=
  ⟨univ_copyCount_bound_nat T, univ_copyCount_bound T, univ_copyCount_bound_strict⟩

/-- Theorem 1(b): Exact closed-form copy count, `O(3^(-2h))` asymptotic density expansion,
and limit `15/121` of `E_6^3` in the complete ternary trees `T_h^(3)`. -/
theorem czabarka_completeTernary_exact_and_asymp :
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

/-- Theorem 1(c): For every integer `d >= 3`, `i_d(E_6^3) = I_d(E_6^3) = J(E_6^3) = 15/121`. -/
theorem czabarka_inducibility_E63_exact {d : ℕ} (hd : 3 ≤ d) :
    strictInducibility d .E63 = 15 / 121 ∧
    dAryInducibility d .E63 = 15 / 121 ∧
    topoInducibility .E63 = 15 / 121 :=
  inducibility_E63_exact hd

/-- Corollary 1: Refutation of Conjecture 1 of Czabarka et al. (2020) for every `d >= 3`. -/
theorem czabarka_disproof_CDSW20_conj1 {d : ℕ} (hd : 3 ≤ d) :
    ¬ (∀ D : TopoTree, D.IsDAry d →
        (∀ k, d ≤ k → strictInducibility k D = strictInducibility d D) →
        D.IsBinary) :=
  disproof_CDSW20_conj1 hd

/-- Corollary 2: Affirmative resolution of Question 2 of Dossou-Olory and Wagner (2019). -/
theorem czabarka_affirmative_DW19_question2 :
    ∃ S : TopoTree, ¬ S.IsStar ∧ ¬ S.IsBinary ∧ topoInducibility S = 15 / 121 :=
  affirmative_DW19_question2

#print axioms czabarka_univ_copyCount_bound
#print axioms czabarka_completeTernary_exact_and_asymp
#print axioms czabarka_inducibility_E63_exact
#print axioms czabarka_disproof_CDSW20_conj1
#print axioms czabarka_affirmative_DW19_question2
