module

public import CranstonWestMED

/-!
# Disproof of the Cranston-West MED Decomposition Conjecture

Complete proofs of the five exported results from Zenodo DOI 10.5281/zenodo.25062409,
delegating to the `CranstonWestMED` library.
-/

@[expose] public section

open CranstonWestMED

/-- Theorem 1: A triangle-covering simple cubic graph admits a MED decomposition if and only if
it is properly 3-edge-colorable. -/
theorem cranston_west_theorem1_triangle_covering_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G) (htc : IsTriangleCovering G) :
    HasMED G ↔ HasProper3EdgeColoring G :=
  theorem1_triangle_covering_dichotomy G hcub htc

/-- Explicit 22-vertex counterexample `G22`: cubic, 3-connected, triangle-covering, and
admitting no MED decomposition, disproving Cranston-West Conjecture 9. -/
theorem cranston_west_g22_counterexample :
    IsCubic G22 ∧ Is3Connected G22 ∧ IsTriangleCovering G22 ∧ ¬ HasMED G22 :=
  g22_counterexample

/-- Theorem 4: A partial truncation `Tr_S(Pet)` admits a MED decomposition if and only if `S` is
not a vertex cover of the Petersen graph; among all 1,024 subsets, exactly 76 fail MED and
948 admit MED. -/
theorem cranston_west_theorem4_pet_partial_truncations :
    (∀ S : Finset (Fin 10),
      HasMED (partialTrunc petGraph S) ↔ ¬ petGraph.IsVertexCover (S : Set (Fin 10))) ∧
    (Finset.univ.filter (fun S : Finset (Fin 10) =>
      @decide (¬ HasMED (partialTrunc petGraph S)) (Classical.propDecidable _))).card = 76 ∧
    (Finset.univ.filter (fun S : Finset (Fin 10) =>
      @decide (HasMED (partialTrunc petGraph S)) (Classical.propDecidable _))).card = 948 :=
  ⟨theorem4_pet_partial_truncations, theorem4_pet_counts.1, theorem4_pet_counts.2⟩

/-- Theorem 2: For every even integer `n ≥ 22`, there exists a 3-connected simple cubic
triangle-covering graph on `Fin n` admitting no MED decomposition. -/
theorem cranston_west_theorem2_all_even_counterexamples (n : ℕ) (hn : 22 ≤ n) (heven : Even n) :
    ∃ G : SimpleGraph (Fin n),
      haveI := Classical.decRel G.Adj
      IsCubic G ∧ Is3Connected G ∧ IsTriangleCovering G ∧ ¬ HasMED G :=
  theorem2_all_even_counterexamples n hn heven

/-- Theorem 5: For every odd `k ≥ 5`, truncated Isaacs flower snarks yield 3-connected simple
cubic counterexamples on `Fin (8 * k + 2)` and `Fin (12 * k)`. -/
theorem cranston_west_theorem5_isaacs_min_and_full (k : ℕ) (hk : 5 ≤ k) (hodd : Odd k) :
    (∃ G : SimpleGraph (Fin (8 * k + 2)),
      haveI := Classical.decRel G.Adj; IsCubic G ∧ Is3Connected G ∧ ¬ HasMED G) ∧
    (∃ G : SimpleGraph (Fin (12 * k)),
      haveI := Classical.decRel G.Adj; IsCubic G ∧ Is3Connected G ∧ ¬ HasMED G) :=
  theorem5_isaacs_min_and_full k hk hodd

#print axioms cranston_west_theorem1_triangle_covering_dichotomy
#print axioms cranston_west_g22_counterexample
#print axioms cranston_west_theorem4_pet_partial_truncations
#print axioms cranston_west_theorem2_all_even_counterexamples
#print axioms cranston_west_theorem5_isaacs_min_and_full
