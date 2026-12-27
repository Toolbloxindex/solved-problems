module

public import AlFranSimpsonTuffley

/-!
# Hypercube Edge-Slide Connectivity: Solution

Proves the four theorems matching `Challenge.lean`, backed by the complete
`AlFranSimpsonTuffley` formalization of [the manuscript](https://doi.org/10.5281/zenodo.25061832).
-/

@[expose] public section

open AlFranSimpsonTuffley

/-- Al Fran, Simpson & Tuffley (2019), Conjecture 8.1 (Main Theorem): for every `n ≥ 1` and every
spanning-tree signature `S : Fin n → ℕ` of `Q_n`, the edge-slide graph `E(S)` is connected if and
only if `S` is irreducible or quasi-irreducible. -/
theorem conjecture_8_1 {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ℕ) (hS : IsSignature S) :
    EdgeSlideGraphConnected S ↔ IsIrreducible S ∨ IsQuasiIrreducible S :=
  AlFranSimpsonTuffley.conjecture_8_1 hn S hS

/-- Conjecture 8.1 (`IsUnsatIrreducible` form): for every `n ≥ 1` and every spanning-tree signature
`S : Fin n → ℕ` of `Q_n`, `E(S)` is connected if and only if `S` reduces to an irreducible
signature by iterated deletion of saturated coordinates. -/
theorem conjecture_8_1_iff_unsatIrreducible {n : ℕ} (hn : 1 ≤ n)
    (S : Fin n → ℕ) (hS : IsSignature S) :
    EdgeSlideGraphConnected S ↔ IsUnsatIrreducible S :=
  AlFranSimpsonTuffley.conjecture_8_1_iff_unsatIrreducible hn S hS

/-- Main sufficiency theorem for irreducible signatures: for every `n ≥ 1` and every irreducible
signature `S : Fin n → ℕ`, the edge-slide graph `E(S)` is connected. -/
theorem edgeSlideGraphConnected_of_irreducible :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {S : Fin n → ℕ}, IsIrreducible S → EdgeSlideGraphConnected S :=
  AlFranSimpsonTuffley.edgeSlideGraphConnected_of_irreducible

/-- Concrete non-vacuity witnesses in dimensions `n = 2, 3, 4, 5` covering quasi-irreducible,
irreducible, and disconnected strictly reducible signatures. -/
theorem conjecture_8_1_concrete_witnesses :
    (IsQuasiIrreducible (![1, 2] : Fin 2 → ℕ) ∧ EdgeSlideGraphConnected (![1, 2] : Fin 2 → ℕ)) ∧
    (IsIrreducible (![2, 2, 3] : Fin 3 → ℕ) ∧ EdgeSlideGraphConnected (![2, 2, 3] : Fin 3 → ℕ)) ∧
    (IsQuasiIrreducible (![1, 2, 4] : Fin 3 → ℕ) ∧ EdgeSlideGraphConnected (![1, 2, 4] : Fin 3 → ℕ)) ∧
    (IsIrreducible (![3, 4, 4, 4] : Fin 4 → ℕ) ∧ EdgeSlideGraphConnected (![3, 4, 4, 4] : Fin 4 → ℕ)) ∧
    (IsSignature (![1, 3, 5, 6] : Fin 4 → ℕ) ∧ ¬ EdgeSlideGraphConnected (![1, 3, 5, 6] : Fin 4 → ℕ)) ∧
    (IsIrreducible (![2, 5, 8, 8, 8] : Fin 5 → ℕ) ∧ EdgeSlideGraphConnected (![2, 5, 8, 8, 8] : Fin 5 → ℕ)) ∧
    (IsSignature (![1, 3, 5, 11, 11] : Fin 5 → ℕ) ∧ ¬ EdgeSlideGraphConnected (![1, 3, 5, 11, 11] : Fin 5 → ℕ)) :=
  ⟨example_dim2_quasi, example_dim3_irred, example_dim3_quasi, example_dim4_irred,
   example_dim4_reducible_disc, example_dim5_irred, example_dim5_reducible_disc⟩

#print axioms _root_.conjecture_8_1
#print axioms _root_.conjecture_8_1_iff_unsatIrreducible
#print axioms _root_.edgeSlideGraphConnected_of_irreducible
#print axioms _root_.conjecture_8_1_concrete_witnesses
