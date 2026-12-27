module

public import FiniteStarShuffle

/-!
# Constrained Shuffle Reduction for Finite Stars

Complete proofs of the two exported results from Zenodo DOI 10.5281/zenodo.25021105,
delegating to the `FiniteStarShuffle` library.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open FiniteStarShuffle
open scoped BigOperators

/-- For every admissible finite language `F` and occurring letter `a` with no nonempty pure-`a`
word in `F`, one extremal generator `u ∈ F` gives a reduction from every valid unary 3-PARTITION
instance to `CSh[F*]`. -/
theorem amarilli_paperman_finite_star_three_partition {α : Type*} [DecidableEq α]
    (F : Finset (List α)) (a : α) (ha : Admissible F a) :
    ∃ u ∈ F, 0 < (aPart a u).length ∧ 0 < (other a u).length ∧
      (∀ v ∈ F, score (letterWeight a u) v ≤ 0) ∧
      ∀ (n m T : ℕ) (x : Fin n → ℕ), 0 < T → n = 3*m →
        (∀ j, 0 < x j) → (∀ j, 2*x j < T) → (∀ j, T < 4*x j) → (∑ j, x j = m*T) →
        let M := prefixBound F (letterWeight a u)
        let d := (aPart a u).length * (other a u).length
        let S := scaleFor n M d
        ThreePartition x m T ↔ CSh F (instanceWords a u S m T x) :=
  FiniteStarShuffle.finite_star_three_partition F a ha

/-- Exact total length of all words emitted by the reduction gadget `instanceWords`. -/
theorem amarilli_paperman_emitted_size {α ι : Type*} [DecidableEq α] [Fintype ι]
    (a : α) (u : List α) (S m T : ℕ) (x : ι → ℕ)
    (htotal : ∑ j, x j = m*T) :
    (∑ j, (instanceWords a u S m T x j).length) =
      2 * ((aPart a u).length + (other a u).length) * S * m * T :=
  FiniteStarShuffle.emitted_size a u S m T x htotal

#print axioms amarilli_paperman_finite_star_three_partition
#print axioms amarilli_paperman_emitted_size
