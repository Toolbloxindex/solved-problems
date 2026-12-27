module

public import BinaryUpcycle.Defs
import BinaryUpcycle

/-!
# Binary Universal Partial Cycles of Diamondicity One at Every Power-of-Two Order

Complete proofs of the four exported results from Zenodo DOI 10.5281/zenodo.24963594,
delegating to the `BinaryUpcycle` library.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open BinaryUpcycle

/-- For every integer `k ≥ 2`, there exists a binary universal partial cycle of
order `2^k` and diamondicity one (Conjecture 9.1 of Fillmore et al.). -/
theorem binary_upcycle_fillmore_conjecture_9_1 (k : ℕ) (hk : 2 ≤ k) :
    ExistsUpcycle (2 ^ k) :=
  BinaryUpcycle.fillmore_conjecture_9_1 k hk

/-- Every binary universal partial cycle of positive order `n` and diamondicity one
has length `2 ^ (n - 1)`. -/
theorem binary_upcycle_length {n L : ℕ} {u : Fin L → Option Bool} (h : IsUpcycle n u)
    (hn : 0 < n) : L = 2 ^ (n - 1) :=
  BinaryUpcycle.upcycle_length h hn

/-- For every integer `k ≥ 2`, there exists a binary universal partial cycle of
order `2^k`, diamondicity one, and exact length `2 ^ (2 ^ k - 1)`. -/
theorem binary_upcycle_fillmore_conjecture_9_1_length (k : ℕ) (hk : 2 ≤ k) :
    ∃ u : Fin (2 ^ (2 ^ k - 1)) → Option Bool, IsUpcycle (2 ^ k) u :=
  BinaryUpcycle.fillmore_conjecture_9_1_length k hk

/-- Explicit order-4 witness `base4` is a binary universal partial cycle of order 4. -/
theorem binary_upcycle_order4 : IsUpcycle 4 base4 :=
  BinaryUpcycle.order4_isUpcycle

#print axioms binary_upcycle_fillmore_conjecture_9_1
#print axioms binary_upcycle_length
#print axioms binary_upcycle_fillmore_conjecture_9_1_length
#print axioms binary_upcycle_order4
