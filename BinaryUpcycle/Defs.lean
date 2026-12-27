module

public import Mathlib.Basic.ExistsUnique
public import Mathlib.Data.Fin.VecNotation

/-!
# Binary Universal Partial Cycles of Diamondicity One at Every Power-of-Two Order

Public definitions for binary universal partial cycles of diamondicity one
(Zenodo DOI 10.5281/zenodo.24963594).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace BinaryUpcycle

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Pattern (n : ℕ) := Fin n → Option Bool

/-- A position in a partial word either is a wildcard or agrees with the bit. -/
def Covers {n : ℕ} (p : Pattern n) (w : Word n) : Prop :=
  ∀ i, p i = none ∨ p i = some (w i)

/-- The window starting at the given cyclic position. -/
def window {n L : ℕ} (u : Fin L → Option Bool) (s : Fin L) : Pattern n :=
  fun i => u ⟨(s.val + i.val) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

/-- Fillmore et al., §2, for alphabet size two and diamondicity one. -/
def IsUpcycle {L : ℕ} (n : ℕ) (u : Fin L → Option Bool) : Prop :=
  (∀ s, ∃! i : Fin n, window u s i = none) ∧
  (∀ w : Word n, ∃! s : Fin L, Covers (window u s) w)

/-- The positive-length circular witness asserted at a given order. -/
def ExistsUpcycle (n : ℕ) : Prop :=
  ∃ (L : ℕ) (_ : 0 < L) (u : Fin L → Option Bool), IsUpcycle n u

/-- Explicit order-4 binary universal partial cycle of length 8 (Fillmore et al., Example 8.5). -/
def base4 : Fin 8 → Option Bool :=
  ![some false, some false, some true, none, some true, some true, some false, none]

end BinaryUpcycle
