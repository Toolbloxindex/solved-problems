/- SPDX-License-Identifier: Apache-2.0 -/
import Std

namespace Stage10

theorem stableDisplacementFixed (d e : Nat) (h : d + e = 3)
    (hc : (1 + d) % 5 = e % 5) : d = 1 ∧ e = 2 := by omega

theorem stableDisplacementFree (d e : Nat) (h : d + e = 4)
    (hc : (1 + d) % 5 = e % 5) : d = 4 ∧ e = 0 := by omega

theorem regularDisplacementCounts (n₀ n₁ n₂ n₃ n₄ : Nat)
    (total : n₀ + n₁ + n₂ + n₃ + n₄ = 4)
    (h₀ : n₀ % 3 = 1) (h₁ : n₁ % 3 = 0) (h₂ : n₂ % 3 = 0)
    (h₃ : n₃ % 3 = 0) (h₄ : n₄ % 3 = 0) :
    (n₀ = 4 ∧ n₁ = 0 ∧ n₂ = 0 ∧ n₃ = 0 ∧ n₄ = 0) ∨
    (n₀ = 1 ∧ ((n₁ = 3 ∧ n₂ = 0 ∧ n₃ = 0 ∧ n₄ = 0) ∨
    (n₁ = 0 ∧ n₂ = 3 ∧ n₃ = 0 ∧ n₄ = 0) ∨
    (n₁ = 0 ∧ n₂ = 0 ∧ n₃ = 3 ∧ n₄ = 0) ∨
    (n₁ = 0 ∧ n₂ = 0 ∧ n₃ = 0 ∧ n₄ = 3))) := by omega

-- Each finite index codes a nonzero residue modulo 5 by adding 1.
-- delta^3 is delta⁻¹ mod 5. The powers of 3 enumerate <3> of order 5.
def sign (mu delta c : Fin 4) : Bool :=
  let exp := ((mu.val+1)*(c.val+1)*(delta.val+1)^3) % 5
  let r := (12 - (3^exp)%11) % 11
  r == 1 || r == 3 || r == 4 || r == 5 || r == 9

theorem signsTest : ∀ mu delta eps : Fin 4,
    ((∀ c : Fin 4, sign mu delta c = sign mu eps c) ∨
      (∀ c : Fin 4, sign mu delta c ≠ sign mu eps c)) →
    delta = eps ∨ delta.val + eps.val = 3 := by decide +kernel

#print axioms stableDisplacementFixed
#print axioms stableDisplacementFree
#print axioms regularDisplacementCounts
#print axioms signsTest
end Stage10
