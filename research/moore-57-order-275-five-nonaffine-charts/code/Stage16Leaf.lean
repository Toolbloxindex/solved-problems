-- SPDX-License-Identifier: Apache-2.0
import Std

namespace Moore57Stage16

def weighted (mu : Fin 11) (e h s : Nat) : Fin 11 :=
  (mu ^ (e * h) - 1) * mu ^ ((e - 1) * s)

/-- Only the first mode contributes to the sum of the five weighted differences. -/
theorem weighted_sum : ∀ mu : Fin 11, ∀ e h : Fin 5,
    mu ∈ ([3, 4, 5, 9] : List (Fin 11)) → 0 < e.val → 0 < h.val →
    ([0, 1, 2, 3, 4].map (weighted mu e.val h.val)).sum =
      if e.val = 1 then 5 * (mu ^ h.val - 1) else 0 := by
  decide

/-- The doubled row fixes the common first-harmonic shift. -/
theorem restored_shift : ∀ total shift : Fin 11,
    5 * (total + 8 * shift) = 0 → shift = 4 * total := by
  decide

#print axioms weighted_sum
#print axioms restored_shift

end Moore57Stage16
