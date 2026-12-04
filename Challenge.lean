module

public import Mathlib

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

open scoped PowerSeries

namespace JacobiDiagonalControls

noncomputable def cubicDisc (a b c d : ℝ) : ℝ :=
  b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

noncomputable def disc (u : ℝ) : ℝ :=
  let a := 2*(2-u)*(1-u)
  let b := 21 - 6*u - 3*u^2
  let c := 14 + 10*u
  let d := (1+u)^2
  cubicDisc a b c d

noncomputable def weight (u : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + u)

noncomputable def diagonal (u : ℝ) : ℕ → ℕ → ℝ :=
  Nat.rec (fun _ => 1)
    (fun _ previous => Nat.rec 0 (fun n residue => residue + weight u (n+1) * previous (n+1)))

end JacobiDiagonalControls

namespace JacobiProjective

open Polynomial JacobiDiagonalControls

noncomputable def step (a b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  X * (1+X) * p.derivative + (C a + C b * X) * p

noncomputable def projective (u : ℝ) : ℕ → ℝ[X] :=
  Nat.rec (monomial 0 (1+u) + monomial 1 2)
    (fun m p => step 1 ((m : ℝ)+3) (step (1+u) ((m : ℝ)+3) p))

noncomputable def inverseCoords : Fin 2 → ℝ[X] := ![X,1-X]

noncomputable def inverse (d : ℕ) (p : ℝ[X]) : ℝ[X] :=
  MvPolynomial.aeval inverseCoords (p.homogenize d)

noncomputable def sourceNumerator (u : ℝ) (m : ℕ) : ℝ[X] :=
  X * inverse (2*m+1) (projective u m)

noncomputable def diagonalSeries (u : ℝ) (m : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk (diagonal u (m+1))

end JacobiProjective

namespace JacobiNegativeGap

open Polynomial JacobiProjective JacobiDiagonalControls

theorem sharp_negative_source_series :
    ∃ l ∈ Set.Ioo (-(121/100) : ℝ) (-(6/5)), disc l = 0 ∧
      ∀ u : ℝ, u < 0 →
        ((∀ m : ℕ, ∃ A : ℝ[X], A.Splits ∧
            (A : ℝ⟦X⟧) = (1-PowerSeries.X)^(3*(m+1)+1)*diagonalSeries u m) ↔ l ≤ u) := by
  sorry

theorem sourceNumerator_at_negOne (m : ℕ) :
    ∃ p : ℝ[X], (sourceNumerator (-1) m) = X^2*p ∧ p.Splits ∧ 0 < p.eval 0 := by
  sorry

end JacobiNegativeGap
