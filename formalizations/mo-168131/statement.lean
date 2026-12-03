import Mathlib

/-!
# Maximization of the fourth Haar moment by SU(2) coherent states

Source: https://mathoverflow.net/questions/168131 (jjcale, 2014-05-25; CC BY-SA).
Credit: @Toolbloxindex

“Is $F$ maximized by the coherent states of $D$ ?” For every continuous unitary
irreducible representation of SU(2), each of its coherent unit vectors attains
the maximum, over the unit sphere, of the Haar integral of the fourth power of
the modulus of its diagonal matrix coefficient.

Conventions: The natural number `n` is twice the spin, so the representation
space is the complex Euclidean space indexed by `Fin (n + 1)`. SU(2) is
`Matrix.specialUnitaryGroup (Fin 2) ℂ` with its matrix subspace topology and
Borel measurable space. The complex linear action is a Mathlib `Representation`.
Unitarity is norm preservation and continuity is tested on each vector.
Irreducibility is `Representation.IsIrreducible`. A coherent state is a unit
vector in the orbit of a unit vector of weight `n` for the torus
`diag(z, z⁻¹)`, where the weight character is `z ^ n`. The real-valued
functional uses the complex inner product and the Bochner integral with
respect to a probability Haar measure. This fixes the Haar normalization.
The comparison domain of `IsMaxOn` is the full type of unit vectors.

Not stated here: The spin-1 and spin-3/2 remarks about additional maximizers or
uniqueness, the total-spin trace formula, and its parity vanishing remark.
-/

namespace OMA.S_mo_168131

open MeasureTheory

/-- The special unitary group of complex two-by-two matrices. -/
abbrev SU2 := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)

/-- The Borel measurable structure on the matrix subgroup. -/
noncomputable local instance : MeasurableSpace SU2 := borel SU2

/-- The complex Euclidean representation space of spin `n / 2`. -/
abbrev SpinSpace (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))

/-- The unit sphere of the representation space. -/
abbrev UnitState (n : ℕ) := {ψ : SpinSpace n // ‖ψ‖ = 1}

/-- The vector lies in the highest-weight space for the diagonal torus. -/
def HasHighestWeight {n : ℕ} (D : Representation ℂ SU2 (SpinSpace n))
    (v : SpinSpace n) : Prop :=
  ∀ t : SU2,
    ((t : Matrix (Fin 2) (Fin 2) ℂ).IsDiag →
      D t v = ((t : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ^ n • v)

/-- A coherent unit state lies in the SU(2) orbit of a highest-weight unit state. -/
def IsCoherent {n : ℕ} (D : Representation ℂ SU2 (SpinSpace n))
    (ψ : UnitState n) : Prop :=
  ∃ (v : UnitState n) (g : SU2), HasHighestWeight D v ∧ (ψ : SpinSpace n) = D g v

/-- The fourth Haar moment of a unit state's diagonal matrix coefficient. -/
noncomputable def fourthMoment {n : ℕ} (D : Representation ℂ SU2 (SpinSpace n))
    (dg : Measure SU2) (ψ : UnitState n) : ℝ :=
  ∫ g : SU2, ‖inner ℂ (ψ : SpinSpace n) (D g ψ)‖ ^ 4 ∂dg

theorem main :
    ∀ (n : ℕ) (D : Representation ℂ SU2 (SpinSpace n))
      (_ : D.IsIrreducible)
      (_ : ∀ (g : SU2) (v : SpinSpace n), ‖D g v‖ = ‖v‖)
      (_ : ∀ v : SpinSpace n, Continuous (fun g : SU2 => D g v))
      (dg : Measure SU2) [IsProbabilityMeasure dg] [dg.IsHaarMeasure]
      (ψ : UnitState n),
      (IsCoherent D ψ → IsMaxOn (fourthMoment D dg) Set.univ ψ) := by
  sorry

end OMA.S_mo_168131
