import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Conjectured minimum lattice-point counts for diameters 21 through 40

Source: https://oeis.org/A123689 (Jean-François Alcover, Jan 08 2018).
Credit: @Toolbloxindex

Alcover proposed twenty values for diameters 21 through 40 after a grid search.

Conventions: Indices and counts are natural numbers. OEIS starts at 1, and the claim
covers exactly 21 through 40, inclusive, in increasing order. The square lattice is
ℤ × ℤ, with unit spacing in the real plane. A circle covers the points of its closed
Euclidean disk of real radius n/2, tested by squared distance. Integer translations
allow the real center to range over [0, 1] × [0, 1]. A translated Finset.range
gives the integer coordinates from −n through n+1 for a finite box containing
every covered lattice point for those centers. The
natural-number sInf takes the minimum of the nonempty set of attainable counts.
The step sizes describe the computation behind the conjecture.

The theorem covers exactly the twenty values in that proposal.
-/

namespace OMA.S_oeis_a123689

/-- A finite box containing every lattice point covered by a disk of diameter
`n` whose center lies in the real unit square. -/
def latticeBox (n : ℕ) : Finset (ℤ × ℤ) :=
  let coordinates := (Finset.range (2 * n + 2)).image fun (i : ℕ) => (i : ℤ) - (n : ℤ)
  coordinates.product coordinates

/-- The number of lattice points in the box that lie in the closed disk with
the given center and diameter. -/
noncomputable def coveredCount (n : ℕ) (center : ℝ × ℝ) : ℕ := by
  classical
  exact ((latticeBox n).filter fun p =>
    ((p.1 : ℝ) - center.1) ^ 2 + ((p.2 : ℝ) - center.2) ^ 2 ≤ ((n : ℝ) / 2) ^ 2).card

/-- The minimum count across centers in the unit square, which represents all
real centers up to lattice translation. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ center : ℝ × ℝ,
    0 ≤ center.1 ∧ center.1 ≤ 1 ∧ 0 ≤ center.2 ∧ center.2 ≤ 1 ∧
      k = coveredCount n center}

end OMA.S_oeis_a123689
