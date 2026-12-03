import Mathlib

/-!
# Conjectured minimum lattice-point counts for diameters 21 through 40

Source: https://oeis.org/A123689 (Jean-François Alcover, Jan 08 2018).
Credit: @Toolbloxindex

Using brute force computation and a step size of 1/1000 (though 1/200 suffices), the [conjectured] terms a(21) to a(40) would be: 332, 374, 408, 438, 484, 522, 560, 608, 648, 698, 740, 794, 846, 894, 952, 1006, 1060, 1124, 1184, 1248.

Conventions: Indices and counts are natural numbers. OEIS starts at 1, and the claim
covers exactly 21 through 40, inclusive, in increasing order. The square lattice is
ℤ × ℤ, with unit spacing in the real plane. A circle covers the points of its closed
Euclidean disk of real radius n/2, tested by squared distance. Integer translations
allow the real center to range over [0, 1] × [0, 1]. A translated Finset.range
gives the integer coordinates from −n through n+1 for a finite box containing
every covered lattice point for those centers. The
natural-number sInf takes the minimum of the nonempty set of attainable counts.
The step sizes describe the computation behind the conjecture.

Not stated here: The comparison with A053411, A053414 and A053415, the sequence values
outside 21 through 40, and the notes on related lattices.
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

theorem main :
    (List.range' 21 20).map a =
      [332, 374, 408, 438, 484, 522, 560, 608, 648, 698,
       740, 794, 846, 894, 952, 1006, 1060, 1124, 1184, 1248] := by
  sorry

end OMA.S_oeis_a123689
