import Heilbronn.Bilinear
import Heilbronn.GoldbergOrientation

namespace Heilbronn

open scoped BigOperators

abbrev Contact := Fin 11 × Fin 11 × Fin 11

def contacts : List Contact := goldbergTriples.filter fun (i, j, k) =>
  decide (|goldbergDet i j k| = 24)

def flatAxis (i : Fin 11) (y : Bool) : Fin 22 :=
  ⟨2 * i.val + (if y then 1 else 0), by have := i.isLt; split <;> omega⟩

def goldbergCoordinate (j : Fin 22) : ℤ :=
  let p := goldbergInt ⟨j.val / 2, by have := j.isLt; omega⟩
  if j.val % 2 = 0 then p.1 else p.2

def wallAxes : List (Fin 22) := (List.finRange 22).filter fun j =>
  decide (goldbergCoordinate j = 0 ∨ goldbergCoordinate j = 18)

private def orientedDet (t : Contact) (p : Fin 11 → Point ℤ) : ℤ :=
  let (i, j, k) := t
  goldbergOrientation i j k * det (p i) (p j) (p k)

private def moveOne (j : Fin 22) (i : Fin 11) : Point ℤ :=
  (if flatAxis i false = j then 1 else 0, if flatAxis i true = j then 1 else 0)

private def shifted (j : Fin 22) (i : Fin 11) : Point ℤ :=
  ((goldbergInt i).1 + (moveOne j i).1, (goldbergInt i).2 + (moveOne j i).2)

/-- Entries of 18 times the contact and wall gradient rows. -/
def gradientColumn (j : Fin 22) : List ℤ :=
  (contacts.map fun t => orientedDet t (shifted j) - orientedDet t goldbergInt) ++
  (wallAxes.map fun i => if i = j then 18 - 2 * goldbergCoordinate i else 0)

private def xyMonomial (x y i : Fin 11) : Point ℤ :=
  (if x = i then 1 else 0, if y = i then 1 else 0)

def qcoefficient (weights : List ℤ) (x y : Fin 11) : ℤ :=
  (contacts.zip weights).foldl (fun acc (t, w) => acc + w * orientedDet t (xyMonomial x y)) 0

structure ContactFacet where
  axis : Fin 22
  upper : Bool
  denominator : ℤ
  weights : List ℤ
  coefficients : Array (Array ℤ)
  vertexBound : VertexBound

def ContactFacet.sign (d : ContactFacet) : ℤ := if d.upper then 1 else -1

def ContactFacet.matrix (d : ContactFacet) (x y : Fin 11) : ℤ :=
  (d.coefficients[x.val]?.getD #[])[y.val]?.getD 0

def ContactFacet.facetInterval (d : ContactFacet) (j : Fin 22) : Interval :=
  if j = d.axis then pointInterval d.sign
  else ⟨if goldbergCoordinate j = 0 then 0 else -1, if goldbergCoordinate j = 18 then 0 else 1⟩

def ContactFacet.xBounds (d : ContactFacet) (i : Fin 11) : Interval := d.facetInterval (flatAxis i false)
def ContactFacet.yBounds (d : ContactFacet) (i : Fin 11) : Interval := d.facetInterval (flatAxis i true)

def ContactFacet.checkDual (d : ContactFacet) : Bool :=
  decide (0 < d.denominator ∧ d.weights.length = 36) &&
  d.weights.all (fun w => decide (0 ≤ w)) &&
  decide (0 < ((d.weights.take 28).foldl (· + ·) 0)) &&
  (List.finRange 22).all (fun j => decide (
    ((gradientColumn j).zip d.weights).foldl (fun acc (g, w) => acc + g * w) 0 =
      if j = d.axis then -18 * d.sign * d.denominator else 0))

def ContactFacet.checkCoefficients (d : ContactFacet) : Bool :=
  (List.finRange 11).all fun x => (List.finRange 11).all fun y =>
    decide (qcoefficient d.weights x y = d.matrix x y)

def ContactFacet.checkRemainder (d : ContactFacet) : Bool :=
  d.vertexBound.check d.matrix d.yBounds (1268 * d.denominator / 15) d.xBounds

theorem ContactFacet.remainder_bound {d : ContactFacet} {x y : Fin 11 → ℝ}
    (h : d.checkRemainder = true) (hpos : 0 < d.denominator)
    (hx : InFormBox d.xBounds x) (hy : InFormBox d.yBounds y) :
    bilinear d.matrix x y / (d.denominator : ℝ) ≤ (1268 : ℝ) / 15 := by
  have h1 := VertexBound.sound h hx hy
  have h2 := Int.ediv_mul_le (1268 * d.denominator) (by decide : (15 : ℤ) ≠ 0)
  have h3 : ((1268 * d.denominator / 15 : ℤ) : ℝ) * 15 ≤ 1268 * (d.denominator : ℝ) := by
    exact_mod_cast h2
  apply (div_le_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < d.denominator)).2
  linarith

#print axioms ContactFacet.remainder_bound

end Heilbronn
