-- SPDX-License-Identifier: Apache-2.0
import Std

namespace Moore57Stage19

abbrev F := Fin 5

def chart (a p l s : F) : F := s * (l + s * (p + s * a))

def square (a : F) : F := a*a

/-- The order-two leaf coefficient for charts of degree at most three. -/
theorem central_moment : ∀ a p l d : F,
    -(square (chart a p l 0 - d*0) + square (chart a p l 1 - d*1) +
      square (chart a p l 2 - d*2) + square (chart a p l 3 - d*3) +
      square (chart a p l 4 - d*4)) = p*p + 2*a*(l-d) := by decide

/-- Rank at most one with a zero leaf diagonal forces zero leaf coupling. -/
theorem zero_leaf_coupling : ∀ x y : F, 0*y - x*x = 0 → x = 0 := by decide

/-- The mixed-row correction uses d⁻² = d² and d⁻³ = d. -/
theorem weight_arithmetic : ∀ d : F, d ≠ 0 → (d*d)*(d*d) = 1 ∧ (d*d*d)*d = 1 := by
  decide

/-- The exact stabilized–leaf determinant at a nonzero central twist. -/
theorem determinant_fifty (x y : Int) (sum : x+y = -1) (prod : x*y = -1) :
    (x-7)*(y-7) - 5 = 50 := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm x 7, prod]
  omega

-- A left-null vector for line 31 of all-1.txt, paired with the target v₁ − 4v₄.
def weight : List F := [1,0,0,0,0,0,1,4,0,0]

def line31 : List (List F) := [
  [0,0,3,1,1,3,1,1,2,2], [0,4,4,1,3,4,1,1,0,0], [3,4,0,1,4,4,1,4,1,3],
  [1,1,1,2,1,1,1,2,4,0], [1,3,4,1,4,3,3,4,3,3], [3,4,4,1,3,0,0,3,2,1],
  [1,1,1,1,3,0,3,4,4,4], [1,1,4,2,4,3,4,0,1,1], [2,0,1,4,3,2,4,1,2,0],
  [2,0,3,0,3,1,4,1,0,0]]

def dot (x y : List F) : F := (x.zipWith (· * ·) y).foldl (· + ·) 0

theorem line31_witness :
    (line31.map (dot weight)).all (· == 0) = true ∧
      dot weight [0,0,2,2,1,3,1,4,4,2] = 2 := by decide

#print axioms central_moment
#print axioms zero_leaf_coupling
#print axioms weight_arithmetic
#print axioms determinant_fifty
#print axioms line31_witness

end Moore57Stage19
