-- SPDX-License-Identifier: Apache-2.0
import Std

namespace Moore57Stage18

abbrev F := Fin 5

def absDiff (x y : F) : Nat := min (x - y).val (y - x).val

/-- A triple cannot use three distinct absolute central difference bins. -/
theorem triple_repeats_a_bin : ∀ a b c : F,
    absDiff a b = absDiff a c ∨ absDiff a b = absDiff b c ∨
    absDiff a c = absDiff b c := by decide

abbrev Certificate := Nat × List Nat × List (List F)

-- Columns of B selected by the principal pivots, indexed by input line.
def matching1 : List Certificate := [
    (1, [2, 0, 1], [[4, 4, 4, 3, 2, 4, 3, 3, 0, 0], [0, 1, 4, 0, 2, 3, 1, 2, 0, 0], [1, 0, 4, 4, 2, 4, 4, 2, 4, 4]]),
    (2, [2, 0, 1], [[4, 4, 4, 3, 2, 1, 1, 3, 3, 2], [0, 1, 4, 0, 2, 2, 2, 2, 1, 4], [1, 0, 4, 4, 2, 4, 4, 2, 4, 4]]),
    (3, [1, 4, 0], [[0, 3, 3, 1, 2, 4, 1, 0, 1, 3], [2, 2, 2, 4, 1, 3, 3, 4, 4, 1], [0, 0, 0, 0, 2, 3, 1, 2, 1, 4]]),
    (4, [2, 0, 1], [[4, 4, 4, 3, 2, 4, 3, 3, 0, 0], [0, 1, 4, 0, 2, 3, 1, 2, 0, 0], [1, 0, 4, 4, 2, 4, 4, 2, 4, 4]]),
    (5, [2, 0, 1], [[4, 4, 4, 3, 2, 1, 1, 3, 3, 2], [0, 1, 4, 0, 2, 2, 2, 2, 1, 4], [1, 0, 4, 4, 2, 4, 4, 2, 4, 4]]),
    (31, [1, 2, 0, 3], [[0, 4, 4, 1, 3, 4, 1, 1, 0, 0], [3, 4, 0, 1, 4, 4, 1, 4, 1, 3], [0, 0, 3, 1, 1, 3, 1, 1, 2, 2], [1, 1, 1, 2, 1, 1, 1, 2, 4, 0]]),
    (32, [2, 1, 0], [[0, 1, 3, 3, 0, 0, 1, 3, 4, 0], [3, 0, 1, 1, 4, 2, 2, 2, 4, 0], [0, 3, 0, 0, 2, 1, 4, 1, 0, 3]]),
    (37, [0, 1, 2, 4], [[3, 1, 1, 2, 1, 3, 0, 1, 2, 0], [1, 0, 4, 1, 4, 4, 4, 2, 4, 3], [1, 4, 4, 1, 2, 2, 2, 0, 2, 0], [1, 4, 2, 4, 0, 4, 3, 4, 1, 4]]),
    (38, [1, 0, 2], [[2, 4, 3, 4, 4, 2, 2, 0, 0, 1], [0, 2, 1, 0, 3, 1, 3, 0, 0, 4], [1, 3, 0, 1, 2, 4, 0, 3, 3, 1]]),
    (50, [2, 0, 1, 4], [[4, 0, 4, 1, 2, 3, 3, 0, 2, 4], [0, 3, 4, 1, 4, 2, 2, 2, 4, 0], [3, 0, 0, 1, 2, 4, 3, 3, 4, 1], [4, 2, 2, 4, 0, 3, 2, 4, 1, 0]])
]

def matching2 : List Certificate := [
    (16, [1, 0, 2], [[1, 4, 4, 0, 4, 0, 4, 2, 4, 0], [0, 1, 4, 3, 4, 4, 1, 3, 1, 4], [4, 4, 2, 1, 4, 1, 0, 4, 2, 4]]),
    (17, [1, 0, 2], [[1, 3, 2, 1, 0, 3, 4, 3, 1, 0], [0, 1, 4, 3, 4, 4, 1, 3, 1, 4], [4, 2, 2, 1, 1, 1, 2, 4, 2, 2]]),
    (19, [1, 0, 2], [[1, 4, 4, 0, 4, 0, 4, 2, 4, 0], [0, 1, 1, 4, 4, 3, 1, 3, 4, 4], [1, 4, 0, 3, 1, 4, 1, 1, 2, 4]]),
    (20, [1, 0, 2], [[1, 3, 1, 3, 0, 1, 4, 3, 2, 0], [0, 1, 1, 4, 4, 3, 1, 3, 4, 4], [1, 1, 0, 3, 4, 4, 4, 1, 2, 1]]),
    (22, [0, 1, 2, 4], [[2, 2, 2, 2, 3, 2, 4, 1, 2, 0], [2, 4, 4, 0, 3, 0, 3, 1, 4, 2], [2, 4, 0, 3, 0, 4, 0, 0, 2, 1], [3, 3, 0, 4, 4, 4, 3, 3, 0, 4]]),
    (36, [1, 0, 2, 4], [[1, 4, 4, 0, 0, 3, 0, 1, 4, 1], [0, 1, 1, 2, 0, 1, 2, 2, 1, 3], [1, 4, 0, 3, 2, 0, 4, 0, 2, 0], [0, 0, 2, 1, 2, 2, 1, 4, 2, 4]]),
    (37, [1, 0, 2, 4], [[1, 4, 4, 0, 3, 0, 0, 1, 4, 1], [0, 1, 1, 2, 1, 0, 2, 2, 1, 3], [1, 4, 0, 3, 0, 2, 4, 0, 2, 0], [1, 3, 0, 4, 4, 2, 4, 3, 0, 2]]),
    (38, [0, 1, 2, 4], [[4, 1, 4, 0, 0, 3, 0, 1, 4, 1], [1, 0, 1, 2, 0, 1, 2, 2, 1, 3], [4, 1, 0, 3, 2, 0, 4, 0, 2, 0], [0, 0, 2, 1, 2, 2, 1, 4, 2, 4]]),
    (39, [0, 1, 2, 4], [[4, 1, 4, 0, 3, 0, 0, 1, 4, 1], [1, 0, 1, 2, 1, 0, 2, 2, 1, 3], [4, 1, 0, 3, 0, 2, 4, 0, 2, 0], [3, 1, 0, 4, 4, 2, 4, 3, 0, 2]])
]

def coefficients : Nat → List (List F)
  | 0 => [[]]
  | n+1 => (coefficients n).flatMap fun w =>
      ([0, 1, 2, 3, 4] : List F).map fun a => a :: w

def dot (a b : List F) : F := ((a.zip b).map fun (x, y) => x * y).foldl (· + ·) 0

def combination (columns : List (List F)) (a : List F) : List F :=
  (columns.zip a).foldl (fun row (col, c) =>
    (row.zip col).map fun (x, y) => x + c * y) (List.replicate 10 0)

def check (matching : Nat) (cert : Certificate) : Bool :=
  let (_, indices, columns) := cert
  (coefficients indices.length).all fun a =>
    let q := combination columns a
    let support := (q.filter (· != 0)).length
    let inverseForm := dot a (indices.map fun i => q[i]!)
    let relevant := (support != 0) && support <= 5 && dot q q == 0 &&
      (indices.length != 4 || inverseForm == 0)
    !relevant || (matching == 1 &&
      ((support == 4 && indices.length == 3) || (support == 5 && indices.length == 4)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem two_edges_finite_check : matching2.all (check 2) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem one_edge_finite_check : matching1.all (check 1) = true := by decide

#print axioms triple_repeats_a_bin
#print axioms two_edges_finite_check
#print axioms one_edge_finite_check

end Moore57Stage18
