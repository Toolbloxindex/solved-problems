import Mathlib

/-!
# Decidability of choosing integer basis columns

Source: https://mathoverflow.net/questions/445167 (Armin Weiß, 2023-04-20; CC BY-SA).
Credit: @Toolbloxindex

“Is this problem known to be decidable?” The decision problem takes a family of d integer
submodules of ℤ^d and asks whether one can choose one vector from each submodule, in order,
so that the matrix with those columns has determinant ±1, equivalently so that they form
a basis of ℤ^d. The claim is that one total computable algorithm decides this for all inputs.

Conventions: The dimension d is a natural number, including zero. Rows, columns, and
submodules are indexed in order by Fin d. A sub-space is a ℤ-submodule of Fin d → ℤ.
Each submodule is presented as the Submodule.span of a finite list of integer vectors.
Each vector is encoded as a list of its coordinates in order, and the outer list of
generator lists has length d. Computable requires a total computable Boolean function,
whose answers are specified on all inputs encoded this way. Matrix.det is evaluated
over ℤ.

Not stated here: nothing.
-/

namespace OMA.S_mo_445167

/-- Encode a family of generator lists as lists of integer coordinates in index order. -/
def encodeGenerators {d : ℕ} (generators : Fin d → List (Fin d → ℤ)) :
    List (List (List ℤ)) :=
  List.ofFn (fun i => (generators i).map (fun v => List.ofFn v))

/-- The submodules presented by the generator lists admit columns of determinant ±1. -/
def HasUnimodularColumns (d : ℕ) (generators : Fin d → List (Fin d → ℤ)) : Prop :=
  ∃ M : Matrix (Fin d) (Fin d) ℤ,
    (∀ i, (fun row => M row i) ∈ Submodule.span ℤ {v | v ∈ generators i}) ∧
    (M.det = 1 ∨ M.det = -1)

theorem main :
    ∃ algorithm : List (List (List ℤ)) → Bool,
      Computable algorithm ∧
        ∀ (d : ℕ) (generators : Fin d → List (Fin d → ℤ)),
          (algorithm (encodeGenerators generators) = true ↔ HasUnimodularColumns d generators) := by
  sorry

end OMA.S_mo_445167
