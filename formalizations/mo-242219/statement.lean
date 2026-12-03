import Mathlib

/-!
# Effective almost enumeration of monotone Boolean functions

Source: https://mathoverflow.net/questions/242219 (Alexey Milovanov, 2016-06-14; CC BY-SA).
Credit: @Toolbloxindex

For each number of variables, let $\mathcal{M}(n)$ be the set of monotone Boolean functions,
represented by their truth tables. The question asks for a uniform decoder with the given
index length and runtime bounds.

Can $\mathcal{M}(n)$ be represented as $\mathcal{M}(n) = \{ f(t) | t\in \{0,1\}^k \}$ such that:

1) $k = \log |\mathcal{M}(n)| + O(n)$

2) $f \in DTIME(2^{O(n)})$
?

Conventions: The variable count and index length are naturals, including zero. The Boolean cube
is `Fin n → Bool` with the pointwise order and `false ≤ true`. Each table lists the outputs
in order of increasing binary input value, with coordinate zero the least significant bit.
Index words are read in increasing coordinate order. The exact image is a `Set.range` equality
and allows repeated outputs. The cardinality uses `Fintype.card` on the monotone subtype.
The logarithm is real and base two, and the difference from the index length is big-O of the
real cast of `n` at infinity. One finite deterministic Mathlib TM2 machine receives only the
index word. Its halting output on all specified words is the full truth table, and its step
bound is `C * 2 ^ (d * n)` for fixed natural constants.

Not stated here: nothing.
-/

namespace OMA.S_mo_242219

/-- The Boolean cube with coordinates indexed from zero. -/
abbrev BooleanCube (n : ℕ) := Fin n → Bool

/-- The number of monotone Boolean functions on the cube, including both constants. -/
def monotoneFunctionCount (n : ℕ) : ℕ :=
  letI : DecidablePred (fun g : BooleanCube n → Bool => Monotone g) :=
    fun g => inferInstanceAs (Decidable
      (∀ a b : BooleanCube n, ((∀ i, a i ≤ b i) → g a ≤ g b)))
  Fintype.card {g : BooleanCube n → Bool // Monotone g}

/-- A Boolean function's output bits in increasing order of the binary input value. -/
def truthTable (n : ℕ) (g : BooleanCube n → Bool) : List Bool :=
  (List.range (2 ^ n)).map fun i => g fun j => i.testBit j.val

/-- The set of truth tables of all monotone Boolean functions on the given cube. -/
def monotoneTables (n : ℕ) : Set (List Bool) :=
  Set.range (fun g : {g : BooleanCube n → Bool // Monotone g} => truthTable n g.val)

/-- A finite deterministic TM2 machine halts with the given binary output within the step bound. -/
def outputsWithin (machine : Turing.TM2ComputableAux Bool Bool)
    (input output : List Bool) (bound : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime machine.tm (input.map machine.inputAlphabet.symm)
    (some (output.map machine.outputAlphabet.symm)) bound)

theorem main :
    ∃ (k : ℕ → ℕ) (decode : List Bool → List Bool),
      (∀ n, Set.range (fun t : BooleanCube (k n) => decode (List.ofFn t)) =
        monotoneTables n) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ => (k n : ℝ) - Real.logb 2 (monotoneFunctionCount n : ℝ))
        (fun n : ℕ => (n : ℝ)) ∧
      (∃ (machine : Turing.TM2ComputableAux Bool Bool) (C d : ℕ),
        ∀ (n : ℕ) (t : BooleanCube (k n)),
          outputsWithin machine (List.ofFn t) (decode (List.ofFn t)) (C * 2 ^ (d * n))) := by
  sorry

end OMA.S_mo_242219
