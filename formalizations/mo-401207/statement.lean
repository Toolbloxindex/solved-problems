import Mathlib

/-!
# Uniform word problem in finitely presented simple groups

Source: https://mathoverflow.net/questions/401207 (Carl-Fredrik Nyberg Brodda, 2021-08-07; CC BY-SA).
Credit: @Toolbloxindex

“Is the word problem uniformly decidable for finitely presented simple groups?” The claim is that one
algorithm takes a finite presentation whose group is simple or trivial and a word in its generators
and their inverses, and halts with a Boolean giving whether the word represents the identity.

Conventions: The generator count is a natural number `n`, with generators indexed by `Fin n` starting
at zero. A word is a finite list of signed generators, with `true` for a generator and `false` for
its inverse, as in Mathlib's `FreeGroup.mk`. The finite list of relator words gives a set of elements
of the free group. Mathlib's `PresentedGroup` quotients by their normal closure. The promise is
`Subsingleton` or Mathlib's `IsSimpleGroup`, as specified in the source comments. Mathlib's
`Partrec` uses its standard `Primcodable` encodings for the generator count, relator list, query word,
and Boolean answer. The input letters carry natural-number indices, and the words quantified in the
claim use only indices less than `n`. The algorithm must halt on the promised inputs.

Not stated here: Kuznetsov's fixed-group result, the uniform algorithm for nontrivial simple groups,
the equivalence with the triviality problem, the general undecidability of the triviality problem,
and the recursively presented variants.
-/

namespace OMA.S_mo_401207

/-- Words in the indexed generators and their inverses. -/
abbrev Word (n : ℕ) := List (Fin n × Bool)

/-- The free group elements represented by the finite list of relator words. -/
def relatorSet {n : ℕ} (relators : List (Word n)) : Set (FreeGroup (Fin n)) :=
  FreeGroup.mk '' {word : Word n | word ∈ relators}

/-- The signed letters of a word with the bounded indices written as natural numbers. -/
def encodeWord {n : ℕ} (word : Word n) : List (ℕ × Bool) :=
  word.map fun letter => (letter.1.val, letter.2)

theorem main :
    ∃ solve : (ℕ × List (List (ℕ × Bool)) × List (ℕ × Bool)) →. Bool,
      Partrec solve ∧
      ∀ (n : ℕ) (relators : List (Word n)),
        let rels := relatorSet relators
        ((Subsingleton (PresentedGroup rels) ∨ IsSimpleGroup (PresentedGroup rels)) →
          ∀ word : Word n, ∃ answer : Bool,
            answer ∈ solve (n, relators.map encodeWord, encodeWord word) ∧
            (answer = true ↔ PresentedGroup.mk rels (FreeGroup.mk word) = 1)) := by
  sorry

end OMA.S_mo_401207
