import Mathlib

/-!
# Reduce SAT to SAT with at most one satisfying assignment in polynomial time

Source: https://mathoverflow.net/questions/407498 (retg, 2021-11-01; CC BY-SA).
Credit: @Toolbloxindex

Is it possible to turn, in polynomial time, a SAT instance into a SAT instance that is unsatisfiable if the original was unsatisfiable and that has exactly one satisfying assignment if the original was satisfiable?

Conventions: A SAT instance is a finite Boolean formula with variable identifiers in ℕ, Boolean
constants, negation, conjunction and disjunction. An assignment ranges over exactly the variables
occurring in the formula and is represented by the Mathlib finset of identifiers assigned true.
The input and output use the same prefix encoding over a fixed finite alphabet, with variable
identifiers written in binary, least significant bit first, followed by a delimiter. Zero has an
empty bit list. Polynomial time is deterministic and is measured in input symbols using Mathlib's
`Turing.TM2ComputableInPolyTime`. The output guarantee applies to every input formula.

Not stated here: The randomized reduction with inverse-polynomial success probability mentioned
in the question comment.
-/

namespace OMA.S_mo_407498

/-- A Boolean formula with natural-number variable identifiers. -/
inductive Formula where
  | const (value : Bool)
  | var (identifier : ℕ)
  | neg (formula : Formula)
  | conj (left right : Formula)
  | disj (left right : Formula)

/-- A token in the prefix encoding of a Boolean formula. -/
inductive Symbol where
  | falsity
  | truth
  | neg
  | conj
  | disj
  | var
  | bitZero
  | bitOne
  | endIdentifier

namespace Formula

/-- The finite set of variable identifiers that occur in a formula. -/
def variableIdentifiers : Formula → Finset ℕ
  | .const _ => ∅
  | .var identifier => {identifier}
  | .neg formula => variableIdentifiers formula
  | .conj left right => variableIdentifiers left ∪ variableIdentifiers right
  | .disj left right => variableIdentifiers left ∪ variableIdentifiers right

/-- Evaluate a formula under a Boolean valuation of variable identifiers. -/
def eval (valuation : ℕ → Bool) : Formula → Bool
  | .const value => value
  | .var identifier => valuation identifier
  | .neg formula => !(eval valuation formula)
  | .conj left right => eval valuation left && eval valuation right
  | .disj left right => eval valuation left || eval valuation right

/-- A prefix serialization with a delimited binary payload for each variable identifier. -/
def encode : Formula → List Symbol
  | .const false => [.falsity]
  | .const true => [.truth]
  | .var identifier =>
      [.var] ++ (identifier.bits.map (fun bit => if bit then .bitOne else .bitZero)) ++
        [.endIdentifier]
  | .neg formula => .neg :: encode formula
  | .conj left right => .conj :: (encode left ++ encode right)
  | .disj left right => .disj :: (encode left ++ encode right)

/-- The variables assigned true form a subset of the occurring variables and make the formula true. -/
def Satisfies (formula : Formula) (trueVariables : Finset ℕ) : Prop :=
  trueVariables ⊆ formula.variableIdentifiers ∧
    formula.eval (fun identifier => decide (identifier ∈ trueVariables)) = true

/-- A formula is satisfiable when some assignment to its occurring variables satisfies it. -/
def Satisfiable (formula : Formula) : Prop :=
  ∃ trueVariables : Finset ℕ, formula.Satisfies trueVariables

end Formula

theorem main :
    ∃ transform : Formula → Formula,
      Nonempty (Turing.TM2ComputableInPolyTime Formula.encode Formula.encode transform) ∧
        ∀ original : Formula,
          (¬ original.Satisfiable → ¬ (transform original).Satisfiable) ∧
            (original.Satisfiable →
              ∃! trueVariables : Finset ℕ, (transform original).Satisfies trueVariables) := by
  sorry

end OMA.S_mo_407498
