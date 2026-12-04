# Is there a decidable theory of arithmetic with a non-collapsing quantifier hierarchy?: formal statement

[Source problem](https://mathoverflow.net/questions/483443) (2024)

Is there an (ideally reasonably-natural!) expansion of the structure $(\mathbb{N};+)$ in a finite language whose first-order theory is computable but such that, for each $n$, there is a quantifier-rank-$n$ formula in a single free variable not defining the same set as any $<n$-quantifier-rank formula?

## What the formal statement says

There exists an expansion of $(ℕ,+)$ in a finite first-order language with equality for which membership in the set of prefix codes of true sentences is decidable under a numbering that distinguishes symbols of each kind and arity. For every $n ≥ 0$, some prenex formula with exactly one free variable and exactly $n$ maximal blocks of like quantifiers defines a subset of ℕ that no prenex formula with fewer blocks defines in the same variable context. The comparison includes formulas that omit the free variable and permits parameters only through symbols of the language.

## Scope notes

The domain is the standard naturals ℕ, including zero. The one-sorted first-order language has equality and finitely many function and relation symbols in total, with symbol types in Type. A distinguished binary function symbol is interpreted as natural-number addition. complete theory is the set of sentences true in the structure. Its decidability uses computable pred on prefix codes given by lists of natural numbers. Function and relation symbols have injective identifiers within each arity, and the codes record the arity. The decision predicate rejects malformed codes as well as codes of false sentences. The rank ranges over all natural numbers, counting maximal blocks of like quantifiers in a prenex representative, with rank zero for a quantifier-free representative. The witness uses the variable at index zero of the 1 indices starting at zero, with parameters available only through the symbols of the language. Comparisons use the same free-variable context and range over all lower-rank prenex formulas, including those that omit the free variable. Set equality means the formulas agree at every natural-number assignment to that variable. The phrase “ideally reasonably-natural!” expresses a preference.

The following material from the source is outside the formal statement. The hierarchy collapse for the expansion by base-two exponentiation, the discussion of decidability via quantifier elimination, and the comments' discussions of Presburger formulas and a two-sorted ordinal expansion.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174653)

## Verification

Accepted by the official LeftToSolve checker at pin `0e34eefa35fb5930241526bb4568441f7629c25b`. The [Lean statement](statement.lean) has SHA-256 `37b8fd676e3587322d7ca5cc6e793cf84e99553614ba5344a05405381bf86ebd`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-483443)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
