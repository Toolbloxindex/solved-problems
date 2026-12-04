# Are there any 1-decidable algebraic extensions of ℚ which are not decidable?: formal statement

[Source problem](https://mathoverflow.net/questions/386452) (2021)

The problem asks, “are there any known examples of algebraic extensions of $\mathbb{Q}$ which are $1$-decidable but not decidable?” The proposition asserts that some algebraic extension of the rationals has a recursive set of true existential sentences and a nonrecursive set of true first-order sentences.

## What the formal statement says

There is an algebraic extension $K/\mathbb Q$ for which membership in the set of codes of true existential sentences is computable, whereas membership in the set of codes of all true first-order sentences is not computable. Both sets use closed, parameter-free sentences in the ring language and the same prefix encoding, with the existential fragment consisting of a finite, possibly empty existential prefix followed by a quantifier-free formula.

## Scope notes

The extension is a field in Type with a ℚ-algebra structure and algebraic ℚ K, with no restriction on its degree. Truth means realize in standard ring structure on the field. The sentences are closed and parameter-free in the ring language with equality, zero, one, negation, addition, and multiplication. existential selects an existential prefix of any finite length, including zero, over a quantifier-free matrix. The same prefix encoding into lists of natural numbers is used for both truth sets, with bound-variable indices from the n indices starting at zero at binder depth n. Ill-formed codes belong to neither set. Recursiveness is computable pred on List ℕ using its Primcodable instance.

The following material from the source is outside the formal statement. The examples involving a linear order and the rational function field $\mathbb{R}(t)$.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175358)

## Verification

Accepted by the official LeftToSolve checker at pin `97ac413e4af3380c9240bbe7ed9db113943f4391`. The [Lean statement](statement.lean) has SHA-256 `a2d11ea935f0ec46716e5c7e72c647e092e6ad3734e97786076c0758d77bb673`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-386452)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
