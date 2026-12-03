# Are there enough curves (to connect 'points' of f.g. algebras)?: formal statement

[Source problem](https://mathoverflow.net/questions/320149) (2019)

The two given maps to the complex numbers have a common domain, a finitely generated commutative unital associative complex algebra with exactly two idempotents. Does it exist a map ${c : A \rightarrow C}$ (always in ${\cal A}$) with $C$ a curve such that both $f$ and $g$ factor through $c$? (e. such that there are maps ${f', g' : C \rightarrow \mathbb{C}}$ such that ${f' c = f}$ and ${g' c = g}$.).

## What the formal statement says

The statement formalizes the following problem. The two given maps to the complex numbers have a common domain, a finitely generated commutative unital associative complex algebra with exactly two idempotents. Does it exist a map ${c : A \rightarrow C}$ (always in ${\cal A}$) with $C$ a curve such that both $f$ and $g$ factor through $c$? (e. such that there are maps ${f', g' : C \rightarrow \mathbb{C}}$ such that ${f' c = f}$ and ${g' c = g}$.).

## Scope notes

The base field is ℂ. Both algebra carriers lie in the same arbitrary universe. The algebras use comm ring and Algebra ℂ, finite generation is finite type, and the maps are alg homs over ℂ. Connectedness means that the idempotents are precisely the distinct elements zero and one, using idempotent elem. A curve is such a finitely generated connected algebra with ring krull dim equal to one in with a least element adjoined ℕ∞. This allows reducible and nonreduced curves. The two maps may coincide. Factorization uses equality of composed algebra homomorphisms.

The following material from the source is outside the formal statement. the comments' irreducible-variety result and the related notion of rational connectedness.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030005/mo-320149) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174069)

## Verification

Accepted by the official LeftToSolve checker at pin `4e0c3e3b4ce372e6ae494bbbe50de2420942f2e5`. The [Lean statement](statement.lean) has SHA-256 `8e4e520d02eae94b215d13026ad002e340471422b43e366791eff2091729b1ba`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-320149)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
