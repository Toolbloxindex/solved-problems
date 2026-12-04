# Deciding isomorphism between graphs which interpret in the pure set: formal statement

[Source problem](https://mathoverflow.net/questions/231864) (2016)

The problem is: is this problem decidable at all?” The claim is that one algorithm takes any two first-order interpretations of graphs in the pure equality structure on the natural numbers, halts, and says whether their quotient graphs are isomorphic.

## What the formal statement says

A single algorithm halts on the codes of any two valid parameter-free first-order graph interpretations in the equality-only structure on $\mathbb N$, returning true exactly when the resulting quotient graphs are isomorphic. Each interpretation specifies a finite tuple domain by a formula, an equivalence relation on that domain, and a symmetric adjacency relation that is invariant under the equivalence in both arguments. Arity zero, empty domains, and loops are allowed.

## Scope notes

The ambient type is ℕ in empty first-order language, with logical equality and no parameters. The arity d : ℕ includes zero. A tuple is indexed by the d indices starting at zero. The formulas have free-variable contexts of sizes d, d + d, and d + d, with the first and second tuples occupying consecutive blocks in each binary formula. The two relations are supported on the interpreted domain, which may be empty. The identification formula defines an equivalence relation there. The edge formula defines a symmetric relation invariant under replacing either endpoint by an equivalent vertex. The given edge criterion permits loops. Vertices are setoid quotients, and graph isomorphism is rel iso on the induced adjacency relations. A description is coded by its arity and the prefix codes of the three formulas. Computable decidability uses Partrec and requires termination and a correct Boolean answer on every pair of valid descriptions.

The following material from the source is outside the formal statement. The categoricity, stability, coordinatization and recursive enumerability observations, the parameter and closure observations, the reduction from arbitrary structures to graphs, the Kneser examples, the variants involving other ambient structures, the one-dimensional answer, and the comments on normal forms for the identification relation.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175653)

## Verification

Accepted by the official LeftToSolve checker at pin `c39d7001d3b4dd852b3dd43b0adb884bdb89c8b8`. The [Lean statement](statement.lean) has SHA-256 `0a769aa9d8f5fc88b2b403322ae54a46379fb4ee444ce348b5ae78dbd6addabd`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-231864)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
