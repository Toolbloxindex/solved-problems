# How tightly are decidability and “induction-completeness” linked?: formal statement

[Source problem](https://mathoverflow.net/questions/452326) (2023)

For every natural number $n$ and relation $A$ on $n$-tuples of natural numbers, Problem 1 reads as follows. If $\mathfrak{N}_A$ is decidable, must there be some finite $\{+,A\}$-theory $T$ such that $T$ + the full induction scheme for $\{+,A\}$-formulas axiomatizes $Th(\mathfrak{N}_A$)?

## What the formal statement says

For any natural number $n$ and any $n$-ary relation $A$ on $\mathbb N$, suppose the set of codes of true first-order sentences of $(\mathbb N,+,A)$ is computable. Then there is a finite set of sentences in the language of addition and $A$ whose union with the full induction scheme has, over nonempty structures, exactly the sentences true in $(\mathbb N,+,A)$ as semantic consequences. The scheme allows any finite list of universally quantified parameters and uses an additive left identity as zero and addition by a nonzero element indecomposable under addition as the successor step.

## Scope notes

The domain is natural numbers, including zero, and arities include zero. Tuples are functions from the n indices starting at zero to the domain. The first-order language has equality, one binary function symbol interpreted as natural-number addition, and one relation symbol of arity n interpreted by A. Zero and one are defined in the induction formulas as an additive left identity and a nonzero element indecomposable under addition, respectively. The successor term adds one, and induction ranges over all first-order formulas with a distinguished induction variable and any finite list of universally quantified parameters. Decidability is computable pred on the natural-number codes of true sentences obtained from first-order syntax encoding. The finite theory is a Finset of sentences, and axiomatization means that its union with the induction scheme has precisely the sentences of complete theory of the expansion as semantic consequences over nonempty models.

The following material from the source is outside the formal statement. The introductory decidability and axiomatizability examples, and Problem 2 about strong representability of the characteristic function of A, and the proposed counterexample construction in the comments.

## Status

LeftToSolve PR · [Proof page](https://www.tomdco.com/research/v0.0.202612030007/mo-452326) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189871)

## Verification

Accepted by the official LeftToSolve checker at pin `265a623cd4aaaa17e6fb1dfbdce6b8438f0ad188`. The [Lean statement](statement.lean) has SHA-256 `8d6d98528f15e57d450e6fb18a0e9f7018a41c210aceeb840dc876dd1c04673e`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-452326)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
