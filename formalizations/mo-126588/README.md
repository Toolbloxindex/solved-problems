# The second homology of a group G and presentation complex of G: formal statement

[Source problem](https://mathoverflow.net/questions/126588) (2013)

Let $G$ be a finitely presentable group. If we assume $H_2(G,Z/pZ) =0$, $p$ is a prime, then can we always find a finite presentation $\mathcal{P}$ of $G$ so that its presentation complex $K_{\mathcal{P}}$ satisfies $H_2(K_{\mathcal{P}},Z/pZ)=0$?

## What the formal statement says

For every finitely presented group $G$ and every prime $p$ with $H_2(G;\mathbb Z/p\mathbb Z)=0$ for trivial coefficients, there is a finite presentation of $G$ whose presentation complex has zero second homology over $\mathbb Z/p\mathbb Z$. Equivalently, the matrix of signed exponent sums for the relators of that presentation has trivial kernel modulo $p$.

## Scope notes

The prime and both finite cell counts are natural numbers. The group may be in any universe, and finite presentability is finitely presented. The coefficients are the integers modulo p. Group homology is group homology of the trivial representation, with ULift placing the coefficients in the universe of the group. A presentation has generators indexed by the m indices starting at zero and relator words in their free group indexed by the n indices starting at zero. The quotient presented group (the range rels) is identified with G by a multiplicative equivalence. The standard presentation complex has one vertex, an oriented edge for each generator and an oriented 2-cell attached along each indexed relator. Its second cellular boundary sends a relator to its vector of signed exponent sums modulo the prime. Its degree-two homology is the kernel of this boundary since there are no 3-cells. Both homology groups vanish when their underlying types are subsingletons.

The following material from the source is outside the formal statement. The comments' observations about the Hopf exact sequence, universal covers, and second homotopy groups.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-126588) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174321)

## Verification

Accepted by the official LeftToSolve checker at pin `53e16ce4ca89b42e570f30475fee471e6bfd942f`. The [Lean statement](statement.lean) has SHA-256 `29cd2512eb6b339721fe61490a222a68d7811aca8334786d3312709748adcb23`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-126588)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
