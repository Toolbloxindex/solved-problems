# On the conjugation action on the first congruence subgroup of special linear group over p-adic fields: formal statement

[Source problem](https://mathoverflow.net/questions/467322) (2024)

The parameters are an odd prime $p$, a finite extension $L$ of $\mathbb{Q}_p$, and a non-solvable closed subgroup $G$ of the first congruence subgroup of $\mathrm{SL}_2(\mathcal{O}_L)$. Is there a non-abelian $p'$-group $H$ of ${\rm GL}_{2}(\mathcal{O})$ such that $\bigcap_{h\in H} hGh^{-1}$ is an open subgroup of $G$?

## What the formal statement says

For every odd prime $p$ and finite extension $L/\mathbb Q_p$, let $G$ be any closed, nonsolvable subgroup of the kernel of reduction modulo the maximal ideal of $\mathcal O_L$ in $\mathrm{SL}_2(\mathcal O_L)$. There exists a finite nonabelian subgroup $H$ of $\mathrm{GL}_2(\mathcal O_L)$ of order coprime to $p$ such that $\bigcap_{h\in H}hGh^{-1}$ is open in $G$ for the topology inherited from the maximal-ideal-adic topology.

## Scope notes

The prime is a natural number, $\mathbb{Q}_p$ is Padic p, and finite extensions are fields with a Padic p-algebra structure and finite. Both $\mathcal{O}$ and $\mathcal{O}_L$ denote the integral closure of the p-adic integers p in $L$, along its inclusion through Padic p. Its Jacobson radical is its unique maximal ideal $\mathfrak{m}_L$. The ring of integers has the $\mathfrak{m}_L$-adic topology, and the matrix space has the product topology on its entries. special and general linear groups use the row and column index type the 2 indices starting at zero. The first congruence subgroup is the kernel of reduction modulo $\mathfrak{m}_L$ on the special linear group. It has the subspace topology from that group and $G$ has its subspace topology from the kernel. Solvability and commutativity use the abstract group predicates solvable and mul commutative. A $p'$-group is a finite subgroup whose natural-number cardinality is coprime to $p$. Conjugation uses the standard embedding of the special linear group into the general linear group, and openness is taken in $G$ via pullback along this embedding.

The following material from the source is outside the formal statement. The separate affirmative remarks for open $G$ and for $L=\mathbb{Q}_p$, the assertion about characteristic open subgroups, the assertion that $G$ is pro-$p$, and the cited lifting fact about the Frattini quotient.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-467322) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174271)

## Verification

Accepted by the official LeftToSolve checker at pin `ca48da717fe6b579f74b2bb2943cb96ee2f3e53f`. The [Lean statement](statement.lean) has SHA-256 `b8bb05966997ee06e6a1aab39b242d01fc985943323be44ae7a0d0d488337e6b`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-467322)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
