# Semidirect product in inverse Galois problem: formal statement

[Source problem](https://mathoverflow.net/questions/466795) (2024)

Given Galois extensions of the rationals with groups $P$ and $H$, where $P$ is second countable and pro-$p$ and $H$ is finite of order prime to $p$, the problem asks “Let $P\rtimes H$ be a semidirect product. Is there a Galois extension $N/\mathbb{Q}$ such that $\text{Gal}(N/\mathbb{Q})\cong P\rtimes H $?

## What the formal statement says

Let $p$ be any prime and let $L$ and $K$ be Galois extensions of ℚ inside an algebraic closure, with Krull Galois groups $P$ and $H$, respectively. Assume $P$ is second countable and every quotient of $P$ by an open normal subgroup is a finite $p$-group, and assume $H$ is finite of order coprime to $p$. For every action of $H$ on $P$ by automorphisms with jointly continuous evaluation, there is a Galois extension $N$ of ℚ inside the same closure whose Krull Galois group is topologically isomorphic to $P⋊H$ with the product topology.

## Scope notes

The prime $p$ is a natural number. The fields $L$, $K$ and $N$ are represented by intermediate fields of $\overline{\mathbb{Q}}/\mathbb{Q}$ with galois. The groups $P$ and $H$ are the respective algebra automorphism groups with Krull topology. Second countability uses second countable topology. For the profinite Galois group $P$, being pro-$p$ means that the quotient of $P$ by each open normal subgroup is finite and satisfies p group p. The order of the finite group $H$ is natural-number cardinality H and is coprime to $p$. Each semidirect product uses a homomorphism $H \to \operatorname{Aut}(P)$ whose action map $H \times P \to P$ is continuous. semidirect product carries the topology induced by its canonical equivalence with $P \times H$. The requested isomorphism is a continuous mul equiv for this topology and the Krull topology on $\operatorname{Gal}(N/\mathbb{Q})$.

The following material from the source is outside the formal statement. The description of the direct product by the compositum, the example from a $p$-adic representation, the finite case attributed to Shafarevich, and the proposed construction by compatible finite Galois extensions with prescribed restriction to $K$.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174229)

## Verification

Accepted by the official LeftToSolve checker at pin `6ced483a317bd1f65e519686ae9318569ff2d076`. The [Lean statement](statement.lean) has SHA-256 `885148eefaedb97ec05e5e8ae73d631933849de489ed2a25aeb78d3cc6f8ddfc`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-466795)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
