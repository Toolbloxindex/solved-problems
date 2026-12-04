# On the Dunford–Pettis property and multiplier algebras: formal statement

[Source problem](https://mathoverflow.net/questions/456388) (2023)

Let $\mathcal A$ be a $C^\ast$-algebra whose dual has the Dunford-Pettis property. Is it possible to show from that if $(y_n)_n$ and $(x_n)_n$ are sequences in $\mathcal A^\ast$ and $M(\mathcal A)$ converging to $0$ with respect to $\sigma(\mathcal A^\ast, \mathcal A^{\ast \ast})$ and $\sigma(M(\mathcal A), \mathcal A^\ast)$, respectively, then $\langle x_n, y_n \rangle \to 0$ as $n \to \infty$?

## What the formal statement says

Let $A$ be a complex $C^*$-algebra, possibly nonunital, whose continuous dual $A^*$ has the Dunford–Pettis property. Regard $M(A)$ as the elements of $A^{**}$ whose left and right products with every element of $A$ lie in the canonical image of $A$. For any weakly null sequence $(y_n)$ in $A^*$ and any sequence $(x_n)$ in $M(A)$ that is weak-* null in $A^{**}$ with predual $A^*$, the scalar evaluations $x_n(y_n)$ tend to zero.

## Scope notes

Algebras are over $\mathbb C$ with optional units, as in a C*-algebra with no unit assumed. Duals are continuous complex-linear duals (the continuous linear dual), and the pairing is evaluation of a bidual element on a dual element. Sequences are indexed by ℕ and convergence is along the direction of increasing indices. The Dunford-Pettis property uses the weakly null sequence characterization, with weak space on both the space and its continuous dual. The multiplier algebra is a subtype of the bidual. For $a\in\mathcal A$, the products $ax$ and $xa$ are evaluated on a functional by precomposing it with left and right multiplication by $a$, respectively, then applying $x$. Each product must be evaluation at an element of $\mathcal A$. The topology on the multiplier subtype is the restriction of weak dual on the bidual with predual $\mathcal A^\ast$. Scalars carry their usual topology.

The following material from the source is outside the formal statement. The bidual's von Neumann algebra structure, the commutative identifications via $C_0(L)$, $\mathcal M(L)$ and $C_b(L)$, the Banach lattice argument, and the comment's finite type I characterization and $c_0$-sum example.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030007/mo-456388) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189871)

## Verification

Accepted by the official LeftToSolve checker at pin `28d164caaec52a5b0f9ad4928ca474f73a6cbf50`. The [Lean statement](statement.lean) has SHA-256 `928ffc28bf2affa4b9e8faa47d77d0332a2708eba3acfce52d2e33422fbbf3d8`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-456388)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
