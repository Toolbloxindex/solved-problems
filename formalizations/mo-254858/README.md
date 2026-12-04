# Does every non-type-I factor’s projection lattice admit a dense embedding of the standard continuum-collapsing poset: formal statement

[Source problem](https://mathoverflow.net/questions/254858) (2016)

For every non-type-I factor $R$ acting on a separable Hilbert space, the problem is: Must there exist an order-embedding $\phi : C \rightarrow P^+(R)$ whose range is order-dense in the sense relevant to forcing (namely for all $x \in P^+(R)$ there exists $c \in C$ such that $\phi(c) \leq x$)?

## What the formal statement says

Let $R$ be a von Neumann algebra with scalar center on a nonzero separable complex Hilbert space, and suppose its nonzero projections, ordered by inclusion of their ranges, have no minimal element. There is an order embedding $\phi$ from finite sequences of ordinals below the initial ordinal of the continuum, ordered by reverse inclusion of their graphs, into this projection poset such that every nonzero projection $x$ lies above some $\phi(c)$.

## Scope notes

The Hilbert space is a nonzero, complete, separable complex inner product space. von neumann algebra uses unital star subalgebras of bounded operators equal to their bicommutants. A factor has scalar center, and a factor is non-type-I when its poset of nonzero projections has no minimal element. Projections are star projection operators. Each nonzero projection is represented by its range submodule, ordered by inclusion. The continuum is the initial ordinal of continuum in universe zero. The conditions of $C$ are graphs of finite lists of ordinals strictly below that ordinal, indexed from zero by natural numbers. order dual gives reverse graph inclusion. The embedding uses order embedding, with density expressed by the stated pointwise inequality.

The following material from the source is outside the formal statement. The completeness of the full projection lattice, the forcing equivalence consequence, the existence of embeddings preserving unbounded descending chains, the speculation about other forcing posets, and the answer's conditional cases.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174939)

## Verification

Accepted by the official LeftToSolve checker at pin `fba3625afa50522260e2eb5135381ccccbef7b6e`. The [Lean statement](statement.lean) has SHA-256 `b0ca9c6c05b866d141465ac513ae8c0e05fec681b6c6e0b1a964018224bd10fc`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-254858)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
