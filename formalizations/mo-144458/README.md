# Ultrapowers of Banach spaces without the continuum hypothesis: formal statement

[Source problem](https://mathoverflow.net/questions/144458) (2013)

For each infinite, metrizable, totally disconnected compact space $K$ with no isolated points, the problem asks, ‘I want to know if it is posible to show without CH that $K^\mathcal{U}=\beta N\setminus N$, or that $C(K^\mathcal{U})$ is isomorphic to $\ell_\infty/c_0$, for some $\mathcal{U}$.’.

## What the formal statement says

For every infinite, compact, metrizable, totally disconnected space $K$ with no isolated points, there is a free ultrafilter $\mathcal U$ on $\mathbb N$ such that either $K^{\mathcal U}$ is homeomorphic to $\beta\mathbb N\setminus\mathbb N$ or the real Banach space $C(K^{\mathcal U},\mathbb R)$ is continuously linearly isomorphic to $\ell_\infty/c_0$, regardless of the continuum hypothesis. The space $K^{\mathcal U}$ is the fiber over the point of $\beta\mathbb N$ corresponding to $\mathcal U$ under the Stone–Čech extension of the projection $\mathbb N\times K\to\mathbb N$.

## Scope notes

The index space is discrete $\mathbb{N}$, and the free ultrafilter $\mathcal{U}$ refines the cofinite filter. perfect space expresses the absence of isolated points. Using stone cech, the ultracoproduct is the fiber over $\mathcal{U}$ of the extension of the index projection on the sum $\mathbb{N}\times K$. The point of $\beta\mathbb{N}$ associated with $\mathcal{U}$ is the limit of its image under the Stone–Čech unit. The remainder has the subspace topology off the image of this unit. Equality of spaces means homeomorphism. The scalar field is $\mathbb{R}$, and continuous map uses the compact-open topology, which on the compact fiber is the supremum-norm topology. The bounded sequences are bounded continuous function on $\mathbb{N}$. The quotient is by the range of the inclusion of zero at infty continuous map on $\mathbb{N}$, with the quotient topology. Banach isomorphism means continuous linear equivalence. The proposition is unconditional with respect to CH.

The following material from the source is outside the formal statement. The background assertions about Parovičenko spaces, the Banach ultrapower identification and the isomorphisms under CH, and the comments about other ultrapower constructions and counts of ultrapower types.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175662)

## Verification

Accepted by the official LeftToSolve checker at pin `1d2652fd601d7c219983064d39f3e73b5fc7aaeb`. The [Lean statement](statement.lean) has SHA-256 `3b7af80aa536657811b6e8cd027535b90e1046e5ad7d983c863e163072b20f2f`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-144458)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
