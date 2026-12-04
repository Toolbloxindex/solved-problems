# Base change of an integral scheme of finite type over a field: formal statement

[Source problem](https://mathoverflow.net/questions/293035) (2018)

Let $X$ be an integral scheme of finite type over a field $k$, let $k'$ be a field extension of $k$, and let $X' = X\otimes_k k'$. "Why does each irreducible component of $X'$ have the same dimension of $X$?" The claim is that every irreducible component of $X'$ has dimension equal to that of $X$.

## What the formal statement says

For any integral scheme $X$ of finite type over a field $k$ and any field extension $k'/k$, each irreducible component of $X\times_{\operatorname{Spec}k}\operatorname{Spec}k'$ has the same topological Krull dimension as $X$, with the component given its subspace topology.

## Scope notes

The fields and the scheme use a common universe. A scheme over $k$ has a structure morphism to Spec (.of k). Integrality is integral and finite type means the structure morphism is both locally of finite type and quasi compact. An extension has an Algebra k k' structure, whose field homomorphism induces the map on spectra used in the scheme pullback. Components are the maximal irreducible subsets given by irreducible components. Each has the subspace topology, and both dimensions are topological krull dim, valued in with a least element adjoined ℕ∞.

The following material from the source is outside the formal statement. The introductory observation about possible failure of integrality after base change and the auxiliary claims in the comments about finite extensions, geometric irreducibility, Galois actions, and local dimensions.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-293035) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189719)

## Verification

Accepted by the official LeftToSolve checker at pin `44afac9388fb530d444f604962d1bbb4abf4a3f9`. The [Lean statement](statement.lean) has SHA-256 `d277402aaa8c8a733de3e40691f393d3896d42a54b80eb591f8d84a86006a10d`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-293035)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
