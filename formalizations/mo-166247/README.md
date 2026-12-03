# Simultaneous analytic continuation of Dirichlet eigenfunctions: formal statement

[Source problem](https://mathoverflow.net/questions/166247) (2014)

The problem concerns a bounded Dirichlet-regular domain with real-analytic boundary and a complete orthonormal basis of Dirichlet eigenfunctions. “Does it hold that there exists an open $\epsilon$-neighbourhood of $D$ on which all $\phi_j$ are real analytic ?

## What the formal statement says

The statement formalizes the following problem. The problem concerns a bounded Dirichlet-regular domain with real-analytic boundary and a complete orthonormal basis of Dirichlet eigenfunctions. “Does it hold that there exists an open $\epsilon$-neighbourhood of $D$ on which all $\phi_j$ are real analytic ?

## Scope notes

The ambient space is Euclidean space ℝ (the d indices starting at zero) for a positive natural dimension d. A domain is open and connected, hence nonempty. Its boundary is frontier D. Dirichlet regularity means continuous real boundary data admit solutions that are harmonic on nhd on D and continuous on closure D. A real-analytic boundary is locally the zero set of a real-analytic function with nonzero derivative. Eigenfunctions are real-valued, twice continuously differentiable on D, and continuous on its closure. The differential equation uses laplacian and the zero boundary value uses eq on. The real Hilbert basis is in Lp ℝ 2 (volume.restrict D), using Lebesgue measure. The index j : ℕ represents source index j + 1. The eigenvalues are positive and nondecreasing, with strict inequality between the first two. The open neighbourhood is thickening ε D for one positive real radius ε. Each extension agrees with its eigenfunction on D and is real analytic at every point of that neighbourhood in the sense of analytic on nhd ℝ.

The following material from the source is outside the formal statement. Morrey and Nirenberg's individual continuation theorem, the existence of the Dirichlet eigenbasis, and the claims and examples in the answers and comments.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174743)

## Verification

Accepted by the official LeftToSolve checker at pin `e0641c6dd617f059e88aa5ecac0daabb36af0214`. The [Lean statement](statement.lean) has SHA-256 `1e237b06b74820befb7173c4d23adea42c92cf5d5501c44efb2ca75a1df2f18e`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-166247)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
