# Classification of $n$-dimensional Nash-submanifolds of $\mathbb{R}^n$: formal statement

[Source problem](https://mathoverflow.net/questions/291250) (2018)

Let $M,N\subset \mathbb{R}^n$ be two open semi-algebraic subsets, and assume that $M$ and $N$ are $C^\infty$ diffeomorphic, i.e. isomorphic as smooth submanifolds of $\mathbb{R}^n$. Does this imply that $M$ and $N$ are also $C^\omega$-Nash diffeomorphic?

## What the formal statement says

The statement formalizes the following problem. Let $M,N\subset \mathbb{R}^n$ be two open semi-algebraic subsets, and assume that $M$ and $N$ are $C^\infty$ diffeomorphic, i.e. isomorphic as smooth submanifolds of $\mathbb{R}^n$. Does this imply that $M$ and $N$ are also $C^\omega$-Nash diffeomorphic?

## Scope notes

The dimension is a natural number, including zero, and the n indices starting at zero → ℝ is the real coordinate space with finite product topology and norm. Openness is open. Semialgebraic sets are finite Boolean combinations of real multivariate polynomial zero sets and strict positivity sets. Forward and inverse maps are represented by ambient functions whose restrictions are mutually inverse by maps of one set into the other and inv on. Smoothness on the open domains is cont diff on ℝ ∞. The two maps in a Nash diffeomorphism are real analytic on their open domains by analytic on nhd ℝ and have semialgebraic graphs there. A graph is the image of the domain under the pairing of the input and output coordinates, indexed by the n indices starting at zero ⊕ the n indices starting at zero.

The following material from the source is outside the formal statement. Separate assertions about the low-dimensional cases and the sufficient finite-regularity condition cited from Shiota, or the boundary heuristic.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174716)

## Verification

Accepted by the official LeftToSolve checker at pin `0e34eefa35fb5930241526bb4568441f7629c25b`. The [Lean statement](statement.lean) has SHA-256 `8639d38bfd70bf1c39cba601d7a54ac9e00d8fd68afc32637ce5a9c99e34e3bd`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-291250)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
