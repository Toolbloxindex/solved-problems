# Iterating the dimensional kernel of a metric space: formal statement

[Source problem](https://mathoverflow.net/questions/445258) (2023)

Fix a natural number $n$ and a separable metric space $X$ of small inductive dimension $n$. Take the kernel of each subspace to be its points at which its small inductive dimension is exactly $n$, keeping $n$ fixed.

## What the formal statement says

Let $n$ be a natural number and let $X$ be a separable metric space of small inductive dimension $n$. For $S\subseteq X$, define $\Lambda_n(S)$ to consist of the points $x\in S$ for which every open neighborhood in $S$ contains an open neighborhood of $x$ whose frontier in $S$ has small inductive dimension strictly less than $n$, with this condition failing at $x$ for every natural number $k<n$ in place of $n$. With the same $n$ used at each step, $\Lambda_n^3(X)=\Lambda_n^2(X)$.

## Scope notes

$n$ ranges over ℕ, including zero. The metric and separability use metric space and separable space. small inductive dimension takes values in with a least element adjoined ℕ∞, with bottom for dimension −1. A point has local dimension at most $k$ when it has arbitrarily small open neighborhoods with frontiers of small inductive dimension strictly less than $k$. It has local dimension exactly $n$ when the bound holds for $n$ and fails for every natural $k < n$. Each neighborhood and frontier uses the current subspace topology. Kernels are sets of points of the original space, so both iterates in the equality are Set X.

The following material from the source is outside the formal statement. The observation about weakly $n$-dimensional spaces and the proposed counterexample in the source answer.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-445258) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175111)

## Verification

Accepted by the official LeftToSolve checker at pin `c9727c1bf1211e8cb28bf56de308c409ae6eaf4c`. The [Lean statement](statement.lean) has SHA-256 `6c02df8117a38a92c5722e88a35adab6efb4cb383119ecdc1e1e7285716dd797`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-445258)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
