# Is the range of a probability-valued random variable with the variation topology (almost) separable?: formal statement

[Source problem](https://mathoverflow.net/questions/450262) (2023)

The selected problem is “Is $g(X)$ separable?” Here $X$ and $Y$ are uncountable Polish spaces, and $g:X\to\Delta(Y)$ is Borel measurable for the variation topology on the space $\Delta(Y)$ of Borel probability measures on $Y$. The claim is that the image of $g$ is separable in its subspace topology.

## What the formal statement says

The statement formalizes the following problem. The selected problem is “Is $g(X)$ separable?” Here $X$ and $Y$ are uncountable Polish spaces, and $g:X\to\Delta(Y)$ is Borel measurable for the variation topology on the space $\Delta(Y)$ of Borel probability measures on $Y$. The claim is that the image of $g$ is separable in its subspace topology.

## Scope notes

The Polish topologies of $X$ and $Y$ are arbitrary, with their Borel $\sigma$-algebras given by borel. The codomain uses probability measure Y. Variation distance is the total mass of the total variation of the signed difference, with values in ENNReal. The convention taking half this mass generates the same topology. Open balls with positive finite NNReal radii generate the variation topology. Measurability uses the Borel $\sigma$-algebra of that topology, and separability uses separable space on the range with the induced topology.

The following material from the source is outside the formal statement. The weaker problem about deleting a null set for each probability measure on $X$, the description of separable subspaces using $L_1$, and the closedness of sets of Dirac measures. The comments also discuss Dudley's separable-range problem under the continuum hypothesis.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030003/mo-450262) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175265)

## Verification

Accepted by the official LeftToSolve checker at pin `53e16ce4ca89b42e570f30475fee471e6bfd942f`. The [Lean statement](statement.lean) has SHA-256 `d69e72c786549e4cd28094bb410ac043dafd931915fb7fdf8519e3f9bb6e1517`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-450262)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
