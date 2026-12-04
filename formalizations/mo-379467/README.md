# Weaker version of the Borel lemma for vector-valued functions: formal statement

[Source problem](https://mathoverflow.net/questions/379467) (2020)

Is there a space $V$ such that (ii) holds but (i) doesn't? The problem asks for a locally convex space in which every sequence is realized by a single function with the prescribed Peano expansion at zero to every order, but some sequence is not realized as the derivatives at zero of any smooth function on the real line.

## What the formal statement says

There is a Hausdorff locally convex real topological vector space $V$ such that every sequence $(v_j)_{j\ge0}$ in $V$ admits a single function $f:\mathbb R\to V$ for which $\bigl(f(t)-\sum_{j=0}^N(t^j/j!)v_j\bigr)/|t|^N$ tends to zero in $V$ as $t\to0$ through nonzero values, for every integer $N\ge0$. In the same space there is a sequence $(v_j)_{j\ge0}$ for which no smooth function on $\mathbb R$ satisfies $f^{(j)}(0)=v_j$ for all $j\ge0$, with $f^{(0)}=f$.

## Scope notes

The witness is a Hausdorff real topological vector space with carrier in Type, using add comm group, Module, topological space, topological add group, a continuous scalar action, locally convex space, and T2Space. The Hausdorff convention gives unique limits for the derivatives in (i). The sequence index and expansion order are naturals starting at zero. The Taylor sum includes both 0 and the stated order, with powers and factorial quotients in ℝ acting by scalar multiplication. In (ii) the function is arbitrary subject to the expansion. Its little-o remainder means convergence to zero in the topology of the witness space after division by |t ^ N| along the punctured neighborhood of zero. Smoothness on ℝ means that all successive derivatives exist and are continuous. They are expressed using Tendsto for the difference quotients along punctured neighborhoods, with the original function as the zeroth derivative.

The following material from the source is outside the formal statement. Borel's lemma for Fréchet spaces, or the failure of (i) for general locally convex spaces as a separate assertion.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030005/mo-379467)

## Verification

Accepted by the official LeftToSolve checker at pin `9dca9dedf43a637144d5da2dcbaac0f454bc07b4`. The [Lean statement](statement.lean) has SHA-256 `c4a61cfcb20ea645bc25724dfdbe76acbf8555f610e79091861060cfbdd21d8c`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-379467)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
