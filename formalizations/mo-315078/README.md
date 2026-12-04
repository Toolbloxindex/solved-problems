# Is the Mandelbrot set weakly self-similar?: formal statement

[Source problem](https://mathoverflow.net/questions/315078) (2018)

Is the Mandelbrot set weakly self-similar?” For every point of the Mandelbrot set there is a positive threshold such that every patch about that point with positive radius at most the threshold is the image, under a similarity of the plane, of a patch about some point of the set with radius at least the threshold.

## What the formal statement says

Let $M$ be the set of complex parameters $c$ for which the orbit of $0$ under $z\mapsto z^2+c$ is bounded. For every $x\in M$ there is a real threshold $r_x>0$ such that, for each $0<r\le r_x$, there exist $y\in M$, a radius $R\ge r_x$, and a similarity $s$ of the complex plane with $s(M\cap B(y,R))=M\cap B(x,r)$, where the balls are open.

## Scope notes

The Euclidean plane is ℂ with its standard distance. The Mandelbrot set consists of complex parameters c for which the range of the orbit of 0 under z ↦ z ^ 2 + c is boundedness. Iteration is indexed by ℕ, with the zeroth iterate equal to the identity. Radii are real and B(z,r) is the open ball. A similarity is a dilation equiv of the plane, allowing either orientation and any positive ratio, including one. A patch is an intersection of sets, and the equality compares its image under the similarity with the target patch.

The following material from the source is outside the formal statement. The conditional follow-up asking for a single positive lower bound on the thresholds for all points.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-315078) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174548)

## Verification

Accepted by the official LeftToSolve checker at pin `96d85997473fa2ae2e862f8100f6430de826be5b`. The [Lean statement](statement.lean) has SHA-256 `e49c3895c16e23421dc879d4197d8d482bdb35a3ab0372b43cefa2ca6d9bcef6`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-315078)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
