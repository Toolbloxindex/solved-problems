# Local cartesian closedness in the category of compactly generated spaces: formal statement

[Source problem](https://mathoverflow.net/questions/82507) (2011)

If $C\to A$ is a (Serre) fibration, is $C$ exponentiable in the category of CG spaces above $A$?" The proposition states that for every compactly generated base space and every Serre fibration to it from a compactly generated space, the corresponding object of the slice category is exponentiable.

## What the formal statement says

Let $f:C\to A$ be a continuous map between compactly generated spaces with the right lifting property in topological spaces against every inclusion $[0,1]^n\times\{0\}\hookrightarrow[0,1]^n\times[0,1]$, including $n=0$. In the slice category of compactly generated spaces over $A$, taking the categorical product with the object $f:C\to A$ has a right adjoint.

## Scope notes

compactly generated uses compact Hausdorff test spaces and continuous maps, with all spaces in a common universe and no separation axiom imposed on the generated spaces. Serre fibrations have the right lifting property in the category of topological spaces against the bottom inclusion of the real unit cube into its cylinder for every natural dimension, including zero. The test maps are lifted to the universe of the spaces. The slice is over. An object is exponentiable if its categorical product functor in the slice has a right adjoint. The product projections are natural, and binary fan and limit express the product universal property at each slice object.

The following material from the source is outside the formal statement. The problem's background assertion that the category of compactly generated spaces is not locally cartesian closed.

## Status

LeftToSolve PR · [Proof page](https://www.tomdco.com/research/v0.0.202612030007/mo-82507) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189516)

## Verification

Accepted by the official LeftToSolve checker at pin `1aa9c4b1892bbdb6a4d9f1131473b77f57620b15`. The [Lean statement](statement.lean) has SHA-256 `4153b367a1162e506004a8f79af3dd99e77beb3e64c544eaca0dcfeb5f65f46b`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-82507)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
