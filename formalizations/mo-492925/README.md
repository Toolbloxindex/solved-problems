# Are there "non-C¹ differentiable manifolds" that don't admit a C¹-structure?: formal statement

[Source problem](https://mathoverflow.net/questions/492925) (2025)

Does every such "non-$C^1$ differentiable manifold" admit a compatible $C^1$ atlas?” Here the given atlas has everywhere differentiable transition maps, and the problem asks for a C¹ atlas whose changes of charts with the given atlas are everywhere differentiable.

## What the formal statement says

For every finite-dimensional Hausdorff, second-countable manifold without boundary equipped with an atlas whose transition maps are differentiable throughout their domains, there is a C¹ atlas on the same topological space. Every change of coordinates between a chart of the original atlas and a chart of the new atlas is differentiable throughout its domain in both directions.

## Scope notes

For each dimension n : ℕ, the model is Euclidean space ℝ (the n indices starting at zero). Manifolds have a Hausdorff, second-countable topology and no boundary. Atlases are a system of compatible local charts structures on the same topological space. Everywhere differentiable means differentiable on ℝ on the open source of each chart change. Both directions are required, with no continuity assumption on the derivatives of the given or mixed changes of charts. The new atlas satisfies compatible manifold charts of order 1 for the Euclidean model with corners.

The following material from the source is outside the formal statement. The background assertion that every C¹ manifold admits a smooth structure, the placement of the differentiable manifold category between TOP and DIFF, and the comment that differentiable maps need not be locally Lipschitz.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `f87f3992330a1139b9ed3b6cf54edef9e1939485`. The [Lean statement](statement.lean) has SHA-256 `de854a3cee571132fc3243b46154f7681d709965c410e88040761a0aed8c0087`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-492925)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
