# Time-smoothing of an isotopy: formal statement

[Source problem](https://mathoverflow.net/questions/495395) (2025)

Given a continuous embedding of smooth manifolds that admits an isotopy to a smooth embedding, the problem is: can we assume that $h(x,\cdot) \colon I \to M$ is smooth for every fixed $x \in N$?

## What the formal statement says

Let $h:N→M$ be a topological embedding between finite-dimensional Hausdorff, second-countable smooth real manifolds without boundary. If $h$ can be joined to a smooth embedding by a jointly continuous isotopy through topological embeddings, then there is such an isotopy starting at $h$ for which every fixed point of $N$ traces a smooth curve on the closed interval $[0,1]$. The smooth endpoint may be chosen anew.

## Scope notes

The source and target are finite-dimensional Hausdorff second-countable real smooth manifolds without boundary, represented by a system of compatible local charts and compatible manifold charts with Euclidean models indexed by natural dimensions. The time interval is the closed unit interval, the real closed interval [0,1]. An isotopy is jointly continuous and each time slice satisfies embedding. It starts at the given embedding at time 0 and ends at a smooth embedding at time 1, meaning a smooth immersion that is a topological embedding. The conclusion allows a new isotopy and any smooth endpoint. Each fixed-point trajectory is C^∞ on the closed interval, expressed using cont m diff on on [0,1] and proj icc to present the trajectory as a function on ℝ.

The following material from the source is outside the formal statement. The dimension example as a sufficient condition for the existence of an ordinary smoothing isotopy, and the request for help with the classical literature.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `e359b53fa55009c396d43933bda0666ac7eea6a4`. The [Lean statement](statement.lean) has SHA-256 `29de70897a7953474d656c5128324f04087fb4a4f6c8062bb46c5379e5bb709a`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-495395)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
