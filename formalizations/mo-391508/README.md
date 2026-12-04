# Covering the sphere with an approximately planar grid: formal statement

[Source problem](https://mathoverflow.net/questions/391508) (2021)

Equivalently, is it true that $∃ε>0 \, ∀n>20$ every triangulation of a sphere into $n$ triangles must have at least $ε\sqrt{n}$ edges longer than $(1+ε)s$ or shorter than $(1−ε)s$, where $s$ is the side-length of an equilateral triangle that covers $1/n$ of the area of the sphere?

## What the formal statement says

There is a single $\varepsilon>0$ such that for every integer $n>20$, every sphere of radius $R>0$, and every face-to-face triangulation of that sphere into $n$ nondegenerate spherical triangles, at least $\varepsilon\sqrt n$ distinct edges have shorter great-circle arc length strictly below $(1-\varepsilon)s$ or strictly above $(1+\varepsilon)s$. Here $s$ is the side length of an equilateral spherical triangle of area $4\pi R^2/n$ on the same sphere. The bound concerns face-to-face triangulations with nondegenerate faces and gives a single uniform constant.

## Scope notes

The sphere of positive real radius $R$ is centered at the origin of Euclidean three-space. A spherical triangle has three linearly independent vertex vectors on the sphere. Its closed region consists of the points on the sphere on positive rays through the convex hull of those vertices. Its sides are the shorter great-circle arcs. A triangulation is a finite set of such closed faces that cover the sphere and meet exactly in the spherical face on their common vertices, including the empty face. The number of faces $n$ is a natural number. Edge lengths are intrinsic arc lengths, computed as $R$ times the angle between the endpoint vectors. Edges are unordered two-element subsets of faces and are counted once. For the reference equilateral spherical triangle, spherical excess gives the common angle $A=(π+4π/n)/3$ and the spherical cosine rule gives the side length $s=R\arccos(\cos A/(1-\cos A))$. The strict comparisons use real lengths and the edge count is cast to the reals for comparison with $ε\sqrt n$.

The following material from the source is outside the formal statement. The stronger bound depending on $ε$, the constructions and estimates for other triangulations, and the discussion of coordinates, holonomy, and optimization problems.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175365)

## Verification

Accepted by the official LeftToSolve checker at pin `97ac413e4af3380c9240bbe7ed9db113943f4391`. The [Lean statement](statement.lean) has SHA-256 `093b68e9f703cc0df268e69161ab06b58d13bd071c1ccb197de38bf1ed1cd791`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-391508)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
