# A possible obstruction to the existence of a limit cycle for an analytic vector field on S²: formal statement

[Source problem](https://mathoverflow.net/questions/292986) (2018)

Is there an analytic vector field $X$,on $S^2$ which possess a limit cycle but $X $, satisfy $\nabla_X X =0$ or satisfy $\nabla_X JX= 0$ where $J$ is the standard almost complex structure of $S^2$ and $\nabla$ is the $LC$,connection associated to the standard metric of the sphere ?

## What the formal statement says

There exists a tangent vector field $X$ on the round unit sphere $S^2$, with a real-analytic ambient extension near the sphere, that has a nonconstant periodic orbit of positive period whose image has an open neighborhood containing no other periodic orbit image. The field satisfies either $\nabla_X X=0$ everywhere on $S^2$ or $\nabla_X(JX)=0$ everywhere on $S^2$, where $\nabla$ is the round Levi-Civita connection and $J_xv=x\times v$.

## Scope notes

$S^2$ is the unit sphere in real Euclidean space indexed by the 3 indices starting at zero, with the induced round metric and outward orientation. A real analytic tangent field is represented by an ambient extension satisfying analytic on nhd on the sphere and orthogonality to the radius at every sphere point. The standard $J$ is the cross product of the outward unit normal with the tangent vector. The round Levi-Civita derivative is the orthogonal projection of the ambient Fréchet derivative in the tangent direction, using Fréchet differentiability at the point. A limit cycle is the image of a nonconstant integral curve in the sphere with real time and a strictly positive periodic period. It has an open neighborhood containing no other periodic orbit images. The two derivative equations are alternatives imposed on the whole sphere.

The following material from the source is outside the formal statement. The comment's claims that $J$ is parallel, that the two equations are equivalent, that the integral curves under either condition are geodesics, and that the only global solution of the equations is the zero field.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030002/mo-292986) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174343)

## Verification

Accepted by the official LeftToSolve checker at pin `6236f5725df38651180ea8d62cfc5147cd712840`. The [Lean statement](statement.lean) has SHA-256 `a4d5b8b1211a00a3f7639963b13020c4fa7b8da6dc039bffe12b0a618183c165`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-292986)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
