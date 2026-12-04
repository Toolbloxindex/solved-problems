# Time-dependent Sobolev spaces: formal statement

[Source problem](https://mathoverflow.net/questions/249652) (2016)

For $g$ in $H^1((a,b); H^2(\mathbb{R}))$ and a smooth compactly supported multiplier $f$ on the time-space strip, apply the spatial Laplacian to the product. Is it true that $t \mapsto \Delta(f(t)g(t)) \in H^1((a,b); L^2(\mathbb{R}))$ and is it then true that $\frac{d}{dt}\left(\Delta(f(t)g(t)) \right) = \Delta \left( \frac{d}{dt} (f(t)g(t))\right)$ for a.e. $t$?

## What the formal statement says

For real $a<b$, take any real-valued $g\in H^1((a,b);H^2(\mathbb R))$ and any $f\in C_c^\infty((a,b)\times\mathbb R;\mathbb R)$. Assume that a product $h\in H^1((a,b);H^2(\mathbb R))$ and its $H^2$-valued weak time derivative $k$ are supplied, with $h(t,x)=f(t,x)g(t,x)$ for almost every $x$ at almost every $t$. Then the spatial Laplacian $\Delta_x h$ belongs to $H^1((a,b);L^2(\mathbb R))$ and its weak time derivative equals $\Delta_x k$ in $L^2(\mathbb R)$ for almost every $t$.

## Scope notes

The endpoints are real and $a < b$. The functions are real-valued, with Lebesgue measure in space and Lebesgue measure restricted to the open time interval. Lp gives spatial $L^2$ classes. The spatial $H^2$ space is represented by triples consisting of the class of the function and the classes of its first and second weak derivatives. The Laplacian in one spatial dimension is the second derivative coordinate. Time $H^1$ uses membership in the stated Lp space for the map and its weak derivative, and uses the Bochner integral against scalar test functions for the weak derivative identity. Both maps in $H^2$-valued time $H^1$ take values in the spatial Sobolev graph almost everywhere. Test functions and the time-space multiplier are represented by their smooth zero extensions, with compact topological support contained in the relevant open set. The product is identified by its function coordinate almost everywhere in space for almost every time. The product and its $H^2$-valued weak time derivative are supplied as in the setup. The claimed output derivative equality is in spatial $L^2$ for almost every time.

The following material from the source is outside the formal statement. The density suggestion and the general Bochner integration observation from the comments.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-249652) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/183797)

## Verification

Accepted by the official LeftToSolve checker at pin `9296ca0a6a39cf77849a8e37e35790f38672dea2`. The [Lean statement](statement.lean) has SHA-256 `964f3d47c21f2986ad2dd6e81fb06409223a22722fa75861ec5621bfad967cb6`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-249652)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
