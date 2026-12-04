# The mapping cylinder of a pullback square: formal statement

[Source problem](https://mathoverflow.net/questions/39615) (2010)

Given a pullback square from the fibration $q:X\to A$ to the fibration $p:Y\to B$, let $m:M\to N$ be the induced map from the mapping cylinder of $X\to Y$ to the mapping cylinder of $A\to B$. Is $m$ a fibration?

## What the formal statement says

In any pullback square of topological spaces with horizontal maps $f:X\to Y$ and $g:A\to B$ and vertical Hurewicz fibrations $q:X\to A$ and $p:Y\to B$, the induced map from the mapping cylinder of $f$ to that of $g$ is a Hurewicz fibration. Each cylinder attaches the time-one end of the product with $[0,1]$ to the codomain, and the induced map acts by $q\times\mathrm{id}_{[0,1]}$ on the product and by $p$ on the codomain.

## Scope notes

Spaces and continuous maps are in ordinary category the category of topological spaces at an arbitrary common universe level. The square is a categorical pullback via pullback. The cylinder of $f:X\to Y$ is the topological pushout attaching $(x,1)$ in $X\times[0,1]$ to $f(x)$ in $Y$, with real the closed unit interval and product topology. The induced map is given by $q\times\mathrm{id}$ and $p$ on the two pushout legs. A Hurewicz fibration has has lifting property against $Z\to Z\times[0,1]$, $z\mapsto(z,0)$, for every test space $Z$ in the same universe.

The following material from the source is outside the formal statement. The claims about the collapse to $B$ and the comparison with the pullback of $p$ along that collapse, the compactly generated variant, and the discussion of weak fibrations and Mather's First Cube Theorem.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030009/mo-39615) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189369)

## Verification

Accepted by the official LeftToSolve checker at pin `83f374648d23b00d9d53fcdfb0fd377cc85c6f00`. The [Lean statement](statement.lean) has SHA-256 `1129721c49e45e25218885847f7011db94da70051d091907e68d0d2b9739aa46`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-39615)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
