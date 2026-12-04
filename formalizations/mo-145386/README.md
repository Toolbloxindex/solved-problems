# Quasi-isometry of giant components in Erdős–Rényi graphs: formal statement

[Source problem](https://mathoverflow.net/questions/145386) (2013)

For each real $c > 1$, take two independent $G(n,c/n)$ graphs. The problem asks, “Are those giant components quasi-isometric with high probability (with a quasi-isometry constant independent of $n$)?” The claim is that there are constants $C,L$ for which, with probability tending to one as $n$ tends to infinity, there are maps in both directions between the giant components satisfying the stated two-sided distance bounds.

## What the formal statement says

For each real $c>1$ there are constants $C\ge 1$ and $L\ge 0$, independent of $n$, such that the following event has probability tending to one for two independent $G(n,c/n)$ graphs as $n\to\infty$. Each graph has a unique largest connected component by vertex count, and there are maps in both directions between those components, each satisfying $C^{-1}d(x,y)-L\le d'(f(x),f(y))\le Cd(x,y)+L$ for every pair of vertices in its domain, with $d$ and $d'$ the respective shortest-path distances.

## Scope notes

The vertex count $n$ is natural, and a graph is a simple graph on the n indices starting at zero. Each giant is represented by the connected component whose vertex count strictly exceeds that of every other component. Pairs with a tie for largest in either graph are outside the event. The graph pair has the product of two binomial random laws with parameter $c/n$. The probability, valued in the extended nonnegative reals, tends to $1$ along the direction of increasing indices. Its value is set to $0$ at the finitely many indices where $c/n$ is undefined or outside $[0,1]$ for $c>1$. The distances are shortest-path distances in the induced graphs on the component vertex sets, cast to the reals. The real constants satisfy $C\geq 1$ and $L\geq 0$, may depend on $c$, and are shared by both directions. The maps may depend on the sampled pair, and each map separately satisfies the displayed inequalities for every pair of vertices in its domain.

The following material from the source is outside the formal statement. The suggested extension to $c=1$.

## Status

LeftToSolve PR · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-145386) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175081)

## Verification

Accepted by the official LeftToSolve checker at pin `c9727c1bf1211e8cb28bf56de308c409ae6eaf4c`. The [Lean statement](statement.lean) has SHA-256 `b271317dce138a3b0b9f6f21c72cb54ed688727e37814190df35b75eed6b4523`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-145386)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
