# A counterexample to the stated fiberwise variant of distribution localization

Invariant distributions can be supported on the specified closed invariant subset in every augmented fiber while there is an invariant distribution on the whole space with larger support.

## Proof

Take $X=\mathbb Z\cup\{-\infty,+\infty\}$ with the two-ended compactification topology. Let the discrete group $\mathbb Z$ act by translation by even integers, fixing the two endpoints. Put $Z=\{-\infty,+\infty\}$ and map $X\setminus Z$ to the discrete set $\{0,1\}$ by parity. The space is compact Hausdorff and totally disconnected, the map is continuous, and each fiber together with $Z$ is closed and invariant.

Consider one parity fiber together with the endpoints. Invariance makes an invariant distribution vanish on every singleton indicator in the integer orbit. To see this, the indicator of a ray extending to $+\infty$ is a locally constant test function on the augmented fiber, and its difference with its translate is a singleton indicator. Any locally constant function on the augmented fiber is constant on a tail at each end. Subtract a linear combination of the constant function and a ray indicator chosen so that the difference vanishes at both endpoints. The difference is then finitely supported in the integer orbit and is annihilated by every invariant distribution. Consequently each invariant distribution there is a linear combination of the two endpoint evaluations, as asserted in the fiberwise hypothesis.

On $X$ itself, define the distribution

$$
D(f)=\sum_{n\in\mathbb Z}\bigl(f(2n)-f(2n+1)\bigr).
$$

For every locally constant test function the summands vanish outside a finite set because the function is eventually constant near each endpoint. Therefore $D$ is a well-defined linear functional on the space of test functions. With its usual inductive limit topology this is a distribution, since each finite-dimensional space associated to a finite clopen partition has continuous restriction. Translating by two just reindexes the sum, so $D$ is invariant. It takes value one on the indicator of an even integer, while both endpoint evaluations vanish on that function. Thus $D$ does not come from $Z$, disproving the proposed global conclusion.

[Source problem on MathOverflow](https://mathoverflow.net/questions/247345)
