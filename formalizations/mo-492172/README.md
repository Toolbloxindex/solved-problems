# Bad approximate unit in the Fourier algebra: formal statement

[Source problem](https://mathoverflow.net/questions/492172) (2025)

For an arbitrary locally compact group $G$, write $A(G)$ for its Fourier algebra. Is there necessarily a net $(u_i)$ in $A(G)$ such that for every $f\in A(G)$, the net $(u_if)$ converges weakly in $A(G)$ to $f$?

## What the formal statement says

For every locally compact Hausdorff group $G$, let $A(G)$ be the complex linear span of the matrix coefficients of the left regular representation on $L^2(G)$ for left Haar measure. There exists a net $(u_i)$ in $A(G)$, with no boundedness requirement, such that for every $f∈A(G)$ the pointwise products $u_i f$ belong to $A(G)$ and converge weakly to $f$. Weak convergence is tested against every complex-linear functional whose absolute value on each coefficient of a pair $(ξ,η)$ is bounded by a constant times $\|ξ\|_2\|η\|_2$, with the constant independent of the pair.

## Scope notes

Groups are Hausdorff with their Borel measurable structure and left Haar measure. The complex Fourier algebra is formed using span on the left regular coefficients, with coefficient at $g$ given by integrating $\xi(g^{-1}x)\overline{\eta(x)}$ for $\xi,\eta$ in complex $L^2$. The Fourier-norm continuous dual consists of the complex-linear functionals bounded on these coefficients by a common constant times the product of the $L^2$ norms. Weak convergence uses scalar convergence along a filter against each such functional. Products are pointwise. Nets have nonempty directed preorder indices in the group's universe and use the direction of increasing indices. The finite sets of weak tests and a precision index fit in that universe. The net has no boundedness hypothesis.

The following material from the source is outside the formal statement. The comments on the open status, including for $SL(3,\mathbb Z)$ and $SL(3,K)$, and the author's comment about proceeding without such a net.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `6e605c7be65ac19974b9580ecea4aebde67b18d3`. The [Lean statement](statement.lean) has SHA-256 `858d821097c48e5bace44a6a13db2bf5ef3d6d19e57475abc80ccf898ec903c0`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-492172)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
