# Existence of a very weak solution to a divergence-form elliptic equation with a double-divergence source: formal statement

[Source problem](https://mathoverflow.net/questions/471534) (2024)

For bounded, uniformly elliptic coefficient entries in $W^{1,n}$ on the unit ball, the claim is existence of a very weak solution. “But for $f\in L^p(B^1)$, $\frac n{n-1}<p<\infty$, is it always possible to find a "very weak" solution $u\in L^p_{loc}(B^1)$ of the equation $\partial_i(a^{ij}\partial_j u)=\partial_k \partial_l f$ in the distributional sense (i.e. $$\int_{B^1} u\,\partial_j(a^{ij}\partial_i \phi)=\int_{B^1}f\, \partial_k\partial_l\phi,$$ for any $\phi\in C_c^\infty(B^1)$)?

## What the formal statement says

For every integer $n\ge 2$, let $B$ be the open unit ball in $\mathbb R^n$ and let $a=(a^{ij})$ be any real matrix of coefficients in $L^\infty(B)\cap W^{1,n}(B)$ whose quadratic form is bounded almost everywhere above and below by positive multiples of $|\xi|^2$, uniformly in $\xi$. For every pair of coordinate indices $k,l$, every real $p>n/(n-1)$ and every $f\in L^p(B)$, there exists $u\in L^p_{\mathrm{loc}}(B)$ with $\int_B u\sum_{i,j}\partial_j(a^{ij}\partial_i\phi)=\int_B f\,\partial_k\partial_l\phi$ for every $\phi\in C_c^\infty(B)$, with the derivatives of the coefficients taken weakly.

## Scope notes

The dimension $n$ is a natural number at least two, the range in which the stated lower bound $n/(n-1)$ is finite. For $n=1$ the conjugate exponent is infinite and admits no finite $p$. The domain is the open Euclidean unit ball centered at zero in Euclidean space ℝ (the n indices starting at zero), with Lebesgue measure. The coefficient matrix is a general real matrix. Upper and lower matrix indices denote the same entries in the Euclidean coordinates. The indices $i,j$ are summed, whereas $k,l$ are arbitrary fixed coordinate indices and may coincide. The exponent $p$ is finite and real, and membership in the stated Lp space uses its nonnegative extended real image. Membership in $W^{1,n}$ requires an $L^n$ entry and $L^n$ weak coordinate derivatives defined by integration against smooth real test functions supported compactly in the ball. Local $L^p$ membership means membership in the stated Lp space for Lebesgue measure restricted to each compact subset of the ball. The integral on the left uses the product rule for the adjoint expression and representatives of the weak derivatives.

The following material from the source is outside the formal statement. The background Dirichlet existence, uniqueness and estimate for a first derivative on the right-hand side, and the background implication from $W^{1,n}$ to VMO.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `5dc82b08ae52c67c47c488c00894f953c1c9b23d`. The [Lean statement](statement.lean) has SHA-256 `94b706dd391586f8840b89e0466f1db7542aa86202cff0370b55c3baa7a42536`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-471534)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
