# Nonnegative Schwartz approximation with nonnegative Laguerre coefficients

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/395566) (2021).

**Theorem.** Let $f$ be real-valued in $L^2([0,\infty))$, nonnegative almost everywhere, with all Laguerre coefficients nonnegative. For every $\varepsilon>0$ there is a real Schwartz function $g$ on $\mathbb R$ that is pointwise nonnegative on $[0,\infty)$, has nonnegative Laguerre coefficients on that half-line and satisfies $\|f-g\|_{L^2([0,\infty))}<\varepsilon$. The Laguerre functions are $e^{-x/2}L_n(x)$ for the ordinary Laguerre polynomials.

## Proof

For $c>1/2$ put $q=1-1/(4c^2)$ and define $P_k(x)=e^{-cx}(cx)^k/k!$ on the half-line. The regularizing operator is

$$
(T_c f)(x)=c\sum_{k\ge0}q^k P_k(x)\int_0^\infty P_k(y)f(y)\,dy.
$$

Its kernel is symmetric and nonnegative. The identities $\sum_kP_k(x)=1$ and $\int_0^\infty P_k=1/c$ bound each row and column integral by one. By Cauchy–Schwarz against the kernel followed by integration, $T_c$ is a contraction on $L^2$. Kernel symmetry gives self-adjointness, and each summand is nonnegative for nonnegative $f$.

On an exponential $e^{-sx}$ with $s>0$, the gamma integral and the exponential series give

$$
T_c(e^{-s\cdot})(x)=\frac{c}{c+s}\exp\!\left(-\frac{cs+1/4}{c+s}x\right).
$$

This tends in $L^2$ to $e^{-sx}$ as $c\to\infty$, since the rates tend to $s$ and are eventually bounded below by $s/2$. Linear combinations of these exponentials are dense. For instance, the substitution $t=e^{-x}$ changes the measure to $dt/t$ on $(0,1]$. Functions supported away from zero are dense, and each compactly supported continuous function there can be approximated in $L^2(dt/t)$ by $t$ times a polynomial, using uniform polynomial approximation after division by $t$. Contractivity now gives $T_c f\to f$ for every $L^2$ function.

The coefficient of $e^{-sx}$ at Laguerre index $n$ is $(s-1/2)^n/(s+1/2)^{n+1}$, by expanding the polynomial and integrating each monomial. Substituting the displayed action of $T_c$ into that formula shows that the coefficient is multiplied by

$$
\frac{c}{c+1/2}\left(\frac{c-1/2}{c+1/2}\right)^n.
$$

Density and continuity extend the calculation to every $f\in L^2$. These factors are nonnegative, so the coefficient condition is preserved.

Finally $T_c f$ is $e^{-cx}$ times a power series with coefficients $A_k$ in the basis $(cx)^k/k!$, where $|A_k|\le\sqrt c\|f\|_2 q^k$. This follows from Cauchy–Schwarz and $\|P_k\|_2^2\le\int P_k=1/c$, since $0\le P_k\le1$. This formula extends smoothly to all real $x$. Differentiation replaces $A_k$ by $c(A_{k+1}-A_k)$, which satisfies the same geometric bound with a different prefactor. Thus each derivative decays on $[0,\infty)$ at least as fast as $e^{-c(1-q)x}$. Multiply the extension by a smooth cutoff that is one for $x\ge0$ and zero for $x\le-1$. The result is Schwartz and agrees with $T_c f$ on the half-line. Choosing $c$ sufficiently large proves the approximation with both nonnegativity conditions.

## Lean statements

- `OMA.S_mo_395566.main` states the half-line approximation with both nonnegativity conditions. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-395566/statement.lean).
- `OMA.solution` constructs the positive regularization and its Schwartz extension. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-395566/proof.lean).
