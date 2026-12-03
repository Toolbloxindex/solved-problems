# A finite-measure set with Fourier transform in every $L^q$ for $q>1$ and unbounded $L^4$ convolution

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/284613) (2017).

**Theorem.** There is a Borel set $A\subseteq\mathbb R$ of finite measure such that $\widehat{1_A}\in L^q$ for every finite $q>1$, but convolution by $\widehat{1_A}$ is unbounded on $L^4$.

## Proof

### A set built from separated blocks

For $n\ge0$, let $r_n=2^{-(n+4)^2}$. Start with $[0,r_n]$ and at stages $j=0,\ldots,n-1$ add a copy translated by $5^j$. Translate the resulting set by $5^n$ to form the $n$th block of $A$. Its intervals are disjoint, and the block lies in $[5^n,2\cdot5^n)$. Thus the blocks are also disjoint. The total measure is $\sum_n 2^n r_n<\infty$.

The Fourier transform of an interval of length $r$ is bounded in absolute value by the minimum of $r$ and a constant times $1/|\xi|$. Its $L^q$ norm is bounded by $C_q r^{1-1/q}$ for each $q>1$. The sum over all intervals converges in $L^q$ because $\sum_n 2^n r_n^{1-1/q}<\infty$. It also converges uniformly to $\widehat{1_A}$ by the summable interval lengths. Hence the $L^q$ limit represents that transform.

### A block projection amplifies a fourth moment

Pick a nonzero nonnegative smooth function $b$ supported inside $[0,r_n]$. Build $f_n$ by multiplying the translation factors $I+\tau_{5^j}+t\tau_{2\cdot5^j}$ for $j<n$ and then translating the result by $5^n$, where $\tau_a$ denotes translation by $a$ and $t=-1/4$. The largest test offset is $2\sum_{j<n}5^j=(5^n-1)/2$, so all test functions stay inside the $n$th block interval and miss every other block. Multiplying $f_n$ by $1_A$ deletes exactly the terms having a digit $2$ in their offsets. It gives the same packet construction with $t=0$.

Use the Fourier convention $e^{-2\pi i x\xi}$. Plancherel gives $\|\widehat f\|_4^4=\|f*f\|_2^2$. The convolution square at each digit has coefficients of $(1+z+tz^2)^2$, namely $1,2,1+2t,2t,t^2$. The digits of every resulting offset lie between zero and four, so base-five uniqueness keeps the distinct translated copies of $b*b$ separate. Their supports have width at most $2r_n<1$. The squared norm is therefore the positive factor $\|b*b\|_2^2$ times the $n$th power of the squared coefficient sum. The sum is $6$ when $t=0$ and $1409/256$ when $t=-1/4$. Translation does not change the result.

The Fourier transform of $1_A f_n$ equals convolution of $\widehat f_n$ with $\widehat{1_A}$, by Fourier inversion for the smooth packet and Fubini with the finite measure of $A$. A uniform $L^4$ convolution bound would therefore bound the ratios of fourth powers by one constant for all $n$. The calculated ratio is $(6/(1409/256))^n$, which is unbounded. This proves the claimed failure on $L^4$.

## Lean statements

- `OMA.S_mo_284613.main` states existence in some dimension, all finite exponents $q>1$ and failure of a bounded convolution estimate at some exponent. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-284613/statement.lean).
- `OMA.solution` uses dimension one and exponent four. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-284613/proof.lean).
