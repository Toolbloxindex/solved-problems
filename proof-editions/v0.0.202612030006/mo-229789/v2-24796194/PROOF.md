# Invertibility of strip-analytic Fourier multipliers with two half-line weights

## Source and exact scope

The [2016 MathOverflow problem](https://mathoverflow.net/questions/229789) asks whether a Fourier multiplier whose symbol and reciprocal are bounded and analytic on a strip is boundedly invertible with independent polynomial weights on the two half-lines. Fourier transforms here use the kernel $e^{-2\pi i x\xi}$. For $a,b\in\mathbb R$ put $w(x)=(1+x^2)^a$ for $x<0$ and $w(x)=(1+x^2)^b$ otherwise. Weighted $L^2$ is complex $L^2(\mathbb R,w(x)\,dx)$. These measures have the same null sets as Lebesgue measure.

**Theorem.** Suppose a map $M$ on unweighted $L^2(\mathbb R)$ satisfies $\widehat{Mu}=m\widehat u$ almost everywhere for every $u$. Suppose that for some $r>0$, $m$ and $1/m$ are analytic in a neighborhood of each point of the closed strip $|\operatorname{Im}z|\le r$, with $m$ nonzero there and both functions uniformly bounded there. For each $a,b$ there is a bounded complex-linear isomorphism $T$ of $L^2(\mathbb R,w\,dx)$ with bounded inverse that agrees with $M$ on their common functions, as Lebesgue almost-everywhere classes.

## Proof

### Uniform estimates with a moving center

Write $s$ for the restriction of $m$ to the real line. Cauchy's estimate on the disk of radius $r$ about a real point bounds its $j$th derivative by $j!\sup|m|/r^j$, uniformly in the center. The real derivatives are the restrictions of the complex derivatives by the chain rule. The same applies to the reciprocal. Thus it suffices to construct the weighted operators for smooth symbols $s$ with all derivatives bounded. On Schwartz functions put $M_s f=\mathcal F^{-1}(s\widehat f)$. This is again a Schwartz function by the product rule and the derivative bounds. Plancherel bounds its unweighted norm by $\sup|s|\|f\|_2$.

Put $X_c f=(x-c)f$. The Fourier differentiation identity and the product rule give
$$
X_c M_s f=M_s X_c f+(-2\pi i)^{-1}M_{s'}f.
$$
Induction on $j$ gives, uniformly in $c$,
$$
\|X_c^j M_s f\|_2\le C_j(s)\max_{0\le h\le j}\|X_c^h f\|_2.
$$
The base case is Plancherel. At the next step write $X_c^{j+1}M_s f=X_c^j M_s X_cf+(-2\pi i)^{-1}X_c^j M_{s'}f$, apply the two bounds of order $j$, and use $X_c^h X_c=X_c^{h+1}$.

Let $p_c(x)=(1+(x-c)^2)^N$ for an integer $N\ge1$. For $h\le 2N$, $|x-c|^h\le p_c(x)$. By expanding $p_c$ in even powers and applying the moment bound to each term, one obtains $\|p_cM_s f\|_2\le A\|p_cf\|_2$, with $A$ independent of $c$. The same bound with a possibly different constant holds for $\overline s$, which also has bounded derivatives. Under the unweighted pairing $M_{\overline s}$ is adjoint to $M_s$ by Plancherel. Put $g=p_c^{-1}M_sf$. Multiplication by $p_c^{-1}$ preserves Schwartz functions because its derivatives have polynomial growth. Moving the real multiplication operators across the pairing and applying the adjoint identity gives
$$
\|g\|_2^2
\le \|p_c^{-1} f\|_2\;\|p_cM_{\overline s}(p_c^{-1}g)\|_2
\le A\|p_c^{-1}f\|_2\|g\|_2 .
$$
Cancellation when $g\ne0$, with the zero case immediate, yields a uniform bound with the inverse weight.

### Averaging the bounds

Let $B(x)=1+x^2$ and choose an integer $K\ge\max(|a|,|b|)$. For all $x,y$,
$$
w(y)\le 2^K w(x)B(x-y)^{2K}.
$$
For equal half-lines this follows from $B(y)\le 2B(x)B(x-y)$ and its reverse with $x,y$ exchanged, raising the appropriate ratio to the absolute value of the common exponent. If the half-lines differ, both $B(x)$ and $B(y)$ are at most $B(x-y)$, bounding $w(y)/w(x)$ by $B(x-y)^{2K}$.

Take $N=K+1$ and define $W(x)=\int_{\mathbb R}w(c) B(x-c)^{-2N}\,dc$. The preceding bound gives an upper bound $W(x)\le U w(x)$ by integrability of $B^{-2}$. The reverse ratio bound for $c\in[x,x+1]$ gives a lower bound $W(x)\ge Lw(x)$ for a uniform $L>0$, since $B(x-c)\le2$ there and the interval has length one. Square the inverse-weight estimate and integrate it against $w(c)\,dc$. Tonelli's theorem gives $\int W|M_sf|^2\le A^2\int W|f|^2$. Comparability of $w$ and $W$ proves boundedness in the required weighted norm on Schwartz functions.

### Extensions and inverse

Schwartz functions are dense in each of the spaces for $dx$, $w\,dx$ and $(1+w)\,dx$. These measures are locally finite with polynomial growth. One can first approximate in $L^2$ by continuous compactly supported functions using regularity, then approximate those uniformly by smooth functions on a common compact set. The proved bounds therefore extend $M_s$ and $M_{1/s}$ to continuous linear maps in all three norms. Their two products are the identity on Schwartz functions, by multiplying Fourier symbols, so density makes the extensions inverses in each norm. The unweighted extension is $M$ by the prescribed Fourier transform and injectivity of the transform.

If an unweighted class $u$ and a weighted class $v$ agree almost everywhere, their common representative defines an $L^2((1+w)\,dx)$ class. The restriction maps from this space into each individual $L^2$ space are continuous because their measures are dominated by $(1+w)\,dx$. They commute with the extensions since they do so on the dense Schwartz functions. Hence the two outputs are the same representative class after restriction, giving the asserted agreement.

## Lean statements

OMA.S_mo_229789.main states the existence of the continuous linear equivalence agreeing with the unweighted multiplier. OMA.solution proves the statement. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-229789/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-229789/proof.lean)
