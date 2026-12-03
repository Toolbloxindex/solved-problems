# Zeros of the straight-segment zeta integral lie on the critical line within the strip

## Source and exact scope

[Agno's MathOverflow problem (2012)](https://mathoverflow.net/questions/94068) asks whether zeros of $\int_s^{1-s}\zeta(z)\,dz$ in the open critical strip must have real part $1/2$. Here the contour is the straight segment, oriented from $s$ to $1-s$. Its entire image lies in the strip when $0<\operatorname{Re}s<1$. The formal result is a restriction on where zeros can occur. The numerical location and existence of the reported nonreal zero are outside the statement.

**Theorem.** For every complex $s$ with $0<\operatorname{Re}s<1$, if
$$
I(s)=\int_0^1(1-2s)\,\zeta(s+u(1-2s))\,du=0,
$$
then $\operatorname{Re}s=1/2$.

## Proof outline

The complete argument, including the analytic estimates and the arithmetic certificate for the intermediate-height rectangle, is in the checked Lean proof.

### Reductions and the zeta approximation

Reversing the segment gives $I(1-s)=-I(s)$, and complex conjugation gives $I(\bar s)=\overline{I(s)}$. It suffices to exclude zeros at $s=x+it$ with $0<x<1/2$, $t\ge0$. Since $\zeta$ is holomorphic on the strip, it has a primitive there, and endpoint differentiation gives $I'(s)=-\zeta(s)-\zeta(1-s)$. On the real interval $I$ is real. Therefore
$$
\operatorname{Im}I(x+it)
=-\int_0^t\operatorname{Re}\big(\zeta(x+iv)+\zeta(1-x-iv)\big)\,dv.
$$
At $x=1/2$, reversal and conjugation also give $\operatorname{Re}I(1/2+it)=0$.

For $s\ne1$, $\sigma=\operatorname{Re}s>0$, set
$$
P_N(s)=\sum_{k=1}^{N-1} k^{-s}+\frac{N^{1-s}}{s-1}+\frac{N^{-s}}2\qquad(N\ge1).
$$
The successive difference is the trapezoid error for $v^{-s}$ on $[N,N+1]$, expressed as the integral of its second derivative against the kernel $u(1-u)/2$ on the unit interval. Since the kernel is at most $1/8$, summing the errors from $N$ onwards gives
$$
|\zeta(s)-P_N(s)|
\le \frac{|s|\,|s+1|}{8(1+\sigma)}N^{-1-\sigma}.
$$
The checked proof first obtains convergence and holomorphy locally uniformly from that bound, identifies the limit with the Dirichlet series for $\sigma>1$, and uses the identity theorem on the punctured right half-plane.

### Low and high heights

At $0\le t\le5/4$, the $N=1$ estimate implies
$$
\operatorname{Re}\zeta(x+it)\le\frac56-\frac{1-x}{(1-x)^2+t^2}.
$$
For real $s$ in the strip the bound is strictly negative. Thus $I(x)$ is nonzero for $x<1/2$. For $0<t\le5/4$, integrate the two pole terms at $x$ and $1-x$ along the vertical segment. In the average over $u\in[0,1]$ each term $a/(a^2+u^2t^2)$ integrates to $t^{-1}\arctan(t/a)$ for $a>0$. The sum is bounded below by the value at $t=5/4$. The relation $\arctan(v^{-1})=\pi/2-\arctan v$, together with $\arctan v\le v$ for $v\ge0$ and $\pi>3$, makes the sum strictly larger than $5/3$. The displayed formula for $\operatorname{Im} I$ then gives a positive imaginary part.

For $t>8$, the checked estimates show $\int_0^t\operatorname{Re}\zeta(a+iv)\,dv>0$ for every $0<a<1$. Apply Cauchy's theorem to the pole-subtracted zeta function on the rectangle with vertical sides at $a$ and $2$ and horizontal sides at heights $0,t$. The Dirichlet series at $2$, integrated term by term, bounds the vertical integral there below by $t-3/4$. Integrating the pole explicitly gives
$$
\int_0^t\operatorname{Re}\zeta(a+iv)\,dv
=\int_0^t\operatorname{Re}\zeta(2+iv)\,dv-\int_a^2\operatorname{Im}\zeta(u+it)\,du-\pi.
$$
For $N\ge3$ the checked upper bound on the horizontal integral is
$$
N-3+\frac98+\left(\frac Nt+\frac12\right)\frac{32}{39}
+\frac{t^2+13/2}{8N}\frac{28}{39}.
$$
It comes from integrating the absolute bounds on the terms and remainder in $P_N$, using $\int_a^2N^{-u}\,du\le32/39$ and $\int_a^2N^{-u}/(1+u)\,du\le28/39$. With $N=3$ for $8<t\le11$ and $N=\lceil t/3\rceil$ for $t>11$, this is less than $t-3/4-\pi$ by the explicit estimates in the proof. Applying positivity at both $a=x$ and $a=1-x$ makes $\operatorname{Im} I(x+it)<0$.

### The intermediate-height certificate

On the closed rectangle $0\le x\le1$, $5/4\le t\le8$, the error of $P_8$ is bounded by $R(t)=(t^2+5/4)/64$. The proof uses the trapezoid estimate in its interior and continuity at $x=0$. The gap $\operatorname{Re}P_8(x+it)-R(t)$ has Lipschitz constant $121/4$ on the rectangle, from the bounds on the complex derivative of $P_8$ and the derivative of $R$.

At a mesh center $s=(x+iy)/768$ with integer $x,y$, use rational logarithms $\ell_k=L_k/100000$ for $1\le k\le8$, with
$$
(L_1,\ldots,L_8)=(0,69315,109861,138629,160944,179176,194591,207944).
$$
In the formula for $P_8$, replace $k^{-s}$ by
$$
E_k=\left(\sum_{j=0}^8\frac{(-s\ell_k/32)^j}{j!}\right)^{32}.
$$
Thus the rational expression at each center is $Q=\sum_{k=1}^7 E_k+E_8(8/(s-1)+1/2)$. The proof bounds the error of each replacement by $1/5000$ using the degree-eight Taylor remainder, five successive squarings, and the certified logarithm errors. The resulting bound is $|Q-P_8(s)|\le3/1000$.

Lean checked by kernel computation the inequality $\operatorname{Re}Q-R(\operatorname{Im}s)\ge m/1000$ at the following centers. The tests clear the positive denominators and evaluate the Taylor sums and powers with Gaussian-integer arithmetic.

| Edge segment | Integer coordinates $(x,y)$ | Indices $j$ | $m$ |
| --- | --- | --- | --- |
| Both vertical edges, lower part | $(0,961+2j)$ and $(768,961+2j)$ | $0\le j<288$ | $55$ |
| Both vertical edges, upper part | $(0,1539+6j)$ and $(768,1539+6j)$ | $0\le j<768$ | $137$ |
| Bottom edge | $(1+2j,960)$ | $0\le j<384$ | $55$ |
| Top edge | $(3+6j,6144)$ | $0\le j<128$ | $137$ |

The farthest distance to a center is $1/768$ for the rows with $m=55$ and $3/768$ for those with $m=137$. Lean checked that in both cases the rational error plus the Lipschitz loss leaves a margin of at least $1/100$. Thus $\operatorname{Re}\zeta\ge1/100$ on the four edges. The maximum modulus principle applied to $\exp(-\zeta)$ extends the bound throughout the rectangle. Conjugation gives the negative-height counterpart.

At any intermediate height in the left half strip, the real part of $I'(x+it)$ is strictly negative because both zeta terms have positive real part. Moving left from $1/2+it$, where $\operatorname{Re}I=0$, therefore gives $\operatorname{Re}I(x+it)>0$. Together the three height ranges exclude every zero off the critical line.

## Lean statements

`OMA.S_mo_94068.criticalStripIntegral` defines the oriented segment integral and `OMA.S_mo_94068.main` states the exclusion. `mo94068_of_intermediate` reduces the assertion to intermediate-height positivity, and `mo94068_of_rectangle_edges` propagates edge estimates. `OMA.solution` uses the checked certificate to discharge the edge estimates. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-94068/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-94068/proof.lean)
