# Sets of every common Fourier, Hausdorff and Minkowski dimension in the real line

## Source and exact scope

The [2020 MathOverflow problem](https://mathoverflow.net/questions/371960) asks for a real set with the same prescribed Fourier, Hausdorff and Minkowski dimension. For a Borel set its Fourier dimension is the supremum of $t\in[0,1]$ for which a probability measure whose support is contained in the set has characteristic function $O(|\xi|^{-t/2})$ as $|\xi|\to\infty$. The Minkowski dimension is the ordinary limit as $r\downarrow0$ of $1-\log |A_r|/\log r$, where $A_r=\{x:\operatorname{dist}(x,A)<r\}$ and $|A_r|$ is Lebesgue measure.

**Theorem.** For every real $s\in[0,1]$, there is a nonempty bounded Borel set $A\subseteq\mathbb R$ with Fourier, Hausdorff and ordinary Minkowski dimensions all equal to $s$.

## Proof outline

The complete proof, including the quantitative sign choice and Fourier estimates at all scales, is in the checked Lean files.

### A dyadic set with controlled ball masses

The endpoints use $\{0\}$ and $[0,1]$. For the point the only supported probability measure has characteristic function of absolute value one, and the length of its $r$-neighborhood is $2r$. For the interval normalized Lebesgue measure has characteristic function $(e^{i\xi}-1)/(i\xi)$ away from zero, its Hausdorff dimension is one, and its $r$-neighborhood has length $1+2r$.

Take $0<s<1$ and set $N_n=2^{\lfloor ns\rfloor}$. At stage $n$ retain $N_n$ dyadic intervals of length $2^{-n}$. Keep both halves of each interval when the floor increases and choose one half of each when it does not. The closed limit set is compact and nonempty. By consistently identifying addresses in the finite levels, push forward Lebesgue probability on $[0,1)$ to the limit. Each address at level $n$ contributes mass $1/N_n$ in its interval. The checked ball estimates are
$$
\mu(B(x,r))\ge \tfrac12 r^s\quad(x\in A),\qquad
\mu(B(x,r))\le 28r^s\quad(x\in\mathbb R),\qquad 0<r<1.
$$
The lower bound uses a sufficiently small retained interval containing $x$. The upper bound counts the bounded number of intervals of a comparable dyadic scale that meet the ball, using the address portions to allow for shared endpoints. The comparison uses $2^{ns-1}<N_n\le2^{ns}$. The upper mass bound gives the Hausdorff lower bound by summing the masses of covering balls. Separated centers, disjoint smaller balls of controlled lower mass and a covering by larger balls give the Hausdorff upper bound and two-sided bounds by constant multiples of $r^{1-s}$ for the thickening length. The logarithmic ratio therefore has a limit.

### Fourier decay and the upper bound

Write $F_n$ for the characteristic function of the level measure uniformly spread on the retained intervals. These functions converge pointwise to the characteristic function of the address measure, since at each scale the endpoint, the uniform point in its interval, and its limit address are within $2^{-n}$ of each other. Keeping both children leaves the level measure unchanged. At a one-child step, $F_{n+1}-F_n$ factors into the signed exponential sum of the parent positions, divided by $N_n$, times the Fourier factor for the difference between the two child halves. To choose signs, balance the positive and negative real and imaginary parts on a grid of $2^{2n}$ frequencies in a period of the parent-position sum. The proof uses independent signs and the exponential moment bound for signed sums, then a union bound over the grid. The Lipschitz bound between grid points yields a choice with uniform signed-sum norm at most $24(n+1)\sqrt{N_n}$. The proof checks the grid count and interpolation constants.

The uniform-interval Fourier factor is bounded by the minimum of one and a constant divided by the frequency magnitude. The child-difference factor also vanishes to first order at zero. These estimates give, for every $0\le t\le1$ and every $\xi\ne0$,
$$
|F_{n+1}(\xi)-F_n(\xi)|
\le 192(n+1)2^{n(t-s)/2}|\xi|^{-t/2}.
$$
For $t<s$ the bound is summable in $n$. After including the bound for $F_0$ and passing to the limit, every exponent $t<s$ is attained as a decay bound for $\mu$.

To exclude a faster exponent $t>s$ for another supported probability measure $\nu$, choose $u<s$ with $q=(u+t)/2>s$. Then $q<1$. Integrate the product of the characteristic functions of $\mu,\nu$ at opposite frequencies $\xi/r,-\xi/r$ against the standard Gaussian law. The decay bounds give an absolute upper bound of a constant times $r^q$ since the Gaussian has a finite $|\xi|^{-q}$ integral. By Fourier integration the same expression is the average of $e^{-((x-y)/r)^2/2}$ against the product of the two measures. On $|x-y|<r$ this kernel is at least $e^{-1/2}$; the lower ball mass bound for $\mu$, at every point of the support of $\nu$, gives a lower bound of a positive constant times $r^s$. The bounds are incompatible as $r\downarrow0$. This proves that the Fourier dimension is precisely $s$.

## Lean statements

OMA.S_mo_371960.main states joint equality of the three dimensions throughout the closed unit interval. OMA.solution proves the statement. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-371960/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-371960/proof.lean)
