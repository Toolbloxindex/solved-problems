# Strong ergodicity does not force almost-everywhere constancy of asymptotically invariant maps

There is a strongly ergodic action of a countable group on a probability space and a sequence of measurable real functions whose differences from each fixed translate tend to zero at every point. Nevertheless, for almost every pair of points the distances between their values fail to tend to zero.

## A strongly ergodic action on the torus

Use normalized Haar measure on $\mathbb T^2$ and let the free group on four generators act by the two coordinate shears with coefficients $3$ and $-3$. These integral automorphisms preserve Haar measure. Their transposes, and their inverses, give the same four shears on the Fourier index lattice.

Route each nonzero $k\in\mathbb Z^2$ to two indices, by adding $3$ or $-3$ times its larger absolute coordinate to the other coordinate, with the first coordinate winning ties. The altered coordinate has strictly larger magnitude than the retained coordinate. Its sign relative to the retained one determines which sign was used. Thus the image determines the input index and the sign, proving the resulting map from two copies of the nonzero lattice is injective.

For complex $z,w$, one has $|z|^2\le(3/2)|w|^2+3|z-w|^2$. Apply this to a square-summable sequence $a(k)$ and the two targets of each index. Injectivity bounds the sum of the target squares by the sum of the original squares over nonzero indices. Consequently

$$
\sum_{k\ne0}|a(k)|^2\le6\sum_g\sum_k |a(gk)-a(k)|^2,
$$

where $g$ ranges over the four shears. For the Fourier coefficients of the indicator of a measurable set $A$, Parseval identifies the left side with $\mu(A)(1-\mu(A))$ and each inner sum on the right with $\mu(A\mathbin\triangle gA)$. Hence sets asymptotically invariant under every group element have $\mu(A)(1-\mu(A))\to0$. This is strong ergodicity.

## Functions with large differences on infinitely many indices

Take finite symmetric sets $S_n$ of group elements containing the identity and eventually containing each group element. For each $n$, cover the torus by finitely many open sets $U_{n,i}$ of measure at most $2^{-n}/(|S_n^n|+1)$. Such a cover exists by atomlessness, outer regularity and compactness. Put

$$
f_{n,i}(x)=\frac{1}{n+1}\sum_{r=0}^{n}1_{S_n^rU_{n,i}}(x).
$$

The sets in the sum increase with $r$. The function is $1$ on $U_{n,i}$ and $0$ outside $S_n^nU_{n,i}$, a set of measure at most $2^{-n}$. If $g\in S_n$, membership in the $r$th set at $x$ implies membership in the $(r+1)$st at $gx$, and vice versa since $S_n$ is symmetric. Comparing the sums after this one-term shift gives $|f_{n,i}(gx)-f_{n,i}(x)|\le1/(n+1)$.

List the functions by increasing $n$ and then by the finitely many indices $i$. For any fixed $g$ the translate difference tends to zero everywhere by the displayed bound. Now fix $x$ and at each $n$ choose the first $i(n,x)$ with $x\in U_{n,i(n,x)}$. The sequence of sets $S_n^nU_{n,i(n,x)}$ has summable measures. For almost every $y$, Borel–Cantelli gives $f_{n,i(n,x)}(y)=0$ for all sufficiently large $n$, while the same functions are $1$ at $x$. The choices are measurable because the covers are finite and open. Fubini gives the asserted failure for almost every pair. The example concerns convergence at almost every pair and leaves convergence in measure as a separate property.

[Source problem on MathOverflow](https://mathoverflow.net/questions/310695)
