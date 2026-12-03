# A counterexample to almost-everywhere asymptotic constancy under strong ergodicity

## Source and exact scope

The [2018 MathOverflow problem](https://mathoverflow.net/questions/310695) asks whether a sequence of measurable maps that is asymptotically invariant almost everywhere under a strongly ergodic action must become asymptotically constant almost everywhere in the pair of arguments. An action on a probability space is strongly ergodic if it preserves measure and if, for every sequence of measurable sets $A_j$ satisfying $\mu(A_j\triangle gA_j)\to0$ for every $g$, one has $\mu(A_j)(1-\mu(A_j))\to0$. Almost every pair is with respect to the product probability measure.

**Counterexample.** There is a strongly ergodic action of a countable group on a probability space $(X,\mu)$ and a sequence of measurable maps $\sigma_j$ into a complete separable metric space for which
$$
d(\sigma_j(x),\sigma_j(gx))\longrightarrow0
$$
for every $g$ on a common full-measure set of $x$, but $d(\sigma_j(x),\sigma_j(y))\to0$ fails as an almost-everywhere assertion on $X\times X$. The example takes values in $\mathbb R$ and has the translate convergence at every $x$.

## Proof

### A strongly ergodic action

Use the torus $\mathbb T^2$ with normalized Haar measure and let the free group on four generators act by the four shears that add either $3$ or $-3$ times one coordinate to the other. The inverse of each shear changes its sign. Each is a continuous group automorphism, so it preserves normalized Haar measure. Equivalently, one can integrate first in the altered coordinate, where the shear acts by a translation.

For each nonzero frequency $k\in\mathbb Z^2$, retain the coordinate of larger absolute value, with the first winning ties. Its value $v$ is nonzero. Add $3v$ or $-3v$ to the other coordinate $u$ to obtain two target frequencies. Since $|u|\le |v|$, the altered value has magnitude at least $2|v|$. Thus a target reveals both the retained coordinate and its value. The sign of the ratio of the two coordinates determines the sign of the shear, since $(u\pm3v)/v$ lies in $[2,4]$ or $[-4,-2]$. Subtracting the added term then reconstructs the source. Hence the map from the two copies of the nonzero lattice to the targets is injective.

For complex numbers $z,w$,
$$
|z|^2\le\tfrac32|w|^2+3|z-w|^2.
$$
This follows by expanding $z=w+(z-w)$ and bounding the cross term by $\frac12|w|^2+2|z-w|^2$. Apply it to a square-summable sequence $a(k)$ and the two targets at each $k$. The target sum of $|a|^2$ is at most the original sum by injectivity. Subtracting the resulting $\frac32$ times the original sum from the two source copies gives
$$
\sum_{k\ne0}|a(k)|^2\le6\sum_{s}\sum_{k}|a(sk)-a(k)|^2,
$$
where $s$ ranges over the four shears on the frequency lattice. Take $a$ to be the Fourier coefficients of $1_A$ for a measurable set $A$. Parseval and the zero coefficient $\mu(A)$ give the variance $\mu(A)(1-\mu(A))$ on the left. The action on frequencies is by transposes or inverse transposes of the original matrices, which are again the four shears. Thus the four inner sums are the squared $L^2$ norms of the differences of translated indicators, namely the measures of the corresponding symmetric differences. The variance tends to zero for any asymptotically invariant sequence of sets. This proves strong ergodicity.

### Asymptotically invariant functions

Choose finite symmetric sets $S_n$ of group elements containing the identity and eventually containing each element, by taking successive finite portions of an enumeration and adding their inverses. For each $n$ take a finite open cover by sets $U_{n,i}$ of measure at most $2^{-n}/(|S_n^n|+1)$. Every point has such a neighborhood by absence of point masses and outer regularity, and compactness supplies a finite cover. Put
$$
f_{n,i}(x)=\frac{1}{n+1}\sum_{r=0}^{n}1_{S_n^rU_{n,i}}(x).
$$
The sets increase with $r$. Their indicators are measurable because the action maps are measure-preserving homeomorphisms. The function equals $1$ on $U_{n,i}$ and $0$ outside $S_n^nU_{n,i}$, whose measure is at most $2^{-n}$ by the union bound. If $g\in S_n$, membership at $x$ in the set with index $r$ implies membership at $gx$ in the set with index $r+1$. The converse shift holds with $g^{-1}$. These two shifts yield $|f_{n,i}(gx)-f_{n,i}(x)|\le 1/(n+1)$, since each shift loses at most one indicator from the sum.

Use a bijective pairing of natural numbers to index $(n,i)$, assigning the zero function when $i$ is outside the cover at $n$. There are finitely many valid pairs with $n$ less than any fixed bound. This and the preceding estimate give translate convergence for every $x$ and $g$.

Suppose the pairwise distances converged to zero almost everywhere. By Fubini choose an $x$ for which they converge to zero for almost every $y$, and for each $n$ select $i_n$ with $x\in U_{n,i_n}$. The indices of $(n,i_n)$ tend to infinity. The measures of $S_n^nU_{n,i_n}$ are summable, so by Borel–Cantelli almost every $y$ lies outside these sets for all sufficiently large $n$. For such a $y$ on the full-measure slice of convergence, the selected functions take values $1$ at $x$ and $0$ at $y$. The distances on these indices are eventually $1$, in contradiction to convergence to zero. Lean verifies the numerical value $|1-0|=1$ and the summability bound by the geometric series of total $2$.

## Lean statements

OMA.S_mo_310695.main states the proposed almost-everywhere pairwise convergence under the translate hypothesis. OMA.disproof proves its negation. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-310695/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-310695/proof.lean)
