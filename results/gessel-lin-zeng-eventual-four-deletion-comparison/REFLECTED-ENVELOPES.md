## Exterior sign for $`0<u\le2^{-316}`$

Use the earlier positive reflected coefficient law with $`y=u/(1+u)`$, $`v=n\sqrt y`$, $`a=\log n`$, $`\ell=\log(n/(1+v))`$, and $`M=\lceil8v\rceil+\lceil10a\rceil`$. At the proposed rank cutoff one has $`a\ge10^{10}`$, $`M/n\le1/1000`$, $`n2^{-158}\ge1`$, and $`\ell\ge157\log2>104`$. The upper term ratio is less than $`1/4`$ after the index $`\lceil8v\rceil`$, using $`\sqrt y\le2^{-158}<1/16`$. When $`v>64a`$, the lower term ratio is at least $`4`$ through $`\lfloor v/4\rfloor`$, since this index is below $`n-2`$. The discarded upper interval $`m\ge M`$ has weighted probability at most $`4n^{-10}`$ with weight $`(1+m/n)^4`$. The discarded lower interval $`m\le\lfloor v/8\rfloor`$, when used, has weighted probability at most $`12n^{-10}`$. Compare in each case to the normalizer term at $`\lceil8v\rceil`$ or $`\lfloor v/4\rfloor`$, respectively, and sum the geometric series. These are the same tail bounds as in the earlier proof with $`\varepsilon_n`$ replaced by the constant $`2^{-158}`$. [Reflected laws, ratios and tails](https://github.com/Toolbloxindex/solved-problems/blob/203354874d2548828031806577a67fbb399f1811/results/gessel-lin-zeng-four-deletions-propagation/PROOF.md)

For the marked expectation $`R_{i,m}`$ from that proof, $`i=3,4`$, write $`H`$ for the reciprocal-weight sum in the occupied set and $`L_m=\sum_{m<h\le n+m}1/h`$. Let $`X`$ be the sum of the small reciprocal weights $`1/h`$ with $`h\le m`$ that are absent from the hole set. Then $`L_m\le H\le L_m+X`$. On the retained indices for $`v>64a`$, one has $`v/8<m+1\le9v`$, $`m\ge25`$, and

```math
\ell-9/4<L_m<\ell+9/4+1/500.
```

For these bounds use $`\log9<9/4`$, $`m/n\le1/1000`$, and the sharper integral comparison
$`\log((n+m)/(m+1))\le L_m\le\log((n+m)/(m+1))+1/m`$.
In the upper bound here $`m>8a-1`$ makes $`1/m<1/1000`$.

The conditional absence bound $`5 h^2/m^2`$ gives moments of $`X`$ through order four bounded by the partition polynomials for a parameter $`\lambda=(5/2)(1+1/m)\le13/5`$. Explicitly the bounds are $`\lambda,\lambda+\lambda^2,\lambda+3\lambda^2+\lambda^3,\lambda+7\lambda^2+6\lambda^3+\lambda^4`$. As $`[\,\mathbb E(L+X)^4\,]^{1/4}\le L+3`$ for $`L\ge16`$, one gets $`\|H\|_i\le L_m+3`$. The fourth-power inequality follows by expanding and comparing the cubic gain $`4(3-\lambda)L^3`$ to the other three terms at $`L=16`$ after division by $`L^3`$. For the lower bound, the collision estimate $`i!e_i\ge H^i-12H^{i-2}`$ implies $`i!e_i\ge(H-1/8)^i`$ when $`H\ge64`$. Indeed $`H^i-(H-1/8)^i\ge (i/8)(H-1/8)^{i-1}\ge H^{i-1}/3\ge12H^{i-2}`$. Therefore on the central range with $`v>64a`$,

```math
(\ell-5/2)^i/i!\ \le R_{i,m}
 \le (1.001)^4(\ell+11/2)^i/i!.
```

For the prefactor use $`1\le (1+m/n)(1+m/(n+1))^{i-2}e_m([N+1])/e_m([N])\le(1+m/n)^i`$.

When $`v\le64a`$ the retained range has $`m+1\le525a`$, so $`|L_m-\ell|\le\sqrt a`$ and $`\ell\ge a-\sqrt a`$. Because $`a\ge10^{10}`$, $`(\sqrt a+7)/\ell<1/1000`$. The universal fourth moment bound $`\mathbb E X^4<7^4`$ and the simpler ordered-mark estimate $`i!e_i\ge(H-3)^i`$ give relative factors $`(0.999)^4`$ and $`(1.001)^8`$ for $`R_{i,m}`$ in this range.

The retained probability is at least $`1-16n^{-10}`$, and the total discarded contribution is at most $`16n^{-8}\le10^{-4}\ell^i/i!`$. Here use the global bound $`R_{i,m}\le(1+m/n)^i(1+a)^i/i!`$ and $`(1+a)^4\le n^2`$. With $`\ell>104`$, the two central estimates and tails give

```math
\frac{181}{200}\,\ell^i/i! \le \mathbb E_y R_{i,J_0}
 \le \frac{31}{25}\,\ell^i/i!\qquad(i=3,4).
```

The bounds hold at both $`u`$ and $`u/16`$. The latter replaces $`v`$ by a value in $`[v/4,v]`$, so $`\ell`$ changes by less than $`3/2`$. In the reflected ratio for $`G_n`$, both marked expectations enter with positive coefficients. Thus

```math
\frac{G_n(1+u/16)}{G_n(1+u)}
 \le (1.001)\frac{31/25}{181/200}(1+(3/2)/104)^4
 <47/32.
```

