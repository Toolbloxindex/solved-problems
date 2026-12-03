# A prime-to-three obstruction for conjugates of a congruence subgroup

There is a finite extension $L$ of $\mathbb Q_3$ and a closed non-solvable subgroup $G$ of the first congruence subgroup of $\mathrm{SL}_2(\mathcal O_L)$ with the following property. If a finite subgroup $H$ of $\mathrm{GL}_2(\mathcal O_L)$ of order prime to three has $\bigcap_{h\in H}hGh^{-1}$ open in $G$, then $H$ is abelian. This disproves the requested existence of a nonabelian $H$ for all odd primes.

## The subgroup

Take $L$ to be the splitting field of $X^3-3$ over $\mathbb Q_3$, choose $a$ with $a^3=3$, and set $D=\operatorname{diag}(a,1)$. Write $R=\mathcal O_L$ and $\mathfrak m$ for its maximal ideal. In the first congruence subgroup $K$, let

$$
G=\{g\in K:DgD^{-1}\text{ has entries in }\mathbb Q_3\}.
$$

The embedded field $\mathbb Q_3$ is closed in $L$, so $G$ is closed. For either off-diagonal matrix unit $E_{ij}$ and $b\in\mathbb Z_3$, the matrix $D^{-1}(I+3bE_{ij})D$ belongs to $G$. Its difference from the identity has off-diagonal entry either $a^2b$ or $a^4b$, which lies in $\mathfrak m$. The two transvections with parameter $3$ generate a non-solvable subgroup of $\mathrm{SL}_2(\mathbb Z)$, since their reductions modulo $5$ generate $\mathrm{SL}_2(\mathbb F_5)$ by elementary row operations and the latter group has nonabelian simple quotient $\mathrm{PSL}_2(\mathbb F_5)$. Conjugating these transvections by $D^{-1}$ puts that subgroup in $G$.

## Reduction of a finite group of conjugators

Assume the intersection in the claim is open. It contains each off-diagonal transvection above with $b=3^n$ for all sufficiently large $n$, since these approach the identity. Fix $h\in H$ and write $X=DhD^{-1}$. Because $h^{-1}$ is also in $H$, conjugating such a sufficiently small transvection by $h$ gives a member of $G$. After applying $D$, subtract the identity and divide by the nonzero rational parameter $3^{n+1}$. Thus $XE_{ij}X^{-1}$ has entries in $\mathbb Q_3$ for the two off-diagonal units. Multiplication gives the same conclusion for the two diagonal units. Choosing a nonzero entry of $X^{-1}$ shows that all entries of $X$ are proportional to elements of $\mathbb Q_3$: if $(X^{-1})_{kl}\ne0$, then the $(i,l)$ entry of $XE_{jk}X^{-1}$ is $X_{ij}(X^{-1})_{kl}$. Thus $X$ is a scalar multiple of a matrix over $\mathbb Q_3$.

Normalize the valuation by $v(3)=1$, so $v(a)=1/3$. With $h=(h_{ij})$, the entries of $X$ on the diagonal are those of $h$, and off the diagonal they are $ah_{01}$ and $a^{-1}h_{10}$. If $h_{10}$ were a unit, the minimum valuation of the entries of $X$ would be $-1/3$. Scaling $X$ to a matrix $Y$ over $\mathbb Z_3$ with a unit entry would then require a scalar of valuation $1/3$. But the determinant of $h$ is a unit, so $v(\det Y)=2/3$, impossible for a determinant in $\mathbb Q_3^\times$. Thus $h_{10}\in\mathfrak m$. In turn the determinant forces both diagonal entries of $h$ to be units. If $h_{01}$ were a unit, the ratio $X_{01}/X_{00}$ would have valuation $1/3$, impossible since the entries of $X$ are proportional to rational $3$-adic numbers. Both off-diagonal entries therefore vanish modulo $\mathfrak m$.

Reduction modulo $\mathfrak m$ is injective on $H$. Indeed an element $I+A$ in its kernel has entries of $A$ in $\mathfrak m$. If $A\ne0$, take the least valuation of its entries. Raising $I+A$ to a power $m$ prime to three leaves the term $mA$ at that valuation, whereas every higher-order term has strictly larger valuation, so the power cannot be the identity. The kernel is therefore trivial because every element of $H$ has order prime to three. The image of $H$ consists of diagonal matrices, which commute, so $H$ is abelian as claimed.

[Source problem on MathOverflow](https://mathoverflow.net/questions/467322)
