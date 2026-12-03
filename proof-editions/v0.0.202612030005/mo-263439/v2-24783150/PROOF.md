# A counterexample to conjugating compact affinoid matrix groups into power-bounded entries

## Source and exact scope

The source asks if a compact subgroup over an affinoid algebra over a finite extension of $\mathbb Q_p$ can be conjugated into matrices over its subring of power-bounded elements. The formal convention uses the quotient topology from a Gauss-norm completion of a polynomial ring. An element is power bounded if its nonnegative powers form a bounded set over the base field. The desired conclusion requires power boundedness of every entry of the conjugate and its inverse. [MathOverflow 263439 (2017)](https://mathoverflow.net/questions/263439).

**Counterexample.** There exist a prime $p$, a finite normed field extension $K/\mathbb Q_p$, a $K$-affinoid algebra $A$, and a compact subgroup $L\subseteq\mathrm{GL}_n(A)$ for which no conjugating $g\in\mathrm{GL}_n(A)$ satisfies the stated entry conditions for every element of $L$.

## Proof

Let $K=\mathbb Q_2$ and let $T$ be the Gauss-norm completion of $K[x,y]$. Setting one of the variables to zero is a norm-bounded algebra map on polynomials and extends continuously to $T$. Use the image $A$ of the pair of restriction maps, realized as pairs in $K\langle x\rangle\times K\langle y\rangle$ with the same constant. This is a quotient algebra in the stated topology: the pair of restrictions is continuous and has a continuous right inverse taking a pair to the sum of its two components minus its common constant. In $A$ the coordinate elements satisfy $xy=0$.

For $r,s\in\mathbb Z_2$, put
$$
L(r,s)=I+\frac{r x}{2}E_{12}+\frac{s y}{2}E_{21},
$$
where $E_{ij}$ is the matrix unit. The identities $xy=0$ and $E_{12}^2=E_{21}^2=0$ show that multiplication adds the pairs and inversion negates them. Thus these matrices form a subgroup of $\mathrm{GL}_2(A)$. The map from $\mathbb Z_2^2$ is continuous for the units topology because both the matrix and its inverse vary continuously entrywise. Compactness of $\mathbb Z_2^2$ gives compactness of the image.

Assume $g$ satisfies the entry conditions and write $G$ for its value at the common origin. On the $x$-axis the conjugate of $L(1,0)$ is $I+xD(x)$ with $D(0)=G(E_{12}/2)G^{-1}$. Each entry is power bounded after restriction, since the restriction is continuous and linear over $K$. We use the following coefficient bound. In the Gauss norm, if $a=d+x c$ and $\|d\|\le1$ with $\|a^j\|\le C$ for all $j$, the binomial theorem gives $\|(xc)^j\|\le C$. Indeed $xc=a-d$, the powers of $d$ and the integer binomial coefficients have norm at most one, and the ultrametric inequality bounds the sum by the largest term. The coefficient of $x^j$ in $(xc)^j$ is $c(0)^j$. Since the Gauss norm bounds each coefficient, $|c(0)|^j\le C$ for every $j$, which implies $|c(0)|\le1$. This applies entrywise with $d$ the corresponding entry of the identity. Hence every entry of $G(E_{12}/2)G^{-1}$ has norm at most one. Applying the same argument on the $y$-axis to $L(0,1)$ gives that bound on $G(E_{21}/2)G^{-1}$.

The trace of their product has norm at most one by the ultrametric inequality applied to the matrix products and the trace. Cyclicity makes this trace $\operatorname{tr}((E_{12}/2)(E_{21}/2))=1/4$. Lean checks the two-by-two product and $|1/2|_2=2$, giving $|1/4|_2=4$. This contradiction uses only the entries of the conjugates and refutes the required simultaneous conditions.

## Lean statements

`OMA.S_mo_263439.main` states existence of the conjugator. `Mo263439.shift_origin_norm` gives the coefficient bound and `Mo263439.obstruction` proves the trace contradiction. `OMA.disproof` uses this subgroup over the two-axis affinoid algebra. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-263439/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-263439/proof.lean).
