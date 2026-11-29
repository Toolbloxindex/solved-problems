# A two-index formula from the exclusion walk

Let $`a_{k,n}`$ count the four-direction increasing $`k\times n`$ fillings, and put $`b_{k,n}=a_{k,n}/(kn)!`$, with $`b_{0,n}=1`$. For $`n\ge2`$, define the three row sets

```math
R_0=(0,\ldots,n-2),\qquad R_1=(1,\ldots,n),\qquad
 R_2=(0,\ldots,n-2,2n-1).
```

Write $`p=2n`$, $`\eta=4(-1)^{n-1}`$. For an ordered set $`R=(r_1,\ldots,r_l)`$ and $`q\ge0`$, let

```math
\mathcal D_q(R)=\eta^q
\sum_{k_1+\cdots+k_l=q,\ k_i\ge0}
\frac{\prod_{i<j}(r_j+p k_j-r_i-p k_i)}{\prod_i(r_i+p k_i)!}.
```

Only $`q=0,1,2`$ is needed for the five-row count. The identities are

```math
\begin{aligned}
 b_{1,n}&=1/n!,\\
 2b_{2,n}&=\mathcal D_1(R_0)+b_{1,n}^2,\\
 2b_{3,n}&=\mathcal D_1(R_1)+\mathcal D_1(R_2)-2b_{1,n}b_{2,n},\\
 2b_{4,n}&=\mathcal D_2(R_0)+2b_{1,n}b_{3,n}-b_{2,n}^2,\\
 2b_{5,n}&=\mathcal D_2(R_1)+\mathcal D_2(R_2)
                 -2b_{1,n}b_{4,n}-2b_{2,n}b_{3,n}.
\end{aligned}
```

Width one gives one filling at every height. This reduction leaves the specified width recurrence open. [OEIS statement](https://oeis.org/A181199/internal)

## The exclusion walk and the auxiliary mode

At a tableau prefix, the partially filled rows have distinct lengths in $`1,\ldots,n-1`$. The full rows precede them and the empty rows follow them. To verify this, order cells by their labels. A lower row with a positive unfinished length $`x`$ requires length at least $`x+1`$ immediately above, from the down-left comparisons. A full lower row requires a full upper row by the last column. These local inequalities also imply each cell's four immediate predecessors are present. Reading the labels therefore gives a walk of occupied sites $`1,\ldots,n-1`$. Incrementing a partial row moves its particle right into a vacant site. Starting a row injects at site 1 and completing it removes the particle at site $`n-1`$. Conversely follow the order of rows from rightmost occupied site to leftmost, injecting the earliest empty row and removing the earliest partial row. The walk starts and ends empty, and each complete particle uses exactly $`n`$ steps. Thus the closed walks of length $`kn`$ count $`a_{k,n}`$. This is the empty-configuration case of Dal Zovo's open exclusion correspondence. [Dal Zovo, 28 May 2026](https://arxiv.org/html/2605.29520v1)

Use exterior creation $`c_i^\dagger`$ and annihilation $`c_i`$ for modes $`0,1,\ldots,L`$ with $`L=n-1`$, satisfying $`\{c_i,c_j^\dagger\}=\delta_{ij}`$, and zero anticommutators within each kind. Exterior basis vectors are ordered by increasing occupied index. Put $`a=c_0^\dagger-c_0`$, $`b=c_0^\dagger+c_0`$, and

```math
H=a c_1^\dagger+\sum_{i=1}^{L-1}c_{i+1}^\dagger c_i-b c_L.
```

In the even parity subspace the auxiliary site 0 is occupied exactly when the number of occupied physical sites is odd. Injection has sign $`+1`$, since the sign of creating after an occupied auxiliary mode is cancelled by that of its annihilation in $`a`$. Bulk hops have sign $`+1`$ by adjacency. At the exit, $`c_L`$ removes the last occupied mode, with sign $`(-1)^{\#\text{ modes}-1}`$, and the prefactor minus sign makes the even-subspace exit positive. On the odd subspace the identical argument gives negative exits and positive other moves. Therefore, writing $`t`$ for formal time, $`u=t^n`$ and $`F(u)=\sum_{k\ge0} b_{k,n}u^k`$, the vacuum diagonal of $`\exp(tH)`$ is $`F(u)`$ and the diagonal at the state containing only mode 0 is $`F(-u)`$. The quadratic extension is the open noninteracting operator studied for its spectrum by Nakerst, Prosen and Haque. [Nakerst, Prosen and Haque, 1 February 2024, §IV and Appendix A](https://arxiv.org/html/2402.00662v1)

## Two determinant identities

Write the conjugated annihilators as $`\widehat c_i=e^{tH}c_i e^{-tH}=\sum_j(P_{ij}c_j+Q_{ij}c_j^\dagger)`$, and let $`P_{\rm int}`$ delete row and column 0 from $`P`$. Then

```math
F(u)^2=\det P,\qquad F(u)F(-u)=\det P_{\rm int}.
```

For completeness, let $`\psi=e^{tH}|0\rangle`$ and $`Z=\langle0|\psi\rangle`$. Since $`P(0)=I`$, the equations $`\widehat c_i\psi=0`$ give $`c_i\psi=\sum_j R_{ij} c_j^\dagger\psi`$ with $`R=-P^{-1}Q`$. The anticommutators make $`R`$ skew. Write the quadratic operator as $`c^\dagger A c+\tfrac12\sum B_{ij}c_i^\dagger c_j^\dagger+\tfrac12\sum C_{ij}c_i c_j`$ with skew $`B,C`$, where $`\mathop{\mathrm{tr}}\nolimits A=0`$. The vacuum equation gives $`Z'/Z=\tfrac12\mathop{\mathrm{tr}}\nolimits(CR)`$. The commutator on annihilator coefficients gives $`P'=-PA-QC`$, so $`(\det P)'/\det P=\mathop{\mathrm{tr}}\nolimits(RC)`$ and both sides of $`Z^2=\det P`$ start at one.

Write the conjugated creators as $`\widehat c_i^\dagger=\sum_j(\widetilde Q_{ij}c_j+\widetilde P_{ij}c_j^\dagger)`$. The coefficient of the one-particle states in $`e^{tH}c_i^\dagger|0\rangle=\widehat c_i^\dagger\psi`$ is the $`i`$-th row of $`Z(\widetilde P+\widetilde Q R)`$. The mixed anticommutators give $`P\widetilde P^\mathsf T+Q\widetilde Q^\mathsf T=I`$, so $`\widetilde P+\widetilde Q R=P^{-\mathsf T}`$. Multiplying the auxiliary one-particle diagonal entry by $`Z`$ gives $`\det P\,(P^{-1})_{00}=\det P_{\rm int}`$.

## The signed cycle and its odd coefficients

The commutator $`[H,\cdot]`$ acts along a $`2n`$-cycle on the linear forms

```math
a,\ c_1^\dagger,\ldots,c_L^\dagger,\ b,\ c_L,\ldots,c_1.
```

The directed weights are 2 from $`a`$ to $`c_1^\dagger`$, 1 along the creation chain, $`-1`$ from $`c_L^\dagger`$ to $`b`$, 2 from $`b`$ to $`c_L`$, $`-1`$ along the annihilation chain, and 1 from $`c_1`$ to $`a`$. This follows from $`[xy,z]=x\{y,z\}-\{x,z\}y`$. One circuit has weight $`\eta`$, as in the earlier spectral calculation.

Put $`\epsilon=(-1)^{n-1}`$ and $`f_d=\sum_{h\ge0,\,2nh+d\ge0}\eta^h u^{2h}/(2nh+d)!`$. Rescale $`P_{ji}`$ by $`(-1)^{j-i}t^{i-j}`$, which preserves determinants. For $`i,j>0`$ the result is $`f_{j-i}`$. The entries involving 0 follow by inserting $`c_0=(b-a)/2`$ and using the path weights:

```math
P_{j0}=f_j+2u f_{n+j},\qquad
 P_{0i}=\epsilon(u f_{n-i}+2u^2 f_{2n-i}),\qquad
 P_{00}=f_0+(1+\epsilon)u f_n.
```

All entries here are after rescaling. The internal determinant is therefore $`\sum_q \mathcal D_q(R_0)u^{2q}`$.

For the odd part of $`\det P`$, regard the ordinary matrix as having row and column indices $`0,\ldots,n-1`$, with entry $`f_{\text{row}-\text{column}}`$. Replace row index 0 by half of row 0 plus $`\epsilon u`$ times row $`n`$, and column index 0 by column 0 plus $`2u`$ times column $`-n`$. The off-diagonal entries involving index 0 agree by $`\eta u^2 f_{d+2n}=f_d-\mathbf1_{d\ge0}/d!`$. At the corner these simultaneous substitutions give $`P_{00}-1/2`$, so the actual determinant adds the even term $`\det P_{\rm int}/2`$. In the substituted determinant only two terms are odd. Row 0 with column $`-n`$ contributes $`u`$ times its determinant. Transposing and reflecting the indices about $`n-1`$, then reversing both index orders, gives row set $`R_2`$ and consecutive column indices starting at 0. Row $`n`$ with column 0 contributes $`\epsilon u`$ times its determinant. Moving the row $`n`$ from first to last cancels $`\epsilon`$ and gives row set $`R_1`$. Thus

```math
\frac{F(u)^2-F(-u)^2}{2}
 =u\sum_{q\ge0}(\mathcal D_q(R_1)+\mathcal D_q(R_2))u^{2q}.
```

To see the coefficient of an ordinary determinant with row indices $`r_i`$ and consecutive column indices $`j=0,\ldots,l-1`$, choose the $`u^{2k_i}`$ term in each row. The resulting entries are $`1/(r_i+2nk_i-j)!`$, with a negative factorial interpreted as a zero entry. Multiplying row $`i`$ by $`(r_i+2nk_i)!`$ gives the monic falling factorials of degrees $`j`$. Their determinant is the signed Vandermonde. This proves both coefficient identities and hence the formulas for $`b_{1,n},\ldots,b_{5,n}`$.

## A proposed next attack on the width recurrence

Put $`V_R=\prod_{x<y\in R}(y-x)/\prod_{x\in R}x!`$ and $`g_R(x;h)=x!/(x+h)!\prod_{y\ne x}(x+h-y)/(x-y)`$. In the only two-index term the pair interaction is explicit:

```math
\frac{\mathcal D_2(R)}{16 V_R}
=\sum_{x\in R}g_R(x;4n)
+\sum_{x<y\in R}g_R(x;2n)g_R(y;2n)
\frac{(x-y)^2}{(x-y)^2-(2n)^2}.
```

For each of the interval rows the $`g_R`$ term simplifies to a factorial ratio and linear factors, by writing the product as $`P_R(x+h)/(hP_R'(x))`$ for $`P_R(z)=\prod_{r\in R}(z-r)`$. There is one additional row $`2n-1`$ in $`R_2`$. This gives a two-index hypergeometric route to the order-two forced identity in [the main proof](PROOF.md). Compare the same combination of the three row sets throughout:

```math
b_{5,n}
=\tfrac12\big(\mathcal D_2(R_1)+\mathcal D_2(R_2)-b_{1,n}\mathcal D_2(R_0)\big)
 -(b_{1,n}^2+b_{2,n})b_{3,n}+\tfrac12 b_{1,n}b_{2,n}^2.
```

The exact controls compare this reduction to both the full determinant and literal row-word dynamics for widths 2–20 and one to five rows. At width four this gives $`985`$. The derivation of the coefficient extraction and low-row formulas is an author-side result, with the walk interpretation and the quadratic operator credited above. A fresh review should check the exterior signs and both determinant identities. No width recurrence or Lean theorem is claimed here. [Checker](https://github.com/Toolbloxindex/solved-problems/blob/v1.69.0/results/a181199-two-winding-reduction/check_winding_formula.py)
