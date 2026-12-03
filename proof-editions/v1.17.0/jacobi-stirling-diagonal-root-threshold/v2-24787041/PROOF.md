# The sharp real-rootedness cutoff for Jacobi–Stirling diagonal numerators at nonnegative parameters

## Source and exact scope

[Lin and Zeng, §2 (2013)](https://arxiv.org/html/1309.4237v2#S2) study the second-kind Jacobi–Stirling diagonals, in particular the range where their numerator zeros are nonpositive. Here the parameter $u$ is nonnegative, and the criterion is splitting over $\mathbb R$, allowing positive and repeated roots. Write $D_k(n)=\mathrm{JS}(n+k,n;u)$. Equivalently $D_0(n)=1$, $D_k(0)=0$ for $k\ge1$, and $D_k(n+1)-D_k(n)=(n+1)(n+1+u)D_{k-1}(n+1)$. Put
$$
A_k(x;u)=(1-x)^{3k+1}\sum_{n\ge0}D_k(n)x^n
$$
as an equality of formal power series.

**Theorem.** There is $\rho\in(41/20,33/16)$ with $\Delta(\rho)=0$, where $\Delta$ is the cubic discriminant of
$$
f_u(x)=(1+u)^2+(14+10u)x+(21-6u-3u^2)x^2+2(2-u)(1-u)x^3,
$$
such that for each $u\ge0$, every $A_k(x;u)$ with $k\ge1$ is represented by a splitting real polynomial if and only if $u\le \rho$.

## Proof

Write $P_m(y)$ for the auxiliary polynomial at rank $m+1$. Set $P_0=1+u+2y$ and use
$$
L_{a,b}p=y(1+y)p'+(a+by)p,\qquad P_{m+1}=L_{1,m+3}L_{1+u,m+3}P_m .
$$
Each step raises degree by at most one, so $\deg P_m\le2m+1$. If $P_m=\sum_i p_i y^i$, the binomial representation is
$$
D_{m+1}(n)=\sum_i p_i\binom{n+m+1}{m+2+i}.
$$
Here a binomial coefficient beyond the top index is zero. To verify the representation, for $B_{T,l}(p)=\sum_i p_i\binom{T}{l+i}$, Pascal's identity gives $B_{T+1,l+1}=B_{T,l}+B_{T,l+1}$. On a monomial $y^i$ the step gives $(a+i)y^i+(b+i)y^{i+1}$. Thus $B_{T,l}(L_{1+c,l+1}p)=(T-l+1+c)B_{T,l}(p)$ by $(l+i+1)\binom{T}{l+i+1}=(T-l-i)\binom{T}{l+i}$. Using this twice for $c=0,u$ yields the required factor $(n+1)(n+1+u)$ in the difference equation, with Pascal giving the difference in $n$. For the base polynomial $P_0$, the same difference in $n$ is $(1+u)\binom{n+1}{1}+2\binom{n+1}{2}=(n+1)(n+1+u)$, as required for rank one. The zero initial value follows from the lower binomial index. This proves the formula by induction on rank and index.

The generating series of the $i$th binomial term is $x^{i+1}(1-x)^{-(m+3+i)}$ by the negative binomial expansion. Hence the numerator is
$$
A_{m+1}(x;u)=x(1-x)^{2m+1}P_m\!\left(\frac{x}{1-x}\right)
$$
interpreted by polynomial expansion. In particular at rank two it equals $xf_u(x)$ by substituting the two steps into $P_0$ and expanding. At rank one it always splits. For a real splitting $P_m$, each factor $y-r$ under the inverse change is replaced by $x-r(1-x)$, which can be a nonzero constant when $r=-1$. Extra factors $1-x$ account for any degree smaller than $2m+1$. Thus splitting transfers to $A_{m+1}$.

### Rank two and propagation

For the cubic with coefficients $a,b,c,d$ in descending order, its discriminant is $b^2c^2-4ac^3-4b^3d-27a^2d^2+18abcd$. For $a\ne0$, factoring out a real root $r$ leaves a real quadratic whose discriminant multiplies $a^4$ and the square of its monic value at $r$ to give the cubic discriminant, when the quadratic is normalized to be monic. If that square vanishes, the quadratic already has the real root $r$ and splits. Otherwise the cubic splits precisely when the quadratic discriminant is nonnegative. At $u=1,2$ the leading cubic coefficient vanishes, and the splitting of the resulting quadratic is checked directly by its positive discriminant.

On $-1\le u\le2$, write $t=(u+1)/3$. Lean checks that $\Delta$ expands in the basis $t^j(1-t)^{6-j}$ with coefficients $6144,113664,312576,754944,676992,663360,11376$ in increasing $j$. All are positive, so $\Delta>0$ throughout that interval. At $u=2+s$ its coefficients in increasing powers of $s$ are $11376,-198368,-274352,-164928,-53744,-9440,-720$. It is strictly decreasing for $s\ge0$. Lean verifies positive and negative signs at $41/20$ and $33/16$, respectively. By continuity there is a unique zero between them and the sign changes there. Thus for $u\ge0$ rank two splits precisely when $u\le\rho$.

On this range the transformed rank-two polynomial is $(1+y)^3 f_u(y/(1+y))$. Its real factorization follows from that of $f_u$, with a factor $1+y$ for any missing degree. Its coefficients in increasing order are $(1+u)^2,17+16u+3u^2,52+20u,40$, so every root is strictly negative. To continue, suppose a nonzero splitting $p$ has only negative roots and $0<a<b$. Divide $L_{a,b}p$ by $y(1+y)p$ as rational functions. The result is a sum of simple fractions with poles at the distinct roots of $y(1+y)p$. At $0$ the residue is $a$, at $-1$ it is $b-a$ plus any multiplicity from $p$, and at every other root it is its positive multiplicity in $p$. All residues are positive. After multiplying back by $y(1+y)p$, each repeated root retains its multiplicity minus one in the augmented polynomial. The remaining factor is the sum of the cofactors of its distinct nodes weighted by their positive residues. Between each pair of successive nodes the reciprocal sum changes from $+\infty$ to $-\infty$, furnishing a root. The remaining factor has degree one less than the number of nodes, since its leading coefficient is the positive sum of the residues. Thus these are all its roots and are strictly below the largest node $0$. The repeated-root factors also have negative roots because the augmented polynomial has only a simple zero at zero.

For $m\ge1$ the two steps have $0<1+u<m+3$ and $0<1<m+3$, because $\rho<3$. Thus all higher $P_m$ split with negative roots, so the inverse change proves the desired all-rank assertion. Conversely all ranks splitting implies rank two splits, already shown to force $u\le\rho$. Since a polynomial embeds injectively in the formal power series ring, the constructed numerators are precisely the possible polynomial representatives.

## Lean statements

JacobiProjective.sharp_nonnegative_source_series states the classification for the original series. JacobiProjective.sourceNumerator_series verifies the series normalization, and JacobiProjective.step_splits_negative proves the propagation criterion. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v1.17.0/results/jacobi-stirling-diagonal-root-threshold/JacobiSourceSeries.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.17.0/results/jacobi-stirling-diagonal-root-threshold/JacobiSourceSeries.lean)
