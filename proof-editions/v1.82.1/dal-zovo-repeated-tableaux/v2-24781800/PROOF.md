# The principal pole coefficient for repeated-cell tableaux on Dal Zovo's fixed strips

## Source and exact scope

[Dal Zovo (2026), §4](https://arxiv.org/html/2605.29520v1) asks for enumeration and asymptotic information for tableaux in which cells can occur more than once. Use the fixed strip of cells $(i,j-i)$ with $0\le i<r$ and $0\le j\le N$, ordered coordinatewise. A counted word of length $n$ visits every cell, and every occurrence of a smaller cell precedes every occurrence of a strictly larger cell. Write $a_n$ for this count and $G(z)=\sum_{n\ge0}a_nz^n$ for its ordinary generating series.

**Theorem.** For integers $r\ge1,N\ge0$ and $K=rN$, the series $(1-rz)^{K+1}G(z)$ has a rational representation regular at $z=1/r$, with value
$$
\frac{K!}{r^K}\prod_{i=0}^{r-1}\frac{i!}{(N+i)!}.
$$
In formal terms, there are rational polynomials $P,Q$ with $Q(1/r)\ne0$ such that the normalized series times $Q$ equals $P$ and their ratio at $1/r$ equals the displayed value. This value is nonzero, giving pole order $K+1$ for $G$.

## Proof

### Deleting the last occurrence

Use a finite set of cells $S$ and write $G_S$ for the ordinary series of onto legal words with this support. The last letter must be maximal in $S$. Removing it either leaves an onto word on $S$ or deletes one maximal cell from the support. Conversely appending a maximal cell to a legal onto word on either support is allowed and in each case produces the intended support. Thus, writing $c(S)$ for the number of maximal cells, for nonempty $S$,
$$
(1-c(S)z)G_S(z)=z\sum_{x\text{ maximal in }S}G_{S\setminus\{x\}}(z).
$$
The empty support has series $1$, so the recurrence makes the series rational. The rows are chains, so each support has at most $r$ maximal cells. The possible finite poles given by the recurrence are therefore at $1/c$ with $1\le c\le r$, making $1/r$ the closest pole to zero once its nonvanishing coefficient is proved. All identities hold formally by comparing coefficients.

At $z=1/r$, any support with fewer than $r$ cells gives a regular rational series by induction in the recurrence, since none of its denominator factors can be $1-rz$. For a support of size $r$ the coefficient obtained after multiplying by $1-rz$ is zero unless all its cells are maximal. In that case the support is an antichain, and inclusion-exclusion for onto words gives
$$
G_S(z)=\sum_{j=0}^r(-1)^{r-j}\binom rj\frac1{1-jz}.
$$
The coefficient is then one. Now induct on $k$ for supports of size $r+k$. After multiplying by $(1-rz)^{k+1}$ the recurrence gives a regular rational series at $1/r$. If $c(S)\ne r$, the extra factor $1-rz$ kills its value there, since the current denominator $1-c(S)z$ is nonzero. If $c(S)=r$, the value is $1/r$ times the sum of the normalized values for the deletions. The result is the number of maximal-cell deletion histories down to the antichain that preserve $r$ maxima at every stage, divided by $r^k$.

### Counting the histories

The coordinate map from $(i,j)$ to $(i,j-i)$ gives the same order used for the printed diagram. In any lower ideal with $r$ maximal cells there is exactly one maximal cell in each row, since each row is a chain. If the maximal cell of row $i$ has column index $f_i$, each row consists of $0\le j\le f_i$, and the profile is weakly decreasing in $i$. Indeed the coordinatewise order of two adjacent row endpoints would make the earlier one nonmaximal if $f_{i+1}\ge f_i+1$. Conversely a weakly decreasing profile has a lower ideal with one maximal cell per row, from the condition $j-i\le j'-i'$ for comparability when $i\le i'$. Deleting the row endpoint preserves the $r$ maxima exactly when $f_i>0$ and decreasing $f_i$ by one leaves a weakly decreasing profile. Removing a maximal cell keeps a lower ideal. Thus the qualifying histories are precisely the successive removals of single boxes from the profile $(N,\ldots,N)$ down to $(0,\ldots,0)$ without leaving the class of partitions.

Here is the determinant count used in Lean. For any profile $f$, put $k=\sum_i f_i$, let $b_i=f_{r-1-i}+i$ for $i=0,\ldots,r-1$, and define $D(b)=\det[1/(b_i-j)!]_{j,i=0}^{r-1}$, with a reciprocal factorial of a negative integer set to zero. The history count is $k!D(b)$. At the zero profile $b_i=i$, the matrix is triangular with diagonal one. For a one-box deletion, lower the corresponding $b_i$ by one. An invalid deletion either makes a negative first node and a zero column or makes two nodes equal and two columns equal. The sum of the determinants with one node lowered equals $kD(b)$. Indeed in each determinant term the lowered column multiplies the old entry in row $j$ by $b_i-j$, using $1/(h-1)!=h/h!$ with the zero convention. Summing those multipliers across the columns of a permutation term gives $\sum_i b_i-\sum_j j=k$. Hence $k!D(b)$ satisfies the history recurrence with the same initial value.

For the full rectangle, $b_i=N+i$. Multiply column $i$ by $(N+i)!$. Its entry in row $j$ becomes the monic falling factorial in $b_i$ of degree $j$, including the cases where it is zero. Changing from this basis to monomials is triangular with diagonal one. The determinant is therefore the Vandermonde product $\prod_{i<j}(b_j-b_i)=\prod_{j=0}^{r-1}j!$. Dividing the column factorials back gives $D(b)=\prod_{i=0}^{r-1} i!/(N+i)!$. Combining the count with the factor $r^{-K}$ from the pole recurrence gives the stated value, which is positive. The order is therefore exactly $K+1$.

## Lean statements

RepeatedTableaux.Strip.literal_rectangular_hook states the rational value for the literal printed strip. RepeatedTableaux.Strip.rectangular_hook_residue proves it in row-profile coordinates, and RepeatedTableaux.Strip.strip_dominant_pole verifies the exact pole order. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v1.82.1/results/dal-zovo-repeated-tableaux/PrintedHook.lean) · [Coefficient proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.82.1/results/dal-zovo-repeated-tableaux/StripHook.lean) · [Pole-order proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.82.1/results/dal-zovo-repeated-tableaux/StripDeletion.lean)
