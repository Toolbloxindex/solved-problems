# The coefficient bound $(m+1)AB$ for products of integer polynomials

## Source and exact scope

The source problem asks for the bit complexity of multiplying two integer polynomials with degrees $d_1,d_2$ and coefficient bit sizes $b_1,b_2$. It also asks how many additions and multiplications are needed on words of $O(b_1+b_2+\log(d_1+d_2))$ bits. The supplied wording comes from the LeftToSolve API, and the catalogue credits Turbo for the [MathOverflow problem](https://mathoverflow.net/questions/230335).

The Lean statement comes from the OMA repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement submitted by @Genbox). Given two integer polynomials with a uniform nonnegative integer bound on each polynomial’s coefficient magnitudes, multiply the two bounds and scale by one more than the coefficient index to bound the magnitude of that coefficient in the product. The bound applies at every nonnegative index. This supporting result addresses the size of the output coefficients, one part of the source problem’s word-size analysis.

Write $P_k$ for the coefficient of $X^k$ in $P$, with absent coefficients taken as zero, and use the same convention for $Q$ and $PQ$. Write $|\cdot|$ for the absolute value on the integers. In the bound, the natural number $m+1$ is viewed as an integer.

**Theorem.** For all $P,Q\in\mathbb Z[X]$, all integers $A,B\ge 0$, and every $m\in\mathbb N$, if $|P_k|\le A$ and $|Q_k|\le B$ for every $k\in\mathbb N$, then

$$
|(PQ)_m|\le (m+1)AB.
$$

## Proof

Let $D_m=\{(i,j)\in\mathbb N^2:i+j=m\}$. By the coefficient formula for polynomial multiplication, $(PQ)_m=\sum_{(i,j)\in D_m}P_iQ_j$, since the terms with exponent $m$ arise from pairs of exponents whose sum is $m$. Applying the triangle inequality to this finite sum gives

$$
|(PQ)_m|\le \sum_{(i,j)\in D_m}|P_iQ_j|.
$$

For each $(i,j)\in D_m$, multiplicativity of absolute value gives $|P_iQ_j|=|P_i||Q_j|$. Since $|Q_j|\ge 0$ and $|P_i|\le A$, this is at most $A|Q_j|$. Since $A\ge 0$ and $|Q_j|\le B$, it is at most $AB$. Summing these termwise inequalities bounds the sum by $\sum_{(i,j)\in D_m}AB$.

There are exactly $m+1$ pairs in $D_m$. The map $i\mapsto(i,m-i)$ from $\{0,\ldots,m\}$ to $D_m$ has inverse given by taking the first coordinate, since $i+j=m$ forces $i\le m$ and $j=m-i$. Thus the constant sum equals $(m+1)(AB)=(m+1)AB$, as required.

## Lean statements

- `OMA.S_mo_230335.main` states the coefficient bound for integer polynomials under the two nonnegativity hypotheses and the two uniform coefficient bounds. [Lean statement](statement.lean)
- `OMA.solution` proves that statement using `Polynomial.coeff_mul` for the coefficient formula, `Finset.abs_sum_le_sum_abs` for the triangle inequality, and `Finset.sum_le_sum` for the termwise comparison. The proof evaluates the constant sum using `Finset.Nat.card_antidiagonal`, which gives its number of terms as $m+1$. [Lean proof](proof.lean)
