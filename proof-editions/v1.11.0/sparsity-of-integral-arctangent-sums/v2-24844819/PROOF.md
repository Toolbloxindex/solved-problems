# At most $O((\log N)^{3/4})$ integral arctangent-sum tangents through index $N$

## Source and exact scope

Amdeberhan, Medina and Moll posed the nonintegrality problem for $n\ge5$. [Arithmetical properties of a sequence arising from an arctangent sum](https://www.sciencedirect.com/science/article/pii/S0022314X07001424) (2008).

**Theorem.** Write $A_n+iB_n=\prod_{k=1}^n(1+ik)$. The number of indices $5\le n\le N$ with $A_n\mid B_n$ is $O((\log N)^{3/4})$ as $N\to\infty$. At such an index the real coordinate $A_n$ is nonzero and the division gives the integer tangent of $\sum_{k=1}^n\arctan k$.

## Proof outline

The complete argument is in the checked Lean files linked below.

### Large slope at any late exceptional index

At an index with $B_n=mA_n$, the Gaussian product is nonzero, so $A_n\ne0$, and its squared norm is $g^2(1+m^2)$ with $g=\gcd(A_n,B_n)=|A_n|$. The norm is at least $(n!)^2$ because $\prod_{k=1}^n(1+k^2)\ge\prod_{k=1}^n k^2$. The content divisibility makes $g$ a divisor of $(n-1)!\operatorname{lcm}(1,\ldots,2n)$. A second divisor from the norm, obtained by grouping factors in blocks, can be multiplied with $g$ while still dividing $n!\operatorname{lcm}(1,\ldots,2n)$. The factorial saving from this second divisor gives $gn^r<n!$ at all sufficiently large $n$ for every fixed $r$. Combining it with $n!\le g(1+|m|)$ gives $|m|\ge n^r$. Lean uses $r=6$ in the counting argument. [Arithmetic bridge](https://github.com/Toolbloxindex/solved-problems/blob/v1.11.0/results/sparsity-of-integral-arctangent-sums/IntegralCount.lean)

### Counting near poles

Use the complementary angle $\phi(n)=\sum_{k=1}^n\arctan(1/k)$. The original angle is $n\pi/2-\phi(n)$. A tangent of size at least $n^6$ puts $\phi(n)$ within $n^{-6}$ of a label $j\pi/2$ with integral $j$. For large $n$, at most one such index is assigned to any label, by the separation of consecutive values of $\phi$. Also $\phi(n)=\log n+O(1)$, so only $O(\log N)$ labels are relevant through $N$.

The inverse midpoint expansion approximates the odd integer $2n+1$ at such a label by
$$
2t-\frac{5}{12t}+\frac{13}{192t^3}+O(t^{-5}),
\qquad t=\exp(j\pi/2-C),
$$
with a fixed constant $C$ and a uniform remainder bound. The checked determinant argument rules out two translated four-corner configurations of labels with the same two positive increments in a dyadic block $J\le j<2J$, for $J$ sufficiently large. It substitutes the expansion into the two integer determinants formed from the corresponding $2n+1$ values. Quantitative bounds on the remainders make the two determinant estimates incompatible with integrality. The resulting finite counting lemma gives
$$
s_J^2\le 2J+4J\left\lfloor\sqrt{6J}\right\rfloor
$$
for the number $s_J$ of these indices in the block. Summing the resulting $O(J^{3/4})$ bounds over dyadic blocks up to the largest label gives $O((\log N)^{3/4})$. Lean expresses the aggregate as a fourth-power bound and then takes fourth roots and absorbs the finitely many indices before the threshold. [Counting large tangents](https://github.com/Toolbloxindex/solved-problems/blob/v1.11.0/results/sparsity-of-integral-arctangent-sums/TangentCount.lean)

## Lean statements

- `ArctanPole.integral_count_isBigO` bounds the count for the Gaussian divisibility predicate. [Lean file](https://github.com/Toolbloxindex/solved-problems/blob/v1.11.0/results/sparsity-of-integral-arctangent-sums/IntegralAsymptotic.lean).
