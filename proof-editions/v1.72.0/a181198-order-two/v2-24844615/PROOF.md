# The order-two recurrence and Pochhammer formula for four-row rectangle counts

## Source and exact scope

Christoph Koutschan conjectured an order-two recurrence for OEIS A181198. Kauers and Koutschan give the finite-sum formula as Conjecture 18. Let $a_n$ count fillings of a $4\times n$ rectangle by $1,\ldots,4n$, each entry used once, increasing to the right, down, down-right, and down-left. Write $(x)_j=\prod_{l=0}^{j-1}(x+l)$ and $\binom{x}{j}=\bigl(\prod_{l=0}^{j-1}(x-l)\bigr)/j!$. [OEIS A181198](https://oeis.org/A181198) · [Kauers and Koutschan, Section 6.4 (2023)](https://arxiv.org/html/2303.02793#S6.SS4).

**Theorem.** For every integer $n\ge1$,
$$
C_n a_{n+2}+B_n a_{n+1}+A_n a_n=0
$$
with
$$
\begin{aligned}
C_n&=3(n+1)(2n+3)(3n+4)(3n+5)(7n^2-1)(n+2)^3,\\
B_n&=-8(n+1)(2n+1)(4n+3)(4n+5)(364n^5+84n^4-1025n^3-534n^2+157n+54),\\
A_n&=-64(2n-1)^2(2n+1)(4n-1)(4n+1)(4n+3)(4n+5)(7n^2+14n+6).
\end{aligned}
$$
For every integer $n\ge2$,
$$
a_n=\frac{(-64)^n(n-1)(-1/2)_{2n}(1/2)_n}{4(3n)!}
\left[-1+3\sum_{k=2}^{n-1}
\frac{(-4)^k(7k^2-1)\binom{3k}{2k}\binom{k+1/2}{k}}
{(k-1)k(k+1)^2(2k-1)^2(2k+1)^3}\right].
$$

## Proof outline

The complete argument is in the checked Lean modules. It verifies the count from the literal rectangle fillings, the polynomial certificates for the finite sums, and the two final formulas.

### The count as a sum over a cut

Read a filling by increasing entries, recording the lengths of its four filled row prefixes. The four inequalities are precisely the predecessor conditions for adding a cell at each step. Conversely such a history assigns the labels in order and recovers a filling. Cut immediately before the last cell of row two is added, at width $n\ge2$. Row one is full, row two has length $n-1$, and the lower rows have lengths $c,d$ with $0\le d<c\le n-2$, or $c=d=0$. Rotating the remaining cells through $180^\circ$ and reversing their labels turns the remainder into an independent two-row filling of lengths $n-d,n-c$.

For a strict shape $\lambda$ the shifted count used on each side is
$$
F(\lambda)=\frac{(\sum_i\lambda_i)!}{\prod_i\lambda_i!}
\prod_{i<j}\frac{\lambda_i-\lambda_j}{\lambda_i+\lambda_j},
$$
with zero parts omitted. The checked shifted-count argument establishes these product evaluations on the shapes required by the cut. For $c>d$ the contribution is $F(n,n-1,c,d)F(n-d,n-c)$. For $c=d=0$ the two sides each give the Catalan number $\operatorname{Cat}_{n-1}$, using the forced last cell of the two-row remainder. This gives the Catalan square plus the indicated double sum.

### Comparing three widths

Put $n=m+2$, $S_m=(m+2)!(m+1)!(2m+3)(m!)^2$ and $U_m=S_m a_{m+2}$. After grouping the cut contributions by $s=c+d$, the rank weights are $w_m(s)=(2m+2+s)!(2m+3-s)!/s$. The moment with index $j$ is
$$
M_{m,s,j}=\sum_{c=0}^{s}\frac{\binom mc\binom m{s-c}}{m+c+1+j}.
$$
The rank summand is $w_m(s)((s+2m+2)M_{m,s,0}-(s+2m+4)M_{m,s,1})$ for $1\le s\le2m$. This follows by cancellation of the shifted-hook factorials and symmetrization in $c,d$, since the resulting numerator has a factor $(c-d)^2$ and the diagonal contributes zero.

Pascal’s identity and the binomial convolution identity give three moment identities. One relates ranks $s,s+1$ of $M_{m,\cdot,0}$, one eliminates $M_{m,s,1}$ in favor of $M_{m,s+1,0}$, and one transports $M_{m+1,s,0}$ to the preceding width. Applying them to a linear combination of $U_m,U_{m+1},U_{m+2}$ reduces the common interval $4\le s\le2m$ to a term with the base moment and a term with only binomials. The certificate gives the two coefficients of this combination, with the coefficient of $U_{m+2}$ one, and two rational functions whose weighted differences replace those two terms. Summing the differences leaves only endpoints.

Lean machine-checks the polynomial identities used here by clearing the stated denominators and comparing the resulting integer polynomial coefficients. It checks denominator positivity on $m\ge2$, $4\le s\le2m$ and the required endpoint domains. Shifted binomials are replaced by numerator-preserving ratio identities in the common interval, including the zero at $\binom{2m+2}{2m+3}$. Thus the proof includes the last rank without division by that vanishing binomial. The lower evaluation checks ranks $1,2,3$, all three Catalan squares and the lower endpoint differences; their contributions cancel. The upper evaluation checks the shifted terms above $2m$ and the upper endpoint differences; these give the explicit forcing term in the next recurrence.

### The recurrence and the closed form

The combined recurrence for $U_m,U_{m+1},U_{m+2}$ has the form
$$
U_{m+2}+x_1(m)U_{m+1}+x_0(m)U_m
=V_{m+1}+(x_1(m)-\lambda_{m+1})V_m
$$
where $V_m$ is the upper evaluation’s forcing term and $x_0(m)=(x_1(m)-\lambda_{m+1})\lambda_m$. The scale ratio gives $\lambda_m=q_{m+2}S_{m+1}/S_m$, with
$$
q_n=\frac{(4n-1)(4n)(4n+1)(4n+2)}{(n-1)(3n+1)(3n+2)(3n+3)} .
$$
Lean checks the initial equation $U_3+\lambda_2U_2=V_2$ using $a_4=169$ and $a_5=6392$, evaluated from the cut sum. Subtracting the previous first-order equation times $x_1(m)-\lambda_{m+1}$ proves $U_{m+1}+\lambda_mU_m=V_m$ by induction. After dividing by $S_{m+1}$ this is a first-order equation for $a_{m+3},a_{m+2}$. The ratio of successive forcing terms, checked by factorial expansion, gives the displayed homogeneous recurrence at widths at least four. Lean checks widths $1,2,3$ directly with the counts $1,1,8,169,6392$ and transfers the rational equality to the integers.

Finally the proposed closed expression satisfies the same recurrence for $n\ge2$: passing from $n$ to $n+1$ changes the finite sum by one summand and multiplies the prefactor by $-q_n$. The resulting first-order equation factors the second-order recurrence after the ratio of successive forcing terms is substituted. Lean checks the factorial and coefficient identities and the two initial closed values $1,8$ at widths two and three. Since $C_n\ne0$ for each positive $n$, the recurrence and these initial values identify the closed expression with the literal counts at all widths $n\ge2$.

## Lean statements

`OMA.S_oeis_a181198.claim` gives the two formulas for the literal rectangle count `OMA.S_oeis_a181198.a`. `A181198Reduction.source_eq_rank_convolution` links that count to the moment sum, `A181198Reduction.combined_step` gives the interior difference identity, and `A181198Reduction.Boundary.recurrence_all` establishes the recurrence at all specified widths. `OMA.solution` proves both formulas. [Audited source definitions](https://github.com/Toolbloxindex/solved-problems/blob/v1.72.0/results/a181198-order-two/FourRowSource.lean) · [Checked theorem](https://github.com/Toolbloxindex/solved-problems/blob/v1.72.0/results/a181198-order-two/Solution.lean) · [Supporting checked modules](https://github.com/Toolbloxindex/solved-problems/tree/v1.72.0/results/a181198-order-two/).
