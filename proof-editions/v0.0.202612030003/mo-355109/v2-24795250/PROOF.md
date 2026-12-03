# A counterexample to uniform variation bounds for zero-set indicators

## Source and exact scope

[The MathOverflow problem (2020)](https://mathoverflow.net/questions/355109) asks whether zero-set indicators must be uniformly bounded in $BV$ for a sequence uniformly bounded in $H^2$ and in the supremum norm, with nonnegative terms and weak-* convergence of the indicators. The statement takes smooth bounded domains in dimensions $1$ through $3$. A domain is nonempty, connected and open. The statement uses continuity on the closure, weak derivatives through order two with mixed partials counted once, and weak-* convergence tested against every $L^1$ function. Smoothness of the domain means a smooth local defining function with nonzero derivative at each boundary point.

For an indicator $\chi$ on a domain $\Omega$, the formal $BV$ norm is
$$
\|\chi\|_1+\sup_{\phi}\max\left(0,\int_\Omega \chi\,\operatorname{div}\phi\right),
$$
where $\phi$ ranges over compactly supported $C^1$ vector fields with support in $\Omega$ and pointwise norm at most one.

**Counterexample.** There exist a smooth bounded domain of dimension between $1$ and $3$ and nonnegative real functions $f_k$ continuous on its closure, uniformly bounded there and in $H^2(\Omega)$, such that $\chi_k=\mathbf 1_{\{f_k=0\}}$ converge weak-* in $L^\infty(\Omega)$, while there is no finite $C\ge0$ for which every $\chi_k$ belongs to $L^1(\Omega)$ and has $BV$ norm at most $C$. The domain can be taken to be $(0,1)$.

## Proof

Let $\Omega=(0,1)$, a nonempty connected bounded open set of measure one. Lean checked this measure and the dimension bounds $1\le1\le3$. The functions $-x$ near zero and $x-1$ near one are smooth local defining functions with nonzero derivatives. For $k\ge0$, put
$$
h=\frac{1}{3(k+1)^2},\qquad a_i=(3i+2)h\quad (0\le i<k).
$$
Choose smooth bumps of values in $[0,1]$, each equal to one within half its outer radius from its center, positive inside the outer radius and zero at and beyond that radius. For each $i$ let $b_i$ be such a bump with center $a_i+3h/4$ and outer radius $3h/4$. The sum $v_k=\sum_i b_i$ is smooth and nonnegative. It is positive exactly on the disjoint intervals $(a_i,a_i+3h/2)$. The first begins at $2h>0$, successive left endpoints are separated by $3h$, and the last right endpoint is $(3k+1/2)h<1/(k+1)$ when $k\ge1$. For $k=0$ the sum and union are empty.

For each $k$ choose nonnegative bounds $B_j$ for $|v_k^{(j)}|$ on the compact interval $[0,1]$, for $j=0,1,2$. Set $f_k=v_k/(1+B_0+B_1+B_2)$. Each of these three derivatives of $f_k$ is bounded by one, so each has $L^2$ norm at most one on $(0,1)$, and the $H^2$ norm is at most $\sqrt 3<2$. The classical derivatives give the required weak derivatives by integration by parts against smooth tests supported in the domain. The rescaling is positive and leaves the zero sets unchanged.

Each $\chi_k$ is measurable and bounded by one. At any fixed $x>0$ it is eventually one, since the intervals of positivity lie below $1/(k+1)$. For any $g\in L^1(\Omega)$, dominated convergence applied to $\chi_k g$ gives $\int\chi_k g\to\int g$. This is weak-* convergence to one.

For the variation test, let $\phi_i$ be a smooth bump centered at $a_i$ with outer radius $h$ and the same half-radius convention. The closed supports $[a_i-h,a_i+h]$ are pairwise disjoint and lie inside $\Omega$, by the spacing and endpoint bounds. Consequently $\phi=\sum_i\phi_i$ is smooth, supported in $\Omega$, and bounded by one in absolute value. On the left half $[a_i-h,a_i]$ of each support, $\chi_k=1$: the preceding positive interval ends at $a_i-3h/2$, and the present one begins after $a_i$. On the right half $(a_i,a_i+h]$, $\chi_k=0$ because this lies in the present interval of positivity. Since $\phi_i'$ vanishes outside its support, the fundamental theorem of calculus gives
$$
\int_\Omega\chi_k\,\phi_i'
=\int_{a_i-h}^{a_i}\phi_i'
=\phi_i(a_i)-\phi_i(a_i-h)=1.
$$
Summing yields $\int_\Omega\chi_k\,\phi'=k$, so the $BV$ norm is at least $k$. Each $\chi_k$ is in $L^1(\Omega)$ since the interval has finite measure. Taking an integer $k>C$ rules out any finite uniform bound.

## Lean statements

`OMA.S_mo_355109.main` states the uniform bound under the exact hypotheses above. `MO355109.normalize` constructs the positive rescaling, `MO355109.weak_star` proves weak-* convergence, and `MO355109.variation_lower` verifies the lower bound. `OMA.disproof` applies these to the one-dimensional instance. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-355109/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-355109/proof.lean)
