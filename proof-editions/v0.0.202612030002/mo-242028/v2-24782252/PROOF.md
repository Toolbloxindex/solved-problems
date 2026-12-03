# A counterexample to strong subsequential convergence of weakly convergent divergence-free fields

## Source and exact scope

[The MathOverflow problem raised in connection with Chapter 7 of Constantin and Foias (2016)](https://mathoverflow.net/questions/242028) asks whether weak convergence in the divergence-free $H^1_0$ closure implies strong convergence of a subsequence in the $L^2$ closure. In the formal proposition, $\Omega\subseteq\mathbb R^n$ is open, and the boundary condition requires each boundary point to admit mutually inverse local $C^k$ charts flattening the boundary to a hyperplane, for some natural $k\ge2$. The set may be unbounded.

Write $H$ for the $L^2$ closure of the span of smooth compactly supported vector fields with support contained in $\Omega$ and derivative of trace zero. Write $V$ for the closure in $H\times L^2(\Omega;\mathcal L(\mathbb R^n,\mathbb R^n))$ of the span of their graphs $(f,Df)$. The derivative factor uses the operator norm, and both factors use Lebesgue measure restricted to $\Omega$. Denote the field projection by $\pi:V\to H$. Weak convergence is tested by every continuous real linear functional on $V$.

**Counterexample.** With $n=2$, $\Omega=\mathbb R^2$ and $k=2$, there is a sequence $(u_m)_{m\ge0}$ in $V$ which converges weakly to $0$, but for which $\pi u_{s(m)}$ fails to converge in $L^2$ to $0$ for every strictly increasing $s:\mathbb N\to\mathbb N$. Here the boundary condition holds because the boundary is empty.

## Proof

Let $J(x_1,x_2)=(-x_2,x_1)$ and choose a smooth real bump $\beta$ equal to one on $[-1,1]$ and zero outside $(-2,2)$. Put $f(x)=\beta(\|x\|^2)Jx$. It is smooth, is supported in the closed ball of radius two, and equals $(0,1)$ at $e_1=(1,0)$. Lean checked $0<1<2$ for the bump radii and the unit-coordinate calculation at $e_1$. At $x$ its derivative applied to $h$ is
$$
Df(x)h=\beta(\|x\|^2)Jh+2\beta'(\|x\|^2)\langle x,h\rangle Jx.
$$
The first term has trace zero because $J$ does. The second has trace zero because the trace of $h\mapsto\langle x,h\rangle Jx$ is $\langle x,Jx\rangle=0$. Thus $f$ is a divergence-free test field.

Let $f_m(x)=f(x-5me_1)$ and $u_m=(f_m,Df_m)$ viewed in $V$. Translation preserves the test-field properties. The supports of the fields and their derivatives lie in the closed balls of radius two about their respective centers, since derivatives vanish where the functions vanish locally. The balls are pairwise disjoint because different centers are at least five apart. Translation preserves Lebesgue measure, so $A=\|f_m\|_2$ and $B=\|Df_m\|_2$ are independent of $m$. Both are finite by compact support. Also $A>0$ because continuity makes $f$ nonzero on a neighborhood of $e_1$.

For each finite set $S\subseteq\mathbb N$, the squared $L^2$ norm of the sum of the fields is $|S|A^2$. The analogous squared derivative norm is $|S|B^2$. These identities follow pointwise under the integral because at most one summand is nonzero. In the product norm this gives
$$
\left\|\sum_{m\in S}u_m\right\|_V^2\le |S|(A^2+B^2).
$$
If a continuous real linear functional $\ell$ had $\ell(u_m)\ge\varepsilon$ for infinitely many $m$ and some $\varepsilon>0$, summing over $N$ such indices would give
$$
N\varepsilon\le \ell\left(\sum_{m\in S}u_m\right)
\le \|\ell\|\sqrt{N(A^2+B^2)}.
$$
This fails for sufficiently large $N$. Applying the same argument to $-\ell$ shows $\ell(u_m)\to0$. Thus the sequence converges weakly to zero in $V$. Its field projections have constant norm $A>0$, so no subsequence tends to zero strongly in $H$.

## Lean statements

`OMA.S_mo_242028.main` states the proposed implication for weak convergence. `mo242028Field_trace` proves that the initial field is divergence-free, `mo242028Seq_bound` gives the finite-sum bound, and `mo242028Weak` turns that bound into weak convergence. `OMA.disproof` negates the implication with the sequence above. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-242028/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-242028/proof.lean)
