# No doubling-closed Sidon set of integer frequencies has a uniformly closed complex span that is a bump basis at rational points on the unit circle

## Source and exact scope

In May 2021, user3293260 asked which sets of integer frequencies give a bump basis at rational points on the unit circle. The problem also asks for a Sidon example and, more specifically, for one invariant under doubling. [MathOverflow problem](https://mathoverflow.net/questions/393960)

For every doubling-closed Sidon set of integer frequencies, there is a rational point on the unit circle and a positive width threshold below which the uniformly closed complex span contains no bump centered there. The Lean declaration thus settles the source’s doubling-closed Sidon existence question. The proof uses only the Sidon inequality and the bump requirement at $1$, so the argument also rules out Sidon examples without the doubling condition. The general classification of frequency sets that give bump bases is outside the scope of this result. Statement from LeftToSolve's open-math-agents repository (commit 58c2f8300d91620caef2883f55992b6e53c947aa).

Write $S^1=\{z\in\mathbb C:|z|=1\}$ with the chordal distance $|z-p|$. For $E\subseteq\mathbb Z$, let $F_E$ be the closure, in the supremum norm on $C(S^1,\mathbb C)$, of the complex span of the characters $z\mapsto z^k$ for $k\in E$. Lean takes rational angles to mean points $p$ of finite multiplicative order, so $p^m=1$ for some positive integer $m$. A $\delta$-bump at $p$ is a continuous function $f$ with $\delta>0$, $f(p)=1$, $\|f\|_\infty\le 1+\delta$, and $|f(z)|<\delta$ whenever $|z-p|>\delta$. A bump basis contains such a bump for every center of finite order and every prescribed $\varepsilon>0$, with $\delta<\varepsilon$.

The Sidon condition here is the harmonic-analytic coefficient inequality. It requires a constant $C>0$ such that for every finite $S\subseteq E$ and every coefficient family $(a_k)_{k\in S}$ in $\mathbb C$,

$$
\sum_{k\in S}|a_k|\le C\left\|\sum_{k\in S}a_k z^k\right\|_\infty.
$$

The formal doubling condition is forward closure, $k\in E\Rightarrow 2k\in E$. The conclusion also applies if invariance is taken to require $2E=E$.

**Theorem.** There is no Sidon set $E\subseteq\mathbb Z$ closed under doubling for which the following holds. For every $p\in S^1$ of finite multiplicative order and every real $\varepsilon>0$, there exist a real $0<\delta<\varepsilon$ and an $f\in F_E$ with $f(p)=1$, $\|f\|_\infty\le 1+\delta$, and $|f(z)|<\delta$ for every $z\in S^1$ with $|z-p|>\delta$.

## Proof

Suppose such an $E$ exists, and let $C>0$ be a Sidon constant. We will use the bumps at $1$ to build polynomials whose coefficient mass exceeds the Sidon bound. For a finitely supported family $a=(a_k)_{k\in\mathbb Z}$ of complex coefficients, write $P_a(z)=\sum_k a_k z^k$ and $M(a)=\sum_k|a_k|$. Since $|z^k|=1$ on $S^1$ for every integer $k$,

$$
|P_a(z)|\le \|P_a\|_\infty\le M(a).
$$

Each $|a_k|$ is at most $M(a)$, and families with disjoint supports have additive masses because at each frequency at most one summand is nonzero. Taking $S$ to be the support of $a$ in the Sidon inequality gives $M(a)\le C\|P_a\|_\infty$ whenever $a$ is supported in $E$.

### Polynomial approximations to narrow bumps

Fix $t>0$. The point $1$ has order one, so the bump basis hypothesis with $\varepsilon=t/2$ gives a function $f\in F_E$ that is a $\delta$-bump at $1$ for some $0<\delta<t/2$. By the definition of closure in the supremum norm, there is a polynomial $P_a$ supported in $E$ with $\|P_a-f\|_\infty<t/2$. Pointwise errors are bounded by this same norm. The triangle inequality and the bump bounds therefore give

$$
\|P_a\|_\infty\le 1+t,\qquad |P_a(1)-1|\le t,\qquad
|P_a(z)|\le t\quad\text{if }|z-1|>t.
$$

For the last bound, $|z-1|>t$ implies $|z-1|>\delta$, so the bound follows from $|f(z)|<\delta$ and the approximation error. For each integer $j\ge 0$, choose such a family $a_j$ with $t_j=1/(j+1)$. Then $0<t_j\le 1$ and $t_j\to 0$.

### A polynomial avoiding any prescribed finite set of frequencies

Fix a finite set $S\subseteq\mathbb Z$ and positive reals $r$ and $\eta$. We will find a coefficient family $b$ supported in $E\setminus S$ with

$$
M(b)\ge \tfrac12,\qquad \|P_b\|_\infty\le 5,\qquad
|P_b(1)|\le\eta,\qquad |P_b(z)|\le\eta\quad\text{if }|z-1|\ge r.
$$

The vectors of coefficients $x_j=(a_{j,k})_{k\in S}$ lie in the closed ball of radius $2C$ about zero in $\mathbb C^S$ with the supremum norm. Indeed, each coordinate is bounded by $M(a_j)\le C\|P_{a_j}\|_\infty\le 2C$. This closed ball is compact because $S$ is finite and closed bounded balls in a finite-dimensional complex normed space are compact. For $S=\varnothing$ the vector space consists of a single point. Compactness in a metric space yields a convergent subsequence of the coefficient vectors, and the corresponding widths still tend to zero because the subsequence indices are strictly increasing.

Put $q=\min(\eta/4,1/16)$ and $\kappa=q/(|S|+1)$. Choose a family $u$ from the subsequence far enough along that its width is less than $\min(q,r)$ and its coefficient vector on $S$ is within $\kappa/2$ of the limit. By continuity of $P_u$ at $1$, there is a $d>0$ such that $|P_u(z)-P_u(1)|<1/8$ for $|z-1|<d$. We can choose such a point $z\ne 1$. Indeed, continuity of $\theta\mapsto e^{i\theta}$ at zero gives a $d'>0$ such that $|e^{i\theta}-1|<d$ for $|\theta|<d'$. Taking $\theta=\min(d',\pi)/2$ gives $0<\theta<\pi$, so $\sin\theta>0$ and $e^{i\theta}\ne 1$.

Choose a family $v$ at or after $u$ in the subsequence whose width is less than $\min(q,r,|z-1|)$ and whose coefficient vector on $S$ is also within $\kappa/2$ of the limit. Both choices are possible by the two convergences and the positivity of the thresholds. Split $u-v$ into its restriction $c$ to $S$ and its restriction $b$ to the complement of $S$, extending each by zero. The two coefficient vectors on $S$ differ by at most $\kappa$ in supremum norm, so

$$
M(c)\le |S|\kappa\le q,\qquad \|P_c\|_\infty\le q.
$$

The family $b$ is supported in $E\setminus S$, and linearity gives $P_b=P_u-P_v-P_c$.

At the chosen point $z$, the width bound for $v$ implies $|P_v(z)|\le q$. Since $|P_u(1)-1|\le q$, we have

$$
|P_b(z)-1|
\le |P_u(z)-P_u(1)|+|P_u(1)-1|+|P_v(z)|+|P_c(z)|
\le \tfrac18+3q\le \tfrac5{16}.
$$

Thus $M(b)\ge |P_b(z)|\ge 11/16\ge 1/2$ by the reverse triangle inequality. The global norm is at most $2(1+q)+q=2+3q\le 5$. At $1$, the two approximate peak values cancel, giving

$$
|P_b(1)|\le |P_u(1)-1|+|P_v(1)-1|+|P_c(1)|\le 3q\le\eta.
$$

At any $y$ with $|y-1|\ge r$, both widths are strictly less than $|y-1|$, so each of $|P_u(y)|$ and $|P_v(y)|$ is at most $q$. The same bound $3q\le\eta$ applies to $|P_b(y)|$. This proves all four estimates.

### Adding polynomials with disjoint supports

Fix $\eta>0$. For every integer $n\ge 0$ we construct a family $a$ supported in $E$ such that

$$
M(a)\ge n/2,\qquad \|P_a\|_\infty\le 5+n\eta,\qquad
|P_a(1)|\le n\eta.
$$

The zero family works at $n=0$. Given a family for $n$, continuity at $1$ gives $r>0$ such that $|P_a(z)-P_a(1)|<\eta$ whenever $|z-1|<r$. Apply the preceding construction with $S$ the support of $a$, using this $r$ and the fixed $\eta$. The supports of $a$ and $b$ are disjoint, so $M(a+b)=M(a)+M(b)\ge(n+1)/2$. At $1$ the triangle inequality gives $|P_{a+b}(1)|\le (n+1)\eta$.

If $|z-1|<r$, then $|P_a(z)|\le n\eta+\eta$ by continuity and the bound at $1$, and $|P_b(z)|\le 5$. If $|z-1|\ge r$, then $|P_a(z)|\le 5+n\eta$ and $|P_b(z)|\le\eta$. In both regions $|P_{a+b}(z)|\le 5+(n+1)\eta$, so taking the supremum proves the inductive norm bound.

Finally, choose $\eta=1/(4C)>0$. The Archimedean property gives a natural number $n>20C$. The family just constructed for $n$ satisfies

$$
\frac n2\le M(a)\le C\|P_a\|_\infty
\le C(5+n\eta)=5C+\frac n4 .
$$

This gives $n\le 20C$, a contradiction.

## Lean statements

- `OMA.S_mo_393960.character` and `OMA.S_mo_393960.spectralSpan` define the integer characters and their uniform closed span for a set of frequencies.
- `OMA.S_mo_393960.IsBump`, `OMA.S_mo_393960.IsBumpBasis`, and `OMA.S_mo_393960.IsSidon` give the chordal bump condition, the arbitrarily small bump requirement at centers of finite order, and the Sidon coefficient inequality.
- `OMA.S_mo_393960.main` is the upstream assertion that a Sidon set closed under doubling with this bump basis property exists. `OMA.disproof` proves the negation of that assertion.
- In the namespace `OMA.Mo393960`, `poly` and `mass` define the polynomial and coefficient mass. `eval_bound`, `norm_poly_le_mass`, `norm_coeff_le_mass`, and `mass_add_of_disjoint` give the evaluation bound, the norm and coefficient bounds by mass, and mass additivity for disjoint supports.
- In the same namespace, `approx_poly` extracts a finite polynomial from uniform closure, `thin_poly` and `thin_poly_sequence` supply the polynomials of shrinking widths, and `one_not_isolated` supplies points arbitrarily close to $1$ that differ from $1$. `unused_poly` gives the polynomial avoiding a prescribed finite set of frequencies, and `many_poly` proves the inductive estimates.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
