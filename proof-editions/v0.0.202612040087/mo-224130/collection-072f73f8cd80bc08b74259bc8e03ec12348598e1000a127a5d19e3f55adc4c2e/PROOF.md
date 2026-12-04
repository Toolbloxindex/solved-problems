# Every atomless Borel probability measure on the real line is isomorphic mod zero to Lebesgue measure on the unit interval

## Source and exact scope

In the 2015 MathOverflow problem, yada asks why the normal form in Bogachev's *Measure Theory*, vol. 2, Theorem 9.4.7, has the form $c\lambda+\sum_{n\ge 1}\alpha_n\delta_{1/n}$ even when the original measure has a singular continuous part. Here $\lambda$ is Lebesgue measure on $[0,1]$, $\delta_t$ is unit point mass at $t$, and $\alpha_n$ are the masses of the atoms. [MathOverflow problem](https://mathoverflow.net/questions/224130)

The 2015 answer states that every atomless Lebesgue–Rokhlin probability space is isomorphic mod zero to the unit interval with Lebesgue measure. A comment gives the Cantor measure as an example and identifies the Cantor staircase as the isomorphism mod zero. [Answer](https://mathoverflow.net/a/224136) · [Comment](https://mathoverflow.net/questions/224130#comment553007_224130)

For a Borel probability measure on the real line with zero mass at each point, the theorem gives a measurable change of coordinates to the uniform probability measure on $[0,1]$. Each map carries its source measure to its target, and the maps undo one another on sets of full measure. This answers the problem in the atomless real Borel case, including atomless Borel probabilities on $[0,1]$ viewed on $\mathbb R$. Singularity is defined relative to Lebesgue measure in the original coordinates. Under the isomorphism, the entire atomless probability measure becomes Lebesgue measure on $[0,1]$, so the normal form in this case has $c=1$ and an empty atomic sum.

Lean represents both measures on $\mathbb R$ with its Borel sigma-algebra. For a Borel map $f$, the pushforward $f_*\mu$ assigns each Borel set $D$ the mass $\mu(f^{-1}(D))$. To see that the inverse identities give a full-measure Borel bijection, let $A=\{x:g(f(x))=x\}$ and $B=\{u:f(g(u))=u\}$. These are Borel sets of full measure for $\mu$ and $\nu$ respectively, and the identities give $f(A)\subseteq B$ and $g(B)\subseteq A$. The resulting restrictions of $f$ and $g$ are inverse and measure-preserving. Intersecting $B$ with $[0,1]$ and $A$ with $f^{-1}([0,1])$ gives a target set inside the unit interval.

The Lean statement comes from the upstream repository at commit `f1ed72bf6de0ad647955bde740bfd5f03774a60e` (statement submitted by @FarzanAhmedHossain).

**Theorem.** For every Borel probability measure $\mu$ on $\mathbb R$ satisfying $\mu(\{x\})=0$ for every $x\in\mathbb R$, let $\nu$ be Lebesgue measure on $\mathbb R$ restricted to $[0,1]$. There exist Borel maps $f,g:\mathbb R\to\mathbb R$ such that $f_*\mu=\nu$, $g_*\nu=\mu$, $g(f(x))=x$ for $\mu$-almost every $x$, and $f(g(u))=u$ for $\nu$-almost every $u$.

## Proof

### Continuity of the cumulative distribution function

Fix $\mu$ as in the theorem. Let $F(x)$ be the real value of $\mu((-\infty,x])$. This is Mathlib's cumulative distribution function of $\mu$. It is nondecreasing and right-continuous, takes values in $[0,1]$, and tends to $0$ at $-\infty$ and to $1$ at $+\infty$.

To show continuity, the checked proof uses the fact that the Stieltjes measure of $F$ is $\mu$. At each point $x$, the singleton mass of this Stieltjes measure is $\operatorname{ofReal}(F(x)-F(x-))$, where $\operatorname{ofReal}$ converts a nonnegative real to a measure value and sends negative reals to zero. Monotonicity gives $F(x-)\le F(x)$, and the null-singleton hypothesis forces $F(x)-F(x-)\le 0$. Thus $F(x-)=F(x)$. Right continuity gives $F(x+)=F(x)$ as well. A monotone function is continuous at a point when its left and right limits agree there, so $F$ is continuous and hence Borel.

### Constructing a measurable quantile

For $0<u<1$ define

$$
Q(u)=\inf\{x\in\mathbb R:u\le F(x)\},
$$

and set $Q(u)=0$ for $u\notin(0,1)$. Fix $u\in(0,1)$. The limits of $F$ at the two ends of the real line give points $a,b$ with $F(a)<u<F(b)$. Monotonicity forces $a<b$. The set $S_u=\{x:u\le F(x)\}$ contains $b$, is bounded below by $a$, and is closed by continuity of $F$. Its infimum therefore belongs to $S_u$, so $F(Q(u))\ge u$.

The intermediate value theorem on $[a,b]$ gives a point $y$ with $F(y)=u$. Since $y\in S_u$, we have $Q(u)\le y$ and $F(Q(u))\le F(y)=u$. Consequently

$$
F(Q(u))=u,
\qquad
Q(u)\le x\ \Longleftrightarrow\ u\le F(x)\quad(x\in\mathbb R).
$$

For the equivalence, the forward implication follows by monotonicity and the reverse follows because $u\le F(x)$ puts $x$ in $S_u$.

For each real $x$, the preimage $Q^{-1}(({-\infty},x])$ consists of $(0,1)\cap({-\infty},F(x)]$ together with the complement of $(0,1)$ if $x\ge 0$. If $x<0$, the latter contribution is empty. These sets are Borel. Since closed lower half-lines generate the Borel sigma-algebra on $\mathbb R$, $Q$ is Borel.

### Transport and almost-everywhere inverses

Lebesgue measure gives both endpoints mass zero, so its restriction $\nu$ to $[0,1]$ gives full measure to $(0,1)$. For each real $x$, the quantile equivalence gives

$$
(Q_*\nu)(({-\infty},x])
=\nu(({-\infty},F(x)])
=\operatorname{vol}([0,F(x)])
=F(x)
=\mu(({-\infty},x]).
$$

Here $\operatorname{vol}$ denotes Lebesgue measure on $\mathbb R$. Since $0\le F(x)\le 1$, intersecting the half-line with $[0,1]$ gives $[0,F(x)]$, whose length is $F(x)$. The measure $Q_*\nu$ is finite because its total mass is the length of $[0,1]$, which is $1$. The measure $\mu$ is finite by hypothesis. Agreement on closed lower half-lines gives agreement on total mass by continuity from below. These half-lines are closed under finite intersections and generate the Borel sigma-algebra, so uniqueness of finite measures gives $Q_*\nu=\mu$.

We have $F(Q(u))=u$ for $\nu$-almost every $u$ by the construction on $(0,1)$. By composition of pushforwards, $F_*\mu=(F\circ Q)_*\nu=\nu$, since Borel maps agreeing almost everywhere have the same pushforward. Applying $Q$ to the same almost-everywhere identity gives $Q(F(Q(u)))=Q(u)$ for $\nu$-almost every $u$. The set of $x$ with $Q(F(x))=x$ is Borel because both sides are Borel functions. Its preimage under $Q$ has full $\nu$-measure by the last identity, so the set itself has full $\mu$-measure by $Q_*\nu=\mu$. Taking $f=F$ and $g=Q$ gives all four required identities.

## Lean statements

- `OMA.S_mo_224130.IsoModZero` defines isomorphism mod zero by two Borel maps on $\mathbb R$, two pushforward identities, and two almost-everywhere inverse identities.
- `OMA.S_mo_224130.main` states the isomorphism for every Borel probability measure on $\mathbb R$ with null singletons.
- `OMA.S_mo_224130.continuous_cdf_of_null_singletons` proves that the cumulative distribution function of such a measure is continuous.
- `OMA.S_mo_224130.iso_of_continuous_cumulative` constructs the isomorphism for a Borel probability measure on $\mathbb R$ given a continuous nondecreasing function with limits $0$ and $1$, bounded above by $1$, whose values, converted to nonnegative extended reals, give the masses of closed lower half-lines.
- `OMA.solution` proves the type of `OMA.S_mo_224130.main` by applying that construction to the cumulative distribution function.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
