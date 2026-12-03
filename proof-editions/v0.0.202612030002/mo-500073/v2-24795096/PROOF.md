# A counterexample to Monge–Ampère comparison with infinite boundary limits

## Source and exact scope

[Annemarie Kästner's MathOverflow problem (2025)](https://mathoverflow.net/questions/500073) asks whether convex functions on a bounded open domain satisfy $u\le v$ if their lower boundary envelopes satisfy $u_*\le v_*$ and their Monge–Ampère measures satisfy $\mu_u\ge\mu_v$. The formal statement takes a positive-dimensional Euclidean space and allows extended-real lower limits. It compares Alexandrov masses on every Borel subset of the domain. The separate comparison problem with a finite-total-mass hypothesis is outside this result.

For a real-valued function $w$ on $\mathbb R^n$ and an open domain $\Omega$, use the conventions
$$
w_*(x)=\liminf_{\Omega\ni y\to x}w(y),\qquad
\mu_w(S)=\operatorname{vol}\{p\in\mathbb R^n:\exists x\in S\cap\Omega,\ 
 w(x)+\langle p,y-x\rangle\le w(y)\text{ for every }y\in\Omega\}.
$$
The boundary is the topological boundary of $\Omega$.

**Counterexample.** There exist an integer $n>0$, a bounded open convex set $\Omega\subseteq\mathbb R^n$ and functions $u,v:\mathbb R^n\to\mathbb R$ convex on $\Omega$ such that
$$
u_*(x)\le v_*(x)\quad(x\in\partial\Omega),\qquad
\mu_v(S)\le \mu_u(S)\quad(S\subseteq\Omega\text{ Borel}),
$$
but $u(x)>v(x)$ for some $x\in\Omega$.

## Proof

Take $n=1$, $\Omega=(-1,1)$, $v(x)=(1-|x|)^{-1}$ and $u(x)=v(x)+1$. Regard these as functions on the whole line by using the convention that the reciprocal of zero is zero. The interval $\Omega$ is bounded, open and convex. Only the values on $\Omega$ enter the hypotheses.

The reciprocal function is convex on $(0,\infty)$. Indeed, if $s,t>0$ and $a,b\ge0$ with $a+b=1$, then clearing the positive denominators in
$$
\frac1{as+bt}\le \frac a s+\frac b t
$$
reduces the inequality to
$$
st\le (as+bt)(at+bs)= (a+b)^2st+ab(s-t)^2.
$$
Now $d(x)=1-|x|$ is positive and concave on $\Omega$, by convexity of the absolute value. Thus $d(ax+by)\ge ad(x)+bd(y)>0$ for $x,y\in\Omega$. Taking reciprocals reverses the inequality, and convexity of the reciprocal gives $v(ax+by)\le av(x)+bv(y)$. Adding a constant preserves this inequality, so $u$ is convex as well.

At either boundary point $x$, one has $|x|=1$. For any real $r$, put $m=\max\{r,1\}$. By continuity of the absolute value, every $y\in\Omega$ sufficiently close to $x$ satisfies $|y|>1-1/m$. Thus $0<1-|y|<1/m$, so $v(y)\ge r$. This holds for every $r$, giving $v_*(x)=+\infty$ and hence $u_*(x)\le v_*(x)$.

For any $S\subseteq\Omega$, the set of slopes in the mass formula for $u$ equals that for $v$. At each $x\in S$, the supporting inequality for $u$ becomes precisely the inequality for $v$ after cancelling one from both sides. Therefore $\mu_v(S)=\mu_u(S)$, in particular on all Borel subsets of $\Omega$. Finally $0\in\Omega$ and $u(0)=v(0)+1>v(0)$.

## Lean statements

`OMA.S_mo_500073.main` states the universal comparison implication with the conventions above. `OMA.disproof` negates it by instantiating the ambient space with the real Euclidean space on one coordinate and applying the implication at zero. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-500073/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-500073/proof.lean)
