# A common adjoint action separates two unit vectors across a prescribed hyperplane

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/157178) (2014).

**Theorem.** Let $G$ be a connected compact nonabelian real Lie group whose proper closed normal subgroups are discrete. Give its finite-dimensional Lie algebra $\mathfrak g$ any positive-definite inner product $B$. For distinct $B$-unit vectors $u,v$ and a hyperplane $H=\ker B(w,\cdot)$ with $w\ne0$, there is $g\in G$ such that

$$
B(\mathrm{Ad}_g u,w) B(\mathrm{Ad}_g v,w)<0.
$$

## Proof

### The adjoint action spans the Lie algebra locally

Write $A(g)=\mathrm{Ad}_g$. Averaging an inner product over Haar probability measure gives an $A$-invariant inner product. The infinitesimal action $D_z$ is skew-adjoint for this averaged inner product, and $D_z y=-D_y z$. If a proper nonzero subspace $U$ is invariant, so is its orthogonal complement. For $z\in U^\perp$ and $y\in U$, $D_z y$ belongs to both subspaces and hence vanishes. A nonzero $z\in U^\perp$ therefore generates a nonconstant one-parameter subgroup in the closed normal kernel of the action on $U$. The kernel must be all of $G$. Interchanging $U$ and $U^\perp$ gives the same conclusion for the action on $U^\perp$. The full adjoint action would then be trivial. Its kernel is the center, since an element acting trivially commutes with every one-parameter subgroup and these generate the connected group. If the adjoint action were trivial, all of $G$ would be central, contradicting noncommutativity. Thus $A$ is irreducible.

For any nonzero vector, the span of its orbit on any nonempty open subset of $G$ is all of $\mathfrak g$. Indeed, among the orbit spans over nonempty open subsets of the given set, choose one of smallest dimension, say over $V$. For $h$ close to the identity, $V\cap hV$ is nonempty and open. Its orbit span lies in both the span over $V$ and its translate by $A(h)$, and minimality gives equality. These $h$ generate $G$, so the span is invariant and irreducibility makes it full.

### The sign condition forces proportionality

Put $\ell=B(w,\cdot)$, $a(g)=\ell(A(g)v)$ and $s(g)=\ell(A(g)(u+v))$. If strict separation fails then $a(g)(s(g)-a(g))\ge0$, so $|a(g)|\le |s(g)|$ everywhere.

For $k\in G$, average $A(hkh^{-1})+A(hk^{-1}h^{-1})$ over $h$. This operator commutes with $A$ and is self-adjoint for the averaged inner product. Its eigenspaces are invariant, so it is a scalar $r_k$ times the identity. Consequently the sum of the forward and backward conjugate shifts of both $a$ and $s$ averages to $r_k$ times the original function.

For one such shift $g'=hkh^{-1}g$, let $p(g)=a(g)^2/s(g)$, extended by zero at a zero of $s$. This is continuous since $|p(g)|\le |s(g)|$. With the same zero convention, the shifted expression satisfies

$$
\frac{(s(g)a(g')-a(g)s(g'))^2}{s(g)s(g')}
=p(g)s(g')+p(g')s(g)-2a(g)a(g').
$$

Sum the two shifts and integrate over $g$ and $h$. Changing variables by the inverse shift identifies the integrals of the first two terms. Each then contributes $r_k\int a^2$, which cancels the last term.

Now take $k$ along a one-parameter subgroup with parameter $t\to0$ and divide the two shift terms by $t^2$. At $s(g)\ne0$ the two limits coincide with the square of $s\,\partial a-a\,\partial s$ divided by $s^2$, where $\partial$ denotes the shifted tangent direction. At $s(g)=0$ both terms are zero. To justify passage under the integral, write $b=a(g')$ and $q=s(g')$. The inequalities $|a|\le |s|$ and $|b|\le |q|$ give

$$
|s b-a q|\le\min(|s|,|q|)(|b-a|+|q-s|).
$$

After squaring and dividing by $|s q|$, the right side is at most $(|b-a|+|q-s|)^2$. Smoothness and compactness make this $O(t^2)$ uniformly, so dominated convergence applies to the two scaled terms. The resulting limit integrand is nonnegative, so its zero integral forces the numerator to vanish wherever $s(g)\ne0$ by continuity there and the full support of Haar measure. It also vanishes when $s(g)=0$, since then $a(g)=0$. Taking $h$ to be the identity and varying the one-parameter direction gives $s\,da-a\,ds=0$.

Let $f=s-a=\ell(A(\cdot)u)$. The identity also gives $f\,da-a\,df=0$. Since $u$ is nonzero and the orbit spans, $f$ is nonzero somewhere. On a connected open neighborhood of that point, $a/f$ has zero differential and is constant, say $c$. Hence $\ell(A(g)(v-cu))=0$ there. The local spanning result and $\ell\ne0$ imply $v=cu$. The sign condition gives $c\ge0$, and the unit norms give $c=1$. This contradicts the distinctness of $u$ and $v$, proving strict separation.

## Lean statements

- `OMA.S_mo_157178.main` states separation for any positive-definite inner product and prescribed hyperplane under the given simplicity convention. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030009/results/mo-157178/statement.lean).
- `OMA.solution` proves strict separation. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030009/results/mo-157178/proof.lean).
