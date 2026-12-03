# A counterexample to rational approximation on an open Stein set

## Source and exact scope

[Mauro Porta's MathOverflow problem (2014)](https://mathoverflow.net/questions/176074) asks whether ambient rational functions holomorphic on an open Stein subset of $\mathbb C^n$ are dense in its holomorphic functions for uniform convergence on compact sets. The audited version defines the Stein condition for open subsets by requiring the holomorphic hull of every compact subset to be compact. A rational restriction is a holomorphic function that agrees with $P/Q$ wherever $Q$ is nonzero, for multivariate polynomials $P,Q$ with $Q\ne0$. The example is disconnected.

**Counterexample.** There exist an open holomorphically convex $U\subset\mathbb C^2$, a holomorphic function $f$ on $U$, and a compact $K\subseteq U$ such that no holomorphic rational restriction $g$ on $U$ satisfies $|g-f|<1/2$ at every point of $K$.

## Proof

Use coordinates $(z,w)$ and set
$$
U=\{(z,w):\operatorname{Re}w>0\}
 \cup\{(z,w):\operatorname{Re}w<0,\ z\ne0\}.
$$
The two pieces are open. Let $f$ be zero on the first piece and $1/z$ on the second, so it is holomorphic on $U$. To verify holomorphic convexity, let $H$ be the holomorphic hull in $U$ of any compact subset. The hull of the empty set is empty, since the defining inequalities would require the zero function to have norm at most $-1$. Every holomorphic function on $U$ is bounded on $H$ by a bound for it on the compact subset. In particular the coordinate functions bound $H$ inside a compact product of disks. No point with $\operatorname{Re}w=0$ can belong to its closure: for any such candidate $(z_0,w_0)$ the function $1/(w-w_0)$ is holomorphic on $U$ and is unbounded on any sequence approaching that point. No point with $\operatorname{Re}w<0$ and $z=0$ can belong to its closure either, by the bound on $f$. Thus the closure stays in $U$, where the inequalities defining $H$ are closed by continuity. The hull is a closed subset of the compact product and is compact.

Suppose $g$ is a holomorphic restriction of $P/Q$. View $P,Q$ as polynomials in $z$ with coefficients in $\mathbb C[w]$, and let $q(w)$ be the nonzero leading coefficient of $Q$. For each $w$ in the right half-plane with $q(w)\ne0$, write $P_w,Q_w$ for the specialized polynomials. Since $g(\cdot,w)$ is continuous on the whole plane, the equality $g(\cdot,w)Q_w=P_w$ holds everywhere by continuity away from the finite root set of $Q_w$. This implies $Q_w\mid P_w$. To see this, if $Q_w$ has positive degree, any root is also a root of $P_w$. Cancel the linear factor at all other points, extend the equality to that root by continuity, and repeat until the denominator is a nonzero constant.

The divisibility extends to every $w$ with $q(w)\ne0$, by induction on the $z$-degree of $P$. The zero polynomial requires no step. If $\deg_z P<\deg_z Q$, then $P_w=0$ on the infinitely many good right-half-plane slices, where $Q_w$ has full degree. Each coefficient of $P$ therefore has infinitely many zeros and vanishes identically. Otherwise, write $p(w)$ for the leading coefficient of $P$ and replace $P$ by
$$
q(w)P-p(w)z^{\deg_z P-\deg_z Q}\,Q.
$$
This has smaller $z$-degree or is zero, and retains divisibility on all good right-half-plane slices. By induction the remainder is divisible on every good slice. Adding back the multiple of $Q$ and dividing by the nonzero $q(w)$ proves the claim.

Take $K=\{|z|=1\}\times\{|w+1|\le1/2\}$, a compact subset of the left piece. Choose $w$ in the interior disk with $q(w)\ne0$. The slice $g(\cdot,w)$ then agrees with a polynomial $r$ on the punctured plane, since $P_w=Q_wr$ and the equality extends across any nonzero roots of $Q_w$ by continuity. If $|g-f|<1/2$ on $K$, the polynomial $zr(z)-1$ has norm at most $1/2$ on the unit circle. The maximum modulus principle gives the same bound at zero, where its norm equals one. Lean checks the resulting numerical contradiction $1\le 1/2$.

## Lean statements

`OMA.S_mo_176074.main` states the density assertion. `MO176074.convex_domain` proves holomorphic convexity, `MO176074.transfer_divisibility` extends the slice divisibility, and `MO176074.no_rational_approx` gives the compact-set obstruction used by `OMA.disproof`. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-176074/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-176074/proof.lean)
