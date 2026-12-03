# Strict positivity for nonzero nonnegative entire solutions of the critical nonlinear polyharmonic equation

## Source and exact scope

The [2023 MathOverflow problem](https://mathoverflow.net/questions/447342) asks whether a nonnegative, nonzero solution of the stated nonlinear polyharmonic equation on the whole Euclidean space must be strictly positive. In the checked statement the Laplacian is the standard Euclidean Laplacian and the equation is pointwise for a function with $2m$ continuous derivatives.

**Theorem.** Let $n,m$ be integers with $m\ge1$ and $n>2m$. If $u\in C^{2m}(\mathbb R^n)$ is nonnegative, not identically zero, and
$$
(-\Delta)^m u=|u|^{4m/(n-2m)}u
$$
everywhere, then $u(x)>0$ for every $x$.

## Proof

### Radial identities

Fix a center $x$. For $0\le j\le m$ let $f_j(r)$ be the integral of $(-\Delta)^j u(x+r\omega)$ against surface measure on the unit sphere. Write $d=n-1$, $p=1+4m/(n-2m)>1$, and $S=|\mathbb S^{n-1}|^{1-p}>0$. By nonnegativity and Jensen's inequality for the normalized surface measure, $f_0\ge0$ and $f_m\ge S f_0^p$.

For a $C^2$ function $v$, let $F(r)$ denote its surface integral as above and $G(r)$ the same integral for $\Delta v$. Differentiation under the sphere integral is allowed by continuity of the first derivatives and compactness of the sphere. The flux identity is
$$
r^d F'(r)=\int_0^r s^d G(s)\,ds\qquad (r>0).
$$
For the integration by parts verification, take a smooth compactly supported $\psi$ on $(0,\infty)$ and use the radial test function $y\mapsto\int_{\|y-x\|}^\infty\psi(r)\,dr$. It is constant near the center and vanishes outside a large ball. Its radial derivative is $-\psi$. Euclidean integration by parts and polar coordinates give $\int\psi(r)r^dF'(r)\,dr=\int r^dG(r)\int_r^\infty\psi(s)\,ds\,dr$. Changing the order of integration gives the identity against every test function. Both expressions are continuous in $r>0$, so they are equal pointwise. Applied to each $(-\Delta)^j u$ with $j<m$, this gives
$$
r^d f'_j(r)=-\int_0^r s^d f_{j+1}(s)\,ds .
$$
Let $v_j=(-1)^jf_j$ and $w_j=r^d v_j'$. Then $w_j'=r^d v_{j+1}$ for $r>0$.

### Excluding unbounded radial growth

If $v_j$ is eventually at least a positive constant for some $j\ge1$, integration of $w_{j-1}'=r^dv_j$ from a fixed sufficiently large radius yields $w_{j-1}(r)\ge c r^{d+1}$ for some $c>0$ and all sufficiently large $r$. Hence $v_{j-1}'(r)\ge cr$ and $v_{j-1}\to+\infty$. Iterating gives the same divergence and eventual nonnegative $w_i$ at every lower index. The same argument applies to $-v_j$. In particular no positive lower bound for $-v_j$ on a tail can force $-v_0\to+\infty$, since $v_0=f_0\ge0$.

Suppose $v_0\to+\infty$. Then $f_m\ge S$ eventually. If $m$ is odd, $-v_m\ge S$ eventually, which gives the contradiction just described. If $m$ is even, $v_m\ge S v_0^p$ and all $v_j,w_j$ for $j<m$ are nonnegative on a common tail by propagation.

On that tail let $[a,b]$ have $a\ge1$ and $b-a\le1$. If $v_{j+1}\ge X\ge0$ on this interval, using $w_j(a)\ge0$ gives $v_j'(r)\ge2^{-d}X(r-a)$ because $(s/r)^d\ge2^{-d}$ for $a\le s\le r\le b$. Integrating again gives $v_j(b)\ge 2^{-d-1}X(b-a)^2$ since $v_j(a)\ge0$. There is consequently a constant $C>0$ such that a constant lower bound $X$ on $v_m$ gives $v_0(b)\ge C(b-a)^{2m}X$. Inductively apply the bound for $m-1$ levels on intervals from $a$ to points in the second half of $[a,b]$, obtaining a uniform bound of that order there for $v_1$. Apply the one-step estimate on the second half. The base case with zero levels uses $v_0\ge X$ directly.

Set $\beta=2m/(p-1)>0$. For $a$ large on the tail put $b=a+1$ and maximize $\Phi(r)=(b-r)^\beta v_0(r)$ on $[a,b]$. At a maximizing point $r$ its value is at least $v_0(a)$, so for $a$ sufficiently large it is positive and $r<b$. Put $t=(r+b)/2$. The function $v_0$ is nondecreasing there since $w_0\ge0$, so on $[r,t]$ we have $v_m\ge S v_0(r)^p$. The chain estimate yields
$$
\Phi(t)\ge CS\,2^{-\beta p}\Phi(r)^p,
$$
using $\beta+2m=\beta p$ and $b-t=t-r$. Maximality yields $CS\,2^{-\beta p}\Phi(r)^{p-1}\le1$, contradicted by arbitrarily large $v_0(a)$. Thus neither positive nor negative divergence of $v_0$ can occur.

### Strict positivity

Induct down from $f_m\ge0$. If $f_{j+1}\ge0$, the flux formula makes $f_j$ nonincreasing, including at zero by continuity. If $f_j$ were negative anywhere, it would stay bounded above by a negative constant on a tail. For $j>0$, either $v_j$ or $-v_j$ would then be bounded below by a positive constant, forcing one of the excluded divergences of $v_0$. For $j=0$ a negative value directly contradicts $f_0\ge0$. This gives $f_1\ge0$ and $f_0$ nonincreasing.

If $u(x)=0$, then $f_0(0)=0$ and hence $f_0$ is zero for every radius about $x$. Since $u$ is nonnegative and not identically zero, some $y$ satisfies $u(y)>0$ and $y\ne x$. Continuity gives a relatively open patch of positive surface measure on the sphere of radius $\|y-x\|$ where $u$ is positive. Its surface integral is positive, a contradiction.

## Lean statements

OMA.S_mo_447342.main states strict positivity for the pointwise equation under exactly the regularity and dimension assumptions above. OMA.solution proves the statement. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-447342/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-447342/proof.lean)
