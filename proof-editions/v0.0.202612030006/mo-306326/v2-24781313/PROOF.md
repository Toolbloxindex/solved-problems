# A degree-two counterexample to a local bound on spherical harmonic critical points

## Source and exact scope

The 2018 MathOverflow problem asks for a bound independent of the positive degree $d$ on the number of critical points of a spherical harmonic in an open disk of radius $1/d^2$. The radius is measured by angular distance on the unit sphere. A spherical harmonic here is the restriction of a nonzero real homogeneous polynomial of degree $d$ with zero Euclidean Laplacian. Every critical point is counted, including points lying on a whole curve of critical points. [MathOverflow 306326](https://mathoverflow.net/questions/306326)

**Counterexample.** There is no $B\in\mathbb N$ such that, for every $d\ge 1$, every such polynomial $P$, and every $c\in S^2$, at most $B$ distinct points $q\in S^2$ satisfy $\angle(q,c)<1/d^2$ and $\nabla P(q)=\lambda q$ for some $\lambda\in\mathbb R$. In degree two take $P(x,y,z)=x^2+y^2-2z^2$ and $c=(1,0,0)$.

## Proof

Each monomial of $P$ has degree two and $P(1,0,0)=1$. Its first partial derivatives are $2x$, $2y$ and $-4z$. Differentiating a second time in the corresponding coordinates gives $\Delta P=2+2-4=0$. Lean checked these polynomial and numerical identities.

For $t\in\mathbb R$, put $q(t)=(\cos t,\sin t,0)$. The identity $\cos^2t+\sin^2t=1$ places $q(t)$ on the sphere. The three gradient coordinates give $\nabla P(q(t))=2q(t)$. This verifies criticality because the vector $q(t)$ is perpendicular to the tangent plane at $q(t)$.

For $0\le t\le\pi$, the inner product of $q(t)$ with $q(0)$ is $\cos t$. Both vectors are unit vectors, so their angle is $\arccos(\cos t)=t$. In particular, every $t\in(0,1/4)$ gives a critical point inside the claimed disk. Distinct parameters in this interval give distinct points because their angles from the center are distinct. The interval is infinite, so the set of critical points has infinite cardinality and exceeds every finite bound.

## Lean statements

`OMA.S_mo_306326.main` states the proposed finite bound. `equatorPolynomial_harmonic` verifies the degree-two polynomial, and `equatorPoint_critical`, `equatorPoint_angle` and `equatorPoint_interval_infinite` give the critical arc in the disk. `OMA.disproof` negates the proposed bound. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-306326/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-306326/proof.lean)
