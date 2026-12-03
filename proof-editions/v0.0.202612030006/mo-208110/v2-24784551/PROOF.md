# A free action of the Klein four group on the weak infinite sphere

## Source and exact scope

The [2015 MathOverflow problem](https://mathoverflow.net/questions/208110) asks whether the Klein four group can act freely on $S^\infty$. The sphere here consists of real sequences of finite support and squared norm one. The topology is final for the inclusions of $S^n$, where $S^n$ consists of points supported at indices $0,\ldots,n$ with its ordinary sphere topology.

**Theorem.** There is a homomorphism from $(\mathbb Z/2\mathbb Z)^2$ to the homeomorphism group of this $S^\infty$ such that only the identity group element fixes any point.

## Proof

A useful continuity criterion is that a map from $S^\infty$ is continuous if its restrictions to each finite sphere are continuous. In particular, if its coordinate formulas are continuous on a finite sphere and its output is locally supported in a common finite set of coordinates, then its restriction is continuous, since it locally factors through a finite sphere. The same applies with the domain punctured at a point, because that punctured set is open and the restricted inclusions still give its final topology.

### Pushing a point to successively later coordinates

Write $e_j$ for the unit coordinate vector. On coordinates $3n,\ldots,3n+3$, call the four entries $a,b,c,d$. The map $R_n$ fixes $a+d$ and $b+c$, and rotates $(a-d,b-c)$ by the angle $\pi\max(0,(n+2)(a+d)-(n+1))$. Other coordinates are unchanged. The sum of squares is preserved since it is half the sum of squares of these sums and differences. The angle depends only on the fixed sums, so its negative gives a continuous inverse, and each map preserves finite support. At $e_{3n}$ the angle is $\pi$, so $R_ne_{3n}=e_{3n+3}$. Thus $P_n=R_{n-1}\cdots R_0$ sends $e_0$ to $e_{3n}$.

For $x\ne e_0$ choose $m$ such that $x$ is supported through index $3m$. Then $P_mx$ is supported through $3m$ and its last coordinate is less than one, because otherwise $P_mx=e_{3m}=P_m e_0$. Choose $0\le B<1$ strictly above that coordinate. For any stage $n\ge m$ with input supported through $3n$, the new leading coordinate is $a(1-\cos\theta)/2$ where $a$ was the old leading coordinate. This stays below $B$ if $a\le B$, because the coefficient lies in $[0,1]$. Once $(n+1)/(n+2)>B$, the rotations are the identity at every remaining step. This proves stabilization of $P_nx$. On each finite sphere the same choice of $m,B$ works in a neighborhood of $x$ by continuity of the leading coordinate of $P_m$, proving local uniform stabilization there.

For any $y\in S^\infty$, $P_n^{-1}y$ stabilizes too, since every rotation with index beyond its support is the identity on it. The limit is distinct from $e_0$, since for large $n$ its image under $P_n$ is $y$, whereas $P_ne_0=e_{3n}$ has support beyond that of $y$. Choosing one index beyond both stabilization points shows that the stable forward and inverse maps are inverse. They are continuous by the finite-stage criterion and local stabilization. This gives a homeomorphism from the punctured sphere onto the whole sphere.

### Splitting the coordinates and acting

Stereographic projection from $e_0$ gives a bijection from the punctured sphere to the finite-support vector space. In coordinates it sends $x$ to $(x_{j+1}/(1-x_0))_{j\ge0}$. Its inverse sends $v$ to the vector with zeroth coordinate $(\|v\|^2-1)/(1+\|v\|^2)$ and tail $2v/(1+\|v\|^2)$. The formulas are continuous on any family with a local finite support bound, and retain such bounds. Combine them with the puncture homeomorphism and split a vector into its even and odd coordinates. Interleaving is the inverse split and likewise preserves local finite support bounds. This gives a bijection $E:S^\infty\to S^\infty\times S^\infty$ by converting the two vectors back to sphere points.

For $(a,b)\in(\mathbb Z/2\mathbb Z)^2$, take the antipodal map on the first factor when $a=1$ and on the second when $b=1$. Transport this map by the bijection $E$. Each transported map is continuous by restriction to a finite sphere: the puncture and stereographic maps, the coordinate split, the antipodal maps and the inverse interleaving and reconstruction all give coordinate continuity and local finite support bounds on such a restriction. The inverse is the same map, since each antipodal map is an involution. The finite addition table modulo two gives the homomorphism law, checked in Lean. If a transported map fixes a point, then each factor fixed by an antipodal part would equal its negative, which a unit vector cannot do. Hence both $a,b$ are zero.

## Lean statements

OMA.S_mo_208110.main states the homomorphism into the homeomorphism group and the pointwise freeness condition. OMA.solution proves the statement. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-208110/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-208110/proof.lean)
