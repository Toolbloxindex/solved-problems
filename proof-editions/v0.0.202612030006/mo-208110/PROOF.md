# A free Klein four action on the infinite sphere

Let $S^\infty$ be the unit sphere of finitely supported real sequences, with the weak topology from its finite-dimensional spheres. The group $(\mathbb Z/2\mathbb Z)^2$ acts freely and continuously on it.

## Removing a point from the sphere

Write $e_j$ for the coordinate vectors. For each $n\ge0$, modify the four coordinates at indices $3n,\ldots,3n+3$. Denote them by $a,b,c,d$. Fix the sums $a+d$ and $b+c$, and rotate the pair of differences $(a-d,b-c)$ by the angle
$$
\pi\max\{0,(n+2)(a+d)-(n+1)\}.
$$
The map $R_n$ preserves the norm and has inverse given by the negative angle because the sums are fixed. It sends $e_{3n}$ to $e_{3n+3}$. Thus the finite product $P_n=R_{n-1}\cdots R_0$ sends $e_0$ to $e_{3n}$.

The sequence $P_n x$ stabilizes for each $x\ne e_0$. Choose $m$ such that $x$ is supported through index $3m$. For $n\ge m$, the point $P_nx$ is supported through index $3n$. Its coordinate at $3m$ when $n=m$ is less than one, since a unit vector with that coordinate equal to one is $e_{3m}$. Choose a bound $0\le B<1$ for that coordinate. The new leading coordinate after $R_n$ is $a(1-\cos\theta)/2$ when the old leading coordinate is $a$, so it is still at most $B$. For all sufficiently large $n$, the threshold $(n+1)/(n+2)$ exceeds $B$ and the rotations cease. On each finite-dimensional sphere, this stopping bound works locally uniformly near each point distinct from $e_0$, since the leading coordinate of $P_mx$ is continuous.

For any $y\in S^\infty$, the inverse products $P_n^{-1}y$ also stabilize. Rotations with index beyond the support do nothing to $y$, so the inverse product can start at any sufficiently high index. Its stable value is distinct from $e_0$, since $P_ne_0=e_{3n}$ lies outside the support of $y$ for sufficiently large $n$. Passing to a common finite product shows that the two stable maps are inverse. Their restrictions on each finite stage are locally continuous and take values locally in a finite stage. This proves continuity for the weak topology, also on the punctured sphere since it is an open subset. We obtain a homeomorphism $S^\infty\simeq S^\infty\setminus\{e_0\}$.

## Splitting into two factors

Stereographic projection identifies the punctured sphere with the vector space of finitely supported sequences, with the weak topology from the finite-dimensional vector spaces. The formulas and their inverses preserve finite-stage support bounds. Splitting a sequence into even and odd coordinates identifies this vector space with its square. In this last identification, the product topology agrees with the weak topology from pairs of finite stages. One can exhaust both factors by nested compact balls, and the finite product of these spaces has the topology determined by the products of the compact exhaustions.

We thus have a homeomorphism from $S^\infty$ to $S^\infty\times S^\infty$. Let each generator of the Klein four group act by the antipodal map on one respective factor. These actions commute and each nonidentity element changes at least one factor by the antipodal map, which has no fixed points. Transporting through the homeomorphism gives the free action.

[Source problem](https://mathoverflow.net/questions/208110)
