### Geometric reduction

Let $K=3.3957$, $T=4\pi^2$, and set
$$
 w(z)=\frac{1-z^2}{1+z^2},\qquad h(z)=Kz\,w(z),\qquad
 f(z)=\frac K2(1-z^2)\exp(-w(z)).
$$
The function $h$ is $\mathrm{haze}$ of [FPS25, Definition 3.8]. The last formula is exactly the function $f$ in [FPS25, Definition 3.9] and [HK08, (43)]. The positive integrand with the minus sign taken outside is $1/(x+1)+4x/(1+x^2)^2$. Its integral from $z$ to $1$ is $\log(2/(1+z))+w(z)$. Multiplying $K(1-z)$ by the exponential of its negative gives $f$ as displayed. Both $f$ and $h$ decrease on $[1/\sqrt3,1]$. In terms of the decreasing variable $w\in[0,1/2]$, the functions become $Kw\exp(-w)/(1+w)$ and $Kw\sqrt{(1-w)/(1+w)}$. Their derivatives with respect to $w$ are positive since $1-w-w^2>0$.

For $L\geq9.96$ define $z(L)=f^{-1}(T/L^2)$ on that interval and $e(L)=h(z(L))/(2\pi)$. Hodgson and Kerckhoff provide a hyperbolic filling, a geodesic core link, and $\ell=\operatorname{len}(\Sigma)\leq e(L)$ [HK08, Theorems 5.7, 5.11 and 5.12, equation (43), or the upper length estimate in FPS25, Theorem 3.10]. The theorem hypotheses hold since $L>7.5832$. In the notation of [HK08, pp. 1079–1081], $f(z)\leq t/L^2$ at each parameter $0<t\leq T$. Thus the hyperbolic tangent of the geometric tube radius is at least $z(L)>0.85>\tanh(1)$. The last inequality follows from $\exp(2)<9$ and $\tanh(1)=(\exp(2)-1)/(\exp(2)+1)$. The lower bound for $z$ follows from the numerical check at $9.96$ and monotonicity.

Let
$$
 F(z,u)=\frac{1+z^2}{z^3(3-z^2)}\frac{u}{10.667-20.977u},\qquad
 b(u)=h^{-1}(4\pi u+2\pi\,10^{-5}),\qquad
 \Phi(u)=u\exp(TF(b(u),u)).
$$
These are the distortion function of [FPS22, Definition 7.2] and the same two-geodesic estimates used in [FPS25, Definition 3.20]. The inverse $b$ uses $[1/\sqrt3,1]$. On $0<u\leq e(9.96)$, $b(u)$ decreases, and $F(z,u)$ decreases in $z$ and increases in $u$. Consequently $\Phi(u)$ and $F(b(u),u)/u$ increase on this interval. The derivative of the rational factor in $z$ has numerator $z^2(-9+2z^2+3z^4)<0$ on $0<z<1$. The factors $u/(10.667-20.977u)$ and $1/(10.667-20.977u)$ are increasing. Also $e(L)$ decreases as $L$ increases.

Suppose that a primitive closed geodesic $\gamma$ distinct from the core components has length $m\leq\ell$. By Meyerhoff's short-geodesic disjointness theorem, all these geodesics are simple and $\gamma$ is disjoint from $\Sigma$, as in [FPS22, proof of Theorem 7.28, citing Mey87, §7]. The certified inequalities at $L=9.96$ give $e(9.96)<0.0735$, $e(9.96)<0.0996-0.352 e(9.96)$ and $b(e(9.96))>0.6288$. In particular $\ell,m$ meet the hypotheses of [FPS22, Theorem 7.19]. Its lower bound on the parameter of the simultaneous tube for $\Sigma\cup\gamma$ is $h^{-1}(2\pi(\ell+m+10^{-5}))\geq b(e(L))$. Theorem 7.19(3) and Lemma 7.14 then give a geodesic in the drilled metric on $N$ of positive length at most $\Phi(e(L))$. Therefore if $\Phi(e(L))<\sigma$, the assumed $\gamma$ is impossible.

### Finite interval check
 For every displayed row $(a,c)$ and every $L$ between its $a$ and the next $a$, we certify
$$
                  \Phi(e(L))<\frac{2\pi}{L^2-c}. \tag{1}
$$
On each closed subinterval $[u,v]$ it suffices to bound the left side above at $u$ and the right side below at $v$. Both functions decrease. The endpoints have exact terminating decimals. To bound an inverse from below, it is enough to find a rational $q$ in the decreasing branch whose function value is rigorously above the target. An upper bound for $e(L)$ then follows from decreasing $h$, and an upper bound for $F$ follows from its stated monotonicity. The independent replays implement these implications with distinct subdivisions and arithmetic.

### Infinite interval
 For $L\geq30$, the identity
$$
 \frac{f(z)}{h(z)}=\frac{1+z^2}{2z}\exp(-w(z))\geq1-w(z)
$$
implies $e(L)\leq 2\pi/(L^2-d)$ for $d=12.1$. To see this, $L^2w(z(L))=T(1+w(z(L)))\exp(w(z(L)))/K$ decreases with $L$ and is less than $d$ at $L=30$ by the certified inequality. Put $X(L)=2\pi/(L^2-d)$. We have $X(30)<e(9.96)$. The certificate verifies
$$
 \frac{TF(b(X(30)),X(30))}{X(30)}<\frac{36.5-d}{2\pi}.
$$
The left side at $X(L)$ is smaller or equal by monotonicity. For $c=36.5$,
$$
 \frac{1}{X(L)}\log\frac{L^2-d}{L^2-c} > \frac{c-d}{2\pi}
$$
by $-\log(1-y)>y$ with $y=(c-d)/(L^2-d)$. Exponentiating gives $\Phi(X(L))<2\pi/(L^2-c)$, and hence (1).

Because the table constants $c$ decrease, (1) holds with any row's $c$ for every $L\geq a$ in that row. Thus $L\geq B(\sigma)$ implies $\Phi(e(L))<2\pi/(L^2-c)\leq\sigma$ for a minimizing row. This proves Theorem 1.

For Corollary 2, homeomorphic fillings have the same number of geometric ends, so they have filled the same number of cusps. Their core links are therefore the shortest primitive geodesics of their common cardinality, with a strict length gap to the other primitive geodesics. Mostow–Prasad rigidity gives an isometry in the homotopy class of the given homeomorphism. The closed case uses Gabai–Meyerhoff–Thurston, Theorem 0.1(ii). For a partial filling, straighten the cusp tori in their product ends and use Waldhausen’s Theorem 7.1(b) on the compact irreducible truncations with incompressible torus boundary. A parallel copy of a boundary torus supplies an incompressible surface, and the discrepancy between the two homotopic maps preserves orientation. Extend the isotopy over the product collars. The isometry identifies the links and preserves the orientation sign of the original map. Removing tubes gives the parent homeomorphism taking the prescribed meridian slopes to one another. On a one-cusped parent, an orientation-preserving self-homeomorphism acts on the boundary homology by a finite-order determinant-$+1$ matrix and preserves the rational homological longitude line. The eigenvalues are both $1$ or both $-1$, and the matrix is diagonalizable, hence it fixes all unoriented slopes. A reversing map of the parent would make the two slopes equivalent. These facts give the stated one-cusp cutoff.

### Workload benchmarks

The verified disks on 168 sampled exact-ten parents contained 33,219 slopes under the published explicit cutoff and 32,182 under the nine-row cutoff. On a separate sample of 24 parents, verified volume calls fell from 4,715 to 4,551. The PDF gives the software, sample details and arithmetic replay.
