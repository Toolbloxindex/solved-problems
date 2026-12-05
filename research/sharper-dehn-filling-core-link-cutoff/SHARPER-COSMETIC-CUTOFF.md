# A computer-assisted improvement to the normalized-length cutoff for cosmetic Dehn fillings

Tomás Correia · Independent researcher · 5 December 2026 · internal draft 1

## Abstract

Let $N$ be an orientable cusped hyperbolic 3-manifold of finite volume. Using the Hodgson–Kerckhoff core-length estimate and the Futer–Purcell–Schleimer short-geodesic comparison, we show that a filling of total normalized length $L\geq\max\{9.96,\sqrt{2\pi/\operatorname{sys}(N)+55.75}\}$ is hyperbolic and its filling cores are precisely the primitive closed geodesics up to their total length. A piecewise bound reduces the additive constant to $36.5$ for $L\geq30$. The theorem lowers the explicit cutoff for restricting homeomorphisms of two such fillings to the common exterior. On a one-cusped exterior it reduces the finite search for purely cosmetic pairs and chirally cosmetic pairs whose slopes are inequivalent in the parent. The numerical inequalities have rational and interval-arithmetic replays. The geometry is a written proof using published theorems.

## 1. Source and scope

Gordon posed the cosmetic surgery conjecture in his 1990 ICM lecture [Gor91, Conjecture 6.1]. The distinct-slope formulation for oriented fillings appears as Conjecture 1.2 in [FPS25]. Their Theorems 3.19 and 3.24 reduce the search using a short-slope cutoff that depends on the systole of the parent. They improved the $(10.1,58)$ constants from [FPS22, Theorem 7.29] to $(9.97,56)$. Their Question 7.2 asks how much the conclusion on short cores can improve. We prove an explicit improvement and quantify its effect on a census sample. Section 17 of [GHH+26] establishes the oriented census conclusion through eleven tetrahedra. [Ren26] gives examples and infinite families in related reversing scopes and reports a nonexhaustive census experiment. The bound applies to surgery comparisons of either orientation.

## 2. Results

For every filled cusp let the normalized length of its slope be its Euclidean length divided by the square root of the horotorus area. For a tuple of slopes let $L^{-2}$ be the sum of those inverse squared lengths. At least one cusp is filled. Write $\sigma=\operatorname{sys}(N)$ for the length of a shortest closed geodesic in the complete parent. Define
$$
B(\sigma)=\min_{(a,c)\in\mathcal T}\max\{a,\sqrt{2\pi/\sigma+c}\},
$$
where the entries of $\mathcal T$ are exact terminating decimals.

| $a$ | $c$ |
| ---: | ---: |
| 9.96 | 55.75 |
| 10.2 | 53 |
| 10.5 | 50.25 |
| 11 | 47.25 |
| 12 | 43.75 |
| 14 | 41 |
| 16 | 38.75 |
| 20 | 38 |
| 30 | 36.5 |

**Theorem 1.** Suppose $N$ is complete, orientable, cusped, finite-volume and hyperbolic. If a tuple of Dehn filling slopes has $L\geq B(\sigma)$, then its filling is hyperbolic. The cores of the attached solid tori are isotopic to a geodesic link $\Sigma$ with an embedded tubular neighborhood of radius greater than $1$. Every primitive closed geodesic of length at most $\operatorname{len}(\Sigma)$ is a component of $\Sigma$.

**Corollary 2.** If the filled manifolds for two tuples on $N$, each of normalized length at least $B(\sigma)$, are homeomorphic, then every homeomorphism between them is isotopic to one that carries their core links to one another and restricts to a homeomorphism of $N$ taking the first tuple to the second. In particular, if $N$ has one cusp, a purely cosmetic pair or a chirally cosmetic pair of inequivalent slopes contains a slope of normalized length strictly less than $B(\sigma)$.

The old cutoff was $\max\{9.97,\sqrt{2\pi/\sigma+56}\}$. Both entries of the maximum decrease using the first table row, for every $\sigma>0$. The remaining rows sharpen the bound for shorter systoles. Part (2) of [FPS25, Theorem 3.24] still supplies a bound on the longer slope. For example, at $L=10.2$ the new condition permits $\sigma=0.124$. The rational replay verifies that the earlier refined criterion of [FPS25, Theorem 3.23 and Definition 3.20] requires a systole greater than $0.124$ there.

## 3. Proof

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

Suppose that a primitive closed geodesic $\gamma$ outside the core list has length $m\leq\ell$. By Meyerhoff's short-geodesic disjointness theorem, all these geodesics are simple and $\gamma$ is disjoint from $\Sigma$, as in [FPS22, proof of Theorem 7.28, citing Mey87, §7]. The certified inequalities at $L=9.96$ give $e(9.96)<0.0735$, $e(9.96)<0.0996-0.352 e(9.96)$ and $b(e(9.96))>0.6288$. In particular $\ell,m$ meet the hypotheses of [FPS22, Theorem 7.19]. Its lower bound on the parameter of the simultaneous tube for $\Sigma\cup\gamma$ is $h^{-1}(2\pi(\ell+m+10^{-5}))\geq b(e(L))$. Theorem 7.19(3) and Lemma 7.14 then give a geodesic in the drilled metric on $N$ of positive length at most $\Phi(e(L))$. Therefore if $\Phi(e(L))<\sigma$, the assumed $\gamma$ is impossible.

**Finite interval check.** For every displayed row $(a,c)$ and every $L$ between its $a$ and the next $a$, we certify
$$
                  \Phi(e(L))<\frac{2\pi}{L^2-c}. \tag{1}
$$
On each closed subinterval $[u,v]$ it suffices to bound the left side above at $u$ and the right side below at $v$. Both functions decrease. The endpoints have exact terminating decimals. To bound an inverse from below, it is enough to find a rational $q$ in the decreasing branch whose function value is rigorously above the target. An upper bound for $e(L)$ then follows from decreasing $h$, and an upper bound for $F$ follows from its stated monotonicity. The independent replays implement these implications with distinct subdivisions and arithmetic.

**Infinite interval.** For $L\geq30$, the identity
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

For Corollary 2, homeomorphic fillings have the same number of geometric ends, so they have filled the same number of cusps. Their core links are therefore the shortest primitive geodesics of their common cardinality, with a strict length gap to the other primitive geodesics. Mostow rigidity and the isotopy-to-isometry result cited in [FPS22, Theorem 7.29 and its proof] identify those links, preserving the orientation sign of the original map. Removing tubes gives the parent homeomorphism taking the prescribed meridian slopes to one another. On a one-cusped parent, an orientation-preserving self-homeomorphism acts on the boundary homology by a finite-order determinant-$+1$ matrix and preserves the rational homological longitude line. The eigenvalues are both $1$ or both $-1$, and the matrix is diagonalizable, hence it fixes all unoriented slopes. A reversing map of the parent would make the two slopes equivalent. These facts give the stated one-cusp cutoff.

## 4. Verification and reproducibility

The main theorem uses no census input. The [Sage interval replay](code/stage4_bounds.py) certifies 10,020 closed subintervals with 120-bit MPFI and checks the infinite tail separately. The [rational replay](code/stage4_rational_check.py) certifies 6,683 subintervals through Python's exact fractions. It bounds $\pi$ using Machin's identity and the alternating arctangent series, and bounds the exponential via a Taylor polynomial and a geometric upper bound for the remainder. Candidate rationals proposed by floating-point calls enter the proof only after exact inequalities verify them. The work ran on an Intel Core i5-10400. The [replay and data index](data/stage4/REPLAY.md) records timings, versions and SHA-256 values.

The analytic proof imports the published cone-deformation and rigidity theorems. The exact computations concern the scalar inequalities. The census sample depends on SnapPy's verified hyperbolic geometry, Li's marking and exception lists [Li26, Theorems 1 and 14], and the FPS volume routines. Both the write-up and code are machine-reviewed only. No Lean formalization or independent human verification is claimed.

## 5. Effect on the one-cusped search

Using a fixed uniform sample of 168 parents with $H_1\cong\mathbb Z\oplus\mathbb Z/2$ in Li's exact-ten census, the old and new verified disks contained 33,219 and 32,182 slopes, respectively. All 1,037 removed slopes were hyperbolic and transverse to the homological longitude. The count decreased on 102 parents. One cusp verification required increasing precision from 100 to 220 bits.

On the 24 exact-ten parents from the Stage 1 benchmark, verified filled-volume calls decreased from 4,715 to 4,551. The old and new passes each left zero unresolved comparisons and zero unbounded anchors on that sample. The nine-tetrahedron control `o9_39009` retained the same known equal-volume pair with slopes $(-3,2)$ and $(-1,3)$, attributed to Nathan Dunfield in [FPS25, introduction]. These are sample workloads. An exhaustive classification of reversing hyperbolic fillings on Li's stratum remains a separate problem. [Benchmark receipt](data/stage4/benchmark.json)

## 6. Credits and data

OpenAI Codex (GPT-6) carried out literature checks, mathematical derivation, implementation, the numerical replays and this internal draft. The proposed author is responsible for a future released version. The author credits Hodgson and Kerckhoff for the filling bounds, Futer, Purcell and Schleimer for the rigidity estimates and finite search, and the authors of SageMath, MPFI, SnapPy and Regina for the computational tools. The project's 5 December 2026 exceptional-filling classification is DOI 10.5281/zenodo.24868314. This draft is a separate theorem and has no DOI. The local proofs, code and receipts are listed in the [replay](data/stage4/REPLAY.md).

## References

- [FPS22] David Futer, Jessica S. Purcell and Saul Schleimer. *Effective bilipschitz bounds on drilling and filling*. Geometry & Topology 26 (2022), 1077–1188. [DOI](https://doi.org/10.2140/gt.2022.26.1077) · [arXiv](https://arxiv.org/abs/1907.13502)
- [FPS25] David Futer, Jessica S. Purcell and Saul Schleimer. *Excluding cosmetic surgeries on hyperbolic 3-manifolds*. Journal of Computational Geometry 16 (2025), 694–736. [DOI](https://doi.org/10.20382/jocg.v16i1a19) · [Published text](https://jocg.org/index.php/jocg/article/download/4778/4052)
- [GHH+26] Matthias Goerner, Robert C. Haraway III, Neil R. Hoffman and Maria Trnkova. *Verified Length Spectrum and Margulis number for Hyperbolic 3-Manifolds*. arXiv:2609.26663v1 (2026). [§17](https://arxiv.org/html/2609.26663v1#S17)
- [Gor91] Cameron McAllan Gordon. *Dehn surgery on knots*. Proceedings of the International Congress of Mathematicians, Kyoto 1990, 631–642, Mathematical Society of Japan (1991). [IMU proceedings](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1990.1/ICM1990.1.ocr.pdf)
- [HK08] Craig D. Hodgson and Steven P. Kerckhoff. *The shape of hyperbolic Dehn surgery space*. Geometry & Topology 12 (2008), 1033–1090. [Published text](https://msp.org/gt/2008/12-2/gt-v12-n2-p09-s.pdf)
- [Li26] Shana Yunsheng Li. *The complete 10-tetrahedra census of orientable cusped hyperbolic 3-manifolds*. arXiv:2512.02142v2 (2026). [Theorems 1 and 14](https://arxiv.org/html/2512.02142v2)
- [Mey87] Robert Meyerhoff. *A lower bound for the volume of hyperbolic 3-manifolds*. Canadian Journal of Mathematics 39 (1987), 1038–1056. [Published text](https://doi.org/10.4153/CJM-1987-053-6)
- [Ren26] Qiuyu Ren. *Families of cosmetic surgeries*. International Mathematics Research Notices 2026, rnag273. [Published text](https://doi.org/10.1093/imrn/rnag273)
