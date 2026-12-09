# The real mutation fan of the four-punctured sphere and its equality with the cluster scattering fan

Tomás Correia · Independent researcher · www.tomdco.com

9 December 2026 · Version 1.0

## Abstract

We determine the full real mutation fan of the four-punctured sphere. The rational quasi-lamination cones cover the ambient space except for the nonzero parts of the irrational rays in a specified plane. Adjoining those rays gives the mutation fan, which is also the cluster scattering fan. The description gives universal geometric coefficients over $\mathbb R$. The proof uses a determinant bound for compatible slopes, compactness of normalized shear vectors, and simultaneous chamber limits. The written proof received independent AI review and targeted exact arithmetic checks.

## Introduction

The mutation fan of an exchange matrix records the sign conditions imposed by all tropical mutation sequences. For the four-punctured sphere, Emily Barnard, Emily Meehan, Nathan Reading, and Shira Viel described its rational part using shear coordinates of allowable curves. They conjectured the support of that rational part, the full fan, and the real universal coefficients. Reading later proved that the cluster scattering fan refines the mutation fan and conjectured equality for exchange matrices of finite mutation type with more than two indices. [BMRV, Conjectures 11.1–11.3](https://arxiv.org/html/1602.03448v2#S11), [Reading, *Scattering Fans*, Theorem 4.10 and Conjecture 4.11](https://arxiv.org/pdf/1712.06968v3#page=23).

Let $T_0$ be the triangulation in Figure 1 of BMRV, with the given arc numbering and exchange matrix $B=B(T_0)=\left(\begin{smallmatrix}J&J\\J&J\end{smallmatrix}\right)$, where $J=\left(\begin{smallmatrix}0&1&-1\\-1&0&1\\1&-1&0\end{smallmatrix}\right)$. Write $\mathcal F_{\mathbb Q}(T_0)$ for the fan of cones generated over $\mathbb R_{\ge0}$ by shear vectors of compatible allowable curves. Set
$$
P=\{(x,y,z,x,y,z):x+y+z=0\}.
$$
A ray is irrational if it contains no nonzero rational vector. [BMRV, Figure 1 and §3](https://arxiv.org/html/1602.03448v2#S1).

**Theorem 1.** The complement of $|\mathcal F_{\mathbb Q}(T_0)|$ in $\mathbb R^6$ consists of the irrational rays in $P$ with their origins removed. The mutation fan $\mathcal F_B$ is the union of $\mathcal F_{\mathbb Q}(T_0)$ with those rays. Thus adding one nonzero vector on each irrational ray in $P$ to the universal coefficient rows of BMRV gives universal geometric coefficients over $\mathbb R$. Equivalently, take the rows in items 1–3 of Theorem 1.2 and one nonzero vector on every ray in $P$. [BMRV, Theorem 1.2](https://arxiv.org/html/1602.03448v2#S1).

**Theorem 2.** In Reading’s conventions, $\operatorname{ScatFan}(B')=\mathcal F_{B'}$ as complete real fans for every exchange matrix $B'$ from a tagged triangulation of the four-punctured sphere.

Theorem 1 resolves the three conjectures of Barnard, Meehan, Reading, and Viel. Theorem 2 proves the four-punctured sphere case of Reading’s conjecture. The connected classification in Conjecture 4.11 remains open. The once-punctured torus comparison was proved separately using Farey triangles. [Correia, *Equality of the cluster scattering and mutation fans of the Markov quiver*](https://doi.org/10.5281/zenodo.24988576).

For Theorem 1 we take limits of nonnegative combinations of shear vectors. If some slope vectors grow without bound, the determinant bound forces all growing vectors to approach one projective slope. Any fixed curve in the same combination then has that slope and is compatible with the closed curve in the limit. Yurikusa’s Dehn twist estimates approximate fixed laminations by cluster chambers. We make the simultaneous approximation explicit. To prove Theorem 2 we use integer shears of the covering plane to approximate a cone with a closed curve by a single sequence of cluster chambers. We take the limits together in each finite scattering fan. [Yurikusa, Theorems 1.2 and 2.10 and Proposition 2.14](https://arxiv.org/html/1904.12479v3#S2)

## 1. Shear coordinates and limits of slopes

Write $\mathbf b(\lambda)=\mathbf b(T_0,\lambda)$ for the shear vector of an allowable curve. Each such curve has a slope in $\mathbb{RP}^1$, represented by a primitive integer pair $w=(a,b)$ up to simultaneous sign. There is one closed curve $\lambda_w$ of each rational slope. For each fixed slope there are finitely many nonclosed curves, parametrized by the endpoint pair and spiral directions. A closed curve and a nonclosed curve are compatible exactly when their slopes agree. For any compatible pair with slope representatives $w,z$, we have $|\det(w,z)|\le 2$. For nonclosed curves this follows from the bound of two on the number of shared endpoints in the determinant rule, with identical slopes giving determinant zero. Two distinct closed curves are incompatible. [BMRV, Propositions 5.1 and 8.1](https://arxiv.org/html/1602.03448v2#S8).

For a nonzero vector $u$, let $\widehat u=u/\|u\|_1$. We will use the following consequence of the shear formulas.

**Lemma 3.** There is a continuous map $H$ from $\mathbb{RP}^1$ to the $\ell^1$-unit vectors in $P$ such that $H([w])=\widehat{\mathbf b(\lambda_w)}$ for each primitive integer pair $w$. If $\gamma_j$ are curves with primitive slope representatives $w_j$, $\|w_j\|_1\to\infty$ and $[w_j]\to p$, then $\widehat{\mathbf b(\gamma_j)}\to H(p)$.

**Proof.** In the closed sector $a,b\ge0$, use the leading vector $L(a,b)=(-b,a,b-a,-b,a,b-a)$. In the sectors $a\ge0\ge b$ with $a+b\ge 0$ or $a+b\le 0$, use the respective changes of variables
$$
(u,v)\longmapsto (u+v,-u),\qquad (u,v)\longmapsto (v,-u-v)
$$
from $u,v\ge0$. Both preserve the lifted triangulation and act on each coordinate triple by $(x,y,z)\mapsto(y,z,x)$ and $(x,y,z)\mapsto(z,x,y)$, respectively. Applying these permutations to $L(u,v)$ gives three formulas for the first coordinate triple of the leading vector, with the second triple equal to it:
$$
\begin{array}{c|c}
\text{sector}&\text{first triple}\\ \hline
b\ge0 & (-b,a,b-a)\\
-a\le b\le0 &(-b,a+2b,-a-b)\\
b\le-a &(2a+b,-a,-a-b).
\end{array}
$$
The triples agree on $b=0$ and $b=-a$. The vectors at $(0,1)$ and $(0,-1)$ agree, so the two representatives of the vertical direction give the same unit vector. Each formula is nonzero off the origin. Normalization therefore defines a continuous map $H$ on the projective slopes. [BMRV, Theorem 9.1 and proof, equations for the negative slopes](https://arxiv.org/html/1602.03448v2#S9).

The closed-curve shear vector is exactly the leading vector. For a nonclosed curve the first three rows of Theorem 9.1 differ from $L(a,b)/2$ by at most $1$ in each coordinate on the nonnegative sector, before the indicated permutations. This follows by reducing the floor expressions modulo two. The swaps within the pairs $(1,4),(2,5),(3,6)$ fix $L$, and the cyclic permutations implement the sector changes for both the closed and nonclosed curves. The bound thus holds in every sector for the leading vector at the curve’s own slope. On the nonnegative sector $\|L(u,v)\|_1=2(u+v+|u-v|)$. For either change of variables, $|a|+|b|\le 2(u+v)$, so in every sector the leading vector has norm at least $\|w\|_1$. For a nonclosed curve, normalizing the leading vector divided by two and the actual shear vector changes their difference to at most $24/\|w\|_1$ in $\ell^1$. Indeed, for nonzero $s,t$ one has $\|\widehat s-\widehat t\|_1\le 2\|s-t\|_1/\|t\|_1$. The error tends to zero, proving the claim. $\square$

## 2. The real mutation fan

Put $\mathcal G=\mathcal F_{\mathbb Q}(T_0)$. Its maximal cones have dimensions six and five, corresponding to tagged triangulations and the configurations with a single closed curve in Proposition 8.2 of BMRV. Both types belong to $\mathcal F_B$ by Theorem 3.10, which puts the full-dimensional and codimension-one rational quasi-lamination cones in the mutation fan. Every cone of $\mathcal G$ is a face of a maximal cone, so $\mathcal G$ is a subfan of $\mathcal F_B$. Theorem 3.7 gives $\mathbb Q^6\subset|\mathcal G|$. The empty mutation word forces each mutation cone into a coordinate orthant. [BMRV, Theorems 1.1, 3.7 and 3.10, and Proposition 8.2](https://arxiv.org/abs/1602.03448v2), [Reading, Definition 4.7](https://arxiv.org/pdf/1712.06968v3#page=22).

**Proof of Theorem 1.** Fix $x\ne0$ in $\mathbb R^6$, and let $x_j\in\mathbb Q^6$ tend to $x$. Represent each $x_j$ in a cone of $\mathcal G$ as a nonnegative linear combination of unit shear vectors of compatible curves. We may choose a maximal cone for each $x_j$ and pass to a subsequence on which the number of generators is fixed, at most six. All generators within each cone lie in one closed orthant. Thus the sum of the coefficients is $\|x_j\|_1$. Pass to a subsequence so that each coefficient converges. For each generator index, pass again so that the curve is fixed or the norm of its primitive slope representative tends to infinity and its projective slope converges. Such a choice is possible because there are only finitely many curves with bounded primitive slope norm and the projective line is compact.

If all the curves are fixed, $x\in|\mathcal G|$. Otherwise, the projective limits for the unbounded indices are all the same $p$. For two such indices, the determinant of their unit slope vectors has absolute value at most $2/(\|w_j\|_1\|z_j\|_1)$, so their limiting directions are parallel. The same bound with one fixed $z$ shows that every fixed curve has slope $p$.

By Lemma 3 the unbounded shear vectors, after normalization, all tend to $H(p)$. If a curve is fixed, $p$ is rational and the fixed curves form a compatible family. Adjoin the closed curve at $p$ if it is absent. This is still a compatible family by the closed-curve criterion. Its cone contains $x$, since the convergent linear combination uses only the fixed unit shear vectors and $H(p)$. If no curve is fixed, the combination gives $x\in P$. This proves $\mathbb R^6=|\mathcal G|\cup P$.

Every rational ray in $P$ is the ray of a closed curve by the observation after BMRV, Theorem 1.2. Suppose a cone $C\in\mathcal G$ contains a nonzero irrational direction $x\in P$. The rational polyhedral cone $C\cap P$ has a nonzero rational vector $y$ in its relative interior. The ray through $y$ is a cone of $\mathcal G$ contained in $C$, hence a face of $C$. It is a face of $C\cap P$ as well. Since it meets the relative interior, it is all of $C\cap P$, contradicting the irrationality of the ray through $x$. This gives the claimed complement.

For a cone $D\in\mathcal F_B$, take $x$ in its relative interior. If $x\in C$ for some $C\in\mathcal G$, the intersection $D\cap C$ is a face of $D$ containing $x$, so $D$ is a face of $C$ and belongs to $\mathcal G$. Otherwise the same argument shows that the entire relative interior of $D$ misses $|\mathcal G|$, so $D\subset P$. If $\dim D=2$, its relative interior in $P$ contains a nonzero rational vector, which belongs to $|\mathcal G|$. Therefore $D$ is an irrational ray. Conversely, every irrational ray in $P$ occurs. The mutation fan is complete, and a cone of least dimension containing a given point contains it in its relative interior. Theorem 11.4 of BMRV now gives the conclusion about real universal coefficients. $\square$ [BMRV, Theorem 11.4](https://arxiv.org/html/1602.03448v2#S11).

## 3. Scattering cones

We use a limit property of scattering fans. In the previous torus comparison it placed two Farey limit generators in one cone. Here it applies to all five generators of a mixed cone.

**Lemma 4.** Let $K_j$ be cones of a cluster scattering fan. Suppose that $v_{1,j},\ldots,v_{m,j}\in K_j$ and $v_{i,j}\to v_i$ for each $i$. Some cone of the scattering fan contains $\operatorname{cone}(v_1,\ldots,v_m)$.

**Proof.** Reading’s Propositions 2.4 and 2.8 allow us to choose a consistent representative with minimal support at every truncation order. At each order there is a finite fan. To see the finiteness, take a finite central hyperplane arrangement distinguishing the support and faces of each wall in the truncation. Wall membership is constant on each relatively open arrangement cell. A segment within that cell lies in a single scattering equivalence class by the segment criterion in Proposition 3.5. Each class is then a union of cells, and its closure is a convex union of finitely many closed polyhedral cones. It is polyhedral and has finitely many faces. The proof of Theorem 3.1 gives the fan property for the truncation. The full fan refines this fan by Propositions 3.8 and 3.10. [Reading, *Scattering Fans*, §§2–3](https://arxiv.org/abs/1712.06968v3).

Fix an order. One closed cone of the finite fan contains infinitely many $K_j$ and hence all $v_i$. The relative interior of their conic hull lies in the relative interior of the smallest face of that cone containing the hull. Indeed, any face containing a relative interior point of the hull contains the entire hull. The relative interior of the hull therefore lies in a single order-wise scattering class, since the finite classes are relative interiors of their closures. This holds at every order, so Proposition 3.8 puts those same points in one full scattering class. The closure of that class contains the conic hull. $\square$

**Proof of Theorem 2.** First take $B'=B$. The cones spanned by compatible nonclosed shear vectors are the $g$-vector fan for $B^T$. These are the cluster chamber cones and their faces in $\operatorname{ScatFan}(B)$ in Reading’s conventions. The cluster chamber theorem identifies the chambers with the $g$-vector cones, with the transpose due to the convention for the exchange matrix. The singular matrix $B$ admits the full-row-rank extension $(B\mid I_6)$ used in Reading’s construction. [BMRV, Theorem 3.10](https://arxiv.org/html/1602.03448v2#S3), [Reading, *Scattering Fans*, §4](https://arxiv.org/abs/1712.06968v3), [Reading, *A combinatorial approach to scattering diagrams*, §1 and Corollary 2.6](https://arxiv.org/abs/1806.05094v3), [Gross, Hacking, Keel and Kontsevich, Theorem 0.8](https://arxiv.org/abs/1411.1394v2).

Consider a maximal cone of $\mathcal G$ with closed curve $\lambda_w$. Its other curves come from a compatible set of tagged arcs of slope $w$ by BMRV, Proposition 8.2. Extend these arcs to a tagged triangulation $T$. Since a compatible collection containing $\lambda_w$ has at most four nonclosed curves, $T$ has an arc of some other slope $z$. [BMRV, §§3 and 8](https://arxiv.org/abs/1602.03448v2).

The four-punctured sphere is the quotient of $\mathbb R^2\setminus\mathbb Z^2$ by the maps $x\mapsto \pm x+2d$ with $d\in\mathbb Z^2$. For $j\ge0$ use the linear map
$$
A_j x=x+2j\det(w,x)w.
$$
It is integral and is the identity modulo two. In an integer basis $(w,w')$ with $\det(w,w')=1$, its matrix is $\left(\begin{smallmatrix}1&2j\\0&1\end{smallmatrix}\right)$. It normalizes the quotient group, so it induces an orientation-preserving homeomorphism of the punctured sphere fixing each puncture. It takes each tagged arc to the one with slope $A_j$ applied to its slope and with the same endpoints and tags. By the slope and endpoint classification, it fixes every tagged arc of slope $w$. It takes $T$ to a tagged triangulation $T_j$ containing all of those fixed arcs. The image of the chosen arc of slope $z$ has primitive slope vector $A_jz$. Since $\det(w,z)\ne0$, its norm tends to infinity and its projective direction tends to $[w]$. [BMRV, §4 and Proposition 5.1](https://arxiv.org/abs/1602.03448v2).

The chambers for $T_j$ thus contain the fixed shear vectors and a sequence of normalized shear vectors tending to $\widehat{\mathbf b(\lambda_w)}$ by Lemma 3. Lemma 4 places the entire mixed cone $C$ in one scattering cone $D$. Reading’s refinement theorem places $D$ in a mutation cone $E$. Since $C$ is itself a mutation cone, $C$ is a face of $E$ and therefore of $D$. This puts $C$ and all its faces in the scattering fan.

It remains to consider the irrational mutation rays of Theorem 1. A scattering cone $D$ covering a nonzero point on such a ray $R$ contains $R$. The same refinement and face argument puts $R$ in the scattering fan. We have placed every mutation cone in the scattering fan. Conversely a scattering cone lies in a mutation cone by refinement, so the scattering fan’s face axiom makes it a face of that mutation cone. This proves equality for $B$. [Reading, Theorems 3.1 and 4.10](https://arxiv.org/abs/1712.06968v3).

The tagged flip graph is connected for the four-punctured sphere, and flips give matrix mutations. The entries of signed adjacency matrices of tagged triangulations have absolute value at most two, so this is a finite mutation class. Row-vector tropical mutation transports mutation fans by the sign-vector definition and involutivity. It is linear on each cone, since the sign of the coordinate being mutated is fixed weakly throughout that cone. The same map transports scattering fans by Reading’s Corollary 4.4. This proves the claimed equality for other triangulations, and simultaneous coordinate permutations give any labelling. [Fomin, Shapiro and Thurston, Theorem 7.11 and Lemma 9.7](https://arxiv.org/abs/math/0608367), [Reading, §§4.1–4.2](https://arxiv.org/abs/1712.06968v3). $\square$

## References

- Emily Barnard, Emily Meehan, Nathan Reading, and Shira Viel, *Universal Geometric Coefficients for the Four-Punctured Sphere*, Ann. Comb. **22** (2018), 1–44. [Journal DOI](https://doi.org/10.1007/s00026-018-0378-0), [arXiv:1602.03448v2](https://arxiv.org/abs/1602.03448v2).
- Tomás Correia, *Equality of the Cluster Scattering and Mutation Fans of the Markov Quiver*, preprint, 8 December 2026. [DOI](https://doi.org/10.5281/zenodo.24988576).
- Sergey Fomin, Michael Shapiro, and Dylan Thurston, *Cluster Algebras and Triangulated Surfaces. Part I: Cluster Complexes*, Acta Math. **201** (2008), 83–146. [arXiv:math/0608367](https://arxiv.org/abs/math/0608367).
- Mark Gross, Paul Hacking, Sean Keel, and Maxim Kontsevich, *Canonical Bases for Cluster Algebras*, J. Amer. Math. Soc. **31** (2018), 497–608. [DOI](https://doi.org/10.1090/jams/890).
- Nathan Reading, *A Combinatorial Approach to Scattering Diagrams*, Algebraic Combinatorics **3** (2020), 603–636. [DOI](https://doi.org/10.5802/alco.107), [arXiv:1806.05094v3](https://arxiv.org/abs/1806.05094v3).
- Nathan Reading, *Scattering Fans*, Int. Math. Res. Not. **2020** (23), 9640–9673. [DOI](https://doi.org/10.1093/imrn/rny260), [arXiv:1712.06968v3](https://arxiv.org/abs/1712.06968v3).

- Toshiya Yurikusa, *Density of g-vector cones from triangulated surfaces*, preprint, version of 9 January 2020. [arXiv:1904.12479v3](https://arxiv.org/abs/1904.12479v3).

## Verification

Barnard, Meehan, Reading, and Viel supply the rational fan, curve compatibility and exact shear coordinate formulas. The new steps are the compactness argument for the real fan and the simultaneous chamber approximation of the mixed cones. The proof uses all mutation words and all scattering orders through the cited theorems.

Run `nice -n 10 python3 -I -B code/check_sphere_limits.py` with Python 3.14.4 from the manuscript directory to reproduce the arithmetic checks. The code checks the coordinate errors in each parity class, the two sector maps on a basis, the three sector joins, and 84 integer-shear controls. The independent checker derives the chart permutations from parity endpoints and checks exact extended-matrix mutations. Both commands, archive checksums, and expected outputs are described in [Exact arithmetic replay](REPLAY.md). The written proof supplies the coverage and fan equality.

OpenAI Codex (GPT-6, 8 December 2026) developed the proof, checked source conventions and wrote the first arithmetic replay. A separate Codex session reviewed the exact proof and implemented independent arithmetic checks. Codex prepared the article and website summary on 9 December 2026. Human specialist review and Lean kernel verification are pending. The author takes responsibility for the content as published.
