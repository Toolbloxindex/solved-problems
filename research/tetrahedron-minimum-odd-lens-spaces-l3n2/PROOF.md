# For every odd n at least 5, the tetrahedron minimum of L(3n,2) is (3n−3)/2

**Theorem.** For every odd integer $n\ge5$ and both nonzero $x\in H_2(L(3n,2);\mathbb F_3)$,

$$\chi_3(x)=(3-n)/2,\qquad c(L(3n,2))=(3n-3)/2.$$

Here $\chi_3$ is the maximum Euler characteristic over nonseparating unweighted folded representatives. The triangulations in $c$ are generalized triangulations by face-paired tetrahedra. Orientations of the lens spaces do not affect the conclusions.

**Theorem 2.** Let $M$ be closed, connected and oriented with $\dim H_2(M;\mathbb F_3)=1$, and let $X\subset M$ be an embedded nonseparating $\mathbb Z_3$-folded surface representing a nonzero class $x$. Suppose the connected degree-three cyclic cover $\widetilde M$ dual to $x$ is a rational homology sphere, with deck generator $g$. If $X$ has $r$ singular circles with one degree-three boundary (twisted) and $s$ singular circles with three degree-one boundaries (straight), then

$$
 |\eta_g(\widetilde M)|\ \le\ -\chi(X)+r/3-s+1\ \le\ \tfrac43(-\chi(X))+\tfrac53. \tag{1}
$$

Here $\eta_g$ is the equivariant signature eta invariant in the boundary $G$-signature formula. The two nonidentity deck elements give the same value.

## Source and scope

William Jaco and Hyam Rubinstein posed layered minimality in [*Layered-triangulations of 3-manifolds*, §6 p. 54](https://arxiv.org/abs/math/0603601), and Sergei V. Matveev independently posed the complexity formula ([*Algorithmic Topology and Classification of 3-Manifolds*, 2nd ed., §2.3.3 E p. 77](https://doi.org/10.1007/978-3-540-45899-9)). The numerical prediction is stated immediately after Conjecture 4 of [William Jaco, Hyam Rubinstein and Stephan Tillmann, *Minimal triangulations for an infinite family of lens spaces*, J. Topol. 2 (2009), 157–180](https://doi.org/10.1112/jtopol/jtp004). [Marc Lackenby and Jessica S. Purcell, Math. Ann. 390 (2024), Thm. 1.1](https://doi.org/10.1007/s00208-023-02790-9) give a general lower bound by a universal positive constant times the continued-fraction sum. [William Hobkirk, arXiv:2610.09422v1, Thm. 4.21](https://arxiv.org/abs/2610.09422v1) computed $\chi_3$ for $q=1$; [William Hobkirk and Jonathan Spreer, arXiv:2611.41185v1, Thm. 1.1 and §4 items 3–4](https://arxiv.org/abs/2611.41185v1) prove the $q=1$ tetrahedron formula and ask about the corresponding general-$q$ directions. Our norm proof does not use their computation for $q=1$. Our proof of minimality does use their local triangulation inequalities, with the domain transfer specified in §5 below.

This is a partial result on the layered-triangulation conjecture. Uniqueness of the minimizing triangulations and the complexity formula for other lens-space families remain outside this result. Tarkaev’s census already gives c(L(15,2)) = 6, c(L(21,2)) = 9 and c(L(27,2)) = 12. Vesnin, Matveev and Fominykh report those census results in Remark 3.5 (2018). [Census source](https://doi.org/10.1070/RM9829).

Stages 1–5 of this project date to 5 December 2026. The argument below uses the Stage 6 signature method.

## 1. The cut surface and two fillings

By the definition of a $\mathbb Z_3$-fold (Hobkirk–Spreer, Def. 2.1), an oriented triple of local sheets meets each singular circle with positive boundary degrees summing to three. In a normal disk to the oriented circle the induced monodromy preserves cyclic order of the three radial arcs. It is the identity (three boundary circles of degree one) or a three-cycle (one boundary circle of degree three). Choose disjoint normal solid tori of the singular circles. Work in the usual locally standard folded-surface model; products and surgeries below can be taken smooth after rounding corners. Write $E$ for their exterior and $F=X\cap E$ for the compact oriented surface of truncated sheets. Let $c_F$ be its number of components and $G$ the sum of their genera. Then

$$\chi(X)=\chi(F)=2c_F-2G-(r+3s),\qquad c_F\le s+1. \tag{2}$$

For the inequality, $H_2(X,\operatorname{Sing}X;\mathbb F_3)$ has one generator per sheet and its boundary into $H_1(\operatorname{Sing}X;\mathbb F_3)$ has zero rows on twisted circles (degree three), so rank at most $s$. The kernel is $H_2(X;\mathbb F_3)$ by the pair sequence. Nonseparation gives injectivity into $H_2(M;\mathbb F_3)$ by [Hobkirk, Lemma 4.7](https://arxiv.org/abs/2610.09422v1); the kernel is one-dimensional since the fundamental class maps nontrivially. This gives (2). Euler characteristic is unchanged by truncating page collars and reattaching them along circles, which all have Euler characteristic zero.

On a torus of $\partial E$ write $\alpha$ for the common slope of its sheet boundaries, $\mu$ for the original meridian. Then $M=E(\mu)$, where notation means filling all tori of $E$, and let $M_0=E(\alpha)$. Let $\varphi\colon \pi_1(E)\to\mathbb Z$ be oriented intersection with $F$. It vanishes on $\alpha$. On $\mu$ it evaluates to $\pm3$: it meets either one longitudinal-degree-three boundary or three coherently oriented longitudinal-degree-one boundaries. Thus $\varphi$ extends integrally over $M_0$ as the dual of the union $F_0$ obtained by capping $F$ with disjoint meridian disks, and modulo three over $M$ as the dual of $X$. The latter identification uses loops transverse to the sheets and disjoint from the singular locus, so it is the mod-three dual of the fundamental cycle. Let $\widetilde M_0$ be the cover for $\varphi\bmod3$.

Cutting open $E$ along $F$ gives a connected manifold. Indeed the complement of the radial sheets in a tubular neighborhood of any binding consists of sectors that retract outward onto the boundary minus the sheets; these retract fiberwise even when the sectors are cyclically permuted. Thus $M\setminus X$ retracts onto $E\setminus F$, and deleting a thin open product collar of $F$ has the same connectivity as $E\setminus F$. Cutting $M_0$ along $F_0$ preserves connectivity: each capped solid torus cut along its one or three meridian disks is a union of disk-times-intervals, each attached to the cut-open $E$ along a nonempty annular strip. A collapse to the dual graph therefore gives a map from $M_0$ to a bouquet of $c_F$ circles, inducing a surjection on $\pi_1$: use paths in the connected cut complement to cross just the designated face. The mod-three character factors through this map and takes every oriented loop of the bouquet to $1$. In particular $\widetilde M_0$ is connected. On the corresponding covers the map still induces a surjection on $\pi_1$ (lift preimages of elements of the kernel), and hence on $H_1$ as a deck module. The cover of the graph is connected with cellular modules $\mathbb C[C_3]^{c_F}$ in degree one and $\mathbb C[C_3]$ in degree zero. Consequently the trivial, $\omega$, and $\bar\omega$ eigenspace dimensions of $H_1(\widetilde M_0;\mathbb C)$ are at least $c_F,c_F-1,c_F-1$, respectively, where $\omega=\exp(2\pi i/3)$.

## 2. Removing genus from the caps, and the incoming eta invariant

For a smooth oriented compact four-manifold $B$ with a finite-order orientation-preserving action and boundary, $\operatorname{Sign}(g,B)$ is the difference of the traces on positive and negative summands of the real intersection form after quotienting its radical. In an order-three action, if the associated Hermitian signatures on the complex $1,\omega,\bar\omega$ eigenspaces are $u,v,v$, then $\operatorname{Sign}(g,B)=u-v$. This follows from complex conjugacy of the nonreal spaces and $\omega+\bar\omega=-1$. We use the boundary equivariant signature theorem in [Michael F. Atiyah, Vijay K. Patodi and Isadore M. Singer, *Spectral asymmetry and Riemannian geometry II*, §2, p. 413, after (2-16)](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/aps002.pdf#page=9). The group acts by orientation-preserving isometries for an invariant metric taken to be a product on the boundary collars, and its action on the boundary is free. The formula uses the spectral eta value of the odd signature operator on even forms, with zero eigenvalues omitted. In this normalization $\operatorname{Sign}(g,B)$ equals the sum of local fixed-set contributions minus $\eta_g(\partial B)$. A fixed point of rotation angles $\theta_1,\theta_2$ on two oriented planes has term of magnitude $|\cot(\theta_1/2)\cot(\theta_2/2)|$, with the product sign fixed by the tangent orientation. In the complex orientation the contribution is $-\cot(\theta_1/2)\cot(\theta_2/2)$, as follows from the rotation factors in [Nima Anvari, *Extending smooth cyclic group actions on the Poincaré homology sphere*, §4, (4-1)–(4-2)](https://msp.org/pjm/2016/282-1/pjm-v282-n1-p02-s.pdf#page=14). If the action has no fixed points the local sum is zero. The invariant for a **free boundary element** does not depend on the invariant metric: apply the formula to the free cylinder interpolating between two metrics; its intersection form is zero. This permits using the lens metric below and choosing product collars on traces.

On the capped sheet of genus $g_i$ choose $g_i$ disjoint curves forming a cut system (compressing on all these curves gives one sphere). Attach surface-framed 2-handles on the curves on $M_0\times\{1\}$. They have intersection zero with $F_0$, so the character extends and the cover of this cobordism is free, with $G$ orbits of three 2-handles. In the outgoing boundary $M_1$ the sheets are compressed to $c_F$ disjoint spheres. Here are the local identifications used: on a 2-handle attached with the surface framing, the surface annulus is $S^1\times[-1,1]$ along a diameter of the normal disk; in the outgoing solid torus it is replaced by $D^2\times\{-1,1\}$. After cutting along the sheets this attaches a three-dimensional 2-handle on each side of its annulus, so the cut-open complement remains connected. The trace of the surfaces (attach $D^2\times[-1,1]$ to $F_0\times I$) is an oriented codimension-one bordism, so the outgoing character is intersection with these spheres modulo three. Equivalently the dual loops persist through the surgeries and the character is zero on the cut complement.

Capping the $2c_F$ boundary spheres of the connected cut-open complement gives a closed oriented $Y_0$, with $M_1\cong Y_0\#^{c_F}(S^2\times S^1)$. This is the connected-sum description obtained by replacing each pair of caps by a tube. The character is zero on $Y_0$ and sends each sphere-crossing loop to $1$. Bound $Y_0$ by any oriented compact connected 4-manifold (for example use its surgery description in $S^3$); attach $c_F$ 4-dimensional 1-handles to this bounding manifold to bound $M_1$. The character extends, trivially on that first piece and by the designated residues on the added handles. Its cover is a free equivariant filling of $\widetilde M_1$: it consists of three copies of the filling of $Y_0$ joined by lifted 1-handles. The intersection form is the direct sum of the forms of the three copies (absolute $H_2$ is their direct sum and cycles can stay in their pieces), so its equivariant signature at $g$ is zero. By the boundary theorem $\eta_g(\widetilde M_1)=0$.

For the free compression cobordism, $H_2(\mathrm{trace},\widetilde M_0;\mathbb C)$ is the direct sum of $G$ regular modules, since it consists of the relative 2-handles and no other relative handles. The image of $H_2(\widetilde M_0;\mathbb C)$ in absolute $H_2$ lies in the radical of the intersection form (by the absolute-to-relative map for the full boundary). Thus the dimension of the nondegenerate form in each eigenspace is at most $G$. The trace formula $u-v$ yields $|\operatorname{Sign}(g,\mathrm{trace})|\le2G$. The action has no fixed points. Comparing its two ends using the boundary theorem gives

$$ |\eta_g(\widetilde M_0)|\le 2G. \tag{3}$$


## 3. The trace back to $M$

On each torus use a meridian-longitude basis $(\alpha,\lambda)$ for the $\alpha$-filling. Orient the unoriented slope $\mu$ so it is $a\alpha+d\lambda$ with $d=\Delta(\mu,\alpha)$. Here $d=1$ for a straight circle and $d=3$ for a twisted circle. Since $|\varphi(\mu)|=3$ and $\varphi(\alpha)=0$, $\varphi(\lambda)=\pm3/d$. For a straight circle its whole peripheral subgroup has trivial mod-three character, and the core in $M_0$ has three degree-one lifts. The slope change in the cover is an integral surgery on each lift, made by three 2-handles permuted cyclically; there is no fixed point in these handles.

For a twisted circle the cover of the solid torus is connected, of degree three along its core, and a covering basis projects to $(\alpha,3\lambda)$. Thus $\widetilde\mu=a\widetilde\alpha+\widetilde\lambda$ is an integral surgery slope, and $3\nmid a$ by primitivity downstairs. To see the action across its single handle explicitly, choose product coordinates $(z,w)\in S^1\times D^2$ in the covering torus compatible with that basis, with deck action $(z,w)\mapsto (\omega^\epsilon z,w)$ for $\epsilon=1$ or $-1$. Attach by $(z,w)\mapsto (z,z^a w)$ from the attaching solid torus of the handle. In the handle coordinates the deck transformation is $(z,w)\mapsto(\omega^\epsilon z,\omega^{-\epsilon a}w)$, and the same formula extends over $D^2\times D^2$. It has one isolated fixed point, both rotations nontrivial, with absolute local term $1/3$. The outgoing solid torus $D^2\times S^1$ has free action, and its disks $D^2\times\{w_0\}$ are permuted in triples because $3\nmid a$. The quotient is a solid torus (a disk bundle over a circle with rotation monodromy), and each such disk maps homeomorphically to a meridian disk. Its boundary in the covering torus is $a\widetilde\alpha+\widetilde\lambda$, which maps to $a\alpha+3\lambda=\mu$. In both straight and twisted cases this constructs the cyclic cover of the $\mu$-filling extending the cover of $E$, i.e. precisely $\widetilde M$. It constructs a **smooth equivariant cobordism** $B$ upstairs, not an assumed smooth branched quotient downstairs.

With complex coefficients the relative group $H_2(B,\widetilde M_0)$ is $r$ trivial modules and $s$ regular modules: rotations preserve the orientation of each invariant core disk, and in the permuted orbits one can use transported orientations. Read the cobordism backwards as a 2-handle trace; $H_1(\widetilde M)\to H_1(B)$ is onto, so $H_1(B)=0$. The sequence of the pair at the incoming end gives the short exact sequence

$$
 0\longrightarrow H_2(B)/\operatorname{im}H_2(\widetilde M_0)
 \longrightarrow H_2(B,\widetilde M_0)
 \longrightarrow H_1(\widetilde M_0)\longrightarrow0.
$$

The quotient on the left is the nondegenerate intersection space: the radical is the image of the full boundary by Poincaré–Lefschetz duality, and $H_2(\widetilde M;\mathbb C)=0$. By the graph calculation in §1 its $1,\omega,\bar\omega$ dimensions are at most $r+s-c_F,s-c_F+1,s-c_F+1$. Taking the difference of the two signatures gives

$$ |\operatorname{Sign}(g,B)|\le r+2s-2c_F+1.\tag{4}$$

The $r$ fixed points contribute at most $r/3$ in total absolute value. Using (3)–(4) in the signature theorem therefore gives

$$
 |\eta_g(\widetilde M)|\le 2G+\tfrac43r+2s-2c_F+1=-\chi(X)+r/3-s+1.
$$

By (2), $-\chi(X)\ge 2G+r+s-2$, so the right-hand side is at most $\tfrac43(-\chi(X))+\tfrac53-\tfrac23G-\tfrac43s$. Dropping the last two terms gives (1).

## 4. Exact lens evaluation

Present $L(3n,q)$ as the quotient of $S^3\subset\mathbb C^2$ by $h(z_1,z_2)=(e^{2\pi i/(3n)}z_1,e^{2\pi iq/(3n)}z_2)$. This is the usual lens convention up to the harmless orientation and parameter inversion conventions. For its three-fold cover the quotient subgroup is $\langle h^3\rangle$ of order $n$. On the odd signature operator the trace at the deck element $g$ induced by $h$ is the trace upstairs at $h$ after projection to $\langle h^3\rangle$-invariants, i.e. the average of the traces at $h^{1+3j}$ for $0\le j<n$. This averaging works on each eigenvalue, hence on the eta function by analytic continuation. The equivariant eta of $S^3$ at such a rotation is the single fixed-point term of the standard ball (zero signature). Therefore, with the sphere orientation, the eta value is

$$ -\frac1n\sum_{j=0}^{n-1}\cot\left(\pi\frac{1+3j}{3n}\right)\cot\left(\pi q\frac{1+3j}{3n}\right). \tag{5}$$

The inverse generator gives the same product by negating both angles. Put $y=\pi/(3n)$ and $q=2$. The identity $\cot v\cot(2v)=(\csc^2 v-2)/2$ and the differentiated product formula for $\sin(ny)$ give

$$ \sum_{j=0}^{n-1}\csc^2(y+j\pi/n)=n^2\csc^2(ny)=4n^2/3.$$

None of the angle denominators vanishes for $n$ odd. Thus $|\eta_g(\widetilde M)|=2n/3-1$ for odd $n\ge5$. Applying (1) gives $-\chi(X)\ge(n-4)/2$, and integrality improves this to $-\chi(X)\ge(n-3)/2$ for odd $n$. Hence $\chi_3(x)\le(3-n)/2$. At the control $L(21,2)$ this is $\chi_3\le-2$; the proof does not require the campaign's previous pants, surgery, or hyperbolicity reductions. As an exact check on the normalization, at $q=1$ the magnitude for $n\ge1$ is $4n/3-1$, yielding the previously known bound $\chi_3\le2-n$ (Hobkirk, Thm. 4.21).

## 5. Transfer of the combinatorial triangulation bound

In the following, all references to §§3.2–3.6 and numbered inequalities/lemmas are to [Hobkirk–Spreer v1](https://arxiv.org/abs/2611.41185v1). We do **not** apply their Theorem 1.1 at another value of $q$. For the lens spaces in Theorem 1 we use

$$c(L(3n,2))\ge 3-3\chi_3(x)\qquad(n\ge5\text{ odd},\ x\ne0).\tag{6}$$

For clarity, here is the domain audit of their proof giving (6).

* The minimal triangulation is one-vertex and 0-efficient by [Jaco–Rubinstein, Thm. 6.1](https://arxiv.org/abs/math/0207158), as used in §3.2; the lens spaces here are irreducible and outside the exceptions. Use the canonical folded surface $X$ dual to $x$ for this triangulation. It is nonseparating (Lemma 2.4) and connected (Hobkirk, Lemma 4.8, since $H_2(M;\mathbb F_3)$ has dimension one).
* The identities in the proof of Proposition 3.1, equations (4)–(5) and the ensuing substitution, come from the four local tetrahedron types and the one-vertex Euler count. In this setting they again give $t=\sum_{\phi(e)=0}s(e)-3e_0+3-3\chi(X)$, where $e_0$ counts the zero-valued edges. **Stop before** the last substitution of $2-n$ for $\chi_3$. Inequality (3) gives $t\ge3-3\chi_3(x)$. The disc compressions of Lemma 3.2 use only the all-quadrilateral type-1 edge stars, orientability/coorientation and the single vertex, and so give $\chi_3(x)-\chi(X)\ge|A|$ here. Lemma 3.3 is algebra: the nonnegative surplus (10) implies (3).
* Lemma 3.4 explicitly works for the irreducible 0-efficient mod-three setting, outside its indicated exceptions. None of the degree-one/two or small-model exceptional manifolds in its proof is $L(p,q)$ of order divisible by 3 and $p\ge6$. The succeeding (4–4) moves reducing the number of zero-valued edges use the octahedron models and retain the same manifold and tetrahedron count; choose the resulting minimum triangulation. Lemma 3.5 is counting in the type-3 subtriangulation with those models removed, with no lens-parameter hypothesis.
* Lemma 3.6 is written for $q=1$. Its proof uses the one vertex, the fact that the ambient vertex link is $S^2$, the lower bound of three on edge degrees, and that every closed orientable surface separates in a lens space ($H_2(L(p,q);\mathbb Z)=0$). Every component of the truncated boundary meets a true boundary triangle: a vertex-link piece has nonempty boundary attached there. Push one component into the interior of the block. The collar from that component to a boundary triangle, and a path from another boundary component into the rest of the block, reach opposite local sides of the pushed-in surface. At each triangle the adjacent type-2 tetrahedron contains part of the fold. Such paths extend into those tetrahedra without crossing the pushed-in surface. Its embedding in the ambient lens space and separation would put the connected canonical fold on both sides, a contradiction. The same argument proves all its assertions for these $L(p,q)$. Proposition 3.7 uses these block properties, the face/edge counts and the two-triangle sphere boundary cases; no second lens-specific hypothesis enters. The observation that a certain block is a ball uses irreducibility, also valid here and not needed for their finite-case argument. The single-tetrahedron block $S(1,2,3)$ gives (17) by the same local count. Thus the §3.6 summation proving nonnegative surplus goes through and proves (6).

With $p=3n$ and $q=2$, the positive continued fraction $p/q=[(3n-1)/2,2]$ gives the layered upper bound $c\le(3n-3)/2$ (Jaco–Rubinstein–Tillmann, §2.5 and the paragraph after Conjecture 4). With (6) and the Euler upper bound from §4, $c\ge(3n-3)/2$. Equality in these two inequalities also gives the reverse Euler bound, without needing a formula for the canonical layered surfaces: $\chi_3(x)\ge1-c/3=(3-n)/2$. The reasoning works for each nonzero $x$ (also exchanged by reversal of the sheet orientations). This proves Theorem 1.

## Credits and license

OpenAI gpt-6.2-sol high assisted the derivation, code and draft. Codex (GPT-6) performed the independent review and prepared this edition. The author takes responsibility for the published content.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
