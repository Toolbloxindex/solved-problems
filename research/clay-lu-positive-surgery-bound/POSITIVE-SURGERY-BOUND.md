# Non-left-orderability for slopes $r_1\ge 2n+1,\ r_2\ge 2$ on the Clay–Lu links

Internal manuscript for Tomás Correia (Independent researcher, www.tomdco.com) · 5 December 2026 UTC · v0.1

## Abstract

Let $\mathbb L_n$ be the link in Figure 1 of Clay and Lu, with the torus-knot component listed first. For every integer $n\ge1$ and finite rational slopes $r_1\ge2n+1$ and $r_2\ge2$, the fundamental group of $(r_1,r_2)$-surgery on $\mathbb L_n$ is non-left-orderable. Clay and Lu established the open rectangle $r_1>2n+2,\ r_2>2$. The proof combines their cofinality criterion with a free-word calculation that expresses a product of two conjugates of the threshold peripheral word as a product of conjugates of the torus-knot meridian. A central element handles $r_2=2$. The proof has machine review and exact word checks.

## 1. Result and prior work

Boyer, Gordon and Watson conjectured that an irreducible rational homology 3-sphere is an L-space exactly when its fundamental group is non-left-orderable. Ding, Li and Wu proved that integer fillings on these links in the region $r_1\ge2n+1,\ r_2\ge1$ are L-spaces, with the component order reversed in their notation. Clay and Lu proved non-left-orderability for $r_1>2n+2,\ r_2>2$ in Theorem 1.1 and identified $r_1\ge2n+1,\ r_2\ge1$ as the predicted region. Lu restated the same bound and prediction in his 2026 thesis, Theorem 6.1.7 and Remark 6.1.8. [BGW, Conjecture 3](https://arxiv.org/abs/1107.5016v1) · [DLW, Lemma 3.8](https://arxiv.org/html/2111.02151v3#S3.SS2) · [CL, §1](https://arxiv.org/html/2505.01564v1#S1) · [Lu, Chapter 6](https://mspace.lib.umanitoba.ca/server/api/core/bitstreams/8aca54a0-cf6b-480e-a034-f5670c7ae88b/content#page=95)

**Theorem 1.** Let $n\ge1$, and use the framed peripheral systems $(m,l)$ for the $T(2,2n+1)$ component and $(\mu,\lambda)$ for the unknotted component from Clay–Lu §4.1. If $r_1,r_2\in\mathbb Q$ satisfy $r_1\ge 2n+1,\ r_2\ge 2$, then
$$
\pi_1\bigl(S^3_{r_1,r_2}(\mathbb L_n)\bigr)
$$
is non-left-orderable. In particular, $\mathbb L_1$ has non-left-orderable fillings throughout $[3,\infty)\times[2,\infty)$ in those coordinates.

## 2. Peripheral words

Let $G=\pi_1(M_n)$ for the link exterior $M_n$. The generators $a,b$ and peripheral pairs are those in Clay–Lu §4.1 after the longitude framing correction. Set $x=m=b^{-1}a$, $y=bxb^{-1}=ab^{-1}$, $z=b^{-1}xb=b^{-2}ab$, and $t=byb^{-1}$. The peripheral word formulas there and the expansion in the proof of Lemma 4.4 give
$$
m^{4n+2}l=(yx)^n y(zx)^n z,\qquad
m^{4n+3}l=a(\mu^2\lambda)^{-1}b. \tag{1}
$$
For the second identity, invert their formula
$\mu^2\lambda=ba^{-2}(b^2a^{-2})^n b^3(a^{-2}b^2)^n$
and multiply by $a$ and $b$. This gives their displayed word for $m^{4n+3}l$. [CL, §4.1 and Lemma 4.4](https://arxiv.org/html/2505.01564v1#S4.SS1)

**Lemma 2.** For $v=m^{2n+1}l$, a product of two conjugates of $v$ is a product of $4n+2$ conjugates of $m$.

**Proof.** By (1), $v=x^{-(2n+1)}(yx)^n y(zx)^n z$, and $bvb^{-1}=y^{-(2n+1)}(ty)^n t(xy)^n x$. Form
$$
W=(x^nvx^{-n})(bvb^{-1})
=x^{-(n+1)}(yx)^n y(zx)^n z\,x^{-n}y^{-(2n+1)}(ty)^n t(xy)^n x .
$$
Delete the $y$'s in $(yx)^n$, the $z$'s in $(zx)^n z$, the $t$'s in $(ty)^n t$, and the $x$'s in $(xy)^n$. The retained word is
$$
x^{-(n+1)}x^n y x^n x^{-n}y^{-(2n+1)}y^n y^n x=1.
$$
At each deletion, writing the current word as $A d B$ with the deleted letter $d$ factors it as $(A d A^{-1})(A B)$. Iterating yields exactly $n+(n+1)+(n+1)+n=4n+2$ conjugates of $x,y,z,t$, each of which is a conjugate of $m$. $\square$

## 3. Proof of Theorem 1

Write $r_i=p_i/q_i$ in lowest terms with $q_i>0$. Let $Q$ be the filled group and use the same letters for images in $Q$ where the group is clear. The link has linking number zero. Consequently $H_1(Q;\mathbb Z)$ has independent meridional generators of orders $p_1$ and $p_2$. Here $p_1,p_2>1$, so both meridians survive in $Q$. If $Q$ had a left-ordering it would be torsion-free. The peripheral images would then be infinite cyclic, since each is a nontrivial image of $\mathbb Z^2$ modulo the corresponding primitive filling slope. In particular, $m^{p_1}l^{q_1}=1$ in $Q$.

**Case $r_2>2$.** Lift a hypothetical left-ordering of $Q$ to $G$ by the lexicographic construction in the first case of Clay–Lu’s Theorem 3.4. The construction applies because the link is hyperbolic, both peripheral images in $Q$ are nontrivial, and each meridian also survives its individual filling, since its image in $Q$ survives. The resulting order detects both slopes under every conjugation. Corollary 4.3(2) makes the first peripheral subgroup cofinal in this order on $G$. Its image is therefore cofinal in $Q$. Since the peripheral image is infinite cyclic and $m$ represents a nonzero power of its generator, $m$ is cofinal in $Q$. [CL, Theorem 3.4](https://arxiv.org/html/2505.01564v1#S3) · [CL, Corollary 4.3(2)](https://arxiv.org/html/2505.01564v1#S4.SS1)

**Case $r_2=2$.** Here $\mu^2\lambda=1$. By (1), $m^{4n+3}l=ab$ in $Q$. As $bm=a$, this gives $c=m^{4n+4}l=a^2$. The element $c$ commutes with $m$ and with $a$, and these generate $Q$. Thus $c$ is central. Put $k=(4n+4)q_1-p_1$, so $c^{q_1}=m^k$. If $k=0$, torsion-freeness would force $c=a=1$. Then $Q$ would be cyclic with nonzero finite abelianization, contradicting torsion-freeness.

If $k\ne0$, then $c\ne1$ because $m\ne1$. Reverse the hypothetical order if needed to make $c$ positive. Both $a$ and $m$ are bounded above and below by powers of $c$, by the identities $a^2=c$ and $m^k=c^{q_1}$ and the monotonicity of powers in a left order. The elements bounded by central powers form a subgroup. For example, if $c^{-i}\le g\le c^i$ and $c^{-j}\le h\le c^j$, left invariance and centrality give $c^{-i-j}\le gh\le c^{i+j}$, and the same bounds as for $g$ follow for $g^{-1}$ by left multiplying the bounds for $g$ by $g^{-1}$ and commuting powers of $c$. Since $a,m$ generate $Q$, the powers of $c$ are cofinal. The identity $m^k=c^{q_1}$ then makes $m$ cofinal.

In either case where a left order still exists, reverse it if needed to make $m>1$. Positive cofinal elements are closed under products and conjugation, and a positive power is cofinal exactly when its base is cofinal. In the first peripheral subgroup of $Q$, commutation gives
$$
v^{q_1}=m^{(2n+1)q_1-p_1}.
$$
If $r_1=2n+1$, torsion-freeness gives $v=1$. If $r_1>2n+1$, then $v^{-1}$ is positive and cofinal, by the displayed power relation. By Lemma 2, the image of $W$ in $Q$ is positive, as a nonempty product of conjugates of $m$. Its expression as a product of two conjugates of $v$ gives $W=1$ in the equality case and $W<1$ in the strict case. This contradiction proves the theorem. $\square$ [CL, cofinality facts in Lemma 4.4 and Theorem 4.7](https://arxiv.org/html/2505.01564v1#S4)

## 4. Verification, scope and AI use

The proof is symbolic in $n$. The companion Python replay checks the printed peripheral words against the algebra used in (1), checks their abelianization and meridian basis, and expands the deletion factorization in the free group. It covers $0\le n\le128$ as an exact arithmetic audit of the formulas. See the [replay code](code/stage3_words.py) and [run log](data/stage3/word-audit.txt).

The topology inputs are Clay–Lu’s framed peripheral system, lexicographic lifting and cofinality criterion. The argument establishes non-left-orderability. It leaves $1<r_2<2$ in the predicted region open in this manuscript. At $r_2=1$, Ding–Li–Wu’s blowdown identifies the fillings with surgeries on $T(2,2n+3)$ in $S^3$. For $r_1\ge 2n+1$ these are L-spaces by the L-space knot surgery interval. Moser’s classification makes these Seifert fibered apart from the connected sum of two lens spaces at $r_1=4n+6$. Boyer–Gordon–Watson’s Theorem 4 applies to the irreducible Seifert fibered L-spaces, and the lens space summands supply nontrivial torsion at the connected-sum slope. Theorem 1 concerns the filled groups across its whole stated region, including exceptional fillings. [DLW, Lemma 3.8](https://arxiv.org/html/2111.02151v3#S3.SS2) · [CL, §1](https://arxiv.org/html/2505.01564v1#S1) · [Moser, Propositions 3.1 and 4](https://doi.org/10.2140/pjm.1971.38.737) · [BGW, Theorem 4](https://arxiv.org/abs/1107.5016v1)

**Claim status.** Written proof with same-session machine review of the algebra and citations. Human expert review and Lean verification are pending.

**AI use.** OpenAI Codex (GPT-6.2) conducted the literature review, found the word deletion, generalized it from $n=1$, developed the endpoint argument, wrote the exact algebra audit and drafted this internal manuscript.

## References

- [BGW] Steven Boyer, Cameron McA. Gordon and Liam Watson. “On L-spaces and left-orderable fundamental groups.” *Mathematische Annalen* 356 (2013), 1213–1245. [arXiv:1107.5016v1](https://arxiv.org/abs/1107.5016v1)
- [CL] Adam Clay and Junyu Lu. “Order-detection and non-left-orderable surgeries on links.” 2025, forthcoming in *Pacific Journal of Mathematics*. [arXiv:2505.01564v1](https://arxiv.org/abs/2505.01564v1) · [Journal listing](https://msp.org/soon/coming.php?jpath=pjm)
- [DLW] Fan Ding, Youlin Li and Zhongtao Wu. “Nonexistence and existence of fillable contact structures on 3-manifolds.” 2021, revised 2025. [arXiv:2111.02151v3](https://arxiv.org/abs/2111.02151v3)
- [Lu] Junyu Lu. *Order Detection and Left-orderability of 3-Manifold Groups*. PhD thesis, University of Manitoba, 2026. [Repository copy](https://mspace.lib.umanitoba.ca/server/api/core/bitstreams/8aca54a0-cf6b-480e-a034-f5670c7ae88b/content)
- Louise Moser. “Elementary surgery along a torus knot.” *Pacific Journal of Mathematics* 38 (1971), 737–745. [DOI](https://doi.org/10.2140/pjm.1971.38.737)
