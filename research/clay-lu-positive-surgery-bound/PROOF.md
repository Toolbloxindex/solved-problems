# Non-left-orderability of Clay–Lu fillings at finite rational slopes r₁ ≥ 2n+1 and r₂ ≥ 2 for n ≥ 1

**Theorem.** For every integer $n\ge1$, let $\mathbb L_n$ be Clay and Lu’s Figure 1 link, with the $T(2,2n+1)$ component first and the unknot second. Use the framed peripheral pairs $(m,l)$ and $(\mu,\lambda)$ of Clay–Lu §4.1. For all finite rational slopes $r_1\ge2n+1$ and $r_2\ge2$, the group $\pi_1(S^3_{r_1,r_2}(\mathbb L_n))$ is non-left-orderable.

## Source and scope

Clay and Lu (2 May 2025, Theorem 1.1) and Lu (2026, Theorem 6.1.7) proved the open rectangle r₁ > 2n+2 and r₂ > 2. Clay–Lu’s Lemma 4.4 also yields r₁ = 2n+2 for r₂ > 2. The strip r₁ ≥ 2n+1 and 1 < r₂ < 2 remains open in the Clay–Lu positive-slope prediction. [Clay–Lu, §1](https://arxiv.org/html/2505.01564v1#S1) · [Lu, Chapter 6](https://mspace.lib.umanitoba.ca/server/api/core/bitstreams/8aca54a0-cf6b-480e-a034-f5670c7ae88b/content#page=95)

At $r_2=1$, the Ding–Li–Wu blowdown gives surgery on $T(2,2n+3)$. For $r_1≥2n+1$, the positive torus knot’s L-space interval, Moser’s classification and Boyer–Gordon–Watson’s Theorem 4 give non-left-orderability in the Seifert cases. At $r_1=4n+6$, the lens space summands give nontrivial torsion.

## Proof

### Peripheral words
Let $G=\pi_1(M_n)$ for the link exterior $M_n$. The generators $a,b$ and peripheral pairs are those in Clay–Lu §4.1 after the longitude framing correction. Set $x=m=b^{-1}a$, $y=bxb^{-1}=ab^{-1}$, $z=b^{-1}xb=b^{-2}ab$, and $t=byb^{-1}$. The peripheral word formulas there and the expansion in the proof of Lemma 4.4 give
$$
m^{4n+2}l=(yx)^n y(zx)^n z,\qquad
m^{4n+3}l=a(\mu^2\lambda)^{-1}b.
$$
For the second displayed identity, invert their formula
$\mu^2\lambda=ba^{-2}(b^2a^{-2})^n b^3(a^{-2}b^2)^n$
and multiply by $a$ and $b$. This gives their displayed word for $m^{4n+3}l$. [CL, §4.1 and Lemma 4.4](https://arxiv.org/html/2505.01564v1#S4.SS1)

**Word lemma.** For $v=m^{2n+1}l$, a product of two conjugates of $v$ is a product of $4n+2$ conjugates of $m$.

**Proof.** By the first identity above, $v=x^{-(2n+1)}(yx)^n y(zx)^n z$, and $bvb^{-1}=y^{-(2n+1)}(ty)^n t(xy)^n x$. Form
$$
W=(x^nvx^{-n})(bvb^{-1})
=x^{-(n+1)}(yx)^n y(zx)^n z\,x^{-n}y^{-(2n+1)}(ty)^n t(xy)^n x .
$$
Delete the $y$'s in $(yx)^n$, the $z$'s in $(zx)^n z$, the $t$'s in $(ty)^n t$, and the $x$'s in $(xy)^n$. The retained word is
$$
x^{-(n+1)}x^n y x^n x^{-n}y^{-(2n+1)}y^n y^n x=1.
$$
At each deletion, writing the current word as $A d B$ with the deleted letter $d$ factors it as $(A d A^{-1})(A B)$. Iterating yields exactly $n+(n+1)+(n+1)+n=4n+2$ conjugates of $x,y,z,t$, each of which is a conjugate of $m$. $\square$

### The two second-slope cases

Write $r_i=p_i/q_i$ in lowest terms with $q_i>0$. Let $Q$ be the filled group and use the same letters for images in $Q$ where the group is clear. The link has linking number zero. Consequently $H_1(Q;\mathbb Z)$ has independent meridional generators of orders $p_1$ and $p_2$. Here $p_1,p_2>1$, so both meridians survive in $Q$. If $Q$ had a left-ordering it would be torsion-free. The peripheral images would then be infinite cyclic, since each is a nontrivial image of $\mathbb Z^2$ modulo the corresponding primitive filling slope. In particular, $m^{p_1}l^{q_1}=1$ in $Q$.

**Case $r_2>2$.** Lift a hypothetical left-ordering of $Q$ to $G$ by the lexicographic construction in the first case of Clay–Lu’s Theorem 3.4. The construction applies because the link is hyperbolic, both peripheral images in $Q$ are nontrivial, and each meridian also survives its individual filling, since its image in $Q$ survives. The resulting order detects both slopes under every conjugation. Corollary 4.3(2) makes the first peripheral subgroup cofinal in this order on $G$. Its image is therefore cofinal in $Q$. Since the peripheral image is infinite cyclic and $m$ represents a nonzero power of its generator, $m$ is cofinal in $Q$. [CL, Theorem 3.4](https://arxiv.org/html/2505.01564v1#S3) · [CL, Corollary 4.3(2)](https://arxiv.org/html/2505.01564v1#S4.SS1)

**Case $r_2=2$.** Here $\mu^2\lambda=1$. By the second identity above, $m^{4n+3}l=ab$ in $Q$. As $bm=a$, this gives $c=m^{4n+4}l=a^2$. The element $c$ commutes with $m$ and with $a$, and these generate $Q$. Thus $c$ is central. Put $k=(4n+4)q_1-p_1$, so $c^{q_1}=m^k$. If $k=0$, torsion-freeness would force $c=a=1$. Then $Q$ would be cyclic with nonzero finite abelianization, contradicting torsion-freeness.

If $k\ne0$, then $c\ne1$ because $m\ne1$. Reverse the hypothetical order if needed to make $c$ positive. Both $a$ and $m$ are bounded above and below by powers of $c$, by the identities $a^2=c$ and $m^k=c^{q_1}$ and the monotonicity of powers in a left order. The elements bounded by central powers form a subgroup. For example, if $c^{-i}\le g\le c^i$ and $c^{-j}\le h\le c^j$, left invariance and centrality give $c^{-i-j}\le gh\le c^{i+j}$, and the same bounds as for $g$ follow for $g^{-1}$ by left multiplying the bounds for $g$ by $g^{-1}$ and commuting powers of $c$. Since $a,m$ generate $Q$, the powers of $c$ are cofinal. The identity $m^k=c^{q_1}$ then makes $m$ cofinal.

In either case where a left order still exists, reverse it if needed to make $m>1$. Positive cofinal elements are closed under products and conjugation, and a positive power is cofinal exactly when its base is cofinal. In the first peripheral subgroup of $Q$, commutation gives
$$
v^{q_1}=m^{(2n+1)q_1-p_1}.
$$
If $r_1=2n+1$, torsion-freeness gives $v=1$. If $r_1>2n+1$, then $v^{-1}$ is positive and cofinal, by the displayed power relation. By the word lemma, the image of $W$ in $Q$ is positive, as a nonempty product of conjugates of $m$. Its expression as a product of two conjugates of $v$ gives $W=1$ in the equality case and $W<1$ in the strict case. This contradiction proves the theorem. $\square$ [CL, cofinality facts in Lemma 4.4 and Theorem 4.7](https://arxiv.org/html/2505.01564v1#S4)

## Credits and license

OpenAI Codex (GPT-6.2) found and generalized the word calculation, developed the endpoint argument and drafted the proof. A separate Codex session (GPT-6) reviewed it and implemented an independent audit. Codex (GPT-6 family) checked precedence and prepared this edition.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code and replay scripts [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## Verification

Written proof with independent AI review and finite exact word checks. Human expert review and Lean verification are pending. The proof is symbolic in $n$. The original Python replay checked 129 values and 33,282 conjugate factors. The independent replay checked 16 values and 192 slope pairs. The link presentation and general slope-detection theorems are cited inputs.

## References

- [Source and posers: Adam Clay and Junyu Lu, Order-detection and non-left-orderable surgeries on links (2025)](https://arxiv.org/html/2505.01564v1#S1) · [Junyu Lu, thesis (2026), §6.1](https://mspace.lib.umanitoba.ca/server/api/core/bitstreams/8aca54a0-cf6b-480e-a034-f5670c7ae88b/content#page=95).
- Written statement credit: Tomás Correia’s AI-assisted research.
- [Fan Ding, Youlin Li and Zhongtao Wu, Nonexistence and existence of fillable contact structures on 3-manifolds (2025 revision)](https://arxiv.org/abs/2111.02151v3).
- [Louise Moser, Elementary surgery along a torus knot (1971)](https://doi.org/10.2140/pjm.1971.38.737).
- [Steven Boyer, Cameron McA. Gordon and Liam Watson, On L-spaces and left-orderable fundamental groups (2013)](https://arxiv.org/abs/1107.5016v1).
