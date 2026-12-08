# Schur positivity of two-input Macdonald cumulants

Tomás Correia · Independent researcher · 8 December 2026 · Version 1.0

## Abstract

We construct a finite-dimensional bigraded symmetric-group representation whose Frobenius series is the normalized Macdonald cumulant of two arbitrary partitions. This proves the order-two case of Dołęga’s higher-order Macdonald positivity conjecture. The representation is a cokernel associated with a one-parameter collision of two monomial subschemes in the Hilbert scheme of points in the plane.

## 1. Introduction

Haiman identified the ordinary modified Macdonald polynomial with the bigraded Frobenius series of a fiber of the Procesi bundle. Dołęga’s higher-order positivity conjecture replaces this polynomial by a cumulant built using entrywise addition of partitions and ordinary multiplication of symmetric functions. Dołęga proved polynomiality and positivity of the hook-indexed Schur coefficients, and Dołęga and Kowalski related the full conjecture to LLT cumulants. Haglund and Tewari proved positivity when all input partitions have one row. The geometric contribution here is a Procesi-algebra cokernel for two arbitrary inputs. Khoroshkin and Makedonskyi’s fusion theorem of 5 October 2026 also implies two-input positivity by the filtration comparison in Section 4. Sra’s related comparison, released on 26 October 2026, implies the equal-input case. The conjecture for unrestricted tuples of three or more inputs remains open. [Khoroshkin and Makedonskyi, Theorem A(v)](https://arxiv.org/pdf/2610.07461v1#page=5) · [Sra, Theorem 1.2](https://hexagonmath.org/pdf/2610.00722v1#page=4) [Haiman, Theorem 3.2](https://math.berkeley.edu/~mhaiman/ftp/nfact/polygraph-jams.pdf) · [Dołęga, Theorem 1.5 and Conjecture 1.6](https://arxiv.org/pdf/1609.09686v2#page=4) · [Dołęga, Theorem 6.1](https://arxiv.org/pdf/1707.02656v2#page=18) · [Dołęga and Kowalski, Theorems 2.9–2.10](https://arxiv.org/pdf/2112.12676v2#page=11) · [Haglund and Tewari, Corollary 7.4](https://arxiv.org/pdf/2609.29957v1#page=25)

**Theorem 1.** Let $\lambda,\nu$ be partitions and write $\lambda+\nu$ for their entrywise sum, with zeros appended as needed. There is a finite-dimensional $\mathbb Z_{\ge0}^2$-graded $S_{|\lambda|+|\nu|}$-module $M_{\lambda,\nu}$ with bigraded Frobenius series

$$
\operatorname{Frob}_{q,t} M_{\lambda,\nu}
=\frac{\widetilde H_{\lambda+\nu}(X;q,t)-\widetilde H_\lambda(X;q,t)\widetilde H_\nu(X;q,t)}{q-1}.
$$

Consequently every $K_{\mu;\lambda,\nu}^{(q,t)}$ of Dołęga’s Conjecture 1.6 belongs to $\mathbb Z_{\ge0}[q,t]$.

We place the two monomial subschemes at separate positions on the horizontal axis and bring them together. The central fiber of the family is the monomial subscheme of shape $\lambda+\nu$. Over the punctured line the Procesi algebra decomposes according to which labels go to which point. The comparison with the algebra obtained by keeping those label assignments separate extends over the collision. Its cokernel has the asserted character.

## 2. The Procesi algebra of a separated union

Work over $\mathbb C$. Write $H_n=\operatorname{Hilb}^n(\mathbb A^2)$ and let $B_n$ be its tautological rank-$n$ algebra. Let $P_n$ be the direct image of the structure sheaf of the isospectral Hilbert scheme under its finite projection to $H_n$. We use two facts of Haiman. First, $P_n$ is the quotient of $B_n^{\otimes n}$ by the radical of the bilinear pairing

$$
(a,b)\longmapsto \operatorname{alt}(ab)\in\bigwedge^n B_n,
$$

where $\operatorname{alt}(b_1\otimes\cdots\otimes b_n)=b_1\wedge\cdots\wedge b_n$ up to a nonzero constant. The pairing induced on $P_n$ is perfect, and $P_n$ is locally free of rank $n!$. Second, at the monomial ideal of a partition $\alpha$ the fiber, denoted $R_\alpha$, has Frobenius series $\widetilde H_\alpha$. We use coordinates $(u,v)$ of degrees $(1,0)$ and $(0,1)$, respectively. These are Haiman’s $(y,x)$, so $q$ records $u$-degree and the monomial basis of the tautological fiber is $u^i v^j$ for $0\le i<\alpha_{j+1}$. [Haiman, Propositions 3.7.2–3.7.4, Theorems 3.1–3.2 and equation (14)](https://math.berkeley.edu/~mhaiman/ftp/nfact/polygraph-jams.pdf)

The radical description holds after arbitrary base change. Indeed, the surjection $B_n^{\otimes n}\to P_n$ splits locally as a map of modules since its target is locally free. After any pullback the map is still a surjection, and the factorization of the pairing through the pullback of a perfect pairing identifies its radical with the kernel of that surjection.

**Lemma 2.** Suppose a family of length $n=a+b$ subschemes over a base $T$ splits as a disjoint union of length $a$ and $b$ families with tautological algebras $D_1$ and $D_2$. The pullback of $P_n$ is the product over the $a$-subsets $L\subseteq\{1,\ldots,n\}$ of the tensor products of the two smaller pulled-back Procesi algebras, with label sets $L$ and $L^c$. The component map sends each labeled coordinate to that coordinate of its assigned family.

*Proof.* The tautological algebra is $D_1\times D_2$. Its $n$-fold tensor power is a product indexed by all subsets $L$ of labels assigned to $D_1$, with component $D_1^{\otimes |L|}\otimes D_2^{\otimes(n-|L|)}$ in the corresponding label positions. Distinct components multiply to zero, so they are orthogonal. If $|L|\ne a$, then either more than $a$ factors of $D_1$ or more than $b$ factors of $D_2$ enter the wedge. The entire component lies in the radical. If $|L|=a$, then after shuffling the slots, the wedge map into $\bigwedge^a D_1\otimes\bigwedge^b D_2$ is the tensor product of the two wedge maps, up to a sign and a nonzero scalar. The induced form is therefore the tensor product of the two smaller perfect forms on the tensor product of the smaller Procesi algebras. The tensor product of the two quotient maps is surjective, so its kernel is exactly the radical on this component. Taking the quotient gives the stated product. Coordinate functions in a tensor slot restrict to the corresponding coordinates of its assigned factor. $\square$

## 3. Collision and the representation

Assume both partitions are nonempty, and set $a=|\lambda|$, $b=|\nu|$, and $n=a+b$. A pair with an empty partition has zero cumulant. Over $S=\mathbb C[z]$, give $z$ degree $(1,0)$ and set

$$
 g_j=u^{\lambda_{j+1}}(u-z)^{\nu_{j+1}},\qquad
 I=(v^j g_j:j\ge0)\subset S[u,v].
$$

Since $g_{j+1}$ divides $g_j$, the component of the ideal of $v$-degree $j$ is $(g_j) v^j$. The quotient in that degree is $S[u]/(g_j)$, with the free monomial basis obtained by stopping before $u^{\lambda_{j+1}+\nu_{j+1}}$. The whole quotient is free of rank $n$, so it defines a family over $\operatorname{Spec}S$ and a graded pullback algebra $A$ of $P_n$. Reducing modulo $z$ gives the monomial ideal for $\lambda+\nu$. Hence $A/zA=R_{\lambda+\nu}$. Over $S[z^{-1}]$, the ideals of the fixed $\lambda$-scheme at $(0,0)$ and the translated $\nu$-scheme at $(z,0)$ are comaximal. In each $v$-degree the intersection of their ideals has coefficient ideal $(u^{\lambda_{j+1}}(u-z)^{\nu_{j+1}})$, by coprimality. Thus the family there is their disjoint union.

Let $D$ be the product over the $a$-subsets of labels of copies of $S\otimes_{\mathbb C} R_\lambda\otimes_{\mathbb C} R_\nu$, each with the specified label sets. The symmetric group acts by relabeling, so as a graded module $D$ is obtained from $S$ and $\operatorname{Ind}_{S_a\times S_b}^{S_n}(R_\lambda\boxtimes R_\nu)$ by tensor product. The Procesi algebra $A$ is a quotient of the labeled coordinate ring $S[u_i,v_i:1\le i\le n]$. In each component of $D$, send $(u_i,v_i)$ to the local coordinates $(u_i,v_i)$ on the first factor or to $(u_i+z,v_i)$ on the second factor as prescribed by its labels. These maps are graded and together equivariant. Over $S[z^{-1}]$ they give precisely the isomorphism of Lemma 2. Here the algebra of the translated scheme is identified with that of the constant scheme by changing the coordinate $u$ to $u-z$. This change commutes with the tensor power, multiplication and wedge maps defining the Procesi algebra.

The coordinate map to $D$ vanishes on the defining ideal of $A$ after inverting $z$. The module $D$ is $S$-free, so the map already vanishes on that ideal over $S$. We obtain $A\to D$; its kernel vanishes since $A$ is $S$-flat and the map becomes an isomorphism after inverting $z$. Define $M_{\lambda,\nu}=D/A$. This module is finitely generated over $S$, and since it vanishes after localization it is killed by a power of $z$. It is finite-dimensional over $\mathbb C$ and its grading is nonnegative, inherited from $D$.

Multiplication by $z$ on $A$ is injective and has degree $(1,0)$. Therefore $(1-q)\operatorname{Frob}_{q,t} A=\operatorname{Frob}_{q,t}(A/zA)=\widetilde H_{\lambda+\nu}$. The multiplication of Frobenius characteristics under induction gives $(1-q)\operatorname{Frob}_{q,t} D=\widetilde H_\lambda\widetilde H_\nu$. Subtraction in the exact sequence $0\to A\to D\to M_{\lambda,\nu}\to0$ proves the stated formula.

To transfer the result to the original normalization, put $d(\alpha)=\sum_{j\ge0}j\alpha_{j+1}$. The defining identity is $J_\alpha[X;q,t]=t^{d(\alpha)}\widetilde H_\alpha[X(1-t);q,t^{-1}]$. Since $d(\lambda+\nu)=d(\lambda)+d(\nu)$, the original coefficient $K_{\mu;\lambda,\nu}^{(q,t)}$ is $t^{d(\lambda+\nu)}$ times the corresponding coefficient of $\operatorname{Frob}_{q,t}M_{\lambda,\nu}$ at $(q,t^{-1})$. This reverses the $t$-grading without changing signs. Dołęga’s polynomiality theorem gives polynomial exponents in the original normalization. Equivalently, the filling formula bounds the $t$-degree of each input by its $d$-value (the sum of leg plus one over cells with a cell below). The bound is preserved by multiplication, subtraction, and exact division by $q-1$. This proves the consequence for Conjecture 1.6. $\square$ [Haglund, Haiman and Loehr, equations (13), (60)](https://arxiv.org/abs/math/0409538) · [Dołęga, Theorem 1.5 and Conjecture 1.6](https://arxiv.org/pdf/1609.09686v2#page=4)

## 4. Deduction from the fusion theorem

Let $\dim V\ge n=|\lambda|+|\nu|$ and take $U_\alpha=GH^{gl}_\alpha$, the polynomial current-algebra module in §3.3 of Khoroshkin and Makedonskyi. It is generated by a vector of bidegree $(0,0)$ and has character $\widetilde H_\alpha$ by Proposition 3.31 and Corollary 3.32. Use their Theorem A(v), equivalently the fusion assertion in Theorem 6.19(iv), on the **transposed** diagrams with distinct shifts 0 and 1. Their displayed operation in the $y$-variable unions the rows. Interchanging $x,y$ in the defining diagram determinant and the current action transposes the diagrams, so fusion in the $x$-variable gives $U_{\lambda+\nu}$, since $(\lambda'\cup\nu')'=\lambda+\nu$. The character keeps the other grading. [Khoroshkin and Makedonskyi, Theorem A(v), p. 5](https://arxiv.org/pdf/2610.07461v1#page=5) · [Proposition 3.31 and Corollary 3.32, pp. 25–26](https://arxiv.org/pdf/2610.07461v1#page=25) · [Theorem 6.19(iv), p. 52](https://arxiv.org/pdf/2610.07461v1#page=52)

On the underlying tensor product $T=U_\lambda\otimes U_\nu$, let $F_i$ be the degree-$\le i$ fusion filtration in the shifted action, and let $G_i$ be the sum of spaces of intrinsic $x$-degree at most $i$. Both are $GL(V)$-stable and preserve the $y$-grading. In the shifted action $Yx^ay^b$ expands on each factor into terms proportional to $Yx^hy^b$ with $h\le a$, so raises intrinsic $x$-degree by at most $a$. The starting tensor has degree zero, giving $F_i\subseteq G_i$. The filtrations both exhaust $T$ by cyclicity at distinct shifts and finite dimension. Therefore $\bigoplus_i G_i/F_i$, with $i$ as $q$-degree and the inherited $y$-degree, is finite dimensional and has character

$$
\frac{\operatorname{ch}_{q,t}(\operatorname{gr}_G T)-\operatorname{ch}_{q,t}(\operatorname{gr}_F T)}{1-q}
=\frac{\widetilde H_\lambda\widetilde H_\nu-\widetilde H_{\lambda+\nu}}{1-q}.
$$

The dimension choice keeps all degree-$n$ Schur functions distinct. Each bidegree is a polynomial $GL(V)$-representation, so decomposing into Schur functors yields the corresponding bigraded $S_n$-representation by Schur–Weyl duality. The empty-input case is zero. The normalization calculation above then gives exactly Dołęga’s original coefficients. [Khoroshkin and Makedonskyi, §2.1, Lemma 4.9 and Definition 4.10](https://arxiv.org/pdf/2610.07461v1#page=32) · [Sra, related filtration comparison in the proof of Theorem 1.2](https://hexagonmath.org/pdf/2610.00722v1#page=4)

## Verification

Written proof with independent AI review and supplementary exact arithmetic checks. Human specialist review and Lean kernel verification remain pending. The initial arithmetic check verified 478 pairs and 512 triples of total size at most ten, including coefficient-by-coefficient checks by a separate direct filling calculation through total size five. The independent power-sum checker verified all 990 records at three modular specializations. The finite checks for triples apply through total size ten. [Replay instructions](REPLAY.md)

OpenAI Codex (8 December 2026) developed the proof, code and draft. A separate Codex session reviewed the argument and literature, derived the fusion proof, and wrote an independent checker. OpenAI Codex (GPT-6, 8 December 2026) prepared the paper and website text. The author takes responsibility for the content as published.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original verification code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
