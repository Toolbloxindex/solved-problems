# Nonnegative coefficients of all multivariate q,t-Kostka polynomials

## Abstract

We realize every normalized modified Macdonald cumulant as the bigraded Frobenius series of a finite-dimensional symmetric-group representation. This proves Maciej Dołęga’s Conjecture 1.6 for the multivariate q,t-Kostka polynomials in the original integral-form normalization. The representation is the last cohomology of a complex of Procesi algebras indexed by chains of set partitions. Separation of supports gives exactness away from the full collision, and the length of the complex gives exactness in the earlier degrees. The written proof has received independent AI review.


## 1. Introduction

Macdonald’s positivity theorem, proved by Haiman, identifies the Schur coefficients of a modified Macdonald polynomial with multiplicities in a bigraded symmetric-group representation. In 2017 Dołęga asked whether the same positivity holds for cumulants formed by adding input partitions entrywise. Dołęga proved polynomiality and positivity of the hook-indexed Schur coefficients. Dołęga and Kowalski reduced the general question to positivity for a family of ribbon LLT cumulants. Kowalski proved the all-singleton case, and Haglund and Tewari proved positivity when all inputs are single rows. Our first edition treated two arbitrary inputs by a one-parameter collision. The two-input positivity also follows from Khoroshkin and Makedonskyi’s fusion theorem, and Sra’s fusion inequality implies the equal-input pair case. Dołęga explicitly asked for a geometric explanation of the positivity in his 2019 paper. [Haiman, Theorem 3.2](https://math.berkeley.edu/~mhaiman/ftp/nfact/polygraph-jams.pdf) · [Dołęga 2017, Theorem 1.5 and Conjecture 1.6](https://arxiv.org/pdf/1609.09686v2#page=4) · [Dołęga 2019, Theorem 6.1 and §8.1](https://arxiv.org/pdf/1707.02656v2) · [Dołęga and Kowalski, Theorems 2.9–2.10](https://arxiv.org/pdf/2112.12676v2#page=11) · [Kowalski, after Theorem 1](https://arxiv.org/pdf/2011.15080v2#page=3) · [Haglund and Tewari, Corollary 7.4](https://arxiv.org/pdf/2609.29957v1#page=25) · [Correia, Theorem 1](https://doi.org/10.5281/zenodo.24986683) · [Khoroshkin and Makedonskyi, Theorem A(v)](https://arxiv.org/pdf/2610.07461v1#page=5) · [Sra, Theorem 1.2 with $m=2$](https://hexagonmath.org/pdf/2610.00722v1#page=4)

Write $\Pi_r$ for the set partitions of $[r]=\{1,\ldots,r\}$, ordered by refinement, with greatest element $\hat 1$. For a block $B$ put $\lambda_B=\sum_{i\in B}\lambda_i$, with entrywise addition and zero padding, and let $n=\sum_i|\lambda_i|$. The Möbius number $\mu(\pi,\hat 1)$ is $(-1)^{|\pi|-1}(|\pi|-1)!$, where $|\pi|$ counts blocks. All Frobenius series below record the two degrees in $q,t$, in that order. [Dołęga 2017, §2.1](https://arxiv.org/pdf/1609.09686v2#page=6)

**Theorem 1.** For every $r\ge 1$ and every tuple of partitions $\lambda_1,\ldots,\lambda_r$, there is a finite-dimensional, nonnegatively bigraded $S_n$-module $M$ with

$$
\operatorname{Frob}_{q,t} M
=\frac{1}{(q-1)^{r-1}}
\sum_{\pi\in\Pi_r}\mu(\pi,\hat 1)\prod_{B\in\pi}\widetilde H_{\lambda_B}(X;q,t).
\tag{1}
$$

**Corollary 2.** For every $r\ge1$, every tuple of partitions $\lambda_1,\ldots,\lambda_r$, and every partition $\nu$, the multivariate $q,t$-Kostka polynomial $K^{(q,t)}_{\nu;\lambda_1,\ldots,\lambda_r}$ of Dołęga’s Conjecture 1.6 belongs to $\mathbb Z_{\ge0}[q,t]$.

Each block of a set partition defines a family of monomial subschemes moving along one axis. Their labels determine how to assemble the block algebras into one module for each set partition. Along any partial collision, the algebras split according to the positions that remain distinct. This splitting contracts the localized complex. The base has $r-1$ parameters, and the complex has length $r-1$. A depth argument then identifies its Euler characteristic with one actual module. For $r=2$, the complex is the two-input cokernel from the first edition.

## 2. Procesi algebras and disjoint families

Work over $\mathbb C$. For $m\ge1$ let $H_m=\operatorname{Hilb}^{m}(\mathbb A^2)$, with tautological rank-$m$ algebra $B_m$. Let $P_m$ be the Procesi algebra, the direct image of the structure sheaf of the isospectral Hilbert scheme under its finite projection to $H_m$. Haiman identifies $P_m$ with the quotient of $B_m^{\otimes m}$ by the radical of the bilinear pairing given by multiplication followed by alternation into $\bigwedge^m B_m$. The pairing induced on $P_m$ is perfect, with values in $\bigwedge^m B_m$, and $P_m$ is locally free of rank $m!$. At the monomial ideal of a partition $\alpha$ its fiber $R_\alpha$ has Frobenius series $\widetilde H_\alpha$. Use coordinates $(u,v)$ of degrees $(1,0),(0,1)$, corresponding to Haiman’s $(y,x)$. The tautological fiber has basis $u^i v^j$ with $0\le i<\alpha_{j+1}$. These facts come from Haiman’s Theorems 3.1–3.2, Propositions 3.7.2–3.7.4, and equation (14). [Haiman](https://math.berkeley.edu/~mhaiman/ftp/nfact/polygraph-jams.pdf)

The radical description survives every base change. The quotient map stays surjective, and the pulled-back perfect pairing is perfect since $P_m$ is locally free. Thus the radical of the pulled-back pairing is exactly the kernel of the pulled-back quotient. In particular, the algebra for any finite flat family is a quotient of the polynomial ring in the $m$ labeled pairs of coordinates over its base.

**Lemma 3.** Suppose a family of length $m$ splits as a disjoint union of finite flat families indexed by $a$, of lengths $m_a$. Its pulled-back Procesi algebra is the product over allocations of the $m$ coordinate labels to the families, with exactly $m_a$ labels for family $a$, of the tensor products of their pulled-back Procesi algebras. The component map sends each coordinate to the corresponding coordinate in its assigned family.

*Proof.* The tautological algebra is the product of those of the disjoint families. Its $m$-fold tensor product is a product over all assignments of labels. Different factors are orthogonal since their product is zero. In a factor with the wrong counts, more than $m_a$ slots come from some rank-$m_a$ summand, so alternation vanishes. In a factor with the correct counts, the wedge map into the tensor product of the determinant lines is, up to a sign and a unit scalar, the tensor product of the smaller wedge maps. Taking the smaller radical quotients gives a surjection from this factor to the tensor product of the smaller Procesi algebras, with the tensor product of their perfect pairings. Its kernel is therefore the radical on the factor. The coordinate description follows from the assignment in the tensor product. $\square$

## 3. Families indexed by set partitions

Assume $r\ge2$ and all $\lambda_i$ are nonempty. Put $d=r-1$, $S=\mathbb C[z_2,\ldots,z_r]$ and $z_1=0$. Each $z_i$ has degree $(1,0)$. For a nonempty subset $B$ define the family $Z_B$ by the ideal in $S[u,v]$

$$
I_B=(v^j g_{B,j}(u):j\ge0),\qquad
 g_{B,j}(u)=\prod_{i\in B}(u-z_i)^{(\lambda_i)_{j+1}}.
\tag{2}
$$

As $g_{B,j+1}$ divides $g_{B,j}$, the degree-$j$ coefficient ideal for the powers of $v$ is $(g_{B,j})$. Each $g_{B,j}$ is monic, and the quotient in that degree is free on $1,u,\ldots,u^{\deg(g_{B,j})-1}$ times $v^j$. Consequently $Z_B$ is finite flat of length $|\lambda_B|$ and has special fiber the monomial ideal of shape $\lambda_B$ at $z_2=\cdots=z_r=0$. The Hilbert functor thus gives a map $\operatorname{Spec}S\to H_{|\lambda_B|}$, equivariant for the two grading actions because $I_B$ is homogeneous. For a label set $L_B$ of size $|\lambda_B|$, denote the pulled-back Procesi algebra with these labels by $P(B;L_B)$. [Haiman, Proposition 3.2.1](https://math.berkeley.edu/~mhaiman/ftp/nfact/polygraph-jams.pdf#page=6)

For $\pi\in\Pi_r$ define

$$
A_\pi=\prod_{(L_B)_{B\in\pi}}\bigotimes_{B\in\pi} P(B;L_B),
\tag{3}
$$

where the product runs over allocations of the full label set $[n]$ to the blocks, with the indicated sizes. The tensor products are over $S$. The relabeling action of $S_n$ preserves the bigrading. Each $A_\pi$ is finite locally free over $S$. Put $\mathfrak m=(z_2,\ldots,z_r)$. At $\mathfrak m$, the fiber of (3) is the induced representation from the tensor product of the $R_{\lambda_B}$. Frobenius characteristic turns induction of an external tensor product into multiplication, so its series is $\prod_{B\in\pi}\widetilde H_{\lambda_B}$. Flatness allows successive reduction by the variables using the injective multiplication sequence at each step. This gives

$$
\operatorname{Frob}_{q,t} A_\pi
 =\frac{\prod_{B\in\pi}\widetilde H_{\lambda_B}(X;q,t)}{(1-q)^d}.
\tag{4}
$$

**Lemma 4.** For $\pi\le\tau$ there is a degree-preserving, equivariant inclusion $A_\tau\hookrightarrow A_\pi$, and the inclusions compose under further refinement. At a prime $\mathfrak p\subset S$, let $\sigma$ be the partition defined by $i\sim j$ if $z_i-z_j\in\mathfrak p$. Then $A_{\pi,\mathfrak p}=A_{\pi\wedge\sigma,\mathfrak p}$ under these inclusions into the localization of $A_{\hat 0}$, where $\hat 0$ is the partition into singletons.

*Proof.* Consider a coarse block $B$ and a refinement into blocks $D$. For any pair of indices in distinct refined blocks, inverting $z_i-z_j$ makes the linear polynomials $u-z_i$ and $u-z_j$ comaximal. Their positive powers and the products for different refined blocks are then comaximal. Coefficient by coefficient in $v$, the intersection of the ideals $I_D$ has the product $g_{B,j}$ as generator. In degree zero in $v$, comaximality gives that the subschemes form a disjoint union. Lemma 3 therefore splits $P(B;L_B)$ after this localization.

Over $S$, the labeled polynomial ring for $B$ maps to the product over refined label allocations of the tensor products of the $P(D;L_D)$ by the coordinate maps in Lemma 3. After inverting the differences just described, it factors through $P(B;L_B)$. The target before inversion is torsion-free over the domain $S$, so all relations of $P(B;L_B)$ already vanish there. The resulting map is injective because its source is torsion-free and the localized map is an isomorphism. Tensoring these maps for the different coarse blocks and regrouping the allocations gives the map in the assertion. This map, too, is an isomorphism after inverting all pairwise differences and hence injective over $S$. The maps compose because both composites agree on the labeled coordinates and the refined allocation determines a unique coarse allocation.

For the specific refinement $\pi\wedge\sigma$, every cross-block difference needed within a coarse block is a unit at $\mathfrak p$. The same disjoint-union calculation and Lemma 3 thus give an isomorphism at $\mathfrak p$. Compatibility of the maps identifies it with equality inside $A_{\hat 0,\mathfrak p}$. $\square$

## 4. The complex and its cohomology

Let $Q=\Pi_r\setminus\{\hat 1\}$. Use the augmented complex

$$
 C^{-1}=A_{\hat 1},\qquad
 C^k=\bigoplus_{\pi_0<\cdots<\pi_k\in Q} A_{\pi_0}
 \quad(0\le k\le d-1).
\tag{5}
$$

The augmentation has components the inclusions $A_{\hat 1}\hookrightarrow A_{\pi_0}$. For $k\ge0$ the differential is

$$
 (\delta c)_{\pi_0<\cdots<\pi_{k+1}}
 =c_{\pi_1<\cdots<\pi_{k+1}}+
 \sum_{j=1}^{k+1}(-1)^j c_{\pi_0<\cdots<\widehat{\pi_j}<\cdots<\pi_{k+1}},
\tag{6}
$$

where the first term uses $A_{\pi_1}\hookrightarrow A_{\pi_0}$. Deleting two vertices in either order gives the same maps on the coefficient algebras. The opposite signs give $\delta^2=0$, including at the augmentation. The construction is equivariant and degree-preserving.

For example, at $r=3$ write $\tau_1,\tau_2,\tau_3$ for the three partitions with two blocks. The terms are $A_{\hat 1}$, $A_{\hat 0}\oplus\bigoplus_i A_{\tau_i}$, and $A_{\hat 0}^3$. The last map sends $(a,b_1,b_2,b_3)$ to $(b_1-a,b_2-a,b_3-a)$, using the inclusions into $A_{\hat 0}$. This gives the coefficients $1,-1,-1,-1,2$ of the three-input Möbius numerator after taking the alternating character.

**Lemma 5.** The complex (5) is exact after localization at every prime $\mathfrak p\ne\mathfrak m$.

*Proof.* Use the partition $\sigma$ of Lemma 4. If $\sigma=\hat 1$ then $z_i-z_1=z_i\in\mathfrak p$ for each $i$, so $\mathfrak p=\mathfrak m$. Otherwise $f(\pi)=\pi\wedge\sigma$ maps $Q$ to its lower interval $Q_\sigma=\{\pi:\pi\le\sigma\}$ and is the identity on that interval. By Lemma 4 the coefficients of a chain with first element $\pi$ and one with first element $f(\pi)$ are the same after localization. We work in these common submodules of $A_{\hat 0,\mathfrak p}$ and suppress the localization notation. The augmented coefficient $A_{\hat 1}$ is likewise $A_\sigma$.

Restriction to $Q_\sigma$ has as right inverse the pullback along $f$, with components indexed by a chain sent to zero if its image has repeated vertices. Both are cochain maps. To see the homotopy, extend cochains by zero on weak chains with repeated vertices and define, for $k\ge1$,

$$
 (hc)_{\pi_0<\cdots<\pi_{k-1}}
 =\sum_{j=0}^{k-1}(-1)^j
 c_{f\pi_0\le\cdots\le f\pi_j\le\pi_j\le\cdots\le\pi_{k-1}}.
\tag{7}
$$

Use $h=0$ on $C^0$. The formula is defined because $f(\pi)\le\pi$, and $A_{f\pi_0}=A_{\pi_0}$. In the alternating boundary of the displayed prism sum, deletion before or after the switching pair cancels with the prism sum on the boundary of the original chain. Deletion of one vertex of the switching pair cancels with deletion in the neighboring prism term, except at the first and last switches. These leave the original chain minus its $f$-image. Repeated-vertex chains may be discarded, since their alternating boundaries are combinations of repeated-vertex chains. This gives $\delta h+h\delta=\mathrm{id}-f^*\mathrm{res}$, using the same augmented coefficient on both sides. The coefficient maps in this identity are valid inside the common ambient module.

The interval complex is contractible with its augmentation from $A_\sigma$. In degree zero take $h_\sigma c=c_\sigma$. In degree $k\ge1$, take $(h_\sigma c)_{\pi_0<\cdots<\pi_{k-1}}=(-1)^k c_{\pi_0<\cdots<\pi_{k-1}<\sigma}$ when the last element is below $\sigma$, and zero otherwise. The alternating face formula cancels every term except the given component, so $\delta h_\sigma+h_\sigma\delta=\mathrm{id}$, including the augmentation. The localized full complex is therefore exact. $\square$

**Lemma 6.** A chain complex $F_d\to\cdots\to F_0$ of finite free modules over $R=S_{\mathfrak m}$, with every homology group of finite length, is exact in all positive degrees.

*Proof.* Put $k=R/\mathfrak mR$, $B_j=\operatorname{im}(F_{j+1}\to F_j)$ and $Q_j=F_j/B_j$. The Koszul resolution on the $d$ variables gives $\operatorname{Ext}^i_R(k,F_j)=0$ for $i<d$. We prove downwards that $\operatorname{Ext}^i_R(k,Q_j)=0$ for $i<j$. This holds for $Q_d=F_d$. Whenever the assertion holds with $j>0$, any nonzero finite-length submodule of $Q_j$ would contain a copy of $k$, contradicting the vanishing at $i=0$. Thus $H_j$, a finite-length submodule of $Q_j$, vanishes. The exact sequence $0\to Q_j\to F_{j-1}\to Q_{j-1}\to0$ and its long exact Ext sequence give the vanishing for $i<j-1$. $\square$

All cohomology of (5) is finitely generated and supported at $\mathfrak m$ by Lemma 5. Localizing at $\mathfrak m$ gives finite-length cohomology and free terms. Apply Lemma 6 with $F_j=C^{d-1-j}_{\mathfrak m}$, $0\le j\le d$. It follows that $H^k(C)=0$ for $k<d-1$, since these modules vanish at every prime. The remaining $M=H^{d-1}(C)$ is killed by a power of $\mathfrak m$, so it is finite-dimensional over $\mathbb C$. Its nonnegative bigrading comes from (3)–(5).

## 5. Frobenius series and the original normalization

For each $\pi<\hat 1$, appending $\hat 1$ to the chains starting at $\pi$ shows that their alternating count, with a chain of $k+1$ vertices counted with sign $(-1)^k$, equals $-\mu(\pi,\hat 1)$. Indeed the chain expansion of the Möbius function assigns each chain from $\pi$ to $\hat 1$ the sign $(-1)^{\text{number of steps}}$. In the Euler characteristic expressed with sign $+1$ at $C^{d-1}$, the coefficient of $A_\pi$ is therefore $(-1)^d\mu(\pi,\hat 1)$. The augmentation gives the same formula for $\pi=\hat 1$. Applying (4) and $(-1)^d/(1-q)^d=1/(q-1)^d$ proves (1).

For $r=1$, take $M=R_{\lambda_1}$, with the trivial degree-zero representation for the empty partition. For $r\ge2$ with an empty input, fix a partition of the remaining indices with $b$ blocks. Placing the empty input into one of these blocks contributes $b(-1)^{b-1}(b-1)!$ times their product. Placing it in its own block contributes $(-1)^b b!$ times the same product. The sum is zero, so $M=0$ works. This completes the proof of Theorem 1.

To prove Corollary 2, put $n(\alpha)=\sum_{j\ge0}j\alpha_{j+1}$ and $N=\sum_i n(\lambda_i)$. The $t$-degree in $M$ is at most $N$. Indeed the basis in §3 makes the tautological determinant line for $Z_B$ free on a generator of $t$-degree $\sum_{j\ge0}j\deg g_{B,j}=n(\lambda_B)$. Its scalars in $S$ have $t$-degree zero. Every element of $P(B;L_B)$ of $t$-degree greater than $n(\lambda_B)$ therefore pairs to zero with every homogeneous element under the perfect pairing of §2, because the algebra has nonnegative degrees. Such an element vanishes. The bound adds under tensor products, so every term of (5), and then its cohomology, has $t$-degree at most $N$. For $r=1$ the same determinant argument applies to the monomial fiber, whose tautological basis has the same degrees. The empty-input cases satisfy the bound directly.

The integral form satisfies

$$
 J_\alpha[X;q,t]=t^{n(\alpha)}\widetilde H_\alpha[X(1-t);q,t^{-1}].
$$

Since $n(\alpha)$ is additive under entrywise sums, each summand for the integral-form cumulant uses the same $t^N$. In the defining basis $s_\nu[X(1-t)]$ of Dołęga’s coefficient, this gives

$$
 K^{(q,t)}_{\nu;\lambda_1,\ldots,\lambda_r}
 =t^N [s_\nu]\bigl(\operatorname{Frob}_{q,t^{-1}}M\bigr).
$$

Plethystic substitution by $X(1-t)$ is invertible over $\mathbb Q(q,t)$, as it scales the power sum $p_j$ by $1-t^j$. Thus the displayed coefficient is the original one. The degree bound ensures that the reversal has nonnegative exponents, and each coefficient is a multiplicity in $M$. $\square$ [Haglund, Haiman and Loehr, equation (60)](https://arxiv.org/pdf/math/0409538v1#page=17) · [Dołęga 2017, §1.3](https://arxiv.org/pdf/1609.09686v2#page=4)

### The two-input representation and its fusion proof

At $r=2$, (5) is $A_{\hat 1}\hookrightarrow A_{\hat 0}$, giving the same Procesi-algebra cokernel as Theorem 1 of the first edition. Its character is $(\widetilde H_{\lambda_1+\lambda_2}-\widetilde H_{\lambda_1}\widetilde H_{\lambda_2})/(q-1)$. The one-parameter family is (2) with $z_1=0$ and $z_2=z$. [Correia, Theorem 1](https://doi.org/10.5281/zenodo.24986683)

The first edition also gave a second deduction of the same two-input character from the fusion theorem. For $\dim V\ge n$, Khoroshkin and Makedonskyi’s polynomial current-algebra module $U_\alpha=GH^{gl}_\alpha$ has bigraded $GL(V)$ character $\widetilde H_\alpha$ and a generator of bidegree $(0,0)$. Their fusion theorem in the $y$-variable unions the rows. Transposing the diagrams and swapping variables gives the $x$-fusion product for shifts $0,1$ with character $\widetilde H_{\lambda_1+\lambda_2}$, since $(\lambda_1'\cup\lambda_2')'=\lambda_1+\lambda_2$. On $U_{\lambda_1}\otimes U_{\lambda_2}$ let $F_i$ be the $x$-degree-$\le i$ fusion filtration and $G_i$ the intrinsic $x$-degree-$\le i$ filtration. A shifted operator $Yx^ay^b$ is a sum of operators raising intrinsic $x$-degree by at most $a$, so $F_i\subseteq G_i$. Both filtrations preserve $y$-degree and are exhaustive by finite dimensionality and cyclicity of the shifted tensor product. The direct sum of $G_i/F_i$ with $q$-degree $i$ has character $(\operatorname{ch}\operatorname{gr}_G-\operatorname{ch}\operatorname{gr}_F)/(1-q)$ by the filtration exact sequences. This is the asserted two-input character. Each graded $GL(V)$ representation is polynomial of degree $n$, so Schur–Weyl duality realizes the same Schur multiplicities for $S_n$. [Khoroshkin and Makedonskyi, Theorem A(v), Proposition 3.31, Corollary 3.32, Lemma 4.9, Definition 4.10 and Theorem 6.19(iv)](https://arxiv.org/pdf/2610.07461v1) · [Sra, related filtration comparison in the proof of Theorem 1.2](https://hexagonmath.org/pdf/2610.00722v1#page=4)

## Verification

The written proof has independent AI review and supplementary exact arithmetic checks. Human specialist review and Lean kernel verification remain pending. See the paper appendix and the companion archive for replay details.

## References

- Tomás Correia, *Schur positivity of two-input Macdonald cumulants*, first edition, 8 December 2026. [DOI](https://doi.org/10.5281/zenodo.24986683)
- Maciej Dołęga, *Strong factorization property of Macdonald polynomials and higher-order Macdonald’s positivity conjecture*, J. Algebraic Combin. **46** (2017), 135–163. [DOI](https://doi.org/10.1007/s10801-017-0750-x) · [arXiv:1609.09686v2](https://arxiv.org/abs/1609.09686v2)
- Maciej Dołęga, *Macdonald cumulants, $G$-inversion polynomials and $G$-parking functions*, European J. Combin. **75** (2019), 172–194. [arXiv:1707.02656v2](https://arxiv.org/abs/1707.02656v2)
- Maciej Dołęga and Maciej Kowalski, *LLT cumulants and graph coloring*, Electron. J. Combin. **29** (2022), P4.5. [arXiv:2112.12676v2](https://arxiv.org/abs/2112.12676v2)
- Jim Haglund, Mark Haiman and Nicholas Loehr, *A combinatorial formula for Macdonald polynomials*, J. Amer. Math. Soc. **18** (2005), 735–761. [arXiv:math/0409538v1](https://arxiv.org/abs/math/0409538v1)
- Jim Haglund and Vasu Tewari, *Theta operators at $t=1$, Macdonald cumulants, and LLT positivity*, 24 September 2026. [arXiv:2609.29957v1](https://arxiv.org/abs/2609.29957v1)
- Mark Haiman, *Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*, J. Amer. Math. Soc. **14** (2001), 941–1006. [DOI](https://doi.org/10.1090/S0894-0347-01-00373-3)
- Anton Khoroshkin and Ievgen Makedonskyi, *On fusion product and $N!/k$-conjecture*, 5 October 2026. [arXiv:2610.07461v1](https://arxiv.org/abs/2610.07461v1)
- Maciej Kowalski, *LLT cumulants of unicellular Young diagrams, parking functions and Schur positivity*, 2020. [arXiv:2011.15080v2](https://arxiv.org/abs/2011.15080v2)
- Suvrit Sra, *The q-Foulkes problem I: A fusion inequality for Macdonald plethysms*, 26 October 2026. [Version 1](https://hexagonmath.org/pdf/2610.00722v1)
