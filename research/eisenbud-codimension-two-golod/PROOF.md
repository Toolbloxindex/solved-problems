# Golodness is determined by the closed fiber between the square and cube of a height-two coordinate prime

Eisenbud's codimension-two dichotomy predicts that the quotient by an unmixed height-two ideal in a regular local ring is Golod whenever the ideal is not a complete intersection. His Conjecture 0.3 also includes homogeneous ideals in positively graded polynomial rings. Theorem 0.1 proves the dichotomy through quotient projective dimension three. Briggs, Chau and De Stefani prove the squarefree monomial case via graph cover ideals. Polarization yields the unmixed monomial case recorded by Eisenbud. [Theorem B, Corollary 3.8 and Lemma 2.14(1)][BCDS] Our first theorem concerns primary ideals supported on a coordinate plane and assumes that the ideal lies between the square and cube of the plane ideal. [Eisenbud, Theorem 0.1 and Conjecture 0.3][E]

**Theorem 1.** Let $(A,\mathfrak n,k)$ be a regular local ring, let $S$ be $A[x,y]_{(\mathfrak n,x,y)}$ or $A[[x,y]]$, and set $\mathfrak p=(x,y)S$. Suppose
$$
\mathfrak p^3\subseteq I\subseteq\mathfrak p^2.
$$
Write $R=S/I$, $M=\mathfrak p^2/I$ and $B=R/\mathfrak n R$. Then $R$ is Golod if and only if $B$ is Golod. If $I$ is $\mathfrak p$-primary, $R$ is Golod if and only if $I$ is not a complete intersection.

In particular, the dichotomy holds for a homogeneous $(x,y)$-primary ideal in a positively graded polynomial ring $A_0[x,y]$ when its localization at $(x,y)$ has Hilbert function $(1,2)$ or $(1,2,1)$. Here $A_0$ is the polynomial ring in the complementary variables and $x,y$ are polynomial variables or are obtained from them by a grading-preserving linear change. The Hilbert function in this statement is taken with respect to the maximal ideal at the generic point of the support. The multiplicity-four conclusion thus concerns generic embedding dimension two.

**Theorem 2.** Let $S_0=k[x,y,u_1,\ldots,u_m]$ be a polynomial ring over a field with its standard grading, and write $\mathfrak p=(x,y)$, $\ell=ax+by$. Each of the following homogeneous ideals has Golod quotient at the homogeneous maximal ideal.

1. $\mathfrak p^3+\mathfrak p\ell+(a\ell+yq,b\ell-xq)$, where $q=cx+dy$, $a,b,c,d$ are linear forms, $\operatorname{ht}(x,y,a,b)=4$, and $\operatorname{ht}(x,y,a,b,c,d)\ge5$.
2. $\mathfrak p^4+\mathfrak p\ell+(a\ell+yq,b\ell-xq)$, where $q=cx^2+dxy+ey^2$, $a,b$ are homogeneous of common positive degree $t$, and $c,d,e$ are homogeneous of degree $2t-2$. The height conditions are $\operatorname{ht}(x,y,a,b)=4$ and $\operatorname{ht}(x,y,a,b,c,d,e)\ge5$. A zero coefficient is allowed in either family, subject to the height conditions.

The ideals in Theorem 2 and their free resolutions are due to Mantero and McCullough. The closed-fiber equivalence is the main contribution. The first family has a linear resolution on cubic generators, so Golodness also follows from the linear-resolution case of [Herzog, Reiner and Welker, Theorem 4][HRW]. The constant-coefficient case of the second family follows from [Eisenbud, Theorem 0.1][E]. The positive-degree case uses the weighted specialization below. For Theorem 1, we resolve the square of the nilradical as an $A$-module and lift its two-variable algebra structure. The resulting Koszul model splits into the closed-fiber complex and a square-zero ideal. For Theorem 2, the weights on the universal coefficient variables separate the input and output degrees of all Massey operations. Exactness of the known resolutions after specialization makes the coefficient differences a regular sequence. [Mantero and McCullough, Lemmas 4.5 and 4.14][MM]

## 2. The closed-fiber criterion

We use the Koszul characterization of Golodness. For a minimal set of generators of the maximal ideal of a local ring $T$, write $K(T)$ for its Koszul DG algebra. Choose a homogeneous $k$-basis of $H_{>0}(K(T))$. A trivial Massey operation assigns a cycle representing each basis element, then a chain $\mu(h_1,\ldots,h_r)$ of homological degree $\sum |h_j|+r-1$ to each word of length $r\ge2$. With $\overline a=(-1)^{|a|+1}a$, the equations in positive arity are
$$
d\mu(h_1,\ldots,h_r)=\sum_{j=1}^{r-1}
 \overline{\mu(h_1,\ldots,h_j)}\mu(h_{j+1},\ldots,h_r).
$$
The right side is a cycle by the Leibniz rule and cancellation of the terms indexed by two cuts of the word. The values in $K(T)$ have coefficients in its maximal ideal. In fact, for a positive Koszul degree $i$, the map induced by $d$ from $K_i(T)/\mathfrak m_T K_i(T)$ to $\mathfrak m_T K_{i-1}(T)/\mathfrak m_T^2 K_{i-1}(T)$ is injective. For a basis wedge and an index it contains, the corresponding coefficient in the image is tagged by that index and by the wedge with the index deleted. These pairs determine the original wedge. Thus cycles have coefficients in $\mathfrak m_T$, and the assertion for higher values follows from the equations by induction. Golodness is equivalent to the existence of such an operation. [Avramov, Lemma 4.1.6(2), Remark 5.2.1 and Theorem 5.2.2][A]

A surjective quasi-isomorphism of DG algebras with $H_0=k$ transfers the existence of an operation in both directions. In the forward direction apply the map to every value. In the reverse direction lift the values by increasing arity on the corresponding homology basis. For any lift, the difference between its differential and the required right side is a cycle in the kernel. The kernel is acyclic, so subtracting a primitive in it gives the required lift. For singleton words take the required differential to be zero. This argument uses the maps of DG algebras over the coefficient ring and also applies in mixed characteristic. [VandeBogert, Theorem 2.9 and Propositions 2.10–2.11][V]

The quotient $R$ decomposes by degree in $x,y$ as
$$
R=A\oplus U\oplus M,\qquad U=Ax\oplus Ay.
$$
Indeed the only relations of degree less than three in $x,y$ are in degree two, and every term of higher degree belongs to $I$. The truncated polynomial ring over $A$ is already local since the ideal generated by $x,y$ is nilpotent and the quotient by it is $A$. Thus the localization and formal power series presentations give the same truncation. Take a minimal free $A$-resolution $F\to M$. Make
$$
\widetilde R=A\oplus U\oplus F
$$
a DG algebra by lifting $x^2,xy,y^2$ to any preimages in $F_0$. Use their symmetric $A$-bilinear extension for the product of two elements of $U$, and set $UF=F^2=0$. All products of three elements of $U\oplus F$ vanish, which proves associativity. The differential is the one of $F$, so the Leibniz rule follows from $UF=F^2=0$ and $dF_0=0$. The augmentation $\widetilde R\to R$ is a surjective quasi-isomorphism. It is the identity on $A\oplus U$.

Let $K_A$ be the Koszul complex on a regular system of parameters of $A$. Form $D=\widetilde R\otimes_A K_A\langle \epsilon_x,\epsilon_y\rangle$, where the brackets adjoin two exterior generators with differentials $x,y$ in $\widetilde R\otimes_A K_A$. We have surjective quasi-isomorphisms
$$
K(R)\ \longleftarrow\ D\ \longrightarrow\
C=(\widetilde R\otimes_A k)\langle\epsilon_x,\epsilon_y\rangle .
$$
For the left map use $\widetilde R\to R$ and the bounded free complex $K_A$. The parameters of $A$ together with $x,y$ minimally generate the maximal ideal of $R$ because $I\subseteq\mathfrak p^2$. For the right map use $K_A\to k$ and the bounded free complex $\widetilde R$. In each case filter by exterior degree in the two adjoined generators. The associated graded map is a direct sum of shifts of the quasi-isomorphism before adjoining those generators. The filtration is finite.

Minimality of $F$ gives $d(F\otimes_A k)=0$, and the degree-zero part of $\widetilde R\otimes_A k$ is $B$. Hence $C$ splits as a complex
$$
C=K(B)\oplus W,\qquad
W=(F_{>0}\otimes_A k)\otimes_k\Lambda_k(\epsilon_x,\epsilon_y).
$$
Here $W$ has zero differential, $W^2=0$, and $\mathfrak m_B K(B)$ annihilates $W$. The inclusion of $K(B)$ and its projection from $C$ are DG algebra maps. An operation on $K(B)$ extends to $C$ by choosing a $k$-basis of $W$ as singleton values and assigning zero to every longer word involving that basis. Each summand in the defining equation for such a mixed word vanishes. Conversely an operation on $C$ can be extended multilinearly over $k$ to $H_{>0}(C)$, then restricted to the included subspace $H_{>0}(K(B))$ and projected to $K(B)$. The coefficient condition there follows from the Koszul observation above. The quasi-isomorphisms and Golod's criterion now give the equivalence in Theorem 1.

The same decomposition gives a formula for the Betti numbers over $S$. With $P_N^T(z)=\sum_{i\ge0}\dim_k\operatorname{Tor}_i^T(N,k)z^i$, it is
$$
P_R^S(z)=P_B^{k[x,y]_{(x,y)}}(z)
           +(1+z)^2\bigl(P_M^A(z)-\dim_k(M/\mathfrak n M)\bigr).
\tag{1}
$$

## 3. Primary ideals and the multiplicity-four family

Suppose $I$ is $\mathfrak p$-primary. Each nonzero element of $A$ lies outside $\mathfrak p$ and is a nonzerodivisor on $R$. In particular $M$ is torsion-free. Put $r=\dim_k M/\mathfrak n M$, so $B\cong k[x,y]/\overline I$ has Hilbert function $(1,2,r)$ with $0\le r\le3$.

For $r=0$ the maximal ideal of $B$ has square zero. Products between any positive Koszul cycles then vanish. For $r=2$ or $3$ the defining ideal $\overline I$ has at most one quadratic minimal generator, since the space of quadratic relations has dimension $3-r$. The identification of $H_1(K(B))$ with the minimal-generator space of $\overline I$ allows a basis represented by homogeneous cycles with coefficients of degree one for quadrics and degree two for cubics. This identification comes from lifting a first Koszul cycle to $k[x,y]$ and taking its differential in $\overline I$ modulo $(x,y)\overline I$. A product involving a cubic representative has coefficients in $\mathfrak m_B^3=0$. The single quadratic representative, when present, squares to zero in the exterior algebra in every characteristic. Products involving $K_2(B)$ and positive chains have exterior degree greater than two. In all three cases the higher values of a trivial Massey operation may therefore be set to zero.

For $r=1$ the two-dimensional space of quadratic relations is spanned by independent quadrics. If they share a factor, it is linear, and after a linear change $\overline I=(x^2,xy,y^3)$. The three first Koszul classes have representatives $x\epsilon_x,x\epsilon_y,y^2\epsilon_y$ with pairwise zero products. Again $B$ is Golod. If the quadrics are coprime, they are a regular sequence. Their quotient has Hilbert series $(1+z)^2$ and already kills every cubic, so they generate $\overline I$. The two positive degree-one generators in the Koszul homology of this complete intersection have nonzero product, by the exterior description of Koszul homology for a regular sequence. Indeed, the Koszul resolution on the two quadrics has zero differential after tensoring with the residue field and retains its exterior multiplication. [Avramov, Examples 2.1.0 and 5.2.6][A]

If $B$ is a complete intersection, the preceding possibilities show $r=1$. The cyclic torsion-free module $M$ is free over $A$, so $R$ is free over $A$. Reduction modulo $\mathfrak n$ of $0\to I\to S\to R\to0$ identifies $I/\mathfrak n I$ with the defining ideal of $B$ in the two-variable regular local fiber. Nakayama's lemma gives two generators of $I$. They form a regular sequence because $I$ has height two in $S$. Conversely, if $I$ is a complete intersection of height two, its two generators give a height-two ideal of the regular fiber, which is therefore a complete intersection. This finishes the primary assertion. For homogeneous polynomial ideals one uses the local assertion at the homogeneous maximal ideal, where minimal homogeneous generating sets remain minimal. For the statement about the generic Hilbert function, either specified function implies $\mathfrak p^3(A_0[x,y])_{\mathfrak p}\subseteq I_{\mathfrak p}$ and $I_{\mathfrak p}\subseteq \mathfrak p^2(A_0[x,y])_{\mathfrak p}$, by the vanishing of the third power and by embedding dimension two. Both inclusions contract to the graded polynomial ring because $I$ and $\mathfrak p^2$ are $\mathfrak p$-primary. For the latter, multiplication by a polynomial outside $\mathfrak p$ is injective on the $A_0$-free quotient by $\mathfrak p^2$.

Here is a family attaining every projective dimension in the open depth-one range. Let $N\ge1$ and set
$$
A_0=k[u,v,z_1,\ldots,z_N],\quad
f=u^N,\quad g=v^N,\quad h=\sum_{i=1}^{N} z_i u^{N-i}v^{i-1},\quad J=(f,g,h).
$$
In $A_0[x,y]$, take $I$ to consist of $\mathfrak p^3$ and all quadrics $\alpha x^2+\beta xy+\gamma y^2$ with coefficients in $A_0$ such that $\alpha f+\beta g+\gamma h=0$. This is the linked family $(x^3,y^3):(\mathfrak p^3,fy^2+gxy+hx^2)$ used by Huneke, Mantero, McCullough and Seceleanu. To see the equality, reduce products modulo $(x^3,y^3)$. Multiplication by $x^2y$ and $xy^2$ rules out constant and linear terms in the colon, and multiplication of a quadratic by $fy^2+gxy+hx^2$ gives $(\alpha f+\beta g+\gamma h)x^2y^2$. All terms of degree at least three in $x,y$ lie in the colon. The quotient is torsion-free of rank four over $A_0$, as its relative quadratic part is $J$. It is $\mathfrak p$-primary because multiplication by $a+n$, for $0\ne a\in A_0$ and $n\in\mathfrak p R$, is injective. The product with $a^2-an+n^2$ is multiplication by $a^3$. Its generic Hilbert function is $(1,2,1)$. [Huneke, Mantero, McCullough and Seceleanu, Proposition 2.7, §3.4 and Proposition 4.1][HMMS]

The class of $u^{N-1}v^{N-1}$ is nonzero modulo $J$, as seen by setting all $z_i=0$, and is killed by the graded maximal ideal. For $z_i$ this follows by multiplying $h$ by $u^{i-1}v^{N-i}$ and reducing modulo $(u^N,v^N)$. At the graded maximal ideal $\operatorname{pd}_{A_0}(A_0/J)=N+2$ and $\operatorname{pd}_{A_0}J=N+1$, by Auslander–Buchsbaum and the defining exact sequence of $J$. Formula (1) gives $\operatorname{pd}_{A_0[x,y]}(A_0[x,y]/I)=N+3$, one less than the number of variables. Accordingly the quotient has depth one and is Golod over every field by Theorem 1.

## 4. Specializing the two primary families

Let $x,y$ have weight one. In the universal version of the first family of Theorem 2 assign weight one to each of the independent coefficient variables $a,b,c,d$. In the universal second family assign weight two to each of $a,b,c,d,e$. Each universal ideal is homogeneous in its indicated weights. Use the resolutions of Mantero and McCullough to read the shifts of the summands in homological degree $i$ by column homogeneity. Their acyclicity arguments use the heights of the expected minors, so the exactness applies with these weights and to the same matrices with the specified coefficient forms substituted. Over an arbitrary field this follows by extending to an algebraic closure, applying the cited exactness, and descending by faithful flatness. [Mantero and McCullough, Lemmas 4.5 and 4.14][MM]

| Family | Shifts at $i=1$ | $i=2$ | $i=3$ | $i=4$ |
| --- | --- | --- | --- | --- |
| 1 | $3$ (8) | $4$ (12) | $5$ (6) | $6$ (1) |
| 2 | $4$ (7), $5$ (2) | $5$ (5), $6$ (8), $7$ (1) | $7$ (5), $8$ (2) | $9$ (1) |

Numbers in parentheses are multiplicities. Thus positive Koszul homology in homological degree $i$ has weight $j$ with $s\le j-i\le b$, where $(s,b)=(2,2)$ or $(3,5)$ respectively. With $r\ge2$ inputs $h_1,\ldots,h_r$ of homological degrees $i_1,\ldots,i_r$, the obstruction chain in a Massey equation has homological degree $\sum i_l+r-2$ and weight at least $\sum i_l+rs$. The excess is at least $rs-r+2\ge 2s>b$. In each arity choose weight-homogeneous primitives of the obstruction cycles, which exist by this bound. This gives a trivial Massey operation for both universal rings at their variable maximal ideals.

To specialize, extend the universal polynomial ring by $u_1,\ldots,u_m$, and use $U_i$ to denote the independent coefficient variables in the extension. Write $a_i$ for the corresponding coefficient forms in $S_0$. In the ambient polynomial ring the differences $U_i-a_i$ are regular, as successive monic eliminations of distinct $U_i$. Tensoring the extended universal free resolution with the quotient by these differences gives exactly the specialized resolution in the cited lemmas. Its positive homology vanishes. Consequently the Koszul complex of the differences on the extended universal quotient has no positive homology, by computing the same Tor groups with the ambient Koszul resolution of the differences.

If the forms $a_i$ all have zero constant part, localize at the maximal ideal of all the variables. The Koszul criterion for regularity shows that the differences form a regular sequence on the extended quotient. Their linear parts are independent in its cotangent space, because the universal ideal has no linear terms and the differences each have a distinct $U_i$ component. Polynomial extension preserves Golodness by ascent along the regular indeterminates. Quotienting successively by the differences preserves it by descent along regular minimal generators of the maximal ideal. In the second family, a nonzero constant coefficient in $c,d,e$ gives a unit in the last differential. Cancelling its two free summands leaves a resolution of length at most three. The specialized ideal is primary by the cited lemma. Here $t=1$, and the four generators $a\ell+yq,\ b\ell-xq,\ x\ell,\ y\ell$ are linearly independent cubics. Reduction modulo $\mathfrak p^2$ forces the coefficients of the first two in any linear dependence to vanish because $a,b$ are independent modulo $\mathfrak p$. The independence of $x\ell,y\ell$ then forces the other two coefficients to vanish. The ideal has no lower-degree generators, so it has at least four minimal generators. Eisenbud's Theorem 0.1 applies. [Avramov, Proposition 5.2.4(2)–(3)][A] · [Eisenbud, Theorem 0.1][E] · [Mantero and McCullough, Lemma 4.14][MM]

## Verification

Written proof with independent AI mathematical review and exact finite computations. Human specialist review and Lean formalization remain pending. OpenAI Codex (GPT-6 family, 8 December 2026) developed the proof and replay, and drafted the paper. A separate Codex session independently reviewed the proofs and implemented a separate finite check. A further Codex session prepared the preprint and website summary.

The unrestricted conjecture and the general projective-dimension-four case remain open in the literature checked. [Replay instructions](REPLAY.md).

[A]: https://people.math.sc.edu/kustin/teaching/746/Avramov-Infinite-Free-Resolutions.pdf
[E]: https://arxiv.org/html/2611.20186v1
[HMMS]: https://arxiv.org/html/1301.4147v2
[MM]: https://faculty.sites.iastate.edu/jmccullo/files/inline-files/primaryIdeals.pdf
[V]: https://arxiv.org/html/2202.04260v1
[BCDS]: https://arxiv.org/html/2605.19973v1
[HRW]: https://doi.org/10.1307/mmj/1030132406
