# Ground-state sum rules at bulk parameter one for Shigechi’s two-boundary Temperley–Lieb Hamiltonian

## Abstract

We prove four conjectures of Keiichi Shigechi about coordinate sums for the normalized ground state of the two-boundary Temperley–Lieb Hamiltonian at bulk parameter one, for every positive chain length. In the Kazhdan–Lusztig basis of type A the sum is the weight enumerator of symmetric binary matrices with at most one nonzero entry per row, weighting by the number of ones on or above the diagonal. In type BIII the same polynomial is evaluated at the sum of the boundary parameter and its inverse. The common coefficient array is palindromic and has monic integer polynomial factors after binomial normalization. In type BI with equal parameters at one, the sum counts bisymmetric permutation matrices of side twice the chain length plus two, modulo quarter-turns. At unit parameters the stabilized type BI sum agrees with type BIII. Ordinary arc expansions count partial matchings, and the two boundary expansions give involution recurrences. The proofs received independent AI review and exact finite checks.

## Introduction

Keiichi Shigechi determined the normalized ground-state vector of the two-boundary Temperley–Lieb Hamiltonian using a coideal subalgebra and gave its coordinates in several Kazhdan–Lusztig bases. He conjectured matrix interpretations for their sums and coefficients. His two-boundary paper tabulates the unit-parameter sums through chain length nine. [Shigechi, Definition 4.27, Theorem 5.4 and Conjectures 6.5–6.7](https://arxiv.org/pdf/1412.7617v1#page=51).

The equal-parameter type BI identity appeared first as Sum Rule II in Shigechi’s coideal paper. There it concerns tensor powers of the two-dimensional local representation and was checked through length 24. Its eigenvector specializes to the all-ones spin vector by Eq. (31) and Proposition 6.19. The local diagram blocks specialize to the same ordinary arc, dashed arc and star used below, so the two formulations give the same normalized coordinate sum. [Shigechi, §4.2, Eq. (31), Proposition 6.19 and Conjecture 6.31](https://arxiv.org/pdf/1412.7285v1#page=32).

The earlier stochastic two-boundary normalization of de Gier, Ponsaing and Shigechi uses loop fugacity one at a cube-root bulk specialization and sums stochastic link coordinates. Here the bulk parameter is one and the sum is in the spin-derived diagram basis. [De Gier, Ponsaing and Shigechi, §2 and Eq. (5.36)](https://arxiv.org/abs/0901.2961v3).

Write $S_N^X(q,Q)$ for Shigechi’s coordinate sum in type $X$. For type BI use $S_N^{BI}(q,Q;M)$ with $Q=q^M$. The choice $M=\infty$ means the stabilized basis at size $N$. Let $A_n,B_n,C_n$ have the initial conditions and recurrences of §6.3. In particular $B_n$ is term $n$ of A000902, $C_{n+1}$ is A083886 at argument $n$, and $A_n$ is A005425 at argument $n$. [A005425](https://oeis.org/A005425), [A000902](https://oeis.org/A000902), [A083886](https://oeis.org/A083886).

**Theorem 1.** For $N\geq 1$, put
$$
 F_N(t)=\sum_{k=0}^{\lfloor N/2\rfloor}
     \frac{N!}{2^k k! (N-2k)!}\,t^k(1+t)^{N-2k}.
$$
Then the following identities hold as polynomials or Laurent polynomials, as appropriate.
$$
 S_N^A(1,Q)=F_N(Q),\qquad S_N^{BIII}(1,Q)=F_N(Q+Q^{-1}).
$$
For every $0\leq i\leq N$, the common coefficient of degree $i$ in the respective variables $Q$ and $Q+Q^{-1}$ equals the number of symmetric $N\times N$ binary matrices with at most one $1$ per row and exactly $i$ ones on or above the main diagonal. This coefficient equals the coefficient of degree $N-i$ and is
$$
 \frac{\binom Ni}{2^i} P_i(N),\qquad
 P_i(x)=\sum_{k=0}^{i}2^{i-k}\binom ik(x-i)_{\underline{k}},
$$
where $(y)_{\underline k}=y(y-1)\cdots(y-k+1)$, with empty product $1$. In particular $P_i\in\mathbb Z[x]$ is monic of degree $i$. This proves Conjectures 6.6 and 6.7.

**Theorem 2.** For $N\geq 1$,
$$
 S_N^A(1,1)=A_N,\quad S_N^{BI}(1,1;1)=B_{N+1},\quad
 S_N^{BI}(1,1;\infty)=S_N^{BIII}(1,1)=C_{N+1}.
$$
These are the four sequence equalities of Conjecture 6.5 with the source’s recurrence and Table 1 indexing. The equal-parameter BI identity also proves Conjecture 6.31, Sum Rule II, in the coideal paper. The bisymmetric permutation model for $B_n$ uses boards of side $2n$, as explained below.

The ordinary-word matching expansion and the resulting polynomial are classical normal-ordering formulas. Błasiak and Flajolet give them in Propositions 1–2 and Eq. (27). Varvak gives the equivalent rook formulation in Theorems 3.2 and 5.1. Write $p$ for the up spin and $b$ for the type-dependent down letter defined below. In the Weyl algebra with $[D,X]=1$, map $p$ to $X$ and $b$ to $D$. Removing innermost arcs reduces each ordinary diagram to $X^uD^v$, with $u,v$ the counts of surviving letters $p,b$. Evaluation of the resulting normal form at $X=D=1$ is the diagram coordinate sum. Thus the normalized type A and BIII tensors give the classical formula for $(tX+D)^N$, at their respective values of $t$. This identification resolves the refined conjectures. [Błasiak and Flajolet, Propositions 1–2 and Eq. (27)](https://arxiv.org/pdf/1010.0354v3#page=15) [Varvak, Theorems 3.2 and 5.1](https://arxiv.org/pdf/math/0402376v2#page=7).

For Theorem 1 we give a direct diagram proof. We expand the tensor into words in two letters and repeatedly resolve adjacent inversions. The option of joining the two letters accounts for the matchings that contain that pair, and the option of exchanging them accounts for all other matchings. For Theorem 2, the ordinary expansion is followed by Shigechi’s BI boundary moves. The new step is to count their branches with and without a fixed star and identify them with involutions. [Shigechi, Lemma 6.1 and Theorem 6.2](https://arxiv.org/pdf/1412.7285v1). The two results are at $q=1$, on the integrability locus $Q_0=Q^{-1}$, and concern the normalized vector specified by Shigechi. For positive real $Q$, the vector is the unique normalized ground state when the right boundary coefficient is positive and the left boundary coefficient is nonnegative.

## The ground-state tensor and adjacent inversions

Let $p=v_+$ and $m=v_-$ be the standard spin vectors. At $q=1$, Shigechi’s Definition 4.27 gives
$$
 \Psi=(m+Qp)^{\otimes N}.
$$
Here the coordinate of the all-minus standard word is one. The local matrices in §2.1 also verify the specialization directly. On the unequal bulk pair $pm,mp$, the generator has diagonal entries $-1$ and off-diagonal entries $1$. It vanishes on the equal pairs. Either boundary generator has matrix $\left(\begin{smallmatrix}-Q^{-1}&1\\1&-Q\end{smallmatrix}\right)$ in the order $p,m$ at $Q_0=Q^{-1}$. The product tensor satisfies the local kernels, since its two unequal-pair coefficients are equal and its coefficient at $p$ is $Q$ times that at $m$. For positive $Q$, the negatives of these matrices are positive semidefinite. With a positive right boundary coefficient and a nonnegative left coefficient, a zero of their weighted sum is in the kernels of the bulk and right boundary generators. Adjacent unequal swaps and a flip at the right boundary connect all spin words. Moving pluses to the right and flipping them to minuses gives a path to the all-minus word. The local kernel relations thus determine every coefficient from the all-minus coefficient. This proves ground-state uniqueness and normalization in that regime. The algebraic tensor identity defines the Laurent-polynomial specialization. [Shigechi, §2.1, Definition 4.27 and Theorem 5.4](https://arxiv.org/pdf/1412.7617v1).

We use a letter $b$ for the second spin vector. Take $b=m$ for type A. Take $b=m-Q^{-1}p$ for type BIII, since every circled down arrow in §3.1 has this vector at $q=1$. In both cases an ordinary arc is the tensor $b\otimes p-p\otimes b=m\otimes p-p\otimes m$ in its two endpoint slots. Internal tensor slots carry their own factors. The paper’s rule for ordinary arcs pairs a $b$ and a $p$, in that order, whenever they are adjacent among the unpaired letters. It leaves all unpaired $p$'s before the unpaired $b$'s. Every noncrossing ordinary arc diagram with that singleton order and with no singleton inside an arc is produced by those rules. To see this, orient every arc with $b$ on the left and $p$ on the right, and successively pair the innermost arcs. The pairing is unique, since each $p$ with an available earlier $b$ pairs to the nearest available earlier $b$ in the usual stack implementation. Thus a tensor with such a diagram is a single basis vector. The specialization preserves the basis because each diagram has coefficient one on its original spin word and all other words are lexicographically larger for $m<p$. Each alternative endpoint term changes the first affected minus to a plus. [Shigechi, §3.1, rules (A), (B), (G) and the displayed building blocks](https://arxiv.org/pdf/1412.7617v1).

**Lemma.** For a word in $p,b$, the coefficient sum in the ordinary arc basis, with a factor $x$ for every arc, equals the generating polynomial of partial matchings on its positions whose edges join a $b$ to a later $p$, weighted by $x$ per edge. With fixed noncrossing ordinary arcs already present, the same statement counts the newly added arcs, provided each interval spanned by a fixed arc contains no active letter.

**Proof.** Whenever two adjacent active letters have order $bp$, replace their tensor by the sum of the exchanged pair $pb$ and the arc $b\otimes p-p\otimes b$. Each branch either decreases the inversion count by one or removes two active letters and freezes their endpoints. Freezing preserves the condition on fixed arcs, because the two chosen letters are adjacent in the active order. Thus every branch ends at one basis diagram. The sum of the final coordinates counts terminal branches with multiplicity, with a factor $x$ each time the arc alternative is taken.

For the matching count, the matchings using the chosen edge are precisely the matchings on the remaining letters, with that edge added and a factor $x$. In the class omitting the edge, exchange the positions of those two letters while retaining their identities as matching vertices. Every other letter keeps its relative order with both, so every other possible edge persists under the relabelling. The exchanged pair itself is ineligible. This gives a bijection from the class omitting the edge to matchings of the exchanged word. A word with no inversions is eligible for the empty matching alone and represents one basis diagram with the frozen arcs. Induction on the number of active letters and then on the inversion count proves the identity. ∎

## Refined coordinate sums

Set $x=1$ in the lemma. The ground-state tensor is $(b+tp)^{\otimes N}$, with $t=Q$ in type A and $t=Q+Q^{-1}$ in type BIII. For a fixed partial matching with $k$ edges, each edge forces its left letter to be $b$ and its right letter to be $p$. These forced choices contribute $t^k$. Each unmatched position contributes $1+t$ from its two possible letters. There are $N!/(2^k k!(N-2k)!)$ partial matchings with $k$ edges, giving $F_N(t)$.

A symmetric binary matrix with at most one $1$ per row has an off-diagonal pair of ones on each matching edge. A remaining vertex either has a diagonal one or has an all-zero row. An edge contributes one to the weight on or above the diagonal, and each unmatched vertex contributes either zero or one. This proves the claimed matrix enumeration. Complementing the choices at the unmatched vertices changes weight $i$ to $N-i$, giving palindromicity.

Expanding $(1+t)^{N-2k}$ gives the coefficient in the following form, with $k\leq\min(i,N-i)$.
$$
 [t^i]F_N(t)=\sum_k \frac{N!}{2^k k!(i-k)!(N-i-k)!}
 =\binom Ni\sum_k 2^{-k}\binom ik(N-i)_{\underline{k}}.
$$
For $0\leq i\leq N$ the falling factorial vanishes when $k>N-i$, so the second sum may run to $i$. The only term of degree $i$ in $P_i(x)$ is $(x-i)_{\underline i}$, with leading coefficient one. Finally $\binom Ni/2^i=\prod_{j=0}^{i-1}(N-j)/(2j+2)$, the factor in (102), and $P_i$ has the form in (103). This proves Theorem 1.

## The equal-parameter type BI sum

At $M=1$, the extra basis blocks at $q=1$ are the star $m-p$ on the rightmost residual down arrow and the dashed arc $m\otimes m-p\otimes p$ on each successive pair of residual down arrows from right to left. If one down arrow remains on the left after pairing, it is the undecorated vector $m$. Existing ordinary arcs may lie between the endpoints of a dashed arc. As before, each displayed relation acts on endpoint slots, with all internal tensors fixed. [Shigechi, §3.1, rules (C)–(E) and the displayed building blocks](https://arxiv.org/pdf/1412.7617v1).

First resolve ordinary inversions throughout a standard word. Every terminal branch has its surviving $p$'s to the left of $v$ residual minuses. Let $f_v$ be the sum of the eventual BI coordinates of this branch. Existing ordinary arcs, and the surviving $p$'s at the left of the active word, can be held fixed in this boundary conversion. Let $g_v$ be the corresponding count when the star has already been fixed to the right, so the remaining minus slots are to be paired into dashed arcs from right to left, with one undecorated minus when needed. These counts depend only on $v$, since a new ordinary or dashed arc joins active slots and may enclose fixed ordinary arcs, and all previously fixed boundary blocks lie to the right of the active slots. In particular $f_0=g_0=g_1=1$.

For $g_v$ with $v\geq 2$, split the two rightmost residual minuses into a dashed arc or two pluses by the displayed dashed-arc identity. The first term contributes $g_{v-2}$. For the second term, the active word is $m^{v-2}pp$. In the ordinary inversion expansion every pairing consumes one of the two pluses and one minus. The lemma gives $1$, $2(v-2)$, and $(v-2)(v-3)$ possibilities for using zero, one, or two of the pluses. These are the coefficients of degree zero, one and two in the lemma’s generating polynomial. After resolving them, the remaining minus counts are $v-2,v-3,v-4$, respectively. Hence
$$
 g_v=2g_{v-2}+2(v-2)g_{v-3}+(v-2)(v-3)g_{v-4},
$$
with terms of coefficient zero omitted. This is the recurrence for the number $I_v$ of involutions on $v$ letters. The two distinguished final letters of an involution can both be fixed, can pair with each other, can pair exactly one of their number with an earlier letter, or can both pair with distinct earlier letters. The initial values agree, so $g_v=I_v$.

For $f_v$ with $v\geq 1$, write the rightmost minus as a star plus $p$. The star term gives $g_{v-1}$. Resolving the ordinary inversions in $m^{v-1}p$ contributes $f_{v-1}+(v-1)f_{v-2}$, using the zero-pair and one-pair cases of the lemma. Thus $f_v=g_{v-1}+f_{v-1}+(v-1)f_{v-2}$, with the last term omitted at $v=1$. This recurrence counts involutions on the $v$ letters and one extra letter. Distinguish the last of the $v$ original letters. It is paired with the extra letter, fixed, or paired with one of the other $v-1$ original letters. These cases are the three terms, so $f_v=I_{v+1}$.

At $q=Q=1$ the standard tensor is $(m+p)^{\otimes N}$. Sum the ordinary expansion over all words, with $k$ ordinary edges, $u$ surviving pluses, and $v$ surviving minuses, where $2k+u+v=N$. The lemma counts $N!/(2^k k!u!v!)$ such terms since each edge forces a unique orientation and the other slots are freely assigned. The boundary conversion contributes $I_{v+1}$ for each term. The exponential generating function is consequently
$$
 \sum_{N\geq0}S_N^{BI}(1,1;1)\frac{z^N}{N!}
 =e^{z^2/2}e^z\sum_{v\geq 0}I_{v+1}\frac{z^v}{v!}
 =(1+z)e^{2z+z^2}.
$$
The final equality uses the involution generating function $e^{z+z^2/2}$, which follows by choosing a set of fixed points and disjoint transpositions, and differentiating. The generating function is also the derivative of $\tfrac12(e^{2z+z^2}+1)$. This is the defining exponential generating function of A000902, so coefficient comparison gives $B_{N+1}$. [A000902, Formula](https://oeis.org/A000902).

The wording immediately before Conjecture 6.5 gives side $n$ for the bisymmetric permutation matrices defining $B_n$, although the recurrence, initial values and sequence reference give side $2n$. Here is a direct check of the latter interpretation. Bisymmetry means the permutation is an involution commuting with the reversing involution on $2n$ letters. On the $n$ reversal pairs it induces an involution. Each fixed pair can be fixed pointwise or swapped, and each transposed pair of pairs can be interchanged in two ways. Their exponential generating function, indexed by $n$, is $e^{2z+z^2}$. A quarter-turn preserves the bisymmetric class, and on it the action has order two since the half-turn fixes all members. The quarter-turn changes a permutation $\pi$ to $r\pi^{-1}=r\pi$, with $r$ the nonidentity reversal, so it has no fixed points for $n\geq1$. Halving the even-board count gives exactly $B_n$. On the literal side-$n$ interpretation, side two has only one quarter-turn orbit and cannot yield $B_2=3$. [Shigechi, §6.3 and Table 1](https://arxiv.org/pdf/1412.7617v1), [A000902, Comments and Formula](https://oeis.org/A000902).

## The remaining unrefined sums

For $t=1$ and $t=2$, the exponential generating functions of $F_N(t)$ are $e^{2z+z^2/2}$ and $e^{3z+z^2}$, respectively. This follows by summing the displayed formula for $F_N$ or by counting pairs and colored singletons. The results are $A_N$ and $C_{N+1}$, with the indices fixed by the constant terms $A_0=C_1=1$ and by differentiating the generating functions to recover the recurrences of §6.3. The known signed-permutation count for $C_{N+1}$ is Hardt and Troyka’s Theorem 4.2 on length $2N$. [Hardt and Troyka, *Restricted Symmetric Signed Permutations*, Theorem 4.2](https://ericegge.net/sproj/rssp.pdf).

Shigechi already explained the stabilized BI and BIII identification after Conjecture 6.5. For $M>N$ the BI rules label every remaining down arrow numerically, so there is no star and there are no dashed arcs. At $q=1$ each such down arrow has vector $m-p$. This is exactly the BIII tensor basis at $q=Q=1$, down to its normalization. The type BI and BIII sums thus agree in the stabilized case. This finishes Theorem 2. [Shigechi, §3.1 and §6.3](https://arxiv.org/pdf/1412.7617v1), [A005425](https://oeis.org/A005425), [A083886](https://oeis.org/A083886).

## Determinants of the coordinate sums

Let $D_n(a,b)$ be the determinant of the $n$ by $n$ tridiagonal matrix with diagonal $a$, upper diagonal $-b$, and lower diagonal $1,2,\ldots,n-1$. Use $D_0=1$. Expanding in the last row gives $D_1=a$ and $D_n=aD_{n-1}+(n-1)bD_{n-2}$ for $n\geq2$. Its exponential generating function is $e^{az+bz^2/2}$. Indeed the recurrence gives the differential equation $G'(z)=(a+bz)G(z)$ and $G(0)=1$. The refined sum in Theorem 1 is $D_N(1+t,t)$, and the equal-parameter BI sum in Theorem 2 is $D_{N+1}(2,2)/2$. The first determinant also follows directly by splitting the matching formula for $F_N(t)$ according to whether the final vertex is unmatched or is joined to one of the other $N-1$ vertices.

## Verification

The proofs are written mathematics. The finite computations use one process of CPython 3.14.4 and exact integers and rational numbers. The main replay constructs the specialized diagram columns, solves the normalized local kernel by spin-word connectivity, and checks triangular change of basis and full coordinate reconstruction through length nine. The independent replay solves the transposed triangular system. It checks all three unit sums through length eleven, weighted ordinary word counts through length nine, rational boundary parameters through length six, and exact spin kernels through length five. At length eleven the three unit sums in types A, equal-parameter BI and BIII are $538078$, $15355232$ and $32957037$. The replays took 3.37 and 0.47 wall seconds on an Intel Core i5-10400. The replay archive at the DOI contains the exact output files and a SHA-256 manifest. Run the following commands in the extracted archive.

```sh
sha256sum -c SHA256SUMS
set -o pipefail
nice -n 10 python3 -I -B code/check_stage1.py | cmp - data/replay.json
nice -n 10 python3 -I -B redteam/check_independent.py |
  cmp - data/independent.txt
```

Written all-size proofs with independent AI review and exact finite checks through chain lengths nine and eleven. Lean formalization and human specialist review are pending.

The results use Shigechi’s normalization at bulk parameter one. The signed-permutation statistic in Conjecture 6.8 and generic bulk parameter remain open here.

OpenAI Codex (9 December 2026) derived the proofs, wrote the exposition and implemented the first replay. A separate OpenAI Codex session audited the mathematics and prior work and implemented an independent exact replay. Gemini reviewed the arguments and replayed the checks. OpenAI Codex prepared this edition. The author takes responsibility for the content as published.

Text and PDF are licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Verification code is licensed [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
