# The first-row criterion for full support and Steinberg vanishing in unipotent tensor squares of finite general linear groups

Letellier and Nam proved that unipotent characters indexed by staircases have every unipotent constituent in their tensor squares. They also showed that the Steinberg constituent occurs whenever the first row of the index has length at most $\lceil n/2\rceil$. They conjectured that precisely these indices give full unipotent support, and that every other index misses the Steinberg constituent. [Letellier–Nam, Theorems 1.1 and 4.3 and Conjectures 1.2 and 4.1](https://alco.centre-mersenne.org/articles/10.5802/alco.434/).

**Theorem 1.** Let $n\ge 1$, let $q$ be a prime power, and let $U^\mu$ be the unipotent irreducible character of $G=\mathrm{GL}_n(\mathbb F_q)$ indexed by $\mu\vdash n$, with $U^{(n)}=1$ and $U^{(1^n)}=\mathrm{St}_G$. If $\mu_1\le\lceil n/2\rceil$, then
$$
\langle U^\mu\otimes U^\mu,U^\tau\rangle_G>0\qquad(\tau\vdash n).
$$
If $\mu_1>\lceil n/2\rceil$, then
$$
\langle U^\mu\otimes U^\mu,\mathrm{St}_G\rangle_G=0.
$$
Thus $\mu_1\le\lceil n/2\rceil$ is equivalent to full unipotent support.

For positivity we choose the number of two-box blocks in Letellier and Nam's root criterion from the column parities of the target $\tau$. For vanishing we apply Harish–Chandra restriction to the stabilizer of the intersection of two large first flag subspaces.

## Positivity

Write $s_\eta,h_j,e_j$ for the Schur, complete and elementary symmetric functions and use the Hall inner product. Write $S^\eta$ for the complex Specht module. For $2r+s=n$, let $B=(S_2)^r$ act on $r$ disjoint pairs, let $\epsilon=\mathrm{sgn}^{\boxtimes r}$, and let $W=S_r\times S_s$ permute the pairs and the singletons separately. The extension $\widetilde\epsilon$ to $B\rtimes W$ acts trivially on $W$. Put
$$
M_\eta(r,s)=\operatorname{Hom}_{B}(\epsilon,S^\eta).
$$
The extension defines the $W$-action on this multiplicity space. In the notation of Letellier–Nam, it is the module $C^\eta_{(1^2)^r(1)^s}$. One can use $\operatorname{Hom}_B(S^\eta,\epsilon)$ instead, as in the dimension formula in their §2.2, by dualizing. Their tensor criterion is unchanged under simultaneous dualization. We use $S_0=\{1\}$.

Apply Theorem 2.10 of Letellier–Nam to the multiset with $r$ copies of $((1^2),(1^2),(1^2))$ and $s$ copies of $((1),(1),(1))$. The respective dimension vectors are the highest root of $D_4$, with central coordinate $2$ and three outer coordinates $1$, and the positive root of $A_1$. With these blocks, the theorem gives positivity for $(\mu,\mu,\tau)$ whenever
$$
(M_\mu(r,s)^{\otimes 2}\otimes M_\tau(r,s))^W\ne0.
$$
Indeed the three multiplicity spaces have the diagonal $W$-action of §2.4. The theorem applies to each prime power $q$ because the nonzero multiplicity polynomial has nonnegative coefficients. [Letellier–Nam, §§2.2–2.4, Theorem 2.10 and Example 2.13](https://alco.centre-mersenne.org/item/10.5802/alco.434.pdf).

For every $r\le\lfloor n/2\rfloor$ we have
$$
\dim M_\mu(r,s)=\langle s_\mu,e_2^r h_1^s\rangle
=K_{\mu',(2^r,1^s)}.
$$
The first equality is Frobenius reciprocity and the Frobenius characteristic of induction from $B$, with the singleton factors understood. The second applies the involution $s_\mu\mapsto s_{\mu'}$, $e_j\mapsto h_j$, followed by Young's rule. If $\mu_1\le\lceil n/2\rceil$, then $\mu$ is dominated by $(n-r,r)$ since $n-r\ge\lceil n/2\rceil$. Conjugation reverses dominance, so $\mu'$ dominates $(2^r,1^s)$. Kostka positivity gives $M_\mu(r,s)\ne0$. Every element of $W$ is conjugate to its inverse, so $M_\mu(r,s)\cong M_\mu(r,s)^*$. It follows that $M_\mu(r,s)^{\otimes2}$ contains a trivial representation.

We now choose $s$ as the number of odd columns of $\tau$ and $r=(n-s)/2$. By Frobenius reciprocity,
$$
\dim M_\tau(r,s)^W
=\dim\operatorname{Hom}_{B\rtimes W}(\widetilde\epsilon,S^\tau)
=\langle s_\tau,h_r[e_2]h_s\rangle.
$$
Here $h_r[e_2]$ is the plethysm. To see the characteristic identity, take a complex vector space $E$ of dimension at least $n$. Project $E^{\otimes n}$ onto the internal sign lines in each pair and then onto invariants under the permutations of pairs and of singletons. This gives
$$
\operatorname{Hom}_{B\rtimes W}(\widetilde\epsilon,E^{\otimes n})
=\operatorname{Sym}^r(\textstyle\bigwedge^2E)\otimes\operatorname{Sym}^s E.
$$
Schur–Weyl duality and the character of symmetric powers give the asserted Schur coefficient.

Let $\beta$ be obtained by rounding the column heights of $\tau$ down to even integers. The rounded heights still form a partition after trailing zeros are omitted, so they are the column heights of a partition $\beta\vdash 2r$. The Schur coefficient of $s_\beta$ in $h_r[e_2]$ is positive. For a direct proof, fix a basis $e_1,\ldots,e_{\dim E}$ and use upper triangular matrices for highest weights. For each column of height $2k$, map $e_1\wedge\cdots\wedge e_{2k}$ to $\operatorname{Sym}^k(\bigwedge^2 E)$ by the equivariant antisymmetrization that groups the wedge factors into pairs. This vector is nonzero, since its image under the map multiplying the pairs in the exterior algebra is $(2k)!$ times the original wedge for unnormalized antisymmetrization. Its weight is $1$ on the first $2k$ diagonal coordinates and $0$ on the others, and the upper unitriangular group fixes it. Their product in $\operatorname{Sym}(\bigwedge^2 E)$ is nonzero because this symmetric algebra is a polynomial ring. It is an upper-unitriangular-invariant vector of weight $\beta$ and degree $r$, so the Schur module of highest weight $\beta$ occurs. If $r=0$, use the empty product $1$.

The skew shape $\tau/\beta$ is a horizontal strip of size $s$ since one box was removed from each odd column. Pieri's rule gives $\langle s_\tau,s_\beta h_s\rangle=1$, and the other Schur terms of $h_r[e_2]$ contribute nonnegatively. Consequently $M_\tau(r,s)^W\ne0$. Together with the invariant in $M_\mu(r,s)^{\otimes 2}$, this verifies both hypotheses of the root criterion and proves positivity for every $\tau$. [Macdonald, Chapter I, §§5, 6, 8 and Appendix A](https://academic.oup.com/book/52932/chapter-abstract/421958234).

## Steinberg vanishing

Let $P_\lambda$ stabilize a flag with successive quotient dimensions prescribed by a partition $\lambda$, so that the first subspace has dimension $\lambda_1$. The Young rule for $\mathrm{GL}_n(\mathbb F_q)$ gives
$$
\pi_\lambda=\operatorname{Ind}_{P_\lambda}^G(1)
=\sum_{\rho\unrhd\lambda}K_{\rho,\lambda}U^\rho.
$$
For instance, this follows from Green's characteristic map with Harish–Chandra induction as multiplication in the symmetric functions for the trivial degree-one label. The trivial of $\mathrm{GL}_j$ corresponds to $s_{(j)}=h_j$, and $U^\rho$ corresponds to $s_\rho$ in that factor. The unitriangular Kostka relation expresses $U^\mu$ as an integral linear combination of $\pi_\lambda$ with $\lambda\unrhd\mu$. [Macdonald, Chapter IV, §3 and (6.8)](https://academic.oup.com/book/52932/chapter-abstract/421958256).

In fact,
$$
\langle\pi_\lambda\otimes\pi_\nu,\mathrm{St}_G\rangle=0
\qquad\text{if }\lambda_1+\nu_1\ge n+2.
$$
The tensor product is the permutation module on pairs of flags of the two types. For a pair of flags let $H$ be their common stabilizer and $J$ the intersection of their first subspaces. Then $\dim J\ge\lambda_1+\nu_1-n\ge2$. Every subspace in either flag other than $0$ contains $J$. Choose a complement $X$ to $J$. The unipotent radical $N=\operatorname{Hom}_{\mathbb F_q}(X,J)$ of the parabolic stabilizing $J$, acting by $j+x\mapsto j+f(x)+x$, lies in $H$. The group $\mathrm{GL}(J)$ acting trivially on $X$ also lies in $H$, since every subspace containing $J$ is the direct sum of $J$ and its intersection with $X$.

Harish–Chandra restriction of the Steinberg representation to the Levi of this parabolic gives
$$
(\mathrm{St}_G)^N\cong\mathrm{St}_{\mathrm{GL}(J)}\boxtimes
\mathrm{St}_{\mathrm{GL}(X)}
$$
as a $\mathrm{GL}(J)\times\mathrm{GL}(X)$-module. When $J$ is the whole space the formula uses the trivial group on $X=0$. The Steinberg representation of $\mathrm{GL}(J)$ is irreducible and nontrivial as $\dim J\ge2$ and $q\ge2$. Thus $(\mathrm{St}_G)^H=0$. Mackey's orbit decomposition and Frobenius reciprocity identify the multiplicity in question with the sum of these fixed-space dimensions. [Digne–Michel, *Representations of Finite Groups of Lie Type*, first edition, Chapter 9, after Definition 9.1](https://www.cambridge.org/core/books/abs/representations-of-finite-groups-of-lie-type/steinberg-character/D6AA6A6A5D0AC93D14E1DE71570D08A9).

If $\mu_1>\lceil n/2\rceil$, each $\lambda,\nu$ from the inverse Kostka expansion has $\lambda_1+\nu_1\ge2\mu_1\ge n+2$. All terms of the expansion vanish against $\mathrm{St}_G$. This proves the second assertion and finishes the proof.

## Verification

The written proof applies at every rank and prime power. Exact finite checks cover ranks 3, 4 and 8 through 12, with independent checks in further cases. Human specialist review and Lean kernel verification remain pending. The archive README gives the data, reproducibility instructions and licence.

OpenAI Codex (GPT-6, 8 December 2026) assisted with the proof, code and exposition. Gemini 4 Neon independently reviewed the argument and ran separate computations. The author takes responsibility for the content as published.
