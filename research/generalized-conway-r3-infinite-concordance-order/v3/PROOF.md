# Infinite smooth concordance order of generalized Conway knots for r = 3–14 and every nonzero twist

**Theorem.** Let $C_{r,n}$ be the generalized Conway knot in the left panel of Golla and Pinzón-Caicedo's Figure 2. Use reduced ordinary Khovanov homology $V_p(K)$ over $\mathbb F_p$, with Sano's quantum convention, the based quotient by the marked dot, and the reduced unknot in grading $(0,0)$. Write $E=\mathsf e$ and $\delta=q+2h$.

**Theorem 1.** Let $r\ge2$ and let $p$ be any odd prime. On the negative twist ray $n<0$, the dimensions of the targets and ranks of

$$
E:V_p^{2,-4}\longrightarrow V_p^{0,0},\qquad
E^2:V_p^{3,-6}\longrightarrow V_p^{-1,2}
$$

are independent of $n$. If both maps are onto at $n=-1$ for some odd prime $p$, then $C_{r,n}$ has infinite order in smooth knot concordance for every nonzero integer $n$. The choice of prime can depend on $r$.

**Theorem 2.** For every integer $3\le r\le14$ and every integer $n\ne0$, $C_{r,n}$ has infinite order in smooth knot concordance. Every positive connected-sum multiple therefore fails to bound a smooth disk in $B^4$.

**Proposition 3.** For $r=8$ and every $n<0$, the mod-three ranks and target dimensions in Theorem 1 are $(12,12)$ and $(3,4)$. On the same seed over $\mathbb F_5$ they are $(12,12)$ and $(4,4)$. At $r=14$ the corresponding pairs are $(21,21)$ and $(6,7)$ over $\mathbb F_3$, and $(21,21)$ and $(7,7)$ over $\mathbb F_5$. In particular the mod-three surjectivity hypothesis fails at two values of $r$ in the nontrivial range of the conjecture. At $r=8$, on the negative twist ray, a reduced unknot $\mathbb F_3[E]$-summand occurs in the homology of the $m$-fold connected sum exactly when the positive integer $m$ is even.

## Source and scope

Marco Golla and Juanita Pinzón-Caicedo posed Conjecture 1.4. The statement here uses their Figure 2 (left) and Sano’s reduced grading.

Golla and Pinzón-Caicedo (17 September 2026, Theorem 1.3) and [Donatone et al. (23 September 2026), Remark 20](https://arxiv.org/abs/2606.30422v2) give independent proofs at $r=2$. Sano (1 December 2026, Theorem 3) proved individual-copy non-sliceness for three absolute twists at $r=3$ and one at $r=4$. The 5 December 2026 releases have precedence for order through $r=6$ and for the mod-three seed criterion. [r = 3](https://doi.org/10.5281/zenodo.24856509) · [r = 4](https://doi.org/10.5281/zenodo.24857849) · [r = 5](https://doi.org/10.5281/zenodo.24859106) · [r = 3–6](https://doi.org/10.5281/zenodo.24860291)

This edition extends the criterion to every odd prime and the unconditional order result to $7\le r\le14$. The nontrivial branches with r ≥ 15 and n ≠ 0 remain open here, up to r ↦ −r−1. Mirroring changes the sign of n. The parameters $r\in\{-2,-1,0,1\}$ and the twists $n=0$ give the unknot. [Parameter conventions and exceptions](https://arxiv.org/html/2009.00522#S3)

## Proof

### Two columns control the negative twist ray

Set $\delta=q+2h$. The two-column argument from the previous version uses unit pivots to put reduced homology on $\delta=-2,0$, with $h\ge-1$ on $\delta=0$, over any odd prime field. In the upper turnback filtration the columns are shifted by $(j,-2j)$. The terminal through column uses $C_{r,0}=U$. The tail $F^2$ has no homology on $\delta=2$, and its homology on $\delta=0$ begins at $h=1$.

Sano’s signed reverse saddles anticommute. The two upper traversals cancel in the term with two upper saddles. The mixed term lowers the upper degree by at most one. From column two to column one its two reverse entries agree, and the projection $(u,v)\mapsto v-u$ kills the diagonal pair. The row-preserving retraction carries this zero through each new crossing, and two crossings preserve the retained signed entries. The tail is therefore $E$-stable and the quotient through upper degree one has the same differential and action for all $n<0$. Its homology receives a surjection on $\delta=0$ by the long exact sequence, with isomorphisms at the two target grades. This gives the constant ranks and target dimensions. [Previous version, §§2–3](https://doi.org/10.5281/zenodo.24860291)

### Why a successful seed obstructs every positive multiple

The ordered pair products in the action commute and square to zero, so $E^p=0$. The signed reverse-saddle sum of a complete traversal cancels at each crossing. This kills the cross term under concatenation, giving the action $E\otimes1+1\otimes E$ on reduced connected-sum homology. Sano’s Theorem 5.42 requires a reduced unknot summand in grading $(0,0)$ for a smooth slice knot.

For graded intervals of lengths $l,m\le p$, represent their tensor product by $k[x,y]/(x^l,y^m)$ with the action of $z=x+y$. A length-$p$ factor gives a free module over $k[z]/(z^p)$ by substituting $x=z-y$. If $l+m\le p+1$, the strong Lefschetz isomorphisms pair the ends of each interval about the common center. Otherwise tensor the exact sequence from the shifted length-$(p-m)$ kernel of the free cover of the length-$m$ interval with the length-$l$ interval, taking $l\le m<p$. The kernel tensor is in the Lefschetz range. Graded Schanuel compares that kernel with the kernel of the graded free cover of the product. A nonfree interval’s kernel has center higher by $p/2$, so every short output interval has center equal to the sum of input centers.

A diagonal-zero block of length $l$ starting at homological degree $b$ has center $b+l-1$. The two seed surjections exclude lengths one and two at bottom degree $-1$ and singletons at degree zero. All short diagonal-zero blocks have positive center. Only diagonal-zero factors can contribute to diagonal zero of a tensor power, and positive short centers survive every tensor power. This excludes the required singleton in grade $(0,0)$ for every positive multiple. Mirroring handles $n>0$.

### Exact seed ranks and the characteristic-three parity

The following pairs are rank/target dimension at $n=-1$. Characteristic three suffices at $r=3,4,5,6,7,9,10,11,12,13$. Their first-target dimensions, in order, are $4,6,7,9,10,13,15,16,18,19$, and their second-target dimensions are $1,2,2,3,3,4,5,5,6,6$. Both maps attain those dimensions.

- At $r=8$, the pairs are $12/12,3/4$ over $\mathbb F_3$ and $12/12,4/4$ over $\mathbb F_5$.
- At $r=14$, the pairs are $21/21,6/7$ over $\mathbb F_3$ and $21/21,7/7$ over $\mathbb F_5$.

At $r=8$, the extra map $E:(1,-2)\to(-1,2)$ has rank $4/4$ over $\mathbb F_3$ for all negative twists. Alongside the rank $3/4$ of $E^2$, this leaves exactly one short block of center zero, of length two. Its square has a free length-three interval generated by $1$ in $\mathbb F_3[x,y]/(x^2,y^2)$ and a centered singleton generated by $x-y$. Free factors stay free. Thus only even positive tensor powers contain the mod-three reduced unknot summand. Characteristic five obstructs smooth sliceness for every positive multiple.


[Complete frozen proof](https://github.com/Toolbloxindex/solved-problems/blob/main/research/generalized-conway-r3-infinite-concordance-order/v3/STAGE-8-CHARACTERISTICS.md) · [Replay guide](https://github.com/Toolbloxindex/solved-problems/blob/main/research/generalized-conway-r3-infinite-concordance-order/v3/REPLAY.md)

## Credits and license

OpenAI Codex (GPT-6) developed the proof, code and exposition, and reviewed the proof and replayed the certificates in a separate session. Codex prepared this edition.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Computational code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## Verification

Computer-assisted written proof with independent AI review and exact finite checks. Human expert verification and Lean formalization remain pending.

The Stage 8 review replayed nine exact checks and verified all 24 manifest entries. Two matrix constructions share the dotted Frobenius model and the incremental code for long boxes. The review used separate elimination for selected full-complex ranks and checked the tensor lemma on 549 pairs of intervals. The written transfer and tensor arguments give the infinite twist and connected-sum ranges. The compact references credit all four authors of the Lefschetz source. The frozen manuscript retains its reviewed bytes.

## References

- [Marco Golla and Juanita Pinzón-Caicedo, The Conway knot has infinite order in smooth concordance (2026), Conjecture 1.4 and Figure 2](https://arxiv.org/abs/2609.22378v1)
- [Taketo Sano, y-ified Khovanov homology, Koszul duality, and knot concordance (2026), Theorems 3 and 5.42](https://arxiv.org/abs/2612.02249v1)
- [Chris McDaniel, Shujian Chen, Anthony Iarrobino and Pedro Macias Marques, Free extensions and Lefschetz properties (2018 preprint), Lemma 2.12 and §2.2](https://arxiv.org/abs/1807.05869v2)
- [Nathan M. Dunfield, Robert Lipshitz and Dirk Schütz, Local equivalence and refinements of Rasmussen’s s-invariant (2025 preprint), Lemma 2.15](https://arxiv.org/abs/2312.09114v3)
- Marco Golla and Juanita Pinzón-Caicedo posed Conjecture 1.4. The statement here uses their Figure 2 (left) and Sano’s reduced grading.
