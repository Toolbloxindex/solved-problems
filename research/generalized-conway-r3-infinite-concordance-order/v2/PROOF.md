# A one-seed criterion for generalized Conway knots and infinite smooth concordance order for r = 3–6, every nonzero twist

**Theorem.** Let $C_{r,n}$ be the generalized Conway knot in the left panel of Figure 2 of Golla and Pinzón-Caicedo. For integers $r\ge2$ and $n<0$, let $V_{r,n}=\widetilde{\mathrm{Kh}}(C_{r,n};\mathbb F_3)$ in Sano’s convention, with the reduced unknot in grading $(0,0)$. Write $E=\mathsf e$, of bidegree $(-2,4)$, and $\delta=q+2h$.

1. The homology of the horizontal-smoothing column and $V_{r,n}$ vanish on $\delta=0$ in homological degrees $h<-1$.
2. At fixed $r$, the target dimensions and ranks of $E\colon V_{r,n}^{2,-4}\to V_{r,n}^{0,0}$ and $E^2\colon V_{r,n}^{3,-6}\to V_{r,n}^{-1,2}$ are independent of $n<0$. If both maps are surjective at $n=-1$, then every $C_{r,n}$ with $n\ne0$ has infinite order in smooth knot concordance.
3. For every integer $3\le r\le6$ and every integer $n\ne0$, $C_{r,n}$ has infinite order in smooth knot concordance. Every positive connected-sum multiple therefore fails to bound a smooth disk in $B^4$.
4. For integers $r\ge2$ and $n\ne0$, the Jones polynomial of $C_{r,n}$ has breadth $4r+2|n|$.

## Source and scope

Marco Golla and Juanita Pinzón-Caicedo posed Conjecture 1.4. The statement here uses their Figure 2 (left) and Sano’s reduced grading.

Golla and Pinzón-Caicedo’s Theorem 1.3 and [Donatone et al., Remark 20](https://arxiv.org/abs/2606.30422v2) give independent proofs at $r=2$. Sano’s Theorem 3 covers individual-copy non-sliceness for three absolute twists at $r=3$ and one at $r=4$. The December 5, 2026 releases have precedence for infinite order at [r = 3](https://doi.org/10.5281/zenodo.24856509) · [r = 4](https://doi.org/10.5281/zenodo.24857849) · [r = 5](https://doi.org/10.5281/zenodo.24859106). This edition adds $r=6$ and a criterion for every $r\ge2$. The two seed surjections for r ≥ 7 remain open here. The parameter symmetry r ↦ −r−1 covers the other nontrivial branches, and mirroring changes the sign of n.

## Proof

### The horizontal cutoff

Contract the four lower two-strand boxes of signed lengths $(r+1,-r,-r-1,r)$ to through and horizontal terms using dotted delooping and Gaussian elimination. Let $(a,b,c,d)$ be their local degrees. Positive through terms occur at $a=0$ or $d=0$, and negative through terms occur at $b=r$ or $c=r+1$. The upper horizontal closure has two circles when all four terms are horizontal. Otherwise the number of circles is the number of through terms.

At fixed $h\le-2$ on the unknot diagonal, the total lower degree is $t=h+2r+1$. The two negative endpoints cannot both occur. Put $x=r-b$ and $y=r+1-c$. A target with no positive through term has $a,d\ge1$ and $x+y=a+d-h\ge a+d+2$. Order these targets by $(W,-a-d)$, where the incoming marginal costs of $W$ in box order are $(a,x,y,d)$. The function $W$ is the sum of those marginal costs along the four coordinate axes. Write $u=\min(a,d)$.

If $x,y>u$ and $u=1$, the predecessor with the smaller positive degree set to zero splits the marked circle. Its internal dot arrows vanish and the reduced saddle gives a unit coefficient at the desired target. If $x,y>u$ and $u\ge2$, decrement that positive degree. The other positive arrow costs more, while either negative arrow costs at least $u$ and in a tie has smaller output $a+d$. If $\min(x,y)\le u$, decrement the negative box of smaller deficit. Its degree is positive by $t\le2r-1$. The other deficit is at least $u+2$, so every competing arrow costs more. A negative endpoint merge still has a unit coefficient on the undotted source. In each case the desired target is the first output. Eliminating in reverse order gives every such target as a boundary.

When a target has a positive through term, it must have one negative through term. Replace that negative endpoint by its last horizontal term and dot every unmarked circle. Internal dot arrows vanish. The other negative endpoint cannot compete, since its predecessor degree would force $h\ge-1$. The endpoint split gives the desired target with unit coefficient. A competing positive endpoint can contribute only to the class of targets already eliminated. This proves the cutoff. The upper filtration shifts horizontal columns by $(j,-2j)$ and ends in shifted unknot homology. The columns are supported on diagonals $-2,0$, and the tail $F^2$ of columns $j\ge2$ has no diagonal-zero class below $h=1$.

### Why two columns suffice

For an upper box with $k=2|n|$ crossings, the two passes in the based traversal have signed reverse-saddle words $(A_1,\ldots,A_k)$ and $(-A_k,\ldots,-A_1)$. Terms of Sano’s ordered sum using two upper saddles cancel by anticommutation and $\Xi_k^2=0$, where $\Xi_k=\sum A_i$. If the first exterior word sums to $L$, its complement sums to $-L$. The mixed term is $2\Xi_k L$ and lowers the upper degree by at most one.

At $k=2$, the two degree-one terms have a common incoming undotted coordinate. After cancelling it, projection is $(u,v)\mapsto v-u$. The two reverses from the terminal term have equal coefficients because the cube sign compensates for the opposite traversal sign. They project to zero. When another crossing is prepended, the retained inclusions lie in the new zero row, where the contracting homotopy vanishes. The new reverse kills them, and old reverses transfer through the old contraction first. Thus the entry from column two to one stays zero. Two insertions restore the old traversal signs and dot substitutions on the retained terms. The quotient $Q_r$ by $F^2$ therefore carries the same differential and induced $E$ at every negative twist. See Sano’s equation (4.16) and Propositions 4.88, 4.93 and 4.101 for the action, its transfer and the reduced quotient.

On diagonal zero, the homology map to $H(Q_r)$ is onto since the next degree at fixed $q$ is on diagonal two, absent from $H(F^2)$. It is an isomorphism at $h=0,-1$ by the cutoff for the tail. It commutes with $E$ and $E^2$. The full maps thus have the same ranks and target dimensions as the two quotient maps.

### The order obstruction and seeds

In characteristic three, $E^3=0$. On a reduced connected sum, $E$ acts as $E\otimes1+1\otimes E$ since the complete reverse-saddle sum on each factor is zero. A length-three Jordan block tensored with any block gives only length-three blocks. A pair of length-two blocks gives a length-three block and a singleton whose homological center is the sum of their centers. Surjectivity of $E^2$ onto degree $-1$ removes short blocks meeting that degree, and surjectivity of $E$ onto degree zero excludes a singleton there. All short blocks on diagonal zero therefore have positive center. Nonpositive diagonal support and this center property persist in every positive tensor power. This excludes the degree-$(0,0)$ unknot summand required by Sano’s Theorem 5.42 for a smooth slice disk. Mirroring gives the conclusion at positive twists.

At $n=-1$, the pairs below give (rank, target dimension) over $\mathbb F_3$.

| $r$ | $E$ | $E^2$ |
|---:|:---:|:---:|
| 3 | (4, 4) | (1, 1) |
| 4 | (6, 6) | (2, 2) |
| 5 | (7, 7) | (2, 2) |
| 6 | (9, 9) | (3, 3) |

### Jones breadth

For $s=|n|$, let $D=-A^2-A^{-2}$ and let $H_r$ be the bracket of the upper horizontal closure with a factor $D$ per circle. Adequacy at both monochromatic states gives endpoints $\pm(8r+4)$ for $H_r$. The through closure has bracket $D$. The negative full twist has eigenvalues $A^{-2}$ and $A^6$ on the through and turnback channels, so the bracket is $A^{-2s}D+(A^{6s}-A^{-2s})H_r/D$. Its extreme exponents are $-8r-2-2s$ and $8r+2+6s$. Removing one circle factor and passing to the Jones variable gives breadth $4r+2s$. The exact proof and certificate archive give the diagram conventions, the local contraction and the integer bracket checks.


[Complete frozen proof](https://github.com/Toolbloxindex/solved-problems/blob/main/research/generalized-conway-r3-infinite-concordance-order/v2/STAGE-7-UNIFORM.md) · [Replay guide](https://github.com/Toolbloxindex/solved-problems/blob/main/research/generalized-conway-r3-infinite-concordance-order/v2/REPLAY.md)

## Credits and license

OpenAI Codex (GPT-6) developed the proof, code and exposition, and reviewed the proof and replayed the certificates in a separate session. Codex prepared this edition. The author takes responsibility for the content as published.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Computational code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## Verification

Computer-assisted written proof with independent AI review and exact finite checks. Human expert verification and Lean formalization remain pending.

At $r=6,n=-1$, the two quotient images have echelon minors of determinants 2 and 1 modulo three. Two tangle reductions agree on all bigraded dimensions and induced ranks at $n=-1,-2,-3,-4$. They share the same marked dotted Frobenius model. The independent graph checker verified 32,109 finite pivots. The infinite ranges follow from the written arguments.

## References

- [Marco Golla and Juanita Pinzón-Caicedo, The Conway knot has infinite order in smooth concordance (2026), Conjecture 1.4 and Figure 2](https://arxiv.org/abs/2609.22378v1)
- [Taketo Sano, y-ified Khovanov homology, Koszul duality, and knot concordance (2026)](https://arxiv.org/abs/2612.02249v1)
- [Dror Bar-Natan, Fast Khovanov Homology Computations (2006 preprint), Lemmas 4.1–4.2](https://arxiv.org/abs/math/0606318v1)
- [Nathan M. Dunfield, Robert Lipshitz and Dirk Schütz, Local equivalence and refinements of Rasmussen’s s-invariant (2025 preprint), Lemma 2.15](https://arxiv.org/abs/2312.09114v3)
- Marco Golla and Juanita Pinzón-Caicedo posed Conjecture 1.4. The statement here uses their Figure 2 (left) and Sano’s reduced grading.
