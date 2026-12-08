# Total nonnegativity for duals of upper combinatorially uniform generalized paving lattices over perfect matroid designs

Tomás Correia · Independent researcher · 8 December 2026 · Version 1.0

## Abstract

We prove Conjecture 4.3 of Brändén and Saud Maia Leite for every upper combinatorially uniform geometric lattice obtained by their generalized paving construction from a perfect matroid design. This includes upper combinatorially uniform paving lattices in all ranks. The dual rank-transition matrix is obtained by reversing and transposing a submatrix of the ambient rank-transition matrix, scaling its rows and columns, and replacing one column by a nonnegative combination of consecutive ambient columns. We give an affine example outside both perfect matroid designs and Dowling geometries.

## Introduction

Brändén and Saud Maia Leite relate the real-rootedness of chain polynomials to total nonnegativity of rank-transition matrices. They proved that the dual of every Dowling lattice is a TN-poset and asked whether the same property holds for the dual of every upper combinatorially uniform geometric lattice. They also introduced generalized paving lattices and proved real-rootedness of their chain polynomials when the ambient geometric lattice is rank uniform. [Brändén and Saud Maia Leite, Theorems 4.1 and 5.9 and Conjecture 4.3, p. 1414](https://doi.org/10.5802/alco.513)

**Theorem 1.** Let $A$ be a finite perfect matroid design of rank $D$, and let $\mathcal H$ be a generalized $(r-1)$-partition of $A$, where $2\le r\le D$. If the $A$-paving lattice $Q=A(\mathcal H,\hat 1,r-1)$ is upper combinatorially uniform, then $Q^{\mathrm{op}}$ is a TN-poset.

**Corollary 2.** The dual of every upper combinatorially uniform paving lattice is a TN-poset.

The proof counts incidences between each retained rank of $A$ and the upper ranks of $Q$. The coatom column of the dual matrix mixes ambient columns in a single rank band. Expanding a minor in this column expresses it as a nonnegative combination of ambient minors with the same column order.

## Proof of Theorem 1

A generalized $(r-1)$-partition is an antichain $\mathcal H$ of proper flats of ambient rank at least $r-1$ such that each ambient flat of rank $r-1$ lies below exactly one member of $\mathcal H$. The poset $Q$ keeps the ranks $0,\ldots,r-2$ of $A$, places $\mathcal H$ at rank $r-1$, and puts the ambient top at rank $r$. Its order is inherited from $A$, and it is a geometric lattice. A perfect matroid design is a geometric lattice in which the number of atoms below a flat depends only on its rank. By Proposition 3.3 and Theorem 3.7, $A$ is rank uniform and its rank-transition matrix $B=(b_{h,i})_{h,i=0}^D$ is totally nonnegative. Here $b_{h,i}$ counts the ambient rank-$i$ flats below any one ambient rank-$h$ flat and is zero for $i>h$. [Brändén and Saud Maia Leite, Proposition 3.3, Theorem 3.7 and Lemma 5.7](https://doi.org/10.5802/alco.513)

Write $a_i=b_{D,i}>0$ and let $m_h$ count members of $\mathcal H$ of ambient rank $h$. Let $T=R(Q^{\mathrm{op}})$, with rows and columns indexed by dual rank. For $1\le n\le r$, put $i=r-n$. We claim that

$$
 a_i T_{n,0}= b_{D,i},\qquad
 a_i T_{n,1}= \sum_{h=r-1}^{D-1}m_h b_{h,i},\qquad
 a_i T_{n,k}= a_{r-k} b_{r-k,i}\quad(2\le k\le r).
$$

For $n\ge2$, every ambient rank-$i$ flat survives in $Q$. Count incidences between those flats and the members of $\mathcal H$ containing them. Each member of ambient rank $h$ contributes $b_{h,i}$, and upper combinatorial uniformity gives exactly $T_{n,1}$ incidences at each surviving flat. Counting instead incidences with the retained rank $r-k$ gives the third formula. For $n=1$, $T_{1,1}=1$, and the generalized partition assigns each ambient rank-$(r-1)$ flat exactly once, so the second formula still holds. The other formulas at $n=1$ follow from $T_{1,0}=1$ and triangularity.

For any minor avoiding row 0, multiply row $n$ by $a_{r-n}$. Extract the factors $a_{r-k}$ from the selected columns $k\ge 2$. If column 1 occurs, expand the determinant linearly in its sum. Every summand is a nonnegative multiple of a minor of $B^{\mathsf T}$ with both index orders reversed. Indeed, the ambient column indices are drawn from $D$ for column 0, from $[r-1,D-1]$ for column 1, and from $r-k$ for columns $k\ge 2$. The ambient row indices $r-n$ also decrease. Reversing both orders introduces cancelling signs. If a minor includes row 0, it vanishes when column 0 is absent and otherwise expands to the minor with row and column 0 removed, with positive sign. Thus every minor of $T$ is nonnegative. $\square$

## Proof of Corollary 2

In a simple rank-$r$ paving matroid, every $(r-1)$-subset is independent, its closure is a unique hyperplane, and every subset of size at most $r-2$ is a flat. The hyperplanes form a generalized $(r-1)$-partition of the Boolean algebra on the atoms. The Boolean algebra is a perfect matroid design. Theorem 1 applies for $r\ge 2$, and the rank-zero and rank-one cases are the one- and two-element chains. This proves the corollary. $\square$

For an explicit form, let $v$ be the number of atoms, $p=v-r$, and $N_s$ the number of hyperplanes of size $s$. The nonzero-index rows $n\ge1$ of $T$ have first column 1 and entries

$$
 T_{n,1}=\sum_{s=r-1}^{v-1} N_s\frac{\binom{p+n}{v-s}}{\binom{v}{v-s}},\qquad
 T_{n,k}=\binom{p+n}{p+k}\quad(2\le k\le r).
$$

The first identity uses the ratio $\binom{s}{r-n}/\binom v{r-n}$. Thus the ambient minors in the proof may also be taken from the ordinary Pascal matrix, with the mixed column using indices between $1$ and $p+1$.

## An affine example

Let the ambient lattice be that of affine subspaces of $\mathbb F_3^6$, with the empty flat at rank 0. Identify its translation space with $\mathbb F_{27}^{2}$. The 28 one-dimensional $\mathbb F_{27}$-subspaces have dimension 3 over $\mathbb F_3$ and partition the nonzero translation vectors. Take all affine cosets of these 28 subspaces, together with all affine planes contained in none of the cosets. These are a generalized 3-partition: every affine plane lies in at most one chosen coset, since two different directions intersect only in zero and different cosets of the same direction are disjoint.

Every line lies in a unique chosen coset and each point lies in one chosen coset for each direction. For a point or line $F$, count the hyperplanes above $F$ by starting with all ambient affine planes above $F$. For each chosen coset through $F$, subtract the number of those planes in the coset and add one. Each count depends only on the rank of $F$, since all the cosets are affine 3-spaces. The numbers of retained rank-2 flats above a point are also constant. Hence the resulting rank-4 lattice is upper combinatorially uniform and Theorem 1 gives total nonnegativity of its dual. This lattice has 729 atoms, lines with 3 points and hyperplanes of sizes 9 and 27. The two hyperplane sizes occur since there are affine plane directions spanning two vectors from different spread directions. The three collinear points give a 3-circuit, so this rank-4 matroid is outside ordinary paving. The varying hyperplane sizes exclude perfect matroid designs. The atom number is different from $4+6|G|$, the atom count of a rank-4 Dowling lattice. [Brändén and Saud Maia Leite, Section 4](https://doi.org/10.5802/alco.513)

## Verification

Theorem 1 is a proof by incidence counting and determinant multilinearity using the stated published results. The affine example has an exact Python cross-check of the spread partition and its matrix by two counts, with every minor checked. Gemini 4 Neon independently checked the argument and reconstructed the affine example using exact arithmetic. See the [replay instructions](REPLAY.md). Human expert review and Lean kernel verification are pending. OpenAI Codex (GPT-6 family) developed the proof, code and draft and prepared this edition. The author takes responsibility for the content as published.
