# Degree-two dual numbers for equal-charge row and column Specht modules of two hooks of shape (e+1, 1^e)

Tomás Correia · Independent researcher · Version 1.0

**Abstract.** For every field and every finite quantum characteristic e at least three, the row and column Specht modules of the equal-charge level-two cyclotomic quiver Hecke algebra of affine type A indexed by two identical hooks, each with a first row of length e plus one and e further rows of length one, both have graded endomorphism algebra isomorphic to the dual numbers over the field with square-zero generator in degree two, and hence are indecomposable as ungraded modules, by a written proof using leading terms and degree-preserving residue deletion with exact finite checks and independent AI review.

## Introduction
Speyer and Sutton classify decomposable bihook Specht modules of size at most twice the quantum characteristic and construct infinite families of larger decomposable modules. Their Conjecture 4.2 asks whether Theorems 3.8 and 4.1 exhaust the decomposable bihooks when the quantum characteristic and the field characteristic are both different from two. Muth, Speyer and Sutton give the characteristic-two criterion on the families in Theorem 4.1 and extend the conjecture to characteristic two in the remark after Corollary 5.16. [Speyer and Sutton, Theorems 3.8 and 4.1 and Conjecture 4.2][SS], [Muth, Speyer and Sutton, Corollary 5.16 and following remark][MSS]

**Theorem 1.** Let $F$ be a field and let $e\geq 3$ be finite. Let $R$ be the level-two cyclotomic quiver Hecke algebra over $F$ of affine type $A_{e-1}^{(1)}$, with equal charges and $4e+2$ strands. Set
$$
\lambda=((e+1,1^e),(e+1,1^e)).
$$
The row and column Specht modules of shape $\lambda$ each have graded endomorphism algebra isomorphic to $F[\varepsilon]/(\varepsilon^2)$ with $\deg\varepsilon=2$. Both are indecomposable as ungraded $R$-modules.

This family has size $4e+2$ and is invariant under reversed conjugation. Its legs have length $e$. It therefore lies outside the families in Theorems 3.8 and 4.1 and Corollary 5.16, and outside the smaller equal-hook range of Speyer and Sutton's Proposition 4.5. Theorem 1 gives one infinite family in the indecomposable direction of the conjecture. The GAP remark immediately after Conjecture 4.2 reports indecomposability on the finite overlap with quantum characteristics $3,4,5$ and field characteristics $0,3,5$. It gives no graded endomorphism algebra for this family. The remaining bihooks in the conjecture are outside the scope of the theorem. [Speyer and Sutton, Proposition 4.5][SS], [Muth, Speyer and Sutton, Corollary 5.16][MSS]

The cyclic-vector presentation of Kleshchev, Mathas and Ram makes the endomorphism problem a calculation in a sixteen-dimensional weight space. We use a filtration by the length of the tableau permutation to bound the possible images of the generator. A degree-preserving deletion of one residue establishes that the degree-two image satisfies the relations. [Kleshchev, Mathas and Ram, Definition 5.9 and Corollary 6.27][KMR]

For Hecke parameters over $F$ of quantum characteristic $e$ and with equal charges, including the degenerate case at $q=1$ and $e=\operatorname{char}F$, Theorem 1 applies to the corresponding type-$B$ Specht modules under the Brundan–Kleshchev isomorphism and the identification of Specht modules in Kleshchev, Mathas and Ram. [Brundan and Kleshchev, Main Theorem][BK], [Kleshchev, Mathas and Ram, Theorems 6.23 and 7.19][KMR]

## The cyclic presentation and the length filtration

Translate the common charge to zero. Label the boxes by $0,1,\ldots,4e+1$ in the row-initial tableau, component by component. Write $A,B,C,D$ for the chains consisting of the first row and then the leg of each component, excluding the corners from the legs. The labels of the four chains are consecutive intervals in that order. Their lengths are $e+1,e,e+1,e$. A standard tableau is a shuffle of the chains in which the first box of $A$ precedes the first box of $B$ and the first box of $C$ precedes the first box of $D$. We write a tableau as the sequence of its box labels in the order they are filled. Put $m=2e+1$.

Write $r(x)$ for the residue of box $x$. Along each arm the sequence of residues is $(0,1,\ldots,e-1,0)$ and along each leg it is $(e-1,e-2,\ldots,1,0)$. Let $U$ be the concatenation of the arm and leg sequences and put $W=UU$. For a label sequence $t$, its weight is the residue sequence read along $t$. Write $s_i$ for the swap of positions $i,i+1$, with positions starting at zero. Let $w_t$ be the permutation that reorders the initial sequence into $t$, and let $z$ be the row Specht generator of weight $W$. The standard basis consists of $v_t=\psi_{w_t}z$, using one reduced expression per tableau. We measure its degree relative to $z$:
$$
D(t)=\sum_{\substack{i<j\\t_i>t_j}} -a_{r(t_i),r(t_j)},
$$
where $a_{rr}=2$, $a_{rs}=-1$ for distinct adjacent residues in the cycle, and $a_{rs}=0$ otherwise. This follows by adding the degrees of the crossings in a reduced expression. In particular, every inverted pair contributes once. Write $L(t)=\ell(w_t)$ for the number of inverted pairs. [Kleshchev, Mathas and Ram, §§2–3 and Corollary 6.24][KMR]

Apart from the idempotent relations specifying $W$, the defining relations on $z$ are as follows.

- $y_i z=0$ at every position.
- $\psi_i z=0$ when $i,i+1$ belong to the same chain in the initial tableau.
- $G_0 z=G_m z=0$, where $G_u=\psi_u\psi_{u+1}\cdots\psi_{u+e}$.

The second group comprises the same-row relations and the Garnir relations below the corners. Every row below a corner has length one. Its Garnir belt has two boxes, so the relation is one crossing. In a corner belt the lower row has one box and can contain no brick of length $e$. Thus there is only one brick coset in the Garnir sum, and the crossing word moves the first leg box left across the arm. The operators in the second and third groups have degree one on the weight $W$. For $G_u$, the strand of residue $e-1$ crosses one strand of every residue and one extra strand of residue zero. Its total degree is $-a_{e-1,0}=1$. [Kleshchev, Mathas and Ram, Definition 5.9 and Corollaries 6.26–6.27][KMR]

**Lemma 2.** A word of $q$ crossings, with any dots and idempotents, applied to $z$ belongs to the span of $v_t$ with $L(t)\leq q$. For a word of exactly $q$ crossings and no dots, its component of length $q$ is $v_t$ if the word is reduced and gives a standard tableau $t$, and is zero otherwise.

**Proof.** Move dots to the right by the mixed relations. Every correction removes a crossing. Braid moves agree up to terms with fewer crossings, and a quadratic relation removes two crossings and may leave dots. Thus a nonreduced word can be shortened, and reduced expressions for a fixed permutation agree modulo shorter words. This uses the word and deletion properties for adjacent transpositions. If a reduced word gives a nonstandard tableau, inspect its four chains. If a chain is out of order, it has an inverted pair of consecutive initial labels $i,i+1$. The permutation then has a reduced expression with rightmost factor $s_i$, giving a defining relation. If every chain is in order, a nonstandard tableau places a first leg box before its corner and hence before the entire arm. Moving that box before its arm in the initial tableau reverses precisely its $e+1$ pairs with that arm. Each pair is an inversion of the given tableau, so the corner permutation is a length-additive right factor. Its crossing word is $G_u$, again a defining relation. Induction on $q$ proves the assertion. [Kleshchev, Mathas and Ram, relations (3.2)–(3.10)][KMR]

**Lemma 3.** The coefficients of $y_i v_t$ at length $L(t)-1$ come from equal-residue inverted pairs of $t$ with one endpoint at position $i$. Swapping that pair must give a standard tableau of length $L(t)-1$. Each such swap contributes a unit, $1$ or $-1$, to its resulting tableau.

**Proof.** Move the dot from the top of a reduced diagram towards the generator. The term in which the dot passes every crossing kills $z$. A correction at an equal-residue crossing removes precisely that crossing, and the two labels of the crossing are interchanged at the top. The dot meets that crossing exactly when its starting position is an endpoint of the pair. Every inversion appears at one crossing in a reduced word. Lemma 2 determines the length-$L(t)-1$ term of the corrected word. Distinct pairs give distinct permutations, so each surviving coefficient is a unit. [Kleshchev, Mathas and Ram, mixed relations in §3][KMR]

In particular, a word of $q$ crossings applied to $v_t$ has a length-$L(t)+q$ term only when the concatenated word is reduced and its tableau is standard. Its coefficient is then $1$. Two different tableaux of the same starting length give different top permutations under the same word.

## Deleting a residue

For a crossing relation, call $s_iW$ its target weight. For a corner relation, the target weight is obtained from $W$ by moving the first residue of the relevant leg left across its arm. Call these the crossing and corner target weights.

**Lemma 4.** Let $a,b,c,d$ be four consecutive nonzero residues in the linear list $1,\ldots,e-1$, in that order. Consider $W$ or a target weight whose crossing avoids these four residues or whose moved leg residue is outside them. Delete the residue $b$ and relabel each residue above it by subtracting one. This deletion maps the standard tableaux of that weight injectively to standard tableaux of the corresponding shape for $e-1$, preserving relative degree. The new weight is the initial weight or a target weight of the same kind for $e-1$.

**Proof.** Restrict the weight to the four displayed residues. The resulting word is
$$
 (a b c d)(d c b a)(a b c d)(d c b a).
$$
A tableau fills it with two forward chains $a b c d$ and two backward chains $d c b a$. In its first ascending run the first three letters $a b c$ must belong to one forward chain. Before the middle letters of the first descending run, that chain either waits at $d$ or has finished, and the other forward chain still waits at $a$. Hence the $c,b$ in the first descending run must be from a single backward chain. Read the word and the four chains backwards to obtain the same assertion for the last two runs. Thus in each run the middle pair consists of consecutive boxes from the same chain. They are consecutive in the full tableau as well, since $b$ and $c$ were consecutive there before the crossing or leg move and neither was moved.

Delete the four $b$-boxes. Each arm and leg loses one box in its interior, so the resulting chains and their corner conditions are those for $e-1$. The crossing or leg move commutes with the deletion, with the corresponding new indices. The deleted box can be restored next to its $c$-box, with the order determined by the chain, so deletion is injective.

For the degree, group each $b$-box with its $c$-box. Each pair is consecutive both in the initial tableau and in the given tableau. A pair of these two-box blocks is therefore either inverted in all four comparisons or in none. The contribution for an inverted pair of blocks is $-2-2+1+1=-2$, the contribution of the two remaining $c$-boxes. Comparisons with a box of residue $a$ retain the contribution $1$ per inversion, now from adjacency with $c$. They have the same inversion status because each deleted box was paired with its neighbor. Comparisons with residue $d$ and all other contributions are unchanged. This proves degree preservation. $\square$

**Lemma 5.** Every standard tableau at a crossing or corner target weight has relative degree at most one.

**Proof.** The finite cases $3\leq e\leq 9$ are given by the prefix recurrence and output in the Verification appendix. For $e\geq 10$, a crossing involves a pair of consecutive residues modulo $e$. After excluding them from $1,\ldots,e-1$ there is an interval of at least four consecutive residues. Indeed, the remaining $e-3$ or more residues lie in at most two intervals, and $e-3\geq 7$. In the corner case exclude $e-1$, the moved residue, and take any length-four interval in $1,\ldots,e-2$. Apply Lemma 4 repeatedly to reduce to the finite cases. $\square$

## The endomorphism ring

**Lemma 6.** The sixteen tableaux of weight $W$ are those in the following table. A power of a chain letter means that many consecutive boxes from that chain, in chain order. Put $P=3e^2+2e$ and $Q=(2e+1)^2$.

| $j$ | Tableau $t_j$ | $L(t_j)$ | $D(t_j)$ |
| --- | --- | ---: | ---: |
| 0 | $A^{e+1}B^eC^{e+1}D^e$ | $0$ | $0$ |
| 1 | $A^{e+1}B^{e-1}CBC^eD^e$ | $1$ | $-2$ |
| 2 | $A^eCB^{e-1}ABC^eD^e$ | $2e$ | $0$ |
| 3 | $A^eCB^eAC^eD^e$ | $2e+1$ | $-2$ |
| 4 | $A^eCD^{e-1}ADC^eB^e$ | $P$ | $0$ |
| 5 | $A^eCD^eAC^eB^e$ | $P+1$ | $-2$ |
| 6 | $A^{e-1}BCAB^{e-2}ABC^eD^e$ | $2e+1$ | $-2$ |
| 7 | $A^{e-1}BCAB^{e-1}AC^eD^e$ | $2e+2$ | $-4$ |
| 8 | $C^eAB^eCA^eD^e$ | $P$ | $0$ |
| 9 | $C^eAB^{e-1}CBA^eD^e$ | $P+1$ | $-2$ |
| 10 | $C^eAD^{e-1}CDA^eB^e$ | $Q-2$ | $2$ |
| 11 | $C^eAD^eCA^eB^e$ | $Q-1$ | $0$ |
| 12 | $C^{e+1}D^{e-1}ADA^eB^e$ | $Q-1$ | $0$ |
| 13 | $C^{e+1}D^eA^{e+1}B^e$ | $Q$ | $-2$ |
| 14 | $C^{e-1}DACD^{e-2}CDA^eB^e$ | $Q-1$ | $0$ |
| 15 | $C^{e-1}DACD^{e-1}CA^eB^e$ | $Q$ | $-2$ |

**Proof.** Each row preserves chain order and the corner conditions. Reading its residues gives $W$ by the two chain sequences of §2. For $e=3,4$ the prefix recurrence gives exactly these sixteen rows. For $e\geq 5$, Lemma 4 with $(a,b,c,d)=(1,2,3,4)$ bounds the number by sixteen. In each row, deleting the box of residue $2$ from each chain shortens its long run containing residue $2$ by one. This gives the same row for $e-1$. Hence its degree is the one computed at $e=4$. To obtain the length column, multiply the two run lengths for each pair of runs with the earlier chain later in the alphabet, then sum these products. This counts every inversion by its two chains. $\square$

**Proof of Theorem 1.** A homogeneous endomorphism of degree $h$ sends $z$ to a combination of $v_{t_j}$ with $D(t_j)=h$. The coefficients in that combination are subject to the defining relations of §2. In each degree, take the columns in their order below. They have weakly decreasing lengths.

| $h$ | Column $j$ | Relation | Output coordinate |
| ---: | ---: | --- | --- |
| $-4$ | 7 | $y_{2e}$ | $t_6$ |
| $-2$ | 15 | $\psi_{e-2}$ | $s_{e-2}t_{15}$ |
| $-2$ | 13 | $y_e$ | $t_{11}$ |
| $-2$ | 5 | $y_{2e}$ | $t_4$ |
| $-2$ | 9 | $y_{2e}$ | $t_8$ |
| $-2$ | 3 | $y_{2e}$ | $t_2$ |
| $-2$ | 6 | $y_{e-1}$ | $t_2$ |
| $-2$ | 1 | $y_{2e}$ | $t_0$ |
| $0$ | 11 | $y_{2e+1}$ | $t_{10}$ |
| $0$ | 12 | $y_e$ | $t_{10}$ |
| $0$ | 14 | $y_{e-1}$ | $t_{10}$ |
| $0$ | 8 | $G_m$ | $(s_m\cdots s_{m+e})t_8$ |
| $0$ | 4 | $\psi_{e-1}$ | $s_{e-1}t_4$ |
| $0$ | 2 | $\psi_{e-1}$ | $s_{e-1}t_2$ |

For the dot rows, the pairs of positions swapped in the selected column, in table order, are
$$
\begin{gathered}
(2e,2e+1),\ (e,2e+1),\ (2e,2e+1),\ (2e,2e+1),\
(2e,2e+1),\ (e-1,e+1),\ (2e,2e+1),\\
(2e,2e+1),\ (e,2e),\ (e-1,e+1).
\end{gathered}
$$
They have equal residues and each swap reduces the length by one. For the length ties at degree $-2$, columns 5 and 9 have different length-$P$ output tableaux under a single swap at $2e$. Columns 3 and 6 can both give $t_2$ but their pairs have disjoint endpoints. At degree zero, the three pairs reaching $t_{10}$ isolate columns 11, 12 and 14 using the indicated positions $2e+1,e,e-1$. All of these statements follow by comparing the two sequences of chain labels in the tableau table and using the next label of that chain at each occurrence. Lemma 3 gives a unit in the selected column.

For the single crossings, the swaps are ascents between different chains and preserve standardness. They swap $C,D$ in column 15 and $A,C$ in columns 4 and 2. For $G_m$, the segment beginning at position $m$ in $t_8$ starts with $CA^eD$. The crossing word moves that $D$ left across $CA^e$, increasing the length at every swap. The $C$ corner is already in the prefix $C^eAB^e$, so the result is standard. Lemma 2 gives the top coefficient $1$ for these rows. No equal-length competitor contributes to that top permutation, and no shorter column contributes to any selected coordinate in the table. The relations therefore eliminate the fourteen columns in the indicated order, over every field.

The degree-zero column $t_0$ is the identity image $z$. In degree two the sole candidate is $v_{t_{10}}$. The dots kill it since its weight has no vector of relative degree four. Every other relation has degree one at $W$, and its target weight has no vector of relative degree three by Lemma 5. Thus $z\mapsto v_{t_{10}}$ defines a nonzero endomorphism $\varepsilon$ of degree two. Its square is zero since an endomorphism of degree four would have to send $z$ to a vector of relative degree four in weight $W$.

Every ungraded endomorphism is the sum of its homogeneous components because $S^\lambda$ is finite dimensional and the action is graded. Hence its endomorphism algebra is the two-dimensional algebra in the statement. This algebra is local, so a nontrivial direct-sum splitting is impossible. The shifted graded duality for the column Specht sends the graded endomorphism algebra to its opposite, which here is the same algebra. $\square$ [Kleshchev, Mathas and Ram, Theorem 7.25][KMR]

## Verification

The finite enumeration used in Lemmas 5 and 6 follows this recurrence. Given a weight $w$ and the four ordered chains from §2, start with the empty prefix and four unused chains. At step $k$, append the first unused box of any chain with residue $w_k$. For a leg chain, also require that its corner has already been used. Remove the appended box from its unused chain and recurse. At the end, record the resulting tableau and the sum $D(t)$ from §2. This enumerates every standard tableau of the required weight exactly once by considering its next box. The input weights are $W$, the swaps of positions $i,i+1$ of $W$ for every same-chain pair, and the two corner weights of §3. The maxima below are over the nonempty weight spaces in each group.

| $e$ | Initial tableaux | Crossing weights | Total crossing tableaux | Maximum crossing degree | Second corner tableaux | Maximum second corner degree |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 16 | 10 | 52 | 1 | 24 | 1 |
| 4 | 16 | 14 | 52 | 1 | 18 | 1 |
| 5 | 16 | 18 | 52 | 1 | 18 | 1 |
| 6 | 16 | 22 | 52 | 1 | 18 | 1 |
| 7 | 16 | 26 | 52 | 1 | 18 | 1 |
| 8 | 16 | 30 | 52 | 1 | 18 | 1 |
| 9 | 16 | 34 | 52 | 1 | 18 | 1 |

The first corner weight has no tableau because it starts with the nonzero residue $e-1$, whereas the first box must be a corner. The recurrence also checks the sixteen tableau rows and the selected leading terms. The replay compares the selected coefficients against separately implemented integral KLR action matrices at $e=3,\ldots,8$. The bounded comparisons check the tabulations and the written argument handles unrestricted $e$. The separate review checker removes cells in reverse entry order and computes degrees directly from the addable and removable nodes of the intermediate bipartitions. It independently checks the seed multiplicities, target degree bounds and leading-coordinate elimination for $3\leq e\leq24$. The source and replay archives give the exact programs and integral matrices. Run the following in the extracted replay directory with CPython 3.14.4 on x86-64.

```sh
nice -n 10 python3 -I -B code/verify_stage2.py
nice -n 10 python3 -I -B code/verify_stage2.py --through 18
nice -n 10 python3 -I -B code/redteam_stage2.py
sha256sum -c SHA256SUMS
```

Written proof with exact finite checks and independent AI review. Human expert review and Lean kernel verification are pending.

OpenAI Codex (GPT-6, serving variant unspecified) developed the proof, programs and draft. A separate Codex session independently audited the proof and wrote and ran a separate checker. A further Codex session prepared the preprint and website summary. The author takes responsibility for the content as published.

Text and PDF are licensed under CC BY 4.0. Code is licensed under Apache-2.0.

## References

- Jonathan Brundan and Alexander Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov–Lauda algebras*, Invent. Math. **178** (2009), 451–484. [DOI 10.1007/s00222-009-0204-8][BK]
- Alexander S. Kleshchev, Andrew Mathas and Arun Ram, *Universal graded Specht modules for cyclotomic Hecke algebras*, Proc. London Math. Soc. **105** (2012), 1245–1289. [DOI 10.1112/plms/pds019][KMR]
- Robert Muth, Liron Speyer and Louise Sutton, *Decomposable Specht Modules Indexed by Bihooks II*, Algebr. Represent. Theory **26** (2023), 241–280. [DOI 10.1007/s10468-021-10093-3][MSS]
- Liron Speyer and Louise Sutton, *Decomposable Specht modules indexed by bihooks*, Pacific J. Math. **304** (2020), 655–711. [DOI 10.2140/pjm.2020.304.655][SS]

[BK]: https://doi.org/10.1007/s00222-009-0204-8
[KMR]: https://doi.org/10.1112/plms/pds019
[MSS]: https://doi.org/10.1007/s10468-021-10093-3
[SS]: https://doi.org/10.2140/pjm.2020.304.655
