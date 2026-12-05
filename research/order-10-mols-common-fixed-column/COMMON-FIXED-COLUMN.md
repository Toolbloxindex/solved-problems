# No order-ten orthogonal triple of column copies with a common fixed column

Tomás Correia · 2026-12-05 UTC · Computer-assisted proof · local review edition

## Result

**Theorem.** Let $L$ be a Latin square of order ten, let $P,Q$ be permutations of its columns, and write $(LP)(r,c)=L(r,P(c))$. If $P,Q$ fix a common column, then $L,LP,LQ$ cannot be pairwise orthogonal. Independent symbol relabeling of each square is allowed.

Equivalently, if such three column copies are pairwise orthogonal, each of $P,Q,QP^{-1}$ has a unique fixed column and the three fixed columns are distinct.

## Source and scope

The same row-preserving isotopisms act on every common row prefix, so this is a special case of Jäger, Markström, Öhman and Shcherbak's stepwise co-isotopic existence problem. Their proof of the finite-field construction in §6.2 uses column maps fixing the field-zero column. The remaining order-ten questions include distinct fixed columns, general stepwise co-isotopy, and unrestricted existence. [Jäger et al., §6.2 and Question 14](https://arxiv.org/pdf/1910.02950v3#page=27)

## Proof

Undo the symbol relabelings. For $D=QP^{-1}$, the $LP,LQ$ overlay, reindexed by $P(c)$, is the $L,LD$ overlay. In any orthogonal comparison $L,LG$, the ten equal-symbol pairs can occur only in fixed columns of $G$. A fixed column accounts for all ten by Latinity, so $G$ has exactly one fixed column. If two of $P,Q,D$ have the same fixed column then the relation $DP=Q$ implies that the third fixes it as well. Label a common fixed column $0$.

The 5 December 2026 primitive-action restriction gives that $P,Q$ act primitively on the nine remaining columns. Both maps and $D$ are fixed-point free there. A comparison of order three would yield an orthogonal triple $L,LG,LG^2$ by cycling and reversing overlays, excluded by the single-square census through the projection onto its three square roles. A comparison with one 3-cycle and three 2-cycles off $0$ is also impossible. The reverse of each arc from a triangle must come from another triangle because a 2-cycle would repeat the original arc. Every symbol has three outgoing triangle arcs, one from its occurrence in each of the triangle columns. At a symbol, the three directed triangles match the incoming neighbors with the outgoing neighbors by a fixed-point-free permutation on the same three-element set. This permutation is a 3-cycle. It gives edges between all three neighbors, so the triangle graph splits into 4-cliques, impossible on ten symbols. These exclusions leave exactly the cycle types $9$, $2+7$, $3+6$, $4+5$, $2+2+5$ and $2+3+4$ on the nine moved columns. [Primitive-action restriction and review](SOLVABLE-COLUMNS.md) · [McKay, Meynert and Myrvold, manuscript §4](https://users.cecs.anu.edu.au/~bdm/papers/ls_final_corr.pdf#page=18)

**Map coverage.** Choose one permutation $P$ of each allowed cycle type under column conjugation. Enumerate the permutations $Q$ for which $Q$ and $QP^{-1}$ have allowed types. With $P$ fixed, the centralizer of $P$ gives exactly the remaining column-conjugation equivalences. Each transitive imprimitive action on nine points preserves a partition into three blocks of size three. The inventory tests transitivity by a point orbit and tests all such partitions. For the primitive pairs, a rooted traversal in generator order $P,Q$ gives a canonical encoding up to simultaneous conjugation by taking the minimum encoding over starting points. Write $f=(1,P,Q)$, reorder the three squares as $(i,j,k)$, and reindex all their columns by $c\mapsto f_i^{-1}(c)$. The first square is then $L$ and the other two maps are $f_jf_i^{-1},f_kf_i^{-1}$. This preserves the comparison cycle types up to inversion and preserves the generated group. Taking all six orders reduces 14,227 ordered conjugacy classes to 2,518 classes.

A second program checks coverage from the stored representatives. It expands all six square orders and all centralizer conjugates after normalizing the first map to its cycle form. On each labelled slice for that map, it enumerates all possible second maps and independently checks that every omitted valid pair is nonprimitive. For transitive pairs, it checks imprimitivity by the orbit of each three-point set through a chosen point. An orbit of size three covers all nine points by transitivity, so its blocks are disjoint. The checker verifies each stored $D$ by $D(P(c))=Q(c)$ and rejects overlaps between distinct stored representatives. [Inventory](data/stage7/expanded.tsv) · [Independent coverage log](data/stage7/expanded-check.log)

**Row certificates.** A common symbol bijection makes one row the identity permutation. For a candidate row $u$, record $(c,u(c))$ for each column, and $(u(c),u(G(c)))$ for each column and each tagged comparison $G=P,Q,D$. The 400 requirements are the 100 column-symbol pairs and three copies of the 100 ordered symbol pairs. An exact cover by rows, including the identity, is equivalent to an orthogonal triple of the stated form. Each row contributes 40 distinct requirements. The cover therefore selects ten rows, with every column Latin and all comparisons orthogonal. Conversely any such triple supplies such a cover.

The separate verifier generates every candidate row permutation compatible with the identity row. At each node the certificate specifies one uncovered requirement as a two-byte little-endian integer. Every cover must select exactly one currently compatible row supplying that requirement. The verifier regenerates all such rows and recursively checks every corresponding child, rejecting any completed cover. It consumes exactly one pivot per node and requires end of file at the end of the tree. Therefore a full replay excludes its bound input.

## Verification

The independent inventory check and the original-overlay search on five pilot inputs agree. Positive controls of order four pass the Latin and three original-overlay checks, including a triple with a common fixed column. A separate order-eight positive control has a primitive perfect group of order 168 on the seven moved columns. It passes both the explicit XOR construction and the producer-witness overlay checks. The order-six negative control replays in full. Malformed-tree controls reject truncation, half pivots, invalid pivots and trailing bytes.

All 2,518 inputs passed full replay, covering 231,454,421 nodes in 462,908,842 bytes of trees. The largest tree has 335,096 nodes and no tree reached the 500,000-node cap. Each comparison file is bound to the corresponding inventory entry and replay receipt. The original Stage 4 verifier replayed all 56 pilot trees and 584 additional trees. The indexed checker replayed the remaining 1,878 trees. For five trees from that last run, both verifiers agreed, including the case that reaches four selected rows counting the identity row. The run lists, tools and replay instructions are in the stage report. [Coverage](data/stage7/final-coverage.log) · [Controls](data/stage7/controls.log) · [Verifier comparison](data/stage7/verifier-controls.log) · [Stage report](STAGE-7.md)

## References

- Gerold Jäger, Klas Markström, Lars-Daniel Öhman and Denys Shcherbak, *Enumeration of Sets of Mutually Orthogonal Latin Rectangles*, Electron. J. Combin. 31(1), P1.53 (2024). [Paper](https://doi.org/10.37236/9049)
- Brendan D. McKay, Alison Meynert and Wendy Myrvold, *Small Latin squares, quasigroups, and loops*, J. Combin. Des. 15, 98–119 (2007). [Paper](https://doi.org/10.1002/jcd.20105)
- Louis Weisner, *Special orthogonal Latin squares of order 10*, Canad. Math. Bull. 6, 61–63 (1963). [Paper](https://doi.org/10.4153/CMB-1963-009-0)

## Credits and verification limits

GPT-6 Codex performed the literature review, reduction, case enumeration, computation and exposition. The exact-cover programs adapt Stage 4 and the direct-overlay implementation from the Stage 5 red-team review. Verification is machine-only. Human expert review and Lean verification remain outstanding.
