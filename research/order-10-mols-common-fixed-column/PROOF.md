# No pairwise orthogonal triple of order-ten column copies with a common fixed column

**Theorem.** Let $L$ be a Latin square of order ten and let $P,Q$ be permutations of its columns. For a column permutation $G$ write $(LG)(r,c)=L(r,G(c))$. If $P$ and $Q$ fix a common column, then $L,LP,LQ$ cannot be pairwise orthogonal, even after independent symbol relabelings of the three squares.

Equivalently, in a pairwise orthogonal triple of this form, $P,Q,QP^{-1}$ each fix exactly one column and these three columns are distinct.

## Source and scope

Fixed column maps and independent symbol relabelings give isotopisms on every common row prefix, as in [Jäger, Markström, Öhman and Shcherbak, Question 14](https://doi.org/10.37236/9049). Their question allows general isotopisms on each prefix. The case of three distinct fixed columns, general stepwise co-isotopy, and unrestricted existence of three mutually orthogonal squares of order ten remain open. [Keedwell's 1980 work](https://combinatorialpress.com/ars/vol9/) studies almost orthogonal triples obtained by permuting the same ten columns; this theorem does not decide his proposed bound of 96 distinct overlay pairs.

## Proof

Undo the symbol relabelings, which preserve orthogonality. Put $D=QP^{-1}$. Reindex the overlay of $LP,LQ$ by $P(c)$ to get the overlay of $L,LD$. An orthogonal comparison $L,LG$ contains each of the ten equal-symbol pairs once. Equal entries can occur only in a fixed column of $G$, and any fixed column supplies all ten by column Latinity. Thus each of $P,Q,D$ fixes exactly one column. If two fix the same column, $DP=Q$ forces the third to fix it. Call a common fixed column $0$.

Two cycle types are impossible. If $G$ has order three, reindexing columns and reversing pairs shows that $L,LG,LG^2$ are pairwise orthogonal. Projecting the orthogonal array onto the three symbol coordinates gives a Latin square with two orthogonal mates supplied by the row and column coordinates. Shifting columns by $G$ cycles the three projected roles, giving a nontrivial autoparatopism. The [McKay–Meynert–Myrvold census](https://doi.org/10.1002/jcd.20105) (online March 2006) excludes it, as deduced by [Jäger et al., §7](https://doi.org/10.37236/9049) (March 2024). [Rebecca J. Stones](https://math.stackexchange.com/a/3467861) reported the census result on 8 December 2019.

If $G$ has type $(1,2,2,2,3)$, draw the directed symbol arcs from its 3-cycle in every row. A triangle arc must have its reverse in a triangle, since a transposition providing the reverse would also repeat the original arc. Each symbol occurs once in each of the three triangle columns, so it has three distinct outgoing arcs. At each vertex the directed triangles send incoming neighbors to outgoing neighbors by a derangement of the same three-element set. This is a 3-cycle, making the three neighbors pairwise adjacent. The resulting graph of degree three would partition the ten symbols into 4-cliques, which is impossible.

The remaining comparison types off $0$ are $9$, $2+7$, $3+6$, $4+5$, $2+2+5$ and $2+3+4$. Choose $P$ in canonical cycle form for each type, enumerate $Q$ of those types, and test that $QP^{-1}$ also has an allowed type. With $P$ fixed, simultaneous conjugation reduces to conjugation by its centralizer. For the six possible square orders, put $(f_1,f_2,f_3)=(I,P,Q)$. Rebasing at square $i$ replaces the two maps by $f_jf_i^{-1}$ and $f_kf_i^{-1}$. This comes from reindexing every square by $f_i^{-1}$, so it preserves feasibility.

The project’s [Stage 6 result](https://doi.org/10.5281/zenodo.24866405) gives primitivity on the nine moved columns. It uses the project’s [Stage 5 intransitive exclusion](https://doi.org/10.5281/zenodo.24866138). Both records are dated 5 December 2026. Testing transitivity and all partitions into three triples gives 14,227 ordered primitive conjugacy classes, or 2,518 after square reordering. An independent inventory also binds every one of the 129 surviving ordered nonprimitive classes to the 35 inherited certificate inputs. The project’s Stage 4 certificate for the inherited power case independently confirms [Wanless, Theorem 8](https://doi.org/10.1006/eujc.2001.0518) (October 2001).

For each representative, use a common symbol bijection to make one row the identity. There are 400 requirements: the 100 column-symbol pairs and the 100 ordered symbol pairs for each of the three tagged comparisons $P,Q,D$. A candidate row $u$ is a permutation. It contributes $(c,u(c))$ for each column and $(u(c),u(G(c)))$ for each column and tagged comparison $G$. A cover containing the identity row with each requirement met exactly once is equivalent to a triple: it selects ten rows, gives Latin columns, and makes each overlay bijective.

The certificate tree stores one uncovered requirement at every node. A completion must use exactly one compatible row meeting that requirement, so the verifier regenerates and checks every compatible child. It rejects a complete cover and insists on exact end of file after replay. All 2,518 trees give exclusions, completing the proof.

## Credits and license

GPT-6 Codex assisted the mathematics, code, computation and exposition. A separate GPT-6 Codex session independently reviewed the theorem and replayed the certificates. OpenAI Codex prepared this edition.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## Verification

Independent machine review replayed all 2,518 primitive-case trees (231,454,421 nodes) and all 35 inherited trees (27,940,030 nodes), bound 129 ordered nonprimitive classes to the inherited inputs, and reproduced 32 exclusions by direct overlay search.

Computer-verified and independently machine-reviewed only. Human expert review and Lean verification remain outstanding. The order-three branch uses the published McKay–Meynert–Myrvold census.

[Replay instructions](https://github.com/Toolbloxindex/solved-problems/blob/main/research/order-10-mols-common-fixed-column/REPLAY.md).

## References

[Jäger, Markström, Öhman and Shcherbak, *Enumeration of Sets of Mutually Orthogonal Latin Rectangles*, EJC (2024), Question 14](https://doi.org/10.37236/9049) — source and problem posers.  
Statement: Tomás Correia research project, with GPT-6 Codex assistance.  
[McKay, Meynert and Myrvold, *Small Latin squares, quasigroups, and loops*, JCD (2007; online 2006)](https://doi.org/10.1002/jcd.20105).  
[Wanless, *Answers to Questions by Dénes on Latin Power Sets*, EJC (2001), Theorem 8](https://doi.org/10.1006/eujc.2001.0518).  
[Keedwell, *Concerning the existence of triples of pairwise almost orthogonal 10×10 Latin squares*, Ars Combin. (1980)](https://combinatorialpress.com/ars/vol9/).
