# The column maps of an orthogonal column-copy triple of order ten generate S10

**Theorem.** Let $L$ be a Latin square of order ten and $P,Q$ permutations of its columns. Write $(LG)(r,c)=L(r,G(c))$. If $L,LP,LQ$ are pairwise orthogonal, then $\langle P,Q\rangle=S_{10}$ on the column positions. Independent symbol relabelings of the three squares are allowed.

## Source and scope

[Gerold Jäger, Klas Markström, Lars-Daniel Öhman and Denys Shcherbak, Question 14.](https://doi.org/10.37236/9049) Fixed column maps with independent symbol relabelings give isotopisms on every common row prefix. Question 14 allows general isotopisms. Existence with symmetric column action, general stepwise co-isotopy and unrestricted order-ten triple existence remain open in this work. Keedwell studied nearly orthogonal same-column triples in April 1980. The publisher indexes the paper and the primary text was unavailable in this check. This edition extends the [5 December 2026 first edition](https://doi.org/10.5281/zenodo.24867068).

## Proof

In particular, exactly two of $P,Q,QP^{-1}$ are odd, and at most one has cycle type $(1,9)$. The first edition's doubly transitive action conclusion for distinct fixed columns follows from the theorem.

Undoing each symbol bijection preserves orthogonality. Put $D=QP^{-1}$. On reindexing the last overlay by $j=P(c)$, its pairs are $(L(r,j),L(r,D(j)))$. The other overlays compare $L$ with $LP$ and $LQ$. For any comparison $G$, every fixed column contributes all ten diagonal pairs, and moved columns contribute zero by row injectivity. Thus $P,Q,D$ each have one fixed column. Since $DP=Q$, the three fixed columns either all agree or are all distinct. Our 5 December common-fixed-column theorem excludes agreement. [Common-fixed-column result](https://doi.org/10.5281/zenodo.24866738) · [Proof and independent audit](https://doi.org/10.5281/zenodo.24866738)

For distinct fixed columns, the first edition reduces to six cycle types per comparison and 24,742 map classes. The type $(1,3,3,3)$ would give the square-transitive triple $L,LG,LG^2$ from the single orthogonal comparison $L,LG$, which is excluded by the McKay–Meynert–Myrvold census and its application in Jäger et al., §7. In type $(1,2,2,2,3)$ the three-cycle arcs must be reciprocal, since a reverse contributed by a transposition would repeat the original arc. Each symbol occurs in each of the three triangle columns exactly once, so these arcs give a simple 3-regular undirected graph on ten symbols. At each vertex the directed triangles pair incoming with outgoing arcs by a 3-cycle of its three neighbors. Thus its neighbors are mutually adjacent. Each component is a $K_4$, which is incompatible with ten vertices. The six remaining types are the partitions of nine into parts at least two after these exclusions. [Census, journal §6](https://doi.org/10.1002/jcd.20105) · [First edition reduction](https://doi.org/10.5281/zenodo.24867068)

The census takes simultaneous column conjugation and all six reorderings of the squares. For $(f_0,f_1,f_2)=(I,P,Q)$, reordering about the new first square $i$ gives $(f_jf_i^{-1},f_kf_i^{-1})$. These generate the same group as the original pair before any column conjugation. Reordering also preserves the multiset of relative cycle types, since it only reorders or inverts comparisons. The inventory and independent inverse census from the first edition establish 166 intransitive classes and 24,576 transitive classes. The first edition's exact covers exclude all 166 intransitive classes. [Inventory](https://doi.org/10.5281/zenodo.24867068) · [Independent inventory and exclusion review](https://doi.org/10.5281/zenodo.24867068)

The remaining transitive classes divide by sign. Since $D=QP^{-1}$, the three relative maps are either all even or exactly two are odd. The all-even branch contains 6,248 classes. For each of these, normalize one row of $L$ to the identity with a common symbol bijection. Each possible row is a permutation $u$ that supplies ten terms $(c,u(c))$ and ten terms $(u(c),u(G(c)))$ for each of $G=P,Q,D$. Use separate tags for the four blocks. Those rows give an orthogonal column-copy triple exactly when they cover all 400 terms disjointly. This encodes row Latinity by the candidates, column Latinity by the first block, and orthogonality by the other three. All 6,248 instances have completed exact-cover exclusion trees. [Exact-cover reduction](https://github.com/Toolbloxindex/solved-problems/tree/main/research/order-10-mols-doubly-transitive-columns/v2) · [Case list](https://github.com/Toolbloxindex/solved-problems/tree/main/research/order-10-mols-doubly-transitive-columns/v2)

Each of the other 18,328 classes has a word of at most five letters in $P,Q,D$ and their inverses, and a positive power of that word equal to a transposition. The table stores the word, exponent and swapped points. The verifier applies the word pointwise and checks that the orbit of the unordered pair of swapped points under $P,Q$ contains all 45 unordered pairs. If a pair is reached by $h$, conjugating the certified transposition by $h$ gives the transposition on the reached pair. All transpositions thus belong to $\langle P,Q\rangle$, so the group is $S_{10}$. No classification of degree-ten permutation groups is needed. This exhausts the cases. [Word table](https://github.com/Toolbloxindex/solved-problems/tree/main/research/order-10-mols-doubly-transitive-columns/v2) · [Producer and checker](https://github.com/Toolbloxindex/solved-problems/tree/main/research/order-10-mols-doubly-transitive-columns/v2)


## Verification

Independent machine review reproduced the census of 24,742 map classes and checked 18,328 symmetric group certificates. It replayed all 6,248 all-even exclusions (665,058,690 pivot nodes) and 166 inherited intransitive exclusions (6,466,916 nodes). A separate direct solver reproduced 11 all-even exclusions. The common-fixed-column theorem uses its previous full replay and a fresh spot check. The published McKay–Meynert–Myrvold census was checked for applicability. The review used GCC 15.2.0 and CPython 3.14.4 on an Intel Core i5-10400.

Computer-verified and independently machine-reviewed only. Human expert review and Lean verification remain outstanding. The order-three exclusion relies on the published census.

[Replay instructions](https://github.com/Toolbloxindex/solved-problems/blob/main/research/order-10-mols-doubly-transitive-columns/v2/REPLAY.md).

## References

- Tomás Correia research project with OpenAI Codex, statement credit. [First edition](https://doi.org/10.5281/zenodo.24867068) and [common-fixed-column exclusion](https://doi.org/10.5281/zenodo.24866738), 5 December 2026.
- [Gerold Jäger, Klas Markström, Lars-Daniel Öhman and Denys Shcherbak, Enumeration of Sets of Mutually Orthogonal Latin Rectangles (2024), Question 14](https://doi.org/10.37236/9049)
- [Brendan D. McKay, Alison Meynert and Wendy Myrvold, Small Latin squares, quasigroups, and loops (2007), §6](https://doi.org/10.1002/jcd.20105)
- [Ian Murray Wanless, Answers to Questions by Dénes on Latin Power Sets (2001), Theorem 8](https://doi.org/10.1006/eujc.2001.0518)
- [Anthony Donald Keedwell, Concerning the existence of triples of pairwise almost orthogonal 10×10 Latin squares (April 1980)](https://combinatorialpress.com/ars/vol9/)

## Credits and license

OpenAI Codex derived the reductions, wrote the programs, ran the computations and drafted the proof. A separate GPT-6 Codex session independently reviewed the result and replayed the certificates. OpenAI Codex prepared this edition.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
