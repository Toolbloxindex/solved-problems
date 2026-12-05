# The column maps of an orthogonal column-copy triple of order ten generate $S_{10}$

Tomás Correia · 5 December 2026 UTC · Draft second edition of [the doubly transitive column action result](https://doi.org/10.5281/zenodo.24867068)

## Result

**Theorem.** Let $L$ be a Latin square of order ten and $P,Q$ permutations of its columns. Write $(LG)(r,c)=L(r,G(c))$. If $L,LP,LQ$ are pairwise orthogonal, then $\langle P,Q\rangle=S_{10}$ on the column positions. Independent symbol relabelings of the three squares are allowed.

In particular, exactly two of $P,Q,QP^{-1}$ are odd, and at most one has cycle type $(1,9)$. The first edition's doubly transitive action conclusion for distinct fixed columns follows from the theorem.

## Source and scope

Gerold Jäger, Klas Markström, Lars-Daniel Öhman and Denys Shcherbak ask in journal Questions 13 and 14 whether order ten admits a co-isotopic or stepwise co-isotopic orthogonal triple. Fixed column maps, with independent symbol relabelings, give isotopisms on every common row prefix. Here every putative triple in that class has a specified generated group of column permutations. The existence question for that group, stepwise co-isotopic triples, and three unrestricted MOLS of order ten remain open in this work. [Jäger et al., §7](https://doi.org/10.37236/9049)

Anthony Donald Keedwell studied nearly orthogonal triples formed from the same ten columns in April 1980. Galina B. Belyavskaya's 1991 account reports his conjectural 96-pair threshold for partial orthogonality. The present theorem concerns exact orthogonality. See the source audit for the limits of the literature check. [Keedwell, Ars Combinatoria 9, pp. 3–10](https://combinatorialpress.com/ars/vol9/) · [Belyavskaya, Chapter 6](https://doi.org/10.1016/S0167-5060(08)70966-X) · [Source audit](data/stage9/SOURCE-NOTES.md)

## Proof

Undoing each symbol bijection preserves orthogonality. Put $D=QP^{-1}$. On reindexing the last overlay by $j=P(c)$, its pairs are $(L(r,j),L(r,D(j)))$. The other overlays compare $L$ with $LP$ and $LQ$. For any comparison $G$, every fixed column contributes all ten diagonal pairs, and moved columns contribute zero by row injectivity. Thus $P,Q,D$ each have one fixed column. Since $DP=Q$, the three fixed columns either all agree or are all distinct. Our 5 December common-fixed-column theorem excludes agreement. [Common-fixed-column result](https://doi.org/10.5281/zenodo.24866738) · [Proof and independent audit](COMMON-FIXED-COLUMN.md)

For distinct fixed columns, the first edition reduces to six cycle types per comparison and 24,742 map classes. The type $(1,3,3,3)$ would give the square-transitive triple $L,LG,LG^2$ from the single orthogonal comparison $L,LG$, which is excluded by the McKay–Meynert–Myrvold census and its application in Jäger et al., §7. In type $(1,2,2,2,3)$ the three-cycle arcs must be reciprocal, since a reverse contributed by a transposition would repeat the original arc. Each symbol occurs in each of the three triangle columns exactly once, so these arcs give a simple 3-regular undirected graph on ten symbols. At each vertex the directed triangles pair incoming with outgoing arcs by a 3-cycle of its three neighbors. Thus its neighbors are mutually adjacent. Each component is a $K_4$, which is incompatible with ten vertices. The six remaining types are the partitions of nine into parts at least two after these exclusions. [Census, journal §6](https://doi.org/10.1002/jcd.20105) · [First edition reduction](DOUBLY-TRANSITIVE-COLUMNS.md#reduction)

The census takes simultaneous column conjugation and all six reorderings of the squares. For $(f_0,f_1,f_2)=(I,P,Q)$, reordering about the new first square $i$ gives $(f_jf_i^{-1},f_kf_i^{-1})$. These generate the same group as the original pair before any column conjugation. Reordering also preserves the multiset of relative cycle types, since it only reorders or inverts comparisons. The inventory and independent inverse census from the first edition establish 166 intransitive classes and 24,576 transitive classes. The first edition's exact covers exclude all 166 intransitive classes. [Inventory](data/stage8/distinct.tsv) · [Independent inventory and exclusion review](REDTEAM-8.md)

The remaining transitive classes divide by sign. Since $D=QP^{-1}$, the three relative maps are either all even or exactly two are odd. The all-even branch contains 6,248 classes. For each of these, normalize one row of $L$ to the identity with a common symbol bijection. Each possible row is a permutation $u$ that supplies ten terms $(c,u(c))$ and ten terms $(u(c),u(G(c)))$ for each of $G=P,Q,D$. Use separate tags for the four blocks. Those rows give an orthogonal column-copy triple exactly when they cover all 400 terms disjointly. This encodes row Latinity by the candidates, column Latinity by the first block, and orthogonality by the other three. All 6,248 instances have completed exact-cover exclusion trees. [Exact-cover reduction](data/stage9/PROOF-REDUCTION.md) · [Case list](data/stage9/group-targets.txt)

Each of the other 18,328 classes has a word of at most five letters in $P,Q,D$ and their inverses, and a positive power of that word equal to a transposition. The table stores the word, exponent and swapped points. The verifier applies the word pointwise and checks that the orbit of the unordered pair of swapped points under $P,Q$ contains all 45 unordered pairs. If a pair is reached by $h$, conjugating the certified transposition by $h$ gives the transposition on the reached pair. All transpositions thus belong to $\langle P,Q\rangle$, so the group is $S_{10}$. No classification of degree-ten permutation groups is needed. This exhausts the cases. [Word table](data/stage9/transposition-words.tsv) · [Producer and checker](code/stage9_groups.py)

## Verification

An exact-cover certificate stores one uncovered pivot per node as a little-endian 16-bit index. At a node every completion must choose one compatible row that supplies the pivot. The checker enumerates all permutations lexicographically after fixing the identity. A candidate $u$ conflicts with the identity if $u(c)=c$ in a column or if $u(G(c))=G(u(c))$ in an overlay. This last equality says that the identity row already supplies the ordered pair with first symbol $u(c)$. The checker requires a subtree for every eligible child and accepts a leaf only when the pivot has no such child. In full mode it rejects a completed cover, omitted branches, invalid pivots and trailing data. The producer uses partial row generation, and the checker enumerates complete permutations directly. [Producer](code/stage9_search_cache.cpp) · [Checker](code/stage9_cache.cpp) · [Controls](data/stage9/controls-search-cache.log)

A fresh replay of all 6,248 target trees matched all 665,058,690 pivot nodes. The replay used GCC 15.2.0 and CPython 3.14.4 on an Intel Core i5-10400. The word checker and reverse census also completed. [Replay log](data/stage9/group-replay.log) · [Word check](data/stage9/groups-verified.log) · [Reverse census](data/stage9/group-inventory-recheck.log) · [Fresh controls](data/stage9/group-fresh-controls.log)

Run the checkers from the campaign directory with CPython 3.14 and GCC with libstdc++. The group check recreates the case list from the certified transposition words. The exact-cover replay binds each selected tree to its three inventory maps, runs in full mode and compares the node counts against the recorded receipts.

```sh
nice -n 10 sha256sum --quiet -c data/stage9/GROUP-TREES-SHA256SUMS
nice -n 10 python3 -IB code/stage9_groups.py data/stage9/transposition-words.tsv data/stage9/group-targets-verified.txt
cmp data/stage9/group-targets.txt data/stage9/group-targets-verified.txt
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/stage9_cache.cpp -o data/stage9/verify-93d5f72154
nice -n 10 python3 -B code/stage9_replay.py --batch sweep --jobs 5 --case-list data/stage9/group-targets.txt --receipts data/stage9/group-receipts.jsonl --require-exclusions --checker data/stage9/verify-93d5f72154
```

Claim status is computer-verified and machine-reviewed. The common-fixed-column result, intransitive exclusions and earlier inventory are project dependencies verified in their respective records. The order-three comparison exclusion uses the published census. Human expert and Lean audits are outstanding.

## References

- Anthony Donald Keedwell, “Concerning the existence of triples of pairwise almost orthogonal $10\times10$ Latin squares,” *Ars Combinatoria* 9 (April 1980), 3–10. [Publisher](https://combinatorialpress.com/ars/vol9/)
- Galina B. Belyavskaya, “$r$-Orthogonal Latin Squares,” Chapter 6 in József Dénes and Anthony Donald Keedwell (eds.), *Latin Squares: New Developments in the Theory and Applications*, 1991, 169–202. [Chapter](https://doi.org/10.1016/S0167-5060(08)70966-X)
- Brendan D. McKay, Alison Meynert and Wendy Myrvold, “Small Latin squares, quasigroups, and loops,” *Journal of Combinatorial Designs* 15 (2007), 98–119. [Journal](https://doi.org/10.1002/jcd.20105)
- Gerold Jäger, Klas Markström, Lars-Daniel Öhman and Denys Shcherbak, “Enumeration of Sets of Mutually Orthogonal Latin Rectangles,” *Electronic Journal of Combinatorics* 31(1) (2024), P1.53. [Journal](https://doi.org/10.37236/9049)
- Tomás Correia, “No common-fixed-column orthogonal triple of order ten” and “Distinct equality columns force a doubly transitive action,” 5 December 2026. [Common-fixed-column edition](https://doi.org/10.5281/zenodo.24866738) · [First edition of this result](https://doi.org/10.5281/zenodo.24867068)

## Credits and license

OpenAI Codex derived the reductions, wrote the programs, performed the computations and drafted the exposition. Stage 9 builds on the earlier campaign reductions and independent machine replays. Text and PDF CC BY 4.0. Code Apache-2.0.
