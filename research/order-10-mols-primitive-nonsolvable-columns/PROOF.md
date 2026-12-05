# Order-ten orthogonal triples formed by column permutations fixing a common column require a primitive nonsolvable action on the other nine columns

**Theorem.** Let $L$ be a Latin square of order ten, and let $P,Q$ be column permutations fixing a common column $c_0$. Write $(LD)(r,c)=L(r,D(c))$ for a column permutation $D$. If $L,LP,LQ$ are pairwise orthogonal, then $\langle P,Q\rangle$ acts primitively and nonsolvably on the nine columns other than $c_0$. The assertion allows independent relabeling of symbols in the three squares.

## Source and scope

A special case of Jäger, Markström, Öhman and Shcherbak’s Question 14. Fixed column maps and symbol bijections give isotopisms on every common row prefix. This theorem leaves the primitive nonsolvable common-fixed-column case and the distinct equality column case outside its scope. The general stepwise co-isotopic and unrestricted existence questions remain open in the cited literature. A separate project follow-up addresses the primitive nonsolvable common-fixed-column case.

## Proof

Undo the symbol relabelings, which preserve orthogonality. Each of $P,Q,QP^{-1}$ gives an orthogonal comparison $L,LD$. For the last map, reindex the overlay of $LP$ and $LQ$ by $P(c)$. Equal entries in the comparison occur exactly in fixed columns of $D$. Orthogonality gives ten equal pairs, and each fixed column accounts for ten. Thus each comparison fixes precisely $c_0$, and $c,P(c),Q(c)$ are distinct elsewhere.

If a comparison $D$ has order three, reindexing columns and reversing overlay pairs shows that $L,LD,LD^2$ are pairwise orthogonal. Shifting columns by $D$ cycles the three symbol coordinates. Projecting onto those coordinates gives a Latin square with a nonidentity autoparatopism. The discarded row and column coordinates give it two mutually orthogonal mates by bijectivity of all pair projections. The [McKay–Meynert–Myrvold census](https://users.cecs.anu.edu.au/~bdm/papers/ls_final_corr.pdf#page=18) excludes this case. This is the reprojection used by [Jäger et al., §7](https://doi.org/10.37236/9049).

A comparison of type $(1,2,2,2,3)$ is also impossible. In each row, the overlay gives directed arcs on the symbols. A transposition uses both directions of an edge, so every triangle edge has its reverse arc in another triangle. Each symbol occurs in each of the three triangle columns exactly once across the rows, giving three distinct outgoing triangle arcs. The resulting undirected graph has degree three. At each vertex the triangles match its incoming neighbors to its outgoing neighbors without fixing any neighbor. This matching is a 3-cycle, so all three neighbors are adjacent. Every component is therefore a complete graph on four vertices, which is impossible on ten vertices.

In an intransitive action on the other nine columns each orbit has size at least three, since it contains $c,P(c),Q(c)$. The possible orbit sizes are $3+3+3$, $3+6$ and $4+5$. Enumerate the transitive local map pairs on each orbit and combine these, up to simultaneous conjugation and all six orders of the squares. The [intransitive analysis of Correia’s project](https://doi.org/10.5281/zenodo.24866138) gives 24 classes. Ten have an order-three comparison, three further classes have the triangle type, and eleven require exact-cover certificates.

A transitive imprimitive action on nine columns preserves a partition into three blocks of size three. Fix this partition by relabeling. Enumerate ordered pairs in its stabilizer, which has $6^4$ elements, keeping precisely the pairs with $c,P(c),Q(c)$ distinct away from $c_0$. Quotient by simultaneous conjugation in the stabilizer and by all six orders of the squares. For base map $f_i$ among $I,P,Q$, the new maps are $f_jf_i^{-1},f_kf_i^{-1}$. These generate the same action and still preserve the chosen partition. The enumeration gives 66 marked classes. In order, ten are intransitive, 26 have an order-three comparison, six have a single-triangle comparison, one is commuting, and 23 require certificates.

In the commuting representative $Q=P^2$ and $P$ has type $(1,9)$. With $u_r(c)=L(r,c)$, the permutations $u_rPu_r^{-1}$ form the rows of a Latin square by orthogonality of $L,LP$. Orthogonality of $L,LQ$ also makes the array of their squares Latin. All row permutations in the first array have type $(1,9)$, which is the row type excluded by [Wanless, §6, Theorem 8](https://doi.org/10.1006/eujc.2001.0518).

The certificate cases use 400 requirements: 100 column-symbol pairs and 100 ordered symbol pairs for each of the three comparisons. Relabel symbols once to make a chosen row the identity. Each candidate row $u$ is a permutation that contributes $(c,u(c))$ and $(D,u(c),u(D(c)))$ for each applicable $c,D$. An exact cover containing the identity row is equivalent to an orthogonal triple for the specified maps. Any completion has exactly one compatible row through the chosen uncovered requirement. The stored tree gives that requirement at every node. The checker regenerates all compatible children, rejects a full cover and requires exact exhaustion of the input. This proves exclusion from the leaves to the root. All eleven intransitive and 23 imprimitive certificate cases exhaust.

Finally, in a faithful primitive solvable action a minimal nontrivial normal subgroup is elementary abelian. Its last nontrivial derived subgroup and then its prime torsion are characteristic, so minimality forces the claim. Its orbits form an invariant partition, and faithfulness rules out singleton orbits. The subgroup is therefore transitive, and its abelian action is regular. Here it is the translation group of $\mathbb F_3^2$, and each group element is affine, $x\mapsto Ax+b$.

A fixed-point-free affine map has $1$ as an eigenvalue of $A$, since otherwise $(I-A)x=b$ is solvable. If $\det A=1$, then $(A-I)^2=0$, so $A^3=I$ and $I+A+A^2=0$ in characteristic three. The affine map then has order three, which the first comparison obstruction excludes. All three comparisons would have determinant $-1$. The determinant for $QP^{-1}$ is the quotient of the other two, which is $1$. Thus the action is primitive and nonsolvable.

## Credits and license

GPT-6 Codex assisted the mathematics, code and exposition. Separate GPT-6 Codex sessions performed the independent machine review and checked external precedence for this edition.

License for text and PDF is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## Verification

Machine-reviewed only. A separate GPT-6 Codex session independently enumerated all 66 marked classes, replayed all 23 Stage 6 trees (1,501,977 nodes), the eleven inherited intransitive trees (4,978,597 nodes) and the inherited commuting case (21,459,456 nodes). Its direct-overlay search also excluded all 23 Stage 6 cases after rebasing the squares and relabeling the columns. The checker used GCC 15.2.0 and the inventory used CPython 3.14.4. The order-three branch relies on the published census of McKay, Meynert and Myrvold, whose scope and applicability were reviewed. Human expert review and Lean verification remain outstanding.

## References

- [Gerold Jäger, Klas Markström, Lars-Daniel Öhman and Denys Shcherbak](https://doi.org/10.37236/9049), *Enumeration of Sets of Mutually Orthogonal Latin Rectangles* (2024), Definitions 1–2 and Question 14.
- Statement credit goes to the Tomás Correia research project with GPT-6 Codex assistance. The project’s commuting analysis and [intransitive analysis](https://doi.org/10.5281/zenodo.24866138) were recorded on 5 December 2026.
- [Brendan D. McKay, Alison Meynert and Wendy Myrvold](https://doi.org/10.1002/jcd.20105), *Small Latin squares, quasigroups, and loops* (2007), §4 of the [author manuscript](https://users.cecs.anu.edu.au/~bdm/papers/ls_final_corr.pdf#page=18).
- [Ian M. Wanless](https://doi.org/10.1006/eujc.2001.0518), *Answers to questions by Dénes on Latin power sets* (2001), §6, Theorem 8.
- [A. D. Keedwell](https://combinatorialpress.com/ars/vol9/), *Concerning the existence of triples of pairwise almost orthogonal 10×10 Latin squares* (1980), pp. 3–10.
