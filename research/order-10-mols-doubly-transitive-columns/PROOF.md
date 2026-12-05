# The copy maps of an orthogonal order-ten column-copy triple generate a doubly transitive group when the relative fixed columns are distinct

**Theorem.** Let $L$ be a Latin square of order ten and let $P,Q$ be column permutations, with $(LG)(r,c)=L(r,G(c))$. Suppose $P,Q,QP^{-1}$ have distinct fixed columns. If $L,LP,LQ$ are pairwise orthogonal, then $\langle P,Q\rangle$ is transitive on ordered pairs of distinct columns. Independent symbol relabelings are allowed.

## Source and scope

Fixed column maps and independent symbol relabelings give isotopisms on every common row prefix. [Jäger, Markström, Öhman and Shcherbak’s Question 14](https://doi.org/10.37236/9049) permits general isotopisms on each prefix. The group acts on columns. Existence in the doubly transitive branch, general stepwise co-isotopy and unrestricted order-ten triple existence remain open. [Keedwell](https://combinatorialpress.com/ars/vol9/) studied near-orthogonal triples formed from the same columns in April 1980. The bounded precedence search used his bibliographic record and Belyavskaya’s account. The project’s [common-fixed-column result](https://doi.org/10.5281/zenodo.24866738) of 5 December 2026 treats the complementary branch.

## Proof

Undo the symbol relabelings, which preserve orthogonality. Set $D=QP^{-1}$. Reindexing the last overlay by $P$ reduces the three comparisons to $L$ against $LG$ for $G=P,Q,D$. By row injectivity, the equal-symbol pairs occur exactly in fixed columns of $G$. Each fixed column contributes all ten diagonal pairs, so each comparison fixes exactly one column. The identity $DP=Q$ implies that if two comparisons fix the same column, all three do.

Two comparison types are excluded. If $G$ has order three, shifting columns and reversing ordered pairs makes $L,LG,LG^2$ pairwise orthogonal. Their three symbol coordinates give a Latin square with the original row and column coordinates as orthogonal mates. The shift cycles the three symbol coordinates, giving a nonidentity autoparatopism. The [McKay–Meynert–Myrvold census](https://doi.org/10.1002/jcd.20105) (online March 2006) excludes it, as deduced by [Jäger et al., §7](https://doi.org/10.37236/9049) (March 2024). If $G$ has type $(1,2,2,2,3)$, no triangle arc can have its reverse supplied by a transposition, which would repeat the original arc. The arcs from the 3-cycle therefore form a symmetric simple digraph with three neighbors at every symbol. The triangles send the three incoming neighbors at each vertex bijectively to the outgoing neighbors without a fixed point. This 3-cycle joins the three neighbors pairwise. The components would all be copies of $K_4$, which is impossible on ten vertices. The six remaining types away from the fixed column are $2+2+5$, $2+3+4$, $2+7$, $3+6$, $4+5$, and $9$.

Put $P$ in a fixed canonical form for each type. Enumerate $Q$ with allowed types for both $Q$ and $D$ and with a fixed column different from that of $P$. Quotient by the centralizer of $P$ and by reordering the three squares. For the latter, with $(f_0,f_1,f_2)=(I,P,Q)$, rebasing at square $i$ gives $f_jf_i^{-1},f_kf_i^{-1}$. These generate the same group because the old base, if changed, recovers $f_i^{-1}$. Column relabeling conjugates the action. The enumeration gives 147,076 ordered conjugacy classes and 24,742 classes after square reordering. Expanding representatives through the six square orders and the centralizers recovers the six labelled slices without overlap between classes. In all 24,576 classes transitive on columns, traversal by the generators on ordered pairs of distinct columns visits all 90 pairs from one starting pair.

For each of the 166 intransitive classes, use a common symbol relabeling to make one row the identity. A candidate row $u$ is a permutation. It supplies ten column-symbol requirements $(c,u(c))$ and ten ordered pairs $(u(c),u(G(c)))$ for each of the three separately tagged overlays. A triple is equivalent to an exact cover of these 400 requirements by candidate rows including the identity. At each uncovered pivot the verifier reconstructs all compatible rows covering it and requires one child per such row. Leaves have no compatible row for the pivot. Complete replay rejects a successful cover and requires end of file. Thus the 166 accepted trees exclude every intransitive class.


## Verification

Independent machine review reproduced the class counts, checked double transitivity with point stabilizers, and replayed all 166 exclusion trees with 6,466,916 nodes. A separate search checked all 166 exclusions directly in the original overlays.

Computer-verified and independently machine-reviewed only. Human expert review and Lean verification remain outstanding. The order-three branch uses the published McKay–Meynert–Myrvold census.

[Replay instructions](https://github.com/Toolbloxindex/solved-problems/blob/main/research/order-10-mols-doubly-transitive-columns/REPLAY.md).

## References

Question 14 and problem posers. [Gerold Jäger, Klas Markström, Lars-Daniel Öhman and Denys Shcherbak, EJC (8 March 2024)](https://doi.org/10.37236/9049)  
Statement credit. Tomás Correia research project with OpenAI AI assistance (5 December 2026).  
Order-ten census. [Brendan D. McKay, Alison Meynert and Wendy Myrvold, JCD (2007, online 2 March 2006)](https://doi.org/10.1002/jcd.20105)  
Same-column near-orthogonality. [A. D. Keedwell, Ars Combinatoria 9 (April 1980), 3–10](https://combinatorialpress.com/ars/vol9/)

## Credits and license

OpenAI gpt-6.2-sol high assisted the reduction, code, computation and exposition. A separate GPT-6 Codex session independently reviewed the result and replayed the certificates. OpenAI Codex prepared this edition.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
