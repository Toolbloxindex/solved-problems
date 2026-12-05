# A computer-assisted exclusion of fold 22 for planar covers of $K_{1,2,2,2}$

Tomás Correia · Independent researcher · www.tomdco.com
5 December 2026 · Version 5 draft for independent review

## Abstract

We exclude 22-fold planar covers of $K_{1,2,2,2}$. The proof reduces a putative minimum-fold cover to semi-covers of score 15 or 16. The score is the sum of the fold of the negative $K_4$ core and the number of positive facial triangles in its bounded faces. We enumerate these cases by planar cubic bipartite maps, use Hall's condition to test port quotas, and use recursive disk layouts and port disjointness to reject all 24,632 cases that pass. Together with the previous bound and parity, this gives a lower bound of 24 for the fold of any finite planar cover. The exact computation and mathematical reduction are pending independent review.

## 1. Introduction

Negami posed the planar cover conjecture in 1986 and discussed it in his 1988 paper on virtually planar graphs. It asks whether every connected graph with a finite planar cover embeds in the projective plane. The converse follows by lifting a projective-plane embedding to the sphere. Work of Archdeacon, Fellows, Hliněný and Negami, including the obstruction exclusions of Hliněný (2001) and Archdeacon (2002), reduces the conjecture to excluding any finite planar cover of $K_{1,2,2,2}$. This graph is the octahedron with an apex adjacent to all six vertices. Archdeacon and Richter proved that a planar cover of a connected nonplanar graph has even fold. Annor, Nikolayevsky and Payne excluded folds below 14 and subsequently obtained structural results for minimum-fold covers. Correia's successive editions excluded fold 14, then folds 16 and 18, and in Version 4 excluded all positive folds below 22. We use its intrinsic exclusion of extracted scores at most 14 and extend its finite search. [Negami 1986](https://doi.org/10.1016/0012-365x(86)90217-7) · [Negami 1988](https://doi.org/10.1016/0012-365x(88)90090-8) · [Hliněný 2001](https://doi.org/10.1002/jgt.1018) · [Archdeacon 2002](https://doi.org/10.1002/jgt.10075) · [Hliněný–Thomas, Corollary 1.5 and Theorem 1.6](https://thomas.math.gatech.edu/PAP/cover.pdf#page=4) · [Archdeacon–Richter 1990](https://doi.org/10.1002/jgt.3190140208) · [ANP25](https://doi.org/10.1007/s00373-025-02983-w) · [ANP26](https://arxiv.org/abs/2412.19560v3) · [Correia v1](https://doi.org/10.5281/zenodo.24842695) · [v2](https://doi.org/10.5281/zenodo.24845436) · [v3](https://doi.org/10.5281/zenodo.24849683) · [v4](https://doi.org/10.5281/zenodo.24851894)

## 2. Statements

**Theorem 1.** There is no 22-fold planar cover of $K_{1,2,2,2}$.

**Corollary 2.** If $K_{1,2,2,2}$ has a finite planar cover, its fold is an even integer at least 24.

The base has 18 edges on seven vertices, so it is nonplanar. Given Theorem 1, Corollary 2 follows from the earlier bound and parity. Even folds from 24 onward and the full conjecture remain open. [Correia v4](https://doi.org/10.5281/zenodo.24851894) · [Archdeacon–Richter 1990](https://doi.org/10.1002/jgt.3190140208)

## 3. Semi-cover reduction

Suppose a 22-fold planar cover exists. It has minimum fold by the earlier bound and is connected because each component covers the entire connected base. Label the base $0,\pm1,\pm2,\pm3$, with $0$ the apex and the opposite nonedges $(i,-i)$. A short triangle lift has length three. All base triangles are chordless and their vertex deletion leaves a connected graph, so all short lifts are facial. Choose a minimum-fold sphere cover maximizing triangular faces, then use ANP25, Lemma 3 to ensure long triangle lifts are nonfacial. Here a long lift is a component of a triangle preimage of length greater than three. An inclusion-minimal closed disk bounded by a long octahedral triangle lift admits the extraction of ANP25, §4 and Lemma 4. After changing signs to make the boundary positive, the extracted semi-cover consists of an innermost negative $K_4$ core $H$ and positive facial triangles in its bounded faces. Write $h$ for the fold of $H$, $t$ for the number of positive triangles, and $s=h+t$ for the score. The extracted semi-cover lies entirely in the open disk and has exactly $s$ vertices in each opposite label pair. [ANP25, Lemmas 1–4](https://arxiv.org/html/2311.01672v2) · [Correia v4, §3](RESULT-v4.md#3-reduction-to-score-14)

Let $L$ be the sum of lengths of the long octahedral lifts. At each octahedral vertex the four octahedral directions have only three consecutive pairs in the linear order obtained by cutting the rotation at the apex direction. Its four octahedral triangle types therefore cannot all lift to facial triangles. Every octahedral vertex lies on a long lift. Take a negative core vertex inside an inclusion-minimal closed disk with positive boundary. Its long lift differs from the boundary and leaves the disk: a distinct long Jordan curve wholly in the disk would bound a proper closed subdisk. The lift and the boundary share a vertex by planarity, giving at least one repeated incidence. All lift lengths are multiples of three. Consequently $L\ge6n+3=135$ at $n=22$. [ANP25, §7](https://arxiv.org/html/2311.01672v2#S7)

The eight octahedral triangle types form four opposite pairs. In a nonempty opposite family the long lifts are disjoint simple curves. Its region adjacency graph is a tree, because each successive curve separates one region into two. Choose two leaf regions. Each closed leaf disk contains an inclusion-minimal closed disk bounded by a long lift, possibly with the same boundary. The two extractions are disjoint and lie off the fixed family. If every extraction had $s\ge17$, these two would use at least 34 of the 44 vertices of each opposite label pair. Each family curve contributes one vertex of the fixed label pair per three of its vertices. The family has total length at most $3(44-34)=30$. An empty family also satisfies this bound. This gives $L\le120<135$. Some extraction thus has $s\le16$. The previous finite exclusions through score 14 use constraints on the extraction alone, so the remaining scores are 15 and 16. [ANP25, Lemma 6](https://arxiv.org/html/2311.01672v2#S7) · [Correia v4, §§3–4](RESULT-v4.md)

The simple core exterior has length $3m$ and contains $m$ of its apices and $2m$ negative vertices. The core has $h$ vertices of each label, so $m\le h$. The exterior cannot be triangular because it would be a short lift and would bound a nonempty region on each side in the ambient cover. Thus $m\ge2$. The $3h-2m$ interior negative vertices each require two positive spokes, and each triangle supplies six. Hence $3(h-t)\le2m$ and $t\ge\lceil h/3\rceil$. Each positive triangle requires an apex port of each of the positive labels, so $t\le h$.

Contract the negative triangles and suppress the $b$ beads of the cubic bipartite quotient as in ANP25, §7. Write $a=h-b$ for its side size after suppression. The inherited bead and face bounds give $a\ge2$ and $b\ge3$. A reduced face of length $2d$ with $r$ incident beads lifts to length $3(d+r)$. The sum of the expanded perimeters in units of three is $3a+2b$. The $a+1$ inner perimeters are at least three, and at least one is at least four by ANP26, Theorem 11, applied to this extraction. Subtracting the exterior contribution $m$ shows $m\le2b-4$. Subtracting also the other $a$ minimum inner perimeters shows $q\le2b-m$ for each inner perimeter $3q$. The maximum number of triangles in that face is $\lfloor(2q-1)/3\rfloor$. [ANP25, Lemma 4(h–j), Corollary 2(b), Propositions 1–2 and §7](https://arxiv.org/html/2311.01672v2) · [ANP26, Theorem 11](https://arxiv.org/html/2412.19560v3#Thmtheorem11) · [Previous perimeter and bead bounds](RESULT-v3.md#32-the-new-parameters-and-the-reduced-map-bound)

| Score | $(h,t)$ | Least $m$ | Largest $a$ | Largest $q$ from these inequalities |
|---:|:---:|---:|---:|---:|
| 15 | $(8,7)$ | 2 | 5 | 10 |
| 15 | $(9,6)$ | 5 | 4 | 9 |
| 15 | $(10,5)$ | 8 | 4 | 8 |
| 15 | $(11,4)$ | 11 | 3 | 7 |
| 16 | $(8,8)$ | 2 | 5 | 10 |
| 16 | $(9,7)$ | 3 | 5 | 11 |
| 16 | $(10,6)$ | 6 | 5 | 10 |
| 16 | $(11,5)$ | 9 | 4 | 9 |
| 16 | $(12,4)$ | 12 | 4 | 8 |

## 4. Finite computation

### 4.1. Marked reduced maps and colorings

The map enumeration extends the Version 4 reduced-dart enumeration to $2\le a\le5$. One route generates all integer matrices with row and column sums three. The second generates unions of three perfect matchings. Every cubic bipartite multigraph admits such a decomposition by Hall's theorem and iteration. For every connected matrix, there are two cyclic orders at each cubic vertex. The programs retain exactly those rotation systems satisfying the sphere Euler equation, then canonically root the surviving orientable maps on apex-side darts. An edge bridge in a cubic bipartite graph would give a component in the bridge-deleted graph with degree-sum identity $3(|U|-|V|)=\pm1$. So there is no bridge, and cubicity also rules out a cut vertex. The facial walks therefore have distinct edges. The programs try all weak compositions or edge multisets of $b$ beads and all possible exterior faces, applying the perimeter bounds and the ANP25 Proposition 2 obstruction. In this obstruction two inner faces with larger perimeter $3q$ cannot share exactly $q-2$ beads. The root code retains edge reversal, vertex rotation, bead weights and which darts border the exterior. [Version 4 map enumeration](RESULT-v4.md#41-reduced-maps-and-ports) · [Inventory code](p1s10/inventory.py)

The color of an edge in the bipartite quotient is the negative label at its original triangle. The two parallel edges of a bead have distinct colors, and its incoming and outgoing edges have the same third color. Thus the reduced graph has a proper edge coloring with three colors. The code tries all those colorings, fixing their global naming at a root apex, and both internal color orders at each bead. It expands the colored map to the boundary site lists of every nontriangular face. It considers each allowed inner occupancy vector with total $t$. [Version 3 expanded-map proof](RESULT-v3.md#41-maps-and-port-quotas)

### 4.2. Quotas by Hall's condition

The port $(v,p)$ joins core vertex $v$ to a positive vertex of label $p\in\{1,2,3\}$, when the base labels are adjacent. For each of the nine allowed pairs of source and positive labels, each core vertex of the given source supplies one port. A bounded face holding $u$ triangles needs $u$ ports of the type. The exterior has demand $h-t$. Every core vertex must be assigned once and may be assigned only to a face incident with it.

Make a bipartite graph between the $h$ vertices of a fixed source label and the $h$ slots obtained by repeating each face by its demand. A slot is adjacent exactly to vertices on that face. For any subset of slots, its neighbors are the union of the eligible vertices of the represented faces. Including all slots for those faces leaves that union unchanged and raises the demand. Hall's condition is therefore equivalent to comparing the total demand of every subset of faces with the size of its union of eligible vertices. The four source labels supply four tests, since different positive labels for a fixed source have independent quotas. A second implementation fills distinguishable slots directly, keeping the set of unused vertices, to test the same existence predicate. When the exterior demand equals the number of eligible vertices, the matching pass assigns those vertices to the exterior first. The program materializes projected endpoint factors after quota feasibility. [Quota inventory and the matching replay](p1s10/inventory.py)

### 4.3. Disk recursion and global joins

Replace each positive facial triangle with a hub joined to its three original vertices. Each component is a tree with three branches of three spokes each. At a shared boundary site, split its spokes into consecutive leaves according to their cyclic order. For a single component, each branch must occupy a circular block in the selected leaf order. For two components, alternating leaves force crossing paths. Conversely, if every branch is a block and no pair of components alternates, each tree can be drawn in the convex hull of its leaves. On a strictly convex circle any intersection of different hulls would give alternating leaves. This reverses by collapsing consecutive copies of a site and restoring each triangle at its hub. [Disk layout proof](RESULT-v4.md#42-recursive-disk-layouts)

In a noncrossing partition of split leaves, a component occupies a contiguous interval. To see it, cut the circular list and choose a component with inclusion-minimal first-to-last interval. A foreign leaf in its interior would force all leaves of that other component inside, to avoid alternation. That contradicts minimality. The interval ends project to distinct sites. If the ends project to one site, either the interval is confined to that site or its complement is confined to that site. Both are impossible since every tree uses at least three sites. The chosen tree has all its leaves on one closed arc and all other trees have theirs on the complementary closed arc. Each arc includes its endpoints and each has at least three sites. The computation tries every such cut and every fitting single tree. For a port factor, a selected endpoint must be the unique endpoint in the open chosen arc if there is one, or one of the shared boundary endpoints if there is none. Two endpoints in the open arc exclude the option. Remove the selected endpoint and recurse on the complementary factor. The base case enumerates the feasible single trees. One replay checks the combined split directly, and the other glues disjoint drawings on opposite sides of the chord. At the chord endpoints each group of spokes retains its local order. [Recursive disk code](p1s9/ear_disk.py)

Use a mask of the used ports for every feasible disk layout. A product of masks is feasible exactly when they are pairwise disjoint and cover every interior port. Exterior ports not selected by any bounded face can go outside. In the conditioned search all but the last disk are solved from their projected factors, then the remaining disk is solved for each assignment of compatible earlier masks. Its factors must avoid the earlier masks and include every still uncovered interior port. In the unconditioned search each disk is solved from its original factors and then the resulting masks are joined. Both orders are valid because the backtracking state retains every endpoint factor and both join orders enforce the entire port coverage condition. [Stage 10 disk driver](p1s10/disks.py)

| Score | $(h,t)$ | Eligible marked maps | Color and occupancy rows | Pass port quotas |
|---:|:---:|---:|---:|---:|
| 15 | $(8,7)$ | 672 | 256,448 | 4,738 |
| 15 | $(9,6)$ | 528 | 449,536 | 0 |
| 15 | $(10,5)$ | 468 | 1,241,088 | 4,778 |
| 15 | $(11,4)$ | 125 | 880,640 | 0 |
| 16 | $(8,8)$ | 672 | 81,408 | 126 |
| 16 | $(9,7)$ | 1,794 | 2,272,000 | 0 |
| 16 | $(10,6)$ | 1,555 | 4,687,872 | 14,990 |
| 16 | $(11,5)$ | 1,279 | 11,022,336 | 0 |
| 16 | $(12,4)$ | 352 | 7,098,368 | 0 |

Across both scores there are 5,652 distinct marked maps, 27,989,696 color and occupancy rows, and 24,632 feasible quota cases. The new $a=5$ stratum has 20 distinct unweighted spherical maps. The 24,632 quota cases yield 86,966 disk inputs, including 2,564 with four triangles. The largest four-tree input had 29,160,000 endpoint tuples for a single tree and $13{,}141{,}440{,}450{,}684{,}518{,}400{,}000$ possible numbered assignments before using geometry. The count equals the product of its nine endpoint-factor sizes times $(4!)^9$. The recursion works directly with unordered layouts.

The three conditioned shards covered every case. A smaller empty disk rejected 5,110 score-15 cases and 8,302 score-16 cases. The other cases supplied 26,380 and 56,880 disjoint smaller-disk products respectively. Of those, 24,846 and 53,332 passed the final port projection. All yielded zero joins. These are exhaustive exclusions in the relaxed search space. Since every extraction of score 15 or 16 yields one of the case keys and would give a successful layout and port join, the relaxed exclusion proves Theorem 1. [Run receipt](p1s10/primary-receipts.json) · [Replay instructions](p1s10/REPLAY.md)

The unconditioned traversal rejected 8,254 score-15 cases and 14,724 score-16 cases at an empty disk. It found 20 pairwise-disjoint mask products, all at score 16. An explicit set check independently rebuilt the used ports from the disk layouts for those two cases. Each of the 20 products left a required interior port unused. A cyclic-word replay using face-first port allocations reproduced the conditioned decisions for all 3,079 cases in a fixed every-eighth-case stratum. The two complete disk traversals share the boundary-arc reduction and the single-tree branch-arc code. [Receipt and exact coverage](p1s10/receipts.json) · [Explicit port-set receipts](p1s10/explicit-ports.jsonl) · [Cyclic-word receipt](p1s10/word-sample-check.log)

## 5. Verification and limitations

Python 3.14.4 ran on x86-64 Linux on an Intel Core i5-10400 at niceness 10. The two map generators produced identical canonical maps. Hall feasibility and the independent slot-matching replay agreed on all 24,632 case keys and covered every marked map. The replays share some code and geometric reductions. The three conditioned shards used 381.35 CPU seconds in total, the unconditioned traversal used 992.62 CPU seconds, and the cyclic-word sample used 68.83 CPU seconds. The score-14 regression reproduced the released 970 marked maps, 1,555 quota cases and 2,802 compatible final projections with zero joins. Stage 10 began from campaign revision `c1200a6`. Independent red-team review, human expert review and Lean verification are outstanding. Even folds from 24 onward remain open. [Inventory coverage](p1s10/matching-coverage.json) · [Replay instructions](p1s10/REPLAY.md) · [Stage 9 independent review](REDTEAM-9.md)

## 6. AI use and acknowledgements

OpenAI Codex (GPT-6 family) extended the reduction, implemented the Hall test and replay drivers, ran the exact computation and prepared this draft. The proof uses the semi-cover and bead methods of Dickson Y. B. Annor, Yuri Nikolayevsky and Michael S. Payne, the parity theorem of Dan Archdeacon and R. Bruce Richter, and the single-graph equivalence summarized by Petr Hliněný and Robin Thomas. The stage also uses the previous Correia editions and credits the earlier Codex sessions and independent reviews recorded there.

## 7. Data, code and citation

The local certificate contains the complete map and case inventories, the per-case rejection receipts, the replay sources and inherited kernels. It uses standard-library Python. The archive SHA-256 is `7d3b967d3642a0535d0e4f426b143372d332a258efc1413a099508e22a8b553a`. The proposed release license is CC BY 4.0 for text and Apache-2.0 for code. [Certificate archive](p1s10/fold22-certificates.tar.gz) · [SHA-256 manifest](p1s10/COMPUTATION.SHA256SUMS) · [BibTeX](p1s10/references.bib) · [Text license](https://creativecommons.org/licenses/by/4.0/) · [Code license](https://www.apache.org/licenses/LICENSE-2.0)

Tomás Correia, *A computer-assisted exclusion of fold 22 for planar covers of $K_{1,2,2,2}$*, Version 5 draft, 5 December 2026.

## References

- Seiya Negami, *Enumeration of projective-planar embeddings of graphs*, Discrete Mathematics 62 (1986), 299–306. [DOI](https://doi.org/10.1016/0012-365x(86)90217-7)
- Seiya Negami, *The spherical genus and virtually planar graphs*, Discrete Mathematics 70 (1988), 159–168. [DOI](https://doi.org/10.1016/0012-365x(88)90090-8)
- Dan Archdeacon and R. Bruce Richter, *On the parity of planar covers*, Journal of Graph Theory 14 (1990), 199–204. [DOI](https://doi.org/10.1002/jgt.3190140208)
- Petr Hliněný, *Another two graphs with no planar covers*, Journal of Graph Theory 37 (2001), 227–242. [DOI](https://doi.org/10.1002/jgt.1018)
- Dan Archdeacon, *Two graphs without planar covers*, Journal of Graph Theory 41 (2002), 318–326. [DOI](https://doi.org/10.1002/jgt.10075)
- Petr Hliněný and Robin Thomas, *On possible counterexamples to Negami's planar cover conjecture*, Journal of Graph Theory 46 (2004), 183–206. [DOI](https://doi.org/10.1002/jgt.10177)
- Dickson Y. B. Annor, Yuri Nikolayevsky and Michael S. Payne, *$K_{1,2,2,2}$ has no $n$-fold planar cover for $n<14$*, Graphs and Combinatorics 41 (2025), article 126. [DOI](https://doi.org/10.1007/s00373-025-02983-w)
- Dickson Y. B. Annor, Yuri Nikolayevsky and Michael S. Payne, *Three theorems on Negami's planar cover conjecture*, Discrete Mathematics & Theoretical Computer Science 28(3) (2026), article 14. [arXiv v3](https://arxiv.org/abs/2412.19560v3)
- Tomás Correia, *A computer-assisted exclusion of 14-fold planar covers of $K_{1,2,2,2}$*, Version 1 (2026). [DOI](https://doi.org/10.5281/zenodo.24842695)
- Tomás Correia, *A computer-assisted exclusion of planar covers of $K_{1,2,2,2}$ below fold 18*, Version 2 (2026). [DOI](https://doi.org/10.5281/zenodo.24845436)
- Tomás Correia, *A computer-assisted exclusion of planar covers of $K_{1,2,2,2}$ below fold 20*, Version 3 (2026). [DOI](https://doi.org/10.5281/zenodo.24849683)
- Tomás Correia, *A computer-assisted exclusion of 20-fold planar covers of $K_{1,2,2,2}$*, Version 4 (2026). [DOI](https://doi.org/10.5281/zenodo.24851894)
