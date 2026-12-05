# A computer-assisted exclusion of fold 20 for planar covers of $K_{1,2,2,2}$

Tomás Correia · Independent researcher · [www.tomdco.com](https://www.tomdco.com)

5 December 2026 · Version 4 draft for review

## Abstract

We exclude 20-fold planar covers of $K_{1,2,2,2}$ by extending the semi-cover reduction of Annor, Nikolayevsky and Payne. The proof reduces a minimum-fold cover to a semi-cover with eight core sheets and six positive triangles. The principal computation checks 1,555 possible colored core and face-occupancy cases. It uses a recursive disk test that removes one tree at a time along a boundary arc. All cases fail the disk or port-compatibility constraints. Combined with the previous exclusion below fold 20 and the parity theorem, this gives a lower bound of 22. The draft is computer-assisted and is pending independent red-team and human expert review.

## 1. Introduction

A planar cover of a graph is a finite planar graph mapping onto it with a bijection on each vertex neighborhood. An $n$-fold cover has $n$ vertices above each base vertex. A graph embedded in the projective plane lifts to a planar double cover. Negami proved the converse for planar double covers in 1986 and for regular finite planar covers in 1988, when he formulated the unrestricted conjecture for connected graphs. Results of Archdeacon, Fellows, Hliněný and Negami reduce the conjecture to excluding finite planar covers of $K_{1,2,2,2}$. Hliněný and Thomas give the equivalence and history. Archdeacon and Richter proved that a planar cover of a connected nonplanar graph has even fold. [Negami 1986](https://doi.org/10.1016/0012-365x(86)90217-7) · [Negami 1988](https://doi.org/10.1016/0012-365x(88)90090-8) · [Hliněný and Thomas 2004](https://doi.org/10.1002/jgt.10177) · [Archdeacon and Richter 1990](https://doi.org/10.1002/jgt.3190140208)

Annor, Nikolayevsky and Payne excluded $n<14$ and proved further structural restrictions. In particular, the core of a semi-cover extracted from a putative minimum-fold cover must have an internal nontriangular face longer than nine. Successive computer-assisted versions excluded folds 14, 16 and 18. The fold-18 work rules out the relevant extractions with score at most 13, where the score is the sum of the core fold and the number of positive triangles. The present draft extends the computation to score 14. Its disk search removes a component along a closed boundary arc and restricts the remaining port factors to the complementary arc. [ANP25](https://doi.org/10.1007/s00373-025-02983-w) · [ANP26](https://arxiv.org/abs/2412.19560v3) · [Correia v1](https://doi.org/10.5281/zenodo.24842695) · [Correia v2](https://doi.org/10.5281/zenodo.24845436) · [Correia v3](https://doi.org/10.5281/zenodo.24849683)

## 2. Results

**Theorem 1 (computer-assisted).** There is no 20-fold planar cover of $K_{1,2,2,2}$.

**Corollary 2.** There is no planar cover of $K_{1,2,2,2}$ of positive fold less than 22.

Corollary 2 follows from Theorem 1, the previous exclusion below fold 20, and parity. The base is connected and nonplanar, since its 18 edges exceed the planar bound of 15 for seven vertices. [Correia v3](https://doi.org/10.5281/zenodo.24849683) · [Archdeacon and Richter 1990](https://doi.org/10.1002/jgt.3190140208)

## 3. Reduction to score 14

Suppose a 20-fold planar cover exists. The previous bound makes it a minimum-fold cover, hence connected. Label the base $0,\pm1,\pm2,\pm3$, with nonedges between opposite labels and with apex $0$. Use the spherical normal form of ANP25, Lemmas 1 and 3. A short lift of an octahedral triangle is facial, since the base triangle is chordless and its deletion leaves a connected graph. A long lift is a component of the triangle preimage of length greater than three. Normalize so a long triangle lift never bounds a face. An inclusion-minimal closed disk bounded by a long octahedral lift yields a semi-cover as in ANP25, §4 and Lemma 4. In the label convention where its boundary is positive, it has a connected negative $K_4$ core $H$ and positive facial triangles in the bounded faces of $H$. Let $h$ be the fold of $H$ and $t$ the number of these triangles. The semi-cover contains $h+t$ vertices in each coordinate pair $\{i,-i\}$. [ANP25, Lemmas 1, 3 and 4](https://arxiv.org/html/2311.01672v2) · [Previous reduction](RESULT-v3.md#3-reduction)

Let $L$ be the sum of lengths of the long octahedral lifts. At each octahedral vertex, cutting its edge rotation at the apex direction gives a linear sequence of four octahedral edge directions with three adjacencies. The four short triangle lifts through that vertex would require four distinct adjacencies, so at least one of the lifts is long. For strictness, choose a negative core vertex inside an inclusion-minimal closed disk bounded by a long lift with positive labels. A long lift through that vertex differs from the boundary and by minimality leaves the disk. Its crossing of the boundary in the plane graph includes a vertex. There is therefore a repeated incidence. All lengths are multiples of three, so $L\ge6n+3=123$. [ANP25, §7](https://arxiv.org/html/2311.01672v2) · [Fold-18 review of the strict count](redteam-v3/REDTEAM.md#strictness-opposite-pairs-and-parameter-exhaustiveness)

Group the long lifts by the four opposite pairs of octahedral triangle types. Within any nonempty family the cycles are pairwise disjoint and the complementary-region adjacency graph is a tree. Take two leaf regions. An innermost closed long-lift disk in each leaf closure yields an extraction strictly in that open leaf, avoiding all lifts of the fixed family. If every extraction had score at least 15, these two would use at least 30 of the 40 vertices in each coordinate pair. Family length is three times the number of its vertices in any one coordinate pair, so it is at most 30. The same bound holds for the empty family. Summing gives $L\le120$, a contradiction. Thus some extraction has score at most 14. The calculations through fold 18 exclude scores at most 13 with constraints on the extraction alone, so the score here is exactly 14. [ANP25, Lemma 6](https://arxiv.org/html/2311.01672v2) · [Fold-18 computation](RESULT-v3.md#4-computation)

The core exterior has simple length $3m$ with $2\le m\le h$. There are $3h-2m$ negative vertices off the exterior, each requiring two positive spokes, and each triangle supplies six such spokes. Hence $3(h-t)\le2m$, so $t\ge\lceil h/3\rceil$. The apex ports give $t\le h$. The bead bound and the shared-bead obstruction yield $h\ge6$ as in the earlier reduction. Contract the negative triangles and suppress the $b$ beads of the cubic bipartite quotient. The reduced graph has $a=h-b$ vertices on each side, with $a\ge2$ and $b\ge3$. The $a+1$ inner perimeters in units of three sum to $3a+2b-m$. Each is at least three, and at least one is four or larger by ANP26, Theorem 11, whose hypotheses hold for this extraction. Thus $m\le2b-4$, and each individual inner perimeter $q$ is at most $2b-m$. A face of perimeter $3q$ holds at most $\lfloor(2q-1)/3\rfloor$ triangles by ANP25, Lemma 4(j). These inequalities give the complete arithmetic frontier for score 14. [ANP25, Lemma 4, Corollary 2(b), Propositions 1–2 and §7](https://arxiv.org/html/2311.01672v2) · [ANP26, Theorem 11](https://arxiv.org/html/2412.19560v3#Thmtheorem11) · [Earlier perimeter argument](RESULT-v3.md#32-the-new-parameters-and-the-reduced-map-bound)

| $(h,t)$ | Least $m$ | Largest $a$ | Largest $q$ from these inequalities |
|:---:|---:|---:|---:|
| $(7,7)$ | 2 | 4 | 8 |
| $(8,6)$ | 3 | 4 | 9 |
| $(9,5)$ | 6 | 4 | 8 |
| $(10,4)$ | 9 | 3 | 7 |

## 4. Finite computation

### 4.1. Reduced maps and ports

We extend the fold-18 enumeration, keeping its rooted dart representation. One pass enumerates cubic bipartite multiplicity matrices and the other enumerates triples of perfect matchings. A cubic bipartite multigraph decomposes into three perfect matchings by Hall's theorem and iteration. Both passes enumerate vertex rotations, retain sphere maps by Euler's formula, place all bead counts on the reduced edges and mark each possible exterior. ANP25, Proposition 2, permits rejection if two interior faces share exactly $q-2$ beads, where $q$ is their larger perimeter in units of three. The code restores the four core labels by proper edge coloring, with both choices at each bead and a fixed naming of the sign pairs at a root apex. The second pass independently checks the expanded colorings. [Fold-18 map and coloring proof](RESULT-v3.md#41-maps-and-port-quotas) · [Score-14 inventory](p1s9/assess.py)

For each core vertex $v$ of label $s$, its port of type $(p,s)$ for $p\in\{1,2,3\}$ and $p\ne-s$ can be used once. An inner face holding $u$ triangles requires exactly $u$ distinct vertices of each source label for each port type. Any unused ports are on the exterior. We enumerate these endpoint factors independently for each port type and project them to the individual faces. One pass counts allocations by assigning one distinct vertex to a face quota at a time. The other fills distinguishable face slots and divides by the factorial of each slot multiplicity. For the surviving cases the program materializes factors by vertex-first and face-first enumeration respectively. These give all genuine incidences and permit a larger set of configurations sufficient for an exclusion. [Inventory](p1s9/assess.py) · [Earlier quota method](RESULT-v3.md#41-maps-and-port-quotas)

| $(h,t)$ | Marked maps | Color and occupancy vectors | Pass port quotas |
|:---:|---:|---:|---:|
| $(7,7)$ | 122 | 5,120 | 0 |
| $(8,6)$ | 347 | 149,248 | 1,555 |
| $(9,5)$ | 293 | 326,912 | 0 |
| $(10,4)$ | 208 | 656,384 | 0 |
| Total | 970 | 1,137,664 | 1,555 |

There are 11 distinct unweighted spherical maps from 782 spherical rotations and 416,028 weighted outer-face trials. The 1,555 feasible quota cases yield 5,188 disk inputs, including 200 with four triangles. Those four-tree disks account for $41{,}095{,}250{,}218{,}110{,}525{,}898{,}752$ numbered endpoint ranks before using geometry.

### 4.2. Recursive disk layouts

Shrinking each positive facial triangle to a hub attached to its three original vertices turns the disk filling into a collection of trees. Each tree has three branches of three spokes apiece. At each shared boundary vertex split the spoke ends into consecutive leaves in their order around that site. A tree can be drawn precisely when the leaves of each branch form a circular block in that tree's leaf order. For several trees, a common split must also have no alternating leaves from two components. Alternating leaves force crossing paths. If every pair avoids alternation, placing the split leaves on a strictly convex circle makes the components' convex hulls disjoint and gives a drawing by drawing each tree in its own hull. The branch and splitting operations reverse to yield the original facial triangles and their spokes. [Fold-18 disk proof](RESULT-v3.md#42-disk-layouts-and-consistent-joins)

In any noncrossing partition of the split leaves into at least two components, some component occupies a single interval of leaves. To see this, cut the circular list and choose a component whose first-to-last interval is inclusion-minimal. A foreign leaf strictly between its ends would force its whole component to lie between them, since a leaf outside would alternate with the first component. This contradicts minimality. The interval ends project to two distinct original sites since the component uses at least three distinct sites. In the original circular order, the chosen tree lies on one closed arc, and all other trees lie on the complementary closed arc. Each arc has at least three sites. The arc endpoints belong to both arcs and can host different ports.

The recursion tries every ordered pair of arc endpoints. For each of the nine port types, it selects one endpoint of the chosen tree from an allowed $u$-set on the chosen arc, and requires the other $u-1$ endpoints to lie in the complementary arc. It enumerates fitting single trees in these projected pools and passes the compatible reduced factors to a recursive call. The base case enumerates all fitting single trees. The interval argument, applied at each recursion, ensures that every feasible layout is reached. The split-based implementation checks a common boundary split after combining trees. The gluing implementation draws the selected tree and the recursive remainder on opposite sides of a chord joining the two arc endpoints. At a shared endpoint the chord separates the two groups of spokes and gives an admissible split. Each original port occurs at most once because the recursion removes its endpoint from its factor. [Recursive disk code](p1s9/ear_disk.py)

### 4.3. Port joins

A disk layout gives a mask of the used ports, with $(v,p)$ represented by bit $3v+p-1$. A product of masks is feasible precisely when the masks are pairwise disjoint and cover every interior port. For each type this exactly says that its assigned vertices are distinct, satisfy the face quotas, and leave all unused vertices incident to the exterior.

One run computes the masks of the smaller disks first. For each product of these masks that can extend to compatible ports, the last disk receives only the remaining permitted endpoint sets. In the second run each disk is solved from its unconditioned factors, and all products for cases with no empty disk are tested for disjointness and required coverage. These two traversals test the same relaxation in different orders. Both share the recursive interval argument and the one-tree branch-arc routine in their complete runs. The gluing route gives an independent check of the split-based assembly rule. The earlier inverse-contour and pair-clique routes provide additional disk controls and spot checks. [Conditioned search](p1s9/conditioned.py) · [Unconditioned replay](p1s9/case_probe.py)

The conditioned run ruled out 953 cases at a smaller disk. The remaining cases supplied 177,412 products of smaller-disk port masks, of which 174,610 failed port compatibility before the final disk. The 2,802 compatible projections yielded zero joins. The unconditioned run found an empty required disk in 1,548 cases. The other seven yielded 40 products of local port sets. A separate set-based replay confirmed that every one of the 40 reused a port. The two runs agreed on the 3,348 face-mask lists that both computed. A third complete run of the conditioned search with the cyclic-word one-tree checker in place of branch arcs reproduced the decision file byte for byte. These cases exhaust score 14. The contradiction with the long-lift count proves Theorem 1. [Run record](p1s9/RUN.json) · [Receipt checker](p1s9/check_receipts.py)

## 5. Verification and limitations

The computation used Python 3.14.4 on an Intel Core i5-10400 x86-64 Linux host at niceness 10. The two inventories agreed byte for byte, including a SHA-256 digest of the ordered 1,137,664-row quota stream. The certificate archive preserves the full case data, decisions, and replay logs. [Certificate](p1s9/score14-certificates.tar.gz) · [SHA-256 manifest](p1s9/COMPUTATION.SHA256SUMS) · [Replay instructions](p1s9/REPLAY.md)

The prior fold exclusions, the sourced normalization and semi-cover theorems, and parity enter as mathematical inputs. This stage uses no Lean formalization. Human expert review of the reduction and its correspondence to code, and an independent red-team review of this version, are pending. Negami's conjecture remains open and this theorem leaves the even folds from 22 onward open.

## 6. AI use, availability and acknowledgements

OpenAI Codex (GPT-6 family) carried out the stage-9 literature search, developed the disk recursion and its replay, and drafted the write-up. The reduction and earlier code build directly on the published work of Annor, Nikolayevsky and Payne and the campaign's previous fold exclusions. Publication and a permanent identifier for this draft are pending. The intended license is CC BY 4.0 for text and Apache-2.0 for code.

## References and citation

- Seiya Negami, *Enumeration of projective-planar embeddings of graphs*, Discrete Math. 62 (1986), 299–306. [DOI](https://doi.org/10.1016/0012-365x(86)90217-7)
- Seiya Negami, *The spherical genus and virtually planar graphs*, Discrete Math. 70 (1988), 159–168. [DOI](https://doi.org/10.1016/0012-365x(88)90090-8)
- Dan Archdeacon and R. Bruce Richter, *On the parity of planar covers*, J. Graph Theory 14 (1990), 199–204. [DOI](https://doi.org/10.1002/jgt.3190140208)
- Petr Hliněný and Robin Thomas, *On possible counterexamples to Negami's planar cover conjecture*, J. Graph Theory 46 (2004), 183–206. [DOI](https://doi.org/10.1002/jgt.10177)
- Dickson Y. B. Annor, Yuri Nikolayevsky and Michael S. Payne, *$K_{1,2,2,2}$ has no $n$-fold planar cover for $n<14$*, Graphs Combin. 41 (2025), 126. [DOI](https://doi.org/10.1007/s00373-025-02983-w)
- Dickson Y. B. Annor, Yuri Nikolayevsky and Michael S. Payne, *Three theorems on Negami's planar cover conjecture*, DMTCS 28:3 (2026), 14. [arXiv v3](https://arxiv.org/abs/2412.19560v3)
- Tomás Correia, previous computer-assisted exclusions at folds 14, 16 and 18, Zenodo (2026). [v1](https://doi.org/10.5281/zenodo.24842695) · [v2](https://doi.org/10.5281/zenodo.24845436) · [v3](https://doi.org/10.5281/zenodo.24849683)

Tomás Correia, *A computer-assisted exclusion of fold 20 for planar covers of $K_{1,2,2,2}$*, Version 4 draft, 5 December 2026.
