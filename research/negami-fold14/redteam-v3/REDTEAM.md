# P1S8 independent review of the Negami fold-18 exclusion

## Published v2.0 checker impact

**Verdict: no impact on the fold-14 or fold-16 conclusions.** The inherited defect was in a diagnostic count in the second implementation. The published v2.0 inputs complete even with the original code. The corrected checker independently reproduced every published decision. [Published v2.0](https://doi.org/10.5281/zenodo.24845436)

The exact functional change from the fold-16 routine at `eb9bc33:p1s5/verify.py:173` to the fold-18 routine added at `18b257e:p1s7/verify_disks.py:19` is:

```diff
-        indexes.append({v: sum(classes[w] for w in valid[v]) for v in classes})
+        indexes.append({v: sum(classes.get(w, 0) for w in valid[v]) for v in classes})
```

The earlier file is unchanged in `18b257e`. For one port slot, `classes` is a `defaultdict(int)` keyed by endpoints actually used by fitting single trees. The eligible-partner relation can name a boundary endpoint with no fitting tree. In the old routine, `classes[w]` inserts that missing endpoint with value zero while the dictionary comprehension iterates over `classes`. The insertion raises `RuntimeError: dictionary changed size during iteration`. The two-tree regression reproduces the exception with an extra allowed endpoint and compares the fixed count of one to explicit pair enumeration. I also reproduced the old exception on fold-18 case `[8,219,121,[2,1,1]]`, face 1. The fixed version counted 4,466 port-compatible pairs and recovered the four certified planar layouts. [Spot test](spot_test.py)

For a missing key the correct bitset is empty. Existing classes contain disjoint bitsets within one port slot, so the sum gives their union. An intersection over the nine slots counts precisely the compatible partners of each fitting tree. Partner compatibility is symmetric, and each partner must differ at every slot, so the ordered total is twice the unordered total. The changed expression gives the same bitsets and counts whenever the old code returns. In `disk()` the count is stored only under `stats['port_compatible_pairs']`. The compatibility graph, cliques, final endpoint checks, common-split decisions and joins are computed separately. An exception aborts verification and cannot certify a partial result. The forward implementation uses a separate pair-counting path. The original fold-14 checker has no call to the defective function.

### Replay of the published inputs

I downloaded the fold-14 archive from its first Zenodo edition, and the v2.0 PDF and fold-16 archive from record 24845436. The PDF SHA-256 was `66f4c7d48bbf2ba1ee7740d55559a06a2361cccaf1f46744a54a2be744063b2d`. Both archives matched the local release bytes. The fold-16 archive SHA-256 was `27e7626724dfec10f5f932b29fdcf6a2f9d7dd8d7d957b81cc4085543890e58c`. [Fold-14 record](https://doi.org/10.5281/zenodo.24842695) · [Fold-16 record](https://doi.org/10.5281/zenodo.24845436)

| Replay | Evidence |
| --- | --- |
| Original fold 14 | Verified 66 manifest entries. Ran `p1s2/search.py replay`, `p1s2/check_cores.py replay` and `p1s2/check_disks.py replay` under Python 3.14.4 with assertions enabled. All 49 certificate files matched byte for byte, including the 42 compressed disk streams. The 14 cases each have an empty required disk. |
| Fold 16 with the checker fix | Verified all 16 manifest entries before patching only the replay copy. Ran `p1s5/run.py generate replay` and `p1s5/run.py verify replay` with the one-line fix above. All six certificate JSON files matched the shipped bytes. All 88 cases and 264 disks checked. Each case has an empty required disk. All 40 three-tree disks have zero compatible cliques. |
| Fold-14 subset with the checker fix | Replayed as the score-at-most-ten subset of the corrected fold-16 computation. The P1S6 cross-edition test independently matched the same 14 cases, all 42 projected disk factors and all 46 accepted numbered disk ranks against the original fold-14 traces. |
| Unpatched fold 16 | Ran the unmodified published verifier against `p1s5/cert`. It completed and matched all 264 disk decisions, controls and summary, confirming that the failure was never triggered by these inputs. |

## Fold-18 mathematical red-team

**NO GAP FOUND.** The source hypotheses, strictness argument, new parameter list and both complete replays checked out. Independent tests also checked the new port joins and real disk examples.

I checked the statements and applicability of the cited results in the exact versioned source PDFs. The SHA-256 digests are `beaaae1a46b6f80920a79d1ef80df6c3362617ab4e000dbd49fe1855ff913b16` for ANP25 and `b349c5932e4c1ff298d9a43a5493c27974dcebfa614a009ed0c998f5a1280480` for ANP26. Human expert review of the imported proofs, this reduction and its code correspondence remains pending. [ANP25](https://arxiv.org/pdf/2311.01672v2) · [ANP26](https://arxiv.org/pdf/2412.19560v3)

| Imported result | Hypotheses and use |
| --- | --- |
| ANP25 §1 and Theorem 1, ANP26 Theorem 1, parity | ANP gives the lower bound 14. The audited v2.0 then excludes 14 and 16. Parity excludes the intervening odd folds for the connected nonplanar base. An assumed 18-fold cover is of minimum fold and connected, since every component would be a cover of the base. [ANP25, pp. 1–2](https://arxiv.org/pdf/2311.01672v2#page=1) · [ANP26, p. 1](https://arxiv.org/pdf/2412.19560v3#page=1) · [Parity](https://doi.org/10.1002/jgt.3190140208) |
| ANP25 Lemmas 1 and 3, ANP26 Lemma 5 | Each short triangle lift covers a peripheral cycle. Deleting the base triangle leaves $K_4$ or $K_{2,1,1}$. For a minimum-fold cover with maximum triangular-face count, Lemma 3 allows the choice with no facial long triangle lift. The conditions are intrinsic to the spherical drawing. [ANP25, pp. 3–5](https://arxiv.org/pdf/2311.01672v2#page=3) · [ANP26, pp. 2–3](https://arxiv.org/pdf/2412.19560v3#page=2) |
| ANP25 §4 and Lemma 4, ANP26 §5 and Lemma 12 | The selected closed disk contains no second whole long lift. Opposite-sign core labels are absent from its boundary, so an interior apex or negative vertex gives an entire interior core. Selecting a core with no nested component of the same lift meets the extraction hypothesis. Parts (a), (e), (g) give the genuine 2-connected core. Parts (b)–(f) give the positive triangles and their faciality. Parts (h)–(j) give the perimeter pattern, the internal face prohibition and the strict occupancy cap. The cap for length $3q$ is $3u<2q$, so $u\le\lfloor(2q-1)/3\rfloor$. [ANP25, pp. 5–7](https://arxiv.org/pdf/2311.01672v2#page=5) · [ANP26, pp. 12–13](https://arxiv.org/pdf/2412.19560v3#page=12) |
| ANP25 Corollary 2(b) and Propositions 1–2 | The first two results exclude one and two internal nontriangular faces. Their conclusions apply to any semi-cover meeting Lemma 4. Corollary 2(a), which would also require minimum core fold among semi-covers, is unused. Proposition 2 applies to two internal faces of lengths at most $3q$ and forbids sharing exactly $q-2$ beads. The enumeration uses this equality for the larger length in units of three and excludes the marked exterior from the test. [ANP25, pp. 10–16](https://arxiv.org/pdf/2311.01672v2#page=10) |
| ANP25 §7 and Lemma 6 | Section 7 gives the strict total-length observation. Lemma 6 uses lower bounds on the two core parameters separately. The fold-18 argument obtains the score version directly using disjoint extractions for each opposite pair. [ANP25, pp. 17–19](https://arxiv.org/pdf/2311.01672v2#page=17) |
| ANP26 Theorems 11 and 15 | Theorem 11 applies to the actual extraction and gives at least one internal nontriangular face of length above nine. Theorem 15 supplies the same restriction under Lemma 12. The prohibition of hexagons in Lemma 12(i) is a face condition. The computation uses that condition. The separate wheel obstruction and 4-connectivity corollary are unused. [ANP26, pp. 12–15](https://arxiv.org/pdf/2412.19560v3#page=12) |

### Strictness, opposite pairs and parameter exhaustiveness

- At any octahedral vertex, cutting the edge rotation at the apex direction leaves a linear order of four octahedral directions. Four distinct incident octahedral triangles require four distinct adjacencies, and the linear order has only three. Every octahedral vertex therefore lies on a long lift. In a closed inclusion-minimal disk, an interior negative core vertex belongs to another long lift, of a different label triple from the boundary. The curve has a point outside the closed disk by minimality and a point inside by construction. Crossing the Jordan boundary in the embedded graph means a shared vertex or edge. In the latter case the endpoints are shared vertices. This produces a repeated incidence. Since the cycle lengths are multiples of three, the resulting lower bound is $L\ge6n+3=111$.
- In a nonempty opposite-pair family, its disjoint cycles give a tree of complementary regions. Two leaf closures are Jordan disks, even for the two sides of the same cycle. In either closure the minimal subdisk has no different complete long curve inside it, including curves touching at vertices or along edges. The core and all of its bounded faces remain inside the open subdisk and hence in the open leaf. The two extracted subgraphs avoid every member of that family. If their scores are all at least 14, each family uses at most $36-28=8$ vertices in any coordinate pair, and hence contributes at most 24 to the length. Empty families contribute zero. Thus $L\le96$, a contradiction. The weak bound $108$ already suffices at fold 18, whereas fold 16 uses the strict $99>96$.
- A bounded face of the reduced map is incident with each bead on one of its two face sides. The quotient and the reduced graph are bridgeless by cubic bipartite degree balance, and a cubic cut vertex would force a bridge. The face perimeters therefore count the actual boundary sites; digons in the reduced graph are allowed. The suppressed necklace case is covered by Corollary 2(b). The earlier bead deficit gives $b\ge3$, and the Proposition 2 argument for $h=5$ applies uniformly to these extractions. With $a\ge2$, the sum of the expanded perimeters in units of three is $3a+2b$, and their interior sum is $3a+2b-m$. It is at least $3(a+1)+1$. Hence $m\le2b-4$. This restriction uses the actual extraction's ANP26 obstruction, so it remains valid even when considering an enlarged port search.
- Interior negatives require $2(3h-2m)$ spokes, while the triangles supply six apiece. This gives $3(h-t)\le2m\le2h$. The apex ports also give $t\le h$. With the old, fold-independent exclusion of scores at most 11, the inequalities give exactly the following arithmetic frontier. The code uses the largest attainable $t$ for each $h$ to apply the weakest perimeter constraint before enumerating occupancies. After testing the exact constraint for each vector it never needs a disk with four or more trees.

| $h+t$ | $(h,t)$ | Minimum $m$ | Maximum $a$ |
| ---: | :---: | ---: | ---: |
| 12 | (6,6) | 2 | 3 |
| 12 | (7,5) | 3 | 3 |
| 12 | (8,4) | 6 | 3 |
| 12 | (9,3) | 9 | 2 |
| 13 | (6,7) | 2 | excluded by $t\le h$ |
| 13 | (7,6) | 2 | 4 |
| 13 | (8,5) | 5 | 3 |
| 13 | (9,4) | 8 | 3 |

### Enumeration and search coverage

- The matrix and perfect-matching generators cover the same cubic bipartite multigraphs by Hall's theorem. Spherical rotation systems satisfy the face-count test by Euler's formula. The root-dart code retains the bipartition, cyclic rotations, bead weights and chosen outer face. Bead compositions and multisets exhaust all edge weights. The missing edge color at a bead is the same at either terminal, so the core coloring descends and is restored using both possible internal color orders. A common permutation of sign pairs fixes the root apex's colors. The second implementation checks colored expansions via explicit reconstruction.
- All applicable interior ports must be used. Unused outer-boundary ports can be assigned outside. Per-face factors are projections of the full allocation factors and therefore include all genuine choices. The two inventory checks share the marked-code format and coverage assumptions while using different quota enumerations.
- A facial positive triangle shrinks to a spoke tree with a hub. Splitting shared boundary sites in the embedding gives consecutive leaves at each site. A branch whose leaves are separated in its own tree's subsequence gives two vertex-disjoint paths with alternating ends. The same obstruction applies to different trees. A valid pair places the second component's support in a closed gap of the first component; equality at the gap ends accounts for shared sites. Since a single branch needs three different source labels, a second tree cannot fit into a split gap collapsing to one site. The three-clique search uses pairwise feasibility as a necessary condition, then tests the complete factors and a single common split. Both accepted three-tree layouts exercise this final test.
- The forward join's disjointness and interior coverage conditions are equivalent to membership in each full allocation factor after the face boundary and quota checks. Each layout uses every port at most once, so the bitmask sum is a set encoding without carries. Distinct layouts with the same set of used ports have the same join behavior. The two independent joins both reject every product.

### Independent spot tests

Run `nice -n 10 /usr/bin/python3 -I -B redteam-v3/spot_test.py /path/to/unpacked-fold18-archive`.

- Reconstructed all score-12 and score-13 occupancy vectors from the expanded lengths. Counted the placements of distinct vertices into each source label's inside and exterior slots by subset dynamic programming. Dividing by the product of the slot multiplicity factorials gives the unordered factors. All four factors matched for all 176,192 vectors and identified the same 858 cases.
- Exhausted the endpoint products and pairs for two actual two-tree disks using the split-and-disjoint-path oracle. For case `[8,151,108,[1,2,1,1]]` face 2 it recovered 65 fitting single trees and no layout. For case `[8,182,75,[2,2,1]]` face 1 it recovered 280 fitting single trees and exactly the one certified layout.
- Both of the actual accepted three-tree layouts passed the independent disjoint-path oracle in the original, reflected and rotated boundary orders. The oracle and both split routines rejected all 54 single typed exchanges between two trees, although every exchange preserves the port-factor sets. This tests the geometric condition beyond the allocation check.
- Rebuilt the port sets directly from the accepted leaf tuples and checked all 544 products across the 74 cases with no empty required disk. Every product repeats a port or omits a required interior port.

### Full fold-18 replay

The archive from commit `18b257e` had SHA-256 `cd15961e9d955e238944773323205830518c731de5faa3b552e3ab1c65f88798`. All 15 manifest entries passed. I ran `p1s7/run.py generate replay` and `p1s7/run.py verify replay` under Python 3.14.4 with assertions enabled and niceness 10. The generated inventory and decisions matched the shipped JSON byte for byte, and the independent checker reproduced every record. The two primary stages used 357.5 CPU seconds. The two independent stages used 501.6 CPU seconds.

Of 858 cases, 784 have an empty required disk. The 74 others yield 544 products of face port sets and zero consistent joins. In the 276 three-tree disks there were 258 pairwise-compatible cliques and two accepted layouts. The certificate and spot checks support the exclusion of fold 18, and the reviewed v2.0 plus parity give the bound below fold 20.
