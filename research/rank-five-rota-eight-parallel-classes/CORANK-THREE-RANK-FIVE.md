# Rota’s basis conjecture for rank-five matroids with at most eight parallel classes

5 December 2026 · Internal first edition · Computer-assisted, machine-reviewed only

**Theorem.** Let $M$ be a rank-five matroid with at most eight nonloop parallel classes. For any five pairwise disjoint bases $B_1,\ldots,B_5$ of $M$, their union partitions into five bases each meeting every $B_i$ once. More strongly, in the simple matroid $N$ obtained by simplifying $M$, any four bases (with occurrences labelled by row) can be arranged into five independent transversal quadruples so that the **same arrangement** extends against every fifth basis of $N$. Only the fifth row is unknown at the time of this arrangement. No field or representability is assumed.

## Reduction to finite witnesses

Project each element to its parallel class, discarding loops. Independence of an occurrence set means that its projected classes are distinct and independent in $N$. Conversely every choice of one representative from each class of a basis of $N$ is a basis of $M$. Consequently the stronger theorem lifts to actual bases with distinct row labels, even when a parallel class is used in more than one row. One can apply this reduction just to the restriction to the union of the five inputs for the offline statement. The four-row statement instead uses the fixed host $N$, including its points outside those four rows.

Fix four arranged rows of $N$. Each independent column $C_j$ has size four and closure a rank-four flat $H_j$. For a fifth basis $B$ the possible completing elements for column $j$ are $B\setminus H_j$. By Hall's theorem the columns can be completed if and only if $|B\setminus \bigcap_{j\in J} H_j|\ge |J|$ for every nonempty set of column indices $J$. For any $X\subseteq E(N)$, the maximum of $|B\cap X|$ over bases $B$ is $r_N(X)$: extend a basis of the restriction to $X$. Thus the arrangement extends against **all** fifth bases of $N$ exactly when

\[
 r_N\!\left(\bigcap_{j\in J} H_j\right)\ \le\ 5-|J|
 \qquad(\varnothing\ne J\subseteq\{1,2,3,4,5\}).
\]

This is an intersection test on flats of the actual simple host, not on subspaces of a putative representation. It optimizes over every fifth basis without enumerating fifth rows in the certificate. It makes no assertion about arbitrary matroid extensions of the host or irrevocable assignments of the first four rows.

## Exhaustive host census

For each $n\in\{5,6,7,8\}$, duality reduces the census of simple rank-five hosts to rank $d=n-5\le3$, allowing dual loops and parallel points. Generate simple rank-zero and rank-one matroids and the simple rank-two uniform matroids directly. A simple rank-three matroid is given by its lines: every pair lies in a unique line and no line is the whole set. Its bases are the triples in no line. These triples satisfy basis exchange: if no element of the other basis can replace a prescribed element in the first basis, the other basis lies on the line through the surviving pair. It suffices to store lines of size at least three; add an implicit two-point line for each uncovered pair.

Start on three points and inductively add a new point $e$. If deletion of $e$ leaves rank three, exactly the old lines that gain $e$ can be enlarged, and those selected lines must be pairwise disjoint; lines containing only one old point are then implicit. Conversely disjointness makes the resulting line system valid. If deletion lowers rank, the old set is a single rank-two uniform line. At each step quotient by all point permutations (adjacent-transposition orbits). Decorate each resulting simple dual matroid by positive class sizes modulo its automorphisms and add enough loops to reach $n$ points. Complement the resulting dual bases. Keep a complement system if every pair of points occurs together in some complement basis, exactly the simplicity test here. This gives all hosts, with no representability restriction.

The independent census starts from the free five-point matroid and extends simple rank-five hosts by one point using Crapo's modular cuts ([Dillon Mayhew and Gordon F. Royle, §3, Theorem 1](https://arxiv.org/abs/math/0702316v1)). Every larger host has a noncoloop to delete, so rank-preserving extensions suffice. The cuts contain the whole old ground set and omit all rank-zero and rank-one flats. Their up-set and modular-intersection properties are enforced by closure; an old independent four-set forms a new basis with the extra point exactly when its closure is outside the cut. The audit covers 26, 379 and 20,437 such extensions before isomorphism reduction, respectively. They all match the supplied representatives by explicit point bijections. The counts agree with Mayhew–Royle, Tables 1–2.

## Certificate and replay

| Host size | Hosts | Labelled four-row multisets, summed over hosts | Orbits checked |
|---:|---:|---:|---:|
| 5 | 1 | 1 | 1 |
| 6 | 4 | 246 | 19 |
| 7 | 22 | 70,504 | 2,217 |
| 8 | 217 | 33,284,811 | 4,582,658 |
| **Total** | **244** | **33,355,562** | **4,584,895** |

The [host table](data/stage8/hosts.tsv) lists host ID, size, basis count, then the increasing basis masks (bit $i$ denotes point $i$, starting at zero). For each host, sort rows by zero-based basis ID, permitting repetitions. Take the least such four-tuple in each automorphism orbit in **colex** order (compare the last index first, then the next-to-last, and so on). Read one record per orbit in that same order. The uncompressed stream starts with ASCII `ROTA-CORANK3-v1` and LF. Each record contains three bytes in $0,\ldots,119$: the lexicographic permutation ranks for rows 1, 2 and 3 relative to the ascending point order of each row. Row 0 stays in ascending point order. A common point relabelling and renaming or reordering entire rows or columns preserve all assertions.

The [generator](code/corank3_generate.cpp) searches assignments by column, pruning rank failures on already chosen hyperplane intersections. The [replay](code/corank3_check.cpp) verifies the basis-exchange axiom and host simplicity, obtains ranks by closing the bases downward and propagating the largest independent subset size, and constructs the point automorphism action independently. It expands every orbit in the labelled multiset graph and also computes the number of orbits by Burnside: an action cycle of length $d$ contributes $(1-z^d)^{-1}$ to the fixed-multiset generating function, and the coefficient at degree four counts fixed inputs. It checks the number of records, total orbit mass, each decoded grid and the intersection-rank criterion. No success claim depends on the search heuristic. The stream is 13,754,701 bytes raw and 2,597,487 bytes compressed. Six malformed streams were rejected, including a grid with every quadruple independent but a repeated hyperplane. [Logs and digests](data/stage8/)

```sh
# From the campaign root; use bash with pipefail if piping output.
mkdir -p scratch/stage8
sha256sum -c data/stage8/SHA256SUMS
nice -n 10 python3 -I code/corank3_hosts.py > scratch/stage8/hosts.tsv
cmp scratch/stage8/hosts.tsv data/stage8/hosts.tsv
nice -n 10 python3 -I code/corank3_census_audit.py data/stage8/hosts.tsv
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/corank3_check.cpp -o scratch/stage8/check
nice -n 10 zstd -qdc data/stage8/corank3.bin.zst > scratch/stage8/corank3.bin
nice -n 10 scratch/stage8/check data/stage8/hosts.tsv scratch/stage8/corank3.bin
nice -n 10 python3 -I code/corank3_boundaries.py
nice -n 10 python3 -I code/corank3_controls.py scratch/stage8/check data/stage8/hosts.tsv scratch/stage8/corank3.bin
```

To regenerate the witness payload, build `code/corank3_generate.cpp` with the same flags and run it as `nice -n 10 scratch/stage8/generate data/stage8/hosts.tsv scratch/stage8/regenerated.bin`. The recorded generation took 60.71 s, checker replay 3.74 s, independent census 10.13 s on an Intel Core i5-10400 with G++ 15.2.0, Python 3.14.4 and Zstandard 1.5.7.

## Scope and external priority

Rota’s conjecture was posed in 1989 and appeared in [Rosa Huang and Gian-Carlo Rota (1994)](https://doi.org/10.1016/0012-365X%2894%2990114-7); see [Jim Geelen and Peter J. Humphries, Conjecture 1.2](https://www.math.uwaterloo.ca/~jfgeelen/Publications/RBC.pdf#page=1). [Sean McGuinness, §1 and Theorem 1.2](https://arxiv.org/pdf/2107.07024v3#page=3) explicitly asks the all-rank question for $n+k$ elements at fixed $k$, using labelled occurrences of possibly repeated bases, and proves a lower bound of $n-k^3$ rather than exact packing. The present theorem answers the rank-five case for $k\le3$, not the whole question. [Markus Kirchweger, Manfred Scheucher and Stefan Szeider, §5.1 and Table 2](https://doi.org/10.4230/LIPIcs.SAT.2022.4) settle rank five with actual girth at least four; here all 25 occurrences in the disjoint-input formulation necessarily give a parallel pair. Their girth-at-least-two searches for exactly three or four disjoint transversals timed out. Geelen–Humphries's Theorem 1.1 applies to paving on the actual occurrence set. [Marcel Wild's strongly base-orderable case](https://doi.org/10.1006/aima.1994.1073) does not cover all hosts here. Neither the independent catalogue nor the matching criterion is an earlier proof of existence of the arrangements.

For an example outside both the binary and base-orderable classes, take the rank-three line system on $0,\ldots,7$ with long lines $\{0,1,3,6,7\}$, $\{0,2,4\}$, $\{1,2,5\}$ and $\{3,4,5\}$, and dualize. The rank-three restriction to $0,\ldots,5$ is the cycle matroid of $K_4$ with edges in lexicographic order. Both added points join that connected restriction by triangles. The result is connected and has a $U_{2,5}$ restriction before dualizing, so its dual is nonbinary. The rank-three bases $\{0,2,3\}$ and $\{1,4,5\}$ have no simultaneous single-element exchange bijection: both 2 and 3 can exchange only with 5. Complementing shows the same obstruction for a pair of bases of the rank-five dual. The five distinct masks $31,87,103,167,205$ are bases of this host, and any four use all eight points. The independent boundary script also verifies a grid for the first four by direct matching against all 43 fifth bases.

The [search receipt](data/stage8/literature-search.log) records the public arXiv and Crossref lookups. The exact rank-five family and the last-row result were not found in the checked external literature. The search cannot exclude unpublished priority. This is a Tier C special case. The earlier 5 December 2026 campaign work supplies the completion approach: [four paths and graphic inputs](PROGRESS.md), [regular](STAGE-4.md), [triangle-free](STAGE-5.md) and [ten-direction binary inputs](STAGE-6.md). Tomás Correia’s graphic edition ([10.5281/zenodo.24862039](https://doi.org/10.5281/zenodo.24862039), registered 12:35:52 UTC) and fully online binary edition ([10.5281/zenodo.24865975](https://doi.org/10.5281/zenodo.24865975), registered 15:08:02 UTC) are project contributions. The latter already covers the binary part of this theorem; this is a separate first edition, not a revision or consolidation of either DOI.

**AI and assurance.** OpenAI Responses API, gpt-6.2-sol high (task-designated provenance), performed the literature search, wrote the proof, producer, independent replay and census audit, and ran the computations in this session. There was no separate agent or human review, no Lean or formal verification of the checker, and no publication.
