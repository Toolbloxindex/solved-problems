# Fully online Rota for known rank-five matroids with at most eight parallel classes

## Theorem

Let $M$ be a rank-five matroid with at most eight nonloop parallel classes, known in advance. Five bases of $M$ arrive in sequence. Each time a basis arrives, its five occurrences can be placed bijectively and irrevocably into five labelled columns so that, after the fifth row, all five columns are bases. One deterministic strategy works for every sequence, including sequences chosen adaptively in response to earlier placements. Elements recurring in different rows have distinct occurrence labels. The strategy needs the simplification of $M$ and the parallel class of each revealed element.

This is the rank-five eight-point case of Guus P. Bollen’s known-matroid online model. The same author's thesis distinguishes the model in which only independence relations on elements revealed so far are given. The statement here requires advance knowledge of the host and places no representability assumption on it. [Bollen, thesis Chapter 4 §4, p. 28](https://pure.tue.nl/ws/portalfiles/portal/47000103/784914-1.pdf#page=35)

## Proof

Project each incoming basis to the simplification of $M$. A basis contains no loop and at most one element of each parallel class. An independent set of distinct points of the simplification lifts to an independent set under any choice of one element from each class. Thus a strategy on the points gives a strategy for the occurrences.

For a fixed simple host on $n$ points, let $F_i$ be the closure of column $i$ after $k$ rows. At a legal position each $F_i$ has rank $k$. Adding a point $e$ is legal exactly when $e\notin F_i$, and the new closure is $\operatorname{cl}(F_i\cup\{e\})$. The entire future game therefore depends only on the multiset of five closures. To use a policy with an actual labelled grid, sort the columns by their present closure masks, breaking ties by the permanent column label. Map the next placement back to those labels. This indexing leaves every earlier placement fixed. The same recursion applies to any history with that multiset of closures.

At depth four, for each incoming basis $B$, match its five points to the five columns, with an edge where the point is outside the column’s closure. The terminal test passes exactly when every basis has a perfect matching. The producer uses the following equivalent rank test, which also detects immediate losing positions at shallower depths. For a nonempty set $J$ of columns let $X_J=\bigcap_{i\in J}F_i$. The union of the neighborhoods of $J$ has size $5-|B\cap X_J|$. Every basis has at most $r(X_J)$ points in $X_J$, and some basis achieves that number by extending a maximal independent subset of $X_J$. By Hall’s theorem, a legal move exists for every incoming basis exactly when $r(X_J)\le 5-|J|$ for every nonempty $J$. The replay tests the last step by direct matching.

Earlier in the game a winning node supplies one legal response for each basis in the host. Each response reaches a winning node at the next depth. A losing node can be certified with one basis for which every legal response leads to a losing node. Depth increases along every edge, so these conditions and the terminal tests prove the labels by backward induction. The empty root is winning in the checked certificate for each host. Exhaustiveness here comes from checking all possible incoming bases at every reachable winning node. The argument does not require enumerating other player choices at a winning node.

The supplied host table covers all simple rank-five matroids on five to eight points up to isomorphism, with $1,4,22,217$ hosts by size. The earlier Stage 8 census enumerates duals of rank at most three via point line systems, loops and parallel classes. Its separate modular-cut extension audit starts from the single five-point host and deletes a noncoloop in the reverse direction, so the extension process preserves rank. At each step every simple extension appears via a modular cut, and explicit point bijections match the extensions to the host table. Both census programs were rerun for this result. The counts also agree with Mayhew and Royle. Transfer a strategy along the host isomorphism and apply the simplification step above. [Census and proof of coverage](CORANK-THREE-RANK-FIVE.md) · [Extension audit](data/stage9/census-audit.log) · [Mayhew and Royle, §3 and Table 2](https://arxiv.org/pdf/math/0702316v1)

For example, host 85 is the rank-five dual of the Möbius–Kantor (MacLane) matroid. Its 48 basis masks are complements of the rank-three bases. With the source’s eight points indexed from zero, the bijection into the census host is $(0,1,5,4,3,2,6,7)$. The rank-three matroid has eight simple points, more than the seven available in rank three over $\mathbf F_2$, and is not representable over $\mathbf R$. Duality preserves representability over a field. This gives a concrete host beyond the campaign’s binary online theorem. A separate coordinate audit found 216 nonbinary hosts and 28 binary hosts in the certificate. It reconstructed the unique candidate binary representation from exchanges with a fixed basis and compared its entire basis list with the host. [Nonbasis list and real-representability discussion, §4.4](https://arxiv.org/pdf/2611.32956#page=22) · [Daniel Corey and Dante Luber](https://doi.org/10.5802/alco.302) · [Scope audit](data/stage9/scope.log)

## Certificate and verification

The [strategy certificate](data/stage9/strategy.txt.zst) decompresses to ASCII text. The first line is `ROTA-ONLINE-SMALL5-v1`. There is one section per host, in [host-table](data/stage8/hosts.tsv) order, starting with `HOST id` and ending with `END`. Each interior line has four space-separated fields.

| Field | Encoding |
|---|---|
| Depth | Number of rows already placed, from 0 to 3 |
| Closures | Five nondecreasing masks, each two hex digits, with repetitions allowed and no separators. Bit $i$ represents host point $i$. |
| Label | `W` for winning or `L` for losing |
| Data | For `W`, a concatenated two-digit hex permutation rank per possible basis, in increasing basis-mask order. For `L`, a decimal zero-based basis index. |

A permutation is ranked from zero in lexicographic order on permutations of $(0,1,2,3,4)$. It maps each listed column to an index in the increasing point order of the incoming basis. The terminal states at depth four are checked directly and have no supplied records. The verifier checks the basis axioms and simplicity, reconstructs ranks from the downward closure of the bases, checks that each record is a sorted tuple of actual flats of the correct rank, and verifies all edges required by the labels from each empty root. For final-round matching, it represents a set of candidate permutations by 120 bits and intersects the five sets allowed by the individual columns. It rejects duplicate, missing, and unreachable records. The generator instead computes rank by maximizing intersection size over bases and uses Hall ranks at depth four. [Generator](code/online_small5_generate.cpp) · [Independent replay implementation](code/online_small5_check.cpp) · [Completed replay](data/stage9/replay.tsv)

```sh
# Run from the campaign directory. Each command must succeed.
mkdir -p scratch/stage9
sha256sum -c data/stage9/SHA256SUMS
nice -n 10 python3 -I code/corank3_census_audit.py data/stage8/hosts.tsv
nice -n 10 python3 -I code/online_small5_scope.py data/stage8/hosts.tsv
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic code/online_small5_check.cpp -o scratch/stage9/check
nice -n 10 zstd -qdc data/stage9/strategy.txt.zst > scratch/stage9/replayed.txt
nice -n 10 scratch/stage9/check data/stage8/hosts.tsv scratch/stage9/replayed.txt
nice -n 10 python3 -I code/online_small5_controls.py scratch/stage9/check data/stage8/hosts.tsv scratch/stage9/replayed.txt scratch/stage9
```

Compile the generator with the same C++ flags and pass `data/stage8/hosts.tsv` and an output path to regenerate the strategy. Each host is computed independently. In the recorded run four contiguous host shards were generated at niceness 10 and concatenated with a single magic line. The four shards took 110.32 seconds at most. The matching replay took 64.41 seconds, and a recursive matching replay reported identical counts in 253.17 seconds including decompression and comparison with the original text. The CPU was an Intel Core i5-10400 with G++ 15.2.0 and Zstandard 1.5.7. Build with `-DROTA_RECURSIVE_MATCH` to select the recursive routine. Seven altered certificates were rejected, including a rank-valid fourth move for which the direct matching check finds a bad fifth basis. [Generator counts](data/stage9/generation.tsv) · [Mutation tests](data/stage9/controls.log) · [Digests](data/stage9/SHA256SUMS)

## Scope, priority and assurance

Bollen and Jan Draisma’s Theorems 2.2–2.3 address the vector-space game through a Latin-square parity condition and odd-order roots of unity. Neither supplies the fixed-host theorem here. Sean McGuinness’s small-host question concerns exact offline packing, and Markus Kirchweger, Manfred Scheucher and Stefan Szeider’s rank-five theorem with actual girth at least four also concerns offline packing. The public search found no earlier proof of the exact fixed-host online result. [Bollen and Draisma, Theorems 2.2–2.3 and §5](https://arxiv.org/pdf/1312.5953v3) · [McGuinness, §1](https://arxiv.org/pdf/2107.07024v3#page=3) · [Kirchweger, Scheucher and Szeider, §5.1 and Table 2](https://doi.org/10.4230/LIPIcs.SAT.2022.4) · [Search record](data/stage9/literature.md)

The result builds on Tomás Correia’s project contributions of 5 December 2026. The online graphic edition (registered 12:35:52 UTC) supplied the finite-game approach. The online binary edition (15:08:02 UTC) already proves the binary part for arbitrary support and in a stronger revealed-restriction model. The eight-parallel-class edition (published 15:52:52 UTC) supplied the census and proves universal fifth-row completion with joint placement of the first four rows. This standalone edition establishes the sequential result for the full eight-point family. [Graphic edition](https://doi.org/10.5281/zenodo.24862039) · [Binary edition](https://doi.org/10.5281/zenodo.24865975) · [Eight-class joint-placement edition](https://doi.org/10.5281/zenodo.24866984)

OpenAI Codex (GPT-6) performed the source checks, proof reduction, coding, replay and writing in this session. The computation is exact, with a separately implemented checker run in the same session. Human verification, an independent review session and Lean formalization remain outstanding. This is a local manuscript.
