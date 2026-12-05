# Fully online Rota for known rank-five ternary matroids with at most nine points

Internal first edition · Tomás Correia project · 5 December 2026 UTC

## Statement

Let $M$ be a known rank-five matroid representable over $\mathbf F_3$ with at most nine nonloop parallel classes. For five incoming bases of $M$, there is a deterministic strategy that places each row irrevocably into five labelled columns on arrival and finishes with a basis in every column. Each arrival may depend on all previous placements. The strategy knows the simplification in advance and can identify the class of each revealed element. Repeated occurrences are distinguished.

In particular, the union of any five pairwise disjoint bases whose restriction has such a simplification decomposes into five transversal bases. The host of the offline corollary can be the restriction to that union. The full rank-five ternary game on $\mathrm{PG}(4,3)$, the nine-point game for arbitrary fields, and the general offline conjecture remain open to further investigation. The source information model is Guus P. Bollen, *On an online version of Rota's Basis Conjecture*, TU Eindhoven (2014), Chapter 4 §4, p. 28. [Fixed-host definition](https://pure.tue.nl/ws/portalfiles/portal/47000103/784914-1.pdf#page=35) · [Offline conjecture](https://www.math.uwaterloo.ca/~jfgeelen/Publications/RBC.pdf#page=1)

## Reduction to the finite host census

A basis uses distinct nonloop classes, and a set of representatives of independent classes is independent. Work first with a known simple rank-five matroid. Its representation is a spanning set of projective points in $\mathrm{PG}(4,3)$, which has $(3^5-1)/2=121$ points. A set of fewer than nine points can be enlarged to nine in this geometry, retaining rank five. A winning policy for that enlargement applies to the restriction. The enlarged host can be fixed in advance from the known simplification, and any basis in the restriction is also an input basis in the enlarged host.

After choosing five basis points and taking their representatives to the five coordinate vectors, there are $\binom{116}{4}=7{,}160{,}245$ normalized presentations. The remaining four points are an unordered set. For one nine-point host, enumerate all its five-point bases, take the members of each in increasing point-label order to the coordinate vectors, and act on the four remaining vectors by all monomial maps up to scalar. There are $5!\cdot 2^4=1{,}920$ such maps. Every transformation between two normalized presentations sends five points of the first host to the coordinate points. After the corresponding ordered-basis normalization, the rest of the transformation preserves the coordinate points as a set, and hence is monomial. Every enumerated operation also preserves the projective class. Thus the orbit calculation is exact. Coverage only requires projective equivalence since projectively equivalent hosts have identical basis games after a point relabelling.

The census producer inverts each candidate basis by explicitly computing its 243 linear combinations. The census checker independently row-reduces, uses a different projective normalization and indexes the normalized presentations differently. It verifies the complete basis list of each representative, disjoint coverage, orbit sizes and the total size of the universe. Both programs give 277 hosts. Harald Fripertinger's projective ternary-code table independently reports 277 at $(n,k)=(9,5)$ and 227 indecomposable classes. A projective ternary linear code of length nine and dimension five has a rank-five generator matrix with nine pairwise nonproportional nonzero columns. Row changes alter the generator basis and monomial coordinate equivalence permutes and rescales columns. This identifies the objects counted in that table. [Census format and orbit sizes](data/stage10/census.tsv) · [Independent replay](data/stage10/census-check.log) · [Fripertinger, projective ternary code table](https://www.mathe2.uni-bayreuth.de/frib/codes/tables_17.html)

## Game and strategy verification

The state after $k$ rows is the multiset of the five flats spanned by the independent $k$-sets in the columns. Represent it by five nondecreasing masks. For a current column with flat $F$, an incoming point $e$ is legal exactly when $e\notin F$, and the next flat is $\operatorname{cl}(F\cup\{e\})$. Thus the state determines all legal successor multisets. To apply a stored move to the real columns, sort their flats using the permanent column label to break ties, assign the basis points in this temporary order, and leave all earlier placements fixed. Equal flats have identical transitions, so the tie rule gives the certified multiset.

For each required state through depth three, a winning policy gives a permutation for *every* incoming basis, with a legal move into another verified state. At depth four, for each incoming basis $B$, the checker independently computes allowable column–point pairs by testing which points of $B$ belong to the complements of the five flats. For a fixed column the checker indexes the allowed permutations by a 120-bit set. It intersects the five sets and checks that a permutation remains. This proves completion against every last row for that state. Backward induction proves every root accepted as winning, even under adaptive arrivals, and yields permanent placements in the labelled columns.

The producer uses the rank form of the last-round condition. For any nonempty index set $J$, the union of allowable neighborhoods misses exactly $B\cap\bigcap_{j\in J}F_j$. Hall's condition is $|B\cap\bigcap_{j\in J}F_j|\le5-|J|$. The maximum over bases $B$ equals $r(\bigcap_{j\in J}F_j)$, because a basis of the intersection extends to a basis of the fixed host. [Philip Hall, Theorem 1](https://deltadbu.github.io/UCAS_algorithm_course/Lectures/Hall1935.pdf#page=2) · [Game producer](code/ternary9_generate.cpp) · [Policy checker](code/ternary9_check.cpp)

## An input outside earlier classes

The nine projective points of host 11 are given by the ternary digit vectors of $1,3,9,27,81,4,7,10,120$ with the least significant digit first. The first five are the coordinate vectors. Points are labelled $0,\ldots,8$ in this order. The host has 58 bases and a triangle on $\{0,1,5\}$. Contracting $\{2,3,4\}$ and keeping $\{0,1,5,6\}$ gives all four points on a rank-two ternary line, so the host is nonbinary. Its rank function satisfies $r(S)+r(E\setminus S)>5$ for each nonempty proper subset $S$, so the host is connected.

For bases $02346$ and $13478$, a base-ordering bijection fixes their intersection and must match $2$ and $6$ among $1,7,8$. The only allowable simultaneous symmetric exchange for either $2$ or $6$ is with $8$. This witnesses failure of base orderability and hence of strong base orderability. [Scope check](code/ternary9_scope.py) · [Witness log](data/stage10/scope.log)

## Certificate format and replay

Each census line gives the zero-based host ID, size nine, number of bases, the increasing five-point basis masks, nine ternary vector codes, and the number of normalized presentations covered by that host. A policy file starts with `ROTA-TERNARY9-POLICY-v1` and the decimal census ID on the next line, each with a newline. A record begins with a depth byte and six little-endian bytes encoding the five nine-bit masks. The first mask uses the highest nine of the 45 state bits. The top three bits of the 48-bit field are zero. A tag byte of 255 marks a winning position. It is followed by one byte per basis in census order, each the lexicographic zero-based rank of a permutation of the basis's increasing point-label list. For diagnostic losing cases the tag is the index of the incoming adversarial basis. A losing record contains no response bytes. At depth four the checker computes the result and the file has no records at that depth. Each file has an exact record boundary at EOF. The checker rejects unreachable records and any required record absent from the certificate.

From the campaign directory:

```sh
sha256sum -c data/stage10/SHA256SUMS
mkdir -p scratch/stage10
nice -n 10 g++ -std=c++20 -O3 code/ternary9_census_check.cpp -o scratch/stage10/census_check
nice -n 10 g++ -std=c++20 -O3 code/ternary9_check.cpp -o scratch/stage10/check
nice -n 10 scratch/stage10/census_check data/stage10/census.tsv
set -o pipefail
nice -n 10 zstd -qdc data/stage10/policies/011.zst |
  nice -n 10 scratch/stage10/check data/stage10/census.tsv 11
nice -n 10 python3 -I -B code/ternary9_replay.py
```

All policy streams and replay counts are recorded in `data/stage10/`. The producer and policy verifier adapt the Stage 9 algorithms to nine-point hosts and a binary certificate format. The new projective census is self-contained. [Stage 9 method](KNOWN-HOST-ONLINE-RANK-FIVE.md) · [Stage 9 edition](https://doi.org/10.5281/zenodo.24867623)

## Claim status and provenance

The claim is a special case of the fixed-host online problem. See the [stage report](STAGE-10.md) for the literature check, dates, and verification totals. OpenAI Codex (GPT-6) conducted the literature review, proof development, coding, and computation. The mathematical reduction and exact replay are machine-reviewed only. Human expert review, Lean formalization, and formal verification of the checkers are outstanding.
