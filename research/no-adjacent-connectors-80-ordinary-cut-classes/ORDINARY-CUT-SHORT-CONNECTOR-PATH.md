# Excluding adjacent connectors in 80 classes of ordinary two-edge cuts of 12-cycle exteriors

## Theorem

Let $G$ minimize $|V|+|E|$ among counterexamples to William Thomas Tutte’s nowhere-zero 5-flow conjecture. Let $C$ be a 12-cycle with connected bridgeless exterior $H=G-V(C)$. Consider a two-edge cut of the suppression of $H$ whose two edges are already present in $H$. Label the spokes of $C$ by their cut ends, using 0 for an end with no more spokes than the other. Canonicalize the resulting word by rotation, reversal, and exchange of the symbols when the ends both have six spokes.

For each cut-admissible order except the seven words in the following table, neither end can have an internal edge joining its two connector endpoints. A word is cut-admissible when putting the two ends on opposite sides and distributing the twelve cycle vertices arbitrarily always makes a cut of size at least six. Only cut-admissible orders can occur.

| Spoke split | Orders left unresolved, in canonical form |
| --- | --- |
| 4+8 | 010101011111, 010101101111 |
| 5+7 | 000101101111, 000110011111, 000110101111, 001010011111 |
| 6+6 | 000010101111 |

## Graph reduction

Seymour’s (2.1) makes $G$ simple and cubic. An order-minimum counterexample is cubic by Kochol’s Theorem 1, so comparison of the two minima shows that $G$ is also order-minimum. Consequently $G$ is cyclically 6-edge-connected, and its girth is at least 12 by the Bordeaux Theorem 4. A chord of $C$, two spokes with a common outside endpoint, or an edge between outside spoke endpoints creates a cycle of length at most 7, 8, or 9. Thus the suppressed vertices are the independent spoke endpoints, and each cut edge is a single ordinary edge or a two-edge suppression path. Here both are ordinary. [Paul D. Seymour, (2.1)](https://www.math.ru.nl/OpenGraphProblems/Moniek/Nowhere-Zero6-Flows.pdf#page=2) · [Martin Kochol, Theorem 1](https://doi.org/10.1016/S0095-8956(03)00080-7) · [Radek Hušek, Peter Korcsok and Robert Šámal, Theorem 4](https://bgw.labri.fr/2016/bgw2016-booklet.pdf#page=168)

Suppression preserves bridgelessness. Deleting the two cut edges leaves precisely two components, each with two cut incidences. In the suppressed graph a component with $v>0$ vertices has $(3v-2)/2$ internal edges, so $v$ is even and the component contains a cycle. Restoring suppressed vertices away from the cut gives cyclic connected ends $A,B$. The cut around either end in $G$ consists of the two connectors and its spokes, so there are at least four spokes at each end. The possible splits are $4+8$, $5+7$ and $6+6$.

If the ends are placed on opposite sides of a cut, every partition of the cycle vertices gives a cyclic cut of $G$. Its size is two plus the number of crossing cycle edges plus the number of spokes assigned to the side opposite their end. Thus every such sum is at least six. Rotation, reversal and exchange of equal-size ends preserve the cut tests and the flow criterion below.

## Relative scaling with a short path

On each end, replace its two ordinary connector incidences by a single added edge $e_A$ or $e_B$ between their endpoints. This leaves an end graph with only the spokes as terminals. Every original end bridge separates the two connector endpoints, because $H$ is bridgeless. The added edge repairs all old bridges and itself lies on a cycle through the connected end, with parallel edges allowed. This argument also applies if the short path itself uses a bridge.

Close the spokes of either modified end by a forest of cubic trees with leaves at the terminal incidences. Each forest edge has a path bypassing it through the connected end. The resulting graph is bridgeless and smaller than $G$ in $|V|+|E|$. A closure on at most eight terminals adds at most six vertices and thirteen edges, and the connector replacement adds one edge. The removed cycle alone accounts for twelve vertices and twelve edges, in addition to the twelve removed original spokes. Minimality and Tutte’s modular equivalence give a nowhere-zero flow over $\mathbb F_5$ on every closure. On each tree the outward boundary sums to zero, and each side of an internal tree edge has nonzero sum. These conditions suffice for a nowhere-zero tree flow, by determining each edge value from the sum on one side. [William Thomas Tutte, pp. 83–84](https://doi.org/10.4153/CJM-1954-010-9)

Fix realized spoke boundaries $a,b$, normalized at the first spoke of each end, and fix realizing flows on the modified ends. Orient the added edges so that their values $p,q$ would agree if the ends could be glued by replacing them with the two connectors. If $A$ contains a path $P$ between its connector endpoints, scale $A$ by $t\in\mathbb F_5^\times$. Add a circulation of value $q-tp$ along $e_A$ and the return path $P$. The added edge now carries $q$, so the two ends can be glued. The spoke boundary of $A$ remains $ta$. An edge $g$ of the path now carries $t f_g\pm(q-tp)$, with the sign determined by its orientation. Since $q\ne0$, this affine function has at most one zero in $t$. If the spokes $ta,b$ extend across $C$ at more than $|E(P)|$ scales, one of those scales yields nonzero values on every edge of $P$. The nonzero spoke, cycle and connector values together with the corrected end flows give a nowhere-zero flow on $G$. If the path is in $B$, exchange roles and replace $t$ by $t^{-1}$. Global scalar multiplication preserves extension across $C$.

For each scale, extension across $C$ means that some nonzero initial cycle-edge value stays nonzero as the incoming spokes are added around the cycle. The final value equals the initial one because each end has balanced spokes. For the adjacency theorem a pair is compatible if at least two of the four scales extend.

## Finite proof rules

For an end with $m$ spokes, use a matrix indexed by scalar-normalized, balanced nonzero spoke boundaries and partitions of the spokes, with entries one exactly when every partition block sums to zero. The end flow-count vector, counting the added edge among the internal edges, belongs to its rational column space. Inclusion–exclusion over internal zero edges gives this statement. With one fixed set of available edges, the number of flows is a constant on the boundaries balanced on every component and zero elsewhere. The component partition gives the corresponding column. The rational rank is $R_m=(4^m+10\cdot2^m+20+44(-1)^m)/120$. The project’s span theorem identifies it with the dimension of the $S_5$-invariants of the $m$-fold tensor power of the four-dimensional sum-zero representation, by additive Fourier transform. Discarding zero or duplicate rows does not alter rank. [Zhentao Li, §2.2](https://www.collectionscanada.gc.ca/obj/thesescanada/vol2/002/MR35279.PDF#page=34) · [Tomás Correia project, span theorem](https://doi.org/10.5281/zenodo.24862778)

In a counterexample both members of a compatible pair cannot be realized. At a proof node keep the two sets of zero-count rows. If the opposite neighbors of a candidate and the already zero opposite rows have combined rank $R_m$ over $\mathbb F_2$, they span the rational row space by the odd-minor criterion. The candidate must be zero, since otherwise the entire opposite count vector would be zero, contrary to minimality applied to a forest closure. A node closes if its known zeros reach full rank on either end. Alternatively, select a forest closure. At least one of its still available boundaries is realized. Branch on every such boundary and add its opposite neighbors to the zero rows in each child. When there are no available boundaries the node closes immediately.

A certificate has a header giving the split and minimum scale count. Its proof trees store conditional rank exclusions (F), full-rank leaves (R), and closure branches (C or T). Each closure specifies disjoint terminal blocks and, for T, the internal splits in each block. Root a tree at the leaf with the smallest index. The checker requires the sides of internal splits away from the root to be distinct, nested or disjoint, and the count in each block of $k$ leaves to be $\max(0,k-3)$. These complete the singleton leaves and the full set of nonroot leaves into a binary hierarchy. Indeed adding the singleton and full clusters to those splits gives a rooted tree with $k-1$ leaves and $k-2$ branching vertices, hence all branching vertices have two children. Every still-available row satisfying the specified closure must have a checked child, in boundary order.

## Exact replay

| Spoke split | Labelled orders tested | Cut-admissible | Certified | Unresolved |
| --- | ---: | ---: | ---: | ---: |
| 4+8 | 495 | 387 (23 classes) | 351 (21 classes) | 36 (2 classes) |
| 5+7 | 792 | 684 (33 classes) | 600 (29 classes) | 84 (4 classes) |
| 6+6 | 924 | 816 (31 classes) | 792 (30 classes) | 24 (1 class) |
| Total | 2,211 | 1,887 (87 classes) | 1,743 (80 classes) | 144 (7 classes) |

The search tests cyclic intervals for cut admissibility, uses forbidden prefixes for compatibility, and tests ranks in the quotient by the known zeros. The separate checker tests each vertex subset of $C$, propagates cycle-edge values from every seed, constructs partitions by restricted growth, and uses the opposite Gaussian pivot order. It checked 34,694 proof nodes and 2,112,789 conditional rank exclusions. From the campaign directory:

    mkdir -p .scratch/stage8
    TMPDIR="$PWD/.scratch/stage8" nice -n 10 g++ -std=c++20 -O3 -march=native \
      -Wall -Wextra -Wpedantic -Werror code/stage8_short_path_replay.cpp -o .scratch/stage8/replay
    set -o pipefail
    for split in 4 5 6; do
      nice -n 10 zstd -dc "data/stage8-short-path-$split.cert.zst" | nice -n 10 .scratch/stage8/replay
    done

OpenAI Codex (GPT-6) conducted the literature work, proved the reduction, adapted the search and separate checker, and wrote the exposition on 5 December 2026 UTC. The project’s preceding exterior-cut studies supplied proof rules and replay code. The verifier and search were adapted and tested in the same session. The graph argument awaits independent review and has no human verification or Lean formalization. [Verification receipt](data/stage8-verification.txt) · [Search](code/stage8_short_path_search.cpp) · [Checker](code/stage8_short_path_replay.cpp)
