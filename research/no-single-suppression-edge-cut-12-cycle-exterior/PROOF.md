# No Two-Edge Cut Contains Exactly One Suppression Edge in the Suppressed Connected Bridgeless Exterior of a 12-Cycle in a Smallest Counterexample to Tutte’s Nowhere-Zero 5-Flow Conjecture

**Theorem.** Let $G$ minimize $|V|+|E|$ among counterexamples to William Thomas Tutte’s nowhere-zero 5-flow conjecture. Let $C$ be a 12-cycle with connected bridgeless exterior $H=G-V(C)$, and let $K$ be obtained by suppressing the degree-two vertices of $H$. Then $K$ has no two-edge cut containing exactly one edge created by suppression.

## Source and scope

William Thomas Tutte, conjecture and source statement (1954). Tomás Correia, statement author for this result. This excludes one type of two-edge cut at the known girth-12 threshold. Cuts of two ordinary edges, girth at least 13, and the general conjecture remain open.

## Proof

### Structure of the end graphs

Seymour’s (2.1) makes $G$ simple and cubic. An order-minimum counterexample is cubic by Kochol’s theorem and hence has size $|V|+|E|=5|V|/2$. Comparing the two minima shows that $G$ is also order-minimum, so Kochol’s cyclic 6-edge-connectivity conclusion applies. The known girth bound is 12. A chord of $C$, coincident spoke endpoints outside $C$, or adjacent spoke endpoints outside $C$ would give a cycle of length at most 7, 8, or 9, respectively, using a shorter arc of $C$. Thus every suppressed edge lifts to a distinct two-edge path and each endpoint of an edge of $K$ represents an unsuppressed vertex of $H$. [Paul D. Seymour, (2.1)](https://www.math.ru.nl/OpenGraphProblems/Moniek/Nowhere-Zero6-Flows.pdf#page=2) · [Martin Kochol, Theorem 1](https://doi.org/10.1016/S0095-8956(03)00080-7) · [Radek Hušek, Peter Korcsok and Robert Šámal, Theorem 4](https://bgw.labri.fr/2016/bgw2016-booklet.pdf#page=168)

Deleting the two cut edges of $K$ leaves two connected components, because each component must have at least two cut incidences by bridgelessness. Each component has exactly two. The degree sum gives $(3v-2)/2$ internal edges for a component on $v$ vertices. It also makes $v$ even, so $v\ge2$ and the component has at least $v$ edges and contains a cycle. On restoring the suppressed vertices away from the cut we obtain two connected cyclic end graphs $A,B$. The cut between one end and the rest of $G$ consists of its spokes and two connector edges. Its complement contains $C$. Each end therefore has at least four spokes, and there are eleven spokes on the ends after setting aside the spoke at the middle vertex $u$. Up to exchanging the ends the counts are $4+7$ and $5+6$.

**Both ends are bridgeless.** If an end has an internal bridge, the two components of its deletion must each carry one connector incidence. Otherwise that bridge also disconnects $H$. Consider either resulting component $S$. It has $k$ spokes and two further edges leaving it, the bridge and one connector. If $S$ is a tree, cubicity gives $3|S|=2(|S|-1)+k+2$, hence $|S|=k$. Since the $k$ spokes have distinct endpoints in $S$, the unsuppressed endpoint of the connector is an additional vertex. This is impossible. Each component $S$ thus contains a cycle and has cyclic complement containing $C$. Its cut has at least six edges, so $k\ge4$. The end would need at least eight spokes, exceeding the maximum seven.

Label the positions of $C$ by $0,1,2$ according to whether the spoke ends in $A,B,u$. Any partition placing the two ends on opposite sides has at least six crossing edges. Given a partition of the cycle vertices, put $u$ on the side of its cycle neighbor. The two connections contribute exactly two crossing edges, leaving the cycle edges and the mismatched end spokes to contribute at least four. The finite check tests this necessary condition. Rotations and reversals preserve the graph reduction. Each end’s spoke coordinates are indexed by their order around the resulting cycle.

### Flow constraints

Use $\mathbb F_5$ and orient end boundary values outward. Normalize the values on the ordinary shared edge to $+1$ at $A$ and $-1$ at $B$. Any end flow with a nonzero value there can be scaled to this gauge. Write the end values toward $u$ as $r$ and $s$. In a joint flow the arriving cycle values are the end spoke values and $r+s$ at the designated position. Their total is zero. A pair of boundaries is compatible if $r+s\ne0$ and some nonzero initial cycle-edge value stays nonzero as the incoming spokes are added around the oriented cycle. Two realized compatible boundaries would assemble a nowhere-zero flow on $G$. [William Thomas Tutte, pp. 83–84](https://doi.org/10.4153/CJM-1954-010-9)

A boundary is realized on an end if nonzero values on its internal edges obey conservation with that boundary. The **forest-closure constraints** say that for each forest of cubic trees whose leaves are the terminal incidences of one end, at least one realized boundary has zero sum on each tree’s leaves and nonzero sum on either side of every internal edge of every tree. A two-leaf tree is a single edge. Pair-and-triple closures are forests with only two- and three-leaf trees.

To prove the constraint, attach each leaf of the closure forest to its terminal’s vertex in the end. Every new edge separates two groups of leaves within its tree. A path in the connected end between one attachment on each side bypasses the edge, so the closure is bridgeless. This also covers coincident attachment vertices and loops or parallel edges. A tree with $k\ge 2$ leaves adds $k-2$ vertices and $2k-3$ edges. In total the closure adds at most seven vertices and fifteen edges to an end, whereas it deletes at least the twelve vertices of $C$, the twelve cycle edges and the twelve spokes. The normalized restriction of a modular flow on the resulting smaller graph gives the constraint. Summing conservation over a tree or a side of one of its edges gives the stated sum tests. Conversely those tests suffice to put nonzero values on all tree edges by determining each edge value from the leaf values on its side. In particular every end has at least one realized boundary.

The **rank constraints** concern the count of flows realizing each boundary. For $m$ terminals, rows of the incidence matrix are nonzero balanced boundary values with the ordinary-edge coordinate fixed to its normalized nonzero value. Columns range over partitions of the terminals and test that each block sums to zero. The end’s count vector lies in the rational column space. By inclusion–exclusion on zero internal edge values, allowing only a given set of edges yields a constant number of solutions on boundaries summing to zero on each component, and zero otherwise. The partition into the terminal sets of the components supplies the corresponding incidence column. Terminal-free components impose no boundary condition. The rational rank bound is
$$
 R_m=(4^m+10\cdot 2^m+20+44(-1)^m)/120.
$$
It follows from projecting the equality-pattern indicators for $S_5$ on $(\mathbb C^5)^{\otimes m}$ to the tensor power of its four-dimensional sum-zero representation. In additive Fourier coordinates the projected indicators are the partition-incidence columns up to nonzero scaling. Averaging the character gives the formula. Restricting to balanced rows and normalizing the ordinary-edge coordinate removes zero or duplicate rows. For $m=6,7,8,9$ the bounds are $40,147,568,2227$. A set of rows of rank $R_m$ over $\mathbb F_2$ spans the rational row space because it has a minor of odd determinant. [Zhentao Li, §2.2](https://uwspace.uwaterloo.ca/bitstreams/4737c361-063f-416a-862d-b6551f288a3d/download#page=33) · [Tomás Correia project, span theorem](https://doi.org/10.5281/zenodo.24862778)

### Finite proof rules

A proof node tracks zero-count rows on both ends. If a candidate is realized, all of its compatible rows on the other end are zero. When their union with the known zeros on that end reaches rank $R_m$ over $\mathbb F_2$, the other end’s count vector is zero, contradicting a closure flow. The candidate itself can thus be marked zero. A node closes if its known zeros reach full rank on either end.

A node may also use any of the forest closures. At least one of the boundary rows consistent with that closure and still available must be realized. Branch on every such row, adding its compatible neighbors on the other end to the known zeros of each branch. The node closes when every branch closes. If there are no available rows for the chosen closure, it closes immediately.

### Enumeration and certificates

| End spokes | Labelled orders tested | Cut-admissible orders | Symmetry classes |
| --- | ---: | ---: | ---: |
| 4 and 7 | 3,960 | 2,904 | 125 |
| 5 and 6 | 5,544 | 4,488 | 191 |
| Total | 9,504 | 7,392 | 316 |

Pair-and-triple closures and rank steps close all 191 classes of the 5+6 split and 122 of 125 classes of the 4+7 split. Each of the remaining three words (`001100111112`, `001102011111`, `001111100112`) is closed using the same rules with an additional forest shape on the six-terminal end. Its two components are a pair and a four-leaf tree with two internal vertices. The internal edge of that tree requires a chosen two-terminal subsum to be nonzero. No other tree shape is used. Pair-and-triple closure constraints alone admit abstract pairs of disjoint-from-compatibility supports in all 316 classes, so they give no cut exclusions on their own. Those supports were drawn from the boundary lists and do not assert graph realizability. [Closure-only screen](https://github.com/Toolbloxindex/solved-problems/blob/main/research/no-single-suppression-edge-cut-12-cycle-exterior/code/stage7_one_cut.cpp)

**Corollary.** Combined with the project’s connectedness, bridgelessness and two-suppression-edge theorems, this implies that every two-edge cut of the suppressed exterior of any 12-cycle in a smallest counterexample consists of edges already present in the exterior. These three cited theorems and their DOIs are listed below.

The project editions cited here were publicly verified on 5 December 2026. [Span edition (13:21:45 UTC)](https://doi.org/10.5281/zenodo.24862778) · [Positivity edition (14:13:30 UTC)](https://doi.org/10.5281/zenodo.24864519) · [Connectedness edition (15:19:21 UTC)](https://doi.org/10.5281/zenodo.24866165) · [Bridgelessness edition (15:41:12 UTC)](https://doi.org/10.5281/zenodo.24866692) · [Two-suppression-edge edition (16:13:27 UTC)](https://doi.org/10.5281/zenodo.24867306).

The full C++20 certificate replay checked 7,392 cut-admissible labelled orders in 316 symmetry classes. The independent review enumerated all orders and separately checked five case trees, including every quartet closure, and three rejection controls. The checkers and replay outputs are in the [source archive](https://github.com/Toolbloxindex/solved-problems/tree/main/research/no-single-suppression-edge-cut-12-cycle-exterior).

## Credits and license

OpenAI Codex (GPT-6) developed the proof, code and exposition on 5 December 2026 UTC. A separate OpenAI Codex (GPT-6) session reviewed the proof and wrote an independent spot checker. Codex prepared and verified this edition. Tomás Correia takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
