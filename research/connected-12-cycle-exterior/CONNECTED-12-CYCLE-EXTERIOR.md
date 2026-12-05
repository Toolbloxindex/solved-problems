# The exterior of a 12-cycle in a smallest 5-flow counterexample

**Theorem (computer-assisted).** If $G$ is a smallest counterexample to William Thomas Tutte’s nowhere-zero 5-flow conjecture, then $G-V(C)$ is connected for every cycle $C$ of length 12 in $G$.

The proof uses the known structural bounds and an exact finite check for two six-terminal networks. It leaves the general girth bound at 12. The two exterior components in the excluded configuration can be arbitrarily large.

## Reduction to two six-terminal components

A smallest counterexample is cubic and cyclically 6-edge-connected by Martin Kochol (2004), and has girth at least 12 by Peter Korcsok (2015, Theorem 2.10) and Radek Hušek, Peter Korcsok and Robert Šámal (2016, Theorem 4). Work in $\mathbb F_5$, using Tutte’s equivalence of existence of nowhere-zero modular and integer 5-flows. [Kochol](https://doi.org/10.1016/S0095-8956(03)00080-7) · [Korcsok](https://dspace.cuni.cz/handle/20.500.11956/62557?locale-attribute=en) · [Hušek–Korcsok–Šámal](https://bgw.labri.fr/2016/bgw2016-booklet.pdf#page=168) · [Lukáš Gáborik (2026), Theorems 3.4 and 3.12–3.14](https://www.dcs.fmph.uniba.sk/diplomovky/registracia/getfile.php/New_approaches_to_nowhere_zero_flow_problems.pdf?fid=996&id=546&type=application%2Fpdf#page=24)

Girth rules out a chord of $C$ and two spokes with the same exterior endpoint. Either would form a shorter cycle by using a shorter arc of $C$, of length at most six. Thus every vertex in the exterior has degree at least two within the exterior, and every exterior component contains a cycle. The cut between such a component and the rest of $G$ has size at least six, since the rest contains $C$. With twelve spokes in total, a disconnected exterior must consist of two components $A,B$ with six spokes each.

Each component is bridgeless. If a bridge divided one of them into parts, each part would have minimum degree two apart from its bridge endpoint, which has degree at least one within that part. Each part therefore contains a cycle, by the degree sum for a tree. The original cut separating either part has size one plus the number of its spokes, so both parts would need at least five spokes. There are only six.

Read the labels $A,B$ around $C$. For any proper nonempty cyclic interval $I$ of cycle vertices, put $A\cup I$ on one side of a cut and the remaining vertices on the other. The cut has size $2+6-|I\cap A_C|+|I\cap B_C|$, where $A_C,B_C$ are the cycle vertices bearing spokes to $A,B$. Since each side contains a cycle, $|I\cap A_C|-|I\cap B_C|\le2$. Swapping the components yields the opposite bound. Thus the partial sums of the cyclic word with increments $+1$ for $A$ and $-1$ for $B$ have range at most two. Conversely, this range bound ensures that every cut assigning all of $A$ and all of $B$ to opposite sides has size at least six. A nontrivial subset of cycle vertices splits into $k$ disjoint cyclic intervals and pays $2k$ cycle edges, which offsets its excess of at most $2k$. Assigning every or no cycle vertex to $A$ costs six spokes.

## Matching obligations and independent scaling

For each of the 15 perfect matchings of the six spokes of $A$, add three edges to $A$ joining the exterior endpoints of the paired spokes. The graph is smaller and bridgeless, since $A$ is connected and bridgeless. Minimality supplies a nowhere-zero flow. Cutting the added edges back into terminal edges gives a flow of the $A$ network with pairwise opposite boundary values at the matched terminals. The same holds for $B$. Each boundary has total zero by conservation. Orient all spokes from the exterior toward the cycle. Scale each boundary to put 1 in the first position of its own terminal order. Such scaling can be applied independently to the entire flow of either exterior component.

For a fixed label word $w$, let $U,V$ be the two sets of realizable normalized boundaries. These are subsets of the 205 balanced nonzero six-tuples with first entry 1. Each set meets every matching obligation, meaning the 16 normalized tuples whose entries cancel within each pair of that matching. Two normalized boundaries $a,b$ are compatible if, for some $t\in\{1,2,3,4\}$, interleaving $a$ and $tb$ according to $w$ extends across the cycle. To see the test, orient the cycle in its traversal direction. Starting at edge value $x$, the succeeding edge values are $x$ plus the successive sums of the interleaved boundary entries. A suitable $x$ exists exactly when these sums omit a residue. The final sum is zero, so it accounts for the starting edge. If any $a\in U,b\in V$ are compatible, use the corresponding exterior flows and the cycle values to give a nowhere-zero flow on $G$.

## Exact finite step

For every balanced label word of partial-sum range at most two, any two subsets $U,V$ meeting all 15 matching obligations contain a compatible pair. There are 126 such labelled words and eight orbits under rotations, reversal and exchange of the component names. All these operations preserve the matching obligations and existence of a compatible pair, allowing an inverse scaling when exchanging the components.

The certificate refutes the existence of $U,V$ with no compatible pair. A node names one of the two sides and one matching obligation on that side. The branches cover every boundary satisfying the matching and incompatible with all previously chosen boundaries on the other side. Some branch would have to contain a member of the hypothetical set on the named side. A leaf has no such choices, which rules out all preceding choices on that branch. At the root there are no preceding choices. Replay enumerates each branch and checks all leaves. It also checks coverage of the label words by enumerating the cuts directly, and tests compatibility by trying all four rescalings and actual starting edge values. The finite step and the reduction yield the theorem.

Each case stores a preorder list. A node is an integer $15s+m$, where $s=0,1$ names the side and $m=0,\ldots,14$ is the lexicographic matching index. Children follow in lexicographic boundary order. The total is 3,391 nodes across the eight cases. Reproduce from the campaign directory with Python 3.14.4 and the standard library.

```bash
nice -n 10 python3 -I -B code/stage4_verify_exterior.py data/stage4-exterior-certificate.json
```

[Certificate](data/stage4-exterior-certificate.json) · [Generator](code/stage4_exterior_probe.py) · [Exact check and hashes](data/stage4-exterior-verification.txt)

OpenAI Codex (GPT-6) developed the proof, both programs and the exposition on 5 December 2026 UTC. The checker uses independently written finite-case enumeration and was run in the same session as the generator. The graph reduction is a written proof awaiting independent review. There is no Lean formalization or human verification. The Tomás Correia project’s span and positivity papers, public on 5 December 2026, supply the preceding investigation of single-cycle tests. This theorem is a standalone follow-up. [Span paper](https://doi.org/10.5281/zenodo.24862778) · [Positivity paper](https://doi.org/10.5281/zenodo.24864519)
