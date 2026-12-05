# The Vol–Det inequality for hyperbolic knots with a reduced prime alternating diagram of 20 crossings and nine twist regions

**Theorem.** Let $K$ be a hyperbolic knot in $S^3$ admitting a reduced, prime alternating diagram with exactly 20 crossings and nine diagrammatic twist regions (maximal bigon chains and isolated crossings). Then
$$\operatorname{vol}(S^3\setminus K)<2\pi\log\det(K).$$

## Source and scope

Abhijit Champanerkar, Ilya Kofman and Jessica S. Purcell proposed the inequality for alternating hyperbolic links in Conjecture 1.10 of [arXiv:1411.7915v4](https://arxiv.org/abs/1411.7915v4). This special case concerns the twist regions of a particular diagram. Twist-reducedness is unnecessary. The general nine-twist family and the full alternating-link conjecture remain open.

Tyler B. Hughes's [30 November 2026 edition](https://mathdiscoveries.org/results/knot-volume-determinant) supplies the preceding weighted-map approach for seven and eight twist regions and leaves the nine-region computation unclaimed. Werner Alois Stanggassinger's [16 November 2026 revision](https://doi.org/10.5281/zenodo.24281393) checks knots through 19 crossings. Andrei Egorov and Andrei Vesnin's [Theorem 1](https://arxiv.org/abs/2411.11711v2) gives a sufficient cutoff of 37,061 crossings at nine twist regions under twist-reducedness.

## Proof

### Reduction to an explicit finite predicate

Take a checkerboard Tait map $G$ of the given diagram; its edges are the crossings. A connected prime reduced alternating diagram has a loopless nonseparable Tait map (including bonds as nonseparable). A loop or bridge corresponds to a nugatory crossing. A cut vertex gives a separating circle through its checkerboard region meeting the projection twice, with crossings on both sides. The same applies to the dual. A bigon appears as a degree-two vertex in one Tait map and a length-two face in the other. If a crossing belongs to bigons of both colors, its Tait edge is in a parallel pair and has an endpoint of degree two. Nonseparability forces the entire graph to be just that two-edge bond, out of scope. Thus each multi-crossing twist is, in $G$, either a parallel bundle with successive empty bigon faces, or a series path with degree-two interior vertices. Such a path cannot close up unless it exhausts a cycle graph, and the all-cycle or all-bond diagrams are single-twist diagrams.

Replace each bundle by one embedded edge, and suppress the interior vertices of each series path, keeping its end corners. These operations preserve connectedness upon deletion of any surviving vertex: deleting redundant parallel edges changes no connectivity, and replacing a path by a single edge preserves connectivity between remaining vertices (also when an endpoint is deleted). So the reduction map $H$ is a loopless nonseparable plane multigraph with nine edges. The original $G$ is recovered by expanding edge $e$ to a bundle or path of $a_e$ edges, with $a_e\ge 1$ and $\sum_e a_e=20$. A size-one edge has no type. Reflecting the map does not affect the determinant or volume bound; taking the plane dual interchanges bundle and path. Any chosen representative of the resulting map class can therefore be used, with the weights and types transported. We do not need to establish that all generated configurations are diagrams in the theorem.

The replay's only diagram-shape rejection is local. Two edges that form the boundary of a bigonal face in $H$ cannot both be bundles or singletons: the face would remain a bigon between the outer crossings of the two regions after expansion, joining them into one twist. Dually, edges meeting at a degree-two vertex cannot both be paths or singletons. For a two-edge face its two edges necessarily have identical endpoint pair; for a two-edge vertex they have the same unordered pair of incident faces. The code includes those redundant pair tests. No flype-equivalence recognition and no global constraint on parallel or series classes is used in the asserted theorem.

### Determinant and geometric comparison

The alternating determinant is the spanning-tree count of $G$ (Stoimenow, Lemma 3.14). For a spanning tree $T$ of $H$, each bundle in $T$ contributes one choice among $a_e$ edges, and each path outside $T$ contributes one of $a_e$ choices for the omitted edge. The other expansions are forced. Thus if $P$ is the set of path edges, the exact determinant is

$$d=\sum_{T\in\mathcal{T}(H)}\prod_{e\in T\mathbin{\triangle} P} a_e.$$

A knot determinant is odd ($\Delta_K(-1)\equiv\Delta_K(1)\equiv 1\pmod{2}$), so even cases can be discarded; no converse is needed. Each bundle of size $a_e$ adds $a_e-1$ to the degrees of its two endpoints and each path adds $a_e-1$ to the degrees of its two incident faces (equivalently, its dual endpoints). All added regions are bigons. These original and added regions are exactly the faces of the projection. The nonadded degrees are bounded by 20: each region degree is the sum of contributions of distinct edges of $H$, each at most $a_e$.

By Adams, *Bipyramids and bounds on volumes of hyperbolic links*, Theorem 4.1 and the paragraph after Example 4.2, the sum of regular ideal bipyramid volumes over projection faces minus the contributions of any two chosen faces is an upper bound for a hyperbolic alternating link with a reduced alternating projection. The two-face deduction is by drilling for nonadjacent faces and collapsing for adjacent faces; `constants.py` also verifies the nonnegative collateral deductions in the adjacent formula for all relevant sizes, reading its $(n-2)v_{\mathrm{tet}}$ as $(e-2)v_{\mathrm{tet}}$ and using the bigon convention in Example 4.2. We remove the two largest original degrees; $B_2$ contributes zero, and any ties are irrelevant. If $F$ denotes this upper bound divided by $2\pi$, it suffices to prove $F<\log d$ for every odd configuration. Using conservative rational intervals, both replays do so. The independent replay gives the uniform lower bound $\log d-F\ge 83687821/10^9>0$ (so the volume–determinant gap exceeds 0.525 in volume units).

### Finite evidence and replay

* **Atlas.** The vertex rotation $\sigma$ acts on darts, paired by $\alpha(i)=i\mathbin{\mathrm{xor}}1$. Faces are the cycles of $\sigma\alpha$. Two growth routes produce the same atlas (`code/maps.py`). Independently, `code/check_atlas.py` tests nonseparability and Euler characteristic and reconstructs the full sets of rooted codes using a different relabeling. Rooted codes are complete invariants: ordered BFS in the two labeled permutations is forced by the root and reaches every dart by connectedness. The 198 distinct reflection/duality classes give 596 sensed maps and 9,614 distinct oriented rooted maps, exactly Tutte's census. This proves coverage without relying on the growth rules being exhaustive.
* **Weights.** Primary replay (`code/row.cpp`, `local`) generates triples (singleton, bundle, path) then positive free weights of the required total. Independent replay (`code/verify_row.cpp`) starts with all $\binom{19}{8}=75{,}582$ weight vectors via stars and bars for each map, then filters path masks via independently built conflict lists. Both find 117,401,428 accepted labeled placements (not distinct knots), 75,461,047 even and 41,940,381 odd; both strictly certify every odd placement. Primary minimum normalized grid gap: $83853454/10^9$. The residual files for $c=20$ are empty.
* **Independent determinants.** The second replay uses a reduced Laplacian cofactor modulo the trial-division-checked prime 1,000,003. A length-$a$ series path has Schur-complement conductance $1/a$ and multiplies the determinant by $a$ (its internal tridiagonal block has determinant $a$); a bundle has conductance $a$. Exact recovery follows from $0<d\le\binom{20}{10}=184756$: every spanning tree is a subset of a fixed cardinality of the 20 edges of $G$. No floating-point determinants or parity heuristics are used.
* **Constants and strictness.** `code/constants.py` bounds $\pi$ by Machin's formula and log by a positive atanh series with a geometric remainder. For rational $0<q<1/2$, from the sine product and termwise integration,

  $$\frac{\Lambda(q\pi)}{\pi}=q(1-\log(2q\pi))+\sum_{k\ge1}\frac{\zeta(2k)q^{2k+1}}{k(2k+1)}.$$

  It uses symmetry at $q>1/2$, exact endpoint values, integral bounds on the zeta tails, and $\zeta(2k)<2$ to bound the omitted Lobachevsky series. The normalized bipyramid volume is $n[\Lambda(2\pi/n)+2\Lambda((n-2)\pi/(2n))]/(2\pi)$ (Adams, §2). Every endpoint is rounded outward to the $10^{-9}$ grid. The primary log lower bound range-reduces by powers of two; the independent checker instead sums lower bounds for $\log((j+1)/j)$, rounding each atanh term down and using a coarser outward volume grid. The bipyramid table generator is shared; its formulas and bounds are documented for audit.


## Credits and license

OpenAI Responses API (gpt-6.2-sol high) carried out the proof development, coding, literature checks, computations and separate red-team review on 5 December 2026. OpenAI Codex prepared the readable edition and replayed the certificate.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
