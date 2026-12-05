**Theorem 1.** Let $K$ be a hyperbolic knot in $S^3$ admitting a reduced, prime, twist-reduced alternating diagram with exactly nine twist regions. Then

$$\operatorname{vol}(S^3\setminus K)<2\pi\log\det(K).$$

**Theorem 2.** Let $K$ be a hyperbolic knot in $S^3$ admitting a reduced, prime alternating diagram with exactly 20 crossings and nine diagrammatic twist regions. Then

$$\operatorname{vol}(S^3\setminus K)<2\pi\log\det(K).$$

Twist-reducedness is unnecessary in this theorem.

Let $G$ be one checkerboard Tait map of the diagram in Theorem 1. Reducedness and primality imply that $G$ and its dual have no loops, bridges or cut vertices (Stoimenow, Lemmas 3.12–3.14 and the checkerboard correspondence). A black bigon is a 2-valent vertex, and a white bigon is a length-two face, or conversely after interchanging the colors. In a loopless nonseparable graph an edge in a parallel pair cannot have an endpoint of degree two unless the graph is the two-edge bond: otherwise removal of its other endpoint separates the graph. Hence a crossing does not belong to chains of both colors here. A closed series chain would exhaust a cycle or attach at a cut vertex. The all-bond and all-cycle expansions with one twist are out of scope.

Collapse each bundle of bigon-adjacent parallel edges to one edge and suppress each corresponding series path's degree-two interior vertices. The result $H$ is a loopless nonseparable plane map on nine edges: the operations preserve connectivity between surviving vertices after deletion of any surviving vertex, and neither creates a loop in the case at hand. Indeed, a path whose endpoints coincide would attach as a cycle at a cut vertex or exhaust the original map. Each edge is now of type singleton (size 1), bundle or path (size $a_e\ge2$). The two inverse operations replace edges of $H$ by embedded parallel bundles or subdivided edges. Reflection preserves all bounds, and plane duality interchanges the expansion types.

**Necessary twist-reduced filter.** No two different edges of $H$ that are bundles or singletons may have the same two endpoints; the dual restriction forbids two paths or singletons with the same two incident faces. Indeed, the bundle-or-singleton pair in $H$ would give original crossings in distinct chains represented by parallel edges in $G$. Stoimenow’s Definition 3.15 and Lemma 3.17 identify these as twist equivalent (the pair-of-regions characterization); the discussion after Definition 2.8 identifies these classes with the bigon-chain classes in a twist-reduced alternating diagram. For the second restriction apply the same argument to the dual (Lemma 3.18); the embedded compression operations are dual to each other. This use of twist-reducedness can also be phrased in terms of the equivalence circle of Ito, Definition 4.1: the two common checkerboard regions supply the two arcs traversing the two twists. Only *necessity* is used. We need not show that every placement passing the filters reconstructs a twist-reduced diagram.

The stage-1 atlas and its rooted-code checker are reused without changes. There are 198 disjoint map classes up to reflection and duality. Their valid checked rotation systems yield 9,614 distinct oriented edge-rooted maps, matching Tutte’s count $2\cdot24!/(9!17!)$. Rooting on a dart and relabeling by the two map permutations is a complete rooted invariant; matching the census establishes completeness without assuming the generation moves are exhaustive. Euler's formula gives eleven vertices plus faces for each $H$. In $G$, expansion adds only bigonal regions of zero bipyramid volume. Of the original eleven region degrees, each bundle adds $a_e-1$ to the two endpoint degrees, and each path adds $a_e-1$ to the degrees of its two incident faces. Consequently these eleven degrees are nondecreasing affine integer functions of the weights, with nonnegative coefficients.

Let $P$ be the set of path edges. Stoimenow’s Lemma 3.14 identifies the determinant of an alternating diagram with the spanning-tree count of $G$. A tree of $H$ chooses one edge of a bundle when it uses that edge, and a single omitted edge of a subdivided path when it does not use that edge. The remaining choices are forced. Thus

$$d(a)=\det(K)=\sum_{T\ \mathrm{tree\ of}\ H}\prod_{e\in T\mathbin\triangle P}a_e.$$

This polynomial has nonnegative coefficients and is affine in each variable separately. Evaluating at a box lower corner gives a lower bound for every determinant in the box. Parity is exact from the weights modulo two; the test discards a box only if **every** parity vector permitted by its coordinate intervals gives an even value. (In the crossing-constrained implementation the test may admit more than the feasible parity vectors.) For knots, $\Delta_K(-1)\equiv\Delta_K(1)\equiv1\pmod2$, so this cannot discard a knot. The proof needs no converse about link components.

Write $\beta_n=\operatorname{vol}(B_n)/(2\pi)$ for the normalized regular ideal $n$-bipyramid volume, $\beta_2=0$, and $v=v_{\rm tet}/(2\pi)=\beta_3/2$. The normalized quantity to compare with $\log d$ is $\operatorname{vol}(S^3\setminus K)/(2\pi)$.

**Bigon-chain bound (BCB).** Adams, Theorem 3.1, applies: the diagram is reduced, alternating and twist-reduced, with at least five crossings and more than two twist regions; the excluded Borromean rings are not a knot. Use the contribution vector

$$(w_1,w_2,w_3,w_4,w_5)=(\beta_4,6v,\beta_8,\beta_{10},10v)$$

for sizes with cap $5$. For the maximum capped size $k$, subtract a lower endpoint for the deduction $A_k$: for $k=1,2,3,4$ respectively, the exact expressions in the proof of Adams Theorem 3.1 are

$$7\beta_4-10v,\quad 11v,\quad 2\beta_8+\beta_6-v-\beta_4-\beta_7,\quad 2\beta_{10}+\beta_6-2v-\beta_4-\beta_9.$$

For $k=5$, use the smaller deduction $12.110/(2\pi)$, strictly below the stated $12.111/(2\pi)$. This choice needs no interpretation of the last rounded digit. Let $L_j,U_j$ be a box’s effective lower and upper weights. For each possible $k$ between the capped maxima of $L$ and $U$, compute an upper endpoint for $\sum_j w_{\min(k,U_j)}-A_k$. The maximum of these is an upper bound for the whole box. In particular, we do **not** assume that Adams’s bound with its deduction is monotone when the maximum capped size changes. The $w$ vector itself is increasing, as checked by the interval tables.

**Face-centered bound (FCB).** Adams, Theorem 4.1 and the paragraph after Example 4.2, allows removing any two face contributions for a reduced alternating diagram of a hyperbolic link. Compute the eleven degrees at the box upper corner and remove the two largest there. Use that *fixed pair of regions* for all points of the box; it need not be the two largest at interior weights. If all nine remaining upper-corner degrees are at most 64, the sum of the nine upper endpoints for their $\beta$ values bounds the volume, since the volume function is increasing on the tested integer table and the actual degrees are at most the corner degrees. Otherwise no face test is used on that box. Degrees of the removed pair are not looked up; they may exceed 64. Bigons add zero. The proof does not need the detailed extra deduction for an adjacent pair or any volume estimate for bipyramid sizes over 64.

**Interval computation.** Each implementation uses rational enclosure of the regular bipyramid formula from Adams §2. For rational $0<q<1/2$ the integrated sine product gives

$$\frac{\Lambda(q\pi)}{\pi}=q(1-\log(2q\pi))+\sum_{r\ge1}\frac{\zeta(2r)q^{2r+1}}{r(2r+1)},\qquad \beta_n=n\left[\frac{\Lambda(2\pi/n)}{2\pi}+\frac{\Lambda((n-2)\pi/(2n))}{\pi}\right].$$

The series uses symmetry at $q>1/2$, known endpoint values, and a positive geometric tail bound using $\zeta(2r)<2$. One table uses Machin's formula and integral-test enclosures for zeta; the other uses $\pi=4(\arctan(1/2)+\arctan(1/3))$ and Euler’s Bernoulli formula. Logs in the rational tables use the atanh series and a geometric tail. The primary executable builds a fixed-point log lower table by power-of-two range reduction and rounded-down positive atanh terms. The other uses $\log(2k)=\log k+\log2$ and $\log(2k+1)=\log(2k)+2\operatorname{atanh}(1/(4k+1))$, again rounding down and truncating positive terms. The implementations use $10^{-9}$ and $10^{-12}$ grids, respectively. All volume summands are rounded upward and all deductions downward. No approximate floating-point value enters a strict comparison.

### Exhaustion and certificate

The first sweep treats $c=\sum a_e\le37{,}060$; Egorov–Vesnin, arXiv v2 Theorem 1, covers $c\ge37{,}061$ with our hypotheses. `code/tail.py` checks the stated integer cutoff by rational intervals. In the finite part, each root fixes a representative and the nine edge types. Singleton coordinates are $[1,1]$, others start at $[2,37{,}060]$. At a node, the crossing constraint can only reduce a coordinate’s upper end to the crossing cap minus the other lower ends. A strict lower-log/upper-volume comparison certifies the entire remaining box; all-even boxes can be discarded. Otherwise split one integer coordinate into two disjoint adjacent intervals. Each split strictly reduces the number of integral points in each child, and a surviving point box would be emitted as an exception. The positivity cap $\min(d,10^6)$ improves arithmetic safety and is still a valid lower bound. At determinant evaluation the actual capped product is at most $10^6$; multiplication before truncation fits signed 64 bits, and parity is separate. The finite sweep is exhaustive; no sampling is used.

The second sweep proves the same conclusion with an **independent end to the tail**. A bundle edge lies in some tree of $H$ (it is not a loop), and a path edge is omitted by some tree of $H$ (it is not a bridge). Therefore $d(a)\ge a_i$ for every coordinate $i$. The rigorous log lower endpoint for $10^6$ exceeds $9w_5-\min_k A_k$, the largest possible crude BCB upper endpoint. All weights at least $10^6$ are thus covered before recursion, with no crossing sum constraint on the remaining $[2,999999]$ coordinates. For additional exact root clipping, if the least corner is $L$ and $d_0=d(L)$, the polynomial evaluated with only coordinate $j$ increased is exactly $d_0+(a_j-L_j)s_j$, with $s_j>0$ the sum of the contributing monomials divided by $L_j$. An integer threshold $T$ with log lower endpoint exceeding the root BCB bound certifies the tail for coordinate $j$ once $d_0+(a_j-L_j)s_j\ge T$. Each omitted sleeve is thus covered; sleeves may overlap. The remaining set is a box, recursively split as before. Determinants and their parities are computed independently of the first executable. Both runs implement the same written geometry and atlas assumptions, but enumerate the fixed parts and tree subsets differently, use conjugate face walks, build their own interval and log tables, and split different domains.

| Count (labeled boxes, not knots) | Crossing-cap sweep | Independent all-weight sweep |
|---|---:|---:|
| Rotation-map representatives | 198 | 198 |
| Fixed labeled edge-type parts | 440,898 | 440,898 |
| Recursion nodes | 1,372,545,742 | 1,461,712,046 |
| BCB-cleared leaves | 577,241,199 | 614,738,153 |
| FCB-cleared leaves | 70,425,794 | 71,343,459 |
| All-even leaves | 38,826,327 | 44,994,860 |
| Axis sleeves certified before recursion | — | 2,999,292 |
| Unresolved leaves | **0** | **0** |
| Minimum certified grid margin among volume-cleared leaves | $63/10^9$ | $93857/10^{12}$ |

The margins in the last row are conservative comparisons at corners of certified boxes, not estimates of an extremal knot’s volume gap. A tally of leaves and Euler/census counts checks coverage, but the full verification re-executes the tests. This completes Theorem 1.  For Theorem 2, the local filter and face bound alone certify all 41,940,381 odd determinants among 117,401,428 labeled placements. The article gives the full retained proof and instructions for replaying both theorems.
