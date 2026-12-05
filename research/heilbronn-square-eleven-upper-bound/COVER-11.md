# A computer-assisted upper bound of 221/5000 for the eleven-point Heilbronn problem in the square

Tomás Correia · Independent researcher · 5 December 2026 · Stage 2 review draft

**Abstract.** Every eleven-point subset of the closed unit square spans a triangle of area at most $221/5000=0.0442$. This improves the external ten-point deletion bound by about 5.02267%. We extend an affine boundary reduction to eleven points and exhaust three families of real-coordinate boxes using exact integer determinant cuts, a finite cell assignment search, and rational strip bounds. The known Goldberg construction gives $1/27$. The exact optimum remains open. Verification has been conducted by AI in this campaign and awaits independent review.

## 1. Statement and context

**Theorem 1.** If $P$ is a set of eleven points in $[0,1]^2$, some triple in $P$ spans a triangle of ordinary area at most $221/5000$. Thus the maximum possible minimum triangle area satisfies
$$
\frac{1}{27}\le \Delta_{11}\le \frac{221}{5000}.
$$

Write $D(A,B,C)=\det(B-A,C-A)$ for the signed doubled area. The theorem excludes configurations with all 165 absolute determinants greater than $r=221/2500$. In particular such configurations have distinct points and no collinear triples. The lower bound is Michael Goldberg's 1972 construction. Our replay checks the 165 rational determinants of the coordinates reproduced by Nathan Sudermann-Merx in Appendix B, Table 14. [Roth 1951](https://doi.org/10.1112/jlms/s1-26.3.198) attributes the question to Hans Heilbronn. [Goldberg 1972](https://doi.org/10.1080/0025570X.1972.11976214), [Sudermann-Merx v3](https://arxiv.org/html/2603.11107v3).

Deleting one point gives the previous external comparator $\Delta_{11}\le\Delta_{10}=A_0$, using Christos Panorias's exact ten-point report. Here $A_0$ is the unique real root of $3456t^3-1764t^2+268t-9$. Substituting the exact decimals $0.04653741958254177$ and $0.04653741958254178$ gives opposite signs, and $221/5000$ is below $0.95$ times the lower endpoint. This campaign's own Stage 1 (5 December 2026, commit `a77687e`) proved $\Delta_{11}\le 0.0465374195825$ using a lift of Panorias's projection rules. Stage 2 uses the same boundary patterns and split locations, with a different eleven-point exclusion proof. [Panorias v1.1, Theorem 1.1 and §§7–8](https://doi.org/10.5281/zenodo.24186293).

## 2. Boundary reduction and strip inequalities

The following three families suffice. In each row the unnamed points are arbitrary square points, with the displayed support parameters in $[0,1]$.

| Family | Support points | Additional order | Free points |
|---|---|---|---:|
| F4 | $(0,0),(1,0),(0,b),(f,1)$ | none | 7 |
| F5 | $(0,0),(0,b),(d,0),(1,e),(f,1)$ | $e\le b,\ f\le d$ | 6 |
| F6 | $(0,a),(0,b),(c,0),(d,0),(1,e),(f,1)$ | $a\le e\le b,\ c\le f\le d$ | 5 |

Panorias v1.1, §§3.2–3.4, normalizes by mapping a minimum enclosing parallelogram affinely to the square, increasing all triangle areas by the same factor or preserving them. A horizontal shear to an endpoint of the interval of minimizing shears makes a vertical side flush. The analogous vertical shear preserves that flush side and makes a horizontal side flush. The one-sided derivatives of the widths at the minimum give overlap of the two opposite contact intervals in each direction. Reflect to put the longer spans on the left and bottom. They each have two points, and the shorter opposite contact span has an endpoint inside the selected longer one. This produces the indicated orders. The contact coincidences give F4, F5, F6 or the three corners $(0,0),(1,0),(0,1)$, as in Panorias's §3.4. This part uses no count of interior points.

In the last case let $\tau=\min_{x_i>0}(1-y_i)/x_i$. If $\tau<1$, the determinant-one map $(x,y)\mapsto(1-y-\tau x,x)$ sends the square points into the square and the three corners and a minimizer into the F4 support pattern. If $\tau=1$ the remaining eight points lie strictly inside the corner triangle. Its triangulation on the eleven points has 17 faces of total area $1/2$, so a face has area at most $1/34$. This excludes that case at the theorem's threshold. The reduction and this adjusted count prove exhaustiveness for eleven points. [Panorias v1.1, §3 and formulas (5)–(11)](https://doi.org/10.5281/zenodo.24186293).

Each normalized family has a flush pair on the left and one on the bottom. Write $L$ and $B$ for real upper bounds on their separations over a support box. A counterexample forces every point outside the left pair to have $x>r/L$, and every point outside the bottom pair to have $y>r/B$, by taking the pair as a triangle base. If $L\le r$ or $B\le r$, there is no counterexample. Otherwise, each single strip contains nine points, hence contains an eight-point subset. The intersection contains eight points for F4 and F5 (pairs share a corner), and seven for F6 (pairs are disjoint). Let $u_8=181/2500$ and $u_7=7/80$. The published smaller-square results give $\Delta_8=(\sqrt{13}-1)/36<u_8$ and $\Delta_7<u_7$. An affine rescaling transfers a smaller-square upper bound to a rectangle by multiplication by its area. Thus a counterexample requires
$$
u_8(1-r/L)>r/2,\qquad u_8(1-r/B)>r/2,\qquad
u_k(1-r/L)(1-r/B)>r/2,
$$
where $k=8,8,7$ in F4, F5, F6. These tests are used by cross multiplication. The checker also rounds the lower bounds $r/L,r/B$ down to the current endpoint grid and intersects the appropriate coordinate intervals. The two small-point results are imported mathematical premises. [Dehbi and Zeng, eight points](https://doi.org/10.1007/s11424-022-1220-7), [Zeng and Chen, seven points](https://doi.org/10.1007/978-3-642-21046-4_11), [Panorias v1.1, §4, display (12)](https://doi.org/10.5281/zenodo.24186293).

## 3. Exact box-cover proof

**Outer cover.** The support coordinates start in full unit cubes of dimension 2, 4 and 6. The numerical split locations come from the three Panorias v1.1 archive states. The replay starts at the full cubes and constructs both closed children at each split, checking every midpoint is strictly interior and every split is consumed. It uses no closure label or leaf proof from those archives. Each reconstructed leaf is decided from the eleven-point constraints below. When a leaf is unresolved, the checker may bisect its widest support interval and require both children to close.

**Determinant cuts.** Coordinates of every interval endpoint are integers divided by $Q=65536$. The determinant is affine in each of its six scalar inputs, so its extrema on a Cartesian box occur at corners. At scale $Q$, a determinant corner value is integral and may be compared with $\lfloor rQ^2\rfloor$. The fast routine tries a center expansion and, when needed, obtains exact extrema by taking all corner pairs of the first two points and optimizing the two affine coordinates of the third separately. In the audit build every accepted cut is also checked with all corners and the shoelace determinant.

**Cell assignment.** Cover the whole square with $32\times32$ closed cells. Two free points occupying the same cell have absolute determinant at most $2/32$ with any third square point, by expanding along their difference vector. Since $2/32<r$, we can assign distinct cell labels to all free points of a counterexample, including points lying on cell boundaries. Remove a candidate cell if its intersection with the strip bounds is empty or a determinant with two support points is uniformly small. Remove an edge if a determinant with one support point and two cells is uniformly small. With three free cells, remove a triple if their point boxes have a uniformly small determinant. All these conditions are necessary, and using whole cells for pair and triple tests weakens the cuts safely. Free labels are interchangeable, so enumerate cell IDs in increasing order. After selecting a cell, intersect the remaining candidates with its neighbor set and with the compatible triple masks for it and each earlier cell. Too few candidates, or a proper coloring of the remaining pair graph with fewer colors than required points, excludes the branch. The greedy coloring constructs each color class by removing neighbors of every selected member from that class.

**Partial assignments and local boxes.** A partial choice of cells restricts the assigned points to their intersections, and retains the support boxes. The checker may rule it out by the strip, order and signed determinant contractions. At a complete assignment, all intervals are checked by the same rules and the direct determinant test. If needed, split the widest coordinate interval into two closed children. Every combination of visited cells is either excluded by an exact test or accounted for in this recursion. Search limits cause an unresolved status and may trigger more outer splitting. A family counts as closed only if all initial leaves close.

**Signed contraction.** Write the determinant at integer scale $2Q$ as
$$
V+\sum_j g_j h_j+E(h),\qquad |h_j|\le w_j,\qquad
|E(h)|\le q.
$$
Here $V$ is its center value, $g_j$ are the six derivatives at the center, $w_j$ are the interval widths at scale $Q$, and $q$ is the sum of products of the relevant horizontal and vertical radii in the six bilinear terms. The quantity $S=\sum_j|g_j|w_j$ bounds the linear variation. Set $T=\lfloor 4rQ^2\rfloor$. If $|V|+S+q\le T$, the box is excluded. If $|V|-S-q\ge -T$, choose the sign so the center is nonnegative. Then throughout the box the opposite signed determinant is at most $T$ and cannot exceed $4rQ^2$. A counterexample therefore needs the chosen signed value to exceed $T$. After changing the signs of $V$ and $g$ if needed, this gives the necessary bound
$$
g_j h_j > T - V - q - (S-|g_j|w_j).
$$
A positive $g_j$ gives a lower coordinate endpoint and a negative $g_j$ an upper one. The checker rounds outwards, including for negative numerators. In the audit build, every discarded slab through the rounded cut endpoint is also checked for $|D|\le r$ by shoelace at all rectangle corners. This check is performed after any earlier coordinate restrictions in the same pass, so sequential slab discards together are sound.

These rules cover every configuration whose minimum triangle area exceeds $r/2$. Successful exhaustion of each of the three support trees therefore proves Theorem 1.

## 4. Replay and assurance

See [code/STAGE-2-REPLAY.md](code/STAGE-2-REPLAY.md) for all commands, resource counters, controls and SHA-256 bindings. The replay uses the three public Panorias ZIP files only to read their hash-pinned split-tree members. The old ten-point terminal rules and the old target play no role in the eleven-point computation.

The verification is machine-reviewed only. The corner shadow independently computes the determinants of removed boxes and slabs using different arithmetic, while sharing the partition, strip, graph and recursion control flow. A reviewer should audit that control flow, the boundary reduction and the smaller-point imports. There is no Lean formalization or independent human verification. The remaining gap to Goldberg's construction is $967/135000\approx0.007163$ in ordinary area.

## 5. Attribution and scope

The eleven-point proof is credited to this campaign. The public split data, affine normalization, and small-point strip approach are credited to Christos Panorias's v1.1 with the two smaller-point inputs cited above. Goldberg supplies the lower-bound construction. Sudermann-Merx and Tej Stead's subsequent construction search reports no improvement for this small instance. Scott Schubr's Theorem 2 gives the earlier direct eleven-point upper bound $(9\sqrt{65}-55)/(210+18\sqrt{65})\approx0.0494488852$, above the ten-point deletion baseline. His proof imports Tyler S. Orden's separate nine-point certificate. None of their reported eleven-point results supplies the claimed threshold. See [Stage 2 literature check](STAGE-2-LITERATURE.md). [Sudermann-Merx and Stead](https://arxiv.org/html/2611.38364v1), [Schubr, Theorem 2](https://research.luminaryoddities.org/strict-upper-bound-eleven-point-heilbronn-number-square/v/1/files/An_upper_bound_for_eleven_point_Heilbronn.pdf), [Orden](https://aixiv.online/abs/2611.02313).

AI-use statement. OpenAI Codex performed the literature review, mathematical development, implementation, replay and drafting. This is an internal draft for review. The checker language and version, data provenance and command log are recorded with the replay artifacts.
