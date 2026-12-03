# A compact metric absolute neighborhood retract with no continuous choice of simple local paths

## Source and exact scope

The 2020 MathOverflow problem asks for a continuous choice of paths between nearby points of a compact metric absolute neighborhood retract, fixing the diagonal and using injective paths for distinct endpoints. A metric absolute neighborhood retract is a space whose image under any closed embedding into a metric space has a retraction from an open neighborhood. The neighborhood of the diagonal carries the subspace topology. [MathOverflow 364554](https://mathoverflow.net/questions/364554)

**Counterexample.** There is a compact metric absolute neighborhood retract $X$ for which no neighborhood $V$ of the diagonal in $X\times X$ admits a continuous map $F:V\times[0,1]\to X$ with $F(x,y,0)=x$, $F(x,y,1)=y$, $F(x,x,t)=x$, and $t\mapsto F(x,y,t)$ injective whenever $x\ne y$.

## Proof outline

The complete argument, including the finite face checks and the contraction of the auxiliary polyhedron, is in the checked Lean proof.

### A compact pointed polyhedron with a puncture obstruction

The auxiliary polyhedron $P$ has vertices $o$, $a_i$ for $i$ modulo $20$, and $b_j$ for $j$ modulo $4$. In the standard barycentric realization include the closed faces on the vertex sets
$$
\{o,a_i,a_{i+1}\},\qquad \{a_i,a_{i+1},b_{\lambda(i)},b_{\lambda(i+1)}\},
$$
where $\lambda(i)=i\bmod 4$ for $0\le i\le12$ and $\lambda(i)=(24-i)\bmod4$ for $13\le i<20$. Indices $i+1$ wrap modulo $20$. Let $p=b_2$ and let $N$ be the set where the coordinate of $b_2$ exceeds $1/2$.

On $P\setminus\{p\}$ use two open sets. In $U$ some coordinate at $o$ or an $a_i$ is positive, while in $V_0$ some coordinate at $b_j$ with $j\ne2$ is positive. These sets cover the punctured polyhedron. The proof constructs a three-sheeted covering by gluing trivial coverings on these open sets. On the part of the overlap in the band face indexed by $i$, the transition from $V_0$ to $U$ is the permutation with index $\lfloor ((i+18)\bmod20)/4\rfloor$ in the list
$$
(1,0,2),\ (2,1,0),\ (0,2,1),\ (2,0,1),\ (0,1,2).
$$
Each triple lists the images of labels $0,1,2$. On $N$, a section in the $U$ chart uses the label at index $\lfloor i/4\rfloor$ of $(0,1,2,2,0)$ in band face $i$. In the $V_0$ chart it uses label $0$ at points with positive $b_1$ coordinate and label $1$ at points with positive $b_3$ coordinate. Lean checked the finite incidences of the twenty band faces, including agreement of the transition labels on chart overlaps and agreement of the two section labels under the indicated permutations. These labels therefore define the covering and a section over $N\setminus\{p\}$.

Let $x,y$ be the midpoints on $a_3b_3$ and $a_7b_3$. A polygonal path from $x$ through $a_3,o,a_7$ to $y$ stays in $U$. Another from $x$ through $b_3$ to $y$ stays in $V_0$. Taken in opposite directions, they form a loop $g$, parametrized by the boundary of a square. A lift of $g$ would have constant sheet labels on each path because a continuous map from an interval into the three labels is constant. At the two common endpoints the transitions are the first and second permutations in the list. They differ at every input, so no pair of constant labels works. Lean checked the endpoint incidences and the disagreement at the three inputs. If $g$ could be homotoped in the punctured polyhedron into $N$, the section there and homotopy lifting backwards along that homotopy would lift $g$. Thus every homotopy of $g$ avoiding $p$ ends partly outside $N$.

### Retractions and shrinking copies

The checked contraction of $P$ uses the circle of $a_i$ vertices and the circle of $b_j$ vertices with their edges. The map between their polygonal parametrizations is induced by $t\mapsto t+\min(4t,6-6t)$ modulo one, for $0\le t\le1$. This is homotopic to the identity circle map by multiplying the added term by a factor in $[0,1]$. The cone on the first polygon and the interpolating segments to its images in the second polygon give an embedded mapping cone of that circle map. The band faces are larger than the segments of the mapping cone. The proof pushes each point of a band face into the mapping cone within the same face, using its total $a_i$ weight and the transfer of that weight to the corresponding $b_{\lambda(i)}$. On the cone faces this map is the identity. The resulting facewise straight-line homotopy, followed by the contraction of the mapping cone of a map homotopic to the identity, contracts $P$.

For an ambient barycentric vector $v$, let $d(v)$ be its distance from $P$ in the maximum norm. Subtract $d(v)$ from each coordinate, truncate at zero, and normalize to sum one wherever the resulting sum is positive. This is a neighborhood retraction: a closest point of $P$ has zero coordinates outside one face, and each corresponding coordinate of $v$ is at most $d(v)$. The resulting support therefore lies in that face. The contraction extends the retraction to all of the ambient vector space by using the contraction parameter increasing with distance to $P$ in a small collar and a constant value outside. Composing this global retraction with straight interpolation to $p$ produces a contraction $D:P\times[0,1]\to P$ fixing $p$.

The actual counterexample $X$ is the closed subspace of $P^{\mathbb N}$ consisting of sequences with at most one coordinate different from $p$, with the product topology and a compatible metric. It is compact, and every neighborhood of the constant sequence $p_\infty$ contains a whole copy of $P$ from a sufficiently late coordinate. It is a retract of $P^{\mathbb N}$. For a sequence $x$ set $a_i=2^{-i}\min(1,d_P(x_i,p))$. At coordinate $i$ use $D(x_i,\min(1,\sum_{j\ne i}a_j/a_i))$ when $a_i>0$, and $p$ when $a_i=0$. The sums are continuous by uniform convergence, and continuity at $x_i=p$ follows uniformly in the contraction parameter because $D$ fixes $p$. At most one $a_i$ can strictly exceed the sum of all the others, so at most one coordinate survives. A point of $X$ is fixed. Under any closed embedding of $X$ into a metric space, the coordinate maps to $P$ extend by Tietze extension in the ambient Euclidean coordinates and composition with the global retraction to $P$. The resulting extension to $P^{\mathbb N}$ followed by the sequence retraction proves the required metric retract property.

### Failure of simple paths

Given a proposed $F$ on a diagonal neighborhood, choose a copy of $P$ so late that every pair consisting of a point in the copy and $p_\infty$ lies in its domain. Put the loop $g$ in that copy. The paths prescribed by $F$ from the loop points to $p_\infty$ avoid $p_\infty$ until time one by injectivity. Uniform continuity on the compact loop-times-interval domain gives a common time strictly below one when all paths are in the inverse image of $N$ under projection to that copy's coordinate. Truncating at that time gives a homotopy avoiding $p_\infty$. Each of its time paths must stay in the same punctured copy, because the punctured copies are disjoint open sets partitioning the complement of $p_\infty$. Projection would then give a homotopy of $g$ in $P\setminus\{p\}$ ending entirely in $N$. The covering obstruction rules this out.

## Lean statements

`OMA.S_mo_364554.main` states existence of the proposed local paths. `OMA.mo364554_fold_obstruction` proves the punctured-polyhedron obstruction and `OMA.mo364554_fold_contract` proves contractibility. `OMA.mo364554_axes_retract`, `OMA.mo364554_axes_ANR` and `OMA.mo364554_axes_transfer` give the retract and the obstruction for the space of shrinking copies. `OMA.disproof` negates `main`. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-364554/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-364554/proof.lean)
