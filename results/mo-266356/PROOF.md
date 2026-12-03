# One edge of color 0 and two of other colors at each vertex

## Source and exact scope

Mohammad Al-Turkistany’s MathOverflow problem asks what other properties of cubic graphs can be characterized by their 2-factor structure. A 2-factor is a spanning subgraph in which each vertex has degree two. The problem cites Petersen’s theorem that a bridgeless cubic graph has a perfect matching and a disjoint 2-factor, and recalls that a cubic graph is three-edge-colorable exactly when it has a 2-factor whose cycles are all even. [MathOverflow problem](https://mathoverflow.net/questions/266356)

Statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6).

The theorem applies to arbitrary vertex and edge types with a given incidence relation. When each of the three colors occurs exactly once among the incident edges at every vertex, keeping the color-$0$ edges leaves one incident edge at each vertex, and removing those edges leaves two distinct incident edges.

In a properly three-edge-colored cubic graph, the three edges at each vertex have different colors, so the incidence hypothesis holds. The color-$0$ edges therefore form a perfect matching, and the remaining edges form a 2-factor. The checked theorem is a supporting result for this step of the forward implication recalled in the source. The equivalence also requires showing that the cycles in the 2-factor are even and deriving a three-edge-coloring from an even-cycle 2-factor.

**Theorem.** For all sets $V$ and $E$, all incidence relations $I\subseteq V\times E$, and all maps $c:E\to\{0,1,2\}$, assume that for every $v\in V$ and every $k\in\{0,1,2\}$ there is exactly one $e\in E$ such that $I(v,e)$ and $c(e)=k$. Here $I(v,e)$ means that $e$ is incident to $v$. Then for every $v\in V$ there is exactly one $e\in E$ with $I(v,e)$ and $c(e)=0$. Also, for every $v\in V$ there exist distinct $e_1,e_2\in E$ with $I(v,e_1)$ and $I(v,e_2)$ such that for every $e\in E$,

$$
\bigl(I(v,e)\land c(e)\ne 0\bigr)\quad\Longleftrightarrow\quad e=e_1\ \text{or}\ e=e_2.
$$

## Proof

Let $H$ be the hypothesis that at every vertex each color occurs on exactly one incident edge. For each vertex $v$, applying $H$ with color $0$ gives the first conclusion directly.

Fix a vertex $v$. Applying $H$ with colors $1$ and $2$ gives incident edges $e_1$ and $e_2$ with $c(e_1)=1$ and $c(e_2)=2$, each unique among the edges incident to $v$ of its color. If $e_1=e_2$, applying $c$ to the equality gives $1=c(e_1)=c(e_2)=2$, which is impossible.

The finite color fact used here is that $k\ne 0$ implies $k=1$ or $k=2$. Lean split the domain $\{0,1,2\}$ into its three cases and machine-checked the implication in each case. At $0$ the premise is false, at $1$ the first alternative holds, and at $2$ the second holds. Lean also machine-checked the comparisons $1\ne 2$, $1\ne 0$, and $2\ne 0$ in the same color set, and all three hold.

If an edge $e$ is incident to $v$ and has nonzero color, the color fact gives $c(e)=1$ or $c(e)=2$. In the first case, uniqueness in $H$ at $v$ for color $1$ gives $e=e_1$. In the second, uniqueness for color $2$ gives $e=e_2$. Conversely, if $e=e_1$ or $e=e_2$, it is incident to $v$ by the choice of that edge and its color is nonzero by the corresponding comparison with $0$. This proves the equivalence at the arbitrary vertex $v$.

## Lean statements

- `OMA.S_mo_266356.main` states the two incidence conclusions under the hypothesis of exactly one incident edge of each color at every vertex. [Lean statement](statement.lean)
- `mo266356_nonzero_color` is the private lemma that every nonzero color in the three-element color set is $1$ or $2$. `OMA.solution` proves the type of the main declaration. [Lean proof](proof.lean)
