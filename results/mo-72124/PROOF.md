# Hamiltonian cycles in the trivial and nontrivial vertical meridian classes on a square toroidal Cayley grid of integer side $n\ge 3$, witnessed at $n=4$

## Source and exact scope

The 2011 MathOverflow problem asks whether two Hamiltonian cycles in the same finite Cayley graph can have different lengths as elements of the fundamental group of the compact oriented surface given by the graph’s ribbon structure. It also asks about the prevalence of long classes and about related theorems. The catalogue credits Gjergji Zaimi for the problem. [MathOverflow problem](https://mathoverflow.net/questions/72124)

The statement credited to @Venkat-RJ comes from upstream repository commit `41a9a3ec899b1e04980aa1474f1b8645a9b18524`. It uses the undirected Cayley graph of $(\mathbb Z/n\mathbb Z)^2$ with the two coordinate generators and the cyclic order east, north, west, south at each vertex. The graph sits in the square torus $T_n=(\mathbb R/n\mathbb Z)^2$, where each edge is the projection of a unit lattice segment.

For at least one grid with integer side length at least three, two cycles based at the origin visit every vertex once before closing. One can shrink to the origin and the other can deform to a loop going once around the vertical circle, with the basepoint fixed in both deformations. The vertical loop represents a nonidentity element. The side-four grid gives the witness and answers the existence question, since the identity has word length zero and the meridian has positive word length for any generating set of the torus fundamental group.

**Theorem.** There exist a natural number $n\ge 3$ and two finite lists $a,b$ of vertices of $\mathbb Z^2$. For each of $a$ and $b$, prepend $(0,0)$ to form a walk. Each walk consists of $n^2$ unit coordinate steps, its terminal vertex reduces to $(0,0)$ modulo $n$, and the $n^2$ vertices before the terminal vertex have pairwise distinct reductions modulo $n$. Project the concatenated straight segments of each walk to $T_n$. The resulting loop for $a$ is homotopic to the constant loop at the origin, and the loop for $b$ is homotopic to the projection of the segment from $(0,0)$ to $(0,n)$. That projected segment is not homotopic to the constant loop at the origin. All three homotopy assertions are relative to the parameter endpoints $\{0,1\}$.

## Proof

### The two walks

Take $n=4$. The square lattice grid descends to an embedding of the stated Cayley graph in $T_4$. Distinct unit grid edges in the plane meet only at shared vertices, and translations by $4\mathbb Z^2$ preserve the grid. The quotient has the stated cyclic order and its complementary regions are the interiors of the unit squares. Thus this embedding realizes the surface obtained by thickening the ribbon graph and capping its boundary components.

Use the following lists, with $(0,0)$ prepended to each when reading it as a walk.

$$
\begin{aligned}
a=[&(1,0),(2,0),(3,0),(3,1),(3,2),(3,3),(2,3),(1,3),\\
   &(0,3),(0,2),(1,2),(2,2),(2,1),(1,1),(0,1),(0,0)],\\
b=[&(1,0),(2,0),(3,0),(3,1),(3,2),(3,3),(2,3),(1,3),\\
   &(1,2),(2,2),(2,1),(1,1),(0,1),(0,2),(0,3),(0,4)].
\end{aligned}
$$

In each walk, including the step from the prepended origin, every consecutive pair has absolute coordinate differences $1,0$ in some order. Both lists have sixteen entries. Removing the terminal vertex from each walk leaves sixteen vertices in $\{0,1,2,3\}^2$. At each of the four second coordinates, the first coordinates are $0,1,2,3$, each once. The sixteen reductions are therefore distinct and exhaust the vertices of the graph. The terminal points $(0,0)$ and $(0,4)$ both reduce to the origin, so the projected walks are Hamiltonian cycles.

Lean’s `decide` verifies $3\le 4$ and the Hamiltonian conditions for these two lists at $n=4$. For each list it verifies that the absolute coordinate differences sum to one on all sixteen steps, the terminal point reduces to the origin, the sixteen preterminal reductions are pairwise distinct, and the list has length $16=4\cdot4$.

### Homotopies from the lifted paths

Let $P_n\colon\mathbb R^2\to T_n$ be coordinatewise reduction modulo $n$. If $f,g\colon[0,1]\to\mathbb R^2$ have equal starting points and equal terminal points, then

$$
H(s,t)=P_n\bigl((1-s)f(t)+sg(t)\bigr)
$$

is a homotopy from $P_n\circ f$ to $P_n\circ g$ relative to $\{0,1\}$. Continuity follows from continuity of the paths, scalar multiplication, addition and the quotient map. At $s=0$ and $s=1$ the formula gives the respective projected paths. At either parameter endpoint $t$, the two vectors agree, so their combination is the same vector for every $s$.

The concatenation of the segments of $a$ starts and ends at $(0,0)$, so take $g$ to be the constant path at that point. Its projection is the constant loop. The segment concatenation of $b$ starts at $(0,0)$ and ends at $(0,4)$, so take $g$ to be the straight segment with those endpoints. Its projection is the vertical meridian. Lean obtains the lifted endpoints from the starting vertex and the last entry of each list, then applies the interpolation homotopy.

### The meridian is nontrivial

Suppose the meridian were homotopic to the constant loop relative to $\{0,1\}$. Project this homotopy onto the second circle factor. Write $q\colon\mathbb R\to\mathbb R/4\mathbb Z$ for the quotient map, let $f$ be the second coordinate of the segment from $(0,0)$ to $(0,4)$, and let $g$ be the constant real path at zero. The projected homotopy runs from $q\circ f$ to $q\circ g$ and fixes the two endpoints.

The quotient $q$ is a covering map. The image of any open interval of length less than four is evenly covered by the disjoint translates of that interval by $4\mathbb Z$. The covering homotopy result used in Lean gives a homotopy relative to the endpoints between $f$ and $g$ because their projections have such a homotopy and $f(0)=g(0)=0$. To see this, lift the projected homotopy starting with $f$. Both lifted endpoints stay fixed because each moves continuously in a discrete fiber. The terminal path of the lifted homotopy then agrees with $g$ by uniqueness of path lifting from their common starting point.

The lifted homotopy gives $f(1)=g(1)$. The segment ends at height four and the constant path ends at zero, so this would give $4=0$ in $\mathbb R$. Lean rules out that equality with `norm_num`, proving that the meridian is nontrivial.

## Lean statements

- `OMA.S_mo_72124.Hamiltonian` gives the step, closure, distinctness and length conditions for a lattice walk. `OMA.S_mo_72124.HasWitness` packages the two Hamiltonian walks and the three relative homotopy assertions for some $n\ge 3$. `OMA.S_mo_72124.main` states `HasWitness`. [Lean statement](statement.lean)
- `OMA.Mo72124.firstWalk` and `OMA.Mo72124.secondWalk` give the lists $a$ and $b$. `OMA.Mo72124.projectedHomotopy` constructs the homotopy for planar paths with equal endpoints. `OMA.Mo72124.firstHomotopy` and `OMA.Mo72124.secondHomotopy` apply it to the two walks.
- `OMA.Mo72124.meridianNontrivial` uses the covering map result `IsCoveringMap.homotopicRel_iff_comp` to rule out a relative homotopy from the meridian to the constant loop. `OMA.solution` proves the type of `OMA.S_mo_72124.main` using $n=4$ and these witnesses. [Lean proof](proof.lean)
