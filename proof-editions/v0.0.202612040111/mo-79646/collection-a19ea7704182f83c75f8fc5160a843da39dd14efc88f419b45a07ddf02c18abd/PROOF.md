# Upper bounds on boundary-intersecting cells and lower bounds on contained cells for order polytopes of nonempty finite posets on closed axis-aligned $1/k$ grids with positive integer $k$

## Source and exact scope

Guy Adini’s problem asks how large the ratio of boundary-intersecting boxes to contained boxes can be for polytopes defined by comparisons $x_i\le x_j$ in the unit cube. It identifies the total-order case by name. [MathOverflow problem 79646](https://mathoverflow.net/questions/79646)

The upstream repository at commit `e74442e67de5bc7e672773b61b263c0303e3edb6` contains the statement credited to @marcusbuffett.

The supplied problem text leaves the box convention unspecified. The supporting result below uses closed, axis-aligned cells of side length $1/k$. For any positive integer $k$ and any nonempty finite partially ordered set indexing the coordinates, it caps the number of cells meeting the polytope’s topological boundary and guarantees a minimum number of cells lying wholly in the polytope.

For a nonnegative integer $s$, write $[s]=\{t\in\mathbb Z:0\le t<s\}$. For a finite partially ordered set $I$, put

$$
P(I)=\{x\in\mathbb R^I : 0\le x_i\le 1\text{ for every }i,\ 
x_i\le x_j\text{ whenever }i\le j\}.
$$

For each label $a:I\to[k]$, the corresponding closed cell is

$$
C_a=\prod_{i\in I}\left[\frac{a_i}{k},\frac{a_i+1}{k}\right].
$$

The boundary $\partial P(I)$ is taken in $\mathbb R^I$ with its product topology. Contact at any point of a closed cell counts as meeting the boundary, and a contained cell may touch the boundary.

**Theorem.** Let $I$ be a finite partially ordered set of cardinality $d+1$ for a nonnegative integer $d$, and let $k$ be a positive integer. The two cell counts satisfy

$$
\begin{aligned}
\bigl|\{a:I\to[k]: C_a\cap\partial P(I)\ne\varnothing\}\bigr|
&\le \bigl(2(d+1)+3(d+1)^2\bigr)k^d,\\
\left\lfloor\frac{k}{d+1}\right\rfloor^{d+1}
&\le \bigl|\{a:I\to[k]: C_a\subseteq P(I)\}\bigr|.
\end{aligned}
$$

With $n=d+1$, the contained-cell lower bound is zero for $k<n$ and positive for $k\ge n$. For $k\ge n$, dividing the two estimates gives the ratio upper bound $(2n+3n^2)k^{n-1}/\lfloor k/n\rfloor^n$. For $k\ge 2n$, we have $\lfloor k/n\rfloor\ge k/n-1\ge k/(2n)$, so this upper bound is $O(1/k)$ for fixed $n$, uniformly over the partial orders on $n$ coordinates.

## Proof

Write $n=d+1$.

### Equalities at boundary points

Each coordinate projection is continuous. The coordinate conditions defining $P(I)$ are inverse images of the closed interval $[0,1]$. Each order condition is a closed inequality between two continuous projections. Their intersection is closed, so every boundary point belongs to $P(I)$.

Let $U$ consist of the points satisfying $0<x_i<1$ for every $i$ and $x_i<x_j$ for every $i<j$. These are open conditions by continuity, and there are finitely many of them because $I$ is finite. Thus $U$ is open. It is contained in $P(I)$ because every $i\le j$ is either equality of indices or a strict comparison. Hence $U$ lies in the interior of $P(I)$. Any boundary point satisfies all the weak inequalities but is outside the interior, so it has $x_i=0$ or $x_i=1$ for some $i$, or $x_i=x_j$ for some $i<j$.

### Counting the boundary cells

If $x\in C_a$, then $a_i\le kx_i\le a_i+1$ for every $i$, since $k>0$. If $x_i=0$, then $a_i=0$. If $x_i=1$, then $k\le a_i+1$, and $a_i<k$ forces $a_i=k-1$. There are $2n$ classes of labels of this form, one for each coordinate and choice of endpoint.

If $x_i=x_j$ for $i<j$, the bounds on $kx_i$ and $kx_j$ give $a_i\le a_j+1$ and $a_j\le a_i+1$. Consequently the integer $z=a_j+1-a_i$ lies in $\{0,1,2\}$, and $a_i+z=a_j+1$. For the count, take a class of labels for each ordered pair $(i,j)$ and each of the three choices of $z$, with the conditions $i\ne j$ and $a_i+z=a_j+1$. This gives $3n^2$ classes including the empty ones for $i=j$. Every label of a cell meeting the boundary belongs to one of the classes counted here or to one of the endpoint classes.

In each endpoint class, the specified coordinate $a_i$ is fixed. In each nonempty class with an equation $a_i+z=a_j+1$, the coordinate $a_j$ determines $a_i$, and $j\ne i$. Thus in either case forgetting $a_i$ is injective on the class. The remaining $n-1=d$ coordinates have $k$ choices each, giving at most $k^d$ labels per class. The cardinality of a finite union is at most the sum of its class sizes, so the boundary count is at most $(2n+3n^2)k^d$.

### Constructing contained cells

For each $i\in I$, let $r_i=|\{q\in I:q<i\}|$. Since $i$ is outside its own strict predecessor set, $r_i<n$. If $i<j$, every strict predecessor of $i$ is also a strict predecessor of $j$ by transitivity, and $i$ itself is a strict predecessor of $j$. Therefore $r_i+1\le r_j$.

Set $m=\lfloor k/n\rfloor$. For each $f:I\to[m]$, assign the cell label

$$
a_i=r_i m+f(i).
$$

If $m=0$, there are no such functions because $I$ is nonempty, and the claimed lower bound is zero. For any such function, $f(i)+1\le m$, so

$$
0\le a_i,\qquad a_i+1\le (r_i+1)m\le nm\le k.
$$

This makes $a_i$ a valid label in $[k]$ and puts the entire cell in the unit cube. For $i<j$ we also have

$$
a_i+1\le (r_i+1)m\le r_jm\le a_j.
$$

Dividing by the positive $k$ shows that the upper endpoint of the $i$th interval is at most the lower endpoint of the $j$th. Every point of the cell therefore satisfies $x_i\le x_j$ for $i<j$, and the conditions with $i=j$ hold by reflexivity. It follows that $C_a\subseteq P(I)$.

The assignment is injective because the label determines $f(i)=a_i-r_i m$ for every $i$. There are $m^n$ choices of $f$, so at least $m^n$ cell labels satisfy the containment condition. This proves the second bound.

## Lean statements

- `OMA.S_mo_79646.polytope` and `OMA.S_mo_79646.cell` define the order polytope and the closed grid cells. `OMA.S_mo_79646.main` states the conjunction of the two bounds. [Lean statement](statement.lean)
- `OMA.Mo79646.orderPolytope_closed` proves closedness. `OMA.Mo79646.strictPolytope` defines the strict region, and `OMA.Mo79646.strictPolytope_open` and `OMA.Mo79646.strictPolytope_subset` show that it is open and contained in the order polytope. `OMA.Mo79646.frontier_equalities` gives the endpoint or comparison equalities at boundary points. [Lean proof](proof.lean)
- `OMA.Mo79646.ncard_of_coordinate` bounds a class by counting the labels after one coordinate is omitted. `OMA.Mo79646.ncard_iUnion_uniform` bounds the size of a finite union using a uniform bound for its classes. `OMA.Mo79646.boundary_cells` applies these counts to the boundary, and `OMA.Mo79646.contained_cells` counts contained cells using strict predecessor counts. `OMA.solution` proves the proposition stated by `OMA.S_mo_79646.main` by combining the two bounds. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/79646>) — Guy Adini  
Formal statement — credited to @marcusbuffett
