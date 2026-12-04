# A counterexample to the claim that every completely regular $T_1$ space has a Fan–Gottesman base

## Source and exact scope

Question 1 of Jakobian's MathOverflow problem asks whether every completely regular $T_1$ space has a Fan–Gottesman compactification. The formal statement comes from upstream repository commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement credited to @huddster2000). [MathOverflow problem](https://mathoverflow.net/questions/502009)

Here $T_{3.5}$ means completely regular and $T_1$. A Fan–Gottesman base is a topological basis $\mathcal B$ of open sets in $X$ that contains $\varnothing$ and $X$, is closed under finite intersections and under $U\mapsto X\setminus\overline U$, and satisfies the following interpolation condition. Whenever $V\in\mathcal B$ and $U$ is open with $\overline V\subseteq U$, there is $R\in\mathcal B$ with
$$
\overline V\subseteq R\subseteq\overline R\subseteq U.
$$

The source constructs a Fan–Gottesman compactification of a $T_3$ space from the maximal binding families of a Fan–Gottesman base. A compactification of this type requires such a base by definition. Since a $T_{3.5}$ space is $T_3$, having a Fan–Gottesman base is equivalent to having a Fan–Gottesman compactification. [MathOverflow problem](https://mathoverflow.net/questions/502009)

The product space below is completely regular and $T_1$, yet every topological basis for it fails the interpolation condition. The absence of a Fan–Gottesman base gives a negative answer to Question 1. The checked declaration concerns the base, and the conclusion about compactifications uses the source equivalence.

**Counterexample.** Give $\{0,1\}$ the discrete topology, give $C=\{0,1\}^{\mathbb{R}\times\mathbb{R}}$ the product topology, and let
$$
P=\{p\in C : \text{for every }i\in\mathbb{R}\text{ there exists }j\in\mathbb{R}\text{ with }p(i,j)=1\}
$$
have the subspace topology. Then $X=\mathbb{R}\times P$, with the product topology, is a $T_{3.5}$ space, and for every family $\mathcal B$ of subsets of $X$, $\mathcal B$ is not a Fan–Gottesman base of $X$.

## Proof

The real line and the discrete two-point space are completely regular and $T_1$. These properties pass to products and subspaces, so $X$ is $T_{3.5}$. Write $p[i\gets b]$ for the array obtained by replacing row $i$ of $p$ by $b$ and keeping the other rows. If $p\in P$ and $b$ takes the value $1$ somewhere, then $p[i\gets b]\in P$. For fixed $b$, this replacement is continuous as a function of $p$ because each output coordinate is constant or a coordinate projection. For fixed $p\in P$, the map $q\mapsto p[i\gets q(i,\cdot)]$ from $P$ to $P$ is continuous for the same reason. These coordinate tests give continuity into the cube by the product topology and into $P$ by the subspace topology.

### Finite coordinate prescriptions

If $(s,p)$ belongs to an open set $A\subseteq X$, there is a finite $D\subseteq\mathbb{R}\times\mathbb{R}$ such that $(s,q)\in A$ whenever $q\in P$ agrees with $p$ on $D$. Indeed, a product neighborhood inside $A$ gives an open neighborhood of $p$ in $P$ at the fixed first coordinate $s$. In the cube, every neighborhood contains a basic neighborhood restricting only finitely many coordinates, and agreement on those coordinates suffices.

Suppose that, for each $n\in\mathbb{N}$, we prescribe the values of an array $p_n\in C$ on a finite set $D_n$ of coordinates. The union of the $D_n$ and its projection onto the column indices are countable. Choose a real column $j_*$ outside that projection. Define $q_n$ by setting the entire column $j_*$ of $p_n$ to $1$ and keeping its other entries. This meets every prescription and puts all $q_n$ in
$$
K=\{q\in C : q(i,j_*)=1\text{ for every }i\in\mathbb{R}\}\subseteq P.
$$
The cube is compact by the product theorem for compact spaces. Each coordinate condition defining $K$ is closed, so $K$ is compact. For any ultrafilter $\mathcal U$ on $\mathbb{N}$, the image ultrafilter under $n\mapsto q_n$ contains $K$ and therefore converges to a point of $K$. Since the arrays and the limit lie in $P$, this also gives convergence along $\mathcal U$ in the subspace $P$. We use an ultrafilter extending the cofinite filter on $\mathbb{N}$, which exists by the ultrafilter extension theorem. Ordinary convergence of a sequence implies convergence along this ultrafilter because it contains every tail.

### Failure of interpolation

Let $V\subseteq X$ be nonempty and open, and assume its real projection is bounded above. Set $a=\sup\pi_1(V)$ and $d_n=1/(n+1)$ for $n\in\mathbb{N}$ starting at $0$. The first-coordinate projection $\pi_1(V)$ is nonempty and bounded above, so the supremum is real and is an upper bound. Since $d_n>0$, the defining property of the supremum gives $(s_n,p_n)\in V$ with $a-d_n<s_n\le a$. As $d_n\to 0$, these inequalities give $s_n\to a$.

Choose finite coordinate sets $D_n$ for $V$ at $(s_n,p_n)$ as above. With the chosen ultrafilter $\mathcal U$, the compactness argument gives $q_n\in P$ agreeing with $p_n$ on $D_n$ and converging along $\mathcal U$ to some $p\in P$. The projection of $\bigcup_n D_n$ onto the row indices is countable, so choose a real row $i$ outside it. For every row $b$ that takes the value $1$ somewhere, the points $(s_n,q_n[i\gets b])$ still meet the prescriptions for $V$. They converge along $\mathcal U$ to $(a,p[i\gets b])$ by continuity of row replacement and convergence of the two product coordinates. Every neighborhood of the limit contains a point of the sequence, since an ultrafilter is proper. Thus
$$
(a,p[i\gets b])\in\overline V
\qquad\text{for every such row }b.
$$

For each $n$, let $b_n$ be the row that takes value $1$ only at the real column $n$, and put $t_n=a+d_n$. Define the subset
$$
F=\{(t_n,p[i\gets b_n]):n\in\mathbb{N}\}\subseteq X.
$$
In $\mathbb{R}\times C$ this sequence converges to $(a,p[i\gets 0])$, where $0$ denotes the all-zero row. Indeed, $t_n\to a$, and at every fixed column $j$ the row entries $b_n(j)$ are eventually zero, since there is a natural number greater than $j$. All entries outside row $i$ are constant. The range of a convergent sequence together with its limit is compact, since an open set covering the limit covers all but finitely many sequence terms. The ambient product is Hausdorff, so this compact set is closed. Its intersection with $X$ is exactly $F$, since the limit has an all-zero row and hence lies outside $X$. Therefore $F$ is closed in $X$. The closed half-space of points with first coordinate at most $a$ contains $V$ and hence $\overline V$, while every point of $F$ has first coordinate greater than $a$. Thus $G=X\setminus F$ is open and contains $\overline V$.

Suppose there were an open $R$ with $\overline V\subseteq R$ and $\overline R\subseteq G$. Then $W=X\setminus\overline R$ is open and contains every point of $F$. For each $n$, take a finite coordinate set $E_n$ for $W$ at $(t_n,p[i\gets b_n])$. Apply the same compactness argument with the same ultrafilter to the values of $p[i\gets b_n]$ on $E_n$. It gives arrays $q'_n\in P$ satisfying those prescriptions and converging along $\mathcal U$ to $p'\in P$.

Set $y_n=(t_n,p[i\gets q'_n(i,\cdot)])$. At each prescribed coordinate in row $i$, the copied row agrees with $b_n$ by the prescription on $q'_n$. At every prescribed coordinate outside that row, $y_n$ uses the original value of $p$. Hence $y_n\in W$. The real coordinates tend to $a$ and the row-copying map is continuous, so along $\mathcal U$ the points $y_n$ converge to $y=(a,p[i\gets p'(i,\cdot)])$. All $y_n$ lie in the closed set $X\setminus R$, so $y\in X\setminus R$. But row $i$ of $p'$ takes value $1$ somewhere because $p'\in P$. The inclusion of the entire row family in $\overline V$ gives $y\in\overline V\subseteq R$, a contradiction.

### Excluding a Fan–Gottesman base

Suppose $X$ had a Fan–Gottesman base $\mathcal B$. The all-ones array belongs to $P$. Pairing it with $0$ gives a point in the open set of points with first coordinate less than $1$, since $0<1$ in $\mathbb{R}$. The basis property gives $V\in\mathcal B$ containing this point and contained in that open set. Thus $V$ is nonempty and open and its real projection is bounded above by $1$. For the open set $G$ just constructed, the interpolation condition would give $R\in\mathcal B$ with $\overline V\subseteq R$ and $\overline R\subseteq G$. Every basis member is open, so this contradicts the failure of interpolation. This proves the counterexample.

## Lean statements

- `OMA.S_mo_502009.IsFanGottesmanBase` defines the basis conditions, including interpolation for a basis member whose closure lies in an arbitrary open set. `OMA.S_mo_502009.main` is the affirmative universal statement targeted by the disproof. [Lean statement](statement.lean)
- In `OMA.FanGottesmanCounterexample`, `Cube`, `Punctured`, `Row`, and `Space` name the cube, the subspace with a $1$ in every row, the allowed replacement rows, and the witness space. `finite_coordinates` extracts finite prescriptions, while `union_coordinates_countable` and `outside_countable` justify finding unused columns and rows. `compact_face` gives arrays meeting the prescriptions and a limit in `Punctured` along the specified ultrafilter. [Lean proof](proof.lean)
- In the same namespace, `replaceRow`, `changeRow`, and `readRow` implement row replacement and extraction. `continuous_replaceRow`, `continuous_changeRow`, and `continuous_copyRow` give the continuity properties. `unitRow` defines the one-entry rows, and `tendsto_unitRow` proves their convergence to the all-zero row in the full row cube. `obstruction` defines the sequence used for $F$, and `isClosed_obstruction` proves its range is closed in the witness space whenever its sequence of real coordinates converges. [Lean proof](proof.lean)
- `OMA.FanGottesmanCounterexample.no_interpolation` constructs the open set $G$ for each nonempty open $V$ with real projection bounded above. `OMA.disproof` instantiates the universal hypothesis at the witness space, using the $T_{3.5}$ instance inherited from the products and subspace. It applies the obstruction to a basis member and proves the negation of the type of `OMA.S_mo_502009.main`. [Lean proof](proof.lean)
