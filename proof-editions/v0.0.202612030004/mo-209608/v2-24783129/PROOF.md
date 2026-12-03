# The Hilbert cube gives a counterexample to homeomorphism of pointwise and weak function spaces

## Source and exact scope

The 2015 MathOverflow problem compares two topologies on the space $E=C(K,\mathbb R)$, where $K=[0,1]^{\mathbb N}$ has the product topology. The pointwise topology is induced by evaluation at all $x\in K$. The weak topology is induced by all continuous linear functionals for the supremum norm on $E$. The claim concerns homeomorphisms of topological spaces. [MathOverflow 209608](https://mathoverflow.net/questions/209608)

**Counterexample.** There is no homeomorphism from $E$ with the pointwise topology to $E$ with the weak topology.

## Proof

Suppose $F$ is such a homeomorphism and write $E^*$ for the normed dual. For each $\ell\in E^*$, the function $g\mapsto \ell(Fg-F0)$ is continuous in the pointwise topology.

### A uniform finite set of tests

For $n,j\ge0$, let $S_{n,j}\subseteq E^*$ consist of the $\ell$ for which some tuple $(x_1,\ldots,x_n)\in K^n$ has the property
$$
\bigl(|g(x_i)|<1/(j+1)\text{ for every }i\bigr)
\ \Longrightarrow\ |\ell(Fg-F0)|\le 1
\qquad(g\in E).
$$
For each fixed $g$, failure of this implication is open in the product of the normed dual with $K^n$, by continuity of the evaluations in that product. Hence the set of valid pairs of functionals and tuples is closed. Its projection to $E^*$ is closed because $K^n$ is compact. These sets cover the dual: continuity at zero of the function associated to $\ell$ bounds it by one on a pointwise neighborhood, which contains a neighborhood defined by finitely many evaluations at a common positive threshold. A sufficiently large $j$ gives a smaller threshold of the required form.

The dual is complete, so by the Baire category theorem one $S_{n,j}$ contains a norm ball of radius $r>0$ about $\ell_0$. Put $a=r/2$, $\delta=1/(j+1)$, $k=2n$ and $H=2/a$. For each $\ell$ of norm at most one, choose the witnessing tuples for $\ell_0$ and $\ell_0+a\ell$ and use their concatenation $(x_1,\ldots,x_k)$. If $|g(x_i)|<\delta$ at these points, subtracting the two bounds gives
$$
|\ell(Fg-F0)|\le H. \tag{1}
$$

### Prescriptions on disjoint finite sets of large values

Every weak neighborhood of $F0$ contains $F0+tu$ for all $t\in\mathbb R$ and some $u\ne0$. Indeed a basic weak neighborhood depends on finitely many linear functionals, and their common kernel is nonzero. The space $E$ is infinite-dimensional since the coordinate functions $x\mapsto x_i$ are linearly independent, as tested on cube points with one coordinate equal to one and the others zero. Hence the neighborhood is unbounded in norm about $F0$.

Set $\eta=\delta/2$ and $B=4^{k+1}H$. For any finite set of points of $K$, the image under $F$ of the neighborhood $|g|<\eta$ at those points is a weak neighborhood of $F0$. We can therefore find such a $g$ with $\|Fg-F0\|>B$. A norm-one Hahn–Banach functional taking the value $\|Fg-F0\|$ on $Fg-F0$ gives a pointwise neighborhood of $g$ where the same strict norm inequality holds. There is a finite set $P$ of evaluation points such that every function agreeing with $g$ on $P$ belongs to that neighborhood.

Choose $k+1$ pairs $(g_i,P_i)$ in succession, each time imposing $|g_i|<\eta$ at all previously chosen evaluation points. The finite sets $T_i=\{x\in P_i:|g_i(x)|\ge\eta\}$ are therefore pairwise disjoint. Since $K$ is compact Hausdorff, for each $i$ there is a continuous $b_i:K\to[0,1]$ equal to one on $T_i$ and zero on the union of the other $T_j$. Set
$$
w_i(x)=\max\Bigl(2b_i(x)-\sum_j b_j(x),0\Bigr).
$$
It equals one on $T_i$, and at most one $w_i(x)$ can be positive, since two positive values would give $b_i(x)+b_j(x)>\sum_l b_l(x)$. Clip $g_i$ to the interval $[-\eta,\eta]$ to obtain $c_i$, and set $h_i=c_i+w_i(g_i-c_i)$. At points in $T_i$ we have $h_i=g_i$ because $w_i=1$. At the other points of $P_i$ the clipping leaves $g_i$ unchanged, so $h_i=g_i$ there as well. In particular $\|Fh_i-F0\|>B$. The sets where $|h_i|>\eta$ are pairwise disjoint because such a point must satisfy $w_i>0$.

### A single functional gives the contradiction

For any $m$ vectors $v_i$ in $E$, there is a functional $\ell$ of norm at most one with $|\ell(v_i)|\ge4^{-m}\|v_i\|$ for each $i$. Use the zero functional for the empty list. If $\ell_0$ works for $m$ vectors with $d=4^{-m}$, take a norm-one functional $M$ attaining the norm on the new vector and put $\ell=\ell_0/2\pm(d/4)M$, choosing the sign so the contributions on that vector have the same sign. The norm is at most $1/2+d/4\le1$. The lower bound on the new vector is $(d/4)$ times its norm. On each earlier vector the reverse triangle inequality gives the same bound, since $d/2-d/4=d/4$. The case of a zero new vector imposes no extra bound.

Apply this to $Fh_i-F0$ for the $k+1$ indices. It gives a single $\ell$ for which every $|\ell(Fh_i-F0)|$ exceeds $H$. By (1), each $h_i$ must have $|h_i(x_j)|\ge\delta$ at some point of the same $k$-tuple. Since $\delta>\eta$, the disjointness of the large-value sets forces these tuple indices to be distinct. There can be no injection from $k+1$ indices into $k$ indices, completing the contradiction.

## Lean statements

`OMA.S_mo_209608.main` proposes existence of the homeomorphism. `OMA.cubeUniform209608` proves (1), `OMA.cubeWeakUnbounded209608` proves weak neighborhood unboundedness, `OMA.cubeSamples209608` and `OMA.cubeRealize209608` give the finite prescriptions and their realization, and `OMA.cubeSimultaneous209608` supplies the single functional. `OMA.disproof` negates `main`. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-209608/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-209608/proof.lean)
