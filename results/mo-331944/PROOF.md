# Averaged degree distributions of primary and secondary minimum spanning trees agree exactly when the primary tree has at most two vertices

## Source and exact scope

Manfred Weis’s MathOverflow problem asks which statistical properties of nontrivial edge-length distributions, at each vertex and across the graph, give the following equality. In a random complete symmetric weighted graph with a unique primary minimum spanning tree (MST), take the vertices of a given primary-tree degree and find a secondary MST on the complete weighted graph induced by those vertices. Its degree distribution should agree with that of the primary MST. [MathOverflow problem](https://mathoverflow.net/questions/331944)

Statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6).

The theorem is a supporting result for the source problem. It fixes the number of primary vertices and selects one primary degree class. At each outcome, a tree’s degree distribution is the law of the degree of a uniformly sampled vertex. The formal statement averages these laws using two probability measures on the same space, which may coincide. The selected class must be nonempty and the chosen secondary tree must be an MST for the restricted weights almost surely under the secondary measure. For example, the secondary measure may condition the primary measure on the class being nonempty when that event is measurable and has positive probability. Subject to the stated hypotheses, the formal statement allows arbitrary symmetric real weights and any choice of secondary MST.

Under those conditions, with a unique primary MST at every outcome and degree masses that are almost everywhere strongly measurable under their respective measures, the two averages assign the same probability to every degree exactly when the primary tree has one or two vertices. For a larger primary tree, the averaged secondary distribution has strictly smaller mean degree.

**Theorem.** For a simple graph $G$ on a finite vertex set $V$, write $C_j(G)=\{v\in V:\deg_G(v)=j\}$ and $p_G(j)=|C_j(G)|/|V|$, with mass zero if $V$ is empty, as in Lean’s convention for division by zero. For a real weight function $a$ on pairs of vertices, a minimum tree is a tree on $V$ that minimizes
$$
\operatorname{cost}_a(G)=\frac12\sum_{u,v\in V,\ u\sim_G v} a(u,v)
$$
over all trees on $V$. For symmetric weights this counts the weight of each undirected edge once.

Let $\Omega$ be any measurable space, let $\mu$ and $\nu$ be probability measures on it, and let $n,k\in\mathbb N$. Put $V=\{0,\ldots,n-1\}$, taken to be empty for $n=0$. Let $w_\omega(u,v)$ be real weights on pairs in $V$ for each $\omega\in\Omega$, with $w_\omega(u,v)=w_\omega(v,u)$ for all $\omega,u,v$. Let $T_\omega$ be a graph on $V$ and $S_\omega$ a graph on $C_k(T_\omega)$ for every $\omega$. Assume the following.

- At every $\omega$, $T_\omega$ is the unique minimum tree for $w_\omega$.
- For $\nu$-almost every $\omega$, $C_k(T_\omega)$ is nonempty and $S_\omega$ is a minimum tree for the weights $w_\omega$ restricted to that class.
- For each $j\in\mathbb N$, the functions $\omega\mapsto p_{T_\omega}(j)$ and $\omega\mapsto p_{S_\omega}(j)$ are almost everywhere strongly measurable with respect to $\mu$ and $\nu$, respectively.

Then
$$
\left(\forall j\in\mathbb N,\quad
\int_\Omega p_{T_\omega}(j)\,d\mu(\omega)
=
\int_\Omega p_{S_\omega}(j)\,d\nu(\omega)\right)
\quad\Longleftrightarrow\quad n\le 2.
$$

## Proof

### Tree degrees and their mean

A finite tree $G$ has $m\ge 1$ vertices and $m-1$ edges, by the finite-tree edge count from Mathlib. The handshaking lemma counts each edge at both endpoints, giving
$$
\sum_{v\in V(G)}\deg_G(v)=2(m-1).
$$
Every degree is at most $m-1$, since a vertex can be adjacent only to the other vertices of a simple graph. Thus for any integer $N\ge m$,
$$
\sum_{j=0}^{N-1} j\,p_G(j)
=\frac{1}{m}\sum_{v\in V(G)}\deg_G(v)
=2-\frac{2}{m}.
$$
The first equality groups the vertices by degree, with each vertex contributing its degree at exactly one index in the sum.

If $m>2$, no degree class can contain all the vertices. Indeed, if all vertices had degree $k$, the degree sum would be $mk=2(m-1)$. For $k\le 1$ we have $mk\le m<2(m-1)$, and for $k\ge 2$ we have $mk\ge 2m>2(m-1)$. Hence each degree class has size at most $m-1$.

### The obstruction above two vertices

Suppose $n>2$ and all the averaged degree masses agree. Each mass lies in $[0,1]$ because its numerator counts a subset of the vertex set, and the empty-set convention gives zero when necessary. The assumed almost everywhere strong measurability and the integrable constant bound $1$ on a probability space imply that each mass is integrable under its respective measure. We can therefore multiply each equality for $0\le j<n$ by $j$ and add. Linearity of integration for these finite sums gives
$$
\int_\Omega \sum_{j=0}^{n-1} j\,p_{T_\omega}(j)\,d\mu(\omega)
=
\int_\Omega \sum_{j=0}^{n-1} j\,p_{S_\omega}(j)\,d\nu(\omega).
$$

The primary minimum-tree hypothesis makes $T_\omega$ a tree on $n$ vertices at every outcome. The left integrand is therefore the constant $2-2/n$, which has the same integral under $\mu$. For $\nu$-almost every outcome, the secondary hypothesis makes $S_\omega$ a tree on $m_\omega=|C_k(T_\omega)|\ge 1$ vertices. The degree-class bound gives $m_\omega\le n-1$, so the right integrand satisfies
$$
\sum_{j=0}^{n-1} j\,p_{S_\omega}(j)=2-\frac{2}{m_\omega}
\ \le\ 2-\frac{2}{n-1}
\ <\ 2-\frac{2}{n}.
$$
The first bound uses $1\le m_\omega\le n-1$, and the strict gap uses $0<n-1<n$. Integrating the almost everywhere bound gives an upper bound of $2-2/(n-1)$ on the right, since $\nu$ is a probability measure. This contradicts the equality of the integrals.

### Equality on one or two vertices

Suppose $n\le 2$. The primary tree hypothesis and the fact that a probability space has at least one outcome imply $n\ge 1$. In a tree on one vertex, the degree bound forces degree zero. In a tree on two vertices, both degrees are at most one, and their sum is two, so both equal one. Thus in either case every primary vertex has degree $n-1$.

For $\nu$-almost every outcome, the nonempty class $C_k(T_\omega)$ contains a vertex of degree $k$, so $k=n-1$ there and the class contains all $n$ vertices. The secondary minimum-tree hypothesis then gives a tree on $n$ vertices, whose degrees likewise all equal $n-1$. For any $j$, the primary mass everywhere and the secondary mass $\nu$-almost everywhere equal the same constant, $1$ if $j=n-1$ and $0$ otherwise. Both integrals equal that constant because both measures have total mass one.

## Lean statements

- `OMA.S_mo_331944.degreeClass` selects the vertices of a specified degree, and `OMA.S_mo_331944.degreeMass` divides the size of that class by the number of vertices.
- `OMA.S_mo_331944.treeCost` halves the ordered sum of adjacent-pair weights, and `OMA.S_mo_331944.IsMinimumTree` requires a tree of least cost among all trees on its vertex set.
- `OMA.S_mo_331944.main` states the equivalence between equality of all averaged masses and the bound $n\le 2$. [Lean statement](statement.lean)
- `OMA.solution` proves that exact statement. Its private lemmas `treeDegreeSum`, `classCard_lt`, and `treeDegreeMoment` give the degree sum, the proper size bound for degree classes above two vertices, and the mean degree. The lemmas `smallTree_degree` and `smallTree_mass` give the degrees and masses at orders at most two, and `degreeMass_integrable` justifies integrating the masses. [Lean proof](proof.lean)
