# A criterion for uniform edge models and labeling formulas for random-cluster and matching sums

## Source and exact scope

Yaroslav Bulatov's MathOverflow problem asks for examples of graph polynomials given by sums over vertex labelings and asks when such a representation is possible. Each summand is a product of edge factors, with each factor depending on the labels at the two endpoints. The problem allows different functions on different edges, as in its example of a two-edge path. [MathOverflow problem](https://mathoverflow.net/questions/46708)

The Lean statement comes from the OMA repository at commit `ef7173b4423fb9883988745e598c41ca84451c7a` (statement credited to @romechenko). This theorem is a supporting result for the MathOverflow problem. Its criterion concerns a single finite label set and one symmetric real edge function shared by all edges of all graphs. The weighted matching formula supplies an example in the edge-dependent setting, with labels drawn from the individual vertices’ neighborhoods together with a no-choice label.

Write $[n]=\{0,\ldots,n-1\}$, with $[0]=\varnothing$. All graphs are finite, simple and undirected, with vertex set $[n]$. Each edge is indexed once, as a pair $(u,v)$ with $u<v$. Write $E(G)$ for the edge set, $K_1$ for the one-vertex graph, and $C_4$ for the cycle with consecutive vertices $0,1,2,3$ and closing edge $\{0,3\}$. Sums and products over empty sets are $0$ and $1$, respectively, and a zeroth power is $1$.

A graph parameter $f$ in the statement assigns a real value $f(G)$ to every such graph for every $n$. For a label count $m\in\mathbb N$, which can be zero, and a real kernel $W$ on $[m]\times[m]$, put
$$
Z_W(G)=\sum_{x:[n]\to[m]}\prod_{(u,v)\in E(G)} W(x(u),x(v)).
$$
A uniform edge model for $f$ consists of one $m$ and one symmetric $W$ such that $Z_W(G)=f(G)$ for every $n$ and $G$.

For an edge subset $A\subseteq E(G)$, let $k(A)$ count the connected components of the graph with vertex set $[n]$ and edge set $A$, including its isolated vertices. For real $q,v$, the random-cluster value is
$$
R_{q,v}(G)=\sum_{A\subseteq E(G)} q^{k(A)} v^{|A|}.
$$
For matchings, give each potential edge $e=(u,v)$ with $u<v$ a real weight $w_e$. At each vertex a local label is either no choice or the choice of one neighbor in $G$. On an edge $e$, the local factor is $w_e$ if its endpoints choose each other, $0$ if exactly one endpoint chooses the other, and $1$ if neither chooses the other.

For a uniform model, the value on the one-vertex graph must be a nonnegative integer and fixes the label count. The value on the four-cycle must be nonnegative and sets a common bound on the entries of the edge function. An exact shared model exists precisely when these conditions hold and bounded symmetric functions can approximate the parameter on every finite size range to the required accuracy. The approximating function may vary with the range, and the error tolerance shrinks as the range grows. For any real edge parameter, a random-cluster value has a uniform model exactly when its cluster parameter is a nonnegative integer, including zero. The explicit kernel adds the edge parameter when the endpoint labels agree. For arbitrary real edge weights, summing products of the local factors gives the weighted matching sum.

**Theorem.** The following four assertions hold.

1. For every real graph parameter $f$, a uniform edge model exists if and only if there is an $m\in\mathbb N$ with $f(K_1)=m$ and $f(C_4)\ge 0$ such that for every $N\in\mathbb N$ there is a symmetric real kernel $W_N$ on $[m]\times[m]$ satisfying
   $$
   |W_N(i,j)|\le \sqrt{\sqrt{f(C_4)}}\qquad(i,j\in[m])
   $$
   and
   $$
   |Z_{W_N}(G)-f(G)|\le \frac{1}{N+1}
   \qquad\text{for every }n\le N\text{ and every graph }G\text{ on }[n].
   $$
2. For every $n,m\in\mathbb N$, every $v\in\mathbb R$, and every graph $G$ on $[n]$, one has $R_{m,v}(G)=Z_W(G)$ with $W(i,j)=1+v\mathbf{1}_{i=j}$ for $i,j\in[m]$. Here $\mathbf{1}_{i=j}$ is $1$ for equal labels and $0$ otherwise.
3. For every $q,v\in\mathbb R$, the graph parameter $R_{q,v}$ has a uniform edge model if and only if $q=m$ for some $m\in\mathbb N$.
4. For every $n\in\mathbb N$, every graph $G$ on $[n]$, and every real weight assignment $w$ on the potential edges, the sum over all local labelings of the product of the local edge factors equals
   $$
   \sum_{\substack{A\subseteq E(G)\\ A\text{ a matching}}}\prod_{e\in A}w_e,
   $$
   where a matching is a set of edges with pairwise disjoint endpoints.

## Proof

### The uniform edge model criterion

On $K_1$ the product in $Z_W$ is empty and there are $m$ labelings, so $Z_W(K_1)=m$.

For the edge set of $C_4$, Lean splits into all $16$ pairs $(u,v)\in[4]^2$. The edge index requires $u<v$, which rules out ten pairs. On the six remaining pairs, adjacency means that one of the two differences $u-v$ and $v-u$ is $1$ modulo $4$. The check finds the edges $(0,1),(1,2),(2,3),(0,3)$ and finds $(0,2),(1,3)$ nonadjacent. Lean checks the endpoint order of each listed edge and checks that each of the first three edges is absent from the list of edges that follow it. Thus the product has one factor for each of the four edges.

Fix the labels $a,c$ at vertices $0,2$, and write $b,d$ for the labels at vertices $1,3$. Lean reindexes the sum over labelings by the tuple $(a,c,b,d)$, checking that reconstruction recovers the label at each of the four vertex indices. By symmetry of $W$, the factors involving vertex $1$ give $W(a,b)W(c,b)$, and those involving vertex $3$ give $W(a,d)W(c,d)$. Summing independently over $b$ and $d$ gives
$$
Z_W(C_4)=\sum_{a,c\in[m]}\left(\sum_{b\in[m]}W(a,b)W(c,b)\right)^2\ge 0.
$$
For $i,j\in[m]$, the summand with $a=c=i$ bounds the fourth power of the entry as follows.
$$
|W(i,j)|^4\le \left(\sum_{b\in[m]}W(i,b)^2\right)^2\le Z_W(C_4).
$$
The first inequality follows by squaring the inequality between the nonnegative term $W(i,j)^2$ and the sum of squares. The second follows because the whole sum for $C_4$ consists of nonnegative terms. Taking two nonnegative square roots gives the entry bound. When $m=0$ there are no entries to bound. If $W$ represents $f$ exactly, the evaluations on $K_1$ and $C_4$ give the claimed conditions on $f$. Taking $W_N=W$ at each $N$ gives zero approximation error.

Conversely, fix the $m$ from the approximation hypothesis and choose one $W_N$ for each $N$. Put $B=\sqrt{\sqrt{f(C_4)}}$. Every matrix lies in the product of $m^2$ copies of the closed bounded interval $[-B,B]$. This is a compact metrizable space by finite-product compactness and compactness of closed bounded real intervals. When $m=0$ the product is a singleton. Sequential compactness gives a subsequence $W_{N_j}$ converging to a matrix $U$ in the box, with $N_j$ strictly increasing. Coordinate evaluation is continuous, so the equality $W_{N_j}(i,k)=W_{N_j}(k,i)$ for every pair of labels passes to the limit. Thus $U$ is symmetric.

For any fixed graph $G$ on $[n]$, the function $W\mapsto Z_W(G)$ is continuous because each coordinate is continuous and the formula takes finite products and sums. Since $N_j\to\infty$, eventually $N_j\ge n$ and the approximation hypothesis bounds the absolute error for $G$ by $1/(N_j+1)$. The absolute errors converge to $|Z_U(G)-f(G)|$ by continuity, and the bounds tend to zero. Passing to the limit in the inequality gives $Z_U(G)=f(G)$. The same subsequence was chosen before fixing $G$, so $U$ represents $f$ on every graph.

### The random-cluster formula and its uniform label counts

Fix $n,m,v,G$ as in assertion 2. At a fixed labeling $x$, expand the edge product with kernel $1+v\mathbf{1}_{i=j}$ by choosing the second term on a subset $A\subseteq E(G)$ and the term $1$ on its complement. Interchange the finite sums over labelings and edge subsets. The contribution for $A$ is
$$
\sum_{x:[n]\to[m]}\prod_{(u,z)\in A}v\mathbf{1}_{x(u)=x(z)}.
$$
For a labeling that agrees across every selected edge, the product is $v^{|A|}$. Every other labeling gives zero because some selected edge has unequal labels.

Equality across selected edges propagates along walks in the spanning graph with edge set $A$, by induction on the walk length. Thus each eligible labeling assigns a single label to each connected component. Conversely, an assignment of labels to components gives an eligible labeling on the vertices, because the two endpoints of a selected edge lie in the same component. These constructions are inverse since every component has a vertex representative. There are $m^{k(A)}$ such assignments, by one independent choice per component. This count includes the empty assignment when there are no components. The contribution for $A$ is therefore $m^{k(A)}v^{|A|}$. Summing over $A$ proves assertion 2.

For real $q,v$, the only edge subset of $K_1$ is empty and its spanning graph has one component, so $R_{q,v}(K_1)=q$. A uniform model with $m$ labels would give $Z_W(K_1)=m$, forcing $q=m$. If $q=m\in\mathbb N$, the kernel from assertion 2 is symmetric because equality of labels is symmetric, and the formula holds for all graphs with this same kernel. This proves assertion 3.

### The weighted matching formula

Call a local labeling coherent if every choice of a neighbor is reciprocated. Each choice is along an edge of $G$, so a labeling that fails coherence has an edge with exactly one endpoint choosing the other. Its product has a zero factor. For a coherent labeling $x$, let $A(x)$ be the set of edges on which the endpoints choose each other. Every factor outside $A(x)$ is $1$, and the product is $\prod_{e\in A(x)}w_e$.

For a coherent labeling, a vertex points to a given neighbor exactly when the two are adjacent in the spanning graph with edge set $A(x)$. Each vertex can point to at most one neighbor, so each vertex has at most one neighbor in that spanning graph. Distinct edges at a shared vertex would have distinct other endpoints because each undirected edge is indexed only once. Conversely, disjoint edges give each vertex at most one neighbor. Thus the uniqueness of the chosen neighbor makes $A(x)$ a matching. It determines $x$ uniquely, since at each vertex the label is the unique neighbor in this spanning graph if one exists, and no choice otherwise.

Conversely, given a matching $A\subseteq E(G)$, label every vertex incident to an edge of $A$ by its partner on that edge. The partner is unique by disjointness and is a valid neighbor in $G$ because $A\subseteq E(G)$. Give the remaining vertices the label for no choice. By symmetry of the partner relation the labeling is coherent, and the mutual choices recover precisely $A$. This gives a bijection from coherent labelings to matchings. Discarding the zero terms and reindexing along this bijection proves assertion 4, including for weights that are zero or negative.

## Lean statements

- `OMA.S_mo_46708.main` states the conjunction of the four assertions. `OMA.solution` proves that exact type by assembling the four results below.
- `Mo46708.uniform_iff` gives the bounded approximation criterion. Its ingredients include `Mo46708.spin_one_bot` for the one-vertex count, `Mo46708.cycle_edges` for the edge set of $C_4$, `Mo46708.cycle_square` for the sum of squares, `Mo46708.cycle_nonneg` and `Mo46708.cycle_bound` for its consequences, and `Mo46708.continuous_spin` for continuity in the kernel.
- `Mo46708.cluster_eq_spin` gives the random-cluster expansion at a natural-number label count. `Mo46708.componentLabels` gives the bijection with component assignments, and `Mo46708.cluster_sum` evaluates the contribution of an edge subset. `Mo46708.cluster_uniform_iff` characterizes the admissible real cluster parameters, using the one-vertex evaluation `Mo46708.cluster_one_bot`.
- `Mo46708.matching_eq_spin` gives the matching formula. `Mo46708.disjoint_iff_functional` characterizes disjoint edges by uniqueness of neighbors in the spanning graph. `Mo46708.points_iff_spanning` identifies the choices of a coherent labeling with adjacency in its mutual-edge graph. `Mo46708.mutual_disjoint` and `Mo46708.labels_of_matching` establish the two directions of the correspondence, and `Mo46708.matching_term` gives the contribution of each labeling.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
