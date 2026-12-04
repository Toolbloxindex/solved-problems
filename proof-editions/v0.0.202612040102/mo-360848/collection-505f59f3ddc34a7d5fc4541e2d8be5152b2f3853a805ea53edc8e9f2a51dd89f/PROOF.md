# Counting permutations that produce simple graphs from labeled stubs with prescribed vertex multiplicities and even ordinary or equal bipartite totals

## Source and exact scope

Matthieu Latapy asked how to compute or accurately estimate the probability of simplicity in the configuration model for a given degree sequence with even sum and $d_i\le n$. The problem also asks whether linear time and space suffice and asks for the analogous probability in the bipartite model with equal degree sums. [MathOverflow problem](https://mathoverflow.net/questions/360848)

Brendan McKay pointed out on 21 May 2020 that each simple graph with the prescribed degrees corresponds to the same number of configurations. His observation reduces the ordinary probability calculation to counting simple graphs when the total number of configurations is known. [McKay’s comment](https://mathoverflow.net/questions/360848#comment909402_360848)

A stub is a labeled half-edge assigned to a vertex. The ordinary model pairs labeled stubs uniformly, and the bipartite model matches the labeled stubs on the two sides by a uniform bijection. Latapy also suggested taking the fraction of multigraphs that are simple. In the labeled-stub models, each multigraph is weighted by the number of pairings or matchings that produce it. [Latapy’s comment](https://mathoverflow.net/questions/360848#comment909206_360848)

Start with any assignment of stubs in which the number at each vertex equals its prescribed nonnegative degree. In the ordinary model, put the stubs into an even number of slots arranged in indexed pairs. The theorem counts the arrangements that produce no loops or repeated edges. Each simple graph with those degrees contributes the same number of arrangements, obtained by assigning its edges to slot pairs, orienting them, and assigning stubs at each vertex. With equally many stubs on both bipartite sides, the theorem counts the matchings that produce no repeated left-right edges. Each simple bipartite graph contributes the product of the degree factorials on both sides.

These counting identities are a supporting result for the source problem. Dividing by the total numbers of permutations gives the simplicity probabilities in terms of the two simple graph counts. Evaluating those counts is a separate step, and the identities leave the question of linear time and space open. The upstream Lean repository supplies the statement credited to @DanielSiwecki at commit `bae13e702bc14de9952c312ffa14ae91d061e711`.

Write $[k]=\{0,\ldots,k-1\}$.

**Theorem.** For all nonnegative integers $n,m$, let $d:[n]\to\mathbb N$ and $v:S\to[n]$, where $S=[m]\times\{0,1\}$ indexes both the labeled stubs and the paired slots. Suppose $|v^{-1}(i)|=d_i$ for every $i\in[n]$. Let $G(d)$ count the symmetric Boolean matrices on $[n]\times[n]$ with zero diagonal and row sums $d_i$. A permutation $p$ of $S$ places stub $p(k,b)$ in slot $(k,b)$. Let $N(v)$ count those permutations for which each slot pair has distinct endpoint vertices $v(p(k,0))$ and $v(p(k,1))$, and different slot pairs give different unordered pairs of vertices. Then

$$
N(v)=G(d)\left(\prod_{i\in[n]}d_i!\right)2^m m!.
$$

For all nonnegative integers $n,r,m$, let $d:[n]\to\mathbb N$, $e:[r]\to\mathbb N$, $v:[m]\to[n]$, and $w:[m]\to[r]$. Suppose $|v^{-1}(i)|=d_i$ for every $i\in[n]$ and $|w^{-1}(j)|=e_j$ for every $j\in[r]$. Let $G(d,e)$ count the Boolean matrices on $[n]\times[r]$ with row sums $d_i$ and column sums $e_j$. Let $N(v,w)$ count the permutations $p$ of $[m]$ for which the endpoint pairs $(v(s),w(p(s)))$, for $s\in[m]$, are all distinct. Then

$$
N(v,w)=G(d,e)\left(\prod_{i\in[n]}d_i!\right)
                \left(\prod_{j\in[r]}e_j!\right).
$$

## Proof

### Counting by fibers

For a map between finite sets, its fiber at a value consists of the elements mapped to that value. Every element belongs to exactly one fiber, so the cardinality of the domain is the sum of the fiber sizes over the codomain. In particular, if every fiber has size $c$, the cardinality of the domain is $c$ times that of the codomain.

We also use the count of bijections that preserve labels. Suppose $f:X\to I$ and $g:Y\to I$ are maps between finite sets with $|f^{-1}(i)|=|g^{-1}(i)|=a_i$ for every label $i$. A bijection $h:X\to Y$ satisfying $g(h(x))=f(x)$ restricts to a bijection on each pair of corresponding fibers, since its inverse also preserves labels. Conversely, these fiberwise bijections assemble to one bijection of $X$ and $Y$. On each fiber, composing with the inverse of any fixed bijection identifies the choices with the permutations of an $a_i$-element set, of which there are $a_i!$. Thus the number of label-preserving bijections is $\prod_i a_i!$.

For a Boolean matrix $A$, let $E(A)$ be the set of ordered pairs at which $A$ has entry $1$. Write $\operatorname{row}$ and $\operatorname{col}$ for the coordinate maps on $E(A)$. The fiber of $\operatorname{row}$ at $i$ is in bijection with the columns having entry $1$ in row $i$, and the analogous fact holds for $\operatorname{col}$. An endpoint map $f$ defines a matrix whose $(i,j)$ entry is $1$ exactly when some argument $x$ has $f(x)=(i,j)$. If $f$ is injective, it is a bijection onto the true entries of its matrix. Conversely, if a bijection to $E(A)$ has ordered endpoints given by $f$, then $f$ is injective and its image matrix is $A$.

### Ordinary configurations

Let $\tau(k,b)=(k,1-b)$ be the flip exchanging the two slots of an indexed pair. For a permutation $p$ of $S$ define

$$
f_p(s)=(v(p(s)),v(p(\tau s))).
$$

Flipping $s$ reverses its ordered endpoints. A loop makes the two slots of one pair have the same image under $f_p$. A repeated unordered edge in distinct pairs makes some slot in one pair have the same image as some slot in the other, since both orders occur. Conversely, a collision between distinct slots in one pair implies a loop, and a collision between slots of distinct pairs implies a repeated unordered edge. Thus $p$ produces a simple graph exactly when $f_p$ is injective.

For such a $p$, its image matrix is symmetric by reversal and has zero diagonal by the absence of loops. The bijection from slots to true entries identifies the slots whose assigned stubs lie at vertex $i$ with the true entries in row $i$. Since $p$ is a permutation, there are $|v^{-1}(i)|=d_i$ such slots. The image matrix is therefore one of the matrices counted by $G(d)$.

Fix any matrix $A$ counted by $G(d)$. Let $\rho(i,j)=(j,i)$ on $E(A)$, which is well defined by symmetry. A permutation in the fiber over $A$ determines two bijections. The first is $q:S\to E(A)$ given by $f_p$, with $q(\tau s)=\rho(q(s))$. The second is $h=p\circ q^{-1}:E(A)\to S$, with $v(h(a))=\operatorname{row}(a)$ for every $a\in E(A)$. Conversely, given $q$ and $h$ with these properties, take $p=h\circ q$. For $q(s)=(i,j)$ the row of $q(s)$ is $i$ and the row of $q(\tau s)$ is $j$, so $f_p(s)=(i,j)$. The endpoint map then has image matrix $A$ and is injective. This recovers $q$ from $p$ and gives back $h=p\circ q^{-1}$, so the two constructions are inverse.

The row-size condition for $A$ and the stub hypothesis give corresponding fibers of size $d_i$ for $\operatorname{row}$ and $v$. Hence there are $\prod_i d_i!$ choices of $h$. The same equality of fiber sizes gives $|E(A)|=|S|=2m$. Since the diagonal vanishes, each pair of reverse entries consists of two distinct entries, with precisely one in the strict upper triangle. There are therefore $m$ upper-triangular true entries. To choose $q$, biject the $m$ indexed slot pairs with those $m$ representatives, and for each pair choose whether slot $0$ goes to the representative or its reverse. The image of slot $1$ is forced by reversal. Each choice gives a bijection because the pairs on both sides partition their sets, and a bijection commuting with the flips recovers the choice from the image of slot $0$ in every pair. This gives $m!2^m$ choices for $q$.

All matrices counted by $G(d)$ have this same fiber size. Multiplying it by $G(d)$ proves the first identity.

### Bipartite configurations

For a permutation $p$ of $[m]$, let $f_p(s)=(v(s),w(p(s)))$. The two sides of the graph are disjoint, and the absence of repeated edges is exactly injectivity of $f_p$. Its image matrix $A$ therefore comes with the bijection $q:[m]\to E(A)$ given by $f_p$. The coordinate equations say that $q$ preserves the labels $v$ and $\operatorname{row}$, and that $q\circ p^{-1}$ preserves the labels $w$ and $\operatorname{col}$. Their fiber sizes are $d_i$ and $e_j$ by the two stub hypotheses, so $A$ is counted by $G(d,e)$.

Fix any such matrix $A$. The fiber over $A$ corresponds to pairs of bijections $a,b:[m]\to E(A)$ with $\operatorname{row}(a(s))=v(s)$ and $\operatorname{col}(b(t))=w(t)$ for all $s,t\in[m]$. From a permutation in the fiber, take $a=q$ and $b=q\circ p^{-1}$. In the other direction take $p=b^{-1}\circ a$. Since $b(p(s))=a(s)$, the endpoints of $a(s)$ are $v(s)$ and $w(p(s))$. Thus the endpoint map is injective and has image matrix $A$. Recovering $q$ gives $a$ back, and $a\circ p^{-1}=b$ gives $b$ back. The two fiber-size hypotheses for the stubs and the corresponding row and column sums of $A$ give $\prod_i d_i!$ choices of $a$ and $\prod_j e_j!$ choices of $b$. Counting over the matrices proves the second identity.

There are $(2m)!$ ordinary slot permutations. Every pairing of the labeled stubs is represented by $2^m m!$ such permutations, since one can choose the order of its pairs and the order within each pair independently. A uniform slot permutation therefore induces a uniform pairing, and dividing $N(v)$ by $(2m)!$ gives the simplicity probability. In the bipartite model, each of the $m!$ permutations already specifies a single matching, so the probability is $N(v,w)/m!$. Enumerating the Boolean matrices with the stated dimensions and testing the defining conditions evaluates both graph counts.

## Lean statements

- `OMA.S_mo_360848.main` states the two counting identities. The declarations `Stub`, `ordinarySimple`, and `ordinaryGood` specify the ordinary stubs, simplicity test, and count of successful permutations. The declarations `ordinaryCount` and `bipCount` count the respective adjacency matrices, and `bipGood` counts the successful bipartite permutations. [Lean statement](statement.lean)
- In `OMA.P360848`, `cardAligned` counts label-preserving bijections by the product of factorials of the common fiber sizes, and `cardByFibers` counts a finite set from the constant sizes of the fibers of a map. The declarations `matrixEquiv` and `matrix_eq` relate an injective endpoint map and the true entries of its image matrix.
- The declarations `ordSimple_iff` and `bipSimple_iff` identify simplicity with injectivity of the respective endpoint maps. The maps `ordGraphOf` and `bipGraphOf` produce the degree-constrained matrices, and `ordFiberEquiv` and `bipFiberEquiv` describe the bijections parametrizing their fibers. The declaration `toggleDecompose` decomposes a bijection commuting with flips into a bijection of pairs and one orientation per pair, and `cardMatched` gives the resulting $2^m m!$ count.
- The declarations `ordinaryCounting` and `bipCounting` prove the individual identities, and `OMA.solution` combines them into the conjunction in `OMA.S_mo_360848.main`. [Lean proof](proof.lean)
