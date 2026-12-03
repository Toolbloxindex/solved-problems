# A profinite group with directly indecomposable open subgroups and a dense normal subgroup containing no nontrivial closed normal subgroup

## Source and exact scope

The [2012 MathOverflow problem](https://mathoverflow.net/questions/106312) asks for an infinite profinite group $G$ with a dense abstract normal subgroup $N$ containing no nontrivial closed normal subgroup of $G$. It also requires every open subgroup of $G$ to have no nontrivial abelian normal subgroup and to be directly indecomposable. Direct indecomposability here means that two complementary normal subgroups cannot both be nontrivial, where complementary means trivial intersection and generating the entire open subgroup.

**Theorem.** There exist an infinite profinite group $G$ and a dense normal subgroup $N$ meeting all these requirements.

## Proof

### The finite stages and the dense subgroup

Over $\mathbb F_2$, let $L_d$ consist of triples $(a,b,M)$ of two length-$d$ vectors and a $d\times d$ matrix, with multiplication
$$
(a,b,M)(a',b',M')=(a+a',b+b',M+M'+ab'^{\mathsf T}).
$$
Bilinearity of the cross term gives associativity. The identity has all coordinates zero, and the inverse is $(-a,-b,-M+ab^{\mathsf T})$. In particular the matrix-only triples form a central subgroup, and the commutator of $(a,0,0)$ and $(0,b,0)$ is $(0,0,ab^{\mathsf T})$, with the convention $[x,y]=xyx^{-1}y^{-1}$.

Start with $G_0=1$, and put $d_n=2^{n|G_n|}+1$ and $G_{n+1}=L_{d_n}^{G_n}\rtimes G_n$. The head group $G_n$ acts on functions on $G_n$ by left translation. In other words, $(f,h)(g,k)$ has head $hk$ and base at $t$ equal to $f(t)g(h^{-1}t)$. The projections to the heads are onto, since they have the sections with trivial base. Let $G$ be the set of compatible sequences in the product of the finite discrete groups. Compatibility at each stage is a closed condition, so $G$ is compact Hausdorff. Cylinder sets specifying finitely many levels are clopen and form a basis, making $G$ profinite. Each level map is onto, and the group sizes increase without bound because the new base groups are nontrivial. Thus $G$ is infinite.

For $m\ge0$, let $T_m$ consist of sequences with trivial base coordinates at every step from level $n$ to $n+1$ for $n\ge m$. This is closed, is stable under inverse, and increases with $m$. Let $B(m,r)$ be the set of products of $r$ conjugates of elements of $T_m$, using the identity singleton for $r=0$. Each $B(m,r)$ is compact, as the continuous image of a finite product of copies of $G$ and $T_m$. Their union over $m,r$ is a normal subgroup $N$: products can use the larger of the two cutoffs, inversion reverses the word and inverts its factors, and conjugation conjugates each factor. For any compatible sequence, retain its coordinates through level $m$ and then use the sections with trivial base at every later step. The result belongs to $T_m$, and these truncations converge to the original sequence. Hence $N$ is dense.

### Normal subgroups in open subgroups

At step $n$ any single-coordinate base element can be lifted to $G$ with all levels through $n$ trivial and with trivial bases above step $n$. An open subgroup $U$ contains all such lifts for sufficiently large $n$, because some cylinder neighborhood fixing finitely many initial levels at their identities lies in $U$.

Suppose $K$ is normal in $U$ and contains $b\ne1$. For any sufficiently large $n$, the head of $b$ at level $n+1$ is nontrivial, because once a projection is nontrivial no higher projection is trivial. Conjugation by a wreath-product element with head $h$ takes the base function $f$ to the function with value $g(t)f(h^{-1}t)g(t)^{-1}$ at $t$, where $g$ is its base. Thus for lifts $x,y$ supported at the same coordinate $j\in G_n$ with block values $s,t$, respectively, the commutator $[y,b]$ at level $n+1$ has support in $\{j,hj\}$ and value $t$ at $j$, because $hj\ne j$. Taking $[x,[y,b]]$ leaves only the block commutator $[s,t]$ at $j$. This element lies in $K$ by normality and is trivial through level $n$.

Given also $a\ne1$ in $U$, choose $n$ large enough that its head at level $n+1$ is nontrivial too. Use $s,t$ with nonzero outer product, for example vector entries all one in the left and right blocks. Conjugation by $a$ moves the resulting nontrivially supported single block to a different coordinate, so this element of $K$ does not commute with $a$. Taking $a=b$ rules out any nontrivial abelian normal $K$. Two complementary normal subgroups commute, since the commutator of one element of each belongs to their intersection. Taking $a$ in one and $b$ in the other rules out complementary nontrivial factors.

### No closed normal subgroup in $N$

At step $n$, for two different left-row indices $i,j$ and a column $k$, consider the subgroup of stage elements whose left-vector entries at $i,j$ agree at every coordinate of $G_n$. This is a subgroup because multiplication adds left entries after permuting coordinates and inversion negates them after a permutation. On it, the sum over $G_n$ of the differences $M_{ik}-M_{jk}$ of the base matrices is a homomorphism to $\mathbb F_2$. In multiplying, the cross term in the row difference vanishes because the two left entries are equal, and the permutation of coordinates leaves the sum unchanged. Denote the homomorphism by $\rho_{ijk}$.

If $n\ge m$ and $n\ge r$, project a word in $B(m,r)$ to level $n+1$. The patterns of left-vector entries in one row across the $r$ conjugators at all $|G_n|$ coordinates take at most $2^{r|G_n|}$ possible values. There are $d_n$ rows, so two rows $i\ne j$ have the same pattern. All the conjugators are in the equal-entry subgroup for these rows. The factors before conjugation have trivial bases since $n\ge m$, so they belong to the same subgroup and have row-test value zero. Conjugation within that subgroup preserves the value, and so the product has $\rho_{iji}=0$ for this pair.

Now let $K$ be a nontrivial closed normal subgroup of $G$ and choose a nonidentity member $b$. For every sufficiently large $n$ the double-commutator construction above, applied in $G$, gives elements of $K$ trivial through level $n$ and projecting to elementary diagonal matrices in the central block at the identity coordinate of $G_n$. Use $s,t$ given by the same coordinate unit vector to obtain each elementary diagonal matrix. Multiplying these elements gives $z\in K$, trivial through level $n$, with the identity matrix in that one block and zero elsewhere. Its $\rho_{iji}$ is $1$ for every $i\ne j$, since $M_{ii}=1$ and $M_{ji}=0$ at the chosen block. The finite sum and row count are checked in Lean. Therefore $z\notin B(m,r)$ whenever $n\ge\max(m,r)$.

For fixed $m,r$, the complement of $B(m,r)$ in $K$ is open and dense. For density, only a point $x\in K\cap B(m,r)$ needs consideration. At arbitrarily deep levels use the preceding construction to find $z\in K\setminus B(m,2r)$ trivial through those levels. Then $xz$ tends to $x$ along such choices and cannot belong to $B(m,r)$, because otherwise $z=x^{-1}(xz)$ would be a product of $2r$ allowed factors at cutoff $m$. As a nonempty compact Hausdorff space, $K$ is a Baire space. It has a point in the intersection of these countably many open dense complements, so it is not contained in $N$.

## Lean statements

OMA.S_mo_106312.main states the existence of the profinite group and normal subgroup, together with the two conditions on every open subgroup. OMA.solution proves the statement. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-106312/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-106312/proof.lean)
