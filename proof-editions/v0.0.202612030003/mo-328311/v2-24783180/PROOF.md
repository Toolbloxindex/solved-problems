# An irreducible scheme where closed specializations stop at a prescribed codimension

## Source and exact scope

The [2019 MathOverflow problem](https://mathoverflow.net/questions/328311) asks whether every point of codimension at most $n$ can have a closed specialization while some point of codimension $n+1$ has none. A specialization of $x$ is a point in the closure of $\{x\}$. The codimension of $x$ is the coheight of its closure in the inclusion order on irreducible closed subsets, so it counts the maximum length of a strict chain upward from that closure when the length is finite.

**Theorem.** For every integer $n\ge0$ there is an irreducible scheme in which all points of codimension at most $n$ have a closed specialization and some point of codimension $n+1$ has no closed specialization.

## Proof

Let $G=\mathbb Z^{\mathbb N}$ with lexicographic order, comparing at the first differing coordinate. Write $e_i$ for the unit vector at index $i$. Use the Hahn series field with coefficients in $\mathbb Q$ and exponents in $G$. Its valuation $v$ is the least exponent in a nonzero series and is $\infty$ at zero. Let $A$ be the valuation ring of elements of nonnegative value and $u_i$ the monomial of value $e_i$.

For $k\ge0$ define $P_k=\{x\in A:v(x)>m e_k\text{ for every }m\ge0\}$. This contains zero and excludes one. It is an ideal because $v(x+y)\ge\min(v(x),v(y))$ and multiplication by any element of $A$ adds a nonnegative value. It is prime: if $v(x)\le m e_k$ and $v(y)\le l e_k$, then $v(xy)\le(m+l)e_k$. For $i<k$, the first nonzero coordinate of $e_i$ occurs earlier than that of any positive multiple of $e_k$, so $u_i\in P_k$. For $i\ge k$, $v(u_i)\le e_k$, so $u_i\notin P_k$.

To classify the primes on the principal opens $D(u_k)$, suppose a prime $P$ omits some $u_i$, and let $k$ be the first omitted index. For $i>k$, $u_i$ divides $u_k$ since $v(u_i)<v(u_k)$, so $u_i$ is also omitted. Every nonzero nonunit $x$ has strictly positive value with some first nonzero coordinate $i$ that is a positive integer. Its value is at most $m e_i$ for sufficiently large $m$ and $e_i\le 2v(x)$. Thus $x$ divides $u_i^m$ and $u_i$ divides $x^2$. Primality gives $x\in P$ exactly when $u_i\in P$. Units are omitted, and the same membership test characterizes $P_k$ by comparing first coordinates. Hence $P=P_k$. In particular $P_0=(0)$ and $D(u_j)$ consists precisely of $P_0,\dots,P_j$, ordered by inclusion of primes. The inclusions are strict as witnessed by the $u_i$.

Set $U=\bigcup_{j\ge0}D(u_j)$. Its points form an infinite chain with no closed point, since each $P_j$ has a strict specialization $P_{j+1}$. Glue $U$ to a separate copy of $D(u_{n+1})$ along $D(u_n)$ using the identity. Both charts have the same generic point $P_0$ under gluing. Its closure contains both charts, so the glued scheme is irreducible. The common initial chain is $P_0,\dots,P_n$. The only new point is a copy $z$ of $P_{n+1}$ from the finite chart. It is closed there, and its singleton has empty intersection with $U$, so it is closed in the glued scheme.

A point's generalizations all lie in any open chart containing it. Within the charts each point with index $i$ has exactly the strict predecessors with indices $0,\dots,i-1$. The same holds for $z$ with index $n+1$. Every irreducible closed subset of a scheme has a unique generic point, and inclusion of closures corresponds to generalization of their generic points. Thus the codimensions are exactly the indicated indices. Each point of index at most $n$ specializes to $z$ in the finite chart. The point $P_{n+1}$ of $U$ does not specialize to $z$, since the finite chart is an open neighborhood of $z$ omitting that point. All possible closed points other than $z$ would belong to $U$, where every point has a strict specialization. This gives the required point without a closed specialization.

## Lean statements

OMA.S_mo_328311.main states the existence of the scheme for every natural number $n$ with the described codimension conditions. OMA.solution proves the statement. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-328311/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-328311/proof.lean)
