# Closed specializations can stop at any prescribed codimension

For each integer $n\ge0$, there is an irreducible scheme in which all points of codimension at most $n$ have a closed specialization, but some point of codimension $n+1$ has none.

## A scheme with an endless chain of specializations

Use the lexicographically ordered group of integer sequences indexed by the natural numbers, ordered by the first differing coordinate. Write $e_i$ for the sequence with one in coordinate $i$ and zeros elsewhere. In the Hahn series field over $\mathbb Q$ with this value group, let $A$ be the valuation ring and let $u_i$ be the monomial of value $e_i$. For each $k\ge0$, let $P_k$ consist of zero and the elements whose value exceeds $m e_k$ for every natural number $m$. This is a prime ideal: the set is closed under addition and multiplication by ring elements, and a product of two elements bounded in value by some multiples of $e_k$ is still bounded by a multiple of $e_k$.

We have $u_i\in P_k$ exactly for $i<k$. For any prime $P$ omitting some $u_i$, let $k$ be the first omitted index. A nonzero nonunit value with first positive coordinate $i$ lies above $e_i$ after multiplication by two and below a suitable multiple of $e_i$. Divisibility in a valuation ring and primality then show that an element with such a value belongs to $P$ exactly when $u_i$ does. All $u_i$ with $i>k$ are omitted as well, because $u_i$ divides $u_k$. Thus $P=P_k$. In particular $P_0=(0)$ and the principal open $D(u_k)$ consists of $P_0,\ldots,P_k$.

Let $U=\bigcup_k D(u_k)$. Its points form the increasing chain $P_0\subset P_1\subset\cdots$, and every point has a strict specialization in $U$. It has no closed points.

## Gluing in a finite branch

Glue $U$ to a separate copy of $D(u_{n+1})$ along their common open $D(u_n)$ by the identity. The resulting scheme is irreducible because the two charts share their generic point. Its points form a common chain through $P_n$. After that chain one branch continues as the infinite chain of $U$, and the other ends at the new copy of $P_{n+1}$. This endpoint is closed. No point of the infinite branch beyond $P_n$ specializes to the endpoint, since the finite chart is an open neighborhood of the endpoint that omits that point.

Each $P_i$ on either branch has codimension $i$. Its proper generalizations are exactly its predecessors in the chart containing it, and an open containing a point contains all of its generalizations. Consequently all points through codimension $n$ specialize to the closed endpoint. The point $P_{n+1}$ on the infinite branch has only later points of that branch as strict specializations, none of which is closed.

[Source problem on MathOverflow](https://mathoverflow.net/questions/328311)
