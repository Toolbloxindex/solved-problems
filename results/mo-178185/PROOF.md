# A finite surjective morphism over a dense open with no finite extension

There is a scheme $S$ with a quasi-compact dense open $U$ and a finite surjective map $X\to U$ that is not the base change of any finite map to $S$.

## Construction

Let $R=\prod_{n\ge0}\mathbb Z/2^{n+1}\mathbb Z$. In this ring write $p=(2,2,\ldots)$ and let $e_n$ be the idempotent supported in coordinate $n$. In $A=\operatorname{Spec}R$, the open $C=\bigcup_n D(e_n)$ is disjoint from $D(p)$ because each $pe_n$ is nilpotent. Their union is dense. Indeed if a principal open $D(a)$ misses both, then each $a_n$ is nilpotent and hence divisible by $2$. Also $(pa)^k=0$ for some uniform $k$. Coordinatewise this gives $a_n^{2k}=0$, since $a_n^k$ is $2^k$ times another element. Thus $a$ is nilpotent and $D(a)$ is empty.

Glue two copies of $A$ along $C$. Let $S$ be the resulting scheme and take $U$ to be the union of the whole right chart and $D(p)$ in the left chart. These opens in $U$ are disjoint. They are quasi-compact, and density follows from the preceding description of the intersection with the left chart. Let $X$ be the disjoint union of $U$ and an extra copy of the right chart, mapping by the identity and the inclusion. Since the right chart is open and closed in $U$, this map is finite and surjective.

## Obstruction to extension

An extension would restrict on the left chart to $\operatorname{Spec}B$ for a finite $R$-algebra $B$. Over $D(p)$ the map is an isomorphism, so $B[1/p]\cong R[1/p]$ as $R$-algebras. For every $b\in B$, clearing denominators shows that some $p^k b$ belongs to the image of $R$. Finitely many module generators then give one exponent $N$ such that $p^N B$ lies in that image.

The affine open $D(e_N)$ is also in the right chart. Over this open the map has two copies of the base. Choose the function taking values zero and one on the two copies. This function on the inverse image of $D(e_N)$ is the restriction of some $b\in B$, since localization at an idempotent is surjective. By the uniform property, $p^N b$ comes from $R$. Its restrictions to the two copies must coincide. But they are zero and $2^N$ in $\mathbb Z/2^{N+1}\mathbb Z$, a contradiction.

[Source problem on MathOverflow](https://mathoverflow.net/questions/178185)
