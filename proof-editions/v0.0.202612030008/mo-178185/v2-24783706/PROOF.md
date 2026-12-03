# A finite surjection over a quasi-compact dense open with no extension as a finite morphism

## Source and exact scope

The [2014 MathOverflow problem](https://mathoverflow.net/questions/178185) asks whether a finite surjection over a quasi-compact dense open subscheme is the restriction of some finite morphism to the whole scheme. The checked statement quantifies over arbitrary schemes. The restriction is the fiber product with the open immersion, and the required isomorphism is over the open subscheme.

**Counterexample.** There exist a scheme $S$, a quasi-compact dense open $U\subset S$ and a finite surjection $X\to U$ for which no finite morphism $Y\to S$ has base change isomorphic over $U$ to $X\to U$.

## Proof

Let $R=\prod_{n\ge0}\mathbb Z/2^{n+1}\mathbb Z$, put $p=(2,2,\ldots)$ and let $e_n$ be the idempotent equal to one only in component $n$. In $A=\operatorname{Spec}R$, use the open $C=\bigcup_nD(e_n)$, disjoint from $D(p)$ because each $pe_n$ is nilpotent. Their union is dense. Indeed, if $D(a)$ misses $C$, every component $a_n$ is nilpotent, since $D(ae_n)$ is empty. Hence every $a_n$ is a multiple of $2$. If $D(a)$ also misses $D(p)$, then $(pa)^k=0$ for some $k$. Writing $a_n=2b_n$ gives $a_n^{2k}=b_n^k\,2^k a_n^k=0$ for every $n$. This common power vanishes in $R$, so $D(a)$ is empty. The principal opens form a basis, proving density.

Glue two copies of $A$ along $C$ by the identity. In the resulting scheme $S$ let $U$ consist of the right chart and $D(p)$ in the left chart. The two opens are disjoint, since their chart overlaps lie in $C$. Both are affine, hence quasi-compact, and $U$ meets the left chart in the dense set $C\cup D(p)$ while containing the whole right chart. Thus $U$ is quasi-compact and dense. Let $X$ be the disjoint union of $U$ and an extra right chart, mapped by identity on $U$ and the inclusion on the extra copy. On the right component of $U$ the map is two copies of the identity, a finite surjection, and on the left component it is the identity. Finiteness is local on the target, so $X\to U$ is finite and surjective.

Suppose it extends to a finite $Y\to S$. On the left chart write the preimage as $\operatorname{Spec}B$ for a finite $R$-algebra $B$. Over $D(p)$ the map is an isomorphism, so $R[1/p]\to B[1/p]$ is an isomorphism. For any one of a finite set of $R$-module generators $b$ of $B$, surjectivity after localization gives $p^m b$ in the image of $R$ for some $m$: first clear the expression's denominators, and then multiply by a further power to remove any equality that only holds in the localization. Taking the maximum over those generators gives an exponent $N$ with $p^N B$ contained in the image of $R$.

The open $D(e_N)$ is in the overlap $C$, so over it there are two base copies in the alleged extension. On its preimage take the section equal to zero on one copy and one on the other. It lifts to a section $b\in B$, because the ring map $B\to B[1/e_N]$ is onto for an idempotent. As $p^N b$ comes from $R$, its restrictions to the two copies must agree. Those restrictions are zero and the class of $2^N$ in $\mathbb Z/2^{N+1}\mathbb Z$. Lean checks that $2^{N+1}$ does not divide $2^N$. This contradiction rules out the finite extension.

## Lean statements

OMA.S_mo_178185.main states the proposed finite extension for every finite surjection over a quasi-compact dense open. OMA.disproof proves its negation. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-178185/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-178185/proof.lean)
