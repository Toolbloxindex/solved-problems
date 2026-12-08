# Proofs

## Introduction
Promotion rotates the content of a type-$A$ crystal and intertwines successive classical colors. On a rectangular tableau crystal, Schützenberger promotion defines the usual affine extension. Bandlow, Schilling and Thiéry proved that an irreducible crystal admits promotion exactly when its shape is rectangular. They also proved that a tensor product of two rectangular crystals in rank at least two has a unique connected promotion up to isomorphism. The final sentence of their Conjecture 1.4 asserts that a tensor product admits a connected promotion exactly when all its factors are rectangular, and that this promotion is unique up to isomorphism. Proposition 3.2 already settles the one-factor case of Theorem 2, and §5.2 gives finite checks for connected promotion [the original article](https://doi.org/10.1007/s10801-009-0182-3).
Their rank induction for two rectangles uses saturated subgraphs [§4.1 and Proposition 4.8](https://arxiv.org/pdf/0806.3131v2). Here we keep the shapes and use a disjoint union. The new nonexistence range allows any positive number of single-row factors within the width bound.

Write $B^{[q]}(\lambda)$ for the semistandard tableau crystal of shape $\lambda$ on $1,\ldots,q$, and put $X_q=\bigotimes_i B^{[q]}(\lambda_i)$ for a fixed list of shapes.

**alphabet reduction.**
Let $q\ge m\ge3$ and suppose every $\lambda_i$ has at most $m$ rows. If $X_q$ admits a promotion, the disjoint union of $m$ copies of $X_m$ admits one. The induced promotion cyclically permutes the copies.

**nonexistence.**
Let $n\ge2$, $k\ge0$, $a>b\ge1$, and $s_1,\ldots,s_k\ge1$. If $\sum_{i=1}^{k}s_i<a-b$, then the type-$A_n$ crystal

$$
B^{[n+1]}(a,b)\otimes B^{[n+1]}(s_1)\otimes\cdots\otimes B^{[n+1]}(s_k)
$$

admits no promotion operator. In particular it admits no connected promotion. All orders of these factors satisfy the same conclusion.

Theorem 1 follows by rotating a set of $m$ letters through the large alphabet and relabeling each position of that set in increasing order. The first step jumps over the unused letters. The other steps wrap one letter at a time. For Theorem 2 we use three letters and compare the lengths of raising strings at three rotated contents. One of the three necessary lengths receives incompatible values.

## Alphabet reduction

Use the tensor convention of Bandlow, Schilling and Thiéry. In English tableau notation the reading word concatenates the factors, reading each factor from its bottom row up and left to right within each row. For color $i$, brackets pair an $i+1$ with a later $i$ by the usual signature cancellation. The operator $e_i$ changes the leftmost unpaired $i+1$ and $f_i$ changes the rightmost unpaired $i$. We write $\varepsilon_i$ for the number of unpaired letters $i+1$, which is the number of times $e_i$ can be applied [§2.1](https://arxiv.org/pdf/0806.3131v2#page=4).

Let $P$ be a promotion on $X_q$. Thus $P$ is a bijection, rotates the letters in the content by $1\mapsto2\mapsto\cdots\mapsto q\mapsto1$, satisfies $P^q=1$, and intertwines both classical operators of color $i$ with those of color $i+1$ for $1\le i\le q-2$. All intertwining identities include undefined values [Definition 1.1](https://arxiv.org/pdf/0806.3131v2#page=1).

For an $m$-element subset $S$ of the large alphabet, let $X_q(S)$ be the set of tableaux using letters from $S$. Let $C_S:X_q(S)\to X_m$ relabel the letters of $S$ in increasing order. Consider adjacent letters $u<v$ in the list $S$. The operator of the corresponding color on $X_m$ transports to an operator on $X_q(S)$ using only large-alphabet colors $u,\ldots,v-1$. Indeed, let $\sigma_j$ reverse each $j$-string, sending the $r$th vertex on a string of length $L$ to the $(L-r)$th vertex. Whenever one of $j,j+1$ is absent, $\sigma_j$ changes every occurrence of the other to that absent letter. Apply $\sigma_{v-1},\ldots,\sigma_{u+1}$ in that order to move $v$ down to $u+1$. Apply $e_u$ or $f_u$, and undo the string reversals. The reading-word rule gives exactly the transported operator, because all intermediate letters were absent and the relative order of the other letters is unchanged. For $v=u+1$ no reversals are needed.

Now set

$$
S_0=\{1,\ldots,m\},\qquad
S_j=\{1,\ldots,j\}\cup\{q-m+j+1,\ldots,q\}\quad(1\le j<m).
$$

Take one copy of $X_m$ for each $S_j$, using $C_{S_j}$ for its identification with $X_q(S_j)$. Use $P^{q-m+1}$ for the transition from $S_0$ to $S_1$ and $P$ for each later transition, with the last returning to $S_0$. These transitions are bijections between the indicated subsets by rotation of content. In the increasing lists of letters, each transition carries the last letter to the first position and advances the other letters by one position.

For the first transition, each compacted color $i\le m-2$ is the original color $i$ and maps to the original color $i+q-m+1\le q-1$. This intertwining follows by iterating the axioms. The resulting color is $i+1$ in the target list. For a later transition, the pair of letters for compacted color $i\le m-2$ has upper endpoint $v\le q-1$, since $q$ is last in the source list. On the interval $u,\ldots,v-1$, $P$ intertwines the ordinary operators and thus the string reversals with their translates by one. It therefore intertwines the transported operators for $u,v$ and $u+1,v+1$. The latter pair has compacted color $i+1$ in the target list. This covers the transition back to $S_0$. Finally a circuit of all copies has underlying operator $P^{q-m+1}P^{m-1}=1$. On the disjoint union we have rotation of content, the required color shifts and order dividing $m$, proving Theorem 1.

## The obstruction on three letters

For a three-letter tableau crystal write $N_w(u,v)$ for the number of vertices of content $w$ with $(\varepsilon_1,\varepsilon_2)=(u,v)$. Let $\rho$ rotate the entries of the content.

**rotated signatures.**
If a nonempty finite disjoint union of copies of the crystal admits promotion, then for every $w,u,v$,
$$
N_w(u,v)\le \sum_{t\ge0}\min\{N_{\rho w}(t,u),N_{\rho^2 w}(v,t)\}.
$$

If $x$ has signature $(u,v)$, then $p(x)$ has signature $(t,u)$ with $t=\varepsilon_1(p(x))$. The signature of $p^2(x)$ is $(v,t)$ because $p$ intertwines colors $1$ and $2$ and $p^3(x)=x$. For each $t$, the injectivity of $p$ and $p^2$ gives the minimum of the two indicated bounds on that part of the fiber. Counts in the disjoint union are the counts in one copy multiplied by the number of copies. Divide by that number. By Theorem 1, any violation also precludes promotion over every larger alphabet for the same shapes.

Set $R=\sum_i s_i$, $A=a-1$ and $D=b+R$. Thus $A\ge D$ and $A>R$. Let $X_3$ be the three-letter crystal of the stated shapes, with the two-row factor first. We show that no nonempty disjoint union of copies of $X_3$ admits promotion. The classical crystal commutor allows the factors to be permuted. It preserves the classical weight and hence the content at fixed total size. Conjugation by this isomorphism preserves all promotion axioms [Henriques and Kamnitzer, §2.2, Theorem 2](https://arxiv.org/pdf/math/0406478v3#page=6).

Choose $x$ with bottom row $2^b$, top row $1^{a-R-1}2^R3$, and every single-row factor filled with $1$. These entries are semistandard since $a-R-1\ge b$. The reading word is $2^b1^{a-R-1}2^R3\,1^R$. It has content $(A,D,1)$, $\varepsilon_1(x)=0$ and $\varepsilon_2(x)=1$. The sum in Lemma 3 for this signature compares vertices $y$ of content $(1,A,D)$ with $\varepsilon_2(y)=0$ and vertices $z$ of content $(D,1,A)$ with $\varepsilon_1(z)=1$. A nonzero summand requires $\varepsilon_2(z)=\varepsilon_1(y)$.

At $y$, all letters $3$ must be paired with a later $2$, since $\varepsilon_2(y)=0$. At most $b$ of the $D=b+R$ letters $3$ are in the bottom row. A $3$ outside that row can only pair with a $2$ in a single-row factor, since the top row is weakly increasing and precedes those factors. Thus at least $R$ such $3$'s must pair with at most $R$ available boxes. Equality forces the bottom row to contain only $3$ and all single-row factors to contain only $2$. The unique $1$ is first in the two-row factor's top row, before every $2$ in the reading word. It follows that $\varepsilon_1(y)=A$.

At $z$, there is just one $2$, and $\varepsilon_1(z)=1$ says that no $1$ follows it in the reading word. The $2$ cannot be in the bottom row, since the $1$ above it would be read later. If the $2$ is in the top row, the nonempty bottom row consists of $3$'s. It has no $1$, and the sole $2$ is already in the top row. If the $2$ is in a single-row factor, at least one $3$ belongs to the two-row factor, since $A>R$. In either case some $3$ precedes the $2$. Exactly one color-2 pair forms, giving $\varepsilon_2(z)=A-1$. The sum in Lemma 3 is zero, while $x$ contributes one to its left side.

Apply Theorem 1 with $m=3$ to obtain Theorem 2 for every $n\ge2$. The theorem establishes nonexistence in the stated width regime. Nonexistence for general nonrectangular products and uniqueness for general rectangular products remain open here.
