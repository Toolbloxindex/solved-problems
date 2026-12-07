# Binary universal partial cycles at every power-of-two order

7 December 2026. Written proof with independent machine review.

A binary universal partial cycle of order $n$ and diamondicity one is a circular word over $\{0,1,*\}$ in which each length-$n$ window has one $*$, and replacing that symbol by 0 and by 1 across all windows lists each binary word of length $n$ exactly once. Fillmore, Goeckner, Kirsch, Martin and McGinnis give order-8 examples and ask for all power-of-two orders starting at 4. Sawada's contribution to the 2024 Combinatorics, Algorithms, and Geometry workshop booklet asks the same existence question and proposes pairing cycles of the complemented cycling register. [Fillmore et al., Theorem 3.1 and Conjecture 9.1](https://link.springer.com/article/10.1007/s10623-026-01841-x) · [Sawada, Problem 17, Questions 1–2](https://web.archive.org/web/20260307121717/https://tmuetze.de/papers/booklet24.pdf#page=31)

**Theorem 1.** For every integer $k\ge 2$, there exists a binary universal partial cycle of order $2^k$ and diamondicity one.

We encode one-wildcard windows as cube edges and use complemented rotation to balance their overlaps. An order-8 matching has a connected set of last-wildcard contexts that varies in every coordinate. The XOR of two consecutive halves lifts the matching, and a choice of context signs preserves connectivity and coordinate variation.

## 1. Matching and overlaps

Write $\bar x$ for bitwise complement, with $\bar *=*$, and write $R_m(x_1\cdots x_m)=x_2\cdots x_m\bar x_1$. This is the complemented cycling register on binary words. It acts on the $m$-cube and on its edges, each written as the one-wildcard pattern for its endpoints. On both words and patterns $R_m^m$ is complement and $R_m^{2m}$ is the identity. [Gabric and Sawada, §1](https://link.springer.com/chapter/10.1007/978-3-319-66396-8_6)

For $m\ge 3$, call $S\subseteq\{0,1\}^{m-1}$ admissible if it meets the following three conditions.

1. $S\cap\bar S=\varnothing$.
2. The union $M(S)$ of the $R_m$-orbits of $b*$ for $b\in S$ is a perfect matching of the $m$-cube.
3. The ordinary Hamming graph induced on $S$ is connected and every coordinate takes both values in $S$.

**Lemma 2.** An admissible set at order $m$ gives a binary upcycle of order $m$ and diamondicity one.

For each pattern in $M(S)$, place a directed edge from its length-$(m-1)$ prefix to its length-$(m-1)$ suffix. For a pattern $w$ the suffix is the prefix of $R_mw$. Every register orbit therefore gives a closed walk, and the graph is balanced. If $b,c\in S$ differ at coordinate $j$, then $R_m^{j-1}(b*)$ and $R_m^{j-1}(c*)$ differ only in their first symbol. Their directed edges share a suffix vertex. The connected Hamming graph on $S$ thus joins the closed walks into a single weak component on the used vertices. Take an Euler tour and read the first symbol of each edge in order. The prefix-suffix overlaps ensure that each edge pattern is the corresponding cyclic window, including through the wraparound. The perfect matching gives exactly one completion occurrence of each binary word.

## 2. Doubling

**Lemma 3.** An admissible set at order $m$ gives an admissible set at order $2m$.

Let $D(xy)=x\oplus y$, where both halves have length $m$ and $\oplus$ is coordinatewise XOR. Moving the first bit of each half past its boundary gives
$$
D(R_{2m}w)=R_m D(w).
$$
In fact the first $m-1$ coordinates of both sides are $x_2\oplus y_2,\dots,x_m\oplus y_m$ and the last is $y_1\oplus\bar x_1$.

First work with the contexts
$$
U=\{(p,t,p\oplus b): b\in S,\ p\in\{0,1\}^{m-1},\ t\in\{0,1\}\}.
$$
The wildcard in $(p,t,p\oplus b,*)$ is at position $2m$, and its two completions have images under $D$ that are the ends of $b*$. Every such context belongs to a complement pair in $U$, since complement sends $(p,t,p\oplus b)$ to $(\bar p,1-t,\bar p\oplus b)$. Choosing either member of a pair gives the same orbit of partial patterns under $R_{2m}$. Consequently every choice of one member per pair produces the same set of upper edges.

To see that these upper edges form a perfect matching, fix a word $w$ of length $2m$. The lower matching has exactly one edge $e$ incident to $D(w)$. There is a unique $r\in\{0,\dots,2m-1\}$ for which $R_m^r e=b*$ with $b\in S$. Indeed, there are two rotations in that interval putting the wildcard last. Their contexts are complementary, and exactly one belongs to $S$, by conditions 1 and 2. In $R_{2m}^rw$ the first $m-1$ coordinates of the XOR of its halves are $b$. Thus the pattern obtained by freeing its last bit has context in $U$, and undoing the rotation gives an upper edge incident to $w$.

Conversely, an incident upper edge is a rotation $R_{2m}^{-s}(u*)$ with $u\in U$. Applying $D$ to its endpoints gives a lower cube edge $R_m^{-s}(c*)$ for the corresponding $c\in S$. This edge contains $D(w)$, so it is $e$. Uniqueness of $r$ gives $s=r\bmod 2m$. The two possible exponents modulo $4m$ differ by global complement in the upper cube, and both give an edge at $w$ that frees the same coordinate. This proves uniqueness of the upper edge at $w$.

It remains to select representatives with connected Hamming graph and variation in every coordinate. Let $T$ be a spanning tree of the graph on $S$. Its edges use every coordinate $j$ in $\{1,\dots,m-1\}$, because the tree contains a path between vertices with different $j$-th bits. In the layer $t=0$, use $(b,p)$ to abbreviate $(p,0,p\oplus b)$. For an edge $b\!-\!c$ of $T$ in coordinate $j$, the Hamming graph contains
$$
(b,p)\;-\;(c,p),\qquad (b,p)\;-\;(c,p\oplus e_j)
$$
for every $p$, where $e_j$ is the coordinate unit vector. The first edge flips the $j$-th bit in the last block and the second flips the $j$-th bit in the first block. Let $H$ consist of all these edges and their vertices. Paths using the first kind reach any prescribed fiber $b$ while keeping $p$ fixed. To change one bit $j$ of $p$ in a prescribed fiber, travel to an edge of $T$ labeled $j$, cross it along one kind of edge, return along the other kind, then retrace the travel with the new $p$. Hence $H$ is connected.

Take a leaf $b_0$ of $T$, and remove $v=(b_0,0^{m-1})$ from $H$. Its two neighbors in $H$ are joined around the other three vertices of a square over the single tree edge at $b_0$, by a path of length two. Therefore $H-v$ is connected. Each first-block and last-block coordinate still occurs on an edge, because one lower tree edge in coordinate $j$ supplies $2^{m-1}$ upper edges of each of the two kinds, and removal deletes at most one edge in any given upper coordinate.

Use all $t=0$ contexts except $v$, and use $\bar v$ in its place. The new vertex $\bar v$ has $t=1$ and is adjacent by a $t$-flip to the surviving context $(b_0,1^{m-1})$. The selected graph is connected, and this last edge adds variation at the middle coordinate. The selection takes exactly one member of each complement pair of $U$. Together with the matching argument this proves Lemma 3.

## 3. Base cases and proof of Theorem 1

For order 8 use the following set $S$. The last two columns list the lexicographically least representatives of the $R_8$-orbits of the endpoints $b0,b1$.

| $b$ | Orbit of $b0$ | Orbit of $b1$ |
| --- | --- | --- |
| 0000001 | 00000010 | 00000000 |
| 0001000 | 00001110 | 00001000 |
| 0001001 | 00010010 | 00000100 |
| 0001010 | 00010100 | 00001010 |
| 0001101 | 00011010 | 00000110 |
| 0011000 | 00001100 | 00011000 |
| 0101101 | 00101010 | 00010110 |
| 1001101 | 00101100 | 00100100 |

Each orbit has 16 words. Indeed $R_8^{16}=1$, whereas $R_8^8$ is complement and fixes no word. The displayed representatives can be checked by rotating each endpoint 16 times. They are distinct, so the 16 orbits cover all 256 binary words of length 8. In each row the successive rotations of the edge $b*$ give a bijection between the two orbits, proving the matching property. The rows contain no complementary pair. A spanning tree, with coordinates counted from the left, is
$$
\begin{array}{c|c|c}
0001101&1001101&1\\
0001101&0101101&2\\
0001000&0011000&3\\
0000001&0001001&4\\
0001001&0001101&5\\
0001000&0001010&6\\
0001001&0001000&7
\end{array}
$$
and uses all seven coordinates. Thus $S$ is admissible. Lemma 3 may be iterated, and Lemma 2 gives the required upcycles for all $k\ge3$. For $k=2$, $(001*110*)$ covers all 16 binary words by direct expansion. [Fillmore et al., Example 8.5](https://link.springer.com/article/10.1007/s10623-026-01841-x)

## Verification

The written proof uses the displayed order-8 seed and order-4 cycle. The replay verifies those finite inputs and independently checks a constructed order-16 cycle by expanding all 65,536 binary words. Gemini 4 Neon independently reviewed the argument and recomputed the finite cases. Human expert review and Lean kernel verification are pending.

OpenAI Codex (GPT-6 family) developed the proof, code and draft and prepared this edition.
