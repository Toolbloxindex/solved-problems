# Binary universal partial cycles of diamondicity one at every power-of-two order from four

For every power of two from 4 onward, a binary cyclic word with one wildcard per window covers each binary word of that order exactly once.

## Result

**Theorem 1.** For every integer $k\ge 2$, there exists a binary universal partial cycle of order $2^k$ and diamondicity one.

With $n=2^k$, this means a positive-length cyclic word over $\{0,1,*\}$ whose length-$n$ window at each cyclic start contains exactly one wildcard. Every word in $\{0,1\}^n$ matches exactly one start by agreeing with the window in all its fixed positions. Each start gives two completions, so the cycle length is $2^{n-1}$.

## Source and scope

This proves the full existence assertion in Conjecture 9.1 of Dylan Fillmore, Bennet Goeckner, Rachel Kirsch, Kirin Martin and Daniel McGinnis. Their paper gives the binary orders 4 and 8. Joe Sawada's 2024 workshop question singles out order 16 and proposes pairing cycles of the complemented cycling register. The alphabet and wildcard count remain fixed throughout. Existence for other alphabet sizes or wildcard counts is outside the conjecture. [Fillmore et al., §2, Theorem 3.1, Example 8.5 and Conjecture 9.1](https://link.springer.com/article/10.1007/s10623-026-01841-x) · [Sawada, Problem 17, Questions 1–2](https://web.archive.org/web/20260307121717/https://tmuetze.de/papers/booklet24.pdf#page=31)

The doubling construction and Theorem 1 first appeared in Tomás Correia's version 1.0, released on 7 December 2026. Version 2.0 carries forward the theorem and adds its Lean 4 proof and an illustrated manuscript. [Version 1.0, Theorem 1](https://doi.org/10.5281/zenodo.24954677) · [Version 2.0 manuscript](binary-upcycle-powers-two.pdf) · [LaTeX source](paper/binary-upcycle-powers-two.tex)

## Proof

Encode one-wildcard windows as cube edges. Complemented rotation balances overlaps, and an Euler tour reads a cyclic word from a connected perfect matching. The XOR of two halves lifts the matching from order $m$ to order $2m$. Replacing one context over a tree leaf by its complement preserves connectivity and supplies variation in the middle coordinate. An eight-context matching starts the induction.

### 1. Matching and overlaps
Write $\bar x$ for bitwise complement, with $\bar *=*$, and write $R_m(x_1\cdots x_m)=x_2\cdots x_m\bar x_1$. This is the complemented cycling register on binary words. It acts on the $m$-cube and on its edges, each written as the one-wildcard pattern for its endpoints. On both words and patterns $R_m^m$ is complement and $R_m^{2m}$ is the identity. [Gabric and Sawada, §1](https://link.springer.com/chapter/10.1007/978-3-319-66396-8_6)

For $m\ge 3$, call $S\subseteq\{0,1\}^{m-1}$ admissible if it meets the following three conditions.

1. $S\cap\bar S=\varnothing$.
2. The union $M(S)$ of the $R_m$-orbits of $b*$ for $b\in S$ is a perfect matching of the $m$-cube.
3. The ordinary Hamming graph induced on $S$ is connected and every coordinate takes both values in $S$.

**Lemma 2.** An admissible set at order $m$ gives a binary upcycle of order $m$ and diamondicity one.

For each pattern in $M(S)$, place a directed edge from its length-$(m-1)$ prefix to its length-$(m-1)$ suffix. For a pattern $w$ the suffix is the prefix of $R_mw$. Every register orbit therefore gives a closed walk, and the graph is balanced. If $b,c\in S$ differ at coordinate $j$, then $R_m^{j-1}(b*)$ and $R_m^{j-1}(c*)$ differ only in their first symbol. Their directed edges share a suffix vertex. The connected Hamming graph on $S$ thus joins the closed walks into a single weak component on the used vertices. Take an Euler tour and read the first symbol of each edge in order. The prefix-suffix overlaps ensure that each edge pattern is the corresponding cyclic window, including through the wraparound. The perfect matching gives exactly one completion occurrence of each binary word.

### 2. Doubling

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

### 3. Base cases and proof of Theorem 1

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

Lean 4.33.1 checks `BinaryUpcycle.fillmore_conjecture_9_1` and `BinaryUpcycle.fillmore_conjecture_9_1_length`. The two letters are `some false` and `some true`, the wildcard is `none`, and `window` indexes cyclically modulo the positive cycle length. `IsUpcycle` requires one wildcard in every window and a unique covering start for every binary word. [Formal definitions](lean/UpcycleBasic.lean) · [Theorem statements](lean/BinaryUpcycles.lean)

A clean seven-module replay with warnings treated as errors used 53.23 seconds. Both main theorems and the two finite base checks depend on `propext`, `Classical.choice`, and `Quot.sound`. The Lean proof checks the order-4 word and order-8 matching by finite reduction and proves all higher orders by induction. Python 3.14.4 independently checked the explicit cycles at orders 4, 8 and 16, enumerating 16, 256 and 65,536 distinct words, respectively, each with multiplicity one. [Lean replay transcript](data/lean-replay-stage-3.txt) · [Replay archive](binary-upcycle-powers-two-replay.tar.gz)

From the supplementary directory, use the built package cache described in the replay instructions. [Lean replay instructions](lean/README.md)

```sh
sha256sum --strict -c SHA256SUMS
nice -n 10 bash lean/replay.sh /path/to/.lake/packages
nice -n 10 python3 -B code/ccr_lift.py
for order in 4 8 16; do
  nice -n 10 python3 -I -B code/verify_cycle.py "$order" "data/witness-n$order.txt"
done
```

Mathlib 4 at commit `0df444a360eaa60ab8c11dca51a86af692955474`, Apache-2.0. [Repository and license](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/LICENSE)

Claim status is machine-reviewed only. Lean verifies the formal theorem. Human review of the manuscript and of fidelity to the source conjecture is pending.

## References

- Dylan Fillmore, Bennet Goeckner, Rachel Kirsch, Kirin Martin and Daniel McGinnis. *The existence and structure of universal partial cycles*. Designs, Codes and Cryptography 94, article 152 (2026), §2, Theorem 3.1, Example 8.5 and Conjecture 9.1. [Version of record](https://link.springer.com/article/10.1007/s10623-026-01841-x)
- Daniel Gabric and Joe Sawada. *A de Bruijn Sequence Construction by Concatenating Cycles of the Complemented Cycling Register*. WORDS 2017, pp. 49–58, §1. [Publisher chapter](https://link.springer.com/chapter/10.1007/978-3-319-66396-8_6)
- Joe Sawada. *Partial universal cycles*. 2024 Combinatorics, Algorithms, and Geometry Workshop Open Problems Booklet, p. 31, Problem 17, Questions 1–2. [Archived booklet](https://web.archive.org/web/20260307121717/https://tmuetze.de/papers/booklet24.pdf#page=31)

## Credits and license

The conjecture is due to Fillmore, Goeckner, Kirsch, Martin and McGinnis. Gabric and Sawada developed the complemented-register construction for de Bruijn cycles, and Sawada proposed the pairing approach for universal partial cycles. Correia's proof uses the half-XOR lift and the leaf change of representative to obtain the inductive step.

OpenAI Codex (GPT-6) developed the proof, code and Lean 4 formalization. Claude Opus assisted with exposition and typesetting. Gemini 4 Neon independently reviewed the original proof and the formalization and manuscript in version 2.0. Tomás Correia takes responsibility for the content as published.

License for text and PDF is CC BY 4.0. Lean and Python code are Apache-2.0. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Apache-2.0](lean/LICENSE)
