# Computer-assisted counterexamples to Wang–Fang–Li–Fu’s binary deletion-intersection conjecture at every radius t ≥ 5

For a binary word $x$ of length $n$, let $D_t(x)$ be the set of its distinct length-$n-t$ subsequences. Let $N(n,3,t)$ be the maximum size of $D_t(x)\cap D_t(y)$ over equal-length binary centers with longest common subsequence of length at most $n-3$. Write $D(m,d)=\sum_{j=0}^d\binom{m-d}{j}$ for $0\le d\le m$, with value zero outside that domain. Binomial coefficients with nonnegative upper index are zero outside the usual index range. Wang, Fang, Li and Fu define
$$
M(n,t)=6D(n-6,t-3)+4D(n-8,t-3)+6D(n-9,t-3)+4D(n-11,t-3)+2D(n-13,t-5)+D(n-13,t-6).
$$
Their Conjecture 1 asserts equality $N(n,3,t)=M(n,t)$ for every $t\ge5$ and $n\ge t+8$. The formula and the domain are from §II and §V, respectively. [Wang–Fang–Li–Fu, arXiv v2](https://arxiv.org/html/2601.06503v2#S5)

**Theorem.** Let $A_j$ be the length-$j$ alternating word starting with 0. For every $n\ge13$, take
$$
x_n=A_{n-4}\begin{cases}0110& n\text{ odd},\\1001& n\text{ even},\end{cases}
\qquad y_n=10011\,A_{n-5}.
$$
The longest common subsequence of $x_n,y_n$ has length $n-3$. For $t\ge5$, $k=n-t\ge9$, these same centers satisfy
$$
|D_t(x_n)\cap D_t(y_n)|-M(n,t)
=2\binom{k-9}{t-5}+3\binom{k-9}{t-6}+2\binom{k-9}{t-7}.
$$
The right side is positive exactly when $n\ge2t+2$ in this domain. At $(n,t)=(13,5)$ the centers have 155 common reads versus $M(13,5)=154$. At $(n,t)=(14,6)$ they have 221 versus $M(14,6)=219$.

Thus Conjecture 1 fails throughout $t\ge5$, $n-t\ge9$, $n\ge2t+2$, and at the two listed cutoff points. In particular it fails for every $n\ge13$ at $t=5$. For each fixed $t\ge5$, the displayed construction gives an excess with leading term $2n^{t-5}/(t-5)!$, with excess exactly 2 for $t=5, n\ge14$. A matching upper bound for the maximum at arbitrary lengths or radii remains open in this note.

## Source and scope

Xiang Wang, Weijun Fang, Han Li and Fang-Wei Fu posed Conjecture 1 in §V of arXiv:2601.06503v2. The examples refute the universal equality. The exact maximum at general lengths and radii of five or more remains open.

## Proof

Wang, Fang, Li and Fu’s Theorem 6 gives the lower bound and the sharp radius-four result. Sun and Ge’s Theorem 1.1 supplies an upper bound. Yiheng Fang’s Corollary 2 limits the possible excess to order $n^{t-5}$ at fixed $t$. The boundary count below gives the exact excess for the stated family.

### Greedy embedding costs

Greedily embedding a finite word means using the first occurrence of each successive requested bit after the previous match. By induction on the requests, each greedy match occurs at or before the corresponding match of any embedding. Thus the word is a subsequence of a finite prefix of an infinite center exactly when its last greedy match is within that prefix.

Let $A_\infty=0101\cdots$ and define
$$
U=10011 A_\infty,\qquad V=0110 A_\infty.
$$
Then $y_n$ is the first $n$ bits of $U$. Write $b=0$ for odd $n$, $b=1$ for even $n$. The reversal of $x_n$, complemented when $b=1$, is the first $n$ bits of $V$. In each of $U,V$, the symbols from position five onward alternate. After any five greedy matches the cursor is therefore in an alternating suffix. Every subsequent match advances one position for a change of bit and two positions for an equal bit.

For a word $w$, let $e(w)$ count its equal adjacent pairs. For a five-bit word $p$ let $a(p)$ be its last greedy match position in $U$, and for a five-bit word $q$ let $d(q)$ be its last greedy match position in $V$. For a prospective length-$k$ read $z$, let $p$ be its first five bits and $q$ its last five bits read in reverse order and complemented if $b=1$. Greedy consumption in $U$ is $k+e(z)+a(p)-5-e(p)$. Greedy consumption of the reversed, normalized read in $V$ is $k+e(z)+d(q)-5-e(q)$. The read belongs to both deletion balls exactly when both consumptions are at most $n=k+t$.

### Boundary count

For $k\ge9$ there are $L=k-9$ edges between the last position of $p$ and the first position of the unnormalized suffix of $z$. At $k=9$ those two positions coincide. The edges internal to the two five-bit blocks are disjoint in all cases. Let $j$ count equal edges among the $L$ intervening edges, so $e(z)=e(p)+e(q)+j$. Set
$$
c(p,q)=\max\{a(p)-5+e(q),\ d(q)-5+e(p)\},\qquad
h(p,q)=p_5\mathbin{\mathrm{xor}}q_5.
$$
The two consumption tests are equivalent to $j\le t-c(p,q)$. Once $p,q$ and the equal-edge subset are given, the middle bits are determined by propagating from $p_5$, and they match the prescribed suffix exactly when $L-j\equiv h(p,q)+b\pmod2$. Because $b\equiv1-(k+t)\pmod2$, this means $t-j\equiv h(p,q)\pmod2$. This test also enforces equality of the shared bit for $k=9$.

Define $B_s$ to be the number of ordered five-bit boundary pairs with $c(p,q)\le s$ and $h(p,q)\equiv s\pmod2$. Each eligible pair contributes exactly $\binom Lj$ reads at a fixed $j$. Hence for $k\ge9$
$$
I(n,t):=|D_t(x_n)\cap D_t(y_n)|=\sum_{j=0}^{k-9}\binom{k-9}{j}B_{t-j}.
$$
The last greedy match for a five-bit word in either infinite center lies within its first 15 positions, since the first five positions are followed by ten alternating symbols. The finite computation of the boundary counts uses these exact inputs.

To reproduce the table, enumerate every ordered pair of five-bit words. Find the greedy last positions of the first word in `100110101010101` and the second in `01100101010101`. Compute $c$ and $h$ above and increment $H[c,h]$. For each $s$, sum $H[c,s\bmod 2]$ over $c\le s$ to obtain $B_s$.

| $s$ | $H[s,0]$ | $H[s,1]$ | $B_s$ | $P_s$ | $B_s-P_s$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 0 | 0 | 0 | 0 | 0 |
| 2 | 0 | 6 | 0 | 0 | 0 |
| 3 | 36 | 14 | 20 | 20 | 0 |
| 4 | 58 | 97 | 94 | 94 | 0 |
| 5 | 154 | 113 | 230 | 228 | 2 |
| 6 | 128 | 155 | 376 | 373 | 3 |
| 7 | 98 | 86 | 471 | 469 | 2 |
| 8 | 32 | 36 | 506 | 506 | 0 |
| 9 | 6 | 5 | 512 | 512 | 0 |

All 1,024 pairs are in the table, with 512 per parity. Therefore $B_s=512$ for $s\ge9$, and $B_s=0$ for $s<0$.

### Comparison with the published formula

For each weighted term $wD(n-a,t-r)$ of $M$, the upper binomial index is $k-a+r=L+(9-a+r)$. All six offsets $9-a+r$ are nonnegative. Expanding each binomial by Vandermonde's identity gives
$$
M(n,t)=\sum_{j=0}^{k-9}\binom{k-9}{j}P_{t-j},\qquad
P_s=\sum_{(w,a,r)}w\sum_{i=0}^{s-r}\binom{9-a+r}{i},
$$
where the triples $(w,a,r)$ are the six weights and shifts in the statement, and a sum with negative upper endpoint is empty. The $P_s$ column is obtained from this expression. For $s<0$ all terms vanish, and for $s\ge9$ each inner sum has saturated, giving 512. Consequently $B_s-P_s$ is supported on $5,6,7$ with values $2,3,2$, giving the claimed identity. The coefficient is positive precisely if $t-5\le(k-9)+2$ for $t\ge5$, or equivalently $n\ge2t+2$.

At $t=2$, $k=n-2\ge11$, so the convolution uses only $B_s=0$ and the intersection is empty. At $t=3$ it gives 20, proving that the distance is exactly three. At $t=4$ it gives $94+20(k-9)=20n-166$ for $n\ge13$.

### Length-eight cutoff reads

At $n=13,t=5$, the centers are `0101010100110` and `1001101010101`. The finite computation enumerates each of the 256 binary words of length eight and retains it when a greedy scan succeeds in both centers. There are 155 retained words. Independently, enumerate each length-eight retained-coordinate set in each center, deduplicate the resulting strings, and intersect the two sets. The same 155 words result. The six terms of $M(13,5)$ are $96,28,24,4,2,0$. The same two read-enumeration procedures at $n=14,t=6$ yield 221, with $M(14,6)=219$. Admissibility for both pairs was already proved at radius two.

## Credits and license

OpenAI Codex (GPT-6) found the witnesses, derived the argument, wrote the checkers and exposition, and independently reviewed the proof in a separate session. Tomás Correia takes responsibility for the published content.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Python code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## Verification

Machine-reviewed only. Two independent exact calculations agree on the boundary table and cutoff counts. Human expert and Lean verification are pending. The independent checker uses retained-coordinate sets and an inclusion–exclusion recurrence. [Replay instructions](https://github.com/Toolbloxindex/solved-problems/blob/main/research/binary-deletion-intersection/REPLAY.md).

## References

- Xiang Wang, Weijun Fang, Han Li and Fang-Wei Fu, *Some New Results on Sequence Reconstruction Problem for Deletion Channels*, arXiv:2601.06503v2 (15 April 2026), [§II, Theorem 6](https://arxiv.org/html/2601.06503v2#S2) and [§V, Conjecture 1](https://arxiv.org/html/2601.06503v2#S5).
- Statement author: Tomás Correia.
- Yubo Sun and Gennian Ge, *Extremal Deletion-Ball Intersections under Run-Count and Lower-Order Deletion-Ball Intersection Constraints*, arXiv:2606.25822v1 (24 June 2026), [Theorem 1.1](https://arxiv.org/html/2606.25822v1).
- Yiheng Fang, *An exact recurrence for extremal binary deletion-ball intersections* (November 2026), [Theorem 1 and Corollary 2](https://hexagonmath.org/pdf/2612.00024v1#page=2).
