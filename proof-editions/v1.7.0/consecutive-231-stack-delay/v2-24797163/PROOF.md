# The consecutive-$231$ stack map can take at least $n+3$ passes at each length $n\ge8$

## Source and exact scope

Seidel and Sun ask how long a permutation can take to enter the periodic set of a consecutive-pattern-avoiding stack map. The checked result is for the consecutive-$231$ map. Its periodic set consists of permutations avoiding the classical patterns $132$ and $231$, equivalently having no subsequence of three letters whose middle letter exceeds both others. The map uses a top-first stack and reads the input from left to right. When the incoming letter is $c$ and the top two stack letters are $b,a$, it pops $b$ into the output if $a<c<b$, then pushes $c$. Otherwise it just pushes $c$. A single pop suffices, since the new top $a$ is smaller than $c$. After reading the input it appends the remaining stack in top-first order. [Seidel and Sun, Section 4 (2023)](https://arxiv.org/abs/2308.05868) · [Periodic-set characterization](https://arxiv.org/abs/2008.12297).

**Theorem.** For every integer $n\ge8$, there is a permutation of $1,\ldots,n$ whose $t$th iterate under this stack map has a three-letter subsequence with a strict middle maximum for every $0\le t<n+3$.

## Proof

### The eight-letter obstruction

Call letters at most eight low and delete all other letters when projecting a word. On a scan of projected words allow a push even when a pop would be possible. Every projected deterministic pass is a pass of this relaxed kind. To see it, project the input, stack and pop record throughout the pass. A push either projects to a push or disappears. If the deterministic scan pops $b$ under $a<c<b$ and $b$ survives, then $a,c$ also survive and the projected move is a legal pop and push. If $b$ disappears and $c$ survives, the projected move simply pushes $c$. If both disappear, the projected state is unchanged. The final stack drain also commutes with projection.

Let $B=(5,2,4,7,8,6,3,1)$. Start with the one-element set $\{B\}$ and at each round take all outputs of the relaxed scan of the preceding set, dropping duplicates. Lean checks the following finite computation. At each incoming letter the branch list includes the push and, exactly when $a<c<b$, the pop-and-push branch. For every $t=0,\ldots,10$, every resulting word has a consecutive triple with a strict middle maximum. Each projected deterministic iterate therefore has such a triple for the first eleven times starting at any word with projection $B$. The same triple occurs as a subsequence of the original iterate.

### Padding the permutation

Write a central word as $L^{\rm rev}\,p\,R$, with two lists $L,R$ read outward from the summit $p$. Their low tails are $(7,4,2,5)$ and $(8,6,3,1)$, in either order. Each list may have high letters prefixed in decreasing order above its low tail. Start with
$$
G_0=((7,4,2,5),9,(8,6,3,1))
$$
and set $G_{r+1}=(R,p+1,(p,L))$ if $G_r=(L,p,R)$. Inductively the summit is the largest letter, $r+9$, and the first letter of $L$ is less than the first letter of $R$. In fact after the update the old first letter of $R$ faces $p$ on the right. Every step swaps the low tails and adds the next large letter exactly once.

The following scan facts give the padding induction. Reading a flank inward onto an all-high stack pushes all its letters. The first two low letters cannot pop a high letter since the new letter is below the second stack entry whenever such an entry is present. The two inward low words are $(5,2,4,7)$ and $(1,3,6,8)$, on which the later low pushes do not meet the pop condition. Any subsequent letter of the inward flank exceeds the top. On an outward flank, once its first letter is pushed onto a stack with larger top, all decreasing high letters can be pushed since each is at most the letter below the top. The low tails after their first letters are $(4,2,5)$ following $7$ and $(6,3,1)$ following $8$. The first tail pushes are below the larger preceding stack letter, and checking the remaining two comparisons shows that these low letters are pushed as well.

Consider the reverse of the word for $G_r$. Its incoming flank is $R^{\rm rev}$, followed by $p$ and $L$. After $p$ is pushed, the first letter of $L$ is below the previous head of $R$ under $p$, so it is pushed, and all later outward letters are pushed by the preceding fact. Thus the pass reverses this whole word. For the word for $G_{r+1}$, the input instead has $R^{\rm rev},p+1,p,L$. Reading $p$ pops exactly the new summit $p+1$, since the head of $R$ is below $p$. The same scan then reverses the surviving central word, yielding the word for $G_r$ in the output.

These descriptions persist with any all-high exterior words before and after the central word. The initial exterior leaves only high letters in stack and pop record. After the central word is scanned, its reversed survivors start with a low letter. The final exterior can push or pop only high letters above that low letter, because an incoming high letter cannot pop a stack top which is low. When the stack drains, the central word is intact with any other letters all-high on its two sides.

For $m=n-8=0$ use $B$. For $m>0$ take the reverse of the word for $G_{m-1}$, a permutation of $1,\ldots,n$. The first pass produces $G_{m-1}$ and every subsequent padding pass removes one summit from the central word as above, leaving the high exterior. Until time $m$, the low projection alternates between $B$ and its reversal, and at time $m$ it is $B$ because $G_0$ has the low tails in their initial order. Both $B$ and its reversal have a consecutive strict middle maximum, which Lean checks. Hence all times $t<m$ avoid the periodic set. From time $m$ the eight-letter obstruction gives the same conclusion for $m\le t<m+11=n+3$.

## Lean statements

`SC231.consecutive231_max_delay_lower_bound` states the delay theorem and `SC231.padded_projection_parity` describes the padding phase. `SC231.project_optional_scan` proves projection of the scan, and `SC231.base_no_optional_valley_before_eleven` gives the finite obstruction used at its end. [Statement and construction](https://github.com/Toolbloxindex/solved-problems/blob/v1.7.0/results/consecutive-231-stack-delay/AlternatingGap.lean) · [Projection and finite check](https://github.com/Toolbloxindex/solved-problems/blob/v1.7.0/results/consecutive-231-stack-delay/OptionalProjection.lean).
