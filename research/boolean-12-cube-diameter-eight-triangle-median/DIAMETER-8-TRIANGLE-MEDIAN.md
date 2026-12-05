# A median condition for 13-part partitions at diameter eight

Internal computer-assisted result · 5 December 2026 UTC

## Result

Let $S\subseteq\{0,1\}^{12}$ have Hamming diameter exactly eight, with all words of the same weight parity. Join two words of $S$ when their Hamming distance is eight. Suppose the resulting graph contains no four-clique and has a triangle $a,b,c$. Let $m$ be the word formed by the coordinatewise majority of $a,b,c$. Assume that each point of $S$ at distance eight from exactly one of $a,b,c$ has Hamming distance at most four from $m$.

Then $S$ partitions into at most 13 parts, each of Hamming diameter at most seven. The median condition permits points outside the median ball when they are at distance eight from zero or two triangle vertices. The unrestricted diameter-eight case and optimality remain open here.

## Proof

The common open neighborhood of any edge of the diameter graph is independent. Two adjacent common neighbors would form a four-clique with that edge. For the three edges of the given triangle these common neighborhoods are disjoint, since a point in two of them would be adjacent to all three triangle vertices. Color them with three distinct colors. This also colors the triangle vertices themselves. The remaining points are at distance eight from at most one anchor.

Translate by $a$. The supports of the other two anchors have size eight and intersection size four. Permute coordinates so that the anchors are encoded by integers $(0,255,3855)$, with the low bit first. Their median is $15$. In this encoding the input is even. The remaining points are contained in the set $D$ of even words within distance eight of each anchor that are either within distance six of all three or are at distance eight from exactly one and within distance four of the median.

To count $D$, translate again by the median, so that each anchor has ones in one of three disjoint blocks of four. If a word has block weights $w_1,w_2,w_3$ and weight $w$, its distance to anchor $i$ is $w+4-2w_i$. The words within distance six of all three have weight zero or two, or block weights given by permutations of $(2,1,1)$ and $(2,2,2)$. They number $1+66+288+216=571$. The extra words allowed by the median condition have block weights given by permutations of $(0,1,3)$ and $(0,2,2)$. They add $96+108$ words, giving $|D|=775$.

The [cover certificate](stage-10/shell4-peeled.jsonl) gives four partial proper 10-colorings of the distance-eight graph of $D$. Their 4,072 recorded placements are coordinate permutations and flips preserving the anchor set and hence its median and $D$. A hypothetical diameter-at-most-eight subset of $D$ missed by all placements would satisfy the [membership CNF](stage-10/shell4-peeled.cnf). Each of the 4,644 pairs of words at distance above eight gives a clause forbidding their joint membership. Each placed coloring gives a clause requiring the subset to contain some word outside its colored domain. The [RUP refutation](stage-10/shell4-peeled.drat) rules out this conjunction. A standard-library checker rebuilds $D$, every pair clause and every placed hole clause. It also checks every same-color pair in the four colorings and every recorded isometry. DRAT-trim in RUP-only mode verifies the refutation. [Semantic replay](stage-10/shell4-replay.log) · [Proof replay](stage-10/shell4-rup.log)

Restrict the applicable coloring to the remaining points and add the three neighborhood colors. Every color class has pairwise distances at most eight from the input bound and avoids distance eight by construction. Thus it has diameter at most seven.

## Sources and verification

Günter M. Ziegler poses $\mathrm{Borsuk}(d;k)$ for every exact-diameter input. Igor Batmanov and Vsevolod Voronov prove the dimension-11 comparison and give the covering-system method. The median and four-clique hypotheses define the scope of the present result. [Ziegler, §§2–3](https://www.mi.fu-berlin.de/math/groups/discgeom/ziegler/Preprintfiles/074PREPRINT.pdf) · [Batmanov–Voronov, §3 and Propositions 4 and 7](https://arxiv.org/html/2504.01233v2)

OpenAI Codex (GPT-6 family, exact variant and effort unavailable) assisted the mathematical reduction, software, runs and exposition in one fresh session. The finite claims have computer replay. The written reduction is machine-reviewed only. Independent review, human expert verification and Lean formalization remain pending. [Replay instructions](stage-10/README.md)
