# A lower bound on the rank of a third avoiding family at 63 members

Internal note, 2026-12-05. Written reduction with replayed SAT certificates; not human reviewed.

**Theorem.** Normalize a hypothetical 63-member counterexample to Frankl’s union-closed sets conjecture. Choose $t$ of maximum degree maximizing $b=\Delta(\mathcal F_{-t})$, and a full maximal $p$ of degree $b$ in $\mathcal F_{-t}$, as in the [stage-3 reduction](RESULT-63-REDUCTION.md). For **every** third point $z$ of degree 31, the number of distinct nonempty occurrence columns of $H=\mathcal F_{-z}$ is **seven** when $b=17$, and **seven or eight** when $b=18$. In addition, if $Q$ is the nonstaircase part of $\mathcal F$ containing $z$, no member of $Q$ contains both $t$ and $p$. This does not rule out a 63-member counterexample.

## Reduction to the small encoding

By the prior internal reduction (2026-12-05), $\mathcal F$ has ground size 13. The triples $(d,b,j)$, with $j$ the co-degree of $t,p$, are $(13,17,14)$ and $(13,18,13)$; both tags have degree 31. For any $z$ as above, $|H|=32$ and $\Delta(H)\le b$. Its rank $k$ is bounded by 7 or 8, respectively, by Peng’s Proposition 6.2 and Lemma 6.1. Recall that the proof of the stage-3 reduction enumerates necessary four-layer counts $(g,r,s,e)$ of $H$ on $t,p$ and transfers Peng’s 31-member tagged exclusions by safe deletion. In the resulting lists of 43 and 44 counts, respectively, **every** tuple has $e=j-11$ (3 or 2, respectively); this can be checked in `data/stage3/final/*.cells` or regenerated using `code/stage4_shadow.py`. The two tags give distinct nonempty columns of $H$ in every listed tuple: $e>0$ and $s>0$. Neither changing $z$ nor transposing the two tags (to arrange $r\le s$) affects the hypotheses of this enumeration.

Let $A_x$ be the union of members avoiding $x$, and $U$ the full union. The stairs are the 14 distinct members $U,A_x$ for the 13 points $x$. As $z$ is full maximal, precisely one stair, $A_z$, is in $H$. Of the remaining thirteen, $A_t$ is the sole stair in layer 01 and $A_p$ the sole stair in layer 10; all other $z$-containing stairs are in layer 11. The $Q$ layer counts are consequently

$$(32-b-g,\ b-1-r,\ b-1-s,\ j-11-e).$$

In particular $|Q|=18$ and $Q$ has no 11 row. Rank at most four is impossible because $|H|=32$; rank five would make its projection the full five-cube, with exactly eight sets in layer 11. It remains to exclude $k=6$ for each cap.

## Projection and covering inequality

Project onto a set $D$ containing one representative per nonempty column of $H$, using $t,p$ as the first two representatives. For each ordinary column maximal under inclusion **in $H$**, choose a representative that is maximal in $\mathcal F$: starting with any representative, extend it by inclusion of full columns to a full maximal point, which must have the same restriction to $H$. Distinct such columns remain distinct under this choice; disjointness from $z$ is automatic because $z$ is absent from $H$. The representation of $H$ by masks on $D$ is injective. Every projection of a member containing $z$ has at most $2^{12-k}$ lifts, because the other $12-k$ bits are the only unspecified coordinates.

Suppose $i,l$ are two distinct ordinary maximal columns in $H$, of degrees $h_i,h_l$. Their chosen representatives are present on exactly twelve $z$-containing stairs each: all except their own avoiding top. Thus each has at most $19-h_i$ or $19-h_l$ appearances in $Q$. If some $p$-containing row $Y\in H$ misses both, each row $X\in Q$ in layer 10 contains at least one of them. Otherwise $X\cup Y$ has both tags and $z$, so it must be a stair, but misses two full maximal points. Every stair misses at most one full maximal point, a contradiction. Hence

$$|Q_{10}|\le38-h_i-h_l,$$

and symmetrically for a $t$-containing row and $Q_{01}$. The previous local cap-18 witness has $|Q_{10}|=15$, and a $p$-row omits two ordinary columns each of degree 18, so its upper bound is only 2. This is an obstruction to any lift with the required global staircase, not evidence of a global counterexample.

## What the rank-six certificates check

In the CNF, the $H$ membership variables are on the $2^k$ masks. They enforce the empty and top masks, pairwise union-closure, the local frequency cap, distinct columns, and one of the enumerated four-layer counts. Fixing nondecreasing ordinary degrees is merely relabeling. Inclusion of one column in another is tested exactly by the absence of any $H$ mask distinguishing them in the relevant direction. The two tags are full maximal by hypothesis, and an ordinary representative is required to be full maximal whenever its column is maximal in $H$. The covering inequalities just proved are encoded as redundant restrictions on guarded local degree thresholds.

The $z$ side is described by its projection with multiplicity, using one shadow for each of its stairs and a unary multiplicity for its $Q$ rows at each mask. The $U$ shadow is full. Each $A_i$ shadow is chosen by a one-hot selector, with tags as above. If $i$ is represented, $i\notin A_i$ is enforced, and an omitted represented point $v\ne i$ must satisfy $H[v]\subseteq H[i]$: full column inclusion is necessary for omission from $A_i$. For any $i$ (including an unrepresented point), an omitted ordinary representative other than $i$ cannot be one chosen full maximal. Unrepresented $A_i$ slots have interchangeable names and can be sorted by shadow mask. The lift bound applies to total multiplicity, including stairs. $Q$ counts by layer are exact, and each ordinary represented degree in $H$ and the $z$-side shadows together is at most 31. The separate bound $h_i+\deg_Q(i)\le19$ for a promoted representative is redundant. For two supported $z$ masks, or one supported $z$ mask and one selected $H$ mask, their bitwise OR is required to be supported on the $z$ side. This follows by taking any such members upstairs and projecting their union. Distinct actual lifts of the same mask need not have their individual union represented in the relaxation, but support of their projected union is necessary.

Unary counts use either exact prefix thresholds or exact truncated totalizers. For merging two unary lists $a,b$, where subscript $i$ denotes the proposition that the count is at least $i$, the clauses express $a_i\land b_j\Rightarrow s_{i+j}$ and $s_{i+j+1}\Rightarrow a_{i+1}\lor b_{j+1}$ for the applicable thresholds including constants. If their actual counts are $i_0,j_0$, then for any threshold $t\le i_0+j_0$ one can split $t$ between the counts to force $s_t$, and if $t>i_0+j_0$ split $t-1$ into indices at least $i_0,j_0$ to force $\neg s_t$. Truncation at the largest queried threshold is therefore sound. The model may have projected solutions that do not lift, but any actual family gives a model.

Kissat refutations of the two full rank-six inputs both replayed in `drat-trim`. Taking the union of this exclusion, the five-cube observation, and the imported upper bounds proves the theorem. See [verification](data/stage4/VERIFICATION.md) for inputs, proof checks and limits. The higher-rank grouped trials did not settle the remaining cases.

## Sources and credits

- Yancheng Jason Peng, *Frankl’s union-closed sets conjecture for families of at most 62 sets*, [doi:10.5281/zenodo.24386036](https://doi.org/10.5281/zenodo.24386036), 20 November 2026, Theorem 1.1, Lemmas 2.3 and 6.1, Proposition 6.2 and §8 (in particular Table 1). For the proofs and dependencies of the two rank-13 cases, see `RESULT-63-REDUCTION.md`. Section 9 explicitly leaves 63 unfinished.
- The internal stage-3 result and its tagged tables (2026-12-05) are campaign work that this note uses, not external pre-emption. This is a separate extension of that result, not a new public edition or a consolidation; no project DOI has been issued for it.
- OpenAI Responses API, gpt-6.2-sol high (task-specified provenance), assisted proof, experiment design, code, checking and exposition. No API spend telemetry was available. No human or Lean check of the theorem and nothing published.
