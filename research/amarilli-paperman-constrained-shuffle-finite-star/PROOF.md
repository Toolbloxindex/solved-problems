# Constrained shuffle for finite stars

## Result

Let $A$ be a finite alphabet and $F\subseteq A^*$ a finite language. Suppose some letter $a\in A$ occurs in a word of $F$ and $F\cap a^+=\varnothing$. For this fixed $F$, deciding whether a given tuple of words over $A$ has a shuffle in $F^*$ is NP-complete under polynomial-time many-one reductions. In a shuffle, each input letter is consumed exactly once, in order within its source word.

This proves [Amarilli and Paperman's Conjecture 3.10, ICALP 2018, p. 115:6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol107-icalp2018/LIPIcs.ICALP.2018.115/LIPIcs.ICALP.2018.115.pdf#page=6). Their [problem list](https://paperman.name/prob/dag_page/main.html#hardness-results) suggests enforcing a maximal letter-consumption rate. The reduction uses a weighted balance to enforce that rate and a midpoint argument to recover bins.

## Proof

### An extremal letter count

Choose $u\in F$ maximizing the ratio of $a$'s to other letters among nonempty generators. The denominator is positive on every such generator. The hypothesis gives a positive maximum. Write $P=|u|_a>0$, $Q=|u|-P>0$, $P/Q=p/q$ in lowest terms, and $v=u^{(-a)}$ for the word obtained by deleting the $a$'s. Define
$$
  \Phi(w)=q|w|_a-p|w|_{A\setminus\{a\}}, \qquad d=qP=pQ>0.
$$
Every generator has nonpositive balance, including the empty generator. Let $F_0$ be the generators with zero balance, and let $M$ be the maximum absolute balance on their prefixes, including the empty prefix. An accepted word of total balance zero factors solely into generators in $F_0$, since a sum of nonpositive integers is zero only when each summand is zero. Each prefix of the word has absolute balance at most $M$ because the complete factors contribute zero and the remaining prefix lies in one factor. This covers the empty word and allows any number of empty factors.

### Construction

The source is unary 3-PARTITION with a positive target $T$ and $3m$ indexed positive items $x_j$, $T/4<x_j<T/2$, and $\sum_jx_j=mT$. The question is whether the indices split into $m$ triples each of sum $T$. Strong NP-completeness gives NP-hardness because one can start with instances whose numbers are polynomially bounded and write them in unary at polynomial cost [Garey and Johnson, Theorem 4.4](https://perso.limos.fr/~palafour/PAPERS/PDF/Garey-Johnson79.pdf#page=55)

Use $n=3m$, $S=\lceil(n+2)M/d\rceil+1$, and $C=dS$. The shuffle equivalence below holds for any finite list of positive items with sum $mT$ whenever $C>(n+1)M$, without the size window. Output the filler and the $n$ item words
$$
 f=(v^{ST}a^{PST})^m,\qquad
 w_j=a^{PSx_j}v^{Sx_j}.
$$
Each output word has balance zero. For fixed $F$, the coefficients and $M$ are constants and $S=O_F(n+1)$. The total number of output letters is $2(P+Q)SmT$, polynomial in the explicitly unary input length since $mT=\sum_jx_j$. Writing the word tuple with a fixed alphabet encoding takes polynomial time. Malformed or out-of-promise source inputs are rejected in polynomial time and mapped to the one-word tuple $(a)$, which is a NO instance because every nonempty generator contains a letter other than $a$. If $m=0$ is allowed, its well-formed instance is trivially YES and the construction emits only an empty filler.

### Completeness

Suppose the items partition into $m$ bins of sum $T$. In the first half of each filler block, use $v^{ST}$ from the filler and the pure-$a$ runs from the items of the corresponding bin. Take the items in any order. For item $j$, interleave its $a^{PSx_j}$ with the next $v^{Sx_j}$ of the filler to form $u^{Sx_j}$. Route the $a$-positions of each copy of $u$ to item $j$ and its remaining positions to the filler. In the second half of the same block, use the pure-$a$ run of the filler and the $v$ runs of those items in the same order. Reverse the routing to form the same $u^{Sx_j}$ for each item. Since each bin sums to $T$, these phases use exactly the two halves of the filler block. The resulting shuffle is $u^{2mST}\in F^*$, with the order of every non-$a$ letter preserved.

### Soundness

Fix any successful shuffle and record the source index used at each step. After each filler block define a boundary time to be the first step count at which the whole filler prefix through that block was consumed. The initial boundary time is zero. Each midpoint is the first step count at which the filler has consumed exactly the first half of the block. At the two adjacent boundaries the filler has balance zero, and at the midpoint it has balance $-CT$. Through every item word the prefix balance increases to its peak $Cx_j$ during the $a$-run and then decreases to zero. At each boundary, the item balances therefore sum to at most $M$, and each is itself at most $M$. At each midpoint the item balances sum to at least $CT-M$. These inequalities use the prefix bound on the accepted output, whose balance is the sum of those of the source prefixes.

The turning time of item $j$ is the first time its pure-$a$ run is completed. This is a single time even when the shuffle waits before using the first letter of $v$. Put $j$ in $J_k$ if its turning time is strictly after the previous boundary of block $k$ and at or before the ending boundary. For any item turning at or before the previous boundary, its midpoint balance is at most its previous-boundary balance. For any item turning strictly after the ending boundary, its midpoint balance is at most its ending-boundary balance. Each remaining item has balance at most $Cx_j$. Consequently
$$
 CT-M\le C\sum_{j\in J_k}x_j+nM .
$$
The strict bound $C>(n+1)M$ and integrality give $\sum_{j\in J_k}x_j\ge T$. The sets $J_k$ are disjoint, and the total item sum is $mT$, so every bound is an equality. Since all sizes are positive, the sets contain every item. The argument works even if some items still have letters left at the last filler boundary. The source size window implies each bin of sum $T$ has exactly three items, since two are too small and four are too large. For $T=0$ under the positive item and total-sum conditions there are no items. The equivalence then holds with empty bins and an empty shuffle.

### Constant scale

In the same midpoint estimate, sum the balances of the already-turned items at the left boundary and those of the late-turning items at the right boundary. Nonnegativity makes each of these sums at most $M$. This gives the sharper inequality $CT-M\le C\sum_{j\in J_k}x_j+2M$. Thus one can also take $S=\lfloor 3M/d\rfloor+1$, a constant depending only on $F,a$, with output length linear in the unary input length. The Lean equivalence uses the scale stated in the construction.

Membership in NP follows by taking the list of source indices as a certificate and testing the resulting word for membership in the fixed regular language $F^*$. Hardness for constrained topological sort follows by taking the input DAG to be a disjoint union of paths.

## Verification

Machine-reviewed only. Lean 4.33.1 kernel-checks the indexed reduction equivalence and emitted length, including an independent rerun by Gemini 4 Neon. The complexity-theoretic wrapper and constant-scale refinement were checked in prose. Human specialist review and full formalization of the complexity claim remain pending. See [replay instructions](REPLAY.md).

OpenAI Codex (GPT-6, December 2026) audited the reduction, developed the Lean and Python artifacts, and prepared the exposition. A separate Codex session produced an independent mathematical audit, independent exact checks, and a Lean replay. Gemini 4 Neon performed an independent cross-family mathematical audit and ran Lean 4.33.1 directly on the reduction source. The author takes responsibility for the content as published.
