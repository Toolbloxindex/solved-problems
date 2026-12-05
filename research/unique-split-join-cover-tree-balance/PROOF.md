# Balance above 1/3 in cover trees with exactly one strict split–join pair, and equality in cover forests with at most one per component

## Result

Direct every cover of a finite poset $P$ upward. A **split** has at least two upper covers and a **join** has at least two lower covers. Count ordered pairs $(s,t)$ of a split and a join only when $s<t$ is strict. For distinct vertices, $p(x,y)$ is the probability that $x$ precedes $y$ in a uniform random linear extension. Write $\delta(P)=\max_{x\ne y}\min(p(x,y),p(y,x))$, with value zero if there are no pairs. Write $C_k$ for a $k$-element chain (allowing $k=0$), $T=C_2\sqcup C_1$, $\sqcup$ for disjoint union and $\oplus$ for ordinal sum.

**Theorem.** If the undirected cover graph of $P$ is a tree and there is exactly one strictly ordered split–join pair $(s,t)$, then some $p(x,y)$ belongs to $(1/3,2/3)$, so $\delta(P)>1/3$. Neither $s$ nor $t$ need be extremal.

**Corollary.** Among non-chains with forest cover graph in which each component has at most one strictly ordered split–join pair, equality $\delta=1/3$ holds precisely for
$$T,\qquad T\oplus C_k,\qquad C_k\oplus T,\qquad T\oplus C_k\oplus T\quad(k\ge1)$$
up to isomorphism. Every other non-chain in this class has $\delta>1/3$.

## Source and scope

Anish Gupta’s [Question 17](https://arxiv.org/abs/2607.23926v2) asks which finite non-chain posets have balance $1/3$. The corollary classifies equality in the specified cover forests. The general forest and poset questions remain open here.

## Proof

### 1. Shape and exact slot counts

**Shape.** The unique path from $s$ to $t$ is a directed spine $s=v_0<\cdots<v_B=t$, $B\ge1$. An off-path cover at an interior vertex creates another split below $t$ or another join above $s$. At $s$ let $A$ denote all incoming grafts and $U$ all outgoing grafts; at $t$ use $L$ for the incoming grafts and $D$ for the outgoing grafts. Here $U,L$ are nonempty. Each incoming graft is a forest of trees directed toward their greatest vertices and each outgoing graft is a forest of trees directed away from their least vertices. For $U$, a first reversal on a path away from $s$ would give another join above $s$. For $A$, a first reversal on a path traced backward from $s$ would give a split strictly below $s$ and hence below $t$. The dual arguments apply at $t$. Each of $A,U,L,D$ is autonomous: every outside vertex has a uniform relation (below, above or incomparable) to its members, by the unique tree paths. Conversely these four directed forest grafts and the spine give exactly one such pair: only the split at $s$ can reach a strictly higher join, and only the join at $t$ can be reached this way. In particular, $s$ can itself be a join and $t$ can itself be a split without creating additional strictly ordered pairs.

Fixing internal linear extensions of autonomous sets makes their ordered positions independent of those internal choices. Indeed one can replace the order filling the positions without changing any outside comparison, a bijection. This applies jointly to the disjoint grafts and to their ordinal $T$ blocks. Thus under the assumption $\delta(P)\le1/3$ (imposed henceforth), every graft has balance at most $1/3$. The rooted-forest lemma [F, §4], or Ma's series-parallel equality theorem [M, §3], gives the following options: $A,L$ are chains or $T\oplus C_k$; $U,D$ are chains or $C_k\oplus T$. For the application of [M], a rooted oriented forest is series-parallel by separating its components and removing their unique roots recursively. An outward forest cannot have a non-final $T$ block in the ordinal-sum description: a minimal vertex in the next block would have two lower covers. Dualize for the inward case.

**Slot exchange.** Write $P_{<x}$ and $P_{>x}$ for the strict down- and upsets of $x$. Suppose $x,c_1$ are incomparable, $P_{<x}\subseteq P_{<c_1}$, and $P_{>c_1}\setminus P_{>x}$ is the chain $c_2<\cdots<c_m$ (possibly empty). For $0\le i\le m$ let $q_i$ be the exact fraction of extensions with $i$ members of the list $c_1,\ldots,c_m$ before $x$. The slot exchange of [Z, §2] gives $q_{i-1}\ge q_i$ for $1\le i\le m$: in slot $i$, swap $x$ with $c_i$. No crossed element can be below $x$ (it would be below $c_i$), or above $c_i$ (it would be later in the list or above $x$); the original order rules out the other conflicts. The inverse at the first swap fails on any extension having $x$ before $z$ before $c_1$, where $z$ is in $P_{<c_1}\setminus P_{<x}$ or in $P_{>x}\setminus P_{>c_1}$. This order is consistent on the indicated three vertices, and an extension of an induced subposet extends to the whole poset. Either witness gives $q_0>q_1$. If the list consists of actual labels and this strict inequality holds, then
$$p(x,c_1)\ge2/3.\tag{1}$$
In fact if $q_0\le1/3$, each further increment $q_i$ is strictly less than $1/3$, so the cumulative fractions $p(x,c_i)$, followed by the terminal value $1$, cannot avoid $(1/3,2/3)$.

**Interpolation through an autonomous $T$.** Treat a fixed internal order of $T$ as three virtual consecutive ranks $j+1,j+2,j+3$ in the list; $x$ is incomparable to all of them. The slots have the same law for all three internal extensions of $T$. Write $g_j=\sum_{i=0}^{j-1}q_i$ (so $g_0=0$), the probability that $x$ precedes rank $j$ for $j\ge1$, and write $g_{m+1}=1$ when this list contains all the slots. Within $T$, the three actual probabilities $p(x,\text{lower}),p(x,\text{isolated}),p(x,\text{upper})$ are in nondecreasing order. The first and last are
$$g_j+q_j+q_{j+1}/3,\qquad g_j+q_j+q_{j+1}+2q_{j+2}/3,$$
and each of the two increments is $(q_{j+1}+q_{j+2})/3<1/3$. The strict bound follows from $q_0>0$, since $x$ is incomparable to the list. (The same reasoning applies when this list is just a prefix of interest and the last slot includes every later placement.) Consequently all three probabilities must lie on the same side of the forbidden open interval. We will use two bridges when the relevant $q_i$ are nonincreasing:

- If a list starts with $T$ and at least one actual probability there is at most $1/3$, its last actual probability is at most $1/3$. The increment from that probability to the next ordinary rank is $q_2/3+q_3\le(4/3)q_2\le1/6$, since $q_0+q_1+(2/3)q_2\ge(8/3)q_2$.
- If a list ends in $T$ after an ordinary rank $j\ge2$ with $g_j\le1/3$, the increment from $g_j$ to the first actual probability in $T$ is $q_j+q_{j+1}/3\le(4/3)g_j/j\le2/9$. The increment from the last actual probability to the terminal value $1$ is $q_{j+2}/3+q_{j+3}\le(4/3)q_{j+2}\le1/6$ if that last probability is at most $1/3$: its formula is at least $(8/3)q_{j+2}$.

In particular, (1) still works for a list ending in $T$ after at least two ordinary ranks, if its first rank is ordinary and the first-slot exchange is strict. Use virtual slots for the proof, not the assumption $\delta\le1/3$ on a virtual poset: only the actual labels are known to avoid the open interval.

### 2. One edge: neither extra graft is possible

Suppose $B=1$ and $A$ is nonempty. Let $\ell$ be the first element of $L$ if $L$ is a chain, or the lower member of the two-chain in the initial $T$ of $L$ otherwise. For any minimal $a'$ of $A$ we have $p(a',\ell)\ge2/3$ by (1): their downsets are empty; $\ell$'s private successors relative to $a'$ are a chain in $L$; and $a'$ has private successor $s$. The same argument will apply to this pair for any $B$.

Linearize $X=A\oplus\{s\}\oplus U$ by fixing internal graft orders, leaving $\ell$ and the other labels unchanged. When $B=1$, the only successors of $X$'s first rank that are not in $X$ are $t$ and $D$, and these are successors of $\ell$ too. All of $X$ is incomparable with $\ell$. Its virtual slot masses $q_0,\ldots,q_{|X|}$ for $\ell$ are nonincreasing by the exchange. The first position in $X$ precedes $\ell$ with probability at least $2/3$, since it is earlier than or equal to $a'$ in every extension and slot laws do not depend on internal choices. Thus $q_0\le1/3$. If $|L|>1$, $\ell$ has a private successor in $L$, giving $q_0>q_1$. If $|L|=1$, the inverse swaps between slots 0 and 1 and between slots 1 and 2 always work. In fact the first two ranks of $X$ are at or before $s$, and all successors of $\ell$ ($t$ and $D$) are after these two ranks; the earlier $X$ ranks also pose no obstruction to the inverse. Hence $q_0=q_1=q_2<1/3$, since $|X|\ge3$ and $q_3>0$. In either case, $q_i<1/3$ for all $i\ge1$.

Start with the first ordinary rank or with the actual probabilities of the initial $T$ in $A$ (at least one of these is at most $1/3$ by the pair $a',\ell$). Apply the initial bridge if needed, then the ordinary increments, then the terminal bridge if $U$ has a final $T$. There are at least two ranks ($A$ nonempty and $s$) before that terminal $T$, with $s$ or a subsequent ordinary rank immediately before it. All actual probabilities must stay at most $1/3$ and the last increment to $1$ is strictly less than $1/3$, a contradiction. Thus $A$ is empty, and dually $D$ is empty.

For completeness, the remaining one-edge count is our prior single-corridor argument [C, §1]. Before imposing $s<t$, shuffle $\{s\}\oplus U$ of size $h=1+|U|$ and $L\oplus\{t\}$ of size $k=1+|L|$. Of $H=\binom{h+k}{h}$ equiprobable words, exactly one (all right letters first) is removed. Again (1) gives $p(s,\ell)\ge2/3$, now using $s$ as a minimum and $U$ for private successors. Dually $p(u,t)\ge2/3$, where $u$ is the last of a chain $U$, or the upper member of the two-chain in its final $T$. Before conditioning on $s<t$, the chance that $s$ precedes the first right rank is $h/(h+k)$; the chance for the second right rank is bigger by $hk/[(h+k)(h+k-1)]$ (allow also a word starting right, left). The dual count is the same with $h,k$ exchanged. The selected $T$ elements have probability $1/3$ of being in the second relevant rank from the respective end. The forbidden word contributes to neither event. If $m$ of the two grafts have a $T$ block, this gives
$$p(s,\ell)+p(u,t)=\frac{H}{H-1}\left(1+\frac{m h k}{3(h+k)(h+k-1)}\right).$$
For $m=0$ this is at most $6/5$; otherwise $H\ge15$, and $hk/[(h+k)(h+k-1)]\le1/3$ gives at most $55/42$. Each is strictly below $4/3$, a contradiction.

### 3. Two or more edges: the two side grafts are small

Assume $B\ge2$. Linearize $D$ if needed. The list $v_1,\ldots,t,D$ is the private chain of $v_1$, with $v_1$ itself included, relative to any minimal element $a'$ of $U$. Their downsets both equal $A\cup\{s\}$. If $a'$ has a successor, it is private from $v_1$. Thus (1), using interpolation if $D$ has a final $T$ and noting that $v_1,\ldots,t$ has at least two ordinary ranks, gives $p(v_1,a')\le1/3$. If $U$ is a chain of size at least two, or $T$ without a chain prefix, it has a minimal $a'$ with nonempty chain upset. Then (1) applied to $x=v_1,c_1=a'$ in the actual poset gives $p(v_1,a')\ge2/3$, since $t$ is private from $a'$. So neither type is possible.

If $U=C_k\oplus T$ with $k\ge1$, let $a'$ be the first of the chain prefix and $b$ the lower element of the two-chain of $T$. We have $p(v_1,a')\le1/3$ as above and $p(v_1,b)\ge2/3$ by (1), now with a strictly larger downset for $b$ and its chain upset. Linearize $U$ and count the slots of $v_1$ in it. The exchange is strict at the first slot since $t$ is private. Therefore all rank probabilities in the ordinary prefix, including $g_k$, stay at most $1/3$. But $p(v_1,b)=g_k+q_k+q_{k+1}/3$ and, if $k\ge2$, the excess is at most $4g_k/(3k)\le2/9$, a contradiction. The only nonsingleton option is $C_1\oplus T$ of size four.

If $B\ge3$, even that option is impossible. The uniform order-polytope model assigns independent uniform coordinates in $(0,1)$ conditioned on the cover inequalities. Sorting gives a uniform random linear extension because every admissible coordinate-order chamber has the same volume. Given the coordinates $S<T'$ at $s,t$, the interior spine coordinates are the sorted values of $B-1$ independent uniforms on $(S,T')$, independently of the sorted $U$ coordinates, which are four sorted uniforms on $(S,1)$. This follows by factoring the constraints with endpoints fixed; within a graft any one internal chamber gives the same law of the sorted values. In the normalized interval $(S,1)$, the coordinate of $v_1$ is the minimum of $B-1$ independent uniforms compressed by the factor $(T'-S)/(1-S)<1$. The coordinate of $a'$ is the uncompressed minimum of four uniforms. Hence $p(v_1,a')>(B-1)/(B+3)\ge1/3$: without compression that is the probability that the minimum of all variables is in the first group, and compression strictly increases it at every interior pair of endpoints. This is a contradiction. By duality, the same conclusions hold for $L$ (its four-vertex option is $T\oplus C_1$).

### 4. Three or more edges: two-singleton gap count

For $B\ge3$ write $U=\{x\}$ and $L=\{y\}$. Fix internal extensions of $A,D$ to obtain the main chain $A,s,v_1,\ldots,t,D$. Let $a=|A|$, $d=|D|$, $M=a+B+1$ and $N=d+B+1$. There are $M$ insertion gaps for $y<t$, $N$ for $x>s$, and $B$ common gaps (from just after $s$ through just before $t$). Each choice gives one insertion order unless the two gaps coincide, which gives two. The total is $Q=MN+B$. If $1\le r\le M$ is a main chain rank up to and including $t$, then
$$p(y,\text{rank }r)=\frac{Nr+\max(0,r-a-1)}{Q}.$$
Indeed the first $r$ gaps are before that rank, with $\max(0,r-a-1)$ also available to $x$. The ordinary increments are bounded by $(N+1)/Q<1/3$ since $M,N\ge4$; rank 1 has probability $N/Q<1/3$, and rank $M$ has probability $1$. If $A$ starts with $T$, its first four slots each have mass $N/Q$ (they are before or at the gap just before the fourth rank, no later than just before $s$). In actual $T$ labels the starting probability is $4N/(3Q)<1/3$, the two interior increments are $2N/(3Q)$, and the increment from the last $T$ probability to rank 4 is $4N/(3Q)<1/3$ since $M\ge7$. Thus in either case a probability on an actual label is in $(1/3,2/3)$.

### 5. Two edges: a bounded exact residual

We first bound the endpoint grafts. For any $B$, if $a=|A|>0$ and either $|L|>1$ or $a\ge2$, then
$$p(\ell,s)\le1/3.\tag{2}$$
To see this, linearize only $A$ and use the slots of $\ell$ relative to the list $A,s$. As in the one-edge argument $q_0\le1/3$. The swaps across the first $a$ ranks give $q_0\ge\cdots\ge q_a$: while making these swaps, $s$ is still after $\ell$, so the successors of the swapped rank outside the list cannot obstruct the swap (they are all above $s$). There is no need to exchange across $s$. If $|L|>1$, a private successor of $\ell$ makes $q_0>q_1$ as before. If $|L|=1$ and $a\ge2$, the first two swaps are reversible as before and $q_{a+1}>0$, giving $q_0=q_1=q_2<1/3$. Starting with the first ordinary rank or the first $T$ and its initial bridge, one reaches the ordinary rank $s$ without crossing the open interval. This proves (2).

Now let $B=2$, and write $u=|U|,l=|L|\in\{1,4\}$. In the order-polytope model, the joint density of $S,T'$ is proportional to
$$S^a(1-S)^u(T')^l(1-T')^d(T'-S),\qquad 0<S<T'<1.$$
Indeed the graft volumes after fixing the endpoints contribute their interval lengths to the indicated powers, times constants determined by their internal order chambers; the sole interior spine vertex contributes $T'-S$. Put $x_0=S, y_0=T'-S, z_0=1-T'$. The density is proportional to $x_0^a z_0^d(y_0+z_0)^u(x_0+y_0)^l y_0$. Expand the two powers. All coefficients are nonnegative; each monomial gives a normalized Dirichlet component with parameters
$$(\alpha,\beta,\gamma)=(a+j+1,\ i+l-j+2,\ d+u-i+1),\qquad 0\le i\le u,\quad0\le j\le l.$$
For example, the density of $R=S/T'=x_0/(x_0+y_0)$ in a component is beta$(\alpha,\beta)$, by the change of variables $x_0=R h,y_0=(1-R)h$ with Jacobian $h$. The full law is a positive mixture of these beta laws.

If $l=1$, $p(\ell,s)=\mathbf E R\ge(a+1)/(a+u+l+3)$. With (2) this gives $a\le1$ for $u=1$ and $a\le2$ for $u=4$. The small $a=0,1$ cases omitted from (2) already satisfy these bounds. If $l=4$ and $a>0$, then $\alpha\ge2$ and $\beta\le10$, so in each component $R$ stochastically dominates beta$(2,10)$. For integer shapes one can couple the ratios of independent gamma variables by increasing the number of independent exponentials in the numerator and decreasing the number in the other summand of the denominator. Conditional on $R$, $\ell$ has the first or second of the four sorted $L$ coordinates with probabilities $2/3,1/3$; its chance of preceding $s$ is the increasing function $F(R)=1-(1-R)^3(1+R/3)$. Consequently
$$p(\ell,s)\ \ge\ \mathbf E_{W\sim\mathrm{beta}(2,10)} F(W)=1-\frac{10\cdot11\cdot12}{12\cdot13\cdot14}\left(1+\frac{2}{45}\right)=\frac{302}{819}>\frac13.$$
This contradicts (2), so $a=0$ when $l=4$. Dualize the three bounds for $d$.

There are eleven remaining inputs: $u=l=1$ with $0\le a,d\le1$; $u=4,l=1$ with $0\le a\le2$ and $d=0$; the three duals; and $u=l=4$ with $a=d=0$. The endpoint grafts here are chains. The following exact certificate checks every residual. Labels start at $0$ along the spine, then run successively through $A,U,L,D$ in ordinal block order, with each $T$ labeled lower, upper, isolated. The columns are the extension total and the count putting the indicated $x$ before $y$ (strictness is $e<3e_{xy}<2e$).

| $(a,u,l,d)$ | $(x,y)$ | $e$ | $e_{xy}$ |
|---|---:|---:|---:|
| $(0,1,1,0)$ | $(1,3)$ | 11 | 7 |
| $(0,1,1,1)$ | $(2,3)$ | 14 | 6 |
| $(0,1,4,0)$ | $(0,4)$ | 255 | 129 |
| $(0,1,4,1)$ | $(3,7)$ | 300 | 150 |
| $(0,1,4,2)$ | $(0,4)$ | 345 | 167 |
| $(0,4,1,0)$ | $(2,5)$ | 255 | 126 |
| $(0,4,4,0)$ | $(3,9)$ | 16641 | 8907 |
| $(1,1,1,0)$ | $(0,5)$ | 14 | 8 |
| $(1,1,1,1)$ | $(0,5)$ | 18 | 10 |
| $(1,4,1,0)$ | $(4,8)$ | 300 | 150 |
| $(2,4,1,0)$ | $(2,7)$ | 345 | 178 |

To replay, build the cover edges from the given blocks and spine. On a set of already placed vertices $J$, the completion count is 1 if all vertices are placed and otherwise the sum of the counts at $J\cup\{v\}$ for unplaced $v$ with all incoming prerequisites in $J$. Adding the prerequisite $x<y$ counts just the indicated comparison. The [replay](https://github.com/Toolbloxindex/solved-problems/blob/main/research/unique-split-join-cover-tree-balance/code/stage4_audit.py) counts every pair this way and separately lists all topological orders for these eleven inputs; it checks that the complete count vectors agree and generates [the certificate](https://github.com/Toolbloxindex/solved-problems/blob/main/research/unique-split-join-cover-tree-balance/data/stage4-residual.csv). The finite inputs have order at most 11. Their strictness also follows from Gupta's external classification through 14 [G, Proposition 3], since each has an induced $N$ and all his equality posets are series-parallel. We use the small direct recount here rather than depending on the larger census. This completes the proof of the theorem.

### 6. Equality in the stated forest class

In a forest, a split below a join gives an induced $N$: use the split, join, an off-path upper cover of the split and an off-path lower cover of the join. The unique tree paths give the three comparabilities and the three incomparabilities of $N$. Conversely suppose $a<t$, $s<t$, $s<z$ give an induced $N$. In the tree, the paths from $s$ to $t$ and $s$ to $z$ diverge at a split on the first path; the paths from $s$ and $a$ to $t$ meet at a join there. The split is strictly below the join, since otherwise $a<z$. Thus absence of such a pair is equivalent to being induced-$N$-free, and hence to being series-parallel [M, §2]. If one component has exactly one pair, its strictly balanced comparison persists in the full forest (restricting an extension to a disjoint component is uniform by shuffling). Otherwise the whole forest is series-parallel.

By [M, §3], every non-chain series-parallel poset with $\delta\le1/3$ is an ordinal sum of singletons and copies of $T$ with at least one $T$. In a forest, adjacent $T$ blocks give a cover four-cycle, and a $T$ flanked by two singleton neighbors gives two paths of covers between those neighbors. The only allowed positions for $T$ are at the ends. This leaves exactly the four stated forms. They are forests, are series-parallel, and attain equality by the three extensions of $T$ and the ordinal-sum rule. This proves the corollary.

### Precedence and project provenance

Zaguia [Z] gives the closed-interval bound for cover forests. [Martin Aigner (September 1985)](https://doi.org/10.1007/BF00333131) classifies width-two equality. Gupta [G] classifies equality through order 14 and gives the attaining family at every order. Ma [M] classifies series-parallel equality, which covers zero-pair forests by the induced-$N$ criterion. Ma [M80] also gives strict balance for every one-edge spine, by substitution into the four-element fence $N$. The one-edge count here is an independent proof of that known case. Longer spines contain an induced prime five-element subdivided $N$, outside the scope of Ma’s modular-closure theorem. The targeted search found no earlier proof of the combined all-orders result.

The Tomás Correia project’s linear-forest result (commit 5c2ed67), [finite-core result](https://doi.org/10.5281/zenodo.24866116) [F, §4], and extremal-endpoint corridor result [C, §1] are dated 5 December 2026. They supply the strict slot-exchange refinement, rooted-forest lemma and one-edge computation, respectively.

## Verification

Written proof independently reviewed by AI. Human expert and Lean verification are pending. Exact counts and an independent recount verify the eleven finite cases in the all-orders argument.

## References

- [G] Anish Gupta, [*Balance Constants, Majority Cycles, and the Gold Partition Conjecture through Fourteen Elements*](https://arxiv.org/abs/2607.23926v2), v2, 30 July 2026, Proposition 3 and Question 17 (source and poser). Statement adapted by the Tomás Correia research project.
- [Z] Imed Zaguia, [*The 1/3–2/3 Conjecture for Ordered Sets whose Cover Graph is a Forest*](https://arxiv.org/abs/1610.00809v3), Order 36 (2019), §2 and Theorem 6.
- [M] Nanjie Ma, [*A sharp 8/21 balance gap for series-parallel posets*](https://doi.org/10.5281/zenodo.24484692), CP77 v1, 23 November 2026, §§2–3.
- [M80] Nanjie Ma, [*A sharp 8/21 balance gap on the modular N-closure*](https://doi.org/10.5281/zenodo.24511532), CP80 v1, issued 24 November 2026 (PDF dated 25 November), Theorem 1.

## Credits and license

Statement by the Tomás Correia research project. OpenAI Responses API (GPT-6.2 Sol high) assisted the mathematical research, implementation, exposition and separate mathematical review on 5 December 2026. OpenAI Codex prepared this edition.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
