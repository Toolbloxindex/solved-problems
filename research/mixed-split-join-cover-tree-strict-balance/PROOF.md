# Balance above 1/3 outside two mixed split–join cover-tree patterns, with necessary graft conditions for equality

## Result

Let $P$ be a finite poset with a tree as its undirected cover graph, with covers directed upward. A split has at least two upper covers and a join has at least two lower covers. Suppose the complete set of **strict** split–join pairs is
$$\{(s,t),(s,v),(u,t)\},\qquad s\parallel u,\quad t\parallel v.$$
Let $k,\ell,r$ be the numbers of edges on the directed paths $s\to t$, $s\to v$, $u\to t$, respectively. For a uniform linear extension, write $p(x,y)=\Pr(x\prec y)$ and $\delta(P)=\max_{x\ne y}\min(p(x,y),p(y,x))$.

**Theorem.** If $k\ge2$, $\max(\ell,r)\ge3$, or $\ell=r=1$, then $\delta(P)>1/3$.

Consequently, a putative equality tree with the indicated incidence has $(k,\ell,r)=(1,1,2)$ or $(1,2,2)$ up to duality. It also has no extra outgoing branch at $s$ or extra incoming branch at $t$. If $\ell=2$, the forest grafted inward at $v$ off the path is either a singleton or $T\oplus C_1$, where $T=C_2\sqcup C_1$, and the incoming forest at $s$ is nonempty. If $\ell=1$, the graft at $v$ is a singleton and the incoming forest at $s$ is empty. The dual restrictions hold on the other side. This is a restriction of Anish Gupta's Question 17 [G] and leaves the two indicated one-edge patterns, other split–join incidence patterns, and the general equality question open.

## Source and scope

Anish Gupta’s Question 17 asks whether the equality classification through order 14 holds at every order. Gupta’s Proposition 3 and Corollary 6 already give strictness through order 14 for these trees, which have width at least three. Zaguia gives the closed-interval bound for cover forests. Here the path-length bound holds at every order for the specified incidence. Equality in the two remaining patterns, other incidences and the unrestricted equality locus remain open. [Gupta, Question 17](https://arxiv.org/abs/2607.23926v2) · [Zaguia, Theorem 6](https://arxiv.org/abs/1610.00809v3)

## Proof

### 1. Geometry and the slot rule

The three strict pairs force four distinct endpoints. The paths from $s$ to $t$ and $v$ must diverge at $s$. A later divergence would give a different split below $v$. The paths from $s$ and $u$ to $t$ must merge at $t$, or there would be another join above $u$. The two outer paths cannot meet elsewhere because the cover graph is a tree. An interior vertex on any of the three paths cannot have another cover edge. Such an edge would create a new split below a listed join or a new join above a listed split.

Denote the inward grafts at $s,u,v$ by $A,B,L$ and the outward grafts at $t,v,u$ by $D,E,U$. Here $L,U$ are nonempty because $v$ is a join and $u$ a split. Any further graft into $t$ is oriented inward. Tracing any path backward from $t$ in such a graft, the first reversal would make a different split below $t$. The same argument applies inward at $s,u,v$ and, after dualizing, to the outward grafts. All are autonomous, since outside comparisons use the unique path through their attachment vertex. No additional branch out of $s$ or into $t$ is needed for the incidence. If there is one into $t$, both terminal joins $t,v$ have a path from a minimum with exactly one upper cover at every vertex before the join, via the extra graft at $t$ and the graft $L$ at $v$. Then Stage 5 gives strictness. The extra outgoing branch at $s$ is dual. We omit both branches from the remaining proof.

Assume $\delta(P)\le1/3$. Autonomous grafts have uniform internal extensions even after conditioning on their occupied positions. Ma's series-parallel equality theorem [M, §3] then restricts the inward forms to $C_h$ or $T\oplus C_{h-3}$ and the outward forms to their duals. Indeed the grafts are disjoint unions of rooted trees oriented all inward or all outward, hence series-parallel. In the inward orientation, any $T$ block with an earlier block would give a vertex two upper covers. The outward argument is dual. Here $C_h$ denotes an $h$-vertex chain including $C_0$ when empty, $\oplus$ is ordinal sum and $\sqcup$ is disjoint union.

We use the reviewed two-rank rule [S, §1]. For incomparable $x,c$, let $D_<(x)$ and $U_>(x)$ denote the strict downset and upset. Suppose $D_<(x)\subseteq D_<(c)$ and the list made from $c$ followed by $U_>(c)\setminus U_>(x)$ is a chain, possibly with an autonomous terminal $T$ after at least two ordinary ranks. If the list has at least two ranks and $p(x,c)\le1/3$, the first two slot masses are both $1/3$ and $p(x,c_2)=2/3$ at the second ordinary rank. If $x$ has a private successor relative to $c$, the first slot swap is strict and thus $p(x,c)\ge2/3$. For a one-rank list this last conclusion follows from the one-rank injection and $p(x,c)\ge1/2$. We also use the dual rule. These are equality refinements of Zaguia's swap [Z, §2].

Use the uniform order-polytope model for counts below. Independent continuous uniform coordinates in $(0,1)$, conditioned on the cover inequalities, induce the uniform linear extension because the order chambers have equal volume. With an attachment coordinate fixed, an inward or outward graft of $h$ points contributes the corresponding interval length to power $h$ times its internal order volume on $(0,1)$. The ordered coordinates in the graft have the usual uniform order-statistic law. Given its internal extension, its label of rank $j$ has expected normalized coordinate $j/(h+1)$. Conditional independence of disjoint branches in the arguments below follows by factoring the inequalities at the fixed attachment points.

### 2. Subdivided center or two single-edge outer paths

Suppose $k\ge2$. If $\ell\ge2$, the first successors on the two paths from $s$ have the same strict downset and disjoint, nonempty private upsets. Both lists reach a terminal join before entering the corresponding outward graft. They have two ordinary ranks before any final $T$. The slot rule forces each first successor to have probability at least $2/3$ of preceding the other. Thus $\ell=1$, and dually $r=1$.

Whenever $\ell=1$, including for $k=1$, let $a$ be the minimum of a chain $L$, or the lower label of the two-chain in its initial $T$. Let $m$ be selected the same way in $A$, using $m=s$ for an empty $A$. Both have empty downsets. Their common upset is $\{v\}\cup E$. The private list starting at $a$ is an ordinary chain in $L$, and $m$ has a private successor on the central path. Hence $p(m,a)\ge2/3$. The private list starting at $m$ comprises its selected chain through $A$, the center $s\to t$, and $D$. It has at least two ordinary ranks before any final $T$. Apply the slot rule to $p(a,m)\le1/3$. It forces $a$ to have no private successor and forces $p(a,c_2)=2/3$ for the second vertex $c_2$ of the list. Our choice of $a$ implies $L=\{a\}$.

Write $S,V,H$ for the coordinates of $s,v,t$. If $|A|=h\ge2$, the second selected label is in $A$. Its mean rank is $2$ in a chain and $8/3$ (the upper label of the initial $T$) in the other form. In both cases its mean normalized rank is at most $2/3$. Given $S,V,H$, $a$ is independent and uniform on $(0,V)$, and the second label is below $S<V$. It follows that $p(a,c_2)\le(2/3)\mathbb E[S/V]<2/3$. If $A$ is a singleton, $c_2=s$. At fixed $V,H$, the conditional density of $S$ is proportional to $S(H-S)^{k-1}$ on $(0,\min(V,H))$. The nonincreasing factor $(H-S)^{k-1}$ lowers the mean weakly from the density proportional to $S$, which has normalized mean at most $2/3$ relative to $V$. This bound is strict when $H<V$, an event of positive probability because $t$ and $v$ are incomparable. This contradicts $p(a,s)=2/3$ in the singleton case. For the tilt, an increasing function and a decreasing weight have nonpositive covariance by averaging the product of their differences at two independent draws. Thus $A$ is empty.

If $r=1$, the dual argument makes $D$ empty and $U=\{w\}$. With both outer paths of length one, the core now has central ranks $s=v_0<v_1<\cdots<v_k=t$ and four additional covers $s<v$, $a<v$, $u<t$, $u<w$, with $B$ below $u$ and $E$ above $v$. The two equalities from the first slot masses are
$$p(a,s)=p(t,w)=1/3.\tag{1}$$

### 2.1. Centers of at least six edges

We first have $p(v_1,v)>1/3$. Fix $V,H$. On the event $V<v_1$, only $s$ among the $k$ central ranks before $t$ lies below $V$. Conditional on this event, $s$ is uniform on $(0,V)$: the remaining ranks on the path have constraints above $V$ independent of where $s$ lies in that interval. The singleton $a$ is independent and uniform on that same interval, so this event contributes $\tfrac12\Pr(V<v_1)$ to $p(a,s)$. On the complement there is also a strictly positive contribution to $p(a,s)$, since $a\prec s\prec v_1\prec v$ respects the induced order and can be extended to $P$. Now (1) gives $p(v_1,v)>1/3$ and hence $p(v_1,v)\ge2/3$. At the other end, the slot rule in the dual for $x=t,c=v$ applies with one private successor of $v$ (the point $a$) and a private successor of $t$ (for instance $u$). The dual downset of $t$ is empty. Thus $p(t,v)\le1/3$.

It remains to bound each gap $\Pr(v_j\prec v\prec v_{j+1})$ for $1\le j\le k-1$. There are $n=k-1$ interior central coordinates. Conditional on $S,H$, they are sorted independent uniforms on $(S,H)$, independent of $V$ with density proportional to $V(1-V)^d$ on $(S,1)$, where $d=|E|$. The factor $V$ is from $a$. Only $V<H$ contributes to a gap; on this event the rescaled value $x=(V-S)/(H-S)$ has a positive mixture of beta densities with parameters $(1,b)$ and $(2,b)$ for integers $b\ge1$. This follows by expanding
$$(S+(H-S)x)(1-H+(H-S)(1-x))^d$$
in nonnegative multiples of $(1-x)^i$ and $x(1-x)^i$. Conditional on $x$, the number of interior ranks below $V$ is binomial$(n,x)$. Its mass at $j$ after beta mixing with parameters $(\alpha,b)$ is
$$p_{n,\alpha,b}(j)=\binom{n}{j}\frac{\mathrm B(j+\alpha,n-j+b)}{\mathrm B(\alpha,b)}.$$

For $n\ge5$, this mass is strictly below $1/3$ for all $1\le j\le n$ and $\alpha\in\{1,2\}$. For $\alpha=1$ the masses are nonincreasing in $j$, and the $j=1$ mass is $nb/[(n+b-1)(n+b)]$, maximized at $b=n-1,n$ with value $n/[2(2n-1)]<1/3$. For $\alpha=2$, the ratio of the mass at $b+1$ to that at $b$ exceeds one exactly when $2n-j(b+2)>0$. For $j=1$ the maximum is at $b=2n-2,2n-1$ and equals $4n(2n-1)/[3(3n-2)(3n-1)]<1/3$, using $n^2-5n+2>0$. For $n=5$, the maxima for $j=2,3,4,5$ are $5/21,3/14,5/21,2/7$. For larger $n$, conditioning on the next Bernoulli trial gives
$$p_{n+1,\alpha,b}(j)=\frac{n-j+b}{n+\alpha+b}p_{n,\alpha,b}(j)+\frac{j-1+\alpha}{n+\alpha+b}p_{n,\alpha,b}(j-1)$$
for $2\le j\le n$, and only the second term for $j=n+1$. The coefficients used are nonnegative and sum to less than one. This proves the bound by induction. It holds for each mixture and therefore for the unconditional gap, including the possibility $V\ge H$ which contributes zero. The sequence from $p(v_1,v)\ge2/3$ to $p(t,v)\le1/3$ cannot avoid $(1/3,2/3)$ with these gaps. This eliminates $k\ge6$.

### 2.2. Centers of one to five edges

Put $b=|B|$ and $d=|E|$ (these parameters are graft sizes here). The joint density of $S,V,H$ is proportional to
$$(H-S)^{k-1}\,V(1-V)^d\,g_b(H),\qquad 0<S<\min(V,H),\quad 0<V,H<1,
\quad g_b(H)=\int_0^H z^b(1-z)\,dz.$$
For $g_b$ the factors correspond to $u$ with its $b$-point graft below it and the singleton $w$ above it. Other constants from internal graft orders cancel. The comparison $q=p(a,s)$ is $\mathbb E[S/V]$. We show $q$ is nondecreasing in both graft sizes, which allows uniform cutoff tests with the opposite graft empty.

* Given $H$, the density of $S$ is $(H-S)^{k-1}$ on $(0,H)$ times a positive function of $S$ independent of $H$. Increasing $H$ tilts this density by an increasing likelihood ratio on the original support and adds mass above that support. Thus $S$ increases stochastically. Given $S,H$, the conditional mean of $S/V$ is $(d+2)S/(1+(d+1)S)$, increasing in $S$, by integrating $V(1-V)^d$ over $(S,1)$. Increasing $b$ tilts the marginal of $H$ by $g_{b+1}(H)/g_b(H)$, an increasing function: it is the mean of $z$ with density proportional to $z^b(1-z)$ truncated at $H$. Therefore $q$ increases weakly with $b$.
* Given $H,V$, put $R=H/V$. The conditional density of $S/V$ is proportional to $(R-x)^{k-1}$ on $(0,\min(1,R))$, so its mean increases weakly with $R$ by the same likelihood-ratio comparison. Given $V$, the density of $R$ is proportional to $g_b(VR)\int_0^{\min(1,R)}(R-x)^{k-1}\,dx$ on $(0,1/V)$. Since $g_b(h)$ is proportional to $h^{b+1}[(b+2)-(b+1)h]$, increasing $V$ tilts this density by a decreasing likelihood ratio and truncates its upper end. Hence the conditional mean $\mathbb E[S/V\mid V]$ decreases weakly with $V$. Increasing $d$ tilts the marginal of $V$ by the decreasing function $1-V$, so increases $q$ weakly.

The likelihood-ratio claims follow by taking the covariance of any increasing test function with the indicated tilt on the common support, and accounting for the ordered portion outside that support. They also apply when either graft has a $T$ block, since the internal order volume cancels in the conditional density. The exact counts for $q$ at $(b,d)=(0,\max(0,k-2))$ are

| $k$ | $d$ | $q$ |
|---:|---:|---:|
| 1 | 0 | 26/61 |
| 2 | 0 | 58/169 |
| 3 | 1 | 339/1003 |
| 4 | 2 | 263/783 |
| 5 | 3 | 1583/4727 |

Each exceeds $1/3$. Dualize to use the other equality in (1). For $k=1,2$ this is already impossible. For $k=3,4,5$ we must have $0\le b,d<k-2$. These grafts are chains because their sizes are at most two. This leaves $1+4+9=14$ diagrams of order at most 14. The [exact certificate](https://github.com/Toolbloxindex/solved-problems/blob/main/research/mixed-split-join-cover-tree-strict-balance/data/stage6-audit.txt) gives the total $e$ and a pair count $e_{xy}$ with $e<3e_{xy}<2e$ for each. The construction uses central labels $0,\ldots,k$, then $a,v,u,w$, then labels for the chains $B,E$ in attachment order. The total and a prescribed pair count follow from the same recurrence. For an ideal $I$ sum the completion counts over choices of a vertex outside $I$ all of whose prescribed predecessors are in $I$, with count 1 at the full ideal. Add the relation $x<y$ for a pair count. This finishes the proof for single-edge outer paths and for subdivided centers.

### 3. Outer paths of at least two edges at a one-edge center

Suppose $k=1$ and $\ell\ge2$, and write $x$ for the last interior rank on $s\to v$. In the dual, the list starting at $x$ goes backward through the interior ranks and $s$ to the incoming graft $A$. It has at least two ordinary ranks before any terminal $T$. For any maximum $z\in L$, $x,z$ have the same strict upset in $P$, namely $\{v\}\cup E$, so the dual list is private when comparing them.

If $|L|>1$, choose a maximum $z$ with a predecessor. The dual rule applied to the list starting at $x$ forces $p(x,z)\ge2/3$, using a private predecessor of $z$ for the strict swap. In most graft forms the rule also applies in the other direction. For a chain choose its last rank, for $T$ choose the upper label of its two-chain, and for $T\oplus C_j$ with $j\ge2$ choose the last chain rank. In each of these cases the dual list starting at $z$ has at least two ordinary ranks or is an ordinary chain, and $x$ has the private predecessor $s$. This would force $p(z,x)\ge2/3$ as well. The one exceptional form is $L=T\oplus C_1$, when the list starting at $z$ has one ordinary rank before $T$. At fixed $S,V$, $z$ is the maximum of four independent uniforms on $(0,V)$, independent of the interior path coordinates. The coordinate of $x$ is the maximum of $\ell-1$ uniforms on $(S,V)$. It is a strictly upward shift under the coupling that rescales those uniforms from $(0,V)$. Therefore
$$p(x,z)<\frac{4}{4+\ell-1}\le\frac23\qquad(\ell\ge3).$$
The fraction is the chance that the largest among all the unshifted uniforms is in the four-point group. Strictness follows from $0<S<V$ and the positive density in the interval of the increase. This excludes the exceptional graft when $\ell\ge3$.

Suppose instead $\ell=2$, $L=T\oplus C_1$, and $A$ is empty. Let $z'$ be the upper label of the two-chain of $T$. The dual downset of $x$ is contained in that of $z'$, and the dual list of $z'$ relative to $x$ has two ordinary ranks. The private predecessor $s$ of $x$ makes the first swap strict, forcing $p(z',x)\ge2/3$. At fixed $V,H$, $(S,X)$, where $X$ is the coordinate of $x$, are two sorted uniforms on $(0,V)$ subject to $S<H$. For $H\ge V$ the conditional chance that $z'$ precedes $x$ is $1-\mathbb E[(Z'/V)^2]=2/3$. Indeed $z'$ has rank 2 or 3 among the four $L$ labels with probabilities $1/3,2/3$, and the corresponding mean squared normalized coordinates are $2\cdot3/(5\cdot6)$ and $3\cdot4/(5\cdot6)$. When $H<V$, truncating the minimum of the two uniforms moves it strictly down in stochastic order. Given this minimum, the maximum is uniform up to $V$ and likewise moves strictly down. The graft $L$ remains independent given $V,H$, so the comparison probability strictly decreases, since the rank mixture for $z'$ has positive density throughout $(0,V)$. It follows that $p(z',x)<2/3$ because $H<V$ has positive probability. Hence $A$ is nonempty in this case too.

If $L$ is the singleton $a$, the one-rank swap in the dual gives $p(a,x)\ge2/3$. Applying the two-rank rule in the dual to the list starting at $x$ now forces $p(x,a)=1/3$. Given $S,V$, $a$ is uniform on $(0,V)$ and $x$ is the last of $\ell-1$ ordered uniforms on $(S,V)$. Consequently
$$p(x,a)=\frac1\ell\mathbb E[1-S/V]<\frac1\ell.$$
This rules out $\ell\ge3$. At $\ell=2$ it forces $\mathbb E[S/V]=1/3$. If $A$ were empty, conditional on $H,V$ the density of $S$ would be proportional to $V-S$ on $(0,\min(H,V))$. Its mean is $V/3$ on $(0,V)$ and strictly below $V/3$ when truncated at $H<V$. The truncation event has positive probability because $t$ and $v$ are incomparable. Thus $A$ cannot be empty. Dualize to handle $r$. This proves the theorem and the additional restrictions stated above.

The project’s [fed-terminal and shared-endpoint theorem (5 December 2026)](https://doi.org/10.5281/zenodo.24866951) supplies the slot and fed-terminal lemmas in §§1–2. The project’s linear-forest (commit 5c2ed67), [finite-core](https://doi.org/10.5281/zenodo.24866116), extremal-endpoint and [one-pair](https://doi.org/10.5281/zenodo.24866713) results are also dated 5 December 2026.

## Verification

Written proof independently reviewed by AI. Human expert and Lean verification are pending. Exact finite checks support the unbounded theorem and certify the 14 finite residual diagrams.

## References

- [G] Anish Gupta, [*Balance Constants, Majority Cycles, and the Gold Partition Conjecture through Fourteen Elements*](https://arxiv.org/abs/2607.23926v2), 30 July 2026, Proposition 3 and Question 17 (problem and poser).
- [Z] Imed Zaguia, [*The 1/3–2/3 Conjecture for Ordered Sets whose Cover Graph is a Forest*](https://arxiv.org/abs/1610.00809v3), Order 36 (2019), §2 and Theorem 6.
- [M] Nanjie Ma, [*A sharp 8/21 balance gap for series-parallel posets*](https://doi.org/10.5281/zenodo.24484692), CP77, 23 November 2026, §§2–3.
- [S] Tomás Correia research project (statement author), [*Strict balance for cover trees with two fed terminal joins or a shared split–join endpoint*](https://doi.org/10.5281/zenodo.24866951), 5 December 2026, §§1–2.

## Credits and license

Statement by the Tomás Correia research project. OpenAI Codex (GPT-6) assisted literature screening, derivation, exact replay and exposition. Separate OpenAI Codex sessions performed independent AI review and publication preparation.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
