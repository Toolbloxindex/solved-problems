# The 1/3 equality cases for directed-spine cover forests and strict balance for pendant stems with an outward leaf before the join and an inward leaf at it

## Result

For a finite poset $P$ let $p(a,b)$ be the probability that $a$ precedes $b$ in a uniform random linear extension. Its balance constant is $\delta(P)=\max_{a\ne b}\min(p(a,b),1-p(a,b))$, with an empty maximum set to zero. Direct the cover edges upward. Write $C_k$ for a $k$-element chain, $\sqcup$ for disjoint union, and $\oplus$ for ordinal sum.

**Theorem.** (1) Suppose the cover graph of a finite poset contains a directed cover path $x_1<\cdots<x_n<t$, $n\ge1$, and a leaf $w$ outside the path with cover $w<t$. Every neighbor of $x_i$ off that path is a leaf of the whole undirected cover graph. At least one of those leaves is above its attachment vertex $x_i$. Then $\delta(P)>1/3$. For $n\ge6$,
$$
\delta(P)\ge \frac{565}{1642}>\frac13 .
$$
The rest of the cover graph may attach at $t$ with any orientation. Both claims hold for the order dual.

**Theorem.** (2) Suppose $P$ is a finite non-chain cover forest in which every component has a directed cover path such that every vertex off the path is a leaf adjacent to the path. A path consisting of one vertex is allowed. Then $\delta(P)\ge1/3$, with equality up to isomorphism precisely for
$$
T,\qquad T\oplus C_k,\qquad C_k\oplus T,\qquad T\oplus C_k\oplus T,
\qquad T=C_2\sqcup C_1,\quad k\ge1.
$$
This determines the indicated restriction of Anish Gupta's Question 17. The full cover-forest equality problem and Gupta's general question remain open here.

## Source and scope

Anish Gupta's Question 17 asks what finite non-chain posets attain balance $1/3$. Gupta establishes attainment for the relevant ordinal sums at every order and verifies necessity through order 14. Zaguia proves the $1/3$ lower bound for all non-chain cover forests, and Aigner gives the width-two equality classification (1985, [A note on merging](https://doi.org/10.1007/BF00333131)). These results have precedence in their respective scopes.

The equality theorem here requires a directed cover path with only pendant leaves off it in each component. The separate strictness theorem and its dual use the specified pendant stem in any finite poset, with arbitrary attachments at its terminal vertex. Unrestricted cover-forest equality and Gupta's question for all finite posets remain open here.

## Proof

### 1. Exact conditional comparisons along the path

If some path vertex has two off-path leaves oriented the same way, their transposition is a poset automorphism, so their comparison has probability $1/2$. Suppose henceforth that at each $x_i$ the numbers $a_i,b_i$ of inward and outward leaves lie in $\{0,1\}$. The theorem assumes that some $b_i=1$.

Assign independent uniform coordinates in $(0,1)$ and condition on the cover inequalities. The relative coordinate order is a uniform linear extension since each allowed order chamber has volume $1/|P|!$. Let $H$ be the coordinate of $t$. Given $H=h$, let $X_i$ denote the coordinate of $x_i$ divided by $h$. The stem coordinate density on $0<X_1<\cdots<X_n<1$ is proportional to
$$
f_h(X)=\prod_{i=1}^{n}X_i^{a_i}(1-hX_i)^{b_i}.
$$
Each inward leaf contributes the available interval length $hX_i$, while each outward leaf contributes $1-hX_i$. The coordinates outside the stem contribute a factor depending only on $h$ because all remaining cover constraints involving the stem or $w$ go through $t$. At fixed $h$ the coordinate of $w$ is uniform on $(0,h)$ independently of the stem. Hence $p(w,x_i)=\mathbb E X_i$. All bounds below apply after averaging over the actual law of $H$, including exterior attachments that have both edge directions.

### 2. A uniform gap estimate for long paths

Set $X_0=0$, $X_{n+1}=1$, $p_i=\mathbb E X_i$ and $g_j=p_{j+1}-p_j$. Write
$$
c_m=\int_0^1(1-u^2)^m\,du
    =\prod_{r=1}^m\frac{2r}{2r+1},\qquad c_0=1 .
$$
The recurrence for the integral follows by integrating the derivative of $u(1-u^2)^m$. We show that
$$
g_j\le c_jp_{j+1},\qquad g_j\le c_{n-j}(1-p_j).
\tag{1}
$$

For the first bound with $j\ge1$, fix $H=h$ and $X_{j+1}=z$. The case $j=n$ uses $z=1$. The first $j$ coordinates divided by $z$ have the ordered density proportional to $\prod_{i\le j}u_i^{a_i}(1-hzu_i)^{b_i}$. Use as a reference the sorted values of $j$ independent variables with density $2(1-u)$ on $(0,1)$. The likelihood ratio is proportional to the product of $u_i^{a_i}(1-hzu_i)^{b_i}/(1-u_i)$, a coordinatewise nondecreasing function. The reference law is associated. Indeed, the sorted ranks are nondecreasing in each independent input, and increasing functions of independent inputs have nonnegative covariance. This last assertion follows by induction from the one-variable identity $2\operatorname{Cov}(F(Z),G(Z))=\mathbb E[(F(Z)-F(Z'))(G(Z)-G(Z'))]$ for an independent copy $Z'$, using conditional covariance. Truncating the likelihood ratio and taking limits justifies its use when unbounded. Thus reweighting increases the expected maximum. The reference expected distance of the maximum from $1$ is $c_j$, because its tail at distance $u$ is $(1-u^2)^j$. Therefore $\mathbb E[z-X_j\mid h,z]\le zc_j$.

For the other bound, fix $H=h$ and $X_j=z$, taking $z=0$ at $j=0$. Express each remaining coordinate as $x=z+(1-z)u$. Relative to the sorted values of $n-j$ independent variables with density $2u$, the likelihood ratios are proportional to $x^{a_i}(1-hx)^{b_i}/u$. These are nonincreasing in $u$, since $x/u=z/u+1-z$ is nonincreasing. Reweighting decreases the expected minimum, which is $c_{n-j}$ in the reference law. This gives $\mathbb E[X_{j+1}-z\mid h,z]\le(1-z)c_{n-j}$. The omitted case on either side of (1) is the trivial inequality with $c_0=1$. Averaging proves (1).

Adding the inequalities $g_j/c_j\le p_{j+1}$ and $g_j/c_{n-j}\le1-p_j$ gives
$$
g_j\le \frac{1}{1/c_j+1/c_{n-j}-1}.
$$
For $n\ge6$ and $1\le j<n$, decrease one or both positive indices to make their sum six. This can only increase the upper bound. The maximum over the five resulting choices is $256/821$. Also (1) gives $p_1\le c_n\le c_6=1024/3003<1/2$ and $p_n\ge1-c_n>1/2$. Some adjacent actual ranks therefore bracket $1/2$, and the nearer one has minor probability at least $(1-256/821)/2=565/1642$. More generally (1) gives $g_j\le c_{\lceil n/2\rceil}$, since one of the indices is at least $\lceil n/2\rceil$. For $n\ge6$ this also gives $\delta(P)\ge(1-c_{\lceil n/2\rceil})/2$, an explicit bound tending to $1/2$ uniformly in the exterior.

### 3. Exact certificate for short paths

Consider $1\le n\le5$. For $n=2$ and $(a_1,a_2)=(0,1)$, let $u$ be the inward leaf at $x_2$. At fixed coordinate $h$ of $x_2$, the rescaled coordinate of $u$ is independent uniform on $(0,1)$. The rescaled coordinate of $x_1$ has density proportional to $(1-hz)^{b_1}$ on $(0,1)$, since the only other allowed edge at $x_1$ goes to its outward leaf. Therefore $p(x_1,u\mid h)=1-\mathbb E[z\mid h]$. The mean is $1/2$ for $b_1=0$ and $(1/2-h/3)/(1-h/2)\in(1/3,1/2)$ for $b_1=1$. So the unconditional comparison is strict.

For every other binary pattern with some $b_i=1$, put $D(h)=\int f_h(x)\,dx$ on the ordered simplex, and put $N_i(h)=\int x_i f_h(x)\,dx$ for $1\le i\le n$. Set $N_0=0$, $N_{n+1}=D$. The exact conditional mean at rank $i$ is $N_i(h)/D(h)$. Expand each $(1-hx_i)^{b_i}$ and integrate each monomial by the identity
$$
\int_{0<x_1<\cdots<x_n<1}\prod_i x_i^{e_i}\,dx
   =\prod_{r=1}^n\frac{1}{r+\sum_{i\le r}e_i}.
$$
These are rational polynomials of degree at most $\sum_i b_i$.

For each pattern and $0\le j\le n$ the replay finds rational $\alpha,\beta\ge0$ such that
$$
\alpha(3N_j-D)+\beta(2D-3N_{j+1})>0
\qquad (0<h<1).
\tag{2}
$$
Specifically, in degree $d=\sum b_i$ the coefficient of $\binom{d}{k}h^k(1-h)^{d-k}$ for an ordinary polynomial $\sum_{r=0}^d A_r h^r$ is $\sum_{r=0}^k A_r\binom{k}{r}/\binom{d}{r}$. The checker requires every coefficient nonnegative and at least one positive. It first tries $\beta=0,\alpha=1$. Otherwise it takes $\beta=1$ and intersects the rational half-lines for $\alpha\ge0$ from each coefficient. It independently recomputes the moment polynomials by nested integration before verifying the resulting coefficients. Across $n=1,2,3,4,5$, the case counts are respectively $2,9,56,240,992$, with one certificate for each of the $n+1$ adjacent rank pairs. The three exceptional $n=2$ patterns were handled above.

Divide (2) by $3D(h)>0$ and average over $H$. This yields $\alpha(p_j-1/3)+\beta(2/3-p_{j+1})>0$. Thus $p_j\le1/3$ and $p_{j+1}\ge2/3$ cannot both hold. Since $p_0=0$ and $p_{n+1}=1$, at least one actual rank lies strictly between $1/3$ and $2/3$. This proves Theorem 1 for the remaining lengths.

### 4. Forest equality

Call a vertex a split if it has at least two upper covers and a join if it has at least two lower covers. A split strictly below a join must lie on the directed spine, as must the join. The split uses its spine edge towards the join and has a second upper cover at an outward leaf. The join has an inward leaf in addition to the incoming spine edge. Theorem 1 applies to the spine prefix ending at that join. A comparison in one component has the same probability in the full forest because each component's internal extension remains uniform under shuffling.

In the absence of a split strictly below a join, every inward leaf attaches at or before every outward leaf. Choose a spine vertex between the last inward attachment and the first outward attachment, inclusively. If there are no inward attachments choose the first vertex, and if there are no outward attachments choose the last vertex. The chosen vertex is comparable to the entire component. The trees below it are oriented toward their roots and those above it away from their roots. Removing a root recursively expresses each such tree by ordinal sums and disjoint unions. Taking the disjoint union of the components therefore gives a series-parallel expression for the forest.

We use the following equality step, with the classification and shuffle approach credited to Ma (CP77, §§2–3). The independent review supplies the argument below in place of the step using CP77 Lemmas 5–6. In a series-parallel poset of balance at most $1/3$, every subexpression has balance at most $1/3$, since internal comparisons are preserved in both operations. Inductively every series step concatenates blocks that are either singletons or copies of $T$. It remains to show that a parallel step between two such block sums gives a strict comparison unless its sizes are $1$ and $2$, when it gives $T$.

Let the sides have sizes $m\le k$. Given that label $x$ on the $m$-side has zero-based rank $r$, the number of opposing labels before it has mass
$$
q_k(s)=\frac{\binom{r+s}{r}\binom{m+k-1-r-s}{m-1-r}}{\binom{m+k}{m}},\qquad 0\le s\le k .
$$
For an opposing label at rank $R$, the probability of $x$ preceding it is the average, over both ranks, of $\sum_{s\le R}q_k(s)$. Order the opposing labels by block and within a $T$ block by lower chain label, isolated label and upper chain label. Their rank distributions are strictly stochastically ordered in this sequence, with within-block mean ranks $1/3,1,5/3$ before adding the block offset. Adjacent mean ranks differ by at most $5/3$. Coupling adjacent ranks by a common uniform quantile bounds the gap in comparison probabilities by $(5/3)\max_{r,s}q_k(s)$, where $r$ ranges over the support of $x$. Every allowed atom is positive, so these comparison probabilities increase strictly when $k\ge2$. Their average is $1-(\mathbb E r+1)/(m+1)$, by the mean of the corresponding uniform order statistic.

For $m\le2$, take the rank-zero label. Otherwise let $c=\lfloor(m-1)/2\rfloor$. Use the singleton at rank $c$, the lower chain label of a $T$ starting there, or the upper chain label of a $T$ containing $c$ in either other position. Its rank support is contained in $\{1,2\}$ for $m=3,4$ and $\{c-1,c,c+1\}$ for $m\ge5$. Its mean is within $5/6$ of $(m-1)/2$ for $m\ge4$ and within $2/3$ for $m=3$. Thus the average comparison probability belongs to $[1/3,2/3]$. When $k\ge2$ and all supported atoms are below $1/5$, strict monotonicity and the average exclude confinement on either side of the open interval. Adjacent gaps below $1/3$ then force a comparison inside it.

For fixed $m,r$, the maximum atom decreases with $k$. To see this, condition on the $(r+1)$st order statistic among $m$ independent uniforms. The resulting beta-binomial distribution has parameters $a=r+1$, $b=m-r$. Each atom at size $k+1$ combines $q_k(s)$ and $q_k(s-1)$ with weights $(b+k-s)/(a+b+k)$ and $(a+s-1)/(a+b+k)$, omitting terms outside support. The weights sum to less than one. The checker verifies the $1/5$ bound at $k=5,9,13,7,8,9,8,9$ for $m=1,\ldots,8$, then at $k=m$ for $9\le m\le80$. Below the cutoffs, it checks all 947 pairs of block compositions other than $(m,k)=(1,2)$. Each checked pair has a strict comparison.

For $m\ge81$ put $n=m-1$. The beta density $m\binom nr z^r(1-z)^{n-r}$ peaks at $z=r/n$. Here $|r-n/2|\le3/2$, so $\log(1+u)\le u$ bounds the peak by $m e^{9/n}\binom{n}{\lfloor n/2\rfloor}2^{-n}$. With $j=\lfloor n/2\rfloor$, the binomial factor is bounded by $\prod_{i=1}^j(1-1/(2i))\le (j+1)^{-1/2}$, also for odd $n$ by comparison to $2j$. The integral of each binomial mass over $z$ is $1/(k+1)$. Since $k\ge m$ and $n\ge80$, this gives $q_k(s)\le (80/71)/\sqrt{41}<1/5$. This proves the parallel step.

We have shown that balance at most $1/3$ forces the forest to be a sum of singletons and copies of $T$. At least one $T$ is needed for a non-chain. Two adjacent $T$ blocks create a cover four-cycle, and an interior $T$ between singleton blocks creates two cover paths between those singletons (see also Correia, §6). This leaves exactly the four forms in Theorem 2. Each has a directed spine in every component and attains $1/3$ by the three extensions of $T$ and concatenation. Zaguia's Theorem 6 gives the closed lower bound on all non-chain cover forests.

## Verification

Machine-reviewed only. Independent AI review checked the written proofs and replayed 7,407 exact rational inequalities across 1,299 short-stem patterns. Human expert and Lean verification are pending.

## References

- Anish Gupta, *Balance Constants, Majority Cycles, and the Gold Partition Conjecture through Fourteen Elements* (30 July 2026), Proposition 3 and Question 17. [arXiv:2607.23926v2](https://arxiv.org/abs/2607.23926v2)
- Statement by the Tomás Correia research project (AI-assisted).
- Imed Zaguia, *The 1/3–2/3 Conjecture for Ordered Sets whose Cover Graph is a Forest* (2019), Theorem 6. [arXiv:1610.00809v3](https://arxiv.org/abs/1610.00809v3)
- Nanjie Ma, *A sharp 8/21 balance gap for series-parallel posets, generating functions of Cov(2,2) series-parallel orders, and plane Hasse drawings of bounded degree* (23 November 2026), §§2–3. [Companion Paper 77](https://doi.org/10.5281/zenodo.24484692)
- Tomás Correia, *Balance above 1/3 in cover trees with exactly one strict split–join pair, and equality in cover forests with at most one per component* (5 December 2026), §6. [Zenodo](https://doi.org/10.5281/zenodo.24866713)

## Credits and license

Statement by the Tomás Correia research project. OpenAI Codex (GPT-6) assisted literature screening, derivation, implementation and exposition. A separate Codex (GPT-6) session independently reviewed the proofs and replayed the finite checks. OpenAI Codex prepared this edition.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
