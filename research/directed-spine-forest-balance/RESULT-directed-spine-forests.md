# Balance equality in forests with directed caterpillar spines

Internal Stage 9 draft, 5 December 2026 UTC. Written proof with a finite exact rational certificate. Independent mathematical review, human expert checking and Lean verification are pending.

For a finite poset $P$ let $p(a,b)$ be the probability that $a$ precedes $b$ in a uniform random linear extension. Its balance constant is $\delta(P)=\max_{a\ne b}\min(p(a,b),1-p(a,b))$, with an empty maximum set to zero. Direct the cover edges upward. Write $C_k$ for a $k$-element chain, $\sqcup$ for disjoint union, and $\oplus$ for ordinal sum.

## Result

**Theorem 1.** Suppose the cover graph of a finite poset contains a directed cover path $x_1<\cdots<x_n<t$, $n\ge1$, and a leaf $w$ outside the path with cover $w<t$. Every neighbor of $x_i$ off that path is a leaf of the whole undirected cover graph. At least one of those leaves is above its attachment vertex $x_i$. Then $\delta(P)>1/3$. For $n\ge6$,
$$
\delta(P)\ge \frac{565}{1642}>\frac13 .
$$
The rest of the cover graph may attach at $t$ with any orientation. Both claims hold for the order dual.

**Theorem 2.** Suppose $P$ is a finite non-chain cover forest in which every component has a directed cover path such that every vertex off the path is a leaf adjacent to the path. A path consisting of one vertex is allowed. Then $\delta(P)\ge1/3$, with equality up to isomorphism precisely for
$$
T,\qquad T\oplus C_k,\qquad C_k\oplus T,\qquad T\oplus C_k\oplus T,
\qquad T=C_2\sqcup C_1,\quad k\ge1.
$$
This determines the indicated restriction of Anish Gupta's Question 17 [G]. The full cover-forest equality problem and Gupta's general question remain open here.

## 1. Exact conditional comparisons along the path

If some path vertex has two off-path leaves oriented the same way, their transposition is a poset automorphism, so their comparison has probability $1/2$. Suppose henceforth that at each $x_i$ the numbers $a_i,b_i$ of inward and outward leaves lie in $\{0,1\}$. The theorem assumes that some $b_i=1$.

Assign independent uniform coordinates in $(0,1)$ and condition on the cover inequalities. The relative coordinate order is a uniform linear extension since each allowed order chamber has volume $1/|P|!$. Let $H$ be the coordinate of $t$. Given $H=h$, let $X_i$ denote the coordinate of $x_i$ divided by $h$. The stem coordinate density on $0<X_1<\cdots<X_n<1$ is proportional to
$$
f_h(X)=\prod_{i=1}^{n}X_i^{a_i}(1-hX_i)^{b_i}.
$$
Each inward leaf contributes the available interval length $hX_i$, while each outward leaf contributes $1-hX_i$. The coordinates outside the stem contribute a factor depending only on $h$ because all remaining cover constraints involving the stem or $w$ go through $t$. At fixed $h$ the coordinate of $w$ is uniform on $(0,h)$ independently of the stem. Hence $p(w,x_i)=\mathbb E X_i$. All bounds below apply after averaging over the actual law of $H$, including exterior attachments that have both edge directions.

## 2. A uniform gap estimate for long paths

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

## 3. Exact certificate for short paths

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

## 4. Forest equality

A split has at least two upper covers and a join has at least two lower covers. In a component with a directed spine as in Theorem 2, any split strictly below a join lies on the spine, and so does the join. The split has an outward leaf on the spine prefix strictly before the join, and the join has an inward leaf. Theorem 1 applies with $t$ that join and $w$ the inward leaf. A strict comparison in a component persists in the forest because each component's internal order is uniform under shuffling.

If there is no split strictly below a join, there is no induced $N$. In fact, for the three comparabilities $s<t$, $a<t$, $s<b$ of an induced $N$, the paths from $s$ to $b$ and $t$ diverge at a split on the $s$–$t$ path, and the paths from $a$ and $s$ to $t$ meet at a join on that path. The split lies strictly before the join, since otherwise $a<b$. The unique paths in the cover tree justify both comparisons along the common path. An $N$ cannot span multiple components because its comparability graph is connected.

An induced-$N$-free poset is series-parallel. By Ma [M, §§2–3], balance at most $1/3$ for a non-chain series-parallel poset requires an ordinal sum of singletons and copies of $T$, with at least one $T$. Two adjacent $T$ blocks create a cover four-cycle. An interior $T$ flanked by singletons creates two cover paths between those singletons. Therefore the four forms in Theorem 2 are the only possibilities. Each has a directed spine in every component and attains $1/3$, by the three extensions of $T$ and concatenation. Zaguia's Theorem 6 also provides the non-strict bound throughout the larger cover-forest class.

## Verification and references

For the exact certificate, the independent down-set checks and the novelty screening, see [Stage 9](STAGE-9.md). OpenAI Codex (GPT-6) assisted literature screening, derivation, implementation and exposition. The long-path argument is written and the short-path verification uses rational arithmetic. Independent mathematical review, human expert checking and Lean verification are pending.

- [G] Anish Gupta, *Balance Constants, Majority Cycles, and the Gold Partition Conjecture through Fourteen Elements*, 30 July 2026, Proposition 3 and Question 17. [arXiv:2607.23926v2](https://arxiv.org/abs/2607.23926v2)
- [M] Nanjie Ma, *A sharp 8/21 balance gap for series-parallel posets, generating functions of Cov(2,2) series-parallel orders, and plane Hasse drawings of bounded degree*, 23 November 2026, §§2–3. [Companion Paper 77](https://doi.org/10.5281/zenodo.24484692)
- Imed Zaguia, *The 1/3–2/3 Conjecture for Ordered Sets whose Cover Graph is a Forest*, Order 36 (2019), 335–347, Theorem 6. [arXiv:1610.00809v3](https://arxiv.org/abs/1610.00809v3)
- Tomás Correia, *Strict balance for forest-cover posets with a unique split–join pair*, 5 December 2026, §6 for the path characterization and forest cover cycles. [Campaign proof](RESULT-unique-split-join.md) · [Version DOI](https://doi.org/10.5281/zenodo.24866713)
