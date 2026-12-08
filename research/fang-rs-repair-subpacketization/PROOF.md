# Minimum subpacketization for seven Reed–Solomon evaluation points

Scalar Reed–Solomon codes can meet the cut-set bound for exact linear repair, but the required symbol field can be large. Fang, Qiu, Xia and Fu give a uniform construction and conjecture that its least subpacketization is optimal. For dimension three and four helpers, their general equality theorem covers five evaluation points. Yuhan Li proves equality at six points. [Fang et al., Theorems 6–7 and Conjecture 1](https://arxiv.org/pdf/2610.37522v1#page=30), [Li, Theorem 15 and Lemma 32](https://arxiv.org/pdf/2610.34377v2#page=31).

**Theorem.** For every prime power $q$, the minimum subpacketization relative to $\mathbb F_q$ of a length-seven, dimension-three scalar Reed–Solomon code over an extension of $\mathbb F_q$ that admits exact $\mathbb F_q$-linear repair at the cut-set bound for every target and every set of four helpers is
$$
\ell_{\min}(7,3,4;q)=2\Delta_2(7,4)=2\cdot 510510=1021020.
$$

The lower bound uses all six-point restrictions of the evaluation set. Below the seven-prime product, each restriction assigns one private prime to each of its six points. A point with no private prime in the full set would need a different prime on every restriction that contains it. Each of those primes would then occur to at least the second power.

### Cross-ratio degrees

Write $F=\mathbb F_q$. For a finite set $X$ of projective points over an extension of $F$, let $R(X)$ be the field generated over $F$ by the cross-ratios of its distinct quadruples, and set $m(X)=[R(X):F]$. A projective normalization taking any three points to $\infty,0,1$ identifies $R(X)$ with the field generated over $F$ by the remaining normalized coordinates. In particular, if $|X\cap Y|\ge 3$, then
$$
m(X\cup Y)=\operatorname{lcm}(m(X),m(Y)).
\tag{1}
$$
Indeed, normalize using a triple in the intersection. The joint coordinate lists generate the compositum, whose degree is the least common multiple. Monotonicity also gives $m(X)\mid m(Y)$ for $X\subseteq Y$. [Fang et al., Lemmas 3–4](https://arxiv.org/pdf/2610.37522v1#page=9).

If the evaluation set $A$ supports the repair in the theorem, Proposition 3 of Fang et al. gives $m(A)\mid \ell/2$ and
$$
m(H\cup\{x\})/m(H)\ge 2 \qquad
\bigl(|H|=4,\ x\in A\setminus H\bigr).
\tag{2}
$$
The condition (2) also holds when $A$ is restricted to any six points. [Fang et al., Proposition 3](https://arxiv.org/pdf/2610.37522v1#page=12).

For $|X|\ge 5$, put $g_x=m(X)/m(X\setminus\{x\})$ for $x\in X$. By (1), a prime $p\mid m(X)$ divides at most one $g_x$. When it does, call $p$ private to $x$ in $X$. If $p$ is private to $x$ in $X$, then for every $Y\subseteq X$ with $x\in Y$ and $|Y|\ge4$, (1) applied to $Y$ and $X\setminus\{x\}$ gives
$$
v_p(m(Y))=v_p(m(X)).
\tag{3}
$$
Consequently $p$ is private to $x$ in every such $Y$ of size at least five. This is the prime-level statement used in Lemma 7 of Fang et al. [Fang et al., Lemmas 6–7](https://arxiv.org/pdf/2610.37522v1#page=15).

### Six-point restrictions

Let $P_j$ be the product of the first $j$ primes. We show that if $|W|=6$, condition (2) holds on $W$, and $m(W)<P_7$, then $m(W)$ has six distinct prime divisors and each is private to a different point in $W$.

First, the proof of Li's Lemma 32 shows that $m(W)$ has at least five prime divisors and that if it has exactly five, each odd prime occurs to exponent at least two. To see the count, there are thirty ordered pairs $(x,H)$ in (2). For each prime $p$ and each five-set $U=H\cup\{x\}$, (1) gives at most one $x\in U$ with $p\mid m(U)/m(U\setminus\{x\})$. Thus each prime covers at most six pairs. Li shows that an odd prime with exponent one in $m(W)$ covers at most five pairs. If there are just five primes, every prime must cover six pairs, so $m(W)\ge 2(3\cdot5\cdot7\cdot11)^2>P_7$. The bound on $m(W)$ also excludes seven distinct primes. [Li, Lemma 32 and its proof](https://arxiv.org/pdf/2610.34377v2#page=31).

For the assignment of these six primes, define $b=|\{x\in W:g_x=1\}|$ and $M_0=m(W)/\prod_{x\in W}g_x$. The valuation of $M_0$ at any prime is the minimum of the valuations of the six five-set degrees, by (1). In particular, $M_0$ divides each of those degrees. For an edge $e=\{x,y\}$ of the complete graph on $W$ put $H=W\setminus e$. The relative degree for this helper set follows from the factorization
$$
m(Y)=\gcd(m(Y),M_0)\prod_{z\in Y}g_z \qquad (Y\subseteq W,\ |Y|\ge4).
\tag{4}
$$
To prove (4), fix $p\mid m(W)$. If $p$ is private to $z$, then (3) gives its full exponent when $z\in Y$, and $m(Y)\mid m(W\setminus\{z\})$ otherwise. If $p$ is private to no point, its full exponent already belongs to $M_0$. This verifies (4) prime by prime. [Fang et al., Lemma 7](https://arxiv.org/pdf/2610.37522v1#page=16).

For $g_x=1$, equations (2) and (4) now imply $\gcd(m(H),M_0)<M_0$. Hence for every edge meeting a point with $g_x=1$ there is a prime $p\mid M_0$ with $v_p(m(W\setminus e))<v_p(M_0)$. For fixed $p$, such edges form a matching. Two edges sharing a vertex have complements with three common points, and the union of those complements is a five-set of degree divisible by $M_0$, so (1) prevents both edges from having that valuation deficit.

An odd prime can cover at most two edges of this matching. If there were three, their complements would be the pairwise unions of three disjoint pairs, each with cross-ratio field inside $E=\mathbb F_{q^{m(W)/p}}$. After normalization, all six points lie in $L=\mathbb F_{q^{m(W)}}$ and the pairs can be written as $\{\infty,0\},\{1,a\},\{u,bu\}$ with $a,b\in E$ and $b\ne 0$. This follows by applying the three-point normalization to the unions containing $\{\infty,0\}$. The cross-ratio of the other union gives
$$
(1-u)(a-bu)=\lambda(1-bu)(a-u), \qquad \lambda\in E\setminus\{0,1\}.
$$
The leading coefficient of the resulting quadratic is $b(1-\lambda)\ne0$. Thus $[E(u):E]\le2$. Since $[L:E]=p$ is odd, $u\in E$, which would give $R(W)\subseteq E$. This is Li's three-sublines obstruction. The prime 2 can cover up to three edges. [Li, Lemma 4](https://arxiv.org/pdf/2610.34377v2#page=7).

If $b>0$, at least five distinct primes divide $M_0$, since a matching meets a fixed point at most once and all five incident edges require coverage. If $b=3$, twelve edges require coverage, so at least six primes divide $M_0$, because five primes cover at most eleven edges. If $b\ge4$, at least fourteen edges require coverage, beyond the capacity of six primes. Lastly $6-b$ distinct primes are private, since each $g_x>1$ supplies one and they are pairwise coprime. Among the six distinct primes of $m(W)$, this forces at least four primes to occur in both $M_0$ and $\prod g_x$ if $b=1$, and at least three primes if $b=2$ or $b=3$. A prime in both factors contributes at least a second power to $m(W)$. Even the smaller of these lower bounds gives $m(W)\ge P_6\cdot 2\cdot3\cdot5=900900>P_7$. We conclude $b=0$. The six primes therefore have six different private owners.

### Seven-point bound

Suppose $A$ satisfies (2) and $m(A)<P_7$. Every six-subset $W$ has $m(W)\mid m(A)$, so the preceding result shows that $m(A)$ has exactly six distinct prime divisors and all six occur privately, with different owners, in every $W$.

Fix a prime $p\mid m(A)$, and let $a=v_p(m(A))$. If $p$ were private to no point of $A$, all six-subsets would have valuation $a$. Each six-subset has a private owner for $p$, and deleting that owner produces a five-subset of valuation less than $a$. Any two distinct five-subsets intersect in at least three points and their union is a six-set or all of $A$. Equation (1) therefore permits at most one five-subset of valuation less than $a$. A single five-subset lies in only two of the seven six-subsets, a contradiction. So $p$ has a global private owner.

There are only six primes. Choose a point $x\in A$ that owns none of them globally. For each $y\in A\setminus\{x\}$, the six-set $A\setminus\{y\}$ assigns $x$ a private prime $p_y$. By (3), a prime whose global owner remains in this six-set retains that owner. Thus $p_y$ globally belongs to $y$, and the six $p_y$ are different. Each satisfies
$$
0<v_{p_y}(m(A\setminus\{y\}))<v_{p_y}(m(A)).
$$
Hence $m(A)\ge P_6^2=901800900>P_7$, another contradiction. This proves $m(A)\ge P_7$.

Proposition 3 now gives $\ell\ge 2P_7$. Seven distinct prime degrees give a feasible tuple for $\Delta_2(7,4)$, and Fang et al.'s construction yields $\ell_{\min}\le 2\Delta_2(7,4)\le 2P_7$. The inequalities prove both equalities in the theorem. [Fang et al., Theorem 6](https://arxiv.org/pdf/2610.37522v1#page=21).

## Verification

The written proof covers every prime power. Gemini 4 Neon independently reviewed it and recomputed key finite checks. Human expert review and Lean kernel verification are pending. The [replay](REPLAY.md) checks the finite arithmetic and profile counts.

OpenAI Codex (GPT-6 family, 8 December 2026) developed the proof, code and draft and prepared this edition. The author takes responsibility for the content as published.
