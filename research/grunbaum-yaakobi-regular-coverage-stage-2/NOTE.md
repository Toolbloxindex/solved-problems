# Slowest 2-regular graphs by edge-sampling cover-time tails and a complete-graph mean bound for sparse regular graphs

Tomás Correia · 8 December 2026

Draw edges of a finite simple graph $G$ independently, uniformly and with replacement. Let $T_G$ count draws until every vertex has appeared.

## Result

**Theorem 1.** At each order $n\ge3$, the unique slowest 2-regular graph up to isomorphism consists of triangles and, if $n\equiv1$ or $2\pmod3$, one cycle of length $4$ or $5$, respectively. Call it $J_n$. For every 2-regular $G$ of order $n$ and integer $k\ge0$,

$$\Pr(T_G>k)\le\Pr(T_{J_n}>k).$$

If $G\not\cong J_n$, the inequality is strict at every $k\ge n-3$.

**Theorem 2.** For every 2-regular $G$ of order $n\ge3$, $\mathbb E T_G\le\mathbb E T_{K_n}$, with equality only at $n=3$. More generally, for a $d$-regular $G$ of order $n\ge3$ and degree $d\ge1$, the comparison is strict whenever

$$\left(\frac{n+1}{2}\right)^{1/d}\ge 1+\frac32 H_n,\qquad H_n=\sum_{j=1}^n\frac1j.$$

This criterion applies uniformly for all sufficiently large $n$ when $d$ is fixed, and when $1\le d\le (1-\epsilon)\log n/\log\log n$ for any fixed $0<\epsilon<1$.

## Source and scope

Tauraso studied this process, obtained the leading mean asymptotic and computed the mean on a single cycle. Grunbaum and Yaakobi conjectured that the full package family is slowest in mean among uniform regular families. Barak-Pelleg and Berend refuted that general assertion with three-element packages. For two-element packages, we prove the mean comparison on every 2-regular graph and on all sufficiently large graphs of each fixed degree. The mean comparison for arbitrary simple regular graphs remains open beyond the domains proved here. The 25 November 2026 Evidence Press candidate already reports exact graph comparisons through order 8 in Proposition 6.1. [Original conjecture, §VII-B](https://arxiv.org/html/2510.25305v1) · [Evidence Press, *Extremal laws for coupon collection with group drawings*, Proposition 6.1](https://github.com/ipitchford/coupon-collection-extremal-laws/blob/v0.1.0-candidate/manuscript.tex)

## Proof

### Theorem 1

A 2-regular graph on $n$ vertices has $n$ edges and is a disjoint union of cycles. Given that exactly $r$ edges remain unseen after $k$ draws, those edges are a uniform $r$-subset of the edge set. They leave every vertex covered precisely when they are an independent set in the line graph, which is isomorphic to $G$. Thus the conditional completion probability is $[z^r]I_G(z)/\binom nr$, where $I_G$ is the independence polynomial. The law of $r$ depends only on $n$ and $k$. It suffices to minimize $I_G$ coefficient by coefficient.

Write $P_a=\operatorname{tr}(M^a)$ for $M=\begin{pmatrix}1&z\\1&0\end{pmatrix}$. Its two states mark whether a cyclic site is selected. The matrix gives weight $z$ on entering state 1 from state 0 and forbids consecutive 1s, so $P_a=I_{C_a}$ for $a\ge3$. The characteristic recurrence gives $P_0=2$, $P_1=1$ and $P_a=P_{a-1}+zP_{a-2}$ for $a\ge2$. If $\alpha,\beta$ are the roots of $u^2-u-z$, then $P_a=\alpha^a+\beta^a$ and $\alpha\beta=-z$. It follows that

$$P_a-P_3P_{a-3}=z^3 P_{a-6}\quad(a\ge6).$$

The remaining exchanges follow by multiplication from the recurrence.

| Difference | Polynomial |
| --- | --- |
| $P_4^2-P_3P_5$ | $z^3+4z^4$ |
| $P_4P_5-P_3^3$ | $3z^3+10z^4$ |
| $P_5^2-P_3^2P_4$ | $2z^3+7z^4$ |

Independence polynomials multiply over components. First split every component of size at least 6, decreasing the total number of vertices in such components at each step. Then apply the three exchanges until at most one component has size 4 or 5. Each exchange reduces the coefficient of $z^3$ strictly and increases no coefficient. The terminal graph is $J_n$. If an exchange is needed then $n\ge6$. Exactly $n-3$ edges can appear with positive probability for every $k\ge n-3$, giving the strict tail inequality. Cutler and Radcliffe used these exchanges at $z=1$ to minimize the total number of independent sets. The coefficientwise comparison gives the ordering in the original draw count. [Cutler–Radcliffe, Lemma 4.11, Table 1 and Theorem 4.14](https://msuweb.montclair.edu/~cutlerjo/preprints/indsets.pdf#page=10)

### Theorem 2

Let $D_G=(n/2)H_n-\mathbb E T_G$. For $K_n$, inclusion–exclusion on the missing vertices and the geometric-series formula give

$$\mathbb E T_{K_n} = n(n-1)\sum_{j=1}^n\frac{(-1)^{j-1}\binom nj}{j(2n-1-j)}.$$

Indeed, the hit probability for a given $j$-set is $j(2n-1-j)/(n(n-1))$. Partial fractions give

$$\mathbb E T_{K_n}=\frac{n(n-1)}{2n-1}\left(H_n+\frac1{2n-1}-(-1)^n B(n-1,n+1)\right),$$

where $B(a,b)=\int_0^1 x^{a-1}(1-x)^{b-1}\,dx$. The $1/j$ sum is $H_n$ by integrating $[1-(1-x)^n]/x$. The other sum is the integral of $x^{n-2}[x^n-(x-1)^n]$ over $[0,1]$. Since $B(n-1,n+1)=1/[(2n-1)\binom{2n-2}{n}]<1/(2n-1)$ for $n\ge3$, we get $D_{K_n}<nH_n/(4n-2)$.

Put the draws at the arrivals of an independent rate-one Poisson process. Its completion time has mean $\mathbb E T_G$ by conditioning on the draw count. At time $t$ the edge-presence indicators are independent, with absent probability $e^{-t/|E(G)|}$. Each vertex has absent probability $x=e^{-2t/n}$. Along an edge the joint absence probability for its endpoints is $x^{2-1/d}$, since their union of incident edges has size $2d-1$.

Take a maximum matching with $\nu$ edges. Partition the vertices into the matched pairs and the remaining singletons. The events that each block is covered increase in the independent edge-presence indicators. Harris's inequality gives a lower bound on their intersection by the product of their probabilities. Expanding that product and retaining the constant and linear terms in $x^{2-1/d}-x^2\ge0$ gives

$$\Pr(\text{complete by }t)\ \ge\ (1-x)^n+\nu(1-x)^{n-2}(x^{2-1/d}-x^2).$$

The integral of $1-(1-x)^n$ over $t\ge0$ is $(n/2)H_n$. Integrating the second term with $dt=-(n/2)dx/x$ yields

$$D_G\ge \frac n2\nu\big[B(2-1/d,n-1)-B(2,n-1)\big]
\ge\frac{\nu}{2(n-1)}\left[\left(\frac{n+1}{2}\right)^{1/d}-1\right].$$

For the last inequality, apply Jensen to $X^{-1/d}$ for a beta variable $X$ of parameters $(2,n-1)$, with mean $2/(n+1)$ and normalizing constant $1/[n(n-1)]$. [Harris, positive correlation for independent Bernoulli variables](https://doi.org/10.1017/S0305004100034241)

In fact $\nu\ge n/3$. Unmatched vertices form an independent set. The endpoints of a matched edge cannot have two distinct unmatched neighbors, one at each endpoint, since that gives an augmenting path. The number of edges from a matched pair to unmatched vertices is therefore at most $\max(d-1,2)\le d$ for $d\ge2$. Counting edges out of unmatched vertices gives $d(n-2\nu)\le d\nu$. The case $d=1$ is a perfect matching. The displayed degree criterion now gives $D_G\ge nH_n/[4(n-1)]>D_{K_n}$. Its asymptotic consequence follows from $H_n\le1+\log n$ and the exponent $1/d$.

For $d=2$ and $n\ge256$, the matching bound gives $D_G>7\sqrt n/60-1/6$, since $1/\sqrt2>7/10$. The complete graph satisfies $D_{K_n}< (128/511)(1+\log n)$. The difference of these two bounds is positive at $n=256$ using $\log 2<7/10$. Its derivative is positive for $n\ge256$, since multiplied by $n$ it is $7\sqrt n/120-128/511>0$.

For $3\le n\le255$, Theorem 1 reduces the comparison to $J_n$. If $a_r=[z^r]I_{J_n}(z)$, its mean is

$$nH_n-n\sum_{r=1}^n\frac{a_r}{r\binom nr}.$$

After $n-r$ distinct edges are discovered, the mean wait for the next new edge is $n/r$ and the probability coverage is unfinished is $1-a_r/\binom nr$. This follows from the uniform random discovery order. Summing the partial waits gives the formula. Each cycle of length $a$ contributes coefficients $a\binom{a-r}{r}/(a-r)$ for $0\le r\le\lfloor a/2\rfloor$. For $r>0$, mark one selected site in a cyclic independent $r$-set and write the $r$ positive gaps of unselected sites, which sum to $a-r$. Double counting marked configurations gives $r[z^r]I_{C_a}=a\binom{a-r-1}{r-1}$. The case $r=0$ has coefficient one. This is the component-product version of Tauraso's single-cycle formula. The finite rational comparisons give equality at 3 and strict inequality at each order 4 through 255. [Tauraso, proof of Theorem 2.2](https://cs.uwaterloo.ca/journals/JIS/VOL11/Tauraso/tauraso18.pdf#page=7) · [Exact gap table](data/stage2-batch-gaps.tsv)

## Verification

The all-order stochastic comparison and the matching bound are written proofs. For the finite part of the mean comparison, standard-library Python 3.14.4 verified exact rational differences for 253 orders. The check computes each cycle mean by both distinct-edge discovery and termwise integration of the Poissonized completion polynomial. In the latter calculation the component trace polynomials obey $Q_0=2$, $Q_1=1-q$ and $Q_a=(1-q)Q_{a-1}+q(1-q)Q_{a-2}$ with $q=e^{-t/n}$. This follows from weighting the two-state transfer matrix by edge presence and absence. It cross-checks each complete-graph mean by inclusion–exclusion with the partial-fraction form. A first-step Markov computation on covered vertex sets and enumeration of covering edge sets provide additional controls on all 25 cycle partitions at orders 3 through 11. The theorem about all 2-regular graphs uses the analytic reduction to $J_n$.

```sh
nice -n 10 python3 -B code/verify_stage2.py | diff -u data/stage2-batch-gaps.tsv -
nice -n 10 python3 -B code/redteam_stage2.py
sha256sum -c data/SHA256SUMS
```

An independent OpenAI Codex review reproduced all 253 exact differences using missing-vertex inclusion–exclusion and a separate complete-graph recurrence. It also checked 45 rival cycle partitions through order 14. The proofs received independent machine review. Human expert and Lean kernel verification remain pending.

## References

- Yitzchak Grunbaum and Eitan Yaakobi (2025), *General Coverage Models: Structure, Monotonicity, and Shotgun Sequencing*, [§VII-B, Conjecture 2](https://arxiv.org/html/2510.25305v1).
- Dina Barak-Pelleg and Daniel Berend (2026), *Fano Geometry and Slow Coupon Collecting*, [Theorem 2.1 and Table 1](https://arxiv.org/html/2606.28216v1).
- Roberto Tauraso (2008), *Edge Cover Time for Regular Graphs*, [§1, proof of Theorem 2.2, and §4](https://cs.uwaterloo.ca/journals/JIS/VOL11/Tauraso/tauraso18.pdf).
- Jonathan Cutler and A. J. Radcliffe (2011), *Extremal Problems for Independent Set Enumeration*, [Lemma 4.11, Table 1 and Theorem 4.14](https://doi.org/10.37236/656).

## Credits and license

Yitzchak Grunbaum and Eitan Yaakobi posed the original conjecture. OpenAI Codex (GPT-6 model family) assisted with the literature search, proofs, arithmetic checks, drafting and independent review on 8 December 2026 UTC.

Text [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Python code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
