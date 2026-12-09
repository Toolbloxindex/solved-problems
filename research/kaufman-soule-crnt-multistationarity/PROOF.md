# Three-species counterexamples to Kaufman and Soulé’s Conjecture 1 on multistationarity

For every $a>h>0$, $b>a^2$, and $T>a+h+1$, a three-species network of stoichiometric rank two with positive continuously differentiable rates has two positive nondegenerate steady states on the class $x+y+z=T$. Its polynomial formation map satisfies the overlap condition of Kaufman and Soulé. At each positive concentration it has at most one admissible maximal hooping, and each labelled hooping has fixed edge signs. This disproves [Kaufman and Soulé (2019), Conjecture 1](https://arxiv.org/pdf/1903.06499v1#page=7).

## Proof

Let $X,Y,Z$ have positive concentrations $x,y,z$. For $a>h>0$ and $b>a^2$, put $t_+=\max(t,0)$ and choose the following rates, in reaction-label order.

| Label | Reaction | Rate |
| --- | --- | --- |
| $r_1$ | $Z\to X$ | $b+(x-a)_+^2+(y-1)^2$ |
| $r_2$ | $X\to Z$ | $b+h^2-(a-x)_+^2$ |
| $r_3$ | $Y\to Z$ | $y$ |
| $r_4$ | $Z\to Y$ | $1$ |

The squared positive part is continuously differentiable. Since $(a-x)_+<a$, all rates are positive. The independent stoichiometric columns $(1,0,-1)$ and $(0,-1,1)$ span the plane perpendicular to $(1,1,1)$, so $x+y+z$ generates the conservation laws.

The formation map is $(f,1-y,-f+y-1)$, where $f=(x-a)^2+(y-1)^2-h^2$. Every signed product of its Jacobian entries is polynomial. When one product is positive somewhere, it is positive on an open ball. Any other product that is nonzero as a function is nonzero somewhere in that ball. This proves [condition (C) in §3.4](https://arxiv.org/pdf/1903.06499v1#page=6).

For a total $T>a+h+1$, eliminate $z$ to obtain the reduced field $(f,1-y)$. Its two zeros have $y=1$ and $x=a-h$ or $a+h$. The corresponding $z$ coordinates are $T-a+h-1$ and $T-a-h-1$. Both steady states are positive. The reduced determinant $-2(x-a)$ equals $2h$ and $-2h$ at the two zeros.

A hooping is a collection of vertex-disjoint directed cycles. No rate depends on $z$, so $Z$ is on no directed cycle. There is no $X$-to-$Y$ edge. Every two-vertex hooping must therefore use the loops on $X$ and $Y$. The $Y$ loop is negative with label $r_3$ at every point. The $X$ loop is negative with label $r_2$ for $x<a$, absent at $x=a$, and positive with label $r_1$ for $x>a$. The two pairs of loops have stoichiometric minors $+1$ and $-1$, so both are admissible. Their hooping signs are opposite, and their occurrence regions are disjoint. Each labelled edge has a fixed sign wherever its hooping occurs. The aggregate-derivative description in [§3.1](https://arxiv.org/pdf/1903.06499v1#page=5) selects the same two pairs. Thus both alternatives in the conjecture fail.

For the rational example $a=2$, $h=1$, $b=4$, and $T=5$, positivity still holds since $(2-x)_+<2$. The steady states are $(1,1,3)$ and $(3,1,1)$, with reduced determinants $2$ and $-2$.

## Verification

The example uses rates on the open positive orthant, as in [Kaufman and Soulé, §2.1](https://arxiv.org/pdf/1903.06499v1#page=3) and [Wiuf and Feliu, Definition 3.3](https://arxiv.org/pdf/1202.3621v3). Condition (C) concerns the formation map. The two rate derivatives with respect to the splitting coordinate have disjoint nonzero sets, so these rates fail a corresponding overlap condition on the rate derivatives. The result applies to continuously differentiable kinetics. The theorem of [Feliu and Wiuf (2015), “The polynomial and circuits”](https://link.springer.com/article/10.1186/s12918-015-0164-0), applies to strictly monotonic kinetics.

OpenAI Codex (GPT-6, 9 December 2026) constructed the proof and wrote the replay. Gemini performed an independent AI mathematical review and implemented separate exact checks. OpenAI Codex prepared this edition. The written proof covers the open family. The [exact rational replay](REPLAY.md) checks the rational witness. Human specialist review and Lean verification are pending.

Text and PDF are licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed [Apache-2.0](LICENSE-APACHE-2.0.txt).
