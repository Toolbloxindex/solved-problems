# Exact Wasserstein distance for two-point transport with a uniform source

## Source and exact scope

The MathOverflow problem by dohmatob asks for a closed formula for the Wasserstein distance from the uniform distribution on any finite set of distinct points in $\mathbb R^d$ to a probability distribution on those points, given a distance on the set. [MathOverflow problem 310913](https://mathoverflow.net/questions/310913)

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement submitted by @Genbox).

For two distinct points $x_1,x_2$, let $D$ be their distance. The source distribution puts mass $1/2$ at each point, and the target puts masses $p$ and $1-p$ at $x_1$ and $x_2$, respectively. A coupling is a nonnegative $2\times 2$ matrix with rows indexed by source points and columns by target points. Its row and column sums give the respective masses. The Wasserstein distance with this ground cost is the minimum coupling cost, where the cost is the sum over all four entries of the transported mass times the corresponding distance. The diagonal costs are zero, and each off-diagonal entry incurs cost $D$ per unit of mass.

The theorem settles the two-point case of the source problem. An optimal transport keeps as much mass as possible at each point and sends any surplus to the other point. Its cost is the distance between the points times the amount by which the first point’s target mass differs from one half. This holds for every target split, including when all target mass is at one point. The matrix theorem also allows a zero off-diagonal cost. For two distinct points in the source problem, that cost is positive.

**Theorem.** For all real $p,D$ with $0\le p\le 1$ and $D\ge 0$, call a real quadruple $(a,b,c,d)$ a coupling if

$$
a,b,c,d\ge 0,\qquad
a+b=\tfrac12,\quad c+d=\tfrac12,\quad
a+c=p,\quad b+d=1-p.
$$

Every such coupling has cost $D(b+c)\ge D|p-\tfrac12|$. For each admissible $p,D$, there is a coupling with cost $D(b+c)=D|p-\tfrac12|$.

## Proof

### Lower bound

Fix a coupling. Subtracting the first row sum $a+b=1/2$ from the first column sum $a+c=p$ gives

$$
p-\tfrac12=c-b.
$$

Since $c\ge 0$, we have $-(b+c)\le c-b$. Since $b\ge 0$, we have $c-b\le b+c$. These inequalities give $|c-b|\le b+c$. Multiplication by $D\ge 0$ preserves the inequality and proves the lower bound.

### Attainment

If $p\le 1/2$, choose

$$
(a,b,c,d)=(p,\tfrac12-p,0,\tfrac12).
$$

All entries are nonnegative by $p\ge 0$ and $p\le 1/2$. The row sums are $p+(1/2-p)=1/2$ and $0+1/2=1/2$. The column sums are $p+0=p$ and $(1/2-p)+1/2=1-p$. The off-diagonal sum is $1/2-p=|p-1/2|$.

If $1/2\le p$, choose

$$
(a,b,c,d)=(\tfrac12,0,p-\tfrac12,1-p).
$$

All entries are nonnegative by $1/2\le p$ and $p\le 1$. The row sums are $1/2+0=1/2$ and $(p-1/2)+(1-p)=1/2$. The column sums are $1/2+(p-1/2)=p$ and $0+(1-p)=1-p$. The off-diagonal sum is $p-1/2=|p-1/2|$.

Real numbers are totally ordered, so the two cases cover every $p$. In each case multiplying the off-diagonal sum by $D$ gives the asserted cost.

## Lean statements

- `OMA.S_mo_310913.coupling` specifies nonnegative entries and the four marginal equations. [Lean statement](statement.lean)
- `OMA.S_mo_310913.main` states the universal lower bound and the existence of a coupling attaining it. [Lean statement](statement.lean)
- The private lemma `mo_310913_imbalance` derives $p-1/2=c-b$ from the marginal equations. The theorem `OMA.solution` proves the type of `OMA.S_mo_310913.main` using this identity and the two explicit couplings. [Lean proof](proof.lean)
