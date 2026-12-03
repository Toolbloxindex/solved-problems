# Two lattice walks whose hull eventually avoids the unit ball

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/457939) (2023).

**Counterexample.** There is a mean-zero integrable probability law on $\mathbb Z^2$ such that two walks starting at the origin with mutually independent increments of this common law have the following property. Almost surely the convex hull of their two positions meets the open unit ball centered at zero at only finitely many integer times.

## Proof

### The increments

For $j\ge0$, let $a_j=4^j$, $\alpha_j=1/((j+1)(j+2))$, and $w_j=\alpha_j/a_j$. Let $Y$ take the value $a_j$ with probability $w_j$ and take the value zero with the remaining probability. The probabilities sum to at most one, since $\sum_j\alpha_j=1$. The same identity gives $\mathbb E Y=1$. Use independent copies of $Y-1$ for each step, each coordinate, and each walk. Each vector increment is integral, centered, and integrable, since the expected absolute value of each coordinate is at most $2$.

### A bound over one time interval

Write $B_k=(k+1)a_k$. For one coordinate walk, consider times $B_k\le n<B_{k+1}$. Replace each $Y\ge a_k$ by zero to obtain $Y^{(k)}$. This truncated variable has mean $1-1/(k+1)$ by telescoping. Its variance is at most
$$
\sum_{j<k}\alpha_j a_j\le 3\alpha_k a_k,
$$
since the ratio of successive terms in reverse order is at most $3/4$. The probability of any draw with $Y\ge a_k$ among the first $B_{k+1}$ draws is at most $16/(k+2)$. Indeed $\sum_{j\ge k}w_j\le2w_k$ and $B_{k+1}\le8(k+1)a_k$.

In the absence of these jumps, a nonnegative coordinate at any time in the interval requires the centered sum of the truncated draws to be at least $n/(k+1)\ge a_k$. Kolmogorov's maximal inequality bounds the probability of such a centered excursion by
$$
\frac{ B_{k+1}\,3\alpha_k a_k}{a_k^2}\le\frac{24}{k+2}.
$$
Thus the chance that either of the two walks has a nonnegative coordinate during this interval is at most $80/(k+2)$ for each coordinate separately.

### Both coordinates must allow a hit

If both walks have a strictly negative value in some coordinate at time $n$, their integral coordinates are at most $-1$ there. The entire segment joining them then misses the open unit ball. Consequently a hit in the time interval requires the event just bounded to occur in each coordinate. The coordinate families are independent, so the probability is at most $(80/(k+2))^2$. The sum over $k$ converges. Borel–Cantelli gives only finitely many intervals containing hits almost surely. The intervals cover every positive integer time, and each interval contains finitely many times. The initial time adds at most one hit.

## Lean statements

- `OMA.S_mo_457939.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-457939/statement.lean).
- `OMA.disproof` refutes that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-457939/proof.lean).
