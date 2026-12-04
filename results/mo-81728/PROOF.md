# Two disjoint phase intervals have total Lebesgue measure twice the duration fraction

## Source and exact scope

The MathOverflow problem “Probability of overlapping of repetitive events” asks for the probability that at least $m$ of $N$ tasks run simultaneously at some time today. Each task repeats every $t$ minutes, lasts $l$ minutes, and starts at a uniformly random time yesterday. The supplied problem text comes from the LeftToSolve API. The catalogue credits Petar Ivanov for the problem. [MathOverflow problem](https://mathoverflow.net/questions/81728)

The formal statement comes from the `formal-conjectures` repository at upstream commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement submitted by @Genbox).

The theorem is a supporting result. For any duration fraction from zero up to but excluding one half, the two closed intervals at the ends of the unit interval together occupy twice that fraction of its length. With the period scaled to one, $p=l/t$ and these intervals describe phases at circular distance at most $p$ from zero. A uniform phase on $[0,1]$ falls in their union with probability equal to its measure. Applying the identity to two tasks in the source model still requires deriving the relative-phase distribution from the start times and identifying the overlap event.

**Theorem.** For every real $p$ with $0\le p<\frac{1}{2}$, the Lebesgue measure of $[0,p]\cup[1-p,1]$ equals $2p$ in the extended nonnegative reals.

## Proof

Let $p$ satisfy $0\le p<\frac{1}{2}$. If a real number $x$ belonged to both intervals, their endpoint inequalities would give $1-p\le x\le p$. This would imply $1\le 2p$, contradicting $p<\frac{1}{2}$. Thus the intervals are disjoint.

Closed intervals in $\mathbb R$ are Borel measurable, so the measure of the union is the sum of their measures. The Lebesgue measure of a closed real interval $[a,b]$ is $\max(b-a,0)$ in the extended nonnegative reals. The two endpoint differences are $p-0=p$ and $1-(1-p)=p$. Since $p\ge 0$, each interval has measure $p$. This includes $p=0$, when both intervals are singletons of measure zero. The inclusion of the nonnegative reals into the extended nonnegative reals preserves addition, so the total measure is $p+p=2p$.

## Lean statements

- `OMA.S_mo_81728.main` states the union measure identity for every real $p$ with $0\le p<\frac{1}{2}$. It uses `ENNReal.ofReal` to express $2p$ in the codomain of Lebesgue measure. [Lean statement](statement.lean)
- `OMA.solution` proves that identity using disjointness, additivity of measure, and the closed-interval measure formula. [Lean proof](proof.lean)
