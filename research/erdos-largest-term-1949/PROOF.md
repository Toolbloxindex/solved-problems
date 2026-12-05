# Exactly 130 Pairs Below 10¹⁰⁰⁰ in Erdős’s 1949 Largest-Term Problem

**Theorem.** There are exactly **130** ordered pairs of integers \((m,n)\) with \(3\le m<10^{1000}\), \(n\ge1\), and
\[
 2(m-2)^n < (m-1)^n,\qquad \sum_{k=1}^{m-1} k^n>m^n.
\]
They are precisely the first two columns of [`data/census-1000.tsv`](https://github.com/Toolbloxindex/solved-problems/blob/main/research/erdos-largest-term-1949/data/census-1000.tsv). Exactly 50 of these have \(m<10^{399}\), and exactly 80 have \(10^{399}\le m<10^{1000}\). The strict \(m\)-cutoff imposes no separate bound on \(n\).

## Source and scope

Paul Erdős posed Advanced Problem 4347 in 1949. Tomás Correia is credited with the finite census statement. The census covers the stated finite range in m and every positive integer exponent. Whether infinitely many pairs satisfy both inequalities remains open.

Mehdi-Nezhad and Rahimi give the count of 50 below 10³⁹⁹ in Theorem 9 of their preprint dated 21 November 2026. The extension contributes the 80 pairs in the added range.

Project provenance. The finite census was recorded by the campaign on 5 December 2026 UTC at commit 4edb447158b27945fe70f7ebe3444f08aa5aaf62 and independently replayed that day.

## Proof

### Exhaustive reduction

Put $L=\log 2$, $q=2m-3$ and $r=2n/q$. Let $\kappa_m$ be the unique nonnegative root of $\sum_{k<m}(k/m)^{\kappa_m}=1$ and write $\gamma_m=m(q/2-\kappa_m/L)$. The power sum strictly decreases with the exponent after normalization by $m^n$. Theorem 6.6 of the companion estimates gives $\gamma_m>0$, so a pair satisfying the power-sum inequality has $r<L$. The first inequality is equivalent to $r(1+R_q)>L$, where $R_q=\sum_{i\ge1}q^{-2i}/(2i+1)$, by the series for $\operatorname{atanh}(1/q)$. Together they give
$$
0<q^2(L-r)<L\left(\frac13+\frac{1}{5(q^2-1)}\right)<\frac14.
$$

On reducing $r=p_j/q_j$ by the odd greatest common divisor $t$, Legendre's criterion forces a continued-fraction convergent of $L$. It lies below $L$, so $j$ is even with indexing starting at $0/1$. Its numerator is positive and even, and its denominator is odd. If $a_{j+1}$ is the next partial quotient, the continued-fraction error formula gives $q^2(L-r)>t^2/(a_{j+1}+2)$. In particular $4t^2<a_{j+1}+2$. The main replay checks the larger set cut out by $2t^2<a_{j+1}+2$ and $tq_j\le 2\cdot10^e-5$, where $e$ is the cutoff exponent. These bounds cover all eligible pairs. The first denominator above $2\cdot10^e-5$ also supplies the last needed partial quotient. Each candidate gives $(m,n)=((tq_j+3)/2,tp_j/2)$.

### Exact sign tests and counts

A rational enclosure of $L$ certifies every partial quotient used. Below $m=10^5$ the main replay checks integer powers directly. For larger $m$ it bounds the first inequality by the log-ratio series with a rational tail. For the second, the exact condition is $m(q/2-n/L)>\gamma_m$. Theorem 5.5 of the companion estimates brackets $\gamma_m$ strictly between $\gamma_0-87/m$ and $\gamma_0+116/m$, where $\gamma_0=25/12-3L$. Every required sign is decided by these bounds and rational arithmetic.

At $e=399$ the replay checks 149 candidates and accepts 50. At $e=1000$ it checks 374 and accepts 130. The old table is the exact prefix selected by $m<10^{399}$. The independent replay uses the stronger multiplier cap and a separate power-sum estimate, and recovers every row of both tables. See the [full reduction and certificate format](REPORT.md) and [independent review](REDTEAM-1.md).

## Credits and license

OpenAI Responses API (gpt-6.2-sol high) assisted with the reduction, code, and exposition and independently reviewed and replayed the result in a separate session on 5 December 2026 UTC. OpenAI Codex (GPT-6) prepared this edition and reran the checks. Tomás Correia takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Python code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
