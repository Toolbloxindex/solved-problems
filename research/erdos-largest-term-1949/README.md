# Exactly 130 Pairs Below 10¹⁰⁰⁰ in Erdős’s 1949 Largest-Term Problem

**Theorem.** There are exactly **130** ordered pairs of integers $(m,n)$ with $`3\le m<10^{1000}`$, $n\ge1$, and

```math
2(m-2)^n < (m-1)^n,\qquad \sum_{k=1}^{m-1} k^n>m^n.
```

They are precisely the first two columns of [`data/census-1000.tsv`](data/census-1000.tsv). Exactly 50 of these have $`m<10^{399}`$, and exactly 80 have $`10^{399}\le m<10^{1000}`$. The strict $`m`$-cutoff imposes no separate bound on $n$.

The census covers the stated finite range in m and every positive integer exponent. Whether infinitely many pairs satisfy both inequalities remains open.

Mehdi-Nezhad and Rahimi give the count of 50 below 10³⁹⁹ in Theorem 9 of their preprint dated 21 November 2026. The extension contributes the 80 pairs in the added range.

Machine-reviewed only. Two independent exact computations agree on every row. Human expert verification and a Lean proof are pending. The main replay checks 149 candidates below the older cutoff and 374 below the larger cutoff, with 50 and 130 pairs respectively.

OpenAI Responses API (gpt-6.2-sol high) assisted with the reduction, code, and exposition and independently reviewed and replayed the result in a separate session on 5 December 2026 UTC. OpenAI Codex (GPT-6) prepared this edition and reran the checks. Tomás Correia takes responsibility for the content as published.

[PDF](erdos-largest-term-1949.pdf) · [DOI](https://doi.org/10.5281/zenodo.24875798) · [Research page](https://www.tomdco.com/research/erdos-largest-term-1949) · [Replay](REPLAY.md)

Project provenance. The finite census was recorded by the campaign on 5 December 2026 UTC at commit 4edb447158b27945fe70f7ebe3444f08aa5aaf62 and independently replayed that day.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Python code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- Statement author: Tomás Correia.
- [Paul Erdős, Advanced Problem 4347, American Mathematical Monthly 56 (1949), p. 343](https://doi.org/10.2307/2306056)
- [M. R. Best and H. J. J. te Riele, On a conjecture of Erdős concerning sums of powers of integers, NW 23/76 (1976)](https://zbmath.org/3510388)
- [Elham Mehdi-Nezhad and Amir M. Rahimi, A two-sided continued-fraction criterion for the Erdős–Moser equation and Erdős’s 1949 problem, arXiv:2611.28637v1 (2026), Theorem 9](https://arxiv.org/html/2611.28637v1#Thmtheorem9)
- [Elham Mehdi-Nezhad and Amir M. Rahimi, Uniform estimates for the Erdős–Moser equation and its analogue in arithmetic progressions, arXiv:2610.39315v2 (2026), Theorems 5.5 and 6.6](https://arxiv.org/abs/2610.39315v2)
