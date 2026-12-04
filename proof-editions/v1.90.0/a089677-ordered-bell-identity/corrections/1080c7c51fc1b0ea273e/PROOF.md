# The modified ordered Bell transform equals $(B_n-(-1)^n)/2$

For every $n\ge0$, let $b_0=0$ and $b_k=A000670(k)$ for $k>0$. Lean proves $\sum_{k=0}^{n} {n\choose k} b_k(-1)^{n-k}=(A000670(n)-(-1)^n)/2$. Lean verifies Jovovic’s alternating binomial-transform formula from OEIS A089677. The power-sum matrix interpretation and the Erdős–Moser conjecture are outside the proof. Scope: Full. Importance tier: D. Precedence: Independent.

Vladeta Jovovic recorded the closed formula on OEIS A089677 in January 2005, and this release verifies that published binomial-transform identity.

Corrected 2026-12-04. The input at zero is set to zero only on the left side. Lean proves the formula as recorded in OEIS, with the original ordered Bell numbers on the right.

[Source problem](https://oeis.org/A089677) · [Archived proof and verification files](https://github.com/Toolbloxindex/solved-problems/tree/v1.90.0/results/a089677-ordered-bell-identity)
