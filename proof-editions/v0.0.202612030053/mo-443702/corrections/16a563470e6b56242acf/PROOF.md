# The minimum induced subtree cover number of $G(n,p)$ has order $pn^2/\log n$ for fixed $0<p<1$

For each fixed $0<p<1$, the minimum number of edge-disjoint induced trees covering the edges of $G(n,p)$ lies between two positive constant multiples of $pn^2/\log n$ with probability tending to one, with constants that may depend on $p$. Matching order-of-growth bounds for the fixed-probability case of Shahrooz's MathOverflow problem. The Lean statement comes from the upstream repository at commit 7f5e0bbdd1037c502ba75c1568f45719830447b6 (statement credited to @leyanpan). Scope: Partial. Importance tier: D. Precedence: Independent.

The Lean proof establishes a specific claim from MathOverflow.

Corrected 2026-12-04. The random graph result treats fixed p ∈ (0,1) and the empty edge partition value zero. It does not address varying p or all proposed deterministic comparisons.

[Source problem](https://mathoverflow.net/questions/443702) · [Archived proof and verification files](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030053/results/mo-443702)
