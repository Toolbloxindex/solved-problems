# A scalar counterexample to the iteration being defined from every feasible start

With X, λ and ρ all equal to one, the feasible start A = 0 gives B = 0 and makes the stated second update undefined, while the feasible pair (1, 1/2) has a strictly lower objective value than (0, 0). This supporting result for MathOverflow problem 368780 identifies a scalar start where the stated iteration is undefined and gives no convergence rate. The catalogue credits Shijie Pan for the problem. The upstream Lean statement is from commit 7f5e0bbdd1037c502ba75c1568f45719830447b6 (statement submitted by @Genbox). Scope: Auxiliary. Importance tier: D. Precedence: Independent.

D cap for the unresolved writer FLAG.

Corrected 2026-12-04. The scalar witness concerns failure of a specified inverse update at a feasible start. It gives no rate in the well-defined regime.

[Source problem](https://mathoverflow.net/questions/368780) · [Archived proof and verification files](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030043/results/mo-368780)
