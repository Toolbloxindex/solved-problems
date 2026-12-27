# Expected internal-equilibrium density strictly increases with player count in two-strategy games with independent standard Gaussian payoff differences

In a two-strategy evolutionary game with independent standard Gaussian payoff differences, the closed-form expected density $f_d(t)$ of internal equilibria strictly increases with the integer number of players $d \ge 2$ at every positive odds ratio $t > 0$. This formalizes the Legendre quartic inequality and strict density monotonicity proving Conjecture 1 of Manh Hong Duong and The Anh Han (2016).

The five exported statements cover Theorem 2 (the strict quartic Legendre inequality for all $n \ge 1$ and $x > 1$), the exact Eq. (35) identification of the scaled squared density on $(0, 1)$, the exact formula at $t = 1$, reciprocal symmetry for $t > 1$, and strict monotonicity of $f_{n+2}(t)$ in $n$ for every $t > 0$. The Kac-Rice identification of the closed-form formula with the expected Gaussian positive-root density is proved in the accompanying manuscript and remains outside the Lean formalization.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25023328](https://doi.org/10.5281/zenodo.25023328) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/duong-han-random-evolutionary-equilibria-density-monotonicity/verify/lean4) · [MIT license](LICENSE)

## Statements

Let $P_n(x)$ be the Legendre polynomial sequence defined by $P_0(x) = 1$, $P_1(x) = x$, and $(n+2)P_{n+2}(x) = (2n+3)x P_{n+1}(x) - (n+1)P_n(x)$. Write $L_d(p_{n+2}, p_{n+1}, p_n) = (2d+1)p_{n+1}^4 - p_n^2((2d-1)p_{n+2}^2 + 2p_{n+1}^2)$ and let `density n t` denote $f_{n+2}(t)$, as defined in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `duong_han_legendre_quartic` | For every $n \in \mathbb{N}$ and $x > 1$, $L_{n+1}(P_{n+2}(x), P_{n+1}(x), P_n(x)) > 0$. |
| `duong_han_scaled_density_sq_eq35` | For $0 < t < 1$, `scaledDensitySq n t` equals the Eq. (35) Legendre expression of Duong and Han. |
| `duong_han_density_at_one` | At $t = 1$, `density n 1 = (n + 1) / (2 * pi * sqrt(2n + 1))`. |
| `duong_han_density_reciprocal` | For $t > 1$, `density n t = t^(-2) * density n (1 / t)`. |
| `duong_han_density_strictMono` | For every $t > 0$, `fun n => density n t` is strictly increasing in $n$. |

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [DuongHan](DuongHan.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-duong-han-evolutionary-equilibria.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
