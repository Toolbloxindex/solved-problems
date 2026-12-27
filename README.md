# Exact Maximum Nakamura Numbers by Player Types: Disproof of a Conjecture of Freixas and Kurz and Separation Across Simple Game Classes

This formalization disproves Conjecture 1 of Josep Freixas and Sascha Kurz (*Social Choice and Welfare* 52(4), 2019, 607-634; `arXiv:1711.06611v3`) for every $t \ge 5$ and $n \ge t$, determines the exact maximum Nakamura number $\operatorname{Nak}^{\mathcal{T}}(n, t) = \operatorname{Nak}^{\mathcal{C}}(n, t) = n - r(t)$ across weighted and complete simple games (where $r(t) = \min\{r \in \mathbb{N} : 2^r + r \ge t\}$), proves the sharp $\nu = n - 2$ threshold $t \le 7$ giving the first strict separation between complete and general simple games at $t = 7$, and establishes the Dedekind bound $t \le D(2r) - 1 + 2r$ and double-logarithmic deficit $\Theta(\log_2 \log_2 t)$ for general simple games.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25063293](https://doi.org/10.5281/zenodo.25063293) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/freixas-kurz-nakamura-number-types-bound/verify/lean4) · [MIT license](LICENSE)

## Statements

For a simple game $G$ on `Fin n`, `G.numTypes` counts the desirability equivalence classes of players, `G.nakamuraNum : ℕ∞` is its Nakamura number, `nakThreshold t = min {r : t ≤ 2^r + r}`, and `dedekindNum k` is the $k$-th Dedekind number.

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `freixas_kurz_disproof_conjecture1` | For every $t \ge 5$ and $n \ge t$, there exists a vetoer-free, null-free weighted voting game on $n$ players with $t$ types and $\nu(G) > n - t + 2$. |
| `freixas_kurz_exact_weighted_and_complete` | For every $t \ge 5$ and $n \ge t$, every vetoer-free complete game with $t$ types satisfies $\nu(G) \le n - r(t)$, and a vetoer-free, null-free weighted game attains $\nu(G) = n - r(t)$. |
| `freixas_kurz_nu_n_minus_2_and_separation_t7` | Every vetoer-free simple game ($n \ge 4$) with $\nu(G) = n - 2$ has at most $7$ types, giving the first strict separation $\operatorname{Nak}^{\mathcal{C}}(n, 7) \le n - 3 < n - 2 = \operatorname{Nak}^{\mathcal{S}}(n, 7)$ for all $n \ge 7$. |
| `freixas_kurz_dedekind_upper_bound` | Every vetoer-free simple game on $n \ge 2$ players with $\nu(G) = n - r$ ($r \le n$) satisfies `G.numTypes ≤ dedekindNum (2 * r) - 1 + 2 * r`. |
| `freixas_kurz_double_log_bounds` | For every $t \ge 16$ and $n \ge t$, the optimal Nakamura deficit $r$ over general vetoer-free simple games satisfies $\frac{1}{2}\log_2 \log_2 t - \frac{1}{2} < r \le \lceil \log_2 \log_2 t + \log_2 \log_2 \log_2 t \rceil + 2$. |

The proofs live in [FreixasKurzNakamura](FreixasKurzNakamura.lean): [BinPacking.lean](FreixasKurzNakamura/BinPacking.lean) and [BinaryWeightFamily.lean](FreixasKurzNakamura/BinaryWeightFamily.lean) construct the weighted counterexample family $W(n, t)$; [CompleteUpperBound.lean](FreixasKurzNakamura/CompleteUpperBound.lean) proves the order-theoretic complete upper bound; and [GeneralSimpleGames.lean](FreixasKurzNakamura/GeneralSimpleGames.lean) proves the Hall/Tutte $t \le 7$ bound, the Dedekind upper and lower bounds, and the double-logarithmic asymptotics.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-freixas-kurz-nakamura-number.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorems open for comparison. [Solution.lean](Solution.lean) imports [FreixasKurzNakamura](FreixasKurzNakamura.lean) and verifies that all five proofs depend strictly on `[propext, Classical.choice, Quot.sound]`.
