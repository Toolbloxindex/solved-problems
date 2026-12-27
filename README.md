# Exact Polynomiality and Disproof of Readdy's Conjecture on the Hilbert Series of the Moduli Space $\overline{\mathcal{M}}_{0,n}$

Readdy (Adv. in Appl. Math. 47(3), 2011, Conjecture 4.1) conjectured that the shifted normalized exponential-polynomial coefficient $Q_k(s, t)$ in

$$
[x^{2s-k} e^{tx}] f_{s+t-1}(x) = (-1)^s \frac{t^{2s+2t-2k-2}}{2^{s-k} (s-k)! (t-k)!}\, Q_k(s, t)
$$

for the diagonal exponential generating functions $f_j(x)$ of $H^*(\overline{\mathcal{M}}_{0, n+3})$ is a polynomial of total degree $k$ on $\Lambda_k = \{(s, t) : s \ge k, t \ge \max(k, 1)\}$. Working purely algebraically over $\mathbb{Q}$, formal power series, Laurent series, and multivariate polynomials, this development establishes the exact degree-$3k$ Positive Replacement Theorem for every $k \ge 0$ under the unshifted normalization $2^s s! t!$, proves non-divisibility on all $\lfloor 3k/2 \rfloor - 1$ simple pole lines, and completely disproves Conjecture 4.1 (even without degree restriction) for every $k \ge 2$.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25068635](https://doi.org/10.5281/zenodo.25068635) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/readdy-moduli-space-hilbert-asymptotics/verify/lean4) · [MIT license](LICENSE)

## Statements

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `readdy_positive_replacement` | For every $k \ge 0$, there is a unique bivariate polynomial $R_k(s, t) \in \mathbb{Q}[s, t]$ realizing $[x^{2s-k} e^{tx}] f_{s+t-1}(x)$ under the unshifted normalization $2^s s! t!$; it has exact total degree $3k$, top homogeneous component $\frac{2^k}{3^k k!} s^k t^k (5s + 9t)^k$, divisibility $s^{\underline{\lceil k/2 \rceil}} t^k \mid R_k$, exact $[s^{2k}]$ and positive $[t^{2k}]$ leading coefficients, and non-divisibility along all $\lfloor 3k/2 \rfloor - 1$ simple pole lines for $k \ge 2$. |
| `readdy_conjecture_disproof_all_ge_two` | For every $k \ge 2$, Conjecture 4.1 fails even with no degree restriction on $Q_k$. |
| `readdy_conjecture_dichotomy` | Both verbatim Conjecture 4.1 (`ReaddyConjectureAt k`) and the unbounded-degree version (`ReaddyConjectureAnyDeg k`) hold if and only if $k = 0$ or $k = 1$. |
| `readdy_k2_line_and_prime_poles` | Along $t = 2$ at $k = 2$, $Q_2(s, 2) = (50 s^2 + 197 s + 288)/18 + 11/(s - 1)$ for all $s \ge 2$, and for every prime $p \notin \{2, 3, 11\}$, $p \mid Q_2(p + 1, 2).\mathrm{den}$. |
| `readdy_exp_poly_coeff_unique` | Exponential-polynomial coefficient extraction `HasExpPolyCoeff` is algebraically unambiguous. |

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-readdy-moduli-hilbert-asymptotics.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and defines Keel's recursion, exponential polynomials, and Readdy's conjecture predicates. [Solution.lean](Solution.lean) proves all five theorems via `ReaddyModuli` and prints their axiom dependencies, strictly within `propext`, `Classical.choice`, and `Quot.sound`.
