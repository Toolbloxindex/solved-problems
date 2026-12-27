# Reduced-Nilpotency Group-Ring Bounds Below Base 4 for EGZ Constants

This Lean 4 formalization proves Theorems 1 through 5 of *Reduced-Nilpotency Group-Ring Bounds Below Base 4 for Erdos-Ginzburg-Ziv Constants, Product-Code Hollow Bounds, and Weighted Zero-Sum Variants* (Edition v2.0). Exploiting sharp reduced nilpotency $(J^d)^p = 0$ at $d = \lfloor n(p - 1)/p \rfloor + 1$ in $\mathbb{F}_p[\mathbb{F}_p^n]$, it certifies explicit exponential upper bounds strictly below $4^n$ for $s(\mathbb{F}_p^n)$ and $s(C_m^n)$ for every fixed prime $p \ge 2$ and composite modulus $m \ge 2$, together with optimal prime-layer sorting, a product-code bound for $p$-hollow sets beating Petrov's ternary cap-set bound, an exact Lucas cancellation criterion for prescribed zero-sum lengths, and a truncated-logarithm weighted zero-sum bound.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25391999](https://doi.org/10.5281/zenodo.25391999) · [Original Lean 4.37.0-rc1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/egz-below-4-product-codes/verify/lean4) · [MIT license](LICENSE)

## Statements

For a finite abelian group $G$ of exponent $m \ge 2$, `egzConst G` is the Erdős-Ginzburg-Ziv constant $s(G)$, `sLenConst G L` is the prescribed-length constant $s_L(G)$, `gConst G` is the distinct zero-sum-free subset constant $g(G)$, `wConst G` is the maximum size $w(G)$ of an $m$-hollow subset, and `sWeightedConst p n W` is the weighted zero-sum constant $s_W(\mathbb{F}_p^n)$. Write $b_p(n) = M_p(n, \lfloor n(p-1)/p \rfloor)$ (`bp p n`) and $\Gamma_{p, p} = \inf_{0 < t \le 1} N_p(t) / t^{(p-1)/p}$ (`Gamma p p`).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `egz_below_4_main` | Theorem 1: $s(\mathbb{F}_p^n) \le 1 + 2(p-1)b_p(n)$, $g(\mathbb{F}_p^n) - 1 \le 2(p-1)b_p(n)$, $w(\mathbb{F}_p^n) \le 2b_p(n)$, $b_p(n) \le \Gamma_{p,p}^n$, composite bound $s(C_m^n) \le 1 + 2(m-1)b_P(n) \le 1 + 2(m-1)\Gamma_{P,P}^n$ ($P = P^+(m)$), explicit two-sided bounds on $\Gamma_{p,p} < 4$, $\lim_{n\to\infty} b_p(n)^{1/n} = \Gamma_{p,p}$, and strict sharpening of Han-Zhang's $\binom{2n}{n}$ for $n > P$. |
| `egz_flexible_prime_layer_bounds` | Theorem 2: exact $s(\mathbb{F}_2^n) = 2^n + 1$, globally optimal nonincreasing prime-layer chains for general finite abelian groups with strict improvement when some invariant factor is below the exponent, and mixed-group witnesses $s(C_2 \oplus C_6 \oplus C_{12}) \le 45$ and $s(C_2^8 \oplus C_{64}) \le 205$. |
| `egz_product_code_hollow_bound` | Theorem 3: product-code bound $w(\mathbb{F}_p^n) \le b_p(n) + \lfloor(M_p(n, R_0) + (p-2)H)/(p-1)\rfloor$, strict $w(\mathbb{F}_p^n) \le 2b_p(n) - 1$ for odd $p \ge 3$ and $n \ge 2$, and ternary cap-set witnesses $w(\mathbb{F}_3^4) \le 29$, $w(\mathbb{F}_3^5) \le 70$, $w(\mathbb{F}_3^6) \le 191$. |
| `egz_lucas_prescribed_lengths` | Theorem 4: exact Lucas cancellation iff criterion ($L = p^{v_p(L)}$, $g \equiv -1 \pmod L$, $\lfloor g/L \rfloor + 1 \not\equiv 0 \pmod p$), unconditional $p$-group prescribed-length bound and exact small-capacity equality $s_L(G) = L + S$, and composite length-allocation bounds. |
| `egz_weighted_truncated_log_bound` | Theorem 5: weighted zero-sum bound $s_W(\mathbb{F}_p^n) \le 1 + 2(p-1)b_W(D_p; c)$ for any unit-sum coefficient vector $c$, plus signed-weight witnesses $s_{\{\pm 1\}}(\mathbb{F}_3^2) \le 5$, $s_{\{\pm 1\}}(\mathbb{F}_5^4) \le 89$, and $s_{\{\pm 1\}}(\mathbb{F}_7^4) \le 133$. |

Inside the [`EGZBelow4`](EGZBelow4.lean) library, [`GroupRing.lean`](EGZBelow4/GroupRing.lean) proves reduced group-ring structure and sharp nilpotency, [`Peeling.lean`](EGZBelow4/Peeling.lean), [`Submult.lean`](EGZBelow4/Submult.lean), and [`Asymptotics.lean`](EGZBelow4/Asymptotics.lean) establish Theorem 1, [`Flexible.lean`](EGZBelow4/Flexible.lean) proves Theorem 2, [`CodeKneser.lean`](EGZBelow4/CodeKneser.lean) and [`Hollow.lean`](EGZBelow4/Hollow.lean) give a self-contained proof of Mirandola-Zémor's code Kneser inequality and Theorem 3, [`Lucas.lean`](EGZBelow4/Lucas.lean) proves Theorem 4, and [`Weighted.lean`](EGZBelow4/Weighted.lean) proves Theorem 5.

## Local verification

The project pins Lean `v4.37.0-rc1` and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build Challenge Solution
```

[`Challenge.lean`](Challenge.lean) imports only Mathlib and states the five theorems with `by sorry` placeholders for comparison. [`Solution.lean`](Solution.lean) imports [`EGZBelow4`](EGZBelow4.lean), proves all five statements without `sorry`, and prints the axiom dependencies of each theorem. The [Comparator configuration](comparator-egz-below-4.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
