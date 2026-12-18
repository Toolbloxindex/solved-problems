# Reduced-Nilpotency Group-Ring Bounds Below Base 4 for Erdős-Ginzburg-Ziv Constants, Product-Code Hollow Bounds, and Weighted Zero-Sum Variants

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 2.0 (18 December 2026; DOI [10.5281/zenodo.25391999](https://doi.org/10.5281/zenodo.25391999); concept DOI [10.5281/zenodo.25283553](https://doi.org/10.5281/zenodo.25283553); supersedes v1.0 [10.5281/zenodo.25283554](https://doi.org/10.5281/zenodo.25283554))
**Canonical research page:** [www.tomdco.com/research/egz-below-4-product-codes](https://www.tomdco.com/research/egz-below-4-product-codes)

## Summary

Building on the nested affine-hull and group-ring elementary-symmetric framework introduced by Han and Zhang (`arXiv:2610.40095v1`), proves explicit exponential upper bounds strictly below $4^n$ for Erdős-Ginzburg-Ziv constants across every fixed prime modulus $p \ge 2$ and composite modulus $m \ge 2$, together with four structural extensions:

- **Sharp reduced-nilpotency EGZ bounds strictly below $4^n$:** Exploiting $(J^d)^p = 0$ at $d = \lfloor n(p - 1)/p \rfloor + 1$ in $\mathbb{F}_p[\mathbb{F}_p^n]$, proves $s(\mathbb{F}_p^n) \le 1 + 2(p - 1)M_p(n, \lfloor n(p - 1)/p \rfloor) \le 1 + 2(p - 1)\Gamma_{p, p}^n$ and $s(C_m^n) \le 1 + 2(m - 1)\Gamma_{P, P}^n$ ($P = P^+(m)$) with $\Gamma_{p, p} \le 4 \cdot 2^{-1/p}(1 - 2^{-p}) < 4$, strictly sharpening Han and Zhang's $\binom{2n}{n}(m - 1) + 1$ bound for every $n > P$ and establishing the first explicit exponential bases below $4$ for fixed primes $p \ge 5$ (for example, $3.371186$ at $p = 5$ and $3.585682$ at $p = 7$).
- **Unequal-subspace degree splitting, coordinate-capacity pruning, and prime-layer sorting:** Proves flexible subspace-split bounds for mixed prime-power $p$-groups (such as $s(C_2^8 \oplus C_{64}) \le 205$ versus $637$, and exact $s(\mathbb{F}_2^n) = 2^n + 1$ in every dimension), optimal decreasing-cost prime-layer sorting for general finite abelian groups ($s(C_2 \oplus C_6 \oplus C_{12}) \le 45$ versus $221$), and short-sum $\eta(G)$ refinements.
- **Product-code bound for $p$-hollow sets beating Petrov in all three ternary residue classes:** Combines Mirandola and Zémor's code Kneser inequality (`arXiv:1501.06419`) with affine-dimension lower bounds on splitting components to prove $|A| \le b + \lfloor (c + (p - 2)H)/(p - 1) \rfloor$, strictly sharpening Petrov's (`arXiv:1606.03256`) ternary cap-set upper bound in all three residue classes of $n \bmod 3$ (`29, 70, 191, 546, 1293, 3561, 10272, 24594, 67980` for $n = 4..12$ versus Petrov's `30, 72, 196, 548, 1350, 3686, 10386, 25896, 70890`).
- **Exact Lucas cancellation criterion and weighted truncated-logarithm rank theorem:** Proves $L = p^a$ is necessary and sufficient for Lucas cancellation, certifies an unavoidable formal obstruction for every non-prime-power prescribed length $L$ even under arbitrary weighted squarefree sums, establishes composite prescribed-length allocations (such as $s_{36}(C_6^n)$ with base $< 1.774$), and proves an exact truncated-logarithm $Z$-basis rank theorem for weighted constants $s_W(\mathbb{F}_p^n)$ (for instance, $s_{\{\pm 1\}}(\mathbb{F}_5^4) \le 89$ versus $281$, and $s_{\{\pm 1\}}(\mathbb{F}_7^4) \le 133$ versus $421$).
- **Complete end-to-end Lean 4 formalization (`verify/lean4/`):** Version 2.0 machine-checks every main theorem, lemma, asymptotic base bound, self-contained code Kneser inequality, product-code hollow bound, Lucas criterion, truncated-logarithm weighted rank theorem, and concrete witness in `EGZBelow4` (`12,674` lines across `13` files under `leanprover/lean4:v4.37.0-rc1` + Mathlib `31ce06ea`, `6,661` Lake jobs, `0` `sorry`, `0` `admit`, `0` `native_decide`, `-DwarningAsError=true`, `autoImplicit = false`, all `73` audited declarations depending solely on `[propext, Classical.choice, Quot.sound]`, master theorem `EGZBelow4.egz_below_4_master`).

## Files

- `paper.pdf`: Compiled 8-page AMS journal (`amsart`) preprint PDF (SHA-256 `32aea657911f13cf4ccbac855c0942d93249a2e46c37dd32975052163050dfe7`).
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify/lean4/`: Portable Lean 4 formalization (`EGZBelow4.lean`, `EGZBelow4/*.lean`, `lakefile.toml`, `lean-toolchain`).
- `verify_egz_below4.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `8cc45a682bf901d52eab56543a6f9904b56d6426d19d6f94c295d26ea670b8b9`; `0` floats, `0` asserts, `0` failures in `8.22s` / `7.84s` under `-O`, peak RSS `25.9 MiB` under `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for Lean 4 formal verification, Python certification, and PDF compilation.

## Verification

```bash
cd verify/lean4 && lake build && lake env lean EGZBelow4/Audit.lean
cd ../..
prlimit --as=235000000:235000000 python3 -I -B verify_egz_below4.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_egz_below4.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent two-family adversarial auditing, Lean 4 formalization, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
