# Polarizing the shear in bounded-torsion PFR: sharp logarithmic exponents, ternary bounds, and a weighted-triangle $U^3$ inverse theorem

This formalization sharply improves quantitative bounded-torsion Polynomial Freiman-Ruzsa (PFR) bounds, characteristic-three exponents, matching universal lower bounds, and direct $U^3(\mathbb{F}_p^n)$ inverse correlation bounds via shear polarization, ten-coordinate shared-information-loss comparisons, Walsh-Hadamard matrix telescoping masks, and a weighted-triangle symplectic Fourier method.

Building on our earlier bounded-torsion PFR formalization ([PALOMAR-2026-12-15-000010](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000010&version=1), which proved $188 L - 73$), this work lowers the universal constant to $44 L$ for all $m \ge 2$, $\min(44L, 16L + 120, 12L + 300, 10L + 1500)$ for $m \ge 5$, and asymptotically $(27/5)L = 5.4L$ (where $L = \lceil \log_2 m \rceil$). It also doubles the universal lower bound to $\log_2 m - 8 - o(1)$, proves exact type-class equality $c_{\mathrm{KL}}(m) = \max\{B(m), B_+(m)\}$, sets the ternary record $b(3) \le 133/10 = 13.3$ (covering $3K^{14.3}$) and modulus-4 bound $b(4) \le 17$ (covering $2K^{18}$), and proves a direct $U^3(\mathbb{F}_p^n)$ inverse theorem with correlation $\ge 2^{-\mathbf{1}_{p=2}/2} \eta^{16 + 24 b(p)}$ (ternary exponent $1676/5 = 335.2$) together with energy-to-subgroup bounds. The self-contained binary bound $b(2) \le 11/2$ is included for completeness and is not claimed as a binary covering record.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper v2.0, DOI 10.5281/zenodo.25401017](https://doi.org/10.5281/zenodo.25401017) · [Source Lean 4.37.0-rc1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/pfr-shear-polarization-bounded-torsion/verify/lean4) · [MIT license](LICENSE)

## Statements

Definitions of finite probability laws (`FinLaw`, `SubLaw`), Shannon entropy (`shannonH`, `mutInfo`), entropic Ruzsa distances (`ruzsaDiff`, `ruzsaSum`), two-sided-admissible penalties (`AdmissiblePenalty`), universal constants (`constB`, `constBPlus`, `constCKL`), the upper bound `bBound`, the binomial lower bound `binomialLowerBound`, Gowers $U^3$ norms (`u3Norm8`), quadratic phases (`IsClassicalQuadPhase`, `IsFourthRootQuadPhase`), and additive energy (`additiveEnergy`) are given in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `bounded_torsion_pfr_universal_bounds` | Theorem 1 (caps and constants): $B(m), B_+(m), c_{\mathrm{KL}}(m) \le b(m)$ and $\le 44L$ for all $m \ge 2$; $\le 6L$ for all sufficiently large $m$; and $\le (27/5)L$ whenever $(27/5)L \ge 2^{2060}$. |
| `bounded_torsion_pfr_covering` | Theorem 1 (subgroup covering): two-sided covering by at most $p_{\max}(m) K^{1 + b(m)}$ cosets of a subgroup $H$ with $|H| \le |A|$ for every $m \ge 2$, specializing to $3K^{143/10}$ ($m = 3$) and $2K^{18}$ ($m = 4$). |
| `bounded_torsion_pfr_lower_and_type_class` | Theorem 2: doubled binomial lower bound $\log_2 m - 8 - o(1)$, asymptotic ratio sandwich $[1, 27/5]$ for $B(m), B_+(m), c_{\mathrm{KL}}(m)$, exact type-class equality $c_{\mathrm{KL}}(m) = \max\{B(m), B_+(m)\}$, and binary lower witnesses $> 6/5$ and $> 117/100$. |
| `weighted_triangle_u3_inverse` | Theorem 3 ($U^3(\mathbb{F}_p^n)$ inverse): correlation $\ge 2^{-\mathbf{1}_{p=2}/2} \eta^{16 + 24 b(p)}$ for every prime $p$, ternary $\eta^{1676/5}$, odd-prime uniform $\eta^{16 + 1056L}$ and asymptotic $\eta^{16 + (648/5)L}$, and sharpened binary fourth-root $\eta^{632/5}$ and classical $\eta^{1269/10}$ ($\eta \le 1/2$). |
| `energy_to_subgroup_bounds` | Theorem 3 (energy-to-subgroup): for $\mathcal{E}(A) \ge |A|^3/K$, a subgroup $V$ and coset meeting $A$ in $m_* > 0$ points with $|A||V|/m_*^2 \le K^\gamma$, where $\gamma = 9$ for $m = 2$ and $\gamma = 2b$ for any difference cap $b \ge 1$. |

The complete proof library lives in [PFRShear](PFRShear.lean) across 15 submodules covering Shannon information theory, admissible penalties, KL duality, chain-power lifts, extremal endpoint composition, shear polarization, uniform $44L$ and Walsh-Hadamard $(27/5)L$ masks, six-variable exact certificates (`CERT3`, `CERT2`, six-copy binary cyclic system), modulus-4 factorization, type-class equality, binomial lower bounds, and weighted-triangle symplectic Weyl-operator $U^3$ inverse extraction.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=3 lake build Challenge Solution
lake comparator --config=comparator-pfr-shear-polarization.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorem proofs open for comparison. [Solution.lean](Solution.lean) imports [PFRShear](PFRShear.lean) and prints the axiom dependencies of each proved theorem. The [Comparator configuration](comparator-pfr-shear-polarization.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
