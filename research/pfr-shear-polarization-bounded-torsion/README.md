# Polarizing the Shear in Bounded-Torsion PFR: Sharp Logarithmic Exponents, Ternary Bounds, and a Weighted-Triangle $U^3$ Inverse Theorem

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 2.0 (18 December 2026; DOI [10.5281/zenodo.25401017](https://doi.org/10.5281/zenodo.25401017); concept DOI [10.5281/zenodo.25265332](https://doi.org/10.5281/zenodo.25265332); supersedes v1.0 [10.5281/zenodo.25265333](https://doi.org/10.5281/zenodo.25265333))
**Canonical research page:** [www.tomdco.com/research/pfr-shear-polarization-bounded-torsion](https://www.tomdco.com/research/pfr-shear-polarization-bounded-torsion)

## Summary

Sharply advances quantitative bounded-torsion Polynomial Freiman-Ruzsa (PFR) bounds, characteristic-three exponents, matching lower bounds, and direct $U^3(\mathbb{F}_p^n)$ inverse correlation via shear polarization, ten-coordinate shared-information-loss comparisons, Walsh-Hadamard matrix telescoping masks, and a weighted-triangle symplectic Fourier method ($L = \lceil \log_2 m \rceil$):

- **Universal bounded-torsion PFR penalty & KL ($m \ge 2$):** $B(m), B_+(m), c_{\mathrm{KL}}(m) \le 44L$ uniformly ($4.3\times$ tighter than $188L - 73$), $\min(44L, 16L + 120, 12L + 300, 10L + 1500)$ for $m \ge 5$, and asymptotically $(27/5)L = 5.4L$ ($35\times$ asymptotic reduction via Walsh-Hadamard matrix masks).
- **Doubled universal lower bound & type-class equality:** $B(m), B_+(m), c_{\mathrm{KL}}(m) \ge \log_2 m - 8 - o(1)$ (pinning the optimal asymptotic ratio in $[1, 27/5]$), plus exact equality $c_{\mathrm{KL}}(m) = \max\{B(m), B_+(m)\}$ for every modulus $m \ge 2$.
- **Characteristic three & modulus four records:** $B(3), B_+(3), c_{\mathrm{KL}}(3) \le 133/10 = 13.3$ (covering $3K^{14.3}$, improving $14.94$ / $15.94$) via an exact 856-row six-variable certificate, $b(4) \le 17$ (covering $2K^{18}$), and self-contained binary $b(2) \le 11/2$ (explicitly crediting stronger external December 2026 binary covering bounds below $5$ by Iqbal and Uyar).
- **Direct weighted-triangle $U^3(\mathbb{F}_p^n)$ inverse theorem:** correlation $\ge 2^{-\mathbf{1}_{p=2}/2}\eta^{16 + 24 b(p)}$ without subset-BSG passage, collapsing the ternary exponent $91.8\times$ from $30,761.8$ to $1676/5 = 335.2$ (and binary cyclic $632/5$, plus energy-to-subgroup $|A||V|/m_*^2 \le K^9$ for $m = 2$).

## Files

- `paper.pdf`: Compiled 8-page AMS journal (`amsart`) preprint PDF (v2.0, SHA-256 `d9cc4cb455b148e09533a48a16055331b38da30aca2b3ee24c3b4f143f40eb31`).
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard (SHA-256 `486e6a64cfa3b7a1b860b6e1c17fd56de110679cd8709eb3955e9649f7273c9a`).
- `verify/lean4/`: Complete, end-to-end machine-checked Lean 4 formalization (`leanprover/lean4:v4.37.0-rc1` + Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`: `45,384` lines across `17` `.lean` files, `6,681` Lake build jobs, `0` errors, `0` warnings with `-DwarningAsError=true`, `0` `sorry`/`admit`/`axiom`/`native_decide`, and `215/215` audited public declarations depending solely on standard axioms `[propext, Classical.choice, Quot.sound]`).
- `verify_pfr_f2.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `ab96d50aeafccdcb1bfb7194d61fe133b7e6998f80ae579bc52af630e4925191`; `2,879,530` exact checks, `0` failures, `11.93s`, peak RSS `81,076 KiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
cd verify/lean4 && lake build && lake env lean PFRShear/Audit.lean
python3 -I -B verify_pfr_f2.py
python3 -I -B -O verify_pfr_f2.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof discovery, independent two-family adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
