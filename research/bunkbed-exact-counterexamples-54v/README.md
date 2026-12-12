# Exact Uniform Counterexamples to the Bunkbed Conjecture on 54 Vertices, 57 Planar Vertices, and 397 Vertices with Random Posts

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `thomas.correia.dc@gmail.com`)
**Edition:** Version 1.0 (12 December 2026; DOI [10.5281/zenodo.25114707](https://doi.org/10.5281/zenodo.25114707); concept DOI [10.5281/zenodo.25114706](https://doi.org/10.5281/zenodo.25114706))

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained LaTeX manuscript and compiled 16-page PDF proving **Theorems 1, 2, and 3**:
  1. **Fixed-post uniform-$1/2$ counterexample `H54` ($n = 54$, $m = 130$, $|T| = 3$, nonplanar with explicit $K_{3,3}$ subdivision):** exact reduced gap $-44048346544912417043202761606423595644343 / 2^{260} \approx -2.3776 \times 10^{-38} < 0$ for $(u, v) = (0, 50)$ ($133\times$ smaller than Gladkov, Pak, and Zimin's Theorem 1.2 construction of $7{,}222$ vertices, $28$ vertices smaller than their Remark 4.2 $82$-vertex computational record, and $19$ vertices smaller than Nowicki's $73$-vertex fair-bond witness).
  2. **Fixed-post planar uniform-$1/2$ counterexample `P57` ($n = 57$, $m = 131$, $|T| = 3$, planar with explicit $76$-face cellular sphere embedding, Euler characteristic $57 - 131 + 76 = 2$):** exact reduced gap $-188535583004119652535772314039030761360823 / 2^{262} \approx -2.5441 \times 10^{-38} < 0$ for $(u, v) = (0, 53)$ ($126\times$ smaller than GPZ Theorem 1.2, $25$ vertices smaller than GPZ Remark 4.2, and $16$ vertices smaller than Nowicki's $73$-vertex planar witness).
  3. **Sparser fixed-post witnesses `H54s` ($n = 54$, $m = 129$, $p = 7/13$, reduced denominator $13^{258}$) and `P57s` ($n = 57$, $m = 130$, planar with $75$ faces, $p = 7/13$, reduced denominator $13^{260}$):** exact polynomial root brackets via Descartes' rule of signs and Möbius positivity on $[1/2, 7/13]$ and $[13/25, 7/13]$, local single-edge and single-vertex deletion minimality, and strict positivity $\Delta_{\mathrm{rand}}(p, q) > 0$ for all $0 \le q < 1$ under independent random posts on all four small graphs.
  4. **Unconditioned all-random uniform-$1/2$ counterexample `U397` ($n = 397$, $m = 2{,}831$, all $6{,}059$ horizontal and vertical bunkbed edges independently open with probability $1/2$):** exact reduced negative gap with a $1{,}686$-digit odd numerator over $2^{5788}$ ($\approx -1.3865 \times 10^{-57} < 0$) for $(u, v) = (0, 53)$, reducing the $7{,}523$-vertex all-random construction of Gladkov, Pak, and Zimin (Theorem 6.1) by a factor of $19$, certified via exact cut-vertex hub factorization, dual core algorithms, and dual clique-gadget multivariate subset convolutions with partition-poset Möbius inversion.
- `verify/lean4/`: Complete end-to-end pure-kernel Lean 4.33.1 / Mathlib formalization (`Bunkbed54v`, `1,878` library LOC across `23` Lean files, zero `sorry`, zero `native_decide`, `-DwarningAsError=true`, `autoImplicit = false`, `45/45` audited declarations strictly standard axioms: 45/45 on `[propext, Classical.choice, Quot.sound]` (or proper subset)). See [verify/lean4](https://github.com/Toolbloxindex/solved-problems/tree/main/research/bunkbed-exact-counterexamples-54v/verify/lean4), [STATEMENT_CHECK.md](https://github.com/Toolbloxindex/solved-problems/blob/main/research/bunkbed-exact-counterexamples-54v/verify/lean4/STATEMENT_CHECK.md), and [VERIFICATION.md](https://github.com/Toolbloxindex/solved-problems/blob/main/research/bunkbed-exact-counterexamples-54v/verify/lean4/VERIFICATION.md).
- `verify/verify_bunkbed_tiny.py`: Standalone zero-float Python 3 verification script ($771$ lines, Python 3.9+, standard library only, zero floating-point operations, zero Monte Carlo trials, explicit `require()` checks active under `-O`) verifying every graph specification, cellular rotation system, $K_{3,3}$ and $K_5$ non-planarity certificate, dual fixed-post exact counts (two-layer frontier and single-layer maximal-interval gluing), exact gap polynomials and root brackets, Möbius interval proofs, single-spoke and hub-deletion minimality, random-post polynomial positivity, dual `U397` core counts and clique-gadget convolutions, and brute-force BFS checks on small test graphs and cliques.
- `verify/search_bunkbed.py`: Standalone exact integer bounded-search script ($192$ lines, standard library only) using the $68$-state antisymmetric transfer quotient to reproduce the bounded neighborhood scans at orders $53, 54, 56, 57$ and the exhaustive $2{,}220{,}075$-tuple eight-run scan for $11 \le n \le 30$ at both $p = 1/2$ and $p = 7/13$.

## Reproducing Verification and PDF Build

### 0. Re-verify the Lean 4.33.1 formalization

From inside `verify/lean4/` (with Lean 4.33.1 / elan installed):

```bash
lake exe cache get && lake build
```

### 1. Run the zero-float exact verifier

Requires Python 3.9 or later (standard library only, ~59 seconds, ~211 MiB peak resident memory):

```bash
python3 -I -B -O verify/verify_bunkbed_tiny.py
```

Optional flags:

- `python3 -I -B -O verify/verify_bunkbed_tiny.py --only fixed`: verify only the four fixed-post graphs (`H54`, `P57`, `H54s`, `P57s`), including planarity/non-planarity, dual exact counts, polynomials, root brackets, Möbius intervals, and deletion minimality.
- `python3 -I -B -O verify/verify_bunkbed_tiny.py --only random`: verify random-post positivity for all $0 \le q < 1$ on the four small graphs.
- `python3 -I -B -O verify/verify_bunkbed_tiny.py --only full --details`: verify `U397` and print all $8$ exact core differences $g_0, \dots, g_7$ and all $3$ exact hub failure counts $F_A, F_B, F_C$.
- `python3 -I -B -O verify/verify_bunkbed_tiny.py --adjacency`: also emit the complete adjacency lists of all five graphs.

### 2. Reproduce the optional bounded searches

```bash
python3 -I -B -O verify/search_bunkbed.py --p 1/2
python3 -I -B -O verify/search_bunkbed.py --p 7/13
python3 -I -B -O verify/search_bunkbed.py --tiny --p 1/2
python3 -I -B -O verify/search_bunkbed.py --tiny --p 7/13
```

### 3. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`, `amsart`, `tikz`, `booktabs`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Transparency Note

AI mathematical reasoning tools assisted with proof development, independent cross-family adversarial auditing, exposition, Lean 4 formalization, and verification scripting. The exact `p = 1/2` fixed-post counterexamples `H54` (`hProbabilityGap`, `hConnected`) and planar `P57` (`pProbabilityGap`, 76-face `Planar.planar_certificate`, and straight-line `Planar.Drawing.straight_line`) are formally verified end-to-end in pure-kernel Lean 4.33.1 against Mathlib (`0df444a360eaa60ab8c11dca51a86af692955474`), with zero `sorry`, zero `native_decide`, zero warnings, and `45/45` audited declarations depending strictly on standard axioms (45/45 on `[propext, Classical.choice, Quot.sound]` (or proper subset)), alongside the independent zero-float verifier `verify/verify_bunkbed_tiny.py`. Independent human specialist peer review remains pending, and the author takes full responsibility for the mathematical content.
