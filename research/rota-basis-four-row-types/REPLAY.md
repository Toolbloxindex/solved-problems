# Reproduction Guide (`rota-basis-four-row-types`)

Every theorem, lemma, and obstruction in `paper.pdf` is proved analytically without computer assistance. The bundled verification suite provides an independent, exact-integer (zero-float, zero-solver) check of all constructive branches, arithmetic censuses, double-factorial probability inequalities, rank-5 exchanges, and matroid counterexamples.

## Requirements

- Python 3.10+ (standard library only; zero external packages or solvers).
- Optional for PDF rebuild: `pdflatex` with standard TeX Live `amsart` packages.

## Quick Verification

From the root of this directory, run:

```bash
bash verify/replay.sh
```

Expected runtime: under 20 seconds, under 30 MiB peak RSS.

## Verification Stages

1. **Zero-float AST gate:** Confirms zero floating-point literals, zero `float` references, and zero non-portable paths across all 10 Python modules.
2. **Constructive suite (`verify/step1/` & `verify/step2/`):**
   - Certifies 160 one-copy four-type squares and 105 even/two-fold squares across binary, graphic, parallel, and two non-representable extensions of the Vámos matroid $V_8$.
   - Certifies 192 width-3 rank-6 witness lifts (including $F_7 \oplus F_7$, $M(K_4) \oplus M(K_4)$, and $R_{10}$ plus a coloop), 75 proper tight-set splits across all ranks $1 \le s \le 5$, and 7,680 exhaustive subset contraction tests.
   - Recomputes the exact non-dominant core profile census through rank 60 ($6{,}309/6{,}440 = 98.0\%$ even-rank cores; $3{,}966/6{,}360 = 62.4\%$ odd-rank cores) and verifies integer bounds for the double-factorial inequality through $k = 100$.
3. **Independent clean-room verifier (`verify/verify_rota_blind.py`):**
   - Re-implements all matroid rank oracles from scratch (checking all 256 subset rank axioms on $V_8$ and all 162 bases of $R_{10}$).
   - Independently certifies 73 one-copy and 36 two-fold squares, 3,306 exact tuples of the double-factorial inequality ($k \le 20$) plus exact slot enumeration for $k = 2, b = 3$, 2,450 three-category rounded-vector alignments, 71 instances of the rank-5 balanced three-basis proof, and all three structural obstructions (including all 216 rational rank-6 splits and all 48,620 rank-9 subsets).

## Rebuilding the PDF

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```
