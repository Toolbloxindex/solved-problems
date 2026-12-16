# Exact Replay Instructions

## 1. Verify the Zero-Float Integer Certificate

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_proskurin_deg_bs.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_proskurin_deg_bs.py
```

Pass `--basis` to additionally print the full 75-direction homogeneous integer lattice basis for the `(10, 4)` system.

Expected output:
- `UNSAT (10,4), forced restricted triple count 98/3`
- `Ranks 311 585 nullity 75 parity rank 48`
- `SAT n = 6 degree = 3 s(0) = bs(0) = 6`, `SAT n = 9 degree = 4`, `SAT n = 13 degree = 5`
- `Fourteen-bit profiles after filtering 10 [...]`
- `Six-vertex orbits 2136 minimum margin 874912 excess >= 63049904113/1562500000`
- `UNSAT (20,6), hence B6 <= 19`
- `Finite degree bounds through degree 127` and `Uniform interpolation bound from degree 128` for both `3/5` and `317/100`
- `OR asymptotic squared degree / n <= 1083/2500`
- `PASS` (~4.0s, peak RSS ~72.1 MiB, byte-identical output in normal and `-O` modes)
- SHA-256 of `verify_proskurin_deg_bs.py`: `f2138c381a49a994017b3c0408ea97b849749e5a6489d09290db2e19d7a9d834`

## 2. Rebuild the Preprint PDF

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```
