# Improved Multi-User Uniquely Decodable Codes for the Binary Adder Channel

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25280508](https://doi.org/10.5281/zenodo.25280508); concept DOI [10.5281/zenodo.25280507](https://doi.org/10.5281/zenodo.25280507))
**Canonical research page:** [www.tomdco.com/research/binary-adder-multiuser-udcp](https://www.tomdco.com/research/binary-adder-multiuser-udcp)

## Summary

Establishes six simultaneous zero-error sum-rate lower-bound records for uniquely decodable codes on the $T$-user binary adder channel for every $T \in \{3, 4, 5, 6, 7, 8\}$, improving Balogh, Nguyen, Östergård, White, and Wigal (`arXiv:2312.11723v2`, November 2025) at every user count:

- **$T = 3$ (`n = 180`):** $C_3 > 1.563536615838$ (`+0.023964` bits/coordinate over `1.539572454928`, closing `8.8%` of the remaining gap to the entropy ceiling $3 - \frac{3}{4}\log_2 3 < 1.811278124460$) via parity-based directional tag routing and two-layer nested weight restrictions (`A = 16034975291280500050830381137251250`, `B = 18108968539746398925781250`); even a length-$12$ instance with $425{,}000$ exhaustively checked output tuples achieves $1.558091942973$, and cyclic symmetrization yields $C_{\mathrm{sym}, 3} > 0.521178871946$ at length $540$.
- **$T = 4$ (`n = 404`) and $T = 5$ (`n = 1200`):** $C_4 > 1.751420077286$ (`+0.000830`) via an exact local score-drop switching invariant ($s + 2t$) and $C_5 > 1.897897517473$ (`+0.000888`) via orthogonal four-column Hadamard modulo-$4$ tag splitting on $V \cup O$.
- **$T = 6, 7, 8$ & general Hadamard composition:** $R_6 > 2.017416717564$ (`+0.012152` at length $384$) and $C_{3+p+q+r} \ge R_6 + (C_p + C_q + C_r - 3)/4$, yielding $C_7 > 2.096870492381$ (`+0.019390`) and $C_8 > 2.176324267198$ (`+0.007996`) at length $384$ from the classical Mattas-Östergård $240$-pair, and $C_7 > 2.09734628912$ (`+0.019866`) and $C_8 > 2.17727586069$ (`+0.008947`) at length $2{,}408{,}832$ via composition with a self-contained length-$150{,}552$ interval pair.
- **Two-user audit:** Self-contained zero-float verification of the two-user frontier $1.319718286257 < C_2 < 1.480063425539$ (reproducing the 11 December 2026 public interval note and Lei Yu's September 2026 continuous projection converse `arXiv:2609.33625`) and an exact binary-hashing refinement of Wiman's unit-rate corner ($R_2 > 0.256399614088$ as $R_1 \to 1$).

## Files

- `paper.pdf`: Compiled 7-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_bac_udcp.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `152b613344322ca4be9e0a5c9269e055f04305b4e100b2bdce9398a9e047238d`; `553,369` exact checks, `0` failures, `3.83s` / `3.88s` under `-O`, peak RSS `59.1 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_bac_udcp.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_bac_udcp.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
