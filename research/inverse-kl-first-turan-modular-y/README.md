# Isolated First-Index Turan Failures in Every Feasible Rank and Inverse Z-Polynomial Log-Concavity for Modular-Restriction Matroids

- **Author:** Tomás Correia ([ORCID 0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Version:** 1.0 (17 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25345526](https://doi.org/10.5281/zenodo.25345526) (Concept DOI: `10.5281/zenodo.25345525`)
- **Portfolio Page:** [www.tomdco.com/research/inverse-kl-first-turan-modular-y](https://www.tomdco.com/research/inverse-kl-first-turan-modular-y)
- **Classification:** Flagship (Cross-Family Checked)

## Main Results

Addresses open problems of Badalov (`arXiv:2609.13417`, Section 8) and extends rank-five work of Davis (2026) and rank-metric hyperplane merging of Berczi, Coron, Eur, and Li (`arXiv:2610.17135`):

1. **Isolated First-Index Turan Failure in Every Feasible Rank (`r >= 5`):** For every integer `r >= 5` and every prime power `q >= 1 + 8 H^2` (`d = r - 1`, `H = 4 d (d + 1) 2^{3d}`), constructs a simple 3-connected rank-`r` merged matroid over `D_{2d}(q) (+) U_{m,m}` whose ordinary inverse Kazhdan-Lusztig polynomial `Q_M(t)` has strictly decreasing positive coefficients, strictly negative first Turan determinant `Delta_1(M) < 0` with `c_1^2 / (c_0 c_2) ~ 18/q`, strictly positive higher Turan determinants `Delta_j(M) > 0` for all `2 <= j < deg Q_M`, and strictly log-concave inverse Z-polynomial `Y_M(t)`.
2. **Uniform Small-Field Thresholds & Deletion Sign Reversal:** Certifies `Delta_1(M) < 0` for all prime powers `q >= 16` at rank `r = 5` (degree-44 forward-difference certificate) and `q >= 13` for all ranks `r >= 6`, plus a rank-5 single-point deletion pair `(N', M' = N' \ e)` flipping `Delta_1` from positive to negative.
3. **Log-Concavity of `Y_M(t)` for Truncations & Modular-Restriction Matroids:** Proves log-concavity of `Y_M(t)` for every truncation of any finite direct sum of projective geometries over arbitrary mixed fields (and finite direct sums thereof) via a self-contained Lorentzian Hessian closure lemma, three-case Schur complement certificates, and middle-positivity induction, and extends this via a coordinatization-free synthetic argument to every loopless matroid whose proper-flat restrictions have modular flat lattices.

## Standalone Exact-Arithmetic Replay

See [REPLAY.md](REPLAY.md). Run:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_inverse_kl.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_inverse_kl.py
```

Both modes exit with code `0`, `0` bytes stderr, and byte-identical `1,919`-byte stdout (SHA-256 `bad490e69753c7516aca7bd98955140496d3d14816bf9aefc1b0aae0808aaa24`).
