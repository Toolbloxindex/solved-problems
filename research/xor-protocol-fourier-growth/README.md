# Centered Moments and Fourier Growth of XOR Fibers of Communication Protocols

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25292332](https://doi.org/10.5281/zenodo.25292332); concept DOI [10.5281/zenodo.25292331](https://doi.org/10.5281/zenodo.25292331))
**Canonical research page:** [www.tomdco.com/research/xor-protocol-fourier-growth](https://www.tomdco.com/research/xor-protocol-fourier-growth)

## Summary

Proves an unconditional upper bound on the level-k absolute Fourier weight L_{1,k}(h) of the XOR fiber h(z) = E[C(x,y) | x * y = z] of any interactive deterministic or randomized communication protocol C of worst-case cost d on n-bit inputs: writing ell = ceil(log_2(2n)), L_{1,k}(h) <= 2^{50+22k} (k ell)^{3k+3} d^{k-1} for all 2 <= k <= n. At level two this gives L_{1,2}(h) <= 2^{103} d ell^9, improving the FOCS 2023 bound O(d^{3/2} log^3 n) of Girish, Sinha, Tal, and Wu (arXiv:2307.13926) to the conjectured sharp linear exponent in d (matched up to polylog by two-block XOR majority) and saving a full factor of d at every fixed higher level. Combining this level-two bound with a self-contained Gaussian interpolation argument lifts the randomized communication lower bound for XOR-lifted Forrelation from Omega~(n^{1/3}) to Omega(sqrt(n) / log^8 n) (d >= 2^{-103} sqrt(N) ln N / ell^9), closing the quantum-versus-classical communication gap up to polylog factors.

## Files

- `paper.pdf`: Compiled AMS journal (`amsart`) preprint PDF (9 pages; SHA-256 `be1a2adb132660e0a6053b4907d176058df724acdb6c01eb83e654ca871d54c8`).
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard (`25118710`).
- `verify_xor_fourier_growth.py`: Standalone exact zero-float Python 3 verification script (442 lines; standard library only; SHA-256 `06eea597d8227a322456c23ee4d51390a3a247199ff50548799433186cfaeb9f`).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
prlimit --as=235000000:235000000 python3 verify_xor_fourier_growth.py
prlimit --as=235000000:235000000 python3 -O verify_xor_fourier_growth.py
```

Both commands exit `0` with byte-identical stdout (SHA-256 `e7154b8419e195dd9714e5d7c4a51ac84d03bf0da68e541062843bc7aedfab70`) in `6.65s` (`31,972 KiB` normal) and `5.86s` (`32,228 KiB` `-O`).

## Disclosure

AI-assisted mathematical reasoning with independent cross-family adversarial audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
