# Four-Bit Quantization at High Noise and Fixed-Size Quantization at Low Noise

- **Author:** Tomás Correia ([ORCID 0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Version:** 1.0 (17 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25361397](https://doi.org/10.5281/zenodo.25361397) (Concept DOI: `10.5281/zenodo.25361396`)
- **Portfolio Page:** [www.tomdco.com/research/multibit-courtade-kumar-bounds](https://www.tomdco.com/research/multibit-courtade-kumar-bounds)
- **Classification:** Major Breakthrough (Cross-Family Audited)

## Main Results

All theorems hold for arbitrary deterministic quantizers `Q` with at most `2^k` labels without assuming balanced cells or full label usage.

1. **Universal Single-Cell Affine Level-One Fourier Bound and Stability (Theorem 1):** Proves `W_1(1_A) <= (12/5) a^2 + a/10` (`a = Pr(A)`) with quantitative stability (`Delta < 1/20000 => Pr(A triangle B) <= 1/2000`) and exact equality only at codimension-four subcubes, yielding `B(Q) <= 4` for all `16`-label quantizers via an exact integer-certified trigonometric majorant on `23` parameter boxes (`11` intervals, `12` rectangles, `505` frequency intervals) plus a concentrated-moment rigidity estimate.
2. **High-Noise Shannon Mutual Information for `2 <= k <= 4` (Theorem 2):** Proves `I(Q(X); Y) <= k C(p)` for all `2 <= k <= 4`, every dimension `n >= k`, and all `0 <= rho <= 1/400`, with equality for `rho > 0` if and only if `Q` partitions `{-1,1}^n` into `2^k` subcubes of codimension `k`.
3. **Dimension-Independent Low-Noise Mutual Information for All Fixed `k >= 2` (Theorem 3):** Using clipped entropy dissipation, two-scale Fourier approximation, and a two-block rare-slice lower bound, proves `I(Q(X); Y) <= k C(p)` for EVERY fixed integer `k >= 2` and EVERY dimension `n >= k` on the explicit dimension-independent interval `0 <= p <= 2^{-4P}` (`R = 2^{32768 k}`, `N = 2^{8 R^2}`, `P = 2^{8 N^4}`), with exact subcube-tiling rigidity.
4. **Gaussian Partition Obstruction and Diffuse Boolean Consequence for `k = 5, 6, 7` (Theorem 4):** Proves that no measurable Gaussian partition into `32, 64`, or `128` cells attains `B >= 47/10, 29/5, 349/50` respectively, implying via Lindeberg replacement that any five-, six-, or seven-bit Boolean counterexample to `B(Q) <= k` must have a coordinate influence exceeding `2^{-60}`.
5. **Chi-Squared Information Bounds and One-Step Recursion Obstruction (Theorem 5 & Proposition 5.1):** Proves `1 + I_{chi^2}(Q(X); Y) <= (1 + rho^2)^k` for `k = 3, 4` at `0 <= rho <= 1/128` and for every fixed `k >= 3` on a dimension-independent low-noise interval, and gives an exact radical series proving that the proposed scalar one-step recursion strictly overshoots `W_1` already at density `1/4`.

## Standalone Exact-Arithmetic Replay

See [REPLAY.md](REPLAY.md). Run:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_multibit_ck.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_multibit_ck.py
```

Both modes exit with code `0`, `0` bytes stderr, and byte-identical `317`-byte stdout (SHA-256 `e9b860588d2b6c34d185bd9528c66d521cf0fc04c40fddae9fa972f796362781`).
