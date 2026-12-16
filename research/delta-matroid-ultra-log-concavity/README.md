# Ultra-Log-Concavity of Independent Sets of Delta-Matroids and Multimatroids via Sign-Averaged Lorentzian Polynomials

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25286627](https://doi.org/10.5281/zenodo.25286627); concept DOI [10.5281/zenodo.25286626](https://doi.org/10.5281/zenodo.25286626))
**Canonical research page:** [www.tomdco.com/research/delta-matroid-ultra-log-concavity](https://www.tomdco.com/research/delta-matroid-ultra-log-concavity)

## Summary

Completely and unconditionally resolves all three parts of Matt Larson's log-concavity conjecture for independent sets of arbitrary delta-matroids (`arXiv:2305.01008v3` / *Electron. J. Combin.* 32(2) P2.4, Conjecture 5) and extends the theorem to arbitrary multimatroids, removing every hypothesis on enveloping matroids, sheltering matroids, parity, or representability:

- **Full Resolution of Larson's Conjecture 1.5 ((1), (2), and (3)):** For every delta-matroid on $n$ signed pairs with $a_k$ independent partial transversals of size $k$ ($U_D(u, 0) = \sum_{k=0}^n a_k u^{n-k}$), proves the strongest Mason-type ultra-log-concavity inequality $k(n - k) a_k^2 \ge (k + 1)(n - k + 1) a_{k-1} a_{k+1}$ for all $1 \le k \le n - 1$, simultaneously implying all three conjectured inequalities with sharp equality for single-feasible-set and full-cube delta-matroids.
- **Weighted $q$-Lorentzian Engine via Omitted-Pair Sign Averaging:** Places coordinate variables $x_i$ on the *omitted* pairs ($G_{D, q, \lambda}(z, \mathbf{x}) = \sum_{S \in \mathrm{AdS}_n} q^{\nu(S)} (\prod_{s \in S} \lambda_s) z^{|S|} \prod_{i \notin \pi S} x_i$) for any $q \in [0, 1]$ and arbitrary $\lambda_s \ge 0$, expresses $G_{D, q, \lambda}$ by coordinate-wise averaging of dual-matroid homogenized Potts polynomials over random full transversals, and preserves the Lorentzian signature via a common nonzero isotropic Hessian row lemma (plus a completely self-contained Perron-Frobenius proof of directional-derivative preservation). Applies verbatim to all multimatroids on $n$ skew classes.
- **Sharp Variable-Placement Obstructions & Benchmark Examples:** Characterizes Lorentzianity of the fully signed form $F_D(z, \mathbf{w})$ (exact Boolean cube faces, $3^n$ families), exhibits an explicit $10$-element enveloped binary-matroid obstruction showing the selected-pair polynomial $P_D(z, \mathbf{w})$ fails Lorentzianity (Hessian determinant $-12{,}288$ on $\partial_{\mathbf{w}}^{\{3,\ldots,10\}} P_D$), and proves Morales's non-normal polytope (`arXiv:2609.02778v1`) admits a $63$-basis envelope while Bouchet and Duchamp's four-element delta-matroid (and all its twists and direct sums) admits neither an enveloping nor a sheltering matroid.

## Files

- `paper.pdf`: Compiled 7-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_delta_matroid_ulc.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `d6d1014c3419ecd39527da1509fbf11967b82c5504afa4fbd495f792c27bf064`; `0` floats, `0` true-divisions, `0` asserts; certifies all `4,980,259` labelled delta-matroids through $n = 5$ and `6,720` sampled trials through $n = 10$ in `6.78s` / `6.93s` under `-O`, peak RSS `93.5 MiB` under `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_delta_matroid_ulc.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_delta_matroid_ulc.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
