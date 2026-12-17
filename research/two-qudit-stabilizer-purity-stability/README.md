# Sharp Stabilizer Purity, Quantitative Stability, and Odd-Prime Structural Bounds for Two Prime-Dimensional Qudits

- **Author:** Tomás Correia ([ORCID 0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Version:** 1.0 (17 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25349492](https://doi.org/10.5281/zenodo.25349492) (Concept DOI: `10.5281/zenodo.25349491`)
- **Portfolio Page:** [www.tomdco.com/research/two-qudit-stabilizer-purity-stability](https://www.tomdco.com/research/two-qudit-stabilizer-purity-stability)
- **Classification:** Flagship (Cross-Family Checked)

## Main Results

Establishes four exact results on stabilizer purity `Pi_2` and stabilizer Renyi entropy `M_alpha` for pure states of two odd-prime qudits under the product Weyl-Heisenberg group (Open Quantum Problem E28; transparently crediting prior independent Dec 14, 2026 claims by FatManLean / Nasser for the bare two-qutrit value `17/81` and orbit count, Xiang `Zenodo 25008375` for `40613/200000`, and Donahue / TruReturing / Peng for qualitative larger-prime notes):

1. **Independent Degree-20 Exact Integer Certificate, Quantitative Stability, and All Orders `alpha >= 2` (`p = 3`):** Proves `N^6 P - (17/81) N^10 >= 10^{-6} A(E_1 + E_2)` across all `10,328` Clifford orbits (`446` positive integer squares, `7,988,904` monomial pairs, exact finite Fourier verification `D_F y - T y = 20 D_F^2 r_*`), yielding the quantitative infidelity stability bound `Pi_2(z) - 17/81 >= (1 - max_{psi in E} |<psi, z>|^2) / (50000 * 10^8)^2`, complete classification of the unique `233,280`-ray unitary Clifford orbit `E`, and sharp `max M_alpha = log(9^alpha / (9^{alpha - 1} + 8)) / (alpha - 1)` for every real `alpha >= 2` with identical maximizers.
2. **Explicit Uniform Projective Local Minimality for All Odd Primes `p >= 5`:** Certifies attainment of `(2d - 1)/d^2` (`49/625` at `p = 5`, `97/2401` at `p = 7`, `d = p^2`) by `phi_nu(x, y) = p^{-1} omega^{x^3 + 3 nu x y^2}` and proves explicit projective local-minimum stability `Pi_2(z) - (2d - 1)/d^2 >= t^2/1000` (`p = 5`, `t <= 1/16`) and `>= t^2/(10 d)` (`p >= 7`, `t <= 1/(8p)`).
3. **Sharp Global Variance Bound for Conditional-Stabilizer States (`p >= 5`):** Proves `d^2 Pi_2(z) >= 2d - 1 + V` for every state `z(x, y) = p^{-1} g(x) omega^{kappa y^3 + A(x) y^2 + B(x) y}` with arbitrary complex row weights `g(x)` and arbitrary functions `A, B`.
4. **Complete Exact Equality Classifications (`p = 5, 7`):** Proves at `p = 5` that every minimizing conditional-stabilizer state and every minimizing flat fifth-root phase state `omega^{f(x, y)}/5` (for completely arbitrary `f: F_5^2 -> F_5`) reduces to degree `<= 3` and falls into exactly `2` Clifford orbits (`x^3 + xy^2` and `x^3 + xy^2 + y^3`), and classifies the `3` cubic Clifford orbits (`c x^3 + xy^2`, `c = 1, 2, 4`) at `p = 7`.

## Standalone Exact-Arithmetic Replay

See [REPLAY.md](REPLAY.md). Run:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_qudit_magic.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_qudit_magic.py
```

Both modes exit with code `0`, `0` bytes stderr, peak RSS ~`168.7 MiB`, and byte-identical `847`-byte stdout (SHA-256 `f5376efdcb90617f6dbc654e0b2d6821623d98316bbcc714b6cf3b1878a689a1`).
