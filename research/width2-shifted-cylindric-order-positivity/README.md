# Order Polynomial Positivity for Width-Two Posets, Shifted Skew Shapes, and Periodic Skew Diagrams

- **Author:** Tomás Correia ([ORCID 0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Version:** 1.0 (17 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25343714](https://doi.org/10.5281/zenodo.25343714) (Concept DOI: `10.5281/zenodo.25343713`)
- **Portfolio Page:** [www.tomdco.com/research/width2-shifted-cylindric-order-positivity](https://www.tomdco.com/research/width2-shifted-cylindric-order-positivity)
- **Classification:** Major Breakthrough (Tri-Family Audited)

## Main Results

Completely resolves all three parts of Conjecture 1.5 (Conjectures 7.1, 7.9, and 7.10) of Ferroni, Morales, and Panova (`arXiv:2503.16403v3`):

1. **Disproof of Conjecture 7.1 (Width-Two Posets):** An explicit `43`-element width-two poset (`m = 21`, `k = 22`, generating cross-comparisons `b_1 < a_16`, `b_15 < a_17`) has linear order-polynomial coefficient `c_1 = -3005753/608359048206 < 0`, positive coefficients in degrees `2..43`, and a strictly Ehrhart-positive order polytope. An infinite two-generator family (`m = k = h >= 1000`, `b_1 < a_{h-2}`, `b_10 < a_{h-1}`) has `c_1 < 0` for all `h >= 1000` and strictly positive Ehrhart polynomials for all `h >= 50000`. Exhaustive exact integer computation certifies exact minimality at `43` among all width-two posets with at most two generating cross-comparisons (`11,652,893` states through size `42`) and excludes every unrestricted width-two poset of size at most `17`, placing the unrestricted minimum in `[18, 43]`.
2. **Proof of Conjecture 7.10 (Shifted Skew Shapes):** Proves order-polynomial positivity for every shifted skew shape via exterior-algebra moving-source determinants and exact telescoping lower bound `c_1 >= 2^{L-1} B(L, L) > 0` for every connected shape meeting the main diagonal with first outer part `L`, attained precisely at the full shifted staircase.
3. **Resolution of Conjecture 7.9 (Periodic / Cylindric Skew Diagrams):** Proves order-polynomial positivity for every ordinary periodic skew diagram via a sign-canceling periodic lattice-path involution (`(-1)^{(\ell - 2)a + (\ell - 1)a} = (-1)^a`), and exhibits explicit `8`-cell (`c_1 = -1/840`, including a contiguous-column dual) and `16`-cell (`c_1 = -1/3003`) counterexamples separating the weaker eq. (7.1) and printed cell-relation conventions in Section 7.2 of Ferroni, Morales, and Panova.

## Standalone Exact-Arithmetic Replay

See [REPLAY.md](REPLAY.md). Run:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_order_positivity.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_order_positivity.py
```

Both modes exit with code `0`, `0` bytes stderr, and byte-identical stdout (SHA-256 `6515223c932f8394d49cd3f927bdcf1425ae954af9f6d2ac17e21847072c2976`).
