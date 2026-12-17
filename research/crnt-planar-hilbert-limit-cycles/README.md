# Certified Limit Cycles in Planar Chemical Reaction Networks: Three-Reaction Systems, Deficiency-One Quadrangles, and Trimolecular Oscillations

- **Author:** Tomás Correia ([ORCID 0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Version:** 1.0 (17 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25343422](https://doi.org/10.5281/zenodo.25343422) (Concept DOI: `10.5281/zenodo.25343421`)
- **Portfolio Page:** [www.tomdco.com/research/crnt-planar-hilbert-limit-cycles](https://www.tomdco.com/research/crnt-planar-hilbert-limit-cycles)
- **Classification:** Major Breakthrough (Tri-Family Audited)

## Main Results

1. **Boros-Hofbauer Four-Limit-Cycle Conjecture (`arXiv:2103.00972`, Section 5.1) and Five/Six-Cycle Unfoldings:** Proves unconditionally via 512-bit outward-rounded dyadic interval Krawczyk contraction that the trace-zero specialization `(c, p) = (0, -1)` admits a unique isolated regular order-four weak focus with negative fourth focal quantity, and exhibits an explicit rational parameter witness with a unique asymptotically stable positive equilibrium surrounded by four nested hyperbolic limit cycles (repelling, attracting, repelling, attracting from inside out). Certifies five (`B5`) and six (`B6`) nested hyperbolic limit cycles in two wider subfamilies, plus five-reaction nonnegative integer lifts.
2. **Deficiency-One Integer Directed Quadrangles:** Exhibits a rank-two, deficiency-one directed four-cycle on four nonnegative integer complexes with strictly positive rational rates admitting at least five nested limit cycles around its unique positive equilibrium (four small hyperbolic cycles certified locally plus a fifth outer limit cycle via a global convex Lyapunov trapping region and analytic isolation, case `Q3`), alongside `Q2` (four small cycles, stable equilibrium) and `Q2R` (five small hyperbolic cycles, real exponents).
3. **Trimolecular Chemical Hilbert Numbers (`arXiv:2406.05057v2`):** Establishes the first certified positive lower bound `W^a(3) >= 1` via an explicit attracting hyperbolic ellipse realized on the 90-rate complete reversible trimolecular graph, and gives an independent complete-graph reversible certification of `W(3) >= 10`, `M(3) >= 10`, and `S(3) >= 10` (explicitly crediting Ivan Bešević `hexagon:2612.01130` for ten cycles and Dave Goel `hexagon:2612.01344` for the adapted quadratic index obstruction in Section 9).

## Standalone Exact-Arithmetic Replay

See [REPLAY.md](REPLAY.md). Run:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_crnt_hilbert_4cycles.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_crnt_hilbert_4cycles.py
```

Both modes exit with code `0`, `0` bytes stderr, and byte-identical stdout (SHA-256 `66f6f773a033e578f1cc09f3d56b100e9ba7a6ab90a8c3946dd323603ac25acf`).
