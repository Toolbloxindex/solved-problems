# The Borodin-Kostochka Inequality from Maximum Degree 279

**Author:** Tomas Correia (`research@tomdco.com`, ORCID `0009-0002-4052-4142`)
**Date:** 19 December 2026
**Zenodo DOI (v1.0):** `10.5281/zenodo.25409837` (Concept DOI: `10.5281/zenodo.25409836`)
**Status:** Standalone v1.0 preprint + zero-float exact rational verification suite (independent human peer review and Lean 4 formalization pending)

## Main Result

**Theorem 1.** For every finite simple graph $G$ with maximum degree $\Delta(G) \ge 279$ and clique number $\omega(G)$,
$$\chi(G) \le \max\{\omega(G),\, \Delta(G) - 1\}.$$

This lowers the explicit maximum-degree threshold for the 1977 Borodin-Kostochka Conjecture by **471 degrees (62.8%)** from the December 2026 threshold of $\Delta \ge 750$ (following Reed 1999 at $10^{14}$, Liu-Sun-Wang-Zeng 2026 at $5.3 \times 10^6$, and Chen Oct/Dec 2026 at $1{,}000$ and $750$).

## Key Ingredients

1. **Sharp Two-Outsider Clique Restriction (Section 3.1):** For any clique $K$ of order $m \ge 10$ in a minimum counterexample, any two outsiders each seeing at least $4$ vertices of $K$ and sharing a neighbor in $K$ must be adjacent and miss the exact same single vertex of $K$. Every center of a selected clique ($m \ge 147$) therefore sees at most one external neighbor of multiplicity at least $4$, and at deficit $p = 2$ omitting at most $3$ centers yields a clean mixture of private pairs and triples of multiplicity at most $2$ (Section 4.3).
2. **Split-Event Dual-Rate Asymmetric LLL & Exact Potential Counts (Sections 5, 7, 8):** Splitting each clique failure by $(A, o, W)$ fixes support $X = B_1(K) \cup B_1(W)$, allowing distance-2 centers to pay only for failures using a star at that center ($\lambda = 1.48$ vs.\ family budget $\Lambda = 4.35$). A supermodular increasing-differences comparison passes to nested independent exponential survival tests evaluated via exact logarithmic differentiation and polynomial division at scale $2^{416}$.
3. **Full Generating-Function Leftovers & Bivariate Cut Fourier Bound (Section 6):** Evaluates the full bin-size generating function at $X = 113/100$ with first-two-arrival order statistics across bin sizes $2 \le l \le 11$, extends the matching recursion to $r_0 = \lfloor 305 q / 1000 \rfloor = 84$, and bounds dense neighborhoods ($128 \le a \le 145$) via a bivariate cut generating function and Fourier circle modulus product $D_N(t_x) D_N(t_y)$.
4. **Inductive Degree Lifting (Section 10):** A symmetric local-lemma independent-set argument on common intersections of $(k - 1)$-cliques ($|C_Q| \ge k - 5$, $(k - 5)^2 - 16k = (k - 1)(k - 25) > 0$ for $k \ge 26$) lifts the base case $D = 279$ to every $\Delta \ge 279$.

## Verification

Run the standalone zero-float, zero-solver Python 3.10+ verification suite:

```bash
bash verify/replay.sh
```

See `REPLAY.md` for full module inventory and expected outputs.
