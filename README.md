# Four-part Tverberg partitions in the plane and in higher dimensions

Every configuration of 10 labelled points in $\mathbb{R}^2$ (without any general-position restriction) admits at least 36 unordered four-part Tverberg partitions, matching the sharp simplex-and-barycenter witness and proving Sierksma's 1979 conjecture $\mathrm{Tv}_4(2) = 36$. In every dimension $d$ (with $m = d + 1$), every configuration of $3m + 1$ labelled points in $\mathbb{R}^d$ satisfies $6 T \ge 2^{m + \lceil m/2 \rceil}$, yielding $\liminf_{d \to \infty} \mathrm{Tv}_4(d)^{1/d} \ge \sqrt{8}$.

The four compared statements formalize Theorem 1, Theorem 2, and Remark 1.1 of Version 2.0 of the manuscript without external topological machinery. The full Sierksma conjecture $\mathrm{Tv}_r(d) = ((r - 1)!)^d$ in higher dimensions $d \ge 3$ at $r = 4$ and for $r \ge 5$ remains open.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25381968](https://doi.org/10.5281/zenodo.25381968) · [Main repository formalization](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/sierksma-tverberg-4-2-planar/verify/lean4) · [MIT license](LICENSE)

## Statements

For a labelled configuration $a : \mathrm{Fin}\, N \to \mathbb{R}^d$, an unordered $r$-part Tverberg partition is a partition of $\mathrm{Fin}\, N$ into $r$ nonempty pairwise-disjoint subsets whose convex hulls under $a$ share a common point. Write `tverbergCount r a` for the number of such partitions and

$$
\mathrm{Tv}_r(d) = \inf_{a : \mathrm{Fin}((r-1)(d+1)+1) \to \mathbb{R}^d} \mathrm{tverbergCount}(r, a),
$$

as defined in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `sierksma_planar_tv4_eq_36` | Every configuration of 10 labelled points in $\mathbb{R}^2$ has at least 36 unordered four-part Tverberg partitions, and $\mathrm{Tv}_4(2) = 36$. |
| `sierksma_highdim_tverberg_bound` | For every $d \in \mathbb{N}$ ($m = d + 1$) and every configuration of $3m + 1$ points in $\mathbb{R}^d$, $2^{m + \lceil m/2 \rceil} \le 6 \cdot \mathrm{tverbergCount}(4, a)$, and hence $2^{m + \lceil m/2 \rceil} \le 6 \cdot \mathrm{Tv}_4(d)$. |
| `sierksma_highdim_exponential_base` | $\liminf_{d \to \infty} \mathrm{Tv}_4(d)^{1/d} \ge \sqrt{8}$. |
| `sierksma_simplex_barycenter_sharp` | For every $d \in \mathbb{N}$, the simplex-and-barycenter configuration of $3(d+1) + 1$ points in $\mathbb{R}^d$ has exactly $6^d$ unordered four-part Tverberg partitions, giving $\mathrm{Tv}_4(d) \le 6^d$. |

The proof library spans 12 modules under [SierksmaTv42](SierksmaTv42.lean): [Defs.lean](SierksmaTv42/Defs.lean) provides the definitions, compactness limits, and polynomial density; [SharpWitness.lean](SierksmaTv42/SharpWitness.lean) certifies the $6^d$ witness; [PlanarWords.lean](SierksmaTv42/PlanarWords.lean), [SegmentCancellation.lean](SierksmaTv42/SegmentCancellation.lean), [LocalCertificate.lean](SierksmaTv42/LocalCertificate.lean), and [PlanarMain.lean](SierksmaTv42/PlanarMain.lean) prove Theorem 1 via moving-viewpoint angular words and a pure-kernel 960-case integer check; and [F4Field.lean](SierksmaTv42/F4Field.lean), [ParityReplacement.lean](SierksmaTv42/ParityReplacement.lean), [HomologyRank.lean](SierksmaTv42/HomologyRank.lean), and [HighDimMain.lean](SierksmaTv42/HighDimMain.lean) prove Theorem 2 via the $\mathbb{F}_4$ bilinear form and homology rank computation.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the four proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [SierksmaTv42](SierksmaTv42.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-sierksma-tverberg-4-2.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
