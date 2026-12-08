# Computer-assisted real-rootedness in [-1,0) for Ehrhart counting polynomials of all compositions (a,b,1,d)

Every four-part composition \((a,b,1,d)\) has real Ehrhart counting roots in \([-1,0)\), for all positive integers \(a,b,d\).

## Result

Let \(E_\sigma(u)\) be the Ehrhart counting polynomial of the composition polytope \(Q_\sigma\). For all positive integers \(a,b,d\), \(E_{(a,b,1,d)}\) has all its roots in \([-1,0)\), and \(-1\) is simple. Dividing by \(\binom{a(u+1)}a\) gives a quotient with \(b+1+d\) simple roots in \((-1,0)\). The limiting quotient as \(a\to\infty\) also has \(b+1+d\) simple roots in \((-1,0)\).

The two-part quotient and the quotient after appending a singleton strictly interlace. The same interlacing holds for their diagonal limits. At arbitrary length a finite Hilbert transform gives a recurrence for appending a singleton.

The earlier results on all three-part compositions, common strict interlacing through suffix weight seven, and the census through size 18 are included. So are the height-two arbor theorem with singleton internal vertices and arbitrary positive leaf weights, and the minimum of 76 in the specified three-parameter singleton arbor family with a nonreal pair.

## Source and scope

Christos A. Athanasiadis's Conjecture 1.4 asks whether all Ehrhart counting roots of composition polytopes are real and lie in \([-1,0]\). The unrestricted conjecture remains open. Frédéric Chapoton formulated the broader arbor question, which Yuran Xiu disproved with a branching example. [Athanasiadis, equation (1) and Conjecture 1.4](https://link.springer.com/article/10.1007/s00026-026-00812-2) · [Chapoton, Conjecture 2.2](https://arxiv.org/pdf/2503.04247v2#page=12) · [Xiu, Theorem 1.1 and §3](https://hexagonmath.org/pdf/2610.00235v2)

## Proof

The lattice-point count gives a beta integral for the quotient. Splitting the last two parts of \((a,b,1+d)\) deletes a single term. At real-axis crossings the resulting phase comparison reduces to a two-by-two determinant. Two integrations by parts isolate the determinant's weighted mean, and exact Bernstein inequalities bound it uniformly in the parameters. The continuous phase then reaches \(b+1+d\) distinct multiples of \(\pi\). A strict lower bound survives the diagonal limit. For interlacing, a beta covariance determines the sign of the appended-singleton quotient at each old root. [Full proofs](arbor-ehrhart-real-roots.pdf)

## Verification

The computer-assisted proof uses 42 exact bivariate Bernstein cases, including both unbounded parameter ranges. An independent implementation rebuilt the certificates with integers and rational numbers. Exact polynomial controls use two counting methods and two Sturm chains. The appendix also certifies that the six-dimensional Pitman–Stanley polytope with prefix bounds \((3,14,17,19,19,20)\) has exactly four real counting roots and one nonreal conjugate pair. The four-part theorem combines independently machine-reviewed written proofs with exact Bernstein certificates. The finite censuses use exact Python computation. Human expert verification is pending. This edition has no Lean formalization. [Verification appendix](arbor-ehrhart-real-roots.pdf)

## References

- Christos A. Athanasiadis, *Lattice Point Enumeration of Polytopes Associated to Integer Compositions*, equation (1), Conjecture 1.4 and §4. [Journal](https://doi.org/10.1007/s00026-026-00812-2)
- Frédéric Chapoton, *On posets and polytopes attached to arbors*, §1 and Conjecture 2.2. [Journal](https://doi.org/10.7146/math.scand.a-159563)
- Richard P. Stanley and Jim Pitman, *A Polytope Related to Empirical Distributions, Plane Trees, Parking Functions, and the Associahedron*, equations (6) and (33), Theorems 12 and 13. [Journal](https://doi.org/10.1007/s00454-002-2776-6)
- Yuran Xiu, *An Arbor Polytope with Nonreal Ehrhart Roots*, Theorem 1.1, Lemmas 2.1–2.2 and §3. [Preprint](https://hexagonmath.org/pdf/2610.00235v2)
- Tomás Correia, earlier editions. [Version 1.0, 7 December 2026](https://doi.org/10.5281/zenodo.24949357) · [Version 2.0, 8 December 2026](https://doi.org/10.5281/zenodo.24960790) · [Version 3.0, 8 December 2026](https://doi.org/10.5281/zenodo.24981018)

## Credits and license

Chapoton and Athanasiadis formulated the root problems. Gemini 4 Neon proposed the four-part beta bounds, the operator identities and the Pitman–Stanley example. OpenAI Codex (GPT-6, December 2026) rederived the proofs, supplied the limiting phase argument, regenerated the exact certificates and helped write the paper. A separate Codex session independently reviewed the proofs and replayed the calculations. Codex assisted with publication preparation. Text and PDF are licensed CC BY 4.0 and code Apache-2.0. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0)

