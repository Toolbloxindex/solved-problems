# Ehrhart real-rootedness for three-part compositions and arbors of height at most two with singleton internal vertices

The counting polynomial of every three-part composition polytope has only real roots in $[-1,0)$.

## Result

Let $E_\sigma(u)$ count lattice points of the $u$th dilate of the composition polytope $Q_\sigma$. If $\sigma=(a,b,c)$ with positive integers $a,b,c$, then

$$
E_{(a,b,c)}(u)=\binom{a(u+1)}a P(u+1),
$$

where $P$ has degree $b+c$ and $b+c$ distinct roots in $(0,1)$. The binomial factor supplies a simple root at $-1$ and any remaining roots of the counting polynomial.

For arbitrary positive first two parts $a,b$, the same factorization has a degree-$b+m$ quotient with $b+m$ distinct roots in $(0,1)$ whenever the remaining composition has weight $m\le7$. At each fixed $a,b,m$ with $1\le m\le7$, a common strict interlacer also works for every nonzero nonnegative linear combination of these quotients. The interlacing suffixes for $m=1,\ldots,7$ are $\varnothing$, $(1)$, $(1,1)$, $(1,1,1)$, $(1,1,1,1)$, $(1,2,1,1)$ and $(1,1,2,1,1)$.

Every real counting root of a composition polytope lies in $[-1,0)$. For all compositions the first-part binomial divides the polynomial and $-1$ is simple. For two parts the quotient has exactly one simple root in each open interval $(-\ell/b,-(\ell-1)/b)$ for $1\le\ell\le b$. Every composition of size at most 18 has all counting roots in $[-1,0)$.

An arbor of height at most two with singleton internal vertices and arbitrary positive leaf weights has all Ehrhart roots in $[-1,0)$. Adding a singleton leaf at a singleton root gives weak interlacing. In the family of singleton arbors built from one $L$-leaf star and $c$ copies of an $S$-leaf star under two successive singleton vertices, with $L>S\ge1$ and $c\ge2$, the minimum size with a nonreal pair is 76. Exactly three members of that size have a nonreal pair. Their $(L,S,c)$ values are $(55,1,9)$, $(53,1,10)$ and $(51,1,11)$.

## Source and scope

Frédéric Chapoton posed the interval-root conjecture for arbors. Yuran Xiu disproved it with a branching tree. Christos A. Athanasiadis posed the counting-root statement for composition polytopes as Conjecture 1.4. The present results give partial progress on the composition problem, which remains open for unrestricted compositions. The size-76 minimum is within the stated family of branching arbors. [Chapoton, Conjecture 2.2](https://arxiv.org/pdf/2503.04247v2#page=12) · [Xiu, Theorem 1.1 and §3](https://hexagonmath.org/pdf/2610.00235v2) · [Athanasiadis, equation (1) and Conjecture 1.4](https://link.springer.com/article/10.1007/s00026-026-00812-2)

## Proof

Replace lattice coordinates by their cumulative sums plus their indices. The result is a subset with a minimum occupancy in each prefix. For two blocks the quotient at grid nodes is a beta moment with known sign. For three parts, the reflection formula gives a complex amplitude from two increasing functions of the beta variable. At the crossings where the imaginary coordinate vanishes, positive covariance gives the sign of the real coordinate. The change of argument forces $b+c$ distinct quotient roots.

For short suffixes, integration by parts reduces all suffix moments to two coordinates. The determinant of the coefficient vectors gives the signs of the quotients at the common interlacer's roots. Exact rational Bernstein bounds certify these determinants for all positive choices of the leading parts. For height-two arbors, the first two moments of the leaf slacks give alternating signs between the distinct roots of the child count factors. Removing known real factors in the restricted arbor family leaves a polynomial of degree at most five, which gives the exact census test. [Full proofs](arbor-ehrhart-real-roots.pdf)

## Verification

An independent machine review checked all seven theorems and the interlacing obstruction. Two exact counting and root-checking routes cover sizes 13 through 18 in the composition census and the restricted arbor minimum. Rational arithmetic certifies the short-suffix determinant signs. Two compositions of size 18 with the same first two parts have real-rooted quotients without a common weak interlacer. Their sum has one nonreal conjugate pair, as certified by exact Sturm counts and a Laguerre inequality. Human expert verification is pending, and this edition has no Lean formalization. [Verification appendix](arbor-ehrhart-real-roots.pdf)

## References

- Frédéric Chapoton, *On posets and polytopes attached to arbors*, §1 and Conjecture 2.2. [Journal](https://doi.org/10.7146/math.scand.a-159563)
- Christos A. Athanasiadis, *Lattice Point Enumeration of Polytopes Associated to Integer Compositions*, equation (1), Conjecture 1.4 and §4. [Journal](https://doi.org/10.1007/s00026-026-00812-2)
- Richard P. Stanley and Jim Pitman, *A Polytope Related to Empirical Distributions, Plane Trees, Parking Functions, and the Associahedron*, equations (6) and (33), Theorems 12 and 13. [Journal](https://doi.org/10.1007/s00454-002-2776-6)
- Yuran Xiu, *An Arbor Polytope with Nonreal Ehrhart Roots*, Theorem 1.1, Lemmas 2.1–2.2 and §3. [Preprint](https://hexagonmath.org/pdf/2610.00235v2)
- Tomás Correia, *Ehrhart roots of composition polytopes*, first edition, Theorems 1–3 (7 December 2026). [Zenodo](https://doi.org/10.5281/zenodo.24949357)

## Credits and license

Chapoton and Athanasiadis formulated the root problems. Codex (GPT-6) assisted with the literature searches, proofs, Python replays and exposition. Gemini 4 Neon performed the independent machine review. Text and PDF are licensed CC BY 4.0 and code Apache-2.0. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0)
