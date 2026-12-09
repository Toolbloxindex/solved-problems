# Eventual concavity of outer parallel volume roots for polytopal summands and globally subanalytic pairs

## Result

Let $n\ge1$, let $A\subset\mathbb R^n$ be nonempty and compact, and let $B\subset\mathbb R^n$ be a convex body. The $n$-th root of the Lebesgue volume of $A+tB$ is concave for all sufficiently large $t$ if $B$ is a polytope or if both $A$ and $B$ are globally subanalytic. When $B$ is a polytope, the volume is a polynomial in $t$ of degree $n$ for all sufficiently large $t$.

## Source and scope

Matthieu Fradelizi and Arnaud Marsiglietti asked for eventual concavity for every compact source and every convex body summand. The general case remains open in the literature surveyed, including the three-dimensional Euclidean ball with an arbitrary compact source. [Conjecture 3.5, preprint p. 11](https://arxiv.org/pdf/1302.6093v1#page=11).

## Proof

Write $C=\operatorname{conv}(A)$ and use reciprocal scale $s=1/t$. Set $f(s)=|B+sA|^{1/n}$ and $g(s)=|B+sC|^{1/n}$, where vertical bars denote Lebesgue volume. The Brunn–Minkowski inequality makes $g$ concave, and the mixed-volume polynomial makes it differentiable at zero. An estimate of order $s^2$ for the volume difference implies $f(0)=g(0)$ and equality of their right derivatives. Since $f\le g$, the common tangent is an upper bound for $f$. If $f''$ were strictly positive on a whole interval adjoining zero, the slopes of its chords from zero would increase strictly above the tangent slope. Thus a fixed curvature sign near zero must be nonpositive. Differentiating $t f(1/t)$ gives second derivative $t^{-3}f''(1/t)$, so concavity transfers back to large radii. [Schneider, §5.1](https://doi.org/10.1017/CBO9781139003858).

### Polytopal summands

Write the polytope as an intersection of its facet half-spaces. In an intersection of finitely many translates by $sa$, each defining offset is affine in $s$, and its slope has a bound depending only on the source's maximum distance from a fixed origin. Candidate vertices come from independent lists of facet normals. Each candidate slack is affine in $s$, with bounded slope. The finitely many possible nonzero slacks at zero stay away from zero on a common positive interval. A slack that vanishes at zero has constant sign on this interval. The incidence lists therefore stabilize, and a triangulation indexed by chains of faces gives polynomial intersection volumes. Inclusion–exclusion gives a polynomial for each finite union, on the same interval for all finite subsets of the source. Compactness supplies finite nets. A dilation sandwich gives volume convergence on the common interval, and interpolation at $n+1$ points gives a limiting polynomial. Its constant term is $|B|$, so scaling back gives degree $n$ in $t$.

The hull defect lies within bounded intersections of two facet slabs of width proportional to $s$. Opposite slabs are disjoint for small positive $s$ and independent pairs have volume of order $s^2$. The polynomial volume has positive constant term. Its root is analytic near zero, so its second derivative is identically zero near zero or has a fixed sign there. The tangent comparison now applies. The paper gives the uniform slack bound, triangulation, and finite-net sandwich in full.

### Globally subanalytic pairs

For general convex bodies, Kampf's theorem supplies the same hull-defect estimate. For globally subanalytic sets, the family of bodies $B+sA$ is globally subanalytic, and its fiber volume is constructible by Cluckers and Miller's integration theorem. It follows that $f$ is definable in an o-minimal structure. It is twice differentiable with continuous derivatives near zero on the positive side, after shortening the interval, and the set where $f''>0$ has finitely many components. That set either fills or misses a sufficiently short positive interval adjoining zero. The tangent comparison again applies. [Kampf, Theorem 1.1(i)](https://journalofconvexanalysis.com/articles/jca21050/jca21050.pdf#page=3), [Cluckers and Miller, Theorem 1.3](https://arxiv.org/pdf/0911.4373v1#page=3), [van den Dries and Miller, §2.5(6) and Theorem 4.1](https://people.math.osu.edu/miller.1987/newg.pdf).

## Verification

The article contains complete written proofs and received independent AI review. Exact finite checks can be repeated from the companion archive. Human specialist review and Lean formalization are pending. [Replay instructions](REPLAY.md).

## Credits and license

The conjecture is due to Matthieu Fradelizi and Arnaud Marsiglietti. OpenAI Codex developed the proofs, code and draft, Gemini 4 Neon independently reviewed the proofs and replayed the finite checks, and OpenAI Codex prepared this edition.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
