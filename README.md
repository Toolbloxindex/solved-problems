# One-edge closures with consecutive breaks in log-concavity

## Lean statement

Three explicit trees admit a one-edge closure whose independent-set counts are unimodal and fail log-concavity at the specified indices. The 312-vertex example has breaks at indices 162 and 163. The 315-vertex example has breaks at indices 161, 162 and 163.

The table lists the break indices certified by `UnicyclicClosure.problem_6_6`. The theorem uses weak unimodality. It makes no claim about unique peaks, the absence of other breaks, or minimum graph size.

## Argument

| Source tree | Vertices | Certified break indices |
|---|---:|---|
| Bautista-Ramos, TG(2,5) | 70 | 34, 36 |
| Bautista-Ramos, Guillén-Galván and Gómez-Salgado, Corollary 4.13, m=16 | 312 | 162, 163 |
| Same authors, Corollary 4.14, m=13 | 315 | 161, 162, 163 |

## Graph and counting proof

Use a root with one exceptional neighbor carrying ℓ pendant two-edge arms. Attach m other neighbors to the root. Each of those neighbors has k children, and each child carries n pendant two-edge arms. Take (ℓ,n,k,m) respectively equal to (0,5,3,2), (3,4,2,16), and (7,5,2,13). In a single ordinary child’s set of arms, join the middle vertices of two distinct arms. This adds one previously absent edge between vertices with a common parent. Deleting it gives exactly the source tree, so the only cycle is the new triangle. [Original TG construction, Definition 1](https://arxiv.org/html/2511.00334v1#S2) · [Pattern construction, Definition 2.1 and Corollaries 4.13–4.14](https://arxiv.org/html/2603.14204v1#S4.SS4)

Write E=1+2x, F=Eⁿ and S=F+x(1+x)ⁿ. The latter is the polynomial of one child and its n arms, obtained by conditioning on the child. The edge insertion deletes exactly the independent sets selecting both marked middle vertices. Its local correction is D=x²Eⁿ⁻², since the other n−2 arms are free and both leaf tips of the marked arms are forbidden. This correction applies both when the child is available and when it is excluded.

For an ordinary neighbor of the root, its excluded and included contributions are H=Sᵏ and J=xFᵏ. In the marked branch they become H′=(S−D)Sᵏ⁻¹ and J′=x(F−D)Fᵏ⁻¹. For the exceptional branch let B=E^ℓ and A=B+x(1+x)^ℓ. Splitting on the central root now gives the full polynomial

$$I(x)=A(H+J)^{m-1}(H'+J')+xB H^{m-1}H'.$$

For the 315-vertex example the last five coefficients, in increasing degree, are 1021011657404661, 387842446878, 149265080, 136705 and 129. The three positive differences between the neighboring product and middle square are respectively 1979623123125064590996, 30739937593050590 and 566938295.

## Prior work and attribution

The tree constructions are due to Bautista-Ramos and to Bautista-Ramos, Guillén-Galván and Gómez-Salgado. Levit and Kadrawi’s Theorem 5.1 already treats single-break closures for other parameters. Here the additional edge preserves multiple breaks. The search found no earlier matching resolution; priority remains undetermined. [Problem 6.6](https://arxiv.org/html/2603.17114v1#S6)

AI assistance was used in developing and checking this proof.

## Reproduce

Run `lake build` with the committed Lean toolchain and Lake manifest to build
Challenge and Solution. Comparator compares `UnicyclicClosure.problem_6_6`
using `comparator-unicyclic-independence-breaks.json`.

The published paper reports a separate exact computation and provides its
archive and verification details at [Zenodo](https://doi.org/10.5281/zenodo.24845063).
The Lean package here establishes the scoped result independently of that replay.
