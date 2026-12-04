# A plane sextic with smooth branches and nonabelian complement

The witness is an irreducible homogeneous plane sextic over the complex numbers. In each projective affine chart its germ at every point is a finite union of smooth analytic hypersurface germs. The complement has a basepoint at which the fundamental group is noncommutative.

For researchers studying the topology of plane-curve complements, this gives a concrete test case with smooth individual branches. The proof constructs a three-sheeted cover of the complement and exhibits loops whose monodromy actions do not commute. The work of [Oka and Pho on torus sextics](https://arxiv.org/abs/math/0010182) places nonabelian complement groups in the broader study of sextics of torus type. The Lean proof checks its own explicit curve, local branch condition and noncommuting loop actions.

[Original problem](https://mathoverflow.net/questions/431114) · [Audited source and proof](https://github.com/Toolbloxindex/solved-problems/tree/824f896bdcf58c68b745f8ea47a717da7e72c16e/results/mo-431114)

The comparator checks `OMA.solution` against the exact audited proposition. The pinned release records the checker and SHA-256 digests of the original files. The adapted project carries the upstream copyright and licence notices in `UPSTREAM-NOTICE.txt` and `UPSTREAM-LICENSE.txt`. The port is AI-assisted.

Build with `lake build`.
