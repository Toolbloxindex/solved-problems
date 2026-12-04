# A compact nondiscrete projective realization space of a polytope

A convex polytope has a compact nondiscrete space of realizations of its face lattice modulo projective equivalence. The Lean witness has 136 vertices and uses the quotient topology on enumerated realizations.

The result supplies an example in a question about the topology of realization spaces, a subject of [Richter-Gebert and Ziegler's universality theorem](https://arxiv.org/abs/math/9510217). The proof constructs a compact family of projective representatives by a Gale transform. It shows that the resulting quotient has infinitely many points by bounding the number of family parameters that can give the same projective class. A compact infinite space with the discrete topology would contradict compactness.

[Original problem](https://mathoverflow.net/questions/482644) · [Audited source and proof](https://github.com/Toolbloxindex/solved-problems/tree/2e6ce06e571599fd3aeda7c284845721ad52cc20/results/mo-482644)

The comparator checks `OMA.solution` against the exact audited proposition. The pinned release records the checker and SHA-256 digests of the original files. The adapted project carries the upstream copyright and licence notices in `UPSTREAM-NOTICE.txt` and `UPSTREAM-LICENSE.txt`. The port is AI-assisted.

Build with `lake build`.
