# Irreducible representations of the bilateral-shift commutant

The commutant consists of all bounded complex-linear operators on the two-sided bounded sequences that commute with the shift. Both representations are unital and norm-continuous. Algebraic irreducibility quantifies over every invariant linear subspace, and topological irreducibility quantifies over closed invariant subspaces.

This distinguishes two ways in which an operator algebra can act irreducibly on an infinite-dimensional Banach space. The proof constructs bounded sequences and uses operators acting on their shift orbits to obtain matrix-unit relations modulo a proper left ideal. The resulting quotient action supplies the irreducibility witnesses. The original question identifies the full commutant with the bidual of the convolution algebra with its first Arens product. The Lean statement works directly with the operator commutant.

[Original problem](https://mathoverflow.net/questions/275144) · [Audited source and proof](https://github.com/Toolbloxindex/solved-problems/tree/cd73ffac958329a750a75ea4e3c3adbceab15878/results/mo-275144)

The comparator checks `OMA.solution` against the exact audited proposition. The pinned release records the checker and SHA-256 digests of the original files. The adapted project carries the upstream copyright and licence notices in `UPSTREAM-NOTICE.txt` and `UPSTREAM-LICENSE.txt`. The port is AI-assisted.

Build with `lake build`.
