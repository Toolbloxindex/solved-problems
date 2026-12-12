# A Noetherianity counterexample for the degree-zero Witt enveloping algebra

The checked theorem `OMA.disproof` proves that the degree-zero subalgebra of the universal enveloping algebra of the complex Witt algebra of polynomial vector fields on the line cannot be simultaneously left and right Noetherian (`¬ (IsNoetherianRing degZero ∧ IsNoetherianRing (MulOpposite degZero))`).

The proof establishes this refutation by constructing an infinite strictly increasing chain of left ideals (showing left Noetherianity fails), while the checked statement itself asserts only the negation of simultaneous left and right Noetherianity. The conjecture was posed by Tuan Anh Pham and James Timmins in arXiv:2510.00756, and the refutation originates in the pinned LeftToSolve-checked development (commit `102b428c`), using the audited statement from LeftToSolve's `open-math-agents` repository (commit `b48a4b77de20a29b92d1afef6662292b07974e72`).

[Conjecture source (arXiv:2510.00756)](https://arxiv.org/abs/2510.00756) · [Refutation source and audited proof](https://github.com/Toolbloxindex/solved-problems/tree/102b428cd6a696ed8c75b33d243286aa39bae642/results/arxiv-2510-00756)

The comparator checks `OMA.disproof` against the exact audited proposition. The pinned release records the checker and SHA-256 digests of the original files. The adapted project carries the upstream copyright and licence notices in `UPSTREAM-NOTICE.txt` and `UPSTREAM-LICENSE.txt`. The port is AI-assisted.

Build with `lake build`.
