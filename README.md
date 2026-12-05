# Vertices of two evenly spaced fans

Two fans start at (−1, 0) and (1, 0). For each integer s from 1 through floor((n−1)/2), the left fan has a ray at angle π−2πs/n and the right fan has a ray at angle 2πs/n. Count both origins, the distinct crossings of a ray from each fan strictly above the axis, and their reflections below it. The parity formula holds for positive n, the recurrence starts at n = 6, and the ordinary generating series has zero constant term.

[Original mathematical source](https://oeis.org/A338042) · [LeftToSolve](https://lefttosolve.com/p/oeis-a338042) · [Audited archive edition](https://github.com/Toolbloxindex/solved-problems/tree/e955d48a536d65e0906b2941e737501d71065b4a/proofs/oeis-a338042)

`Challenge.lean` states the archived proposition and `Solution.lean` contains the complete proof. The result uses the audited claim or its negation, according to the polarity of the archived proof. The statement and solution share the same proposition, here named `claim`, and preserve the original definitions. The original source files are credited to Toolbloxindex. The adapted Lean files carry the existing Apache 2.0 notices alongside the repository's MIT licence.

The original Lean pair passed the official LeftToSolve checker on 2026-11-30 UTC. The checker used Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and checker revision `f8e8e44c1bc2c86bae29b53aa0019d210ffb6017`. Original statement SHA-256 `7ca200a84f7a7b61dfd3e1fc85745cf2c162498dcaf5491fe6e8a48c039da3b8`. Original proof SHA-256 `063c6d841ef66d8498957f75974f29221a0ffdbfd0aa345013dfdfd94c41169c`.

The branch uses Lean 4.37.0-rc1 and its pinned Mathlib dependency for the Palomar mechanical check. The original Lean files retain their original release bytes.

Run `lake build` to compile the modules.
