# Stirling coefficients of the A196837 numerator polynomials

For each positive n and each m below n, the degree-m coefficient of the specified numerator polynomial is n minus m times the signed Stirling number of the first kind at the stated indices.

[Original mathematical source](https://oeis.org/A196837) · [LeftToSolve](https://lefttosolve.com/p/oeis-a196837) · [Audited archive edition](https://github.com/Toolbloxindex/solved-problems/tree/e955d48a536d65e0906b2941e737501d71065b4a/proofs/oeis-a196837)

`Challenge.lean` states the archived proposition and `Solution.lean` contains the complete proof. The result uses the audited claim or its negation, according to the polarity of the archived proof. The statement and solution share the same proposition, here named `claim`, and preserve the original definitions. The original source files are credited to Toolbloxindex. The adapted Lean files carry the existing Apache 2.0 notices alongside the repository's MIT licence.

The original Lean pair passed the official LeftToSolve checker on 2026-11-30 UTC. The checker used Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and checker revision `803ab608fcb82140c058e750d362d40a632e494a`. Original statement SHA-256 `292361d415d4c719dff2ba21c68bb1bbc6a3ce1c9fd2fa648742919f10837472`. Original proof SHA-256 `6acb93aa2935a63cb4dc41f88b351b80ba1bc41208667dbfd86fba86457f11a1`.

The branch uses Lean 4.37.0-rc1 and its pinned Mathlib dependency for the Palomar mechanical check. The original Lean files retain their original release bytes.

Run `lake build` to compile the modules.
