# The greedy queens differences and the ternary tribonacci word

For any pair satisfying the greedy queens rules, its nth shifted difference agrees with the specified partial sum of the indicator of the ternary tribonacci word. This formalizes a result proved by Dekking, Shallit and Sloane.

[Original mathematical source](https://oeis.org/A276797) · [LeftToSolve](https://lefttosolve.com/p/oeis-a276797) · [Audited archive edition](https://github.com/Toolbloxindex/solved-problems/tree/e955d48a536d65e0906b2941e737501d71065b4a/proofs/oeis-a276797)

`Challenge.lean` states the archived proposition and `Solution.lean` contains the complete proof. The result uses the audited claim or its negation, according to the polarity of the archived proof. The statement and solution share the same proposition, here named `claim`, and preserve the original definitions. The original source files are credited to Toolbloxindex. The adapted Lean files carry the existing Apache 2.0 notices alongside the repository's MIT licence.

The original Lean pair passed the official LeftToSolve checker on 2026-11-30 UTC. The checker used Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and checker revision `f8e8e44c1bc2c86bae29b53aa0019d210ffb6017`. Original statement SHA-256 `347ed0481b062b08a608c72f4c5219f1778e2598d7c22aab3dd471eeb596783c`. Original proof SHA-256 `d14739ffb0d74e14d9aeb9518808c5ee981d761a502bc0aea28813db8ebc0bba`.

The branch uses Lean 4.37.0-rc1 and its pinned Mathlib dependency for the Palomar mechanical check. The original Lean files retain their original release bytes.

Run `lake build` to compile the modules.
