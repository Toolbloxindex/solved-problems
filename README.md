# A Monge–Ampère comparison with extended-real boundary data can fail

For convex functions u and v on a bounded open convex domain, the boundary lower envelope of u can be at most that of v and the Monge–Ampère mass of v can be at most that of u on every measurable subset of the domain, yet u can exceed v at an interior point. The counterexample uses a convex barrier that diverges at the boundary and its translate by a constant.

[Original mathematical source](https://mathoverflow.net/questions/500073) · [LeftToSolve](https://lefttosolve.com/p/mo-500073) · [Earlier LeftToSolve development](https://github.com/lefttosolve2/open-math-agents/pull/174354)

`Challenge.lean` states the archived proposition and `Solution.lean` contains the complete proof. The result uses the audited claim or its negation, according to the polarity of the archived proof. The statement and solution share the same proposition, here named `claim`, and preserve the original definitions. The original source files are credited to Toolbloxindex. The adapted Lean files carry the existing Apache 2.0 notices alongside the repository's MIT licence.

The original Lean pair passed the official LeftToSolve checker on 2026-12-01 UTC. The checker used Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and checker revision `d7fbdf5d99af2f5ed8205fea0f02f212de90edaf`. Original statement SHA-256 `9172a92036744bf38b6052dca800fa3c7ed67d2a914a388c21e5e321cc723201`. Original proof SHA-256 `0d4764badf5312cf5314425d5a745aed8a69416e5a8759b6bf88b1a8cb4679dd`.

The branch uses Lean 4.37.0-rc1 and its pinned Mathlib dependency for the Palomar mechanical check. The original Lean files retain their original release bytes.

Run `lake build` to compile the modules.
