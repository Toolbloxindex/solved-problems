# Self-extensions can appear on restriction to finite index

A finitely generated module over a left-Noetherian group ring can have all positive-degree self-extensions vanish while a positive-degree self-extension survives after restriction to a finite-index subgroup.

[Problem source (H. Ali on MathOverflow)](https://mathoverflow.net/questions/416063) · [LeftToSolve](https://lefttosolve.com/p/mo-416063) · [Earlier LeftToSolve development](https://github.com/lefttosolve2/open-math-agents/pull/188820)

H. Ali's MathOverflow thread supplied the open question; the negative answer and counterexample originated in the LeftToSolve development (`open-math-agents` PR #188820) and are adapted directly here.

`Challenge.lean` states the archived proposition and `Solution.lean` contains the complete proof. The result uses the audited claim or its negation, according to the polarity of the archived proof. The statement and solution share the same proposition, here named `claim`, and preserve the original definitions. The original source files are credited to Toolbloxindex. The adapted Lean files carry the existing Apache 2.0 notices alongside the repository's MIT licence.

The original Lean pair passed the official LeftToSolve checker on 2026-12-02 UTC. The checker used Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and checker revision `648b94a378f3e879941558e162cbf0c954ea906d`. Original statement SHA-256 `e2f633287166d30bf21aadbdca78327eaec467772dfdd54b6a188211d7294ec6`. Original proof SHA-256 `a414074464a81e1582ecd7ac706e46409c9c6a4f6a9eec434a3d441062bf9448`.

The branch uses Lean 4.37.0-rc1 and its pinned Mathlib dependency for the Palomar mechanical check. The original Lean files retain their original release bytes.

Run `lake build` to compile the modules.
