# A counterexample to avoiding two Turing cones with different auxiliary oracles

There are binary oracles $a,b_0,b_1,c_0,c_1$ and a nonempty class $X$ that is effectively closed relative to $a$ such that $c_i\nleq_T b_i\oplus a$ for both $i$, but every $y\in X$ satisfies $c_i\le_T b_i\oplus y$ for at least one $i$. The verification applies to the exact linked Lean statement. Scope: Full. Importance tier: C. Precedence: First known.

The Lean proof for the 2024 MathOverflow problem 482264 establishes the specific claim “Two cone-avoidance requirements can conflict”.

Corrected 2026-12-04. The example uses different auxiliary oracles for the two cones, as specified by the conclusion being refuted.

[Source problem](https://mathoverflow.net/questions/482264) · [Archived proof and verification files](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030014/results/mo-482264)
