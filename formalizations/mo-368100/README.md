# Variety over 𝔽ₚ that does not embed into flat scheme over ℤ/p²ℤ: formal statement

[Source problem](https://mathoverflow.net/questions/368100) (2020)

Let $X\to\mathrm{Spec}\:\mathbb{F}_p$ be a smooth proper morphism. Is there a closed immersion $X\to Y$ where $Y$ is flat of finite type over $\mathbb{Z}/p^2\mathbb{Z}$?

## What the formal statement says

For each prime $p$, every smooth proper scheme $X$ over $\mathbb F_p$ admits a closed immersion into a scheme $Y$ that is flat and of finite type over $\mathbb Z/p^2\mathbb Z$. The immersion is taken in the category of schemes.

## Scope notes

The prime $p$ is a natural number. The base rings are the integers modulo p and ZMod (p ^ 2), lifted by ULift into the universe of the schemes. The structural morphisms have targets given by Spec of these rings. Smoothness, properness, flatness, and closed immersion use Smooth, proper, Flat, and closed immersion, respectively. Finite type means locally of finite type and quasi compact. The closed immersion is a morphism of schemes.

The following material from the source is outside the formal statement. The projective case, the comment on the dimension of a possible counterexample, and the variants in the comments.

## Status

LeftToSolve PR · [Proof page](https://www.tomdco.com/research/v0.0.202612030009/mo-368100) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189330)

## Verification

Accepted by the official LeftToSolve checker at pin `f05663db8585040321742e8921492718afb6b614`. The [Lean statement](statement.lean) has SHA-256 `f919fd669fd546dc28c43e5795c13ebab070cf3548e236ab3b7ed0716ecec437`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-368100)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
