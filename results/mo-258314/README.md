# The zero input in a p-adic lacunary transcendence question

## In brief

The source asks whether the sum of $a^{2^n}$ is transcendental for algebraic $a$ of $p$-adic norm less than one. The stated range includes $a=0$. At zero the sum is algebraic, and the question for nonzero arguments remains open in this edition.

## What this settles

The choice $p=2$ and $a=0$ refutes the universal claim as stated, and the nonzero case remains outside the proof.

## Why it matters

Focused contribution

The formal counterexample identifies the missing nonzero hypothesis in the stated transcendence question.

## Prior work and attribution

The hypotheses are those in [MathOverflow 258314](https://mathoverflow.net/questions/258314). The counterexample concerns the boundary case included in the stated hypotheses.

The Toolbloxindex factory prepared this Lean development with GPT-6.2 Sol assistance. The release uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The final declaration is `OMA.disproof`.
