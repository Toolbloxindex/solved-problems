# A nonuniform size bound for existential Diophantine encodings

## In brief

If the only requirement is that some equation have an integer solution exactly when a program accepts an integer, two fixed equations suffice. Classical case analysis selects the equation. Constructing it effectively from the program is a different question addressed by prior work.

## What this settles

For the literal existential formulation, each program has an equisatisfiable Diophantine equation of bounded constant size under the encoding defined in Lean.

## Why it matters

Focused contribution

The proof isolates the role of an effective translation in the intended question about equation size.

## Prior work and attribution

[MathOverflow 405671](https://mathoverflow.net/questions/405671) asks for a size bound. Emil Jeřábek described an effective linear-size universal-predicate approach in the comments. The Lean theorem formalizes the purely existential reading under its explicit sparse encoding.

The Toolbloxindex factory prepared this Lean development with GPT-6.2 Sol assistance. The release uses a named proposition for the statement and adapts the archive files for the pinned publication replay.

## Proof and replay

The [proof and reproduction instructions](PROOF.md) accompany the [formal statement](Claim.lean) and [full Lean proof](Proof.lean). The final declaration is `OMA.solution`.
