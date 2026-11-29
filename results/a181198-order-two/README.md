# Counting four-row rectangles

## In brief

Place the integers from $1$ to $4n$ in a four-row rectangle so that they increase to the right, down, and along both downward diagonals. At width three there are eight fillings. Cutting each filling when its second row finishes produces two smaller diagrams whose fillings can be counted. The proof combines those counts into a sum and shows how its boundary terms determine the next count. Lean verifies both the recurrence and the closed formula for every width where each was conjectured.

## What this settles

For the four-row rectangles counted by OEIS A181198, Koutschan’s order-two recurrence holds at every width $n\ge1$ and the Pochhammer formula of Conjecture 18 holds at every width $n\ge2$, covering both conjectures in full.

## Why it matters

Focused contribution

The formal proof checks every step from the definition of a filling to the two formulas proved in the earlier written edition.

## Statement and prior work

The recurrence uses three successive counts. Its leading coefficient never vanishes at a positive starting width, so the counts at widths one and two determine every later count. The lower bound for the closed formula matters. At width one the unique filling has count one, while substituting one into the expression gives zero. The finite sum is empty at width two.

Hardin recorded the sequence in 2010. Vera López and coauthors proved the shifted-tableau counting sum in 2017. Koutschan added the recurrence and finite sum to OEIS in February 2023, and Kauers and Koutschan stated the closed form as Conjecture 18. Edition v1.65.0 established existence of a polynomial recurrence. The computer-assisted proof in v1.68.0 established the specific recurrence and formula. This edition formalizes that same theorem. [OEIS A181198](https://oeis.org/A181198/internal) · [2017 enumeration](https://doi.org/10.1016/j.laa.2017.05.027) · [2023 paper, §6.4](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf) · [Earlier written proof](https://github.com/Toolbloxindex/solved-problems/tree/e130814b40c485b8a1f9c8eeafbec7f166786228/results/a181198-order-two)

## Reproduction

Use Lean 4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Set `LEAN_PATH` to include the current directory and the pinned Mathlib build and package directories. Compile each module named in `LeanVerification.json`, in order, with `lean -j1 -DwarningAsError=true -o Module.olean Module.lean`, substituting the module name. Import `Solution` and run `#check OMA.solution` and `#print axioms OMA.solution`. The first conjunct is the integer recurrence and the second is the rational finite sum. Their common count enumerates bijective fillings satisfying all four inequalities. The rational rising product and generalized binomial use finite products.

The accompanying written proof's exact coefficient checks can be repeated with `python3 -I -S verify.py` next to `certificate.json`. The independent catalogue payload in `LeftToSolveProof.txt` imports the merged Lean statement directly under Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Sudharsan Rajendiran contributed the catalogue statement. GPT-6.2 Astra developed the formalization and a separate GPT-6.2 Sol session reviewed the source and checked the catalogue payload. [Catalogue statement and attribution](https://github.com/lefttosolve2/open-math-agents/blob/5e1a65e1a62661c03269f7793e9c95e727930e45/statements/oeis-a181198.lean)

The release proof also derives the three binomial moment identities directly. Pascal’s rule expresses the next binomial row as the current row plus its shift. Convolving these rows proves Vandermonde’s identity. Carrying the rational weight through this calculation gives the moment equations, with the last summand checked separately.
