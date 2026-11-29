# Independent formal review of OEIS A181198

## Exact claim

For every positive natural width $n$, the integer recurrence posted by Christoph Koutschan holds for the count of bijections from the $4\times n$ cells to $1,\ldots,4n$ that increase right, down, down-right and down-left. For every natural width $n\ge2$, that same count equals Conjecture 18’s rational Pochhammer expression with summation index $2\le k<n$. The standalone theorem `OMA.solution` has both clauses with the catalogue coefficients, casts, products and bounds. The catalogue proof targets `OMA.S_oeis_a181198.main`. [OEIS](https://oeis.org/A181198) · [Kauers and Koutschan, §6.4 and Conjecture 18](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf) · [Catalogue statement](https://github.com/lefttosolve2/open-math-agents/blob/5e1a65e1a62661c03269f7793e9c95e727930e45/statements/oeis-a181198.lean)

## Closest prior work

Vera López and coauthors proved the shifted-tableau counting sum in 2017. Their fixed-width theorem varies height. Koutschan’s two formulas date to 26 February 2023. The lab’s v1.65.0 proves existence of a recurrence in the width. The exact recurrence and sum were proved with rational polynomial certificates in v1.68.0. The Lean work formalizes that prior proof from the original finite count, including its shifted-hook enumerations. [2017 enumeration](https://doi.org/10.1016/j.laa.2017.05.027) · [Recurrence existence](https://www.tomdco.com/proofs/v1.65.0/a181198-d-finite) · [Written proof](https://github.com/Toolbloxindex/solved-problems/tree/e130814b40c485b8a1f9c8eeafbec7f166786228/results/a181198-order-two)

## Weakest step

The main telescope compares three shifted widths on the inclusive common ranks $4\le s\le 2m$. At the last rank the shifted binomial $\binom{2m+2}{s+3}$ vanishes, so an argument dividing by it would leave a gap. Lean’s `bin_width_0`, `bin_width_1` and `bin_width_2` clear their width denominators while keeping each numerator. The kernel checks the denominator-cleared polynomials by coefficient equality, then checks `combined_step` on the full common interval. At $m=2$ this interval has exactly one rank, and the independent grid counts yield the nonzero scaled forcing $51650058240/7$. The shifted-width induction starts at $m=2$, and `recurrence_all` separately checks $n=1,2,3$. The rational recurrence transfers to the integer formula by injectivity of the cast to $\mathbb Q$.

## Independent check

A separate Codex session compared the source definition block and both theorem bodies byte for byte. It rechecked both projections and the axiom closure against the existing clean Lake objects, after matching their source files and all nine dependency commits. A second count recursively removes a maximal cell of the literal four-direction order. It checks the recurrence at widths one through eight and the closed form at widths two through ten. Forward enumeration also checks the four cut fibers at width four and the seven cut fibers at width five. The width-one closed expression gives zero where the count is one. Removing the down-left condition gives fourteen fillings at width two, where the source gives one.

## Verdict

The standalone Lean 4.33.1 proof and the exact single-file catalogue proof both cover the two source formulas in full. The latter imports the merged statement directly. Its complete warning-strict replay passed in 9 minutes and returned only `propext`, `Classical.choice` and `Quot.sound`. This verdict covers those pinned bytes and their mathematical scope. The Lean 4.37 edition has a separate review below.

## Review of the publisher edition

The release theorem keeps the two source bounds and the same definition of a filling. Its elementary rising and falling products agree with the evaluated Pochhammer polynomials by induction on the number of factors. The catalogue proof included in this edition is the independently checked single file described above.

The publisher edition supplies a second proof of the three moment identities using finite convolution and Pascal’s rule. The earlier proof derived them with polynomial differentiation. At the largest common rank $s=2m$, the two binomial factors can both be nonzero only at index $m$. Thus the unshifted moment is $1/(2m+1)$ and the next rank has weight zero. Replacing the coefficient $s+1$ by $s$ changes the left side from $1$ to $2m/(2m+1)$ for every natural $m$. A separate Lean calculation checks this failure for every width, including zero.

The ten release modules compiled from empty output on Lean 4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The publisher’s isolated account compiled those same ten sources in 600.13 seconds and checked that `OMA.solution` is a theorem. The expanded statement and axiom list agree with the local build. Both width clauses hold under exactly `propext`, `Classical.choice` and `Quot.sound`.
