# Independent review of the central divisor-sum claims

## Exact claim

For every positive index of A377654, the component containing the diagonal has strictly smaller area than each other component. Its area is consequently a minimum, including when the diagram consists of a single component. The terms of A377654 are termwise the squares of A244579. The frozen proof treats the merged target’s literal area and width predicates, including their zero-based centre convention. [A377654](https://oeis.org/A377654/internal) · [A244579](https://oeis.org/A244579/internal) · [Merged statement](https://github.com/lefttosolve2/open-math-agents/pull/60698)

## Closest prior work

Hartmut Höft had already described the gap criterion for A244579 and the zero-width test beside the central component for A377654. The source checked the conjectures through square value 100 million and gave prime-power formulas. Höft’s divisor-block area theorem gives the value of each component as an average with its reciprocal block. This makes the strict-minimum conclusion a short consequence once the central singleton has been identified. The source and related results inspected in this review still distinguish the two A377654 conclusions as conjectures. [Source comments and examples](https://oeis.org/A377654/internal) · [Gap characterization](https://oeis.org/A244579/internal) · [Höft’s area theorem](https://oeis.org/A384149/a384149.pdf)

## Weakest step

The mirrored scan must count precisely the runs of the full divisor-interval diagram, even when the last sampled width vanishes. Write the input as an odd part times a power of two. For each odd divisor of the odd part, its start event is paired under reciprocal multiplication to an end event. In a pair the endpoints have opposite parity. They cannot both lie below the triangular cutoff R because their product is 2n and R² is smaller. They cannot both exceed R because the smallest possible product of two distinct such integers is (R+1)(R+2), which exceeds 2n. Exactly half the events lie on each side. Their increments in the second half are the negatives of the reversed first-half increments. Duplicating the seam width preserves positive runs, including when the seam is a zero gap. On a central run of ones the centre correction subtracts one from twice an integer. Equality with the root thus forces the root to be odd. In particular the omitted parity guard in the merged predicate is harmless.

## Independent check

For an odd root m, pair each divisor d of its square with m²/d. Divide the increasing divisors into blocks at adjacent ratios greater than two. The block containing m contributes its own sum as its area because reflection fixes that block. It has area m precisely when it consists of m alone. All other blocks contribute sums of terms (d+m²/d)/2, each strictly greater than m. The factorization of m gives a second check on the root condition. In both the set of ratios d/m for divisors of m² and the set of ratios of two divisors of m, each prime exponent ranges independently from minus its exponent in m to plus that exponent. Thus a divisor strictly between m/2 and m exists exactly when two divisors of m have ratio strictly between one and two. For odd m equality at ratio two is impossible. Every odd prime satisfies the gap condition, so the two identical membership sets have infinite increasing enumerations. [Divisor-block theorem](https://oeis.org/A384149/a384149.pdf)

A separate coordinating AI reviewer compared the frozen proof at each join and wrote a fresh integer checker. It compared the literal triangular scan with every ordered divisor-block area for all roots from 1 through 400, including even roots. At root 2 the central run has width one but area seven, so the area test excludes it. At root 15 the diagonal alone would pass a width test that fails on the whole component. At root 275 the adjacent areas 715 and 738 increase toward the centre, yet the centre has area 275. These cases distinguish the source hypotheses from three stronger or weaker assertions.

## Verdict

Passed for both positive-index conjectures as a written proof. The explicit strict inequality strengthens the minimum assertion when other components exist. The full catalogue Lean declaration still needs a replay.
