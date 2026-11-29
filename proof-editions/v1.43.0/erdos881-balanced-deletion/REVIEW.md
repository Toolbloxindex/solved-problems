# Independent review of the fixed-gap and upper-density deletion result

Reviewer operational role is the independent Codex research session. The work reviewed is the prior session's balanced-shifts argument and its exact Lean source. The density refinements developed during this review are separate research evidence.

## Exact claim

For any $`h\ge1`$, a subset $`A`$ of the nonnegative integers that is an asymptotic basis of exact order $`h`$ and has arbitrarily large centers $`x`$ with $`x-d,x,x+d\in A`$ for one $`d>0`$ admits an infinite deletion $`B\subseteq A`$ retaining exact order $`h+1`$. If $`A`$ has positive upper Banach density, the same conclusion holds with $`B`$ of positive upper Banach density. The corresponding upper asymptotic density statement also holds. Exact representations allow repetitions. The at-most convention follows by adjoining zero before applying the theorem, keeping it outside the deletion, and discarding zero summands. The argument uses the order-$`h`$ coverage premise, so it also applies to the source's bases that lose order $`h`$ after every infinite deletion. These source conventions were checked against the live catalogue and the pinned formal definitions. [Problem 881](https://www.erdosproblems.com/881) · [Catalogue definitions](https://www.erdosproblems.com/definitions) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/881.lean)

## Closest prior work

Nathanson–Sárközy retain order $`h`$ after a positive-density deletion under the stronger lower asymptotic density condition $`d_L(A)>1/h`$. Lee obtains an infinite deletion retaining order three for all order-two exact bases. Benson proves a sparse deletion theorem under a divergence hypothesis on disjoint representations with a fixed finite anchor. His proposed cross-order divergence remains a conjecture. Chen–Yang's construction of ordinary minimal bases of all orders $`h\ge3`$ at densities in $`(0,1/h)`$ supplies instances of the dense exact case. The fixed-gap density argument uses Roth; the dated search did not identify the same deletion criterion in the inspected public reports and branches. [Nathanson–Sárközy](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1989-67.pdf) · [Lee](https://github.com/google-deepmind/formal-conjectures/pull/7858) · [Benson](https://github.com/Svyable/desk/blob/a6aae43423d57ac0137abfe6b76459226d889b19/papers/anchored-representation-matchings.md) · [Chen–Yang](https://arxiv.org/abs/2609.08706) · [Roth](https://doi.org/10.1112/jlms/s1-28.1.104)

## Weakest step

A common gap must persist across arbitrarily long intervals. A progression with an interval-dependent gap gives no such result. Fix a Roth block length $`L`$ before choosing the sequence of intervals. The distance bound leaves only finitely many gap and color pairs. If $`H`$ full blocks contain a progression, $`|A\cap I|\le HL+\eta|I|/4+L`$, so $`H\ge\eta |I|/(2L)`$ for the stated lengths. The chosen centers in distinct blocks are distinct. One gap and color pair must give the required fraction for unboundedly many interval lengths, and the cutoff for its anchors costs a uniform finite count. This establishes the written bound, including when the origin of each interval is fixed.

## Independent check

I also counted the complement of all centers with gap at most $`\lfloor(L-1)/2\rfloor`$. Its intersection with each length-$`L`$ block is progression-free, since the middle term of any triple in the block would be a center with an allowed gap. The resulting bound independently gives positive density for a fixed gap and color. On the repair side, a pair of deleted summands $`x,y`$ contributes exactly $`(x-d)+(y+d)`$, and a single unpaired $`x`$ with anchor $`a+d`$ contributes exactly $`(x+d)+a`$. This confirms the construction as an inclusion of fixed-length sumsets even with repeated values. Every lower neighbor has $`x\ge d`$, and the floor quotient changes by one when passing from a center to either neighbor.

I checked the concrete example $`A=h\mathbb N_0\cup\{1\}`$ directly by residues. Its survivors retain every even multiple of $`h`$ together with $`h,1`$. Two such multiples, one of which can be $`0`$ or $`h`$, suffice for any multiple of $`h`$, giving exact coverage at order $`h+1`$. At order $`h`$, $`hq+h-1`$ requires the summand $`hq`$. Independent finite reachable-sum checks confirmed these formulas for several orders. The finite checks supplement the all-order proof.

The clean pinned Linux replay checked `ProgressionDeletion.deletion_of_centers` and `ProgressionDeletion.basis_after_balanced_deletion` as theorems using only `propext`, `Classical.choice`, and `Quot.sound`. The list length encodes exact order, the threshold encodes cofinite coverage, and unbounded natural-number sets encode infinitude. The written density argument supplies the passage from upper Banach or upper asymptotic density to the choice of the fixed gap and color.

## Verdict

Pass for the fixed-positive-gap theorem and both written upper-density consequences at every positive order. The scope is a focused contribution to Erdős Problem 881. The conclusions use a sufficient condition on the original basis, and the unrestricted higher-order question remains open in the sources checked.
