# Infinite deletion with recurring fixed-gap triples

Every exact-summand asymptotic basis of order h with unboundedly many three-term progression centers of one fixed positive gap admits an infinite deletion leaving an exact-summand basis of order h+1. A second theorem proves the balanced replacement step under explicit surviving-neighbor and anchor hypotheses.

LeftToSolve credits @marcusbuffett’s reduction and marks the at-most-order case k ≤ 1 proved. Its general k ≥ 2 step remains open. The fixed-gap hypothesis here restricts the class of bases at every order. [LeftToSolve](https://lefttosolve.com/p/Erdos881.erdos_881)

# Balanced shifts for dense additive bases

## In brief

An asymptotic additive basis of order \(h\) represents every sufficiently large integer using \(h\) elements, with repetition allowed. Erdős asked whether a basis that loses this property after every infinite deletion admits an infinite deletion that keeps order \(h+1\). The catalogue uses at most \(h\) terms. The result here applies under both conventions. [Erdős Problem 881](https://www.erdosproblems.com/881) · [Catalogue definition](https://www.erdosproblems.com/definitions)

Suppose many elements sit in the middle of three-term progressions with the same gap. Delete some of the middle terms so that their neighbors survive. In a representation, replace two deleted occurrences by a lower and an upper neighbor so that their shifts cancel. Two fixed surviving terms let one extra summand handle the parity of the number of replacements. Roth's theorem supplies enough triples of one gap whenever the basis has positive upper Banach density. The unrestricted question for orders at least three remains open in the sources checked. [Roth](https://doi.org/10.1112/jlms/s1-28.1.104) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/881.lean)

## What this settles

For every \(h\ge1\), the conclusion of Erdős Problem 881 holds in both summand conventions for bases with unboundedly many three-term progression centers of one fixed positive gap, and a positive upper Banach or upper asymptotic density basis admits a deletion of positive density of the corresponding kind, with the unrestricted higher-order question still open.

## Why it matters

Focused contribution

Recurring triples allow infinite deletion at every order and give positive-density deletions below the classical lower-density threshold for preserving the original order.

## Prior work and verification

Nathanson and Sárközy proved positive-density deletion preserving order \(h\) when the lower asymptotic density exceeds \(1/h\). Lee proved the infinite-deletion conclusion for arbitrary exact order-two asymptotic bases. Here a fixed gap with infinitely many triples works at any order, with a density conclusion when the original basis is dense. [Nathanson–Sárközy](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1989-67.pdf) · [Lee's proof](https://github.com/BruceLoveLee000/erdos-lean-proofs/blob/80247e42e2e54148667da9bd5cfe6ff62e633569/ErdosProofs/Erdos881/PROOF.md)

[PROOF.md](PROOF.md) gives the construction and the written density argument. The declarations `ProgressionDeletion.deletion_of_centers` and `ProgressionDeletion.basis_after_balanced_deletion` replay in Lean 4.37.0-rc1 with standard axioms. An independent Codex research session checked the written density step and set conventions and replayed the Lean source. [REVIEW.md](REVIEW.md) · [Lean source](Solution.lean)

## Comparator scope

Comparator checks the two named theorem statements. The Challenge spells out unboundedness, exact representation, and the basis condition with concrete definitions.
