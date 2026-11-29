# Independent review of the digit deletion results

A separate Codex research session audited the exact source correspondence, derived the obstruction by a signed congruence and rebuilt both compared Lean declarations. This public note records its findings.

## Exact claim

For any base \(b\ge2\) and finite set \(I\) of positions, let the survivor set consist of binary-digit numbers with a zero at some position in \(I\). It is an asymptotic basis with \(b\) summands exactly when \(|I|\ge b\), for both the exact and at-most conventions. The successful construction represents every nonnegative target. The deleted set is infinite.

At every \(h\ge2\), the binary-digit set in base \(h+1\) is an asymptotic basis of order \(h\), loses that order after every infinite deletion, and admits an infinite deletion leaving an asymptotic basis of order \(h+1\). Repetitions are allowed. The pinned Formal Conjectures source uses exact order. Lists of the required length give the pointwise sumset, a tail of naturals gives the cofinite condition, and unboundedness gives infinitude. For the catalogue's at-most convention on positive integers, zero padding works for any deleted positive element in the original family, and original representations with zeros give positive representations by omitting those zeros. [Erdős Problem 881](https://www.erdosproblems.com/881) · [Catalogue definitions](https://www.erdosproblems.com/definitions) · [Pinned Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/881.lean)

## Closest prior work

Nathanson's 1974 ternary example, credited by Erdős and Nathanson, gives minimality at order two. Bell, Hare and Shallit give base-four order-three coverage in Example 6.4 and an algorithm for fixed automatic sets. Lee's November 2026 theorem gives the exact-sum conclusion at order two for arbitrary bases without a minimality hypothesis. The dated search found nearby partition and minimality results and a disputed counterexample claim from May 2026. Priority for the uniform finite-position threshold and the explicit higher-order deletion remains provisional. [Erdős–Nathanson](https://combinatorica.hu/~p_erdos/1978-41.pdf) · [Bell–Hare–Shallit](https://arxiv.org/pdf/1710.08353) · [Lee's order-two theorem](https://github.com/google-deepmind/formal-conjectures/pull/7858) · [Problem discussion](https://www.erdosproblems.com/forum/thread/881)

## Weakest step

The reviewer compared the maximal target prefix with the unreduced digit sums of the \(b\) rows. If a first coefficient differs from \(b-1\), its difference is divisible by \(b\) after reducing the prefix congruence at the next power. Its range is \([-(b-1),1]\), so a nonzero difference is impossible. This forces just one zero per column even for sparse tested sets. In base three the counterexample \(24=(220)_3=4+10+10\) shows that maximal digits only at the two tested positions \(\{1,2\}\) are insufficient. All three summands survive that test. For an empty test there are no survivors, and the empty sum represents only zero.

For minimality at original order \(h\), the reviewer checked the witness \(ha+b^j\) with \(b^j>a\), which requires \(h-1\) copies of \(a\) in every exact \(h\)-term representation. Since \(h\ge2\), deleting even one element destroys exact order \(h\). Every infinite deletion contains a positive element, so zero padding can also be used in the at-most obstruction.

## Independent check

The Lean proof strips one digit at a time and counts zero entries by exchanging two finite sums. An independent integer-set sumset control covered 120 cases in bases two through five, including empty and sparse tests, and checked the single-deletion witnesses in bases three through five. The base-four identity \(255=84+81+69+21\) gives one summand omitting each of four selected positions.

A clean build on Lean 4.37.0-rc1 at compiler commit `0b77e12952ad39077d80d8bd6b66d601f225c321` and a separate importing audit checked both solution declarations. Each depends on `propext`, `Classical.choice`, and `Quot.sound`. The local comparator accepted the two theorems in Lean and NanoDa with the five concrete challenge definitions fixed. A mutation of the digit definition failed statement comparison.

## Verdict

The independent review passed for the finite-position equivalence at every \(b\ge2\) and the Erdős 881 conclusion at every \(h\ge2\) for the binary-digit family. The relative-density calculation is written. The general question remains open in the inspected sources.
