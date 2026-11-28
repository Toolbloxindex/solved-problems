# Independent AI review

Mathematical review of the exact proof and certificate. The publication-date literature update is in the [README](README.md).

## Exact claim

The precise result concerns a finite abelian group and ten distinct nonzero elements of nonzero total. It gives eleven distinct sums including the empty sum. The source's Corollary 5.2 provides an orthogonal directed path for nine labels with nonzero total. Its successive edge differences use all labels exactly once, and translating the start to zero gives distinct prefixes. To use the corollary, delete any label other than the sum of the ten. This deletion exists and leaves nine labels with nonzero total. For ten labels of total zero, deleting any label leaves nonzero total, and appending the deleted label to a nine-element sequencing closes a simple cycle by the same prior corollary. The new certificate covers nonzero total. [Published source and Corollary 5.2](https://www.dlib.si/stream/URN%3ANBN%3ASI%3ADOC-QQM4AJ1E/1ad94a36-8f35-459a-b047-f6e049bb64c6/PDF)

## Closest prior work

Costa, Della Fiore, Fontana and Vena's 21 March v1 states a stronger bound through 20 in Theorem 1.4. Zexin Lin's 27 November preprint gives specific completeness and soundness failures in their public checker in §7, including omitted intervals and rational rather than integer relations. Those failures leave the March theorem's truth separate. The nondefault Davis `research` head `07198cce` keeps the Alspach note unchanged from `ac77337e` and records partial reductions. The checked certificate covers the narrow source claim independently of the March computation. Published priority remains open. [March v1](https://arxiv.org/html/2603.20961v1) · [November audit](https://aixiv.online/pdf/2611.03107) · [Davis branch](https://github.com/1337isnot1337/solved-conjectures/tree/07198cce1d842c28ee9cead866e0a41f544d84b5/research/alspach-liversidge)


## Weakest step

The proof labels the fixed nine-element order by 0 through 8. The forbidden zero rows are every nonempty interval of that order, the singleton 9 and all ten labels; all 45 label differences are also forbidden. Let the zero rows of each child be its premises. For an order record and any repeated pair of prefixes, the associated nonempty interval row vanishes. Its row is outside the known nonzero rows and appears in the reconstructed interval list. The parent requires every child premise except possibly this row. Hence both the certificate rule and its structural induction hold even when the interval was already present in the premises. This uses interval lengths up to nine and all potential endpoint repetitions. The base leaves verify equality of rows over the integers, coordinate by coordinate. Torsion does not affect the implication that an integer combination of zero rows vanishes.

## Independent check

I checked the known-row deletion and prefix-XOR interval enumeration against literal interval sets on all permutations through size six. I extracted the verifier and proof from the committed manifest, regenerated all twelve flat certificate data files, matched their hashes, and replayed the exact verifier with `python3 -I` in a fresh directory. It printed `PASS` after 2,122,455 records, 1,683,873 integer identities, 438,582 orders and 14,089,045 interval branches, and checked the empty final premise set. It rejected a copy with one interval child removed from record 49. The fresh positive replay took 63.87 seconds and 65,364 KiB peak RSS.

The plain-language example also checks. For the stated order modulo 35, the sum of the initial eight labels plus 27 is 140, blocking insertion positions 0 through 8. The tail `(19,24,27)` sums to 70 and blocks position 9. After swapping 19 and 22 and appending 27, the prefixes are `[0,23,28,14,20,27,2,21,8,32,24]`.

## Verdict

The written proof and certificate pass independent review for the stated nonzero-total size-ten theorem. Its own exact checker validates the proof data, independently of the separate pinned Lean audit and its native-evaluation axiom. Published priority remains open.
