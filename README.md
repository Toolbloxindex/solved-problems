# NP-completeness of k-switch matrix and k-crossing election recognition for every fixed k >= 4

This Lean 4 formalization proves the exact combinatorial many-one reductions settling Conjectures 5 and 9 of Andrei Constantinescu and Roger Wattenhofer (IJCAI 2022) for every fixed integer `k >= 4`, together with the Wang-Lau circular one-run reduction corresponding to Conjecture 12. For fixed `k >= 4` with `r = k / 2 >= 2`, linear `r`-one-run binary matrix recognition (NP-complete by Goldberg, Golumbic, Kaplan, and Shamir 1995) reduces with linear-plus-constant row, column, and candidate size bounds to both `k`-switch binary matrix recognition and `k`-crossing strict election recognition.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25018894](https://doi.org/10.5281/zenodo.25018894) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/constantinescu-wattenhofer-k-crossing-recognition/verify/lean4) · [MIT license](LICENSE)

## Statements

Binary matrices, switch and run counters, the zero-row padding `appendZeroRow`, the odd endpoint-guard augmentation `oddGuardMatrix`, strict preference profiles `Election`, the paired-candidate map `matrixToElection`, and the unified maps `unifiedSwitchMatrix` and `unifiedCrossingElection` are defined in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `constantinescu_wattenhofer_conjectures_5_and_9` | For every `k >= 4`, `k / 2 >= 2` and `unifiedSwitchMatrix k`, `unifiedCrossingElection k` give exact reductions from linear `(k / 2)`-one-run recognition to `k`-switch matrix and `k`-crossing election recognition with linear-plus-constant size bounds. |
| `k_crossing_even_bounds` | For `r >= 2`, appending an all-zero row reduces linear `r`-one-run recognition to circular `r`-one-run, `2r`-switch matrix, and `2r`-crossing election recognition. |
| `k_crossing_odd_bounds` | For `r >= 2`, `oddGuardMatrix r M` has exact dimensions `(max n (2r + 3) + 2) x (m + 2 * choose(2r + 3, r))` and reduces linear `r`-one-run recognition to `(2r + 1)`-switch matrix and `(2r + 1)`-crossing election recognition. |
| `endpoint_guard_lemma` | Lemma 4: guard columns on `{a} union S` (`a in {s, t}`, `S subset Q`, `|S| = r`, `|Q| = 2r + 3`) all have at most `2r + 1` switches under `π` iff `π` places `{s, t}` at the two endpoints. |
| `matrix_to_election_equivalence` | Constantinescu-Wattenhofer Lemma 10: `M` has a `k`-switch row ordering iff `matrixToElection M` is `k`-crossing. |

[KCrossing/Switches.lean](KCrossing/Switches.lean) proves the linear/circular switch-to-run identities and Wang-Lau zero-row reduction. [KCrossing/OddGuard.lean](KCrossing/OddGuard.lean) proves the Endpoint-Guard Lemma and odd reduction. [KCrossing/Election.lean](KCrossing/Election.lean) proves the bidirectional matrix-election equivalence, and [KCrossing/MainTheorem.lean](KCrossing/MainTheorem.lean) assembles the unified theorem and concrete separator certificates (`M_{5,10}` and `M_{4,6}`).

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-constantinescu-wattenhofer-k-crossing.json
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorem proofs open for Comparator verification. [Solution.lean](Solution.lean) imports [KCrossing](KCrossing.lean) and prints the axiom dependencies of each theorem. The [Comparator configuration](comparator-constantinescu-wattenhofer-k-crossing.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
