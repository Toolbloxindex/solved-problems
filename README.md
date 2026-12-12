# A rational IPT channel of index three in dimension ten

A single quantum channel on real 10 × 10 matrices and its complexification give counterexamples to the PPT square conjecture. Applying the same channel twice can leave entanglement intact. Three applications break entanglement for every positive semidefinite input and every finite reference system, over either field.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) is the author and maintainer. This project ports the [Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/315c64f46e844847ecb3a992ec7c24d125cc4108/research/ppt2-ipt2-dim10-single-channel/verify/lean4) for [A Rational IPT Quantum Channel in Dimension 10 with Entanglement-Breaking Index Three over Both Real and Complex Scalars](https://doi.org/10.5281/zenodo.25113569) to Lean 4.37.0-rc1.

## Compared theorems

| Lean declaration | Conclusion |
| --- | --- |
| `dim10_ipt2_real_and_complex` | One rational real channel and its complex-linear extension agree on real inputs. Each has a positive definite IPT Choi matrix and exact operational index three. A single rational Hermitian witness pairs to -1 with the Choi matrix of each square. |
| `dim10_ppt2_disproved_real` | A rational real PPT channel has an entangled square, fails to break entanglement at the second power and has a separable cube with exact index three. |
| `dim10_ppt2_disproved_complex` | A rational complex PPT channel has the same properties, with separability and entanglement breaking tested over the complex numbers. |

A channel is a completely positive, trace-preserving linear map. Its unnormalized Choi matrix has the image of the matrix unit Eᵢⱼ in block (i, j). Here the matrix is invariant under each partial transpose (IPT), so both partial transposes are positive semidefinite (PPT). Rationality refers to the entries of all matrix-unit images.

The witness has nonnegative trace pairing with every product of two vector outer products, including products formed from complex vectors. The pairing therefore stays nonnegative on every finite sum of these products with nonnegative real weights. A pairing of -1 rules out such a decomposition for the square. For the cube, the proof gives a common decomposition into rank-one products over both fields.

The operational index is the least positive power that breaks entanglement. [Operational.lean](PPT2Dim10/Operational.lean) proves that this condition on all finite reference systems is equivalent to separability of the Choi matrix. The result concerns one channel in dimension ten and its complexification. It makes no claim that ten is the smallest possible dimension.

## Proof and verification

[Challenge.lean](Challenge.lean) imports only Mathlib and contains three intentional statement placeholders. [Solution.lean](Solution.lean) proves those statements from [the construction](PPT2Dim10/Main.lean) and prints each proof's axiom dependencies. The solution and its proof library contain no proof holes.

The library [constructs the channel](PPT2Dim10/Channel.lean), [proves the witness bound](PPT2Dim10/Witness.lean), and [checks the cube decomposition](PPT2Dim10/Cube.lean). It packs rows into integers to verify large matrix products. [PackProof.lean](PPT2Dim10/PackProof.lean) proves that the checked bounds and product identities recover the individual entries. Lean checks the numerical certificates by kernel reduction.

With the pinned toolchain and Mathlib cache available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

The [Comparator configuration](comparator-ppt2-dim10.json) compares all three theorems and permits only `propext`, `Classical.choice` and `Quot.sound`. The [project metadata](formalization.yaml) records the source, scope, AI assistance and self-assessment. The code is available under the [MIT license](LICENSE).
