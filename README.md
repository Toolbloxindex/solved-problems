# Disproof of the PPT^3 conjecture and unbounded entanglement-breaking index for PPT quantum channels

For every positive integer m, there is a rational real quantum channel whose entanglement-breaking index is exactly m over both the reals and the complexes. The channel and its complexification are unital and have positive definite Choi matrices invariant under both partial transposes. Taking m = 4 gives a PPT channel whose third power still preserves entanglement.

The dimension is finite and may depend on m. The formalization proves the existence and exact-index claims in Theorems 1 to 3 of the cited paper. It does not certify the paper's specific numerical examples, collapse to a prescribed state, fixed-dimension bound, or compression results.

## What the statements mean

A quantum channel is a completely positive, trace-preserving linear map. A channel is PPT if its Choi matrix stays positive semidefinite after partial transpose. The examples here satisfy the stronger condition of invariance under each partial transpose (IPT).

A channel breaks entanglement when applying it to one part of any bipartite positive semidefinite input gives a separable output, for every finite reference dimension. Separability means a finite sum of product outer products with nonnegative real weights. The vectors belong to the scalar field under consideration. The index counts the least positive number of applications needed to break entanglement.

The cubic conjecture asserts that three applications always suffice for a PPT channel. A single channel whose cube fails also gives a counterexample to the formulation with three possibly different PPT channels, by taking all three equal. The fourth power succeeds in the cubic examples here. More generally, the index can be arbitrarily large as the dimension varies.

## The seven results

| Declaration | Conclusion |
| --- | --- |
| `simultaneous_index` | For each natural number k, one real map and its complex-linear extension have index k + 1 and agree on real inputs. At k = 0 the failed power is the identity. |
| `unital_posdef_unbounded_index` | For k at least 3, both maps preserve the identity and have positive definite Choi matrices. |
| `pptk_unbounded_index_real` | For k at least 3, the real Choi matrix is entangled at power k and separable at k + 1, the least positive breaking exponent. |
| `pptk_unbounded_index_complex` | The same conclusion holds over the complexes for the extension of a certified real map. |
| `ppt3_disproved_real` | A real PPT channel fails at power 3 and has index 4. |
| `ppt3_disproved_complex` | A complex PPT channel fails at power 3 and has index 4. |
| `no_uniform_eb_bound` | For any proposed exponent N, a common example fails at N over both fields. |

## Proof and verification

The proof constructs a real map with a detectable k-th power and zero next power. It embeds this map in a cycle, completes the channel laws and adds a small rational amount of depolarizing noise. The resulting Choi matrix is positive definite. A rational Hermitian witness pairs nonnegatively with every product outer product and has trace pairing -1 with the Choi matrix of the k-th power. The proof transfers the witness inequality to complex product vectors. Separability at the next power and preservation of separability under subsequent applications give the exact index.

[Challenge.lean](Challenge.lean) gives the definitions and seven statements with intentional proof holes. [Solution.lean](Solution.lean) publicly imports the proofs in [Main.lean](PPTkUnbounded/Main.lean) and prints their axiom dependencies. [Basic.lean](PPTkUnbounded/Basic.lean) proves the finite-sum characterization of separability. [Operational.lean](PPTkUnbounded/Operational.lean) proves that a channel breaks entanglement exactly when its Choi matrix is separable.

With the pinned Lean toolchain and Mathlib cache available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

The [Comparator configuration](comparator-pptk-unbounded.json) selects all seven theorems. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Source and authorship

[Tomás Correia](https://orcid.org/0009-0002-4052-0142), [Disproof of the PPT^3 Conjecture and Unbounded Entanglement-Breaking Indices for Finite-Dimensional IPT Quantum Channels](https://doi.org/10.5281/zenodo.25118710). This submission ports the [Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/315c64f46e844847ecb3a992ec7c24d125cc4108/research/pptk-unbounded-eb-index/verify/lean4) to Lean 4.37.0-rc1. Tomás Correia is the author and maintainer. AI tools assisted the development, mathematical audit and port. The [metadata](formalization.yaml) records the scope and self-assessment. The code is available under the [MIT license](LICENSE).
