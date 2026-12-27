# Stabilization strictly enlarges the Ingleton region of a fair bit

This Lean 4 formalization proves Conjecture 3 of Laszlo Csirmaz and Elod P. Csirmaz for a fair bit `A` and its complement `B = 1 - A` over arbitrary finite auxiliary alphabets `(C, D)`. Every point `(x, y, z)` in the closed single-copy Ingleton region `W_{1/2}` satisfies `(1 - x)^2 (1 - y)^2 <= 4 ln(2) (x + y + 2z - 1)`, forcing `z >= 1 / (128 ln 2)` bits at `x = y = 1/2`. Two independent copies attain `(1/2, 1/2, 0)` in the stabilized region `W_{1/2}^*`, yielding `W_{1/2} subsetneq W_{1/2}^*`.

The library also formalizes the exact `z = 0` boundary sufficiency curve and the exact binary-`C` face inequality toward Conjecture 2; the full `z > 0` single-copy lower envelope of Conjecture 2 remains open.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.24988103](https://doi.org/10.5281/zenodo.24988103) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/csirmaz-ingleton-region-erasure/verify/lean4) · [MIT license](LICENSE)

## Statements

Shannon entropy `Hbits`, the admissible `n`-copy fair-bit joint laws `FairBitLaw`, the closed single-copy region `W_half`, the stabilized region `W_half_stab`, and the boundary curve `f_nat`, `f_bits` are defined from scratch in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `csirmaz_conj3_ineq` | Every `(x, y, z) in W_half` satisfies `(1 - x)^2 (1 - y)^2 <= 4 ln(2) (x + y + 2z - 1)`. |
| `csirmaz_midpoint_lower_bound` | Every `(1/2, 1/2, z) in W_half` satisfies `1 / (128 ln 2) <= z`. |
| `midpoint_mem_W_half_stab` | Explicit two-copy witness proving `(1/2, 1/2, 0) in W_half_stab`. |
| `csirmaz_conj3` | Strict enlargement under stabilization: `W_half ⊂ W_half_stab`. |
| `csirmaz_z0_boundary_and_binary_face` | Exact `z = 0` boundary sufficiency `(f_bits β, f_bits α, 0) in W_half` for `α, β in [1/2, 1]` with `α * β >= 1/2`, and the exact binary-`C` face inequality. |

[CsirmazIngleton/Conj3.lean](CsirmazIngleton/Conj3.lean) proves the finite Pinsker inequality, total-variation factorization, chain-rule bound, and two-copy witness. [CsirmazIngleton/Conj2Z0.lean](CsirmazIngleton/Conj2Z0.lean) proves the `z = 0` achievability curve and binary-`C` face theorem.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-csirmaz-ingleton-region-erasure.json
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorem proofs open for Comparator verification. [Solution.lean](Solution.lean) imports [CsirmazIngleton](CsirmazIngleton.lean) and prints the axiom dependencies of each theorem. The [Comparator configuration](comparator-csirmaz-ingleton-region-erasure.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
