# Open-neighborhood Clifford-symplectic theorems for Christandl's complex PPT^2 conjecture in dimension four

This formalization develops the canonical `6 + 10` Clifford-symplectic splitting of `M_4(C)` and establishes open-neighborhood, one-sided, private-bit, Breuer-Hall, and nonlinear `sp(2)` separability theorems around Christandl's complex `PPT^2` conjecture in dimension four.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25098858](https://doi.org/10.5281/zenodo.25098858) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/christandl-ppt2-d4-clifford/verify/lean4) · [MIT license](LICENSE)

## Statements

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `christandl_lemmas_and_reduction_ball` | Lemmas 1.4-1.5 (singular-marginal Clifford matrix-ball inequality and master operator-ball separability criterion), Theorem D (universal `m`-dim reduction-map ball), and Corollary 1.7 (qubit-wire `PPT^2` in arbitrary outer dimensions). |
| `christandl_theoremsA_B_and_E` | Theorems A, B, and E: one-sided spin-factor x arbitrary PPT entanglement breaking, `(c, s)` open-neighborhood criterion, one-sided `A^+` neighborhood x arbitrary PPT partner, and pure-`sp(2)` dual `A'`. |
| `christandl_theoremF_horodecki_pbit_sq` | Theorem F(2): the squared Horodecki Hadamard private-bit channel `phiPbit ∘ phiPbit` is entanglement breaking. |
| `christandl_theoremG_breuer_hall_cp_ppt` | Theorem G(1): for arbitrary PPT maps `Phi_1 : M_{d_1} -> M_m` and `Phi_2 : M_m -> M_4`, `breuerHallMap ∘ Phi_2 ∘ Phi_1` is both CP and PPT. |
| `christandl_theoremH_sp2_bound_and_witness` | Theorem H: universal nonlinear `sp(2)` separability bound `S_E(C, T) <= 2 F_0(C, T)` for all separable states `C` on `C^d ⊗ C^4`, plus existence of a strict-interior `16 x 16` PPT state of trace `80034` violating `S_E <= 2 F_0` (hence entangled) while escaping Breuer-Hall, CCNR (`< 1`), and CMC (`< 0`). |

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five main proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [ChristandlPPT2](ChristandlPPT2.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-christandl-ppt2-d4-clifford.json) permits only `propext`, `Classical.choice` and `Quot.sound`.
