# Tensor eigenvalue multiplicity is at least the scheme-theoretic span dimension

We formalize the proof of Conjecture 1.4 of Canino, Flavi, Galuppi and Luan: for every complex tensor pencil with a nonsingular direction, the algebraic multiplicity of each eigenvalue is at least the affine dimension of the scheme-theoretic linear span of its eigenscheme. For an `n`-tuple of degree-`d` homogeneous forms (`d >= 2`), we prove the stronger bound that the multiplicity of the universal Macaulay resultant is at least the saturated Hilbert function `h_Z(d - 1)`.

For general `(n, d)` with `n >= 2` and `d >= 2`, the general statements take the universal Macaulay resultant `MacaulayResultant n d` and a Veronese Ulrich bundle `VeroneseUlrichBundle n d` as explicit typed inputs. Concrete unconditional constructions for `n = 1`, `d = 1`, `n = 2` (all `d >= 2`, including the explicit 4x4 Sylvester resultant for `n = 2, d = 2`), and the rank-2 Euler quotient Ulrich bundle for `n = 3, d = 2` are proved without external hypotheses, together with the unconditional embedded-line family of Proposition 3 for all `q >= 1`.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.24988184](https://doi.org/10.5281/zenodo.24988184) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/galuppi-tensor-eigenvalue-multiplicity/verify/lean4) · [MIT license](LICENSE)

## Statements

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `galuppi_theorem1_resultant` | Theorem 1: for `n >= 1`, `d >= 1`, `h_Z(1) <= h_Z(d - 1) <= mult_f Res` for `d >= 2`, exact equality for `d = 1`, `dim Span_sch(Z) <= mult_f Res`, and vanishing off `{Res = 0}`. |
| `galuppi_corollary2_pencil` | Corollary 2 (CFGL Conjecture 1.4): for every nonsingular tensor pencil `T - lambda t`, `eigenschemeSpanDim T t lambda_0 <= mult_{lambda_0} charPoly(T, t)` (and `h_Z(d - 1) <= mult` for `d >= 2`). |
| `galuppi_unconditional_cases` | Unconditional realizations for `n = 1`, `d = 1`, `n = 2, d = 2` (4x4 Sylvester resultant), `n = 2` with all `d >= 2` (`O_{P^1}`), and `n = 3, d = 2` (rank-2 Euler quotient bundle `Q`). |
| `galuppi_proposition3_embedded_line_separation` | Proposition 3: unconditional embedded-line family in `P^{q+1}` (`q >= 1`) with reduced span dimension `2`, an embedded associated prime on chart `y = 1`, and `h_Z(1) = q + 2 > 4` for all `q >= 3`. |

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the four main proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [Galuppi](Galuppi.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-galuppi-tensor-eigenvalue-mult.json) permits only `propext`, `Classical.choice` and `Quot.sound`.
