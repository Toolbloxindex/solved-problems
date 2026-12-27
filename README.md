# Langlands-dual monomial inequalities define Kashiwara embedding images for every symmetrizable Cartan matrix and adapted sequence

This development proves Kanakubo's Conjecture 4.1 in full generality: for every finite index set $I$, every symmetrizable generalized Cartan matrix $A$ (covering all finite, affine, and indefinite Kac-Moody types), and every adapted index sequence $\iota$, the Kashiwara embedding image $\mathrm{Im}(\Psi_\iota) \subseteq \mathbb{Z}^\infty_\iota$ equals the polyhedral cone cut out by all shifted Langlands-dual fundamental monomial inequalities, and coincides with the Nakashima-Zelevinsky cones $\Sigma'_\iota$ and $\Sigma_\iota$. In symmetric type, finite-dimensional quotients of a repetition-quiver path representation realize the signed unit actions via three-term mesh exactness; a stub-matching unfolding and coefficient-sum folding map transfer the closure to arbitrary symmetrizable Cartan matrices.

Non-adapted index sequences and non-symmetrizable generalized Cartan matrices are outside the scope of this formalization.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.24981059](https://doi.org/10.5281/zenodo.24981059) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/kanakubo-crystal-monomial-polyhedral/verify/lean4) · [MIT license](LICENSE)

## Statements

Definitions of generalized Cartan matrices (`GCM`, `GCM.transpose`, `GCM.IsSymmetrizableOver`, `GCM.HasNatSymmetrizer`), adapted sequences (`IsValidSeq`, `IsAdapted`), linear forms and unit actions (`Form`, `betaDouble`, `posAction`, `unitAction`, `nzOp`, `PosOrbit`, `SignedOrbit`), Langlands-dual Laurent monomial crystals (`LaurentMonomial`, `trop`, `dualRootFactor`, `fTilde`, `MonomialComp`), and Nakashima-Zelevinsky crystal cones (`fTildeZ`, `ImKashiwara`, `LoweringGen`, `XiPrime`, `SigmaPrime`, `SigmaNZ`, `MonomialCone`) are given in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `kanakubo_conjecture_4_1` | For every finite `I`, symmetrizable `A : GCM I`, and adapted sequence `ι`, `ImKashiwara = MonomialCone = SigmaPrime = SigmaNZ`, and at every seed `b`, `PosOrbit = SignedOrbit = trop '' MonomialComp`. |
| `kanakubo_conjecture_4_1_embedding` | For any strict crystal embedding `Ψ : B → (ℕ →₀ ℤ)` from a lowering-generated highest-weight crystal `(B, u₀, fB)`, `Set.range Ψ = MonomialCone A ι hA.valid`. |
| `kanakubo_criterion_21` | For every symmetrizable `A`, adapted `ι`, and seed `b`, `SignedOrbit = PosOrbit = trop '' MonomialComp` and every form in `SignedOrbit` has nonnegative layer-0 coefficients. |
| `imKashiwara_eq_sigmaPrime` | For any adapted sequence `ι` satisfying `Ξ'`-positivity, `ImKashiwara = SigmaPrime = SigmaNZ` (Kanakubo Theorem 2.5 / Nakashima-Zelevinsky Theorem 3.1). |
| `gcm_hasNatSymmetrizer_of_field` | Every generalized Cartan matrix on a finite index set admitting a positive symmetrizer over an arbitrary linearly ordered field `K` admits a positive integer symmetrizer. |

The proof library lives in [Kanakubo](Kanakubo.lean): [Cartan.lean](Kanakubo/Cartan.lean) formalizes generalized Cartan matrices and positive integral symmetrizers; [Adapted.lean](Kanakubo/Adapted.lean) develops adapted sequences, root factors, and piecewise-linear unit actions; [MonomialCrystal.lean](Kanakubo/MonomialCrystal.lean) constructs the Langlands-dual monomial crystal and proves orbit equality Lemma 3; [MeshQuiver.lean](Kanakubo/MeshQuiver.lean) builds the repetition-quiver path representation and mesh exactness; [SymmetricOrbit.lean](Kanakubo/SymmetricOrbit.lean) proves the symmetric-type orbit closure Proposition 4; [Folding.lean](Kanakubo/Folding.lean) performs stub-matching unfolding and coefficient-sum descent to arbitrary symmetrizable Cartan matrices; and [PolyhedralCone.lean](Kanakubo/PolyhedralCone.lean) proves Theorem 1 (`kanakubo_conjecture_4_1`).

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-kanakubo-crystal-monomial-cone.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorem proofs open for comparison. [Solution.lean](Solution.lean) imports [Kanakubo](Kanakubo.lean) and prints the axiom dependencies of each proved theorem. The [Comparator configuration](comparator-kanakubo-crystal-monomial-cone.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
