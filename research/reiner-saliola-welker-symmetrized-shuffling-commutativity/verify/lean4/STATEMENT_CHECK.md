# Statement Check: Formalization Mapping to `paper.tex`

This document maps every main Lean 4 definition and exported theorem in `RSWShuffling` to the paper *Commutativity and Irrational Spectra of Symmetrized Shuffling Operators* (`paper.tex`) and the original problems of Reiner, Saliola, and Welker (2014) and Lafreniere (2019).

## 1. Core Definitions

| Paper Object | Lean Definition | File | Fidelity Note |
| :--- | :--- | :--- | :--- |
| Set partition `B` of `[n]` of type `lam` | `SetPartition n`, `blockType P` | `RSWShuffling/Basic.lean` | Exact `Finpartition (Finset.univ : Finset (Fin n))` and block-card multiset |
| `noninv_lam(w)` | `noninv lam w` | `RSWShuffling/Basic.lean` | Cardinality of type-`lam` set partitions on whose blocks `w` increases |
| Symmetrized shuffling operator `nu_lam` | `nu R lam` | `RSWShuffling/Basic.lean` | `sum_{w in S_n} noninv lam w * w` in `MonoidAlgebra R (Equiv.Perm (Fin n))` |
| Nontrivial, hook, matching, mixed partitions | `IsNontrivial`, `IsHook`, `HasPartsLeTwo`, `IsMixed` | `RSWShuffling/Basic.lean` | Excludes `(n)` and `(1^n)`; hooks have `<= 1` part `> 1`; matchings have parts `<= 2` |
| Size-three and size-four families | `tripleFamilyPartition k m`, `fourFamilyPartition k m` | `RSWShuffling/Basic.lean` | Exact partitions `(3, 2^k, 1^m)` of `3 + 2k + m` and `(4, 2^k, 1^m)` of `4 + 2k + m` |
| Ordered-pair representation `V^+ + V^-` | `rhoPair n eps heps`, `rhoOrd n`, `projU n`, `projW n` | `RSWShuffling/PairSpaces.lean` | Exact `S_n` actions on symmetric (`eps = 1`) and alternating (`eps = -1`) pairs |
| Exterior power `Lambda^r V_0` | `rhoAlt n r`, `projAlt n r` | `RSWShuffling/ExteriorGap.lean` | Exact `S_n` action on `r`-subsets and orthogonal projector onto `Lambda^{r+1} V_0` |
| Irrational eigenvalue / integral spectrum | `HasIrrationalEigenvalue lam`, `HasIntegralSpectrum lam` | `RSWShuffling/Basic.lean` | Left multiplication by `nu R lam` on `R[S_n]` has an irrational / all-integer eigenvalues |

## 2. Exported Main Theorems

### Theorem 1 (`thm:comm`, Reiner-Saliola-Welker Conj. 1.7 / Lafreniere Conj. 140)
- **Lean theorem:** `RSWShuffling.theorem_1_commutativity_classification` (`RSWShuffling/SameTopNoncomm.lean`)
- **Statement:** For every `n >= 1` and distinct nontrivial `lam, gam : Nat.Partition n`:
  1. `nu C lam * nu C gam = nu C gam * nu C lam <-> (IsHook lam /\ IsHook gam) \/ (HasPartsLeTwo lam /\ HasPartsLeTwo gam)`.
  2. Whenever commutativity fails, `evalRep (rhoOrd n) (nu R lam)` and `evalRep (rhoOrd n) (nu R gam)` already fail to commute on the ordered-pair module `V^+ + V^-`.

### Theorem 2 (`thm:triple`, Irrationality of All Size-Three Mixed Shuffles)
- **Lean theorem:** `RSWShuffling.theorem_2_triple_irrational` (`RSWShuffling/TripleIrrational.lean`)
- **Statement:**
  1. For all `k >= 1` and `m >= 0`, `HasIrrationalEigenvalue (tripleFamilyPartition k m)`.
  2. For `k = 1`, `m >= 1`, `5 + m != 6`, `5 + m != 13`, two distinct irrational eigenvalues occur on `Lambda^3 V_0` (`Fix(projAlt (5 + m) 2)`).
  3. For `k = 1` and `5 + m in {5, 6, 13}`, two distinct irrational eigenvalues occur on `Lambda^2 V_0` (`Fix(projAlt (3 + 2 * 1 + m) 1)`).

### Theorem 3 (`thm:four`, Irrationality in the Size-Four Family)
- **Lean theorem:** `RSWShuffling.theorem_3_four_irrational` (`RSWShuffling/FourAltDisc.lean`)
- **Statement:** For `fourFamilyPartition k m = (4, 2^k, 1^m)`:
  1. For every `k >= 1`, both `(4, 2^k)` (`m = 0`) and `(4, 2^k, 1)` (`m = 1`) have an irrational eigenvalue.
  2. For every fixed `m >= 0` and every `k >= 1` with `fixedMThreshold m <= 4 + 2k + m`, `(4, 2^k, 1^m)` has an irrational eigenvalue.
  3. For every `t >= 1`, `(4, 2^{3t}, 1^{8t})` has an irrational eigenvalue (pure-kernel `decide` verification of all finite ranges, no unchecked external computation).

### Theorem 4 (`thm:density`, Symmetric Discriminant, Divisor Criterion, and Density One)
- **Lean theorem:** `RSWShuffling.theorem_4_four_density_one` (`RSWShuffling/FourIrrational.lean`)
- **Statement:** In the family `(4, 2^k, 1^m)` (`k >= 1`, `m >= 0`, `n = 4 + 2k + m`):
  1. `HasIntegralSpectrum (fourFamilyPartition k m) -> IsSquare (F_fourSym n k)` (`eq:S1`).
  2. For `n >= 6, k >= 1`, `IsSquare (F_fourSym n k)` holds iff there exist `0 < u < v` with `u * v = C_four n`, `4 * (a0_four n)^2 * k + 2 * b0_four n + u = v`, and `(2 * a0_four n) | (u + v)` (`eq:S3`).
  3. For every `N`, `(fourIntegralPairs N).card <= 48 * (N + 3) * (1 + Real.log (N + 3)) ^ 15`.
  4. `Filter.Tendsto (fun N => (fourIrrationalPairs N).card / (fourAdmissiblePairs N).card) Filter.atTop (nhds 1)`.

## 3. Non-Vacuity Controls (`RSWShuffling/NonVacuity.lean`)

Six concrete theorems instantiate all hypotheses on small decks (`n = 4, 5, 6, 7, 13, 18`):
- `nonvacuity_comm_hooks_4` (`(3, 1)` and `(2, 1, 1)` commute) and `nonvacuity_comm_matchings_4` (`(2, 2)` and `(2, 1, 1)` commute).
- `nonvacuity_noncomm_5` (`(3, 2)` and `(2, 2, 1)` fail to commute in `C[S_5]` and on `rhoOrd 5`).
- `nonvacuity_triple_small` (`(3, 2)`, `(3, 2, 1)`, `(3, 2, 1^2)` on `Lambda^3 V_0`, `(3, 2, 1^8)` on `Lambda^2 V_0`).
- `nonvacuity_four_small` (`(4, 2)`, `(4, 2, 1)`, and `(4, 2^3, 1^8)` at `n = 18` where `F_fourSym 18 3 = 852^2` is a square yet Theorem 3(c) proves irrationality).
- `nonvacuity_four_density` (`(1, 1) in fourAdmissiblePairs 7`, `F_fourSym 7 1 = 12025` non-square forcing `¬ HasIntegralSpectrum (4, 2, 1)`, and divisor witness `(1800, 197568)` for `n = 18, k = 3`).
