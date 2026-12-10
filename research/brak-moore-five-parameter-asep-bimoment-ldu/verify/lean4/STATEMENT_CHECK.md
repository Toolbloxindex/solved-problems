# Statement Check: Resolution of Brak and Moore (2019) Conjecture 1

Target: Conjecture 1 of **R. Brak and W. Moore**, *"Bi-orthogonal polynomials and the five parameter asymmetric simple exclusion process"*, preprint (February 2019), 20 pp., `arXiv:1902.06373v1`: unconditional LDU decomposition `B = L D U` of the five-parameter ASEP bimoment matrix `B_{n,m} = L(d^n e^m)` with lower factor `L` given by Eq. (3.14), together with the Askey-Wilson `q`-Pochhammer determinant formula and the three-parameter specialization of R. Brak and W. Moore (*J. Phys. A: Math. Theor.* 48 (2015), no. 31, 315205; `doi:10.1088/1751-8113/48/31/315205`, `arXiv:1412.7235`).

## Verbatim Lean 4 Declarations (`BrakMooreASEP`, standard axioms only)

```lean
structure NonDeg (q a b c d : K) : Prop where
  q_ne_zero : q ≠ 0
  denom_ne_zero : ∀ m : ℤ, -2 ≤ m → 1 - a * b * c * d * q ^ m ≠ 0
def P (a b c d : K) : K := a * b * c * d
def DSeq (q a b c d : K) (n : ℕ) : K := ∏ k ∈ Finset.range n, g q a b c d k
def qpoch (z p : K) (n : ℕ) : K := ∏ k ∈ Finset.range n, (1 - z * p ^ k)
structure IsASEPFunctional {K : Type*} [Field K] (q a b c d : K) (L : Alg K →ₗ[K] K) : Prop where
  map_one : L 1 = 1
  bulk : ∀ u v : Alg K, L (u * (genD K * genE K - q • (genE K * genD K) - (1 - q) • (1 : Alg K)) * v) = 0
  right_bdry : ∀ u : Alg K, L (u * (genD K + (b * d) • genE K - (b + d) • (1 : Alg K))) = 0
  left_bdry : ∀ v : Alg K, L ((genE K + (a * c) • genD K - (a + c) • (1 : Alg K)) * v) = 0

theorem brak_moore_conjecture_one {K : Type*} [Field K] {q a b c d : K} (hnd : NonDeg q a b c d) :
    (∃! L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L) ∧
    (∀ L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L →
      ∀ w : Alg K, L w = (evalOp q a b c d w (Finsupp.single 0 1)) 0) ∧
    (∀ L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L →
      (∀ i j : ℕ, L (genD K ^ i * genE K ^ j) =
        ∑ k ∈ Finset.range (min i j + 1), LMat q a b c d i k * DSeq q a b c d k * UMat q a b c d k j) ∧
      (∀ n : ℕ, BSub L n = LSub q a b c d n * DSub q a b c d n * USub q a b c d n)) ∧
    (∀ L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L → ∀ n : ℕ,
      (BSub L n).det = ∏ k ∈ Finset.range (n + 1), DSeq q a b c d k ∧
      (BSub L n).det = ∏ i ∈ Finset.Icc 1 n,
        (qpoch (P a b c d / q) q i * qpoch q q i * qpoch (a * b) q i *
          qpoch (b * c) q i * qpoch (a * d) q i * qpoch (c * d) q i) /
        (qpoch (P a b c d / q) (q ^ 2) i * qpoch (P a b c d) (q ^ 2) i *
          qpoch (P a b c d) (q ^ 2) i * qpoch (P a b c d * q) (q ^ 2) i))
theorem ldu_unique {q a b c d : K} (hnd : NonDeg q a b c d) (hg : ∀ k : ℕ, g q a b c d k ≠ 0)
    {L : Alg K →ₗ[K] K} (hL : IsASEPFunctional q a b c d L) (L' U' : ℕ → ℕ → K) (D' : ℕ → K)
    (hL'_lt : ∀ i j, i < j → L' i j = 0) (hL'_diag : ∀ i, L' i i = 1)
    (hU'_lt : ∀ i j, j < i → U' i j = 0) (hU'_diag : ∀ j, U' j j = 1)
    (hfac : ∀ i j : ℕ, L (genD K ^ i * genE K ^ j) = ∑ k ∈ Finset.range (min i j + 1), L' i k * D' k * U' k j) :
    L' = LMat q a b c d ∧ D' = DSeq q a b c d ∧ U' = UMat q a b c d
theorem eq326_printed_discrepancy {q a b c d : K} (hnd : NonDeg q a b c d)
    {L : Alg K →ₗ[K] K} (hL : IsASEPFunctional q a b c d L) (m : ℕ) :
    LBEntry q a b c d L (m + 2) m - eq326PrintedRHS q a b c d L m m =
      -b * d * q ^ m * (1 - g q a b c d m) * DSeq q a b c d (m + 1)
theorem generic_brak_moore_unconditional :
    ∃! L : Alg GenericField →ₗ[GenericField] GenericField,
      IsASEPFunctional (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) L ∧
      ∀ n : ℕ, BSub L n = LSub (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) n *
        DSub (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) n *
        USub (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) n
```

## Fidelity Map to Published Conjecture & Paper

- **Definitions & Rational Identities (`Defs.lean`, `RationalIdentities.lean`):** Verbatim Eqs. (1.17b), (1.17c), (3.14)-(3.18), (3.24) of Brak-Moore (2019); `alpha`/`beta` quadratic splitting (`d'_eq_split`, `e'_eq_split`), Lemma 2.2 (`d'_zero`, `e'_zero`), linear-combination factorizations (`e'_add_ac_X_d'`, `q_e'_add_ac_X_d'`), 5-diagonal commutator & boundary identities (`diag_plus_one_id`, `diag_minus_one_id`, `cancel_gPrev`, `diag_zero_id`, `right_bdry_k0`, `left_bdry_k0`).
- **Operators & Functional Uniqueness (`Operators.lean`, `Functional.lean`):** Square-root-free tridiagonal `sd`, `se` on `ℕ →₀ K`, bulk commutator `sd_se_comm`, boundaries `right_bdry_op`/`left_bdry_op`, LDU pairing `ldu_bilinear_pairing`, `FreeAlgebra` realization `isASEPFunctional_L_tilde`, division-free bimoment recurrences (`IsHomASEP.bimoment_rec_left`, `bimoment_rec_right`), and inversion-based uniqueness `isASEPFunctional_unique`.
- **Main Theorem, Inverses & Eq. (3.26) Check (`MainTheorem.lean`):** Theorem 1 (`brak_moore_conjecture_one`), LDU uniqueness (`ldu_unique`), Corollary 1(a) explicit inverses (`unlocked_cor1_a`, `LSub_mul_LInvSub`, `USub_mul_UInvSub`), corrected Eq. (3.26) recursion (`eq326_corrected_recursion`) and exact printed discrepancy (`eq326_printed_discrepancy`).
- **Non-Vacuity Controls (`NonVacuity.lean`):** Generic `ℚ(q, a, b, c, d)` (`generic_nonDeg`, `generic_g_ne_zero`, `generic_brak_moore_unconditional`, `generic_eq326_printed_ne_zero`), concrete `ℚ` witnesses (`rat_witness_nontrivial_det`, physical ASEP `phys_witness_benchmark`), and 3-parameter limit (`three_param_nonDeg`, `three_param_det_collapse`).
