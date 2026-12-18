module

public import DeltaMatroidULC.Defs
public import DeltaMatroidULC.Spectral
public import DeltaMatroidULC.Lorentzian
public import DeltaMatroidULC.TheoremMain
public import DeltaMatroidULC.Examples
public import DeltaMatroidULC.Obstructions

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace DeltaMatroidULC

/-!
# Master Theorem Bundle for Delta-Matroid and Multimatroid Ultra-Log-Concavity

This module bundles every major theorem, corollary, structural characterization, and
explicit counterexample from *Ultra-log-concavity for all delta-matroids and multimatroids*
(`Zenodo 10.5281/zenodo.25286627`, unconditional resolution of Matt Larson's 2025
Conjecture 1.5) into a single exported master theorem `delta_matroid_ulc_master`.
-/

/-- **Master Theorem (`DeltaMatroidULC.delta_matroid_ulc_master`):**
Complete, unconditional, self-contained formalization of all results in
*Ultra-log-concavity for all delta-matroids and multimatroids*:

1. **Theorem 1 (Multimatroids):** For every `n`, every finite multimatroid `M` on `Ω` with `n`
   nonempty skew classes, every `q ∈ [0, 1]`, and arbitrary weights `w ≥ 0`, the degree-`n`
   weighted omitted-class polynomial `G_{M, q, w}` is Lorentzian, and for `n ≥ 2` its Hessian
   at every strictly positive point has **exactly one** positive eigenvalue.
2. **Theorem 1 (Delta-matroids) & exact specializations:** For every delta-matroid `D` on
   `Fin n`, `G_{D, q, w}` is Lorentzian (with `ExactlyOnePosEig` Hessian at `v > 0` for
   `n ≥ 2`), `G_{D, 0, 1} = ∑_{A ⊆ E} b_A z^{|A|} x^{E \ A}`, and
   `G_{D, 0, 1}(z, u, ..., u) = ∑_{k = 0}^n a_k z^k u^{n - k}`.
3. **Corollary 1.1 (Unconditional resolution of all three parts of Larson's Conjecture 1.5):**
   Weighted ultra-log-concavity and all three inequalities `(1.3)`, `(1.4)`, `(1.5)` for EVERY
   multimatroid AND EVERY delta-matroid, plus both equality characterizations (`|F| = 1` and
   `F = 2^E`).
4. **Theorem 2(a) (Boolean-cube-face characterization of `F_D`):** For every `n ≥ 2` and every
   delta-matroid `D`, the fully signed form `F_D` is Lorentzian iff its Hessian at every
   strictly positive point has `ExactlyOnePosEig` iff `D.feasible` is a face of `{0, 1}^n`;
   plus the explicit `n = 2` obstruction `evenPair2 = {∅, {0, 1}}`.
5. **Theorem 2(b) (Ten-element enveloped binary matroid obstruction for `P_D`):** `delta10` is
   enveloped, has exact trace counts `(111, 156, 182, 256)` and independent-set counts
   `(1, 20, 178, 922, 3044, 6602, 9470, 8878, 5227, 1754, 256)`, fails Lorentzianity of `P_D`
   with derivative Hessian determinant `-12288`, and fails `AtMostOnePosEig` of the
   undifferentiated Hessian `∇² P_D` at `v10 = (1, 1, 1, 10^4, ..., 10^4)` with exact 35-digit
   principal minor entries and `2 h r - p d < 0`, while obeying Larson's Conjecture 1.5.
6. **Section 5.1 (Morales's non-normal polytope):** `morales` has `(a_0..a_4) = (1, 8, 24, 32, 9)`
   and admits an explicit 63-basis enveloping matroid `moralesEnvMatroid`.
7. **Section 5.2 (Duchamp's 4-element delta-matroid):** `duchamp` has
   `(a_0..a_4) = (1, 8, 24, 29, 9)` and admits NO sheltering matroid (hence NO enveloping
   matroid), and the same holds for every twist `duchamp.twist T` and every direct sum
   `duchamp.directSum D'`. -/
theorem delta_matroid_ulc_master :
    -- (1) Theorem 1 for arbitrary multimatroids
    (∀ {n : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] (M : Multimatroid n Ω)
      {q : ℝ}, 0 ≤ q → q ≤ 1 → ∀ {w : Ω → ℝ}, (∀ s, 0 ≤ w s) →
      IsLorentzian n (multimatroidPoly M q w) ∧
      (2 ≤ n → ∀ v : Option (Fin n) → ℝ, (∀ a, 0 < v a) →
        ExactlyOnePosEig (hessianAt (multimatroidPoly M q w) v))) ∧
    -- (2) Theorem 1 and exact specializations for arbitrary delta-matroids
    (∀ {n : ℕ} (D : DeltaMatroid n),
      (∀ {q : ℝ}, 0 ≤ q → q ≤ 1 → ∀ {w : SignedElem n → ℝ}, (∀ s, 0 ≤ w s) →
        IsLorentzian n (deltaMatroidPoly D q w) ∧
        (2 ≤ n → ∀ v : Option (Fin n) → ℝ, (∀ a, 0 < v a) →
          ExactlyOnePosEig (hessianAt (deltaMatroidPoly D q w) v))) ∧
      deltaMatroidPoly D 0 (fun _ => 1) = omittedPoly (fun A => (D.traceCount A : ℝ)) ∧
      (∀ z u : ℝ,
        MvPolynomial.eval (fun a : Option (Fin n) => match a with | none => z | Option.some _ => u)
          (deltaMatroidPoly D 0 (fun _ => 1)) =
        ∑ k ∈ Finset.range (n + 1), (D.indepCount k : ℝ) * z ^ k * u ^ (n - k))) ∧
    -- (3) Corollary 1.1: Larson's Conjecture 1.5 (all three parts + weighted ULC + equality cases)
    ((∀ {n : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] (M : Multimatroid n Ω)
      {k : ℕ}, 1 ≤ k → k ≤ n - 1 →
        let a : ℕ → ℝ := fun j => (M.indepCount j : ℝ)
        (a k) ^ 2 ≥ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) * a (k + 1) * a (k - 1) ∧
        (a k) ^ 2 ≥ ((2 * n - k + 1 : ℕ) : ℝ) / ((2 * n - k : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1) ∧
        (a k) ^ 2 ≥ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1)) ∧
     (∀ {n : ℕ} (D : DeltaMatroid n) {k : ℕ}, 1 ≤ k → k ≤ n - 1 →
        let a : ℕ → ℝ := fun j => (D.indepCount j : ℝ)
        (a k) ^ 2 ≥ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) * a (k + 1) * a (k - 1) ∧
        (a k) ^ 2 ≥ ((2 * n - k + 1 : ℕ) : ℝ) / ((2 * n - k : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1) ∧
        (a k) ^ 2 ≥ ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1)) ∧
     (∀ {n : ℕ} (D : DeltaMatroid n) {k : ℕ}, 1 ≤ k → k ≤ n - 1 →
        (k + 1) * (n - k + 1) * D.indepCount (k - 1) * D.indepCount (k + 1) ≤
          k * (n - k) * (D.indepCount k) ^ 2) ∧
     (∀ {n : ℕ} (D : DeltaMatroid n), D.feasible.card = 1 →
        (∀ k, D.indepCount k = Nat.choose n k) ∧
        ∀ k, 1 ≤ k → k ≤ n - 1 →
          k * (n - k) * (D.indepCount k) ^ 2 =
            (k + 1) * (n - k + 1) * D.indepCount (k - 1) * D.indepCount (k + 1)) ∧
     (∀ {n : ℕ} (D : DeltaMatroid n), D.feasible = Finset.univ →
        (∀ k, D.indepCount k = 2 ^ k * Nat.choose n k) ∧
        ∀ k, 1 ≤ k → k ≤ n - 1 →
          k * (n - k) * (D.indepCount k) ^ 2 =
            (k + 1) * (n - k + 1) * D.indepCount (k - 1) * D.indepCount (k + 1))) ∧
    -- (4) Theorem 2(a): Boolean-cube-face characterization of F_D + n = 2 explicit witness
    ((∀ {n : ℕ}, 2 ≤ n → ∀ (D : DeltaMatroid n),
        (IsLorentzian n (signedPoly D) ↔ IsCubeFace D.feasible) ∧
        ((∀ v : Option (SignedElem n) → ℝ, (∀ a, 0 < v a) →
          ExactlyOnePosEig (hessianAt (signedPoly D) v)) ↔ IsCubeFace D.feasible)) ∧
     (¬ IsLorentzian 2 (signedPoly evenPair2) ∧
      ∃ v : Option (SignedElem 2) → ℝ, (∀ a, 0 < v a) ∧
        ¬ AtMostOnePosEig (hessianAt (signedPoly evenPair2) v))) ∧
    -- (5) Theorem 2(b): 10-element enveloped binary matroid obstruction for P_D
    ((∃ M : FinMatroid (SignedElem 10), IsEnvelopingMatroid delta10 M) ∧
     (delta10.traceCount tail8Set = 111 ∧
      delta10.traceCount (insert 0 tail8Set) = 156 ∧
      delta10.traceCount (insert 1 tail8Set) = 182 ∧
      delta10.traceCount Finset.univ = 256) ∧
     (delta10.indepCount 0 = 1 ∧ delta10.indepCount 1 = 20 ∧
      delta10.indepCount 2 = 178 ∧ delta10.indepCount 3 = 922 ∧
      delta10.indepCount 4 = 3044 ∧ delta10.indepCount 5 = 6602 ∧
      delta10.indepCount 6 = 9470 ∧ delta10.indepCount 7 = 8878 ∧
      delta10.indepCount 8 = 5227 ∧ delta10.indepCount 9 = 1754 ∧
      delta10.indepCount 10 = 256) ∧
     ¬ IsLorentzian 10 (selectedPoly delta10) ∧
     (∃ v : Option (Fin 10) → ℝ, (∀ a, 0 < v a) ∧
      ¬ AtMostOnePosEig (hessianAt (selectedPoly delta10) v))) ∧
    -- (6) Section 5.1: Morales's 4-element delta-matroid is enveloped with 63 bases
    ((morales.indepCount 0 = 1 ∧ morales.indepCount 1 = 8 ∧
      morales.indepCount 2 = 24 ∧ morales.indepCount 3 = 32 ∧
      morales.indepCount 4 = 9) ∧
     (evenPlusOddBases morales).card = 63 ∧
     IsEnvelopingMatroid morales moralesEnvMatroid) ∧
    -- (7) Section 5.2: Duchamp's 4-element delta-matroid is non-sheltered (with twists & direct sums)
    ((duchamp.indepCount 0 = 1 ∧ duchamp.indepCount 1 = 8 ∧
      duchamp.indepCount 2 = 24 ∧ duchamp.indepCount 3 = 29 ∧
      duchamp.indepCount 4 = 9) ∧
     (¬ ∃ M : FinMatroid (SignedElem 4), IsShelteringMatroid duchamp M) ∧
     (¬ ∃ M : FinMatroid (SignedElem 4), IsEnvelopingMatroid duchamp M) ∧
     (∀ T : Finset (Fin 4),
       (¬ ∃ M, IsShelteringMatroid (duchamp.twist T) M) ∧
       (¬ ∃ M, IsEnvelopingMatroid (duchamp.twist T) M)) ∧
     (∀ {m : ℕ} (D' : DeltaMatroid m),
       (¬ ∃ M, IsShelteringMatroid (duchamp.directSum D') M) ∧
       (¬ ∃ M, IsEnvelopingMatroid (duchamp.directSum D') M))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ M _ hq0 hq1 _ hw
    exact multimatroid_weighted_lorentzian M hq0 hq1 hw
  · intro _ D
    exact ⟨fun {_} hq0 hq1 {_} hw => deltaMatroid_weighted_lorentzian D hq0 hq1 hw,
      deltaMatroidPoly_zero_one D, deltaMatroidPoly_eval_bivariate D⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ M _ hk1 hkn
      exact larson_conjecture_multimatroid M hk1 hkn
    · intro _ D _ hk1 hkn
      exact larson_conjecture_all_three D hk1 hkn
    · intro _ D _ hk1 hkn
      exact larson_conjecture_nat D hk1 hkn
    · intro _ D h1
      exact larson_equality_singleton D h1
    · intro _ D hfull
      exact larson_equality_full_cube D hfull
  · exact ⟨fun hn D => signedPoly_lorentzian_iff_cubeFace hn D, evenPair2_signedPoly_obstruction⟩
  · rcases obstruction10_theorem with ⟨henv, htr, hnotL, hv, _⟩
    exact ⟨henv, htr, delta10_indepCounts, hnotL, hv⟩
  · exact ⟨morales_indepCount, morales_is_enveloped.1, morales_is_enveloped.2⟩
  · exact ⟨duchamp_indepCount, duchamp_not_sheltered, duchamp_not_enveloped,
      duchamp_twist_not_sheltered, fun D' => duchamp_directSum_not_sheltered D'⟩

end DeltaMatroidULC

end
