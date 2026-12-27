module

public import DeltaMatroidULC

@[expose] public section

open DeltaMatroidULC

private lemma deltaMatroidPoly_eq_direct {n : ℕ} (D : DeltaMatroid n) (q : ℝ)
    (w : SignedElem n → ℝ) :
    omittedPoly (fun A =>
      ∑ S ∈ (admissibleSets n).filter (fun S => pi S = A),
        q ^ (D.nu S) * ∏ s ∈ S, w s) = deltaMatroidPoly D q w := by
  unfold deltaMatroidPoly multimatroidPoly
  congr 1
  ext A
  unfold multimatroidCoeff
  rw [D.toMultimatroid_subtransversals]
  rfl

/-- Theorem 1 (Multimatroids): For every multimatroid `M` on `Ω` with `n` nonempty skew classes,
every `q ∈ [0, 1]`, and arbitrary nonnegative weights `w ≥ 0`, the degree-`n` omitted-class
weighted `q`-polynomial `G_{M, q, w}` is Lorentzian, and for `n ≥ 2` its Hessian at every
strictly positive point has exactly one positive eigenvalue. -/
theorem multimatroid_weighted_lorentzian_thm :
    ∀ {n : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] (M : Multimatroid n Ω)
      {q : ℝ}, 0 ≤ q → q ≤ 1 → ∀ {w : Ω → ℝ}, (∀ s, 0 ≤ w s) →
      IsLorentzian n (multimatroidPoly M q w) ∧
      (2 ≤ n → ∀ v : Option (Fin n) → ℝ, (∀ a, 0 < v a) →
        ExactlyOnePosEig (hessianAt (multimatroidPoly M q w) v)) := by
  intro _ _ _ _ M _ hq0 hq1 _ hw
  exact multimatroid_weighted_lorentzian M hq0 hq1 hw

/-- Theorem 1 (Delta-matroids) and exact specializations: For every delta-matroid `D`, every
`q ∈ [0, 1]`, and arbitrary nonnegative sign weights `w ≥ 0`, the degree-`n` omitted-pair
weighted `q`-polynomial `G_{D, q, w}` is Lorentzian (with exactly one positive Hessian
eigenvalue at every strictly positive point for `n ≥ 2`). At `q = 0` and `w = 1`, it equals
`∑_{A ⊆ E} b_A z^{|A|} x^{E \ A}` and specializes at `x_i = u` to `∑_k a_k z^k u^{n - k}`. -/
theorem delta_matroid_weighted_lorentzian_thm :
    ∀ {n : ℕ} (D : DeltaMatroid n),
      (∀ {q : ℝ}, 0 ≤ q → q ≤ 1 → ∀ {w : SignedElem n → ℝ}, (∀ s, 0 ≤ w s) →
        let G := omittedPoly (fun A =>
          ∑ S ∈ (admissibleSets n).filter (fun S => pi S = A),
            q ^ (D.nu S) * ∏ s ∈ S, w s)
        IsLorentzian n G ∧
        (2 ≤ n → ∀ v : Option (Fin n) → ℝ, (∀ a, 0 < v a) →
          ExactlyOnePosEig (hessianAt G v))) ∧
      omittedPoly (fun A =>
        ∑ S ∈ (admissibleSets n).filter (fun S => pi S = A),
          (0 : ℝ) ^ (D.nu S) * ∏ _s ∈ S, (1 : ℝ)) =
        omittedPoly (fun A => (D.traceCount A : ℝ)) ∧
      (∀ z u : ℝ,
        MvPolynomial.eval (fun a : Option (Fin n) => match a with | none => z | Option.some _ => u)
          (omittedPoly (fun A => (D.traceCount A : ℝ))) =
        ∑ k ∈ Finset.range (n + 1), (D.indepCount k : ℝ) * z ^ k * u ^ (n - k)) := by
  intro n D
  refine ⟨?_, ?_, ?_⟩
  · intro q hq0 hq1 w hw
    dsimp only
    rw [deltaMatroidPoly_eq_direct]
    exact deltaMatroid_weighted_lorentzian D hq0 hq1 hw
  · rw [deltaMatroidPoly_eq_direct]
    exact deltaMatroidPoly_zero_one D
  · intro z u
    rw [← deltaMatroidPoly_zero_one D]
    exact deltaMatroidPoly_eval_bivariate D z u

/-- Corollary 1.1: Unconditional resolution of all three parts of Larson's Conjecture 1.5
for arbitrary delta-matroids and multimatroids, together with weighted ultra-log-concavity
for all `q ∈ [0, 1]` and `w ≥ 0`, and sharp equality characterizations for single-feasible-set
and full-cube delta-matroids. -/
theorem larson_conjecture_delta_and_multimatroid :
    (∀ {n : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] (M : Multimatroid n Ω)
      {q : ℝ}, 0 ≤ q → q ≤ 1 → ∀ {w : Ω → ℝ}, (∀ s, 0 ≤ w s) →
      ∀ {k : ℕ}, 1 ≤ k → k ≤ n - 1 →
        (k : ℝ) * ((n - k : ℕ) : ℝ) * (multimatroidAK M q w k) ^ 2 ≥
          ((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) *
            multimatroidAK M q w (k - 1) * multimatroidAK M q w (k + 1)) ∧
    (∀ {n : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] (M : Multimatroid n Ω)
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
        (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * a (k + 1) * a (k - 1) ∧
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
          (k + 1) * (n - k + 1) * D.indepCount (k - 1) * D.indepCount (k + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ M _ hq0 hq1 _ hw _ hk1 hkn
    exact multimatroid_weighted_ulc M hq0 hq1 hw hk1 hkn
  · intro _ _ _ _ M _ hk1 hkn
    exact larson_conjecture_multimatroid M hk1 hkn
  · intro _ D _ hk1 hkn
    obtain ⟨h1, h2, h3⟩ := larson_conjecture_all_three D hk1 hkn
    exact ⟨h1, h2, h3, larson_conjecture_nat D hk1 hkn⟩
  · intro _ D h1
    exact larson_equality_singleton D h1
  · intro _ D hfull
    exact larson_equality_full_cube D hfull

/-- Theorem 2: Necessity of omitted-pair variable placement.
(a) For `n ≥ 2`, the fully signed form `F_D` is Lorentzian (equivalently, its Hessian at every
strictly positive point has exactly one positive eigenvalue) iff `D.feasible` is a face of the
Boolean cube `{0, 1}^n`.
(b) There exists an enveloped delta-matroid `D` on `10` elements with independent-set counts
`(1, 20, 178, 922, 3044, 6602, 9470, 8878, 5227, 1754, 256)` whose selected-pair polynomial
`P_D` is not Lorentzian and whose undifferentiated Hessian fails `AtMostOnePosEig` at a
strictly positive point. -/
theorem variable_placement_obstructions :
    (∀ {n : ℕ}, 2 ≤ n → ∀ (D : DeltaMatroid n),
      (IsLorentzian n (signedPoly D) ↔ IsCubeFace D.feasible) ∧
      ((∀ v : Option (SignedElem n) → ℝ, (∀ a, 0 < v a) →
        ExactlyOnePosEig (hessianAt (signedPoly D) v)) ↔ IsCubeFace D.feasible)) ∧
    (∃ D : DeltaMatroid 10,
      (∃ M : FinMatroid (SignedElem 10), IsEnvelopingMatroid D M) ∧
      (D.indepCount 0 = 1 ∧ D.indepCount 1 = 20 ∧ D.indepCount 2 = 178 ∧
        D.indepCount 3 = 922 ∧ D.indepCount 4 = 3044 ∧ D.indepCount 5 = 6602 ∧
        D.indepCount 6 = 9470 ∧ D.indepCount 7 = 8878 ∧ D.indepCount 8 = 5227 ∧
        D.indepCount 9 = 1754 ∧ D.indepCount 10 = 256) ∧
      ¬ IsLorentzian 10 (selectedPoly D) ∧
      (∃ v : Option (Fin 10) → ℝ, (∀ a, 0 < v a) ∧
        ¬ AtMostOnePosEig (hessianAt (selectedPoly D) v))) := by
  refine ⟨fun hn D => signedPoly_lorentzian_iff_cubeFace hn D, ?_⟩
  rcases obstruction10_theorem with ⟨henv, _, hnotL, hv, _⟩
  exact ⟨delta10, henv, delta10_indepCounts, hnotL, hv⟩

/-- Section 5 benchmark four-element examples:
(a) Morales's non-normal delta-matroid (all even subsets of `Fin 4` together with `{3}`)
has independent-set counts `(1, 8, 24, 32, 9)` and admits a 63-basis enveloping matroid.
(b) Duchamp's 9-set delta-matroid on `Fin 4` has independent-set counts `(1, 8, 24, 29, 9)`
and admits neither a sheltering nor an enveloping matroid, and the same holds for every
twist of Duchamp's delta-matroid. -/
theorem morales_enveloped_and_duchamp_nonsheltered :
    (∀ D : DeltaMatroid 4,
      D.feasible = Finset.univ.filter (fun X : Finset (Fin 4) => Even X.card ∨ X = {3}) →
      (D.indepCount 0 = 1 ∧ D.indepCount 1 = 8 ∧ D.indepCount 2 = 24 ∧
        D.indepCount 3 = 32 ∧ D.indepCount 4 = 9) ∧
      ∃ M : FinMatroid (SignedElem 4),
        IsEnvelopingMatroid D M ∧ (Finset.univ.filter M.IsBasis).card = 63) ∧
    (∀ D : DeltaMatroid 4,
      D.feasible = {∅, {3}, {1, 2}, {0, 2}, {0, 1}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2, 3}} →
      (D.indepCount 0 = 1 ∧ D.indepCount 1 = 8 ∧ D.indepCount 2 = 24 ∧
        D.indepCount 3 = 29 ∧ D.indepCount 4 = 9) ∧
      (¬ ∃ M : FinMatroid (SignedElem 4), IsShelteringMatroid D M) ∧
      (¬ ∃ M : FinMatroid (SignedElem 4), IsEnvelopingMatroid D M) ∧
      (∀ T : Finset (Fin 4), ∀ D₁ : DeltaMatroid 4,
        D₁.feasible = D.feasible.image (fun X => symmDiff X T) →
        (¬ ∃ M : FinMatroid (SignedElem 4), IsShelteringMatroid D₁ M) ∧
        (¬ ∃ M : FinMatroid (SignedElem 4), IsEnvelopingMatroid D₁ M))) := by
  refine ⟨?_, ?_⟩
  · intro D hF
    have hEq : D = morales := by
      cases D
      dsimp only at hF
      subst hF
      rfl
    subst hEq
    refine ⟨morales_indepCount, moralesEnvMatroid, morales_is_enveloped.2, ?_⟩
    have hfilt : Finset.univ.filter moralesEnvMatroid.IsBasis = evenPlusOddBases morales := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold moralesEnvMatroid evenPlusOddEnvMatroid
      exact FinMatroid.ofBases_isBasis_iff _ _ _ B
    rw [hfilt]
    exact morales_is_enveloped.1
  · intro D hF
    have hEq : D = duchamp := by
      cases D
      dsimp only at hF
      subst hF
      rfl
    subst hEq
    refine ⟨duchamp_indepCount, duchamp_not_sheltered, duchamp_not_enveloped, ?_⟩
    intro T D₁ hF₁
    have hEq₁ : D₁ = duchamp.twist T := by
      cases D₁
      dsimp only at hF₁
      subst hF₁
      rfl
    subst hEq₁
    exact duchamp_twist_not_sheltered T

#print axioms multimatroid_weighted_lorentzian_thm
#print axioms delta_matroid_weighted_lorentzian_thm
#print axioms larson_conjecture_delta_and_multimatroid
#print axioms variable_placement_obstructions
#print axioms morales_enveloped_and_duchamp_nonsheltered
