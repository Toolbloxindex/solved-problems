module

public import AhmedShiuCycle.Model

/-!
# Jacobian Nullvectors, Leak-Interlacing Necessity, and Theorem 1.1(b)

This module proves:
1. `genericallyLocallyIdentifiable_imp_isLeakInterlacing`: generic local identifiability of a
   1-input, 1-output directed-cycle model implies the combinatorial `IsLeakInterlacing` condition
   (via 2- and 4-column scaling nullvectors and the row/column dimension bound at `p = n`).
2. `mulVec_eq_zero_of_exitRate_cancel`: a unified criterion showing that any vector `v`
   cancelling the directional derivatives of exit rates at a matched pair `(a, b)` together with
   the cycle and path products lies in `ker J(θ)`.
3. Explicit division-free nullvectors for `H_{a,l}`:
   - constant 2-column boundary nullvector at `k_{a+1,a} = 0`;
   - 3-column polynomial nullvector for `l < p`;
   - 4-column polynomial nullvector for `l = p` using an upstream leak `q ∈ Leak ∩ [p-1]`.
4. `theorem_1_1_b`: complete positive resolution of Conjecture 4.6 whenever `Leak ∩ [p-1]` is
   nonempty.
-/

@[expose] public section

namespace AhmedShiuCycle

open scoped BigOperators Matrix

section DirDeriv

variable {n : ℕ} {Leak : Finset (Fin n)}

/-- Real directional derivative of `P ∈ ℤ[θ]` at `θ` along vector `v`. -/
noncomputable def dirDeriv (θ : Param n Leak) (v : ParamIdx n Leak → ℝ)
    (P : MvPolynomial (ParamIdx n Leak) ℤ) : ℝ :=
  ∑ c : ParamIdx n Leak, MvPolynomial.aeval θ (MvPolynomial.pderiv c P) * v c

theorem mulVec_jacobian_apply (p : ℕ) (θ : Param n Leak) (v : ParamIdx n Leak → ℝ)
    (r : CoeffIdx n p) :
    (jacobian n p Leak θ).mulVec v r = dirDeriv θ v (coeffPoly n p Leak r) := by
  rfl

theorem dirDeriv_sub (θ : Param n Leak) (v : ParamIdx n Leak → ℝ)
    (P Q : MvPolynomial (ParamIdx n Leak) ℤ) :
    dirDeriv θ v (P - Q) = dirDeriv θ v P - dirDeriv θ v Q := by
  unfold dirDeriv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_sub, map_sub, sub_mul]

theorem dirDeriv_mul (θ : Param n Leak) (v : ParamIdx n Leak → ℝ)
    (P Q : MvPolynomial (ParamIdx n Leak) ℤ) :
    dirDeriv θ v (P * Q) =
      dirDeriv θ v P * MvPolynomial.aeval θ Q + MvPolynomial.aeval θ P * dirDeriv θ v Q := by
  unfold dirDeriv
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

theorem dirDeriv_X (θ : Param n Leak) (v : ParamIdx n Leak → ℝ) (c : ParamIdx n Leak) :
    dirDeriv θ v (MvPolynomial.X c) = v c := by
  unfold dirDeriv
  have hterm : ∀ d : ParamIdx n Leak,
      MvPolynomial.aeval θ (MvPolynomial.pderiv d (MvPolynomial.X c :
        MvPolynomial (ParamIdx n Leak) ℤ)) * v d =
      if d = c then v d else 0 := by
    intro d
    by_cases hdc : d = c
    · subst hdc; simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X, hdc]
  rw [Finset.sum_congr rfl (fun d _ => hterm d), Finset.sum_ite_eq']
  simp

theorem dirDeriv_add (θ : Param n Leak) (v : ParamIdx n Leak → ℝ)
    (P Q : MvPolynomial (ParamIdx n Leak) ℤ) :
    dirDeriv θ v (P + Q) = dirDeriv θ v P + dirDeriv θ v Q := by
  unfold dirDeriv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_add, map_add, add_mul]

theorem dirDeriv_exitRatePoly (θ : Param n Leak) (v : ParamIdx n Leak → ℝ) (i : Fin n) :
    dirDeriv θ v (exitRatePoly n Leak i) =
      if h : i ∈ Leak then v (Sum.inl i) + v (Sum.inr ⟨i, h⟩) else v (Sum.inl i) := by
  unfold exitRatePoly
  split_ifs with h
  · rw [dirDeriv_add, dirDeriv_X, dirDeriv_X]
  · exact dirDeriv_X θ v (Sum.inl i)

theorem dirDeriv_esymmOf_zero (θ : Param n Leak) (v : ParamIdx n Leak → ℝ) (s : Finset (Fin n)) :
    dirDeriv θ v (esymmOf s (exitRatePoly n Leak) 0) = 0 := by
  unfold dirDeriv
  simp

theorem dirDeriv_esymmOf_succ (θ : Param n Leak) (v : ParamIdx n Leak → ℝ)
    (s : Finset (Fin n)) (k : ℕ) :
    dirDeriv θ v (esymmOf s (exitRatePoly n Leak) (k + 1)) =
      ∑ i ∈ s, dirDeriv θ v (exitRatePoly n Leak i) *
        MvPolynomial.aeval θ (esymmOf (s.erase i) (exitRatePoly n Leak) k) := by
  unfold dirDeriv
  calc
    ∑ c : ParamIdx n Leak,
        MvPolynomial.aeval θ (MvPolynomial.pderiv c (esymmOf s (exitRatePoly n Leak) (k + 1))) * v c
      = ∑ c : ParamIdx n Leak,
          ∑ i ∈ s,
            (MvPolynomial.aeval θ (MvPolynomial.pderiv c (exitRatePoly n Leak i)) * v c) *
              MvPolynomial.aeval θ (esymmOf (s.erase i) (exitRatePoly n Leak) k) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [pderiv_esymmOf, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul]
        ring
    _ = ∑ i ∈ s,
          ∑ c : ParamIdx n Leak,
            (MvPolynomial.aeval θ (MvPolynomial.pderiv c (exitRatePoly n Leak i)) * v c) *
              MvPolynomial.aeval θ (esymmOf (s.erase i) (exitRatePoly n Leak) k) :=
        Finset.sum_comm
    _ = ∑ i ∈ s,
          (∑ c : ParamIdx n Leak,
            MvPolynomial.aeval θ (MvPolynomial.pderiv c (exitRatePoly n Leak i)) * v c) *
            MvPolynomial.aeval θ (esymmOf (s.erase i) (exitRatePoly n Leak) k) := by
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]

theorem dirDeriv_prod_X_inl (θ : Param n Leak) (v : ParamIdx n Leak → ℝ) (s : Finset (Fin n)) :
    dirDeriv θ v (∏ i ∈ s, (MvPolynomial.X (Sum.inl i) : MvPolynomial (ParamIdx n Leak) ℤ)) =
      ∑ i ∈ s, v (Sum.inl i) * ∏ j ∈ s.erase i, θ (Sum.inl j) := by
  unfold dirDeriv
  calc
    ∑ c : ParamIdx n Leak,
        MvPolynomial.aeval θ (MvPolynomial.pderiv c (∏ i ∈ s, MvPolynomial.X (Sum.inl i))) * v c
      = ∑ c : ParamIdx n Leak,
          ∑ i ∈ s,
            (MvPolynomial.aeval θ (MvPolynomial.pderiv c (MvPolynomial.X (Sum.inl i))) * v c) *
              ∏ j ∈ s.erase i, θ (Sum.inl j) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [pderiv_prod, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_prod]
        simp only [MvPolynomial.aeval_X]
        ring
    _ = ∑ i ∈ s,
          ∑ c : ParamIdx n Leak,
            (MvPolynomial.aeval θ (MvPolynomial.pderiv c (MvPolynomial.X (Sum.inl i))) * v c) *
              ∏ j ∈ s.erase i, θ (Sum.inl j) :=
        Finset.sum_comm
    _ = ∑ i ∈ s,
          dirDeriv θ v (MvPolynomial.X (Sum.inl i)) * ∏ j ∈ s.erase i, θ (Sum.inl j) := by
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul]; rfl
    _ = ∑ i ∈ s, v (Sum.inl i) * ∏ j ∈ s.erase i, θ (Sum.inl j) := by
        refine Finset.sum_congr rfl fun i _ => by rw [dirDeriv_X]

/-- Unified Jacobian nullvector criterion: if `v` annihilates all exit-rate derivatives outside a
pair `{a, b}` with `d_a(θ) = d_b(θ)` where `D_v(d_a) + D_v(d_b) = 0`, annihilates all return-arc
exit-rate derivatives, and annihilates both the cycle product `∏ k` and path product `κ`, then
`J(θ) v = 0`. -/
theorem mulVec_eq_zero_of_exitRate_cancel {p : ℕ} (hn : 1 ≤ n)
    (θ : Param n Leak) (v : ParamIdx n Leak → ℝ)
    (a b : Fin n) (hab : a ≠ b)
    (h_eq : MvPolynomial.aeval θ (exitRatePoly n Leak a) =
            MvPolynomial.aeval θ (exitRatePoly n Leak b))
    (h_other : ∀ i : Fin n, i ≠ a → i ≠ b → dirDeriv θ v (exitRatePoly n Leak i) = 0)
    (h_sum : dirDeriv θ v (exitRatePoly n Leak a) + dirDeriv θ v (exitRatePoly n Leak b) = 0)
    (h_ret : ∀ i : Fin n, p ≤ i.val + 1 → i.val + 1 ≠ p →
      dirDeriv θ v (exitRatePoly n Leak i) = 0)
    (h_cycle : dirDeriv θ v (∏ i : Fin n, MvPolynomial.X (Sum.inl i)) = 0)
    (h_kappa : dirDeriv θ v (kappaPoly n p Leak) = 0) :
    (jacobian n p Leak θ).mulVec v = 0 := by
  have hesymm_univ : ∀ k : ℕ,
      dirDeriv θ v (esymmOf Finset.univ (exitRatePoly n Leak) (k + 1)) = 0 := by
    intro k
    rw [dirDeriv_esymmOf_succ]
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin n)))]
    · rw [Finset.sum_pair hab]
      have herase :
          MvPolynomial.aeval θ (esymmOf (Finset.univ.erase a) (exitRatePoly n Leak) k) =
          MvPolynomial.aeval θ (esymmOf (Finset.univ.erase b) (exitRatePoly n Leak) k) := by
        change (MvPolynomial.aeval θ).toRingHom (esymmOf (Finset.univ.erase a) _ k) =
          (MvPolynomial.aeval θ).toRingHom (esymmOf (Finset.univ.erase b) _ k)
        rw [map_esymmOf, map_esymmOf]
        exact esymmOf_erase_eq_of_eq (Finset.mem_univ a) (Finset.mem_univ b)
          (fun i => MvPolynomial.aeval θ (exitRatePoly n Leak i)) h_eq k
      rw [herase, ← add_mul, h_sum, zero_mul]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [h_other i hi.1 hi.2, zero_mul]
  ext idx
  rw [mulVec_jacobian_apply, Pi.zero_apply]
  cases idx with
  | inl r =>
      dsimp only [coeffPoly]
      split_ifs
      · exact hesymm_univ r.val
      · rw [dirDeriv_sub, h_cycle, sub_zero]
        have h := hesymm_univ (n - 1)
        rwa [show n - 1 + 1 = n by omega] at h
  | inr s =>
      dsimp only [coeffPoly]
      rw [dirDeriv_mul, h_kappa, mul_zero, add_zero]
      have hret_esymm :
          dirDeriv θ v
            (esymmOf (Finset.univ.filter (fun i : Fin n => p ≤ i.val + 1 ∧ i.val + 1 ≠ p))
              (exitRatePoly n Leak) s.val) = 0 := by
        cases hs : s.val with
        | zero => exact dirDeriv_esymmOf_zero θ v _
        | succ m =>
            rw [dirDeriv_esymmOf_succ]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hcond := (Finset.mem_filter.mp hi).2
            rw [h_ret i hcond.1 hcond.2, zero_mul]
      rw [hret_esymm, zero_mul]

/-- Simpler specialization when `D_v(d_i) = 0` for every compartment `i : Fin n`. -/
theorem mulVec_eq_zero_of_all_exitRate_zero {p : ℕ} (_hn : 1 ≤ n)
    (θ : Param n Leak) (v : ParamIdx n Leak → ℝ)
    (h_all : ∀ i : Fin n, dirDeriv θ v (exitRatePoly n Leak i) = 0)
    (h_cycle : dirDeriv θ v (∏ i : Fin n, MvPolynomial.X (Sum.inl i)) = 0)
    (h_kappa : dirDeriv θ v (kappaPoly n p Leak) = 0) :
    (jacobian n p Leak θ).mulVec v = 0 := by
  ext idx
  rw [mulVec_jacobian_apply, Pi.zero_apply]
  have hesymm : ∀ (s : Finset (Fin n)) (k : ℕ),
      dirDeriv θ v (esymmOf s (exitRatePoly n Leak) k) = 0 := by
    intro s k
    cases k with
    | zero => exact dirDeriv_esymmOf_zero θ v s
    | succ m =>
        rw [dirDeriv_esymmOf_succ]
        exact Finset.sum_eq_zero fun i _ => by rw [h_all i, zero_mul]
  cases idx with
  | inl r =>
      dsimp only [coeffPoly]
      split_ifs
      · exact hesymm Finset.univ (r.val + 1)
      · rw [dirDeriv_sub, hesymm Finset.univ n, h_cycle, sub_self]
  | inr s =>
      dsimp only [coeffPoly]
      rw [dirDeriv_mul, hesymm _ s.val, h_kappa, zero_mul, mul_zero, add_zero]

end DirDeriv

section GLIImpliesInterlacing

/-- Pair-difference scaling vector supported on two distinct leaky compartments `q₁, q₂ ∈ Leak`:
if `k_{q₁} = 0`, uses the 2-column vector `e_{inl q₂} - e_{inr q₂}`; otherwise uses the 4-column
vector `k_{q₁}(e_{inl q₁} - e_{inr q₁}) - k_{q₂}(e_{inl q₂} - e_{inr q₂})`. -/
private theorem exists_nullvec_of_two_leaks_same_arc {n p : ℕ} (hn : 1 ≤ n)
    (Leak : Finset (Fin n)) (θ : Param n Leak)
    (q₁ q₂ : Fin n) (hq₁ : q₁ ∈ Leak) (hq₂ : q₂ ∈ Leak) (hne : q₁ ≠ q₂)
    (harc : (q₁.val + 1 < p ∧ q₂.val + 1 < p) ∨ (p ≤ q₁.val + 1 ∧ p ≤ q₂.val + 1)) :
    ∃ v : ParamIdx n Leak → ℝ, v ≠ 0 ∧ (jacobian n p Leak θ).mulVec v = 0 := by
  let s₁ : {x : Fin n // x ∈ Leak} := ⟨q₁, hq₁⟩
  let s₂ : {x : Fin n // x ∈ Leak} := ⟨q₂, hq₂⟩
  have hsne : s₁ ≠ s₂ := fun h => hne (congrArg Subtype.val h)
  by_cases h0 : θ (Sum.inl q₁) = 0
  · let v : ParamIdx n Leak → ℝ :=
      Pi.single (Sum.inl q₂) (1 : ℝ) - Pi.single (Sum.inr s₂) (1 : ℝ)
    refine ⟨v, ?_, ?_⟩
    · intro hv
      have hval := congrFun hv (Sum.inl q₂)
      simp [v] at hval
    · apply mulVec_eq_zero_of_all_exitRate_zero hn θ v
      · intro i
        rw [dirDeriv_exitRatePoly]
        split_ifs with hi
        · by_cases hiq : i = q₂
          · subst hiq
            have hsub : (⟨i, hi⟩ : {x : Fin n // x ∈ Leak}) = s₂ := Subtype.ext rfl
            simp [v, hsub]
          · have hsub : (⟨i, hi⟩ : {x : Fin n // x ∈ Leak}) ≠ s₂ :=
              fun h => hiq (congrArg Subtype.val h)
            simp [v, Pi.single_eq_of_ne, hiq, hsub]
        · have hiq : i ≠ q₂ := fun h => hi (h ▸ hq₂)
          simp [v, Pi.single_eq_of_ne, hiq]
      · rw [dirDeriv_prod_X_inl]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hiq : i = q₂
        · subst hiq
          have hmem : q₁ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
          rw [Finset.prod_eq_zero hmem h0, mul_zero]
        · simp [v, Pi.single_eq_of_ne, hiq]
      · unfold kappaPoly
        rw [dirDeriv_prod_X_inl]
        refine Finset.sum_eq_zero fun i hi => ?_
        by_cases hiq : i = q₂
        · subst hiq
          rcases harc with ⟨h1, _⟩ | ⟨_, h2⟩
          · have hmem : q₁ ∈ (Finset.univ.filter (fun j : Fin n => j.val + 1 < p)).erase i :=
              Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
            rw [Finset.prod_eq_zero hmem h0, mul_zero]
          · exfalso
            have hlt : i.val + 1 < p := (Finset.mem_filter.mp hi).2
            omega
        · simp [v, Pi.single_eq_of_ne, hiq]
  · let v : ParamIdx n Leak → ℝ :=
      θ (Sum.inl q₁) • (Pi.single (Sum.inl q₁) (1 : ℝ) - Pi.single (Sum.inr s₁) (1 : ℝ)) -
      θ (Sum.inl q₂) • (Pi.single (Sum.inl q₂) (1 : ℝ) - Pi.single (Sum.inr s₂) (1 : ℝ))
    refine ⟨v, ?_, ?_⟩
    · intro hv
      have hval := congrFun hv (Sum.inl q₁)
      simp [v, Pi.single_eq_of_ne, hne] at hval
      exact h0 hval
    · apply mulVec_eq_zero_of_all_exitRate_zero hn θ v
      · intro i
        rw [dirDeriv_exitRatePoly]
        split_ifs with hi
        · by_cases hi1 : i = q₁
          · subst hi1
            have hsub1 : (⟨i, hi⟩ : {x : Fin n // x ∈ Leak}) = s₁ := Subtype.ext rfl
            simp [v, hsub1, Pi.single_eq_of_ne, hne, hsne]
          · by_cases hi2 : i = q₂
            · subst hi2
              have hsub2 : (⟨i, hi⟩ : {x : Fin n // x ∈ Leak}) = s₂ := Subtype.ext rfl
              simp [v, hsub2, Pi.single_eq_of_ne, hi1, hsne.symm]
            · have hsub1 : (⟨i, hi⟩ : {x : Fin n // x ∈ Leak}) ≠ s₁ :=
                fun h => hi1 (congrArg Subtype.val h)
              have hsub2 : (⟨i, hi⟩ : {x : Fin n // x ∈ Leak}) ≠ s₂ :=
                fun h => hi2 (congrArg Subtype.val h)
              simp [v, hsub1, hsub2, Pi.single_eq_of_ne, hi1, hi2]
        · have hi1 : i ≠ q₁ := fun h => hi (h ▸ hq₁)
          have hi2 : i ≠ q₂ := fun h => hi (h ▸ hq₂)
          simp [v, Pi.single_eq_of_ne, hi1, hi2]
      · rw [dirDeriv_prod_X_inl]
        rw [← Finset.sum_subset (Finset.subset_univ ({q₁, q₂} : Finset (Fin n)))]
        · rw [Finset.sum_pair hne]
          have hv1 : v (Sum.inl q₁) = θ (Sum.inl q₁) := by
            simp [v, Pi.single_eq_of_ne, hne]
          have hv2 : v (Sum.inl q₂) = -θ (Sum.inl q₂) := by
            simp [v, Pi.single_eq_of_ne, hne.symm]
          rw [hv1, hv2,
            Finset.mul_prod_erase Finset.univ (fun j => θ (Sum.inl j)) (Finset.mem_univ q₁),
            neg_mul,
            Finset.mul_prod_erase Finset.univ (fun j => θ (Sum.inl j)) (Finset.mem_univ q₂),
            add_neg_cancel]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [v, Pi.single_eq_of_ne, hi.1, hi.2]
      · unfold kappaPoly
        rw [dirDeriv_prod_X_inl]
        rcases harc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · set S := Finset.univ.filter (fun j : Fin n => j.val + 1 < p)
          have hq1S : q₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          have hq2S : q₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
          have hsub : ({q₁, q₂} : Finset (Fin n)) ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair hne]
            have hv1 : v (Sum.inl q₁) = θ (Sum.inl q₁) := by
              simp [v, Pi.single_eq_of_ne, hne]
            have hv2 : v (Sum.inl q₂) = -θ (Sum.inl q₂) := by
              simp [v, Pi.single_eq_of_ne, hne.symm]
            rw [hv1, hv2, Finset.mul_prod_erase S (fun j => θ (Sum.inl j)) hq1S,
              neg_mul, Finset.mul_prod_erase S (fun j => θ (Sum.inl j)) hq2S, add_neg_cancel]
          · intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [v, Pi.single_eq_of_ne, hi.1, hi.2]
        · refine Finset.sum_eq_zero fun i hi => ?_
          have hlt : i.val + 1 < p := (Finset.mem_filter.mp hi).2
          have hi1 : i ≠ q₁ := fun h => by subst h; omega
          have hi2 : i ≠ q₂ := fun h => by subst h; omega
          simp [v, Pi.single_eq_of_ne, hi1, hi2]

/-- Anti-loophole Bridge 4: Any generically locally identifiable 1-input, 1-output directed-cycle
model necessarily satisfies the combinatorial `IsLeakInterlacing` condition. -/
theorem genericallyLocallyIdentifiable_imp_isLeakInterlacing
    {n p : ℕ} (hn : 1 ≤ n) (Leak : Finset (Fin n))
    (hGLI : GenericallyLocallyIdentifiable n p Leak) :
    IsLeakInterlacing n p Leak := by
  rcases hGLI with ⟨θ, hrank⟩
  have hnotS : θ ∉ SingularLocus n p Leak := by
    simp [SingularLocus, hrank]
  refine ⟨?_, ?_, ?_⟩
  · by_contra hgt
    have hcard : 1 < (Leak.filter (fun i : Fin n => i.val + 1 < p)).card := Nat.lt_of_not_le hgt
    rcases Finset.one_lt_card.mp hcard with ⟨q₁, hq₁, q₂, hq₂, hne⟩
    have h1 := Finset.mem_filter.mp hq₁
    have h2 := Finset.mem_filter.mp hq₂
    have hnull := exists_nullvec_of_two_leaks_same_arc hn Leak θ q₁ q₂ h1.1 h2.1 hne
      (Or.inl ⟨h1.2, h2.2⟩)
    exact hnotS ((mem_singularLocus_iff_exists_nullvec n p Leak θ).mpr hnull)
  · by_contra hgt
    have hcard : 1 < (Leak.filter (fun i : Fin n => p ≤ i.val + 1)).card := Nat.lt_of_not_le hgt
    rcases Finset.one_lt_card.mp hcard with ⟨r₁, hr₁, r₂, hr₂, hne⟩
    have h1 := Finset.mem_filter.mp hr₁
    have h2 := Finset.mem_filter.mp hr₂
    have hnull := exists_nullvec_of_two_leaks_same_arc hn Leak θ r₁ r₂ h1.1 h2.1 hne
      (Or.inr ⟨h1.2, h2.2⟩)
    exact hnotS ((mem_singularLocus_iff_exists_nullvec n p Leak θ).mpr hnull)
  · intro hpn
    rcases hpn with rfl
    have hle : (jacobian p p Leak θ).rank ≤ Fintype.card (CoeffIdx p p) := by
      have h := Submodule.finrank_le (LinearMap.range (jacobian p p Leak θ).mulVecLin)
      rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi] at h
      exact h
    rw [hrank] at hle
    simp only [ParamIdx, CoeffIdx, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
      Nat.sub_self, zero_add] at hle
    omega

end GLIImpliesInterlacing

section PositiveNullvectors

/-- Constant 2-column boundary nullvector `u = e_{inl l} - e_{inr l}` at `k_{a+1,a} = 0`,
valid uniformly for both `l < p` and `l = p`. -/
theorem boundary_nullvector_at_zero {n p : ℕ} (hn : 1 ≤ n)
    (Leak : Finset (Fin n)) (a : Fin n) (ha : a.val + 1 < p) (ha_not : a ∉ Leak)
    (l : {x : Fin n // x ∈ Leak}) (_hl : l.1.val + 1 ≤ p)
    (θ : Param n Leak) (hzero : θ (Sum.inl a) = 0) :
    let v : ParamIdx n Leak → ℝ :=
      Pi.single (Sum.inl l.1) (1 : ℝ) - Pi.single (Sum.inr l) (1 : ℝ)
    v ≠ 0 ∧ (jacobian n p Leak θ).mulVec v = 0 := by
  intro v
  have hal : a ≠ l.1 := fun h => ha_not (h ▸ l.2)
  refine ⟨?_, ?_⟩
  · intro hv
    have hval := congrFun hv (Sum.inl l.1)
    simp [v] at hval
  · apply mulVec_eq_zero_of_all_exitRate_zero hn θ v
    · intro i
      rw [dirDeriv_exitRatePoly]
      split_ifs with hi
      · by_cases hil : i = l.1
        · subst hil
          have hsub : (⟨l.1, hi⟩ : {x : Fin n // x ∈ Leak}) = l := Subtype.ext rfl
          simp [v, hsub]
        · have hsub : (⟨i, hi⟩ : {x : Fin n // x ∈ Leak}) ≠ l :=
            fun h => hil (congrArg Subtype.val h)
          simp [v, Pi.single_eq_of_ne, hil, hsub]
      · have hil : i ≠ l.1 := fun h => hi (h ▸ l.2)
        simp [v, Pi.single_eq_of_ne, hil]
    · rw [dirDeriv_prod_X_inl]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hil : i = l.1
      · subst hil
        have hmem : a ∈ Finset.univ.erase l.1 := Finset.mem_erase.mpr ⟨hal, Finset.mem_univ _⟩
        rw [Finset.prod_eq_zero hmem hzero, mul_zero]
      · simp [v, Pi.single_eq_of_ne, hil]
    · unfold kappaPoly
      rw [dirDeriv_prod_X_inl]
      refine Finset.sum_eq_zero fun i hi => ?_
      by_cases hil : i = l.1
      · subst hil
        have hmem : a ∈ (Finset.univ.filter (fun j : Fin n => j.val + 1 < p)).erase l.1 :=
          Finset.mem_erase.mpr ⟨hal, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
        rw [Finset.prod_eq_zero hmem hzero, mul_zero]
      · simp [v, Pi.single_eq_of_ne, hil]

/-- Explicit 3-column polynomial nullvector on `H_{a,l}` when `l < p` and `k_{a+1,a} ≠ 0`. -/
theorem three_column_nullvector {n p : ℕ} (hn : 1 ≤ n)
    (Leak : Finset (Fin n)) (a : Fin n) (ha : a.val + 1 < p) (ha_not : a ∉ Leak)
    (l : {x : Fin n // x ∈ Leak}) (hl : l.1.val + 1 < p)
    (θ : Param n Leak) (hH : θ ∈ Hyperplane n Leak a l) (hne0 : θ (Sum.inl a) ≠ 0) :
    let v : ParamIdx n Leak → ℝ :=
      θ (Sum.inl a) • Pi.single (Sum.inl a) (1 : ℝ) -
      θ (Sum.inl l.1) • Pi.single (Sum.inl l.1) (1 : ℝ) -
      θ (Sum.inr l) • Pi.single (Sum.inr l) (1 : ℝ)
    v ≠ 0 ∧ (jacobian n p Leak θ).mulVec v = 0 := by
  intro v
  have hal : a ≠ l.1 := fun h => ha_not (h ▸ l.2)
  have hH' : θ (Sum.inl l.1) + θ (Sum.inr l) = θ (Sum.inl a) := hH
  have hva : v (Sum.inl a) = θ (Sum.inl a) := by
    simp [v, Pi.single_eq_of_ne, hal]
  have hvl : v (Sum.inl l.1) = -θ (Sum.inl l.1) := by
    simp [v, Pi.single_eq_of_ne, hal.symm]
  have hvlr : v (Sum.inr l) = -θ (Sum.inr l) := by
    simp [v]
  refine ⟨?_, ?_⟩
  · intro hv
    have hval := congrFun hv (Sum.inl a)
    rw [hva, Pi.zero_apply] at hval
    exact hne0 hval
  · apply mulVec_eq_zero_of_exitRate_cancel hn θ v a l.1 hal
    · simp only [aeval_exitRatePoly, ha_not, ↓reduceDIte, l.2]
      exact hH'.symm
    · intro i hia hil
      rw [dirDeriv_exitRatePoly]
      split_ifs with hi
      · have hsub : (⟨i, hi⟩ : {x : Fin n // x ∈ Leak}) ≠ l :=
          fun h => hil (congrArg Subtype.val h)
        simp [v, Pi.single_eq_of_ne, hia, hil, hsub]
      · simp [v, Pi.single_eq_of_ne, hia, hil]
    · rw [dirDeriv_exitRatePoly, dirDeriv_exitRatePoly]
      simp only [ha_not, ↓reduceDIte, l.2]
      rw [hva, hvl, hvlr]
      linarith
    · intro i hpi _
      have hia : i ≠ a := fun h => by subst h; omega
      have hil : i ≠ l.1 := fun h => by subst h; omega
      rw [dirDeriv_exitRatePoly]
      split_ifs with hi
      · have hsub : (⟨i, hi⟩ : {x : Fin n // x ∈ Leak}) ≠ l :=
          fun h => hil (congrArg Subtype.val h)
        simp [v, Pi.single_eq_of_ne, hia, hil, hsub]
      · simp [v, Pi.single_eq_of_ne, hia, hil]
    · rw [dirDeriv_prod_X_inl]
      rw [← Finset.sum_subset (Finset.subset_univ ({a, l.1} : Finset (Fin n)))]
      · rw [Finset.sum_pair hal, hva, hvl,
          Finset.mul_prod_erase Finset.univ (fun j => θ (Sum.inl j)) (Finset.mem_univ a),
          neg_mul,
          Finset.mul_prod_erase Finset.univ (fun j => θ (Sum.inl j)) (Finset.mem_univ l.1),
          add_neg_cancel]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [v, Pi.single_eq_of_ne, hi.1, hi.2]
    · unfold kappaPoly
      rw [dirDeriv_prod_X_inl]
      set S := Finset.univ.filter (fun j : Fin n => j.val + 1 < p)
      have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      have hlS : l.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
      have hsub : ({a, l.1} : Finset (Fin n)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hal, hva, hvl,
          Finset.mul_prod_erase S (fun j => θ (Sum.inl j)) haS,
          neg_mul, Finset.mul_prod_erase S (fun j => θ (Sum.inl j)) hlS, add_neg_cancel]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [v, Pi.single_eq_of_ne, hi.1, hi.2]

/-- Explicit 4-column polynomial nullvector on `H_{a,p}` when `l = p`, using an upstream leak
`q ∈ Leak ∩ [p-1]` and `k_{a+1,a} ≠ 0`. -/
theorem four_column_nullvector {n p : ℕ} (hn : 1 ≤ n)
    (Leak : Finset (Fin n)) (a : Fin n) (ha : a.val + 1 < p) (ha_not : a ∉ Leak)
    (l : {x : Fin n // x ∈ Leak}) (hl : l.1.val + 1 = p)
    (q : {x : Fin n // x ∈ Leak}) (hq : q.1.val + 1 < p)
    (θ : Param n Leak) (hH : θ ∈ Hyperplane n Leak a l) (hne0 : θ (Sum.inl a) ≠ 0) :
    let v : ParamIdx n Leak → ℝ :=
      θ (Sum.inl a) • (Pi.single (Sum.inl a) (1 : ℝ) - Pi.single (Sum.inr l) (1 : ℝ)) -
      θ (Sum.inl q.1) • (Pi.single (Sum.inl q.1) (1 : ℝ) - Pi.single (Sum.inr q) (1 : ℝ))
    v ≠ 0 ∧ (jacobian n p Leak θ).mulVec v = 0 := by
  intro v
  have hal : a ≠ l.1 := fun h => ha_not (h ▸ l.2)
  have haq : a ≠ q.1 := fun h => ha_not (h ▸ q.2)
  have hql : q.1 ≠ l.1 := fun h => by rw [h] at hq; omega
  have hql_sub : q ≠ l := fun h => hql (congrArg Subtype.val h)
  have hH' : θ (Sum.inl l.1) + θ (Sum.inr l) = θ (Sum.inl a) := hH
  have hva : v (Sum.inl a) = θ (Sum.inl a) := by
    simp [v, Pi.single_eq_of_ne, haq]
  have hvq : v (Sum.inl q.1) = -θ (Sum.inl q.1) := by
    simp [v, Pi.single_eq_of_ne, haq.symm]
  have hvqr : v (Sum.inr q) = θ (Sum.inl q.1) := by
    simp [v, Pi.single_eq_of_ne, hql_sub]
  have hvl : v (Sum.inl l.1) = 0 := by
    simp [v, Pi.single_eq_of_ne, hal.symm, hql.symm]
  have hvlr : v (Sum.inr l) = -θ (Sum.inl a) := by
    simp [v, Pi.single_eq_of_ne, hql_sub.symm]
  refine ⟨?_, ?_⟩
  · intro hv
    have hval := congrFun hv (Sum.inl a)
    rw [hva, Pi.zero_apply] at hval
    exact hne0 hval
  · apply mulVec_eq_zero_of_exitRate_cancel hn θ v a l.1 hal
    · simp only [aeval_exitRatePoly, ha_not, ↓reduceDIte, l.2]
      exact hH'.symm
    · intro i hia hil
      rw [dirDeriv_exitRatePoly]
      split_ifs with hi
      · by_cases hiq : i = q.1
        · subst hiq
          have hsub : (⟨q.1, hi⟩ : {x : Fin n // x ∈ Leak}) = q := Subtype.ext rfl
          rw [hsub, hvq, hvqr, neg_add_cancel]
        · have hsubq : (⟨i, hi⟩ : {x : Fin n // x ∈ Leak}) ≠ q :=
            fun h => hiq (congrArg Subtype.val h)
          have hsubl : (⟨i, hi⟩ : {x : Fin n // x ∈ Leak}) ≠ l :=
            fun h => hil (congrArg Subtype.val h)
          simp [v, Pi.single_eq_of_ne, hia, hiq, hsubq, hsubl]
      · have hiq : i ≠ q.1 := fun h => hi (h ▸ q.2)
        simp [v, Pi.single_eq_of_ne, hia, hiq]
    · rw [dirDeriv_exitRatePoly, dirDeriv_exitRatePoly]
      simp only [ha_not, ↓reduceDIte, l.2]
      rw [hva, hvl, hvlr]
      ring
    · intro i hpi hne_p
      have hia : i ≠ a := fun h => by subst h; omega
      have hiq : i ≠ q.1 := fun h => by subst h; omega
      have hil : i ≠ l.1 := fun h => by subst h; omega
      rw [dirDeriv_exitRatePoly]
      split_ifs with hi
      · have hsubq : (⟨i, hi⟩ : {x : Fin n // x ∈ Leak}) ≠ q :=
          fun h => hiq (congrArg Subtype.val h)
        have hsubl : (⟨i, hi⟩ : {x : Fin n // x ∈ Leak}) ≠ l :=
          fun h => hil (congrArg Subtype.val h)
        simp [v, Pi.single_eq_of_ne, hia, hiq, hsubq, hsubl]
      · simp [v, Pi.single_eq_of_ne, hia, hiq]
    · rw [dirDeriv_prod_X_inl]
      rw [← Finset.sum_subset (Finset.subset_univ ({a, q.1} : Finset (Fin n)))]
      · rw [Finset.sum_pair haq, hva, hvq,
          Finset.mul_prod_erase Finset.univ (fun j => θ (Sum.inl j)) (Finset.mem_univ a),
          neg_mul,
          Finset.mul_prod_erase Finset.univ (fun j => θ (Sum.inl j)) (Finset.mem_univ q.1),
          add_neg_cancel]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [v, Pi.single_eq_of_ne, hi.1, hi.2]
    · unfold kappaPoly
      rw [dirDeriv_prod_X_inl]
      set S := Finset.univ.filter (fun j : Fin n => j.val + 1 < p)
      have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      have hqS : q.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
      have hsub : ({a, q.1} : Finset (Fin n)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair haq, hva, hvq,
          Finset.mul_prod_erase S (fun j => θ (Sum.inl j)) haS,
          neg_mul, Finset.mul_prod_erase S (fun j => θ (Sum.inl j)) hqS, add_neg_cancel]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [v, Pi.single_eq_of_ne, hi.1, hi.2]

/-- Theorem 1.1(b): Complete positive resolution of Conjecture 4.6 whenever `Leak ∩ [p-1]` is
nonempty. Every predicted hyperplane `H_{a,l}` (`a ∈ [p-1] \ Leak`, `l ∈ Leak ∩ [p]`) is
contained in `SingularLocus n p Leak`. -/
theorem theorem_1_1_b (n p : ℕ) (hn : 3 ≤ n) (_hp1 : 1 ≤ p) (_hpn : p ≤ n)
    (Leak : Finset (Fin n))
    (hUp : (Leak.filter (fun i : Fin n => i.val + 1 < p)).Nonempty)
    (a : Fin n) (ha : a.val + 1 < p) (ha_not : a ∉ Leak)
    (l : {x : Fin n // x ∈ Leak}) (hl : l.1.val + 1 ≤ p) :
    Hyperplane n Leak a l ⊆ SingularLocus n p Leak := by
  intro θ hH
  rw [mem_singularLocus_iff_exists_nullvec]
  by_cases h0 : θ (Sum.inl a) = 0
  · exact ⟨_, boundary_nullvector_at_zero (by omega) Leak a ha ha_not l hl θ h0⟩
  · by_cases hlt : l.1.val + 1 < p
    · exact ⟨_, three_column_nullvector (by omega) Leak a ha ha_not l hlt θ hH h0⟩
    · have heq : l.1.val + 1 = p := by omega
      rcases hUp with ⟨q, hq⟩
      have hq' := Finset.mem_filter.mp hq
      exact ⟨_, four_column_nullvector (by omega) Leak a ha ha_not l heq
        ⟨q, hq'.1⟩ hq'.2 θ hH h0⟩

end PositiveNullvectors

end AhmedShiuCycle
