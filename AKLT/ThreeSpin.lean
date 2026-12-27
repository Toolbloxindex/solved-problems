module

public import AKLT.MaximalProjector

/-!
# Three-Spin Hilbert Space, Adjacent Maximal-Spin Projectors `P12` and `P23`, and Coupled Bases

This module:
* Defines operator lifts `lift12` and `lift23` on `ThreeSpinSpace a b c`
* Defines the adjacent maximal-spin projectors `P12 a b c` and `P23 a b c` (Eq. 2), proving
  symmetry, idempotence, and the exact trace `Tr(P12 * P23) = (a + b + 1)(b + c + 1) / (b + 1)`
* Constructs the three-spin total `su(2)` representation `tot3Su2Rep a b c`
* Constructs the isometric Dicke embeddings `embed12` and `embed23`, proves `P12 = embed12 ∘ embed12†`
  and `P23 = embed23 ∘ embed23†`, proves full `su(2)` intertwining, and defines the coupled
  orthonormal bases `u12` and `u23` of `im P12` and `im P23`.
-/

@[expose] public section

namespace AKLT

open scoped InnerProductSpace

/-! ### Operator Lifts on `ThreeSpinSpace a b c` -/

/-- Lift a two-spin operator on sites `(1, 2)` to `ThreeSpinSpace a b c`. -/
noncomputable def lift12 (a b c : ℕ) (A : Module.End ℂ (TwoSpinSpace a b)) :
    Module.End ℂ (ThreeSpinSpace a b c) :=
  (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.constr ℂ
    fun rst =>
      ∑ pq : Fin (a + 1) × Fin (b + 1),
        (A (EuclideanSpace.single (rst.1, rst.2.1) (1 : ℂ))) pq •
          EuclideanSpace.single (pq.1, pq.2, rst.2.2) (1 : ℂ)

/-- Lift a two-spin operator on sites `(2, 3)` to `ThreeSpinSpace a b c`. -/
noncomputable def lift23 (a b c : ℕ) (B : Module.End ℂ (TwoSpinSpace b c)) :
    Module.End ℂ (ThreeSpinSpace a b c) :=
  (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.constr ℂ
    fun rst =>
      ∑ pq : Fin (b + 1) × Fin (c + 1),
        (B (EuclideanSpace.single (rst.2.1, rst.2.2) (1 : ℂ))) pq •
          EuclideanSpace.single (rst.1, pq.1, pq.2) (1 : ℂ)

@[simp]
lemma lift12_apply_single (a b c : ℕ) (A : Module.End ℂ (TwoSpinSpace a b))
    (r : Fin (a + 1)) (s : Fin (b + 1)) (t : Fin (c + 1)) :
    lift12 a b c A (EuclideanSpace.single (r, s, t) (1 : ℂ)) =
      ∑ pq : Fin (a + 1) × Fin (b + 1),
        (A (EuclideanSpace.single (r, s) (1 : ℂ))) pq •
          EuclideanSpace.single (pq.1, pq.2, t) (1 : ℂ) := by
  have h := (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.constr_basis ℂ
    (fun rst : Fin (a + 1) × Fin (b + 1) × Fin (c + 1) =>
      ∑ pq : Fin (a + 1) × Fin (b + 1),
        (A (EuclideanSpace.single (rst.1, rst.2.1) (1 : ℂ))) pq •
          EuclideanSpace.single (pq.1, pq.2, rst.2.2) (1 : ℂ)) (r, s, t)
  simpa only [lift12, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using h

@[simp]
lemma lift23_apply_single (a b c : ℕ) (B : Module.End ℂ (TwoSpinSpace b c))
    (r : Fin (a + 1)) (s : Fin (b + 1)) (t : Fin (c + 1)) :
    lift23 a b c B (EuclideanSpace.single (r, s, t) (1 : ℂ)) =
      ∑ pq : Fin (b + 1) × Fin (c + 1),
        (B (EuclideanSpace.single (s, t) (1 : ℂ))) pq •
          EuclideanSpace.single (r, pq.1, pq.2) (1 : ℂ) := by
  have h := (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.constr_basis ℂ
    (fun rst : Fin (a + 1) × Fin (b + 1) × Fin (c + 1) =>
      ∑ pq : Fin (b + 1) × Fin (c + 1),
        (B (EuclideanSpace.single (rst.2.1, rst.2.2) (1 : ℂ))) pq •
          EuclideanSpace.single (rst.1, pq.1, pq.2) (1 : ℂ)) (r, s, t)
  simpa only [lift23, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using h

lemma lift12_coord (a b c : ℕ) (A : Module.End ℂ (TwoSpinSpace a b))
    (r r' : Fin (a + 1)) (s s' : Fin (b + 1)) (t t' : Fin (c + 1)) :
    (lift12 a b c A (EuclideanSpace.single (r, s, t) (1 : ℂ))) (r', s', t') =
      if t' = t then (A (EuclideanSpace.single (r, s) (1 : ℂ))) (r', s') else 0 := by
  rw [← EuclideanSpace.basisFun_inner (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ _ (r', s', t'),
    lift12_apply_single, inner_sum]
  by_cases ht : t' = t
  · subst ht
    rw [ite_eq_left rfl, Finset.sum_eq_single (r', s')]
    · rw [inner_smul_right, EuclideanSpace.basisFun_inner]
      simp
    · rintro ⟨p, q⟩ _ hne
      rw [inner_smul_right, EuclideanSpace.basisFun_inner]
      have hne3 : (r', s', t') ≠ (p, q, t') := fun h => hne (Prod.ext
        (congrArg Prod.fst h).symm (congrArg (fun x => x.2.1) h).symm)
      simp [hne3]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right ht]
    refine Finset.sum_eq_zero fun ⟨p, q⟩ _ => ?_
    rw [inner_smul_right, EuclideanSpace.basisFun_inner]
    have hne3 : (r', s', t') ≠ (p, q, t) := fun h => ht (congrArg (fun x => x.2.2) h)
    simp [hne3]

lemma lift23_coord (a b c : ℕ) (B : Module.End ℂ (TwoSpinSpace b c))
    (r r' : Fin (a + 1)) (s s' : Fin (b + 1)) (t t' : Fin (c + 1)) :
    (lift23 a b c B (EuclideanSpace.single (r, s, t) (1 : ℂ))) (r', s', t') =
      if r' = r then (B (EuclideanSpace.single (s, t) (1 : ℂ))) (s', t') else 0 := by
  rw [← EuclideanSpace.basisFun_inner (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ _ (r', s', t'),
    lift23_apply_single, inner_sum]
  by_cases hr : r' = r
  · subst hr
    rw [ite_eq_left rfl, Finset.sum_eq_single (s', t')]
    · rw [inner_smul_right, EuclideanSpace.basisFun_inner]
      simp
    · rintro ⟨p, q⟩ _ hne
      rw [inner_smul_right, EuclideanSpace.basisFun_inner]
      have hne3 : (r', s', t') ≠ (r', p, q) := fun h => hne (Prod.ext
        (congrArg (fun x => x.2.1) h).symm (congrArg (fun x => x.2.2) h).symm)
      simp [hne3]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hr]
    refine Finset.sum_eq_zero fun ⟨p, q⟩ _ => ?_
    rw [inner_smul_right, EuclideanSpace.basisFun_inner]
    have hne3 : (r', s', t') ≠ (r, p, q) := fun h => hr (congrArg Prod.fst h)
    simp [hne3]

lemma lift12_add (a b c : ℕ) (A B : Module.End ℂ (TwoSpinSpace a b)) :
    lift12 a b c (A + B) = lift12 a b c A + lift12 a b c B := by
  apply (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.ext
  rintro ⟨r, s, t⟩
  simp [add_smul, Finset.sum_add_distrib]

lemma lift12_sub (a b c : ℕ) (A B : Module.End ℂ (TwoSpinSpace a b)) :
    lift12 a b c (A - B) = lift12 a b c A - lift12 a b c B := by
  apply (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.ext
  rintro ⟨r, s, t⟩
  simp [sub_smul, Finset.sum_sub_distrib]

lemma lift12_neg (a b c : ℕ) (A : Module.End ℂ (TwoSpinSpace a b)) :
    lift12 a b c (-A) = -lift12 a b c A := by
  apply (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.ext
  rintro ⟨r, s, t⟩
  simp

lemma lift12_smul (a b c : ℕ) (α : ℂ) (A : Module.End ℂ (TwoSpinSpace a b)) :
    lift12 a b c (α • A) = α • lift12 a b c A := by
  apply (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.ext
  rintro ⟨r, s, t⟩
  simp [Finset.smul_sum, smul_smul]

lemma lift12_mul (a b c : ℕ) (A B : Module.End ℂ (TwoSpinSpace a b)) :
    lift12 a b c (A * B) = lift12 a b c A * lift12 a b c B := by
  apply (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.ext
  rintro ⟨r, s, t⟩
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    mul_apply_eq_comp, lift12_apply_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun pq' _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hexp : B (EuclideanSpace.single (r, s) (1 : ℂ)) =
      ∑ pq : Fin (a + 1) × Fin (b + 1), (B (EuclideanSpace.single (r, s) (1 : ℂ))) pq •
        EuclideanSpace.single pq (1 : ℂ) := by
    have h := (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1)) ℂ).sum_repr
      (B (EuclideanSpace.single (r, s) (1 : ℂ)))
    simpa [EuclideanSpace.basisFun_apply] using h.symm
  conv_lhs => rw [hexp, map_sum]
  simp [mul_comm]

lemma lift23_add (a b c : ℕ) (A B : Module.End ℂ (TwoSpinSpace b c)) :
    lift23 a b c (A + B) = lift23 a b c A + lift23 a b c B := by
  apply (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.ext
  rintro ⟨r, s, t⟩
  simp [add_smul, Finset.sum_add_distrib]

lemma lift23_sub (a b c : ℕ) (A B : Module.End ℂ (TwoSpinSpace b c)) :
    lift23 a b c (A - B) = lift23 a b c A - lift23 a b c B := by
  apply (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.ext
  rintro ⟨r, s, t⟩
  simp [sub_smul, Finset.sum_sub_distrib]

lemma lift23_neg (a b c : ℕ) (A : Module.End ℂ (TwoSpinSpace b c)) :
    lift23 a b c (-A) = -lift23 a b c A := by
  apply (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.ext
  rintro ⟨r, s, t⟩
  simp

lemma lift23_smul (a b c : ℕ) (α : ℂ) (A : Module.End ℂ (TwoSpinSpace b c)) :
    lift23 a b c (α • A) = α • lift23 a b c A := by
  apply (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.ext
  rintro ⟨r, s, t⟩
  simp [Finset.smul_sum, smul_smul]

lemma lift23_mul (a b c : ℕ) (A B : Module.End ℂ (TwoSpinSpace b c)) :
    lift23 a b c (A * B) = lift23 a b c A * lift23 a b c B := by
  apply (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.ext
  rintro ⟨r, s, t⟩
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    mul_apply_eq_comp, lift23_apply_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun pq' _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hexp : B (EuclideanSpace.single (s, t) (1 : ℂ)) =
      ∑ pq : Fin (b + 1) × Fin (c + 1), (B (EuclideanSpace.single (s, t) (1 : ℂ))) pq •
        EuclideanSpace.single pq (1 : ℂ) := by
    have h := (EuclideanSpace.basisFun (Fin (b + 1) × Fin (c + 1)) ℂ).sum_repr
      (B (EuclideanSpace.single (s, t) (1 : ℂ)))
    simpa [EuclideanSpace.basisFun_apply] using h.symm
  conv_lhs => rw [hexp, map_sum]
  simp [mul_comm]

lemma lift12_adj (a b c : ℕ) {A A' : Module.End ℂ (TwoSpinSpace a b)}
    (hadj : ∀ x y : TwoSpinSpace a b, ⟪A x, y⟫_ℂ = ⟪x, A' y⟫_ℂ) :
    ∀ x y : ThreeSpinSpace a b c, ⟪lift12 a b c A x, y⟫_ℂ = ⟪x, lift12 a b c A' y⟫_ℂ := by
  refine isAdjointPair_of_basis
    (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ)
    (lift12 a b c A) (lift12 a b c A') ?_
  rintro ⟨r, s, t⟩ ⟨r', s', t'⟩
  have hL : ⟪lift12 a b c A (EuclideanSpace.basisFun _ ℂ (r, s, t)),
      EuclideanSpace.basisFun _ ℂ (r', s', t')⟫_ℂ =
      starRingEnd ℂ ((lift12 a b c A (EuclideanSpace.single (r, s, t) (1 : ℂ))) (r', s', t')) := by
    rw [← inner_conj_symm]
    congr 1
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply]
  have hR : ⟪EuclideanSpace.basisFun _ ℂ (r, s, t),
      lift12 a b c A' (EuclideanSpace.basisFun _ ℂ (r', s', t'))⟫_ℂ =
      (lift12 a b c A' (EuclideanSpace.single (r', s', t') (1 : ℂ))) (r, s, t) := by
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply]
  rw [hL, hR, lift12_coord, lift12_coord]
  by_cases ht : t' = t
  · subst ht
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have h1 : starRingEnd ℂ ((A (EuclideanSpace.single (r, s) (1 : ℂ))) (r', s')) =
        ⟪A (EuclideanSpace.single (r, s) (1 : ℂ)), EuclideanSpace.single (r', s') (1 : ℂ)⟫_ℂ := by
      rw [← inner_conj_symm]
      congr 1
      rw [← EuclideanSpace.basisFun_apply (Fin (a + 1) × Fin (b + 1)) ℂ (r', s'),
        EuclideanSpace.basisFun_inner]
    have h2 : (A' (EuclideanSpace.single (r', s') (1 : ℂ))) (r, s) =
        ⟪EuclideanSpace.single (r, s) (1 : ℂ), A' (EuclideanSpace.single (r', s') (1 : ℂ))⟫_ℂ := by
      rw [← EuclideanSpace.basisFun_apply (Fin (a + 1) × Fin (b + 1)) ℂ (r, s),
        EuclideanSpace.basisFun_inner]
    rw [h1, h2]
    exact hadj _ _
  · rw [ite_eq_right ht, ite_eq_right (Ne.symm ht), map_zero]

lemma lift23_adj (a b c : ℕ) {B B' : Module.End ℂ (TwoSpinSpace b c)}
    (hadj : ∀ x y : TwoSpinSpace b c, ⟪B x, y⟫_ℂ = ⟪x, B' y⟫_ℂ) :
    ∀ x y : ThreeSpinSpace a b c, ⟪lift23 a b c B x, y⟫_ℂ = ⟪x, lift23 a b c B' y⟫_ℂ := by
  refine isAdjointPair_of_basis
    (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ)
    (lift23 a b c B) (lift23 a b c B') ?_
  rintro ⟨r, s, t⟩ ⟨r', s', t'⟩
  have hL : ⟪lift23 a b c B (EuclideanSpace.basisFun _ ℂ (r, s, t)),
      EuclideanSpace.basisFun _ ℂ (r', s', t')⟫_ℂ =
      starRingEnd ℂ ((lift23 a b c B (EuclideanSpace.single (r, s, t) (1 : ℂ))) (r', s', t')) := by
    rw [← inner_conj_symm]
    congr 1
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply]
  have hR : ⟪EuclideanSpace.basisFun _ ℂ (r, s, t),
      lift23 a b c B' (EuclideanSpace.basisFun _ ℂ (r', s', t'))⟫_ℂ =
      (lift23 a b c B' (EuclideanSpace.single (r', s', t') (1 : ℂ))) (r, s, t) := by
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply]
  rw [hL, hR, lift23_coord, lift23_coord]
  by_cases hr : r' = r
  · subst hr
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have h1 : starRingEnd ℂ ((B (EuclideanSpace.single (s, t) (1 : ℂ))) (s', t')) =
        ⟪B (EuclideanSpace.single (s, t) (1 : ℂ)), EuclideanSpace.single (s', t') (1 : ℂ)⟫_ℂ := by
      rw [← inner_conj_symm]
      congr 1
      rw [← EuclideanSpace.basisFun_apply (Fin (b + 1) × Fin (c + 1)) ℂ (s', t'),
        EuclideanSpace.basisFun_inner]
    have h2 : (B' (EuclideanSpace.single (s', t') (1 : ℂ))) (s, t) =
        ⟪EuclideanSpace.single (s, t) (1 : ℂ), B' (EuclideanSpace.single (s', t') (1 : ℂ))⟫_ℂ := by
      rw [← EuclideanSpace.basisFun_apply (Fin (b + 1) × Fin (c + 1)) ℂ (s, t),
        EuclideanSpace.basisFun_inner]
    rw [h1, h2]
    exact hadj _ _
  · rw [ite_eq_right hr, ite_eq_right (Ne.symm hr), map_zero]

lemma lift12_liftRight_eq_lift23_liftLeft (a b c : ℕ) (B : Module.End ℂ (SpinSpace b)) :
    lift12 a b c (liftRight a b B) = lift23 a b c (liftLeft b c B) := by
  apply (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.ext
  rintro ⟨r, s, t⟩
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    lift12_apply_single, lift23_apply_single, liftRight_apply_single, liftLeft_apply_single]
  have h1 : ∀ pq : Fin (a + 1) × Fin (b + 1),
      (∑ s' : Fin (b + 1), (B (EuclideanSpace.single s (1 : ℂ))) s' •
        EuclideanSpace.single (r, s') (1 : ℂ)) pq =
      if pq.1 = r then (B (EuclideanSpace.single s (1 : ℂ))) pq.2 else 0 := by
    rintro ⟨p, q⟩
    rw [← EuclideanSpace.basisFun_inner (Fin (a + 1) × Fin (b + 1)) ℂ _ (p, q), inner_sum]
    by_cases hp : p = r
    · subst hp
      rw [ite_eq_left rfl, Finset.sum_eq_single q]
      · rw [inner_smul_right, EuclideanSpace.basisFun_inner]; simp
      · intro s' _ hs'
        rw [inner_smul_right, EuclideanSpace.basisFun_inner]
        have hne : (p, q) ≠ (p, s') := fun h => hs' (congrArg Prod.snd h).symm
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hp]
      refine Finset.sum_eq_zero fun s' _ => ?_
      rw [inner_smul_right, EuclideanSpace.basisFun_inner]
      have hne : (p, q) ≠ (r, s') := fun h => hp (congrArg Prod.fst h)
      simp [hne]
  have h2 : ∀ pq : Fin (b + 1) × Fin (c + 1),
      (∑ s' : Fin (b + 1), (B (EuclideanSpace.single s (1 : ℂ))) s' •
        EuclideanSpace.single (s', t) (1 : ℂ)) pq =
      if pq.2 = t then (B (EuclideanSpace.single s (1 : ℂ))) pq.1 else 0 := by
    rintro ⟨p, q⟩
    rw [← EuclideanSpace.basisFun_inner (Fin (b + 1) × Fin (c + 1)) ℂ _ (p, q), inner_sum]
    by_cases hq : q = t
    · subst hq
      rw [ite_eq_left rfl, Finset.sum_eq_single p]
      · rw [inner_smul_right, EuclideanSpace.basisFun_inner]; simp
      · intro s' _ hs'
        rw [inner_smul_right, EuclideanSpace.basisFun_inner]
        have hne : (p, q) ≠ (s', q) := fun h => hs' (congrArg Prod.fst h).symm
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hq]
      refine Finset.sum_eq_zero fun s' _ => ?_
      rw [inner_smul_right, EuclideanSpace.basisFun_inner]
      have hne : (p, q) ≠ (s', t) := fun h => hq (congrArg Prod.snd h)
      simp [hne]
  simp_rw [h1, h2]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ ht'; simp [ht']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro r' _ hr'; simp [hr']
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma lift12_comm_lift23_right (a b c : ℕ) (A : Module.End ℂ (TwoSpinSpace a b))
    (C : Module.End ℂ (SpinSpace c)) :
    lift12 a b c A * lift23 a b c (liftRight b c C) =
      lift23 a b c (liftRight b c C) * lift12 a b c A := by
  apply (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.ext
  rintro ⟨r, s, t⟩
  have hR_single : ∀ (r0 : Fin (a + 1)) (s0 : Fin (b + 1)) (t0 : Fin (c + 1)),
      lift23 a b c (liftRight b c C) (EuclideanSpace.single (r0, s0, t0) (1 : ℂ)) =
        ∑ t' : Fin (c + 1), (C (EuclideanSpace.single t0 (1 : ℂ))) t' •
          EuclideanSpace.single (r0, s0, t') (1 : ℂ) := by
    intro r0 s0 t0
    rw [lift23_apply_single, Fintype.sum_prod_type, Finset.sum_eq_single s0]
    · refine Finset.sum_congr rfl fun t' _ => ?_
      congr 1
      rw [← EuclideanSpace.basisFun_inner (Fin (b + 1) × Fin (c + 1)) ℂ _ (s0, t'),
        liftRight_apply_single, inner_sum, Finset.sum_eq_single t']
      · rw [inner_smul_right, EuclideanSpace.basisFun_inner]; simp
      · intro u _ hu
        rw [inner_smul_right, EuclideanSpace.basisFun_inner]
        have hne : (s0, t') ≠ (s0, u) := fun h => hu (congrArg Prod.snd h).symm
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun t' _ => ?_
      have h0 : (liftRight b c C (EuclideanSpace.single (s0, t0) (1 : ℂ))) (s', t') = 0 := by
        rw [← EuclideanSpace.basisFun_inner (Fin (b + 1) × Fin (c + 1)) ℂ _ (s', t'),
          liftRight_apply_single, inner_sum]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [inner_smul_right, EuclideanSpace.basisFun_inner]
        have hne : (s', t') ≠ (s0, u) := fun h => hs' (congrArg Prod.fst h)
        simp [hne]
      rw [h0, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, mul_apply_eq_comp,
    hR_single, lift12_apply_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun pq _ => ?_
  rw [mul_comm]

/-! ### Manuscript Eq. (2): Adjacent Maximal-Spin Projectors `P12` and `P23` -/

/-- Manuscript Eq. (2): Adjacent maximal-spin projector `P_{12} = P_{S_1 + S_2} ⊗ I_3`. -/
noncomputable def P12 (a b c : ℕ) : Module.End ℂ (ThreeSpinSpace a b c) :=
  lift12 a b c (maxSpinProj a b)

/-- Manuscript Eq. (2): Adjacent maximal-spin projector `P_{23} = I_1 ⊗ P_{S_2 + S_3}`. -/
noncomputable def P23 (a b c : ℕ) : Module.End ℂ (ThreeSpinSpace a b c) :=
  lift23 a b c (maxSpinProj b c)

theorem P12_isSymmetric (a b c : ℕ) : (P12 a b c).IsSymmetric :=
  lift12_adj a b c (maxSpinProj_isSymmetric a b)

theorem P23_isSymmetric (a b c : ℕ) : (P23 a b c).IsSymmetric :=
  lift23_adj a b c (maxSpinProj_isSymmetric b c)

theorem P12_idempotent (a b c : ℕ) : P12 a b c * P12 a b c = P12 a b c := by
  unfold P12
  rw [← lift12_mul, maxSpinProj_idempotent]

theorem P23_idempotent (a b c : ℕ) : P23 a b c * P23 a b c = P23 a b c := by
  unfold P23
  rw [← lift23_mul, maxSpinProj_idempotent]

/-- Exact closed-form trace `Tr(P12 * P23) = (a + b + 1)(b + c + 1) / (b + 1)` via basis evaluation
    and the reduced-trace binomial sum. -/
theorem trace_P12_mul_P23 (a b c : ℕ) :
    LinearMap.trace ℂ (ThreeSpinSpace a b c) (P12 a b c * P23 a b c) =
      (((a + b + 1) * (b + c + 1) : ℕ) : ℂ) / ((b + 1 : ℕ) : ℂ) := by
  let eb := EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ
  rw [trace_eq_sum_inner_of_basis eb (P12 a b c * P23 a b c)]
  have hdiag : ∀ rst : Fin (a + 1) × Fin (b + 1) × Fin (c + 1),
      ⟪eb rst, (P12 a b c * P23 a b c) (eb rst)⟫_ℂ =
        (((a.choose rst.1.1 * b.choose rst.2.1 : ℕ) : ℂ) /
          (((a + b).choose (rst.1.1 + rst.2.1) : ℕ) : ℂ)) *
        (((b.choose rst.2.1 * c.choose rst.2.2 : ℕ) : ℂ) /
          (((b + c).choose (rst.2.1 + rst.2.2) : ℕ) : ℂ)) := by
    rintro ⟨r, s, t⟩
    rw [mul_apply_eq_comp, ← P12_isSymmetric a b c]
    have hinner : ∀ u v : ThreeSpinSpace a b c,
        ⟪u, v⟫_ℂ = ∑ i : Fin (a + 1) × Fin (b + 1) × Fin (c + 1),
          starRingEnd ℂ (u i) * v i := fun u v => by
      conv_lhs => rw [← eb.sum_repr' u]
      simp only [sum_inner, inner_smul_left, eb, EuclideanSpace.basisFun_inner]
    rw [hinner]
    have hP12 : ∀ r' s' t',
        (P12 a b c (eb (r, s, t))) (r', s', t') =
          if t' = t ∧ r'.1 + s'.1 = r.1 + s.1 then
            ((dickeCoeff a b r'.1 s'.1 * dickeCoeff a b r.1 s.1 : ℝ) : ℂ)
          else 0 := fun r' s' t' => by
      simp only [eb, EuclideanSpace.basisFun_apply, P12]
      rw [lift12_coord]
      by_cases ht : t' = t
      · rw [ite_eq_left ht]
        have h1 : (maxSpinProj a b (EuclideanSpace.single (r, s) (1 : ℂ))) (r', s') =
            ⟪EuclideanSpace.single (r', s') (1 : ℂ),
              maxSpinProj a b (EuclideanSpace.single (r, s) (1 : ℂ))⟫_ℂ := by
          rw [← EuclideanSpace.basisFun_apply (Fin (a + 1) × Fin (b + 1)) ℂ (r', s'),
            EuclideanSpace.basisFun_inner]
        rw [h1, maxSpinProj_inner_single]
        split_ifs with h1' h2' h2'
        · rfl
        · exact absurd ⟨ht, h1'⟩ h2'
        · exact absurd h2'.2 h1'
        · rfl
      · rw [ite_eq_right ht, ite_eq_right (fun h => ht h.1)]
    have hP23 : ∀ r' s' t',
        (P23 a b c (eb (r, s, t))) (r', s', t') =
          if r' = r ∧ s'.1 + t'.1 = s.1 + t.1 then
            ((dickeCoeff b c s'.1 t'.1 * dickeCoeff b c s.1 t.1 : ℝ) : ℂ)
          else 0 := fun r' s' t' => by
      simp only [eb, EuclideanSpace.basisFun_apply, P23]
      rw [lift23_coord]
      by_cases hr : r' = r
      · rw [ite_eq_left hr]
        have h1 : (maxSpinProj b c (EuclideanSpace.single (s, t) (1 : ℂ))) (s', t') =
            ⟪EuclideanSpace.single (s', t') (1 : ℂ),
              maxSpinProj b c (EuclideanSpace.single (s, t) (1 : ℂ))⟫_ℂ := by
          rw [← EuclideanSpace.basisFun_apply (Fin (b + 1) × Fin (c + 1)) ℂ (s', t'),
            EuclideanSpace.basisFun_inner]
        rw [h1, maxSpinProj_inner_single]
        split_ifs with h1' h2' h2'
        · rfl
        · exact absurd ⟨hr, h1'⟩ h2'
        · exact absurd h2'.2 h1'
        · rfl
      · rw [ite_eq_right hr, ite_eq_right (fun h => hr h.1)]
    rw [Finset.sum_eq_single (r, s, t)]
    · rw [hP12, hP23, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, Complex.conj_ofReal]
      unfold dickeCoeff
      rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
      push_cast
      rfl
    · rintro ⟨r', s', t'⟩ _ hne
      rw [hP12, hP23]
      split_ifs with h1 h2
      · exfalso
        apply hne
        have hr : r' = r := h2.1
        have ht : t' = t := h1.1
        subst hr; subst ht
        have hs : s' = s := Fin.ext (by omega)
        subst hs
        rfl
      · simp
      · simp
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hdiag]
  rw [Fintype.sum_prod_type]
  have hreord :
      (∑ r : Fin (a + 1), ∑ x : Fin (b + 1) × Fin (c + 1),
        (((a.choose r.1 * b.choose x.1.1 : ℕ) : ℂ) / (((a + b).choose (r.1 + x.1.1) : ℕ) : ℂ)) *
        (((b.choose x.1.1 * c.choose x.2.1 : ℕ) : ℂ) / (((b + c).choose (x.1.1 + x.2.1) : ℕ) : ℂ))) =
      ∑ s : Fin (b + 1),
        (∑ r : Fin (a + 1),
          (((a.choose r.1 * b.choose s.1 : ℕ) : ℂ) / (((a + b).choose (r.1 + s.1) : ℕ) : ℂ))) *
        (∑ t : Fin (c + 1),
          (((b.choose s.1 * c.choose t.1 : ℕ) : ℂ) / (((b + c).choose (s.1 + t.1) : ℕ) : ℂ))) := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
  rw [hreord]
  have hS1 : ∀ s : Fin (b + 1),
      (∑ r : Fin (a + 1),
        (((a.choose r.1 * b.choose s.1 : ℕ) : ℂ) / (((a + b).choose (r.1 + s.1) : ℕ) : ℂ))) =
      (((a + b + 1 : ℕ) : ℂ) / ((b + 1 : ℕ) : ℂ)) := fun s => by
    have hR := partial_trace_sum_fin a b s
    have hC := congrArg (fun x : ℝ => (x : ℂ)) hR
    simpa only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast] using hC
  have hS2 : ∀ s : Fin (b + 1),
      (∑ t : Fin (c + 1),
        (((b.choose s.1 * c.choose t.1 : ℕ) : ℂ) / (((b + c).choose (s.1 + t.1) : ℕ) : ℂ))) =
      (((b + c + 1 : ℕ) : ℂ) / ((b + 1 : ℕ) : ℂ)) := fun s => by
    have hR := partial_trace_sum_fin c b s
    have hC : (∑ t : Fin (c + 1),
        (((c.choose t.1 * b.choose s.1 : ℕ) : ℂ) / (((c + b).choose (t.1 + s.1) : ℕ) : ℂ))) =
        (((c + b + 1 : ℕ) : ℂ) / ((b + 1 : ℕ) : ℂ)) := by
      have h := congrArg (fun x : ℝ => (x : ℂ)) hR
      simpa only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast] using h
    have hcomm :
        (∑ t : Fin (c + 1),
          (((b.choose s.1 * c.choose t.1 : ℕ) : ℂ) / (((b + c).choose (s.1 + t.1) : ℕ) : ℂ))) =
        ∑ t : Fin (c + 1),
          (((c.choose t.1 * b.choose s.1 : ℕ) : ℂ) / (((c + b).choose (t.1 + s.1) : ℕ) : ℂ)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 : b.choose s.1 * c.choose t.1 = c.choose t.1 * b.choose s.1 := Nat.mul_comm _ _
      have h2 : b + c = c + b := Nat.add_comm _ _
      have h3 : s.1 + t.1 = t.1 + s.1 := Nat.add_comm _ _
      rw [h1, h2, h3]
    rw [hcomm, hC]
    have hbc : c + b + 1 = b + c + 1 := by omega
    rw [hbc]
  simp_rw [hS1, hS2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb1 : ((b + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
  push_cast at hb1 ⊢
  field_simp

/-! ### Three-Spin Total `su(2)` Representation -/

noncomputable def tot3Sz (a b c : ℕ) : Module.End ℂ (ThreeSpinSpace a b c) :=
  lift12 a b c (twoSpinSz a b) + lift23 a b c (liftRight b c (spinSz c))

noncomputable def tot3Sp (a b c : ℕ) : Module.End ℂ (ThreeSpinSpace a b c) :=
  lift12 a b c (twoSpinSp a b) + lift23 a b c (liftRight b c (spinSp c))

noncomputable def tot3Sm (a b c : ℕ) : Module.End ℂ (ThreeSpinSpace a b c) :=
  lift12 a b c (twoSpinSm a b) + lift23 a b c (liftRight b c (spinSm c))

lemma tot3Sz_eq_23 (a b c : ℕ) :
    tot3Sz a b c = lift12 a b c (liftLeft a b (spinSz a)) + lift23 a b c (twoSpinSz b c) := by
  unfold tot3Sz twoSpinSz
  rw [lift12_add, lift23_add, lift12_liftRight_eq_lift23_liftLeft, add_assoc]

lemma tot3Sp_eq_23 (a b c : ℕ) :
    tot3Sp a b c = lift12 a b c (liftLeft a b (spinSp a)) + lift23 a b c (twoSpinSp b c) := by
  unfold tot3Sp twoSpinSp
  rw [lift12_add, lift23_add, lift12_liftRight_eq_lift23_liftLeft, add_assoc]

lemma tot3Sm_eq_23 (a b c : ℕ) :
    tot3Sm a b c = lift12 a b c (liftLeft a b (spinSm a)) + lift23 a b c (twoSpinSm b c) := by
  unfold tot3Sm twoSpinSm
  rw [lift12_add, lift23_add, lift12_liftRight_eq_lift23_liftLeft, add_assoc]

noncomputable def tot3Su2Rep (a b c : ℕ) : Su2Rep (ThreeSpinSpace a b c) where
  Sz := tot3Sz a b c
  Sp := tot3Sp a b c
  Sm := tot3Sm a b c
  comm_Sp_Sm := by
    unfold tot3Sp tot3Sm tot3Sz
    have h1 := lift12_comm_lift23_right a b c (twoSpinSp a b) (spinSm c)
    have h2 := lift12_comm_lift23_right a b c (twoSpinSm a b) (spinSp c)
    have hL : lift12 a b c (twoSpinSp a b) * lift12 a b c (twoSpinSm a b) -
        lift12 a b c (twoSpinSm a b) * lift12 a b c (twoSpinSp a b) =
        (2 : ℂ) • lift12 a b c (twoSpinSz a b) := by
      have hcomm := (twoSpinSu2Rep a b).comm_Sp_Sm
      dsimp only [twoSpinSu2Rep] at hcomm
      rw [← lift12_mul, ← lift12_mul, ← lift12_sub, hcomm, lift12_smul]
    have hR : lift23 a b c (liftRight b c (spinSp c)) * lift23 a b c (liftRight b c (spinSm c)) -
        lift23 a b c (liftRight b c (spinSm c)) * lift23 a b c (liftRight b c (spinSp c)) =
        (2 : ℂ) • lift23 a b c (liftRight b c (spinSz c)) := by
      rw [← lift23_mul, ← lift23_mul, ← lift23_sub, ← liftRight_mul, ← liftRight_mul,
        ← liftRight_sub, spinSp_comm_spinSm, liftRight_smul, lift23_smul]
    calc
      (lift12 a b c (twoSpinSp a b) + lift23 a b c (liftRight b c (spinSp c))) *
          (lift12 a b c (twoSpinSm a b) + lift23 a b c (liftRight b c (spinSm c))) -
        (lift12 a b c (twoSpinSm a b) + lift23 a b c (liftRight b c (spinSm c))) *
          (lift12 a b c (twoSpinSp a b) + lift23 a b c (liftRight b c (spinSp c)))
        = (lift12 a b c (twoSpinSp a b) * lift12 a b c (twoSpinSm a b) -
            lift12 a b c (twoSpinSm a b) * lift12 a b c (twoSpinSp a b)) +
          (lift23 a b c (liftRight b c (spinSp c)) * lift23 a b c (liftRight b c (spinSm c)) -
            lift23 a b c (liftRight b c (spinSm c)) * lift23 a b c (liftRight b c (spinSp c))) := by
          simp only [add_mul, mul_add, h1, h2]
          abel
      _ = (2 : ℂ) • (lift12 a b c (twoSpinSz a b) + lift23 a b c (liftRight b c (spinSz c))) := by
          rw [hL, hR, smul_add]
  comm_Sz_Sp := by
    unfold tot3Sz tot3Sp
    have h1 := lift12_comm_lift23_right a b c (twoSpinSz a b) (spinSp c)
    have h2 := lift12_comm_lift23_right a b c (twoSpinSp a b) (spinSz c)
    have hL : lift12 a b c (twoSpinSz a b) * lift12 a b c (twoSpinSp a b) -
        lift12 a b c (twoSpinSp a b) * lift12 a b c (twoSpinSz a b) =
        lift12 a b c (twoSpinSp a b) := by
      have hcomm := (twoSpinSu2Rep a b).comm_Sz_Sp
      dsimp only [twoSpinSu2Rep] at hcomm
      rw [← lift12_mul, ← lift12_mul, ← lift12_sub, hcomm]
    have hR : lift23 a b c (liftRight b c (spinSz c)) * lift23 a b c (liftRight b c (spinSp c)) -
        lift23 a b c (liftRight b c (spinSp c)) * lift23 a b c (liftRight b c (spinSz c)) =
        lift23 a b c (liftRight b c (spinSp c)) := by
      rw [← lift23_mul, ← lift23_mul, ← lift23_sub, ← liftRight_mul, ← liftRight_mul,
        ← liftRight_sub, spinSz_comm_spinSp]
    calc
      (lift12 a b c (twoSpinSz a b) + lift23 a b c (liftRight b c (spinSz c))) *
          (lift12 a b c (twoSpinSp a b) + lift23 a b c (liftRight b c (spinSp c))) -
        (lift12 a b c (twoSpinSp a b) + lift23 a b c (liftRight b c (spinSp c))) *
          (lift12 a b c (twoSpinSz a b) + lift23 a b c (liftRight b c (spinSz c)))
        = (lift12 a b c (twoSpinSz a b) * lift12 a b c (twoSpinSp a b) -
            lift12 a b c (twoSpinSp a b) * lift12 a b c (twoSpinSz a b)) +
          (lift23 a b c (liftRight b c (spinSz c)) * lift23 a b c (liftRight b c (spinSp c)) -
            lift23 a b c (liftRight b c (spinSp c)) * lift23 a b c (liftRight b c (spinSz c))) := by
          simp only [add_mul, mul_add, h1, h2]
          abel
      _ = lift12 a b c (twoSpinSp a b) + lift23 a b c (liftRight b c (spinSp c)) := by rw [hL, hR]
  comm_Sz_Sm := by
    unfold tot3Sz tot3Sm
    have h1 := lift12_comm_lift23_right a b c (twoSpinSz a b) (spinSm c)
    have h2 := lift12_comm_lift23_right a b c (twoSpinSm a b) (spinSz c)
    have hL : lift12 a b c (twoSpinSz a b) * lift12 a b c (twoSpinSm a b) -
        lift12 a b c (twoSpinSm a b) * lift12 a b c (twoSpinSz a b) =
        -lift12 a b c (twoSpinSm a b) := by
      have hcomm := (twoSpinSu2Rep a b).comm_Sz_Sm
      dsimp only [twoSpinSu2Rep] at hcomm
      rw [← lift12_mul, ← lift12_mul, ← lift12_sub, hcomm, lift12_neg]
    have hR : lift23 a b c (liftRight b c (spinSz c)) * lift23 a b c (liftRight b c (spinSm c)) -
        lift23 a b c (liftRight b c (spinSm c)) * lift23 a b c (liftRight b c (spinSz c)) =
        -lift23 a b c (liftRight b c (spinSm c)) := by
      rw [← lift23_mul, ← lift23_mul, ← lift23_sub, ← liftRight_mul, ← liftRight_mul,
        ← liftRight_sub, spinSz_comm_spinSm, liftRight_neg, lift23_neg]
    calc
      (lift12 a b c (twoSpinSz a b) + lift23 a b c (liftRight b c (spinSz c))) *
          (lift12 a b c (twoSpinSm a b) + lift23 a b c (liftRight b c (spinSm c))) -
        (lift12 a b c (twoSpinSm a b) + lift23 a b c (liftRight b c (spinSm c))) *
          (lift12 a b c (twoSpinSz a b) + lift23 a b c (liftRight b c (spinSz c)))
        = (lift12 a b c (twoSpinSz a b) * lift12 a b c (twoSpinSm a b) -
            lift12 a b c (twoSpinSm a b) * lift12 a b c (twoSpinSz a b)) +
          (lift23 a b c (liftRight b c (spinSz c)) * lift23 a b c (liftRight b c (spinSm c)) -
            lift23 a b c (liftRight b c (spinSm c)) * lift23 a b c (liftRight b c (spinSz c))) := by
          simp only [add_mul, mul_add, h1, h2]
          abel
      _ = -(lift12 a b c (twoSpinSm a b) + lift23 a b c (liftRight b c (spinSm c))) := by
          rw [hL, hR]; abel
  Sp_adj_Sm := fun x y => by
    unfold tot3Sp tot3Sm
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right]
    have hadj := (twoSpinSu2Rep a b).Sp_adj_Sm
    dsimp only [twoSpinSu2Rep] at hadj
    rw [lift12_adj a b c hadj, lift23_adj a b c (liftRight_adj b c (spinSp_adj_spinSm c))]
  Sz_symm := fun x y => by
    unfold tot3Sz
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right]
    have hsym := (twoSpinSu2Rep a b).Sz_symm
    dsimp only [twoSpinSu2Rep] at hsym
    rw [lift12_adj a b c hsym, lift23_adj a b c (liftRight_adj b c (spinSz_isSymmetric c))]

noncomputable def tot3Casimir (a b c : ℕ) : Module.End ℂ (ThreeSpinSpace a b c) :=
  (tot3Su2Rep a b c).casimir

lemma tot3Casimir_isSymmetric (a b c : ℕ) : (tot3Casimir a b c).IsSymmetric :=
  (tot3Su2Rep a b c).casimir_symm

/-! ### Isometric Dicke Embeddings `embed12` and `embed23` -/

/-- Linear map `dickeEmbed a b ⊗ I_c : TwoSpinSpace (a + b) c →ₗ[ℂ] ThreeSpinSpace a b c`. -/
noncomputable def embed12LM (a b c : ℕ) :
    TwoSpinSpace (a + b) c →ₗ[ℂ] ThreeSpinSpace a b c :=
  (EuclideanSpace.basisFun (Fin (a + b + 1) × Fin (c + 1)) ℂ).toBasis.constr ℂ fun pt =>
    ∑ rs : Fin (a + 1) × Fin (b + 1),
      if rs.1.1 + rs.2.1 = pt.1.1 then
        (dickeCoeff a b rs.1.1 rs.2.1 : ℂ) • EuclideanSpace.single (rs.1, rs.2, pt.2) (1 : ℂ)
      else 0

/-- Linear map `I_a ⊗ dickeEmbed b c : TwoSpinSpace a (b + c) →ₗ[ℂ] ThreeSpinSpace a b c`. -/
noncomputable def embed23LM (a b c : ℕ) :
    TwoSpinSpace a (b + c) →ₗ[ℂ] ThreeSpinSpace a b c :=
  (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + c + 1)) ℂ).toBasis.constr ℂ fun ru =>
    ∑ st : Fin (b + 1) × Fin (c + 1),
      if st.1.1 + st.2.1 = ru.2.1 then
        (dickeCoeff b c st.1.1 st.2.1 : ℂ) • EuclideanSpace.single (ru.1, st.1, st.2) (1 : ℂ)
      else 0

@[simp]
lemma embed12LM_apply_single (a b c : ℕ) (p : Fin (a + b + 1)) (t : Fin (c + 1)) :
    embed12LM a b c (EuclideanSpace.single (p, t) (1 : ℂ)) =
      ∑ rs : Fin (a + 1) × Fin (b + 1),
        if rs.1.1 + rs.2.1 = p.1 then
          (dickeCoeff a b rs.1.1 rs.2.1 : ℂ) • EuclideanSpace.single (rs.1, rs.2, t) (1 : ℂ)
        else 0 := by
  have h := (EuclideanSpace.basisFun (Fin (a + b + 1) × Fin (c + 1)) ℂ).toBasis.constr_basis ℂ
    (fun pt : Fin (a + b + 1) × Fin (c + 1) =>
      ∑ rs : Fin (a + 1) × Fin (b + 1),
        if rs.1.1 + rs.2.1 = pt.1.1 then
          (dickeCoeff a b rs.1.1 rs.2.1 : ℂ) • EuclideanSpace.single (rs.1, rs.2, pt.2) (1 : ℂ)
        else 0) (p, t)
  simpa only [embed12LM, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using h

@[simp]
lemma embed23LM_apply_single (a b c : ℕ) (r : Fin (a + 1)) (u : Fin (b + c + 1)) :
    embed23LM a b c (EuclideanSpace.single (r, u) (1 : ℂ)) =
      ∑ st : Fin (b + 1) × Fin (c + 1),
        if st.1.1 + st.2.1 = u.1 then
          (dickeCoeff b c st.1.1 st.2.1 : ℂ) • EuclideanSpace.single (r, st.1, st.2) (1 : ℂ)
        else 0 := by
  have h := (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + c + 1)) ℂ).toBasis.constr_basis ℂ
    (fun ru : Fin (a + 1) × Fin (b + c + 1) =>
      ∑ st : Fin (b + 1) × Fin (c + 1),
        if st.1.1 + st.2.1 = ru.2.1 then
          (dickeCoeff b c st.1.1 st.2.1 : ℂ) • EuclideanSpace.single (ru.1, st.1, st.2) (1 : ℂ)
        else 0) (r, u)
  simpa only [embed23LM, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using h

lemma embed12LM_coord (a b c : ℕ) (p : Fin (a + b + 1)) (t : Fin (c + 1))
    (r : Fin (a + 1)) (s : Fin (b + 1)) (t' : Fin (c + 1)) :
    (embed12LM a b c (EuclideanSpace.single (p, t) (1 : ℂ))) (r, s, t') =
      if t' = t ∧ r.1 + s.1 = p.1 then (dickeCoeff a b r.1 s.1 : ℂ) else 0 := by
  rw [← EuclideanSpace.basisFun_inner (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ _ (r, s, t'),
    embed12LM_apply_single, inner_sum]
  by_cases ht : t' = t
  · subst ht
    rw [Finset.sum_eq_single (r, s)]
    · split_ifs with h1 h2 h2
      · rw [inner_smul_right, ← EuclideanSpace.basisFun_apply,
          (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).inner_eq_ite,
          ite_eq_left rfl, mul_one]
      · exact absurd ⟨rfl, h1⟩ h2
      · exact absurd h2.2 h1
      · simp
    · rintro ⟨r', s'⟩ _ hne
      split_ifs
      · rw [inner_smul_right, ← EuclideanSpace.basisFun_apply,
          (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).inner_eq_ite]
        have hne3 : (r, s, t') ≠ (r', s', t') := fun h => hne (Prod.ext
          (congrArg Prod.fst h).symm (congrArg (fun x => x.2.1) h).symm)
        rw [ite_eq_right hne3, mul_zero]
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right (fun h => ht h.1)]
    refine Finset.sum_eq_zero fun ⟨r', s'⟩ _ => ?_
    split_ifs
    · rw [inner_smul_right, ← EuclideanSpace.basisFun_apply,
        (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).inner_eq_ite]
      have hne3 : (r, s, t') ≠ (r', s', t) := fun h => ht (congrArg (fun x => x.2.2) h)
      rw [ite_eq_right hne3, mul_zero]
    · simp

lemma embed23LM_coord (a b c : ℕ) (r : Fin (a + 1)) (u : Fin (b + c + 1))
    (r' : Fin (a + 1)) (s : Fin (b + 1)) (t : Fin (c + 1)) :
    (embed23LM a b c (EuclideanSpace.single (r, u) (1 : ℂ))) (r', s, t) =
      if r' = r ∧ s.1 + t.1 = u.1 then (dickeCoeff b c s.1 t.1 : ℂ) else 0 := by
  rw [← EuclideanSpace.basisFun_inner (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ _ (r', s, t),
    embed23LM_apply_single, inner_sum]
  by_cases hr : r' = r
  · subst hr
    rw [Finset.sum_eq_single (s, t)]
    · split_ifs with h1 h2 h2
      · rw [inner_smul_right, ← EuclideanSpace.basisFun_apply,
          (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).inner_eq_ite,
          ite_eq_left rfl, mul_one]
      · exact absurd ⟨rfl, h1⟩ h2
      · exact absurd h2.2 h1
      · simp
    · rintro ⟨s', t'⟩ _ hne
      split_ifs
      · rw [inner_smul_right, ← EuclideanSpace.basisFun_apply,
          (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).inner_eq_ite]
        have hne3 : (r', s, t) ≠ (r', s', t') := fun h => hne (Prod.ext
          (congrArg (fun x => x.2.1) h).symm (congrArg (fun x => x.2.2) h).symm)
        rw [ite_eq_right hne3, mul_zero]
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right (fun h => hr h.1)]
    refine Finset.sum_eq_zero fun ⟨s', t'⟩ _ => ?_
    split_ifs
    · rw [inner_smul_right, ← EuclideanSpace.basisFun_apply,
        (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).inner_eq_ite]
      have hne3 : (r', s, t) ≠ (r, s', t') := fun h => hr (congrArg Prod.fst h)
      rw [ite_eq_right hne3, mul_zero]
    · simp

lemma embed12LM_inner_single (a b c : ℕ)
    (p q : Fin (a + b + 1)) (t t' : Fin (c + 1)) :
    ⟪embed12LM a b c (EuclideanSpace.single (p, t) (1 : ℂ)),
      embed12LM a b c (EuclideanSpace.single (q, t') (1 : ℂ))⟫_ℂ =
    if (p, t) = (q, t') then 1 else 0 := by
  let eb := EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ
  have hsum : ∀ u v : ThreeSpinSpace a b c,
      ⟪u, v⟫_ℂ = ∑ i : Fin (a + 1) × Fin (b + 1) × Fin (c + 1),
        starRingEnd ℂ (u i) * v i := fun u v => by
    conv_lhs => rw [← eb.sum_repr' u]
    simp only [sum_inner, inner_smul_left, eb, EuclideanSpace.basisFun_inner]
  rw [hsum]
  by_cases ht : t = t'
  · subst ht
    have hpull :
        (∑ i : Fin (a + 1) × Fin (b + 1) × Fin (c + 1),
          starRingEnd ℂ ((embed12LM a b c (EuclideanSpace.single (p, t) (1 : ℂ))) i) *
            (embed12LM a b c (EuclideanSpace.single (q, t) (1 : ℂ))) i) =
        ⟪dickeEmbedLM a b (EuclideanSpace.single p (1 : ℂ)),
          dickeEmbedLM a b (EuclideanSpace.single q (1 : ℂ))⟫_ℂ := by
      have hsum2 : ∀ u v : TwoSpinSpace a b,
          ⟪u, v⟫_ℂ = ∑ rs : Fin (a + 1) × Fin (b + 1), starRingEnd ℂ (u rs) * v rs := fun u v => by
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1)) ℂ).sum_repr' u]
        simp only [sum_inner, inner_smul_left, EuclideanSpace.basisFun_inner]
      rw [hsum2, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single t]
      · rw [embed12LM_coord, embed12LM_coord, dickeEmbedLM_coord, dickeEmbedLM_coord]
        simp
      · intro t'' _ ht''
        rw [embed12LM_coord, ite_eq_right (fun h => ht'' h.1), map_zero, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hpull, dickeEmbedLM_inner_single]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]
  · have hne : (p, t) ≠ (q, t') := fun h => ht (congrArg Prod.snd h)
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun ⟨r, s, t''⟩ _ => ?_
    rw [embed12LM_coord, embed12LM_coord]
    split_ifs with h1 h2
    · exact absurd (h1.1.symm.trans h2.1) ht
    · simp
    · simp
    · simp

lemma embed23LM_inner_single (a b c : ℕ)
    (r r' : Fin (a + 1)) (u v : Fin (b + c + 1)) :
    ⟪embed23LM a b c (EuclideanSpace.single (r, u) (1 : ℂ)),
      embed23LM a b c (EuclideanSpace.single (r', v) (1 : ℂ))⟫_ℂ =
    if (r, u) = (r', v) then 1 else 0 := by
  let eb := EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ
  have hsum : ∀ x y : ThreeSpinSpace a b c,
      ⟪x, y⟫_ℂ = ∑ i : Fin (a + 1) × Fin (b + 1) × Fin (c + 1),
        starRingEnd ℂ (x i) * y i := fun x y => by
    conv_lhs => rw [← eb.sum_repr' x]
    simp only [sum_inner, inner_smul_left, eb, EuclideanSpace.basisFun_inner]
  rw [hsum]
  by_cases hr : r = r'
  · subst hr
    have hpull :
        (∑ i : Fin (a + 1) × Fin (b + 1) × Fin (c + 1),
          starRingEnd ℂ ((embed23LM a b c (EuclideanSpace.single (r, u) (1 : ℂ))) i) *
            (embed23LM a b c (EuclideanSpace.single (r, v) (1 : ℂ))) i) =
        ⟪dickeEmbedLM b c (EuclideanSpace.single u (1 : ℂ)),
          dickeEmbedLM b c (EuclideanSpace.single v (1 : ℂ))⟫_ℂ := by
      have hsum2 : ∀ x y : TwoSpinSpace b c,
          ⟪x, y⟫_ℂ = ∑ st : Fin (b + 1) × Fin (c + 1), starRingEnd ℂ (x st) * y st := fun x y => by
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (b + 1) × Fin (c + 1)) ℂ).sum_repr' x]
        simp only [sum_inner, inner_smul_left, EuclideanSpace.basisFun_inner]
      rw [hsum2, Fintype.sum_prod_type, Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun ⟨s, t⟩ _ => ?_
        rw [embed23LM_coord, embed23LM_coord, dickeEmbedLM_coord, dickeEmbedLM_coord]
        simp
      · intro r'' _ hr''
        refine Finset.sum_eq_zero fun ⟨s, t⟩ _ => ?_
        rw [embed23LM_coord, ite_eq_right (fun h => hr'' h.1), map_zero, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hpull, dickeEmbedLM_inner_single]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  · have hne : (r, u) ≠ (r', v) := fun h => hr (congrArg Prod.fst h)
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun ⟨r'', s, t⟩ _ => ?_
    rw [embed23LM_coord, embed23LM_coord]
    split_ifs with h1 h2
    · exact absurd (h1.1.symm.trans h2.1) hr
    · simp
    · simp
    · simp

lemma embed12LM_inner (a b c : ℕ) (x y : TwoSpinSpace (a + b) c) :
    ⟪embed12LM a b c x, embed12LM a b c y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let eb := EuclideanSpace.basisFun (Fin (a + b + 1) × Fin (c + 1)) ℂ
  conv_lhs => rw [← eb.sum_repr' x, ← eb.sum_repr' y]
  conv_rhs => rw [← eb.sum_repr' x, ← eb.sum_repr' y]
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_right, inner_smul_left]
  refine Finset.sum_congr rfl fun ⟨q, t'⟩ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun ⟨p, t⟩ _ => ?_
  congr 1
  rw [eb.inner_eq_ite]
  simp only [eb, EuclideanSpace.basisFun_apply]
  exact embed12LM_inner_single a b c p q t t'

lemma embed23LM_inner (a b c : ℕ) (x y : TwoSpinSpace a (b + c)) :
    ⟪embed23LM a b c x, embed23LM a b c y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let eb := EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + c + 1)) ℂ
  conv_lhs => rw [← eb.sum_repr' x, ← eb.sum_repr' y]
  conv_rhs => rw [← eb.sum_repr' x, ← eb.sum_repr' y]
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_right, inner_smul_left]
  refine Finset.sum_congr rfl fun ⟨r', v⟩ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun ⟨r, u⟩ _ => ?_
  congr 1
  rw [eb.inner_eq_ite]
  simp only [eb, EuclideanSpace.basisFun_apply]
  exact embed23LM_inner_single a b c r r' u v

noncomputable def embed12 (a b c : ℕ) :
    TwoSpinSpace (a + b) c →ₗᵢ[ℂ] ThreeSpinSpace a b c where
  toLinearMap := embed12LM a b c
  norm_map' x := by
    have h := embed12LM_inner a b c x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have hR : ‖embed12LM a b c x‖ ^ 2 = ‖x‖ ^ 2 := by
      apply Complex.ofReal_injective; push_cast; exact h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hR

noncomputable def embed23 (a b c : ℕ) :
    TwoSpinSpace a (b + c) →ₗᵢ[ℂ] ThreeSpinSpace a b c where
  toLinearMap := embed23LM a b c
  norm_map' x := by
    have h := embed23LM_inner a b c x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have hR : ‖embed23LM a b c x‖ ^ 2 = ‖x‖ ^ 2 := by
      apply Complex.ofReal_injective; push_cast; exact h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hR

@[simp]
lemma embed12_toLinearMap (a b c : ℕ) : (embed12 a b c).toLinearMap = embed12LM a b c := rfl

@[simp]
lemma embed23_toLinearMap (a b c : ℕ) : (embed23 a b c).toLinearMap = embed23LM a b c := rfl

lemma P12_eq_embed12_proj (a b c : ℕ) :
    P12 a b c =
      (embed12 a b c).toLinearMap ∘ₗ LinearMap.adjoint (embed12 a b c).toLinearMap := by
  let eb3 := EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ
  apply eb3.toBasis.ext
  rintro ⟨r, s, t⟩
  apply ext_inner_left ℂ
  intro w
  rw [← eb3.sum_repr' w]
  simp only [sum_inner, inner_smul_left]
  refine Finset.sum_congr rfl fun ⟨r', s', t'⟩ _ => ?_
  congr 1
  simp only [OrthonormalBasis.coe_toBasis, eb3, EuclideanSpace.basisFun_apply]
  rw [LinearMap.comp_apply]
  conv_rhs => rw [← LinearMap.adjoint_inner_left]
  let eb2 := EuclideanSpace.basisFun (Fin (a + b + 1) × Fin (c + 1)) ℂ
  have hsum2 : ∀ u v : TwoSpinSpace (a + b) c,
      ⟪u, v⟫_ℂ = ∑ pt : Fin (a + b + 1) × Fin (c + 1),
        starRingEnd ℂ ⟪eb2 pt, u⟫_ℂ * ⟪eb2 pt, v⟫_ℂ := fun u v => by
    conv_lhs => rw [← eb2.sum_repr' u]
    simp only [sum_inner, inner_smul_left]
  rw [hsum2]
  have hE : ∀ (r0 : Fin (a + 1)) (s0 : Fin (b + 1)) (t0 : Fin (c + 1))
      (pt : Fin (a + b + 1) × Fin (c + 1)),
      ⟪eb2 pt, LinearMap.adjoint (embed12 a b c).toLinearMap
        (EuclideanSpace.single (r0, s0, t0) (1 : ℂ))⟫_ℂ =
      if t0 = pt.2 ∧ r0.1 + s0.1 = pt.1.1 then (dickeCoeff a b r0.1 s0.1 : ℂ) else 0 := by
    intro r0 s0 t0 ⟨p, u⟩
    rw [LinearMap.adjoint_inner_right, embed12_toLinearMap]
    have h1 : ⟪embed12LM a b c (eb2 (p, u)), EuclideanSpace.single (r0, s0, t0) (1 : ℂ)⟫_ℂ =
        starRingEnd ℂ ((embed12LM a b c (EuclideanSpace.single (p, u) (1 : ℂ))) (r0, s0, t0)) := by
      rw [← inner_conj_symm]
      congr 1
      simp only [eb2, EuclideanSpace.basisFun_apply]
      rw [← EuclideanSpace.basisFun_apply (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ (r0, s0, t0),
        EuclideanSpace.basisFun_inner]
    rw [h1, embed12LM_coord]
    split_ifs <;> simp
  simp_rw [hE]
  have hL : ⟪EuclideanSpace.single (r', s', t') (1 : ℂ),
      P12 a b c (EuclideanSpace.single (r, s, t) (1 : ℂ))⟫_ℂ =
      if t' = t ∧ r'.1 + s'.1 = r.1 + s.1 then
        ((dickeCoeff a b r'.1 s'.1 * dickeCoeff a b r.1 s.1 : ℝ) : ℂ)
      else 0 := by
    rw [← EuclideanSpace.basisFun_apply (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ (r', s', t'),
      EuclideanSpace.basisFun_inner, P12, lift12_coord]
    by_cases ht : t' = t
    · rw [ite_eq_left ht]
      have h1 : (maxSpinProj a b (EuclideanSpace.single (r, s) (1 : ℂ))) (r', s') =
          ⟪EuclideanSpace.single (r', s') (1 : ℂ),
            maxSpinProj a b (EuclideanSpace.single (r, s) (1 : ℂ))⟫_ℂ := by
        rw [← EuclideanSpace.basisFun_apply (Fin (a + 1) × Fin (b + 1)) ℂ (r', s'),
          EuclideanSpace.basisFun_inner]
      rw [h1, maxSpinProj_inner_single]
      split_ifs with h1' h2' h2'
      · rfl
      · exact absurd ⟨ht, h1'⟩ h2'
      · exact absurd h2'.2 h1'
      · rfl
    · rw [ite_eq_right ht, ite_eq_right (fun h => ht h.1)]
  rw [hL]
  by_cases hcond : t' = t ∧ r'.1 + s'.1 = r.1 + s.1
  · rw [ite_eq_left hcond]
    have hp_lt : r.1 + s.1 < a + b + 1 := by omega
    rw [Finset.sum_eq_single ((⟨r.1 + s.1, hp_lt⟩ : Fin (a + b + 1)), t)]
    · rw [ite_eq_left ⟨hcond.1, hcond.2⟩, ite_eq_left ⟨rfl, rfl⟩, Complex.conj_ofReal, Complex.ofReal_mul]
    · rintro ⟨p, u⟩ _ hne
      split_ifs with h1 h2
      · exfalso
        apply hne
        exact Prod.ext (Fin.ext h2.2.symm) h2.1.symm
      · simp
      · simp
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hcond]
    symm
    refine Finset.sum_eq_zero fun ⟨p, u⟩ _ => ?_
    split_ifs with h1 h2
    · exfalso
      exact hcond ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · simp
    · simp
    · simp

lemma P23_eq_embed23_proj (a b c : ℕ) :
    P23 a b c =
      (embed23 a b c).toLinearMap ∘ₗ LinearMap.adjoint (embed23 a b c).toLinearMap := by
  let eb3 := EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ
  apply eb3.toBasis.ext
  rintro ⟨r, s, t⟩
  apply ext_inner_left ℂ
  intro w
  rw [← eb3.sum_repr' w]
  simp only [sum_inner, inner_smul_left]
  refine Finset.sum_congr rfl fun ⟨r', s', t'⟩ _ => ?_
  congr 1
  simp only [OrthonormalBasis.coe_toBasis, eb3, EuclideanSpace.basisFun_apply]
  rw [LinearMap.comp_apply]
  conv_rhs => rw [← LinearMap.adjoint_inner_left]
  let eb2 := EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + c + 1)) ℂ
  have hsum2 : ∀ u v : TwoSpinSpace a (b + c),
      ⟪u, v⟫_ℂ = ∑ ru : Fin (a + 1) × Fin (b + c + 1),
        starRingEnd ℂ ⟪eb2 ru, u⟫_ℂ * ⟪eb2 ru, v⟫_ℂ := fun u v => by
    conv_lhs => rw [← eb2.sum_repr' u]
    simp only [sum_inner, inner_smul_left]
  rw [hsum2]
  have hE : ∀ (r0 : Fin (a + 1)) (s0 : Fin (b + 1)) (t0 : Fin (c + 1))
      (ru : Fin (a + 1) × Fin (b + c + 1)),
      ⟪eb2 ru, LinearMap.adjoint (embed23 a b c).toLinearMap
        (EuclideanSpace.single (r0, s0, t0) (1 : ℂ))⟫_ℂ =
      if r0 = ru.1 ∧ s0.1 + t0.1 = ru.2.1 then (dickeCoeff b c s0.1 t0.1 : ℂ) else 0 := by
    intro r0 s0 t0 ⟨r1, u⟩
    rw [LinearMap.adjoint_inner_right, embed23_toLinearMap]
    have h1 : ⟪embed23LM a b c (eb2 (r1, u)), EuclideanSpace.single (r0, s0, t0) (1 : ℂ)⟫_ℂ =
        starRingEnd ℂ ((embed23LM a b c (EuclideanSpace.single (r1, u) (1 : ℂ))) (r0, s0, t0)) := by
      rw [← inner_conj_symm]
      congr 1
      simp only [eb2, EuclideanSpace.basisFun_apply]
      rw [← EuclideanSpace.basisFun_apply (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ (r0, s0, t0),
        EuclideanSpace.basisFun_inner]
    rw [h1, embed23LM_coord]
    split_ifs <;> simp
  simp_rw [hE]
  have hL : ⟪EuclideanSpace.single (r', s', t') (1 : ℂ),
      P23 a b c (EuclideanSpace.single (r, s, t) (1 : ℂ))⟫_ℂ =
      if r' = r ∧ s'.1 + t'.1 = s.1 + t.1 then
        ((dickeCoeff b c s'.1 t'.1 * dickeCoeff b c s.1 t.1 : ℝ) : ℂ)
      else 0 := by
    rw [← EuclideanSpace.basisFun_apply (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ (r', s', t'),
      EuclideanSpace.basisFun_inner, P23, lift23_coord]
    by_cases hr : r' = r
    · rw [ite_eq_left hr]
      have h1 : (maxSpinProj b c (EuclideanSpace.single (s, t) (1 : ℂ))) (s', t') =
          ⟪EuclideanSpace.single (s', t') (1 : ℂ),
            maxSpinProj b c (EuclideanSpace.single (s, t) (1 : ℂ))⟫_ℂ := by
        rw [← EuclideanSpace.basisFun_apply (Fin (b + 1) × Fin (c + 1)) ℂ (s', t'),
          EuclideanSpace.basisFun_inner]
      rw [h1, maxSpinProj_inner_single]
      split_ifs with h1' h2' h2'
      · rfl
      · exact absurd ⟨hr, h1'⟩ h2'
      · exact absurd h2'.2 h1'
      · rfl
    · rw [ite_eq_right hr, ite_eq_right (fun h => hr h.1)]
  rw [hL]
  by_cases hcond : r' = r ∧ s'.1 + t'.1 = s.1 + t.1
  · rw [ite_eq_left hcond]
    have hu_lt : s.1 + t.1 < b + c + 1 := by omega
    rw [Finset.sum_eq_single (r, (⟨s.1 + t.1, hu_lt⟩ : Fin (b + c + 1)))]
    · rw [ite_eq_left ⟨hcond.1, hcond.2⟩, ite_eq_left ⟨rfl, rfl⟩, Complex.conj_ofReal, Complex.ofReal_mul]
    · rintro ⟨r1, u⟩ _ hne
      split_ifs with h1 h2
      · exfalso
        apply hne
        exact Prod.ext h2.1.symm (Fin.ext h2.2.symm)
      · simp
      · simp
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hcond]
    symm
    refine Finset.sum_eq_zero fun ⟨r1, u⟩ _ => ?_
    split_ifs with h1 h2
    · exfalso
      exact hcond ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · simp
    · simp
    · simp

/-! ### `su(2)` Intertwining of `embed12` and `embed23` -/

private lemma lift12_embed12_intertwine (a b c : ℕ)
    (A : Module.End ℂ (TwoSpinSpace a b)) (A' : Module.End ℂ (SpinSpace (a + b)))
    (hint : A ∘ₗ dickeEmbedLM a b = dickeEmbedLM a b ∘ₗ A') :
    lift12 a b c A ∘ₗ embed12LM a b c = embed12LM a b c ∘ₗ liftLeft (a + b) c A' := by
  apply (EuclideanSpace.basisFun (Fin (a + b + 1) × Fin (c + 1)) ℂ).toBasis.ext
  rintro ⟨p, t⟩
  apply ext_inner_left ℂ
  intro w
  let eb3 := EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ
  rw [← eb3.sum_repr' w]
  simp only [sum_inner, inner_smul_left]
  refine Finset.sum_congr rfl fun ⟨r', s', t'⟩ _ => ?_
  congr 1
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.comp_apply]
  rw [embed12LM_apply_single, liftLeft_apply_single, map_sum, map_sum, inner_sum, inner_sum]
  have hL :
      (∑ rs : Fin (a + 1) × Fin (b + 1),
        ⟪eb3 (r', s', t'), lift12 a b c A
          (if rs.1.1 + rs.2.1 = p.1 then
            (dickeCoeff a b rs.1.1 rs.2.1 : ℂ) • EuclideanSpace.single (rs.1, rs.2, t) (1 : ℂ)
          else 0)⟫_ℂ) =
      if t' = t then (A (dickeEmbedLM a b (EuclideanSpace.single p (1 : ℂ)))) (r', s') else 0 := by
    rw [dickeEmbedLM_apply_single, map_sum,
      ← EuclideanSpace.basisFun_inner (Fin (a + 1) × Fin (b + 1)) ℂ _ (r', s'), inner_sum]
    by_cases ht : t' = t
    · subst ht
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun ⟨r, s⟩ _ => ?_
      split_ifs with hrs
      · rw [map_smul, map_smul, inner_smul_right, inner_smul_right]
        congr 1
        simp only [eb3, EuclideanSpace.basisFun_inner, lift12_coord, ↓reduceIte]
      · simp
    · rw [ite_eq_right ht]
      refine Finset.sum_eq_zero fun ⟨r, s⟩ _ => ?_
      split_ifs
      · rw [map_smul, inner_smul_right]
        simp only [eb3, EuclideanSpace.basisFun_inner, lift12_coord, ite_eq_right ht, mul_zero]
      · simp
  have hR :
      (∑ p' : Fin (a + b + 1),
        ⟪eb3 (r', s', t'), embed12LM a b c
          ((A' (EuclideanSpace.single p (1 : ℂ))) p' •
            EuclideanSpace.single (p', t) (1 : ℂ))⟫_ℂ) =
      if t' = t then (dickeEmbedLM a b (A' (EuclideanSpace.single p (1 : ℂ)))) (r', s') else 0 := by
    have hexp : A' (EuclideanSpace.single p (1 : ℂ)) =
        ∑ p' : Fin (a + b + 1), (A' (EuclideanSpace.single p (1 : ℂ))) p' •
          EuclideanSpace.single p' (1 : ℂ) := by
      have h := (EuclideanSpace.basisFun (Fin (a + b + 1)) ℂ).sum_repr
        (A' (EuclideanSpace.single p (1 : ℂ)))
      simpa [EuclideanSpace.basisFun_apply] using h.symm
    conv_rhs => rw [hexp, map_sum,
      ← EuclideanSpace.basisFun_inner (Fin (a + 1) × Fin (b + 1)) ℂ _ (r', s'), inner_sum]
    by_cases ht : t' = t
    · subst ht
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [map_smul, map_smul, inner_smul_right, inner_smul_right]
      congr 1
      simp only [eb3, EuclideanSpace.basisFun_inner, embed12LM_coord, dickeEmbedLM_coord,
        true_and]
    · rw [ite_eq_right ht]
      refine Finset.sum_eq_zero fun p' _ => ?_
      rw [map_smul, inner_smul_right]
      simp only [eb3, EuclideanSpace.basisFun_inner, embed12LM_coord, ht, false_and, ↓reduceIte,
        mul_zero]
  rw [hL, hR]
  have heq := LinearMap.congr_fun hint (EuclideanSpace.single p (1 : ℂ))
  simp only [LinearMap.comp_apply] at heq
  rw [heq]

private lemma lift23_right_embed12_intertwine (a b c : ℕ) (C : Module.End ℂ (SpinSpace c)) :
    lift23 a b c (liftRight b c C) ∘ₗ embed12LM a b c =
      embed12LM a b c ∘ₗ liftRight (a + b) c C := by
  apply (EuclideanSpace.basisFun (Fin (a + b + 1) × Fin (c + 1)) ℂ).toBasis.ext
  rintro ⟨p, t⟩
  apply ext_inner_left ℂ
  intro w
  let eb3 := EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ
  rw [← eb3.sum_repr' w]
  simp only [sum_inner, inner_smul_left]
  refine Finset.sum_congr rfl fun ⟨r', s', t'⟩ _ => ?_
  congr 1
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.comp_apply]
  rw [embed12LM_apply_single, liftRight_apply_single, map_sum, map_sum, inner_sum, inner_sum]
  rw [Finset.sum_eq_single (r', s'), Finset.sum_eq_single t']
  · rw [map_smul, inner_smul_right]
    simp only [eb3, EuclideanSpace.basisFun_inner, embed12LM_coord, true_and]
    split_ifs with hrs
    · rw [map_smul, PiLp.smul_apply, smul_eq_mul, lift23_coord, ite_eq_left rfl]
      have hc : (liftRight b c C (EuclideanSpace.single (s', t) (1 : ℂ))) (s', t') =
          (C (EuclideanSpace.single t (1 : ℂ))) t' := by
        rw [← EuclideanSpace.basisFun_inner (Fin (b + 1) × Fin (c + 1)) ℂ _ (s', t'),
          liftRight_apply_single, inner_sum, Finset.sum_eq_single t']
        · rw [inner_smul_right, EuclideanSpace.basisFun_inner]; simp
        · intro u _ hu
          rw [inner_smul_right, EuclideanSpace.basisFun_inner]
          have hne : (s', t') ≠ (s', u) := fun h => hu (congrArg Prod.snd h).symm
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hc, mul_comm]
    · simp
  · intro u _ hu
    rw [map_smul, inner_smul_right]
    simp only [eb3, EuclideanSpace.basisFun_inner, embed12LM_coord, Ne.symm hu, false_and,
      ↓reduceIte, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rintro ⟨r, s⟩ _ hne
    split_ifs
    · rw [map_smul, inner_smul_right]
      simp only [eb3, EuclideanSpace.basisFun_inner, lift23_coord]
      by_cases hr : r' = r
      · subst hr
        rw [ite_eq_left rfl]
        have hs : s' ≠ s := fun h => hne (by ext <;> simp [h])
        have h0 : (liftRight b c C (EuclideanSpace.single (s, t) (1 : ℂ))) (s', t') = 0 := by
          rw [← EuclideanSpace.basisFun_inner (Fin (b + 1) × Fin (c + 1)) ℂ _ (s', t'),
            liftRight_apply_single, inner_sum]
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [inner_smul_right, EuclideanSpace.basisFun_inner]
          have hne2 : (s', t') ≠ (s, u) := fun h => hs (congrArg Prod.fst h)
          simp [hne2]
        rw [h0, mul_zero]
      · rw [ite_eq_right hr, mul_zero]
    · simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma lift23_embed23_intertwine (a b c : ℕ)
    (B : Module.End ℂ (TwoSpinSpace b c)) (B' : Module.End ℂ (SpinSpace (b + c)))
    (hint : B ∘ₗ dickeEmbedLM b c = dickeEmbedLM b c ∘ₗ B') :
    lift23 a b c B ∘ₗ embed23LM a b c = embed23LM a b c ∘ₗ liftRight a (b + c) B' := by
  apply (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + c + 1)) ℂ).toBasis.ext
  rintro ⟨r, u⟩
  apply ext_inner_left ℂ
  intro w
  let eb3 := EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ
  rw [← eb3.sum_repr' w]
  simp only [sum_inner, inner_smul_left]
  refine Finset.sum_congr rfl fun ⟨r', s', t'⟩ _ => ?_
  congr 1
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.comp_apply]
  rw [embed23LM_apply_single, liftRight_apply_single, map_sum, map_sum, inner_sum, inner_sum]
  have hL :
      (∑ st : Fin (b + 1) × Fin (c + 1),
        ⟪eb3 (r', s', t'), lift23 a b c B
          (if st.1.1 + st.2.1 = u.1 then
            (dickeCoeff b c st.1.1 st.2.1 : ℂ) • EuclideanSpace.single (r, st.1, st.2) (1 : ℂ)
          else 0)⟫_ℂ) =
      if r' = r then (B (dickeEmbedLM b c (EuclideanSpace.single u (1 : ℂ)))) (s', t') else 0 := by
    rw [dickeEmbedLM_apply_single, map_sum,
      ← EuclideanSpace.basisFun_inner (Fin (b + 1) × Fin (c + 1)) ℂ _ (s', t'), inner_sum]
    by_cases hr : r' = r
    · subst hr
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun ⟨s, t⟩ _ => ?_
      split_ifs with hst
      · rw [map_smul, map_smul, inner_smul_right, inner_smul_right]
        congr 1
        simp only [eb3, EuclideanSpace.basisFun_inner, lift23_coord, ↓reduceIte]
      · simp
    · rw [ite_eq_right hr]
      refine Finset.sum_eq_zero fun ⟨s, t⟩ _ => ?_
      split_ifs
      · rw [map_smul, inner_smul_right]
        simp only [eb3, EuclideanSpace.basisFun_inner, lift23_coord, ite_eq_right hr, mul_zero]
      · simp
  have hR :
      (∑ u' : Fin (b + c + 1),
        ⟪eb3 (r', s', t'), embed23LM a b c
          ((B' (EuclideanSpace.single u (1 : ℂ))) u' •
            EuclideanSpace.single (r, u') (1 : ℂ))⟫_ℂ) =
      if r' = r then (dickeEmbedLM b c (B' (EuclideanSpace.single u (1 : ℂ)))) (s', t') else 0 := by
    have hexp : B' (EuclideanSpace.single u (1 : ℂ)) =
        ∑ u' : Fin (b + c + 1), (B' (EuclideanSpace.single u (1 : ℂ))) u' •
          EuclideanSpace.single u' (1 : ℂ) := by
      have h := (EuclideanSpace.basisFun (Fin (b + c + 1)) ℂ).sum_repr
        (B' (EuclideanSpace.single u (1 : ℂ)))
      simpa [EuclideanSpace.basisFun_apply] using h.symm
    conv_rhs => rw [hexp, map_sum,
      ← EuclideanSpace.basisFun_inner (Fin (b + 1) × Fin (c + 1)) ℂ _ (s', t'), inner_sum]
    by_cases hr : r' = r
    · subst hr
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [map_smul, map_smul, inner_smul_right, inner_smul_right]
      congr 1
      simp only [eb3, EuclideanSpace.basisFun_inner, embed23LM_coord, dickeEmbedLM_coord,
        true_and]
    · rw [ite_eq_right hr]
      refine Finset.sum_eq_zero fun u' _ => ?_
      rw [map_smul, inner_smul_right]
      simp only [eb3, EuclideanSpace.basisFun_inner, embed23LM_coord, hr, false_and, ↓reduceIte,
        mul_zero]
  rw [hL, hR]
  have heq := LinearMap.congr_fun hint (EuclideanSpace.single u (1 : ℂ))
  simp only [LinearMap.comp_apply] at heq
  rw [heq]

private lemma lift12_left_embed23_intertwine (a b c : ℕ) (A : Module.End ℂ (SpinSpace a)) :
    lift12 a b c (liftLeft a b A) ∘ₗ embed23LM a b c =
      embed23LM a b c ∘ₗ liftLeft a (b + c) A := by
  apply (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + c + 1)) ℂ).toBasis.ext
  rintro ⟨r, u⟩
  apply ext_inner_left ℂ
  intro w
  let eb3 := EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ
  rw [← eb3.sum_repr' w]
  simp only [sum_inner, inner_smul_left]
  refine Finset.sum_congr rfl fun ⟨r', s', t'⟩ _ => ?_
  congr 1
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.comp_apply]
  rw [embed23LM_apply_single, liftLeft_apply_single, map_sum, map_sum, inner_sum, inner_sum]
  rw [Finset.sum_eq_single (s', t'), Finset.sum_eq_single r']
  · rw [map_smul, inner_smul_right]
    simp only [eb3, EuclideanSpace.basisFun_inner, embed23LM_coord, true_and]
    split_ifs with hst
    · rw [map_smul, PiLp.smul_apply, smul_eq_mul, lift12_coord, ite_eq_left rfl]
      have ha : (liftLeft a b A (EuclideanSpace.single (r, s') (1 : ℂ))) (r', s') =
          (A (EuclideanSpace.single r (1 : ℂ))) r' := by
        rw [← EuclideanSpace.basisFun_inner (Fin (a + 1) × Fin (b + 1)) ℂ _ (r', s'),
          liftLeft_apply_single, inner_sum, Finset.sum_eq_single r']
        · rw [inner_smul_right, EuclideanSpace.basisFun_inner]; simp
        · intro r0 _ hr0
          rw [inner_smul_right, EuclideanSpace.basisFun_inner]
          have hne : (r', s') ≠ (r0, s') := fun h => hr0 (congrArg Prod.fst h).symm
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [ha, mul_comm]
    · simp
  · intro r0 _ hr0
    rw [map_smul, inner_smul_right]
    simp only [eb3, EuclideanSpace.basisFun_inner, embed23LM_coord, Ne.symm hr0, false_and,
      ↓reduceIte, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rintro ⟨s, t⟩ _ hne
    split_ifs
    · rw [map_smul, inner_smul_right]
      simp only [eb3, EuclideanSpace.basisFun_inner, lift12_coord]
      by_cases ht : t' = t
      · subst ht
        rw [ite_eq_left rfl]
        have hs : s' ≠ s := fun h => hne (by ext <;> simp [h])
        have h0 : (liftLeft a b A (EuclideanSpace.single (r, s) (1 : ℂ))) (r', s') = 0 := by
          rw [← EuclideanSpace.basisFun_inner (Fin (a + 1) × Fin (b + 1)) ℂ _ (r', s'),
            liftLeft_apply_single, inner_sum]
          refine Finset.sum_eq_zero fun r0 _ => ?_
          rw [inner_smul_right, EuclideanSpace.basisFun_inner]
          have hne2 : (r', s') ≠ (r0, s) := fun h => hs (congrArg Prod.snd h)
          simp [hne2]
        rw [h0, mul_zero]
      · rw [ite_eq_right ht, mul_zero]
    · simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma tot3Sz_embed12 (a b c : ℕ) :
    tot3Sz a b c ∘ₗ embed12LM a b c = embed12LM a b c ∘ₗ twoSpinSz (a + b) c := by
  unfold tot3Sz
  rw [LinearMap.add_comp,
    lift12_embed12_intertwine a b c _ _ (twoSpinSz_dickeEmbed a b),
    lift23_right_embed12_intertwine a b c (spinSz c)]
  unfold twoSpinSz
  rw [LinearMap.comp_add]

lemma tot3Sp_embed12 (a b c : ℕ) :
    tot3Sp a b c ∘ₗ embed12LM a b c = embed12LM a b c ∘ₗ twoSpinSp (a + b) c := by
  unfold tot3Sp
  rw [LinearMap.add_comp,
    lift12_embed12_intertwine a b c _ _ (twoSpinSp_dickeEmbed a b),
    lift23_right_embed12_intertwine a b c (spinSp c)]
  unfold twoSpinSp
  rw [LinearMap.comp_add]

lemma tot3Sm_embed12 (a b c : ℕ) :
    tot3Sm a b c ∘ₗ embed12LM a b c = embed12LM a b c ∘ₗ twoSpinSm (a + b) c := by
  unfold tot3Sm
  rw [LinearMap.add_comp,
    lift12_embed12_intertwine a b c _ _ (twoSpinSm_dickeEmbed a b),
    lift23_right_embed12_intertwine a b c (spinSm c)]
  unfold twoSpinSm
  rw [LinearMap.comp_add]

lemma tot3Sm_pow_embed12 (a b c t : ℕ) (x : TwoSpinSpace (a + b) c) :
    (tot3Sm a b c ^ t) (embed12LM a b c x) = embed12LM a b c ((twoSpinSm (a + b) c ^ t) x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    exact LinearMap.congr_fun (tot3Sm_embed12 a b c) _

lemma tot3Sz_embed23 (a b c : ℕ) :
    tot3Sz a b c ∘ₗ embed23LM a b c = embed23LM a b c ∘ₗ twoSpinSz a (b + c) := by
  rw [tot3Sz_eq_23, LinearMap.add_comp,
    lift12_left_embed23_intertwine a b c (spinSz a),
    lift23_embed23_intertwine a b c _ _ (twoSpinSz_dickeEmbed b c)]
  unfold twoSpinSz
  rw [LinearMap.comp_add]

lemma tot3Sp_embed23 (a b c : ℕ) :
    tot3Sp a b c ∘ₗ embed23LM a b c = embed23LM a b c ∘ₗ twoSpinSp a (b + c) := by
  rw [tot3Sp_eq_23, LinearMap.add_comp,
    lift12_left_embed23_intertwine a b c (spinSp a),
    lift23_embed23_intertwine a b c _ _ (twoSpinSp_dickeEmbed b c)]
  unfold twoSpinSp
  rw [LinearMap.comp_add]

lemma tot3Sm_embed23 (a b c : ℕ) :
    tot3Sm a b c ∘ₗ embed23LM a b c = embed23LM a b c ∘ₗ twoSpinSm a (b + c) := by
  rw [tot3Sm_eq_23, LinearMap.add_comp,
    lift12_left_embed23_intertwine a b c (spinSm a),
    lift23_embed23_intertwine a b c _ _ (twoSpinSm_dickeEmbed b c)]
  unfold twoSpinSm
  rw [LinearMap.comp_add]

lemma tot3Sm_pow_embed23 (a b c t : ℕ) (x : TwoSpinSpace a (b + c)) :
    (tot3Sm a b c ^ t) (embed23LM a b c x) = embed23LM a b c ((twoSpinSm a (b + c) ^ t) x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    exact LinearMap.congr_fun (tot3Sm_embed23 a b c) _

/-! ### Coupled Orthonormal Bases `u12` and `u23` of `im P12` and `im P23` -/

/-- Coupled orthonormal basis vectors `u12` spanning `im (P12 a b c)`. -/
noncomputable def u12 (a b c : ℕ) (idx : CGIdx (a + b) c) : ThreeSpinSpace a b c :=
  embed12 a b c (cgVec (a + b) c idx)

/-- Coupled orthonormal basis vectors `u23` spanning `im (P23 a b c)`. -/
noncomputable def u23 (a b c : ℕ) (idx : CGIdx a (b + c)) : ThreeSpinSpace a b c :=
  embed23 a b c (cgVec a (b + c) idx)

lemma u12_orthonormal (a b c : ℕ) : Orthonormal ℂ (u12 a b c) := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold u12
  exact (embed12LM_inner a b c _ _).trans ((orthonormal_iff_ite.mp (cgVec_orthonormal (a + b) c)) i j)

lemma u23_orthonormal (a b c : ℕ) : Orthonormal ℂ (u23 a b c) := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold u23
  exact (embed23LM_inner a b c _ _).trans ((orthonormal_iff_ite.mp (cgVec_orthonormal a (b + c))) i j)

lemma P12_eq_sum_u12 (a b c : ℕ) (x : ThreeSpinSpace a b c) :
    P12 a b c x = ∑ idx : CGIdx (a + b) c, ⟪u12 a b c idx, x⟫_ℂ • u12 a b c idx := by
  rw [P12_eq_embed12_proj, LinearMap.comp_apply]
  conv_lhs =>
    rw [← (cgBasis (a + b) c).sum_repr' (LinearMap.adjoint (embed12 a b c).toLinearMap x)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [map_smul, cgBasis_apply, LinearMap.adjoint_inner_right]
  rfl

lemma P23_eq_sum_u23 (a b c : ℕ) (x : ThreeSpinSpace a b c) :
    P23 a b c x = ∑ idx : CGIdx a (b + c), ⟪u23 a b c idx, x⟫_ℂ • u23 a b c idx := by
  rw [P23_eq_embed23_proj, LinearMap.comp_apply]
  conv_lhs =>
    rw [← (cgBasis a (b + c)).sum_repr' (LinearMap.adjoint (embed23 a b c).toLinearMap x)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [map_smul, cgBasis_apply, LinearMap.adjoint_inner_right]
  rfl

lemma P12_apply_u12 (a b c : ℕ) (idx : CGIdx (a + b) c) :
    P12 a b c (u12 a b c idx) = u12 a b c idx := by
  rw [P12_eq_sum_u12, Finset.sum_eq_single idx]
  · rw [(orthonormal_iff_ite.mp (u12_orthonormal a b c)) idx idx, ite_eq_left rfl, one_smul]
  · intro j _ hj
    rw [(orthonormal_iff_ite.mp (u12_orthonormal a b c)) j idx, ite_eq_right hj, zero_smul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma P23_apply_u23 (a b c : ℕ) (idx : CGIdx a (b + c)) :
    P23 a b c (u23 a b c idx) = u23 a b c idx := by
  rw [P23_eq_sum_u23, Finset.sum_eq_single idx]
  · rw [(orthonormal_iff_ite.mp (u23_orthonormal a b c)) idx idx, ite_eq_left rfl, one_smul]
  · intro j _ hj
    rw [(orthonormal_iff_ite.mp (u23_orthonormal a b c)) j idx, ite_eq_right hj, zero_smul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma range_P12_eq_span_u12 (a b c : ℕ) :
    LinearMap.range (P12 a b c) = Submodule.span ℂ (Set.range (u12 a b c)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [P12_eq_sum_u12]
    exact Submodule.sum_mem _ fun idx _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    exact ⟨u12 a b c idx, P12_apply_u12 a b c idx⟩

lemma range_P23_eq_span_u23 (a b c : ℕ) :
    LinearMap.range (P23 a b c) = Submodule.span ℂ (Set.range (u23 a b c)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [P23_eq_sum_u23]
    exact Submodule.sum_mem _ fun idx _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    exact ⟨u23 a b c idx, P23_apply_u23 a b c idx⟩

lemma finrank_range_P12 (a b c : ℕ) :
    Module.finrank ℂ (LinearMap.range (P12 a b c)) = (a + b + 1) * (c + 1) := by
  rw [range_P12_eq_span_u12, finrank_span_eq_card (u12_orthonormal a b c).linearIndependent,
    card_CGIdx (a + b) c, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

lemma finrank_range_P23 (a b c : ℕ) :
    Module.finrank ℂ (LinearMap.range (P23 a b c)) = (a + 1) * (b + c + 1) := by
  rw [range_P23_eq_span_u23, finrank_span_eq_card (u23_orthonormal a b c).linearIndependent,
    card_CGIdx a (b + c), finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

lemma tot3Casimir_u12 (a b c : ℕ) (idx : CGIdx (a + b) c) :
    tot3Casimir a b c (u12 a b c idx) =
      ((((a + b + c - 2 * idx.1.1 : ℕ) : ℂ) / 2) *
        (((a + b + c - 2 * idx.1.1 : ℕ) : ℂ) / 2 + 1)) • u12 a b c idx := by
  unfold tot3Casimir u12 cgVec
  change (tot3Su2Rep a b c).casimir
    (embed12LM a b c ((((Real.sqrt (Su2Rep.ladderFactor (a + b + c - 2 * idx.1.1) idx.2.1) *
      ‖hwVec (a + b) c idx.1.1 (Nat.lt_succ_iff.mp idx.1.2)‖)⁻¹ : ℝ) : ℂ) •
      ((twoSpinSm (a + b) c ^ idx.2.1) (hwVec (a + b) c idx.1.1 (Nat.lt_succ_iff.mp idx.1.2))))) = _
  rw [map_smul, map_smul, ← tot3Sm_pow_embed12]
  have hk : idx.1.1 ≤ min (a + b) c := Nat.lt_succ_iff.mp idx.1.2
  have hsp : (tot3Su2Rep a b c).Sp (embed12LM a b c (hwVec (a + b) c idx.1.1 hk)) = 0 := by
    change tot3Sp a b c (embed12LM a b c (hwVec (a + b) c idx.1.1 hk)) = 0
    have h := LinearMap.congr_fun (tot3Sp_embed12 a b c) (hwVec (a + b) c idx.1.1 hk)
    simp only [LinearMap.comp_apply] at h
    rw [h, twoSpinSp_hwVec, map_zero]
  have hsz : (tot3Su2Rep a b c).Sz (embed12LM a b c (hwVec (a + b) c idx.1.1 hk)) =
      (((a + b + c - 2 * idx.1.1 : ℕ) : ℂ) / 2) • embed12LM a b c (hwVec (a + b) c idx.1.1 hk) := by
    change tot3Sz a b c (embed12LM a b c (hwVec (a + b) c idx.1.1 hk)) = _
    have h := LinearMap.congr_fun (tot3Sz_embed12 a b c) (hwVec (a + b) c idx.1.1 hk)
    simp only [LinearMap.comp_apply] at h
    rw [h, twoSpinSz_hwVec, map_smul]
  have hcas := (tot3Su2Rep a b c).casimir_pow_Sm hsp hsz idx.2.1
  change (tot3Su2Rep a b c).casimir
    ((tot3Sm a b c ^ idx.2.1) (embed12LM a b c (hwVec (a + b) c idx.1.1 hk))) =
    ((((a + b + c - 2 * idx.1.1 : ℕ) : ℂ) / 2) *
      (((a + b + c - 2 * idx.1.1 : ℕ) : ℂ) / 2 + 1)) •
      ((tot3Sm a b c ^ idx.2.1) (embed12LM a b c (hwVec (a + b) c idx.1.1 hk))) at hcas
  rw [hcas, smul_comm, tot3Sm_pow_embed12, ← map_smul]
  rfl

lemma tot3Sz_u12 (a b c : ℕ) (idx : CGIdx (a + b) c) :
    tot3Sz a b c (u12 a b c idx) =
      ((((a + b + c - 2 * idx.1.1 : ℕ) : ℂ) / 2) - (idx.2.1 : ℂ)) • u12 a b c idx := by
  unfold u12
  have h := LinearMap.congr_fun (tot3Sz_embed12 a b c) (cgVec (a + b) c idx)
  simp only [LinearMap.comp_apply] at h
  change tot3Sz a b c (embed12LM a b c (cgVec (a + b) c idx)) = _
  rw [h, twoSpinSz_cgVec, map_smul]
  rfl

lemma tot3Casimir_u23 (a b c : ℕ) (idx : CGIdx a (b + c)) :
    tot3Casimir a b c (u23 a b c idx) =
      ((((a + b + c - 2 * idx.1.1 : ℕ) : ℂ) / 2) *
        (((a + b + c - 2 * idx.1.1 : ℕ) : ℂ) / 2 + 1)) • u23 a b c idx := by
  have hadd : a + (b + c) = a + b + c := (Nat.add_assoc a b c).symm
  unfold tot3Casimir u23 cgVec
  change (tot3Su2Rep a b c).casimir
    (embed23LM a b c ((((Real.sqrt (Su2Rep.ladderFactor (a + (b + c) - 2 * idx.1.1) idx.2.1) *
      ‖hwVec a (b + c) idx.1.1 (Nat.lt_succ_iff.mp idx.1.2)‖)⁻¹ : ℝ) : ℂ) •
      ((twoSpinSm a (b + c) ^ idx.2.1) (hwVec a (b + c) idx.1.1 (Nat.lt_succ_iff.mp idx.1.2))))) = _
  rw [map_smul, map_smul, ← tot3Sm_pow_embed23]
  have hk : idx.1.1 ≤ min a (b + c) := Nat.lt_succ_iff.mp idx.1.2
  have hsp : (tot3Su2Rep a b c).Sp (embed23LM a b c (hwVec a (b + c) idx.1.1 hk)) = 0 := by
    change tot3Sp a b c (embed23LM a b c (hwVec a (b + c) idx.1.1 hk)) = 0
    have h := LinearMap.congr_fun (tot3Sp_embed23 a b c) (hwVec a (b + c) idx.1.1 hk)
    simp only [LinearMap.comp_apply] at h
    rw [h, twoSpinSp_hwVec, map_zero]
  have hsz : (tot3Su2Rep a b c).Sz (embed23LM a b c (hwVec a (b + c) idx.1.1 hk)) =
      (((a + b + c - 2 * idx.1.1 : ℕ) : ℂ) / 2) • embed23LM a b c (hwVec a (b + c) idx.1.1 hk) := by
    change tot3Sz a b c (embed23LM a b c (hwVec a (b + c) idx.1.1 hk)) = _
    have h := LinearMap.congr_fun (tot3Sz_embed23 a b c) (hwVec a (b + c) idx.1.1 hk)
    simp only [LinearMap.comp_apply] at h
    rw [h, twoSpinSz_hwVec, map_smul]
    have hM : a + (b + c) - 2 * idx.1.1 = a + b + c - 2 * idx.1.1 := by omega
    rw [hM]
  have hcas := (tot3Su2Rep a b c).casimir_pow_Sm hsp hsz idx.2.1
  change (tot3Su2Rep a b c).casimir
    ((tot3Sm a b c ^ idx.2.1) (embed23LM a b c (hwVec a (b + c) idx.1.1 hk))) =
    ((((a + b + c - 2 * idx.1.1 : ℕ) : ℂ) / 2) *
      (((a + b + c - 2 * idx.1.1 : ℕ) : ℂ) / 2 + 1)) •
      ((tot3Sm a b c ^ idx.2.1) (embed23LM a b c (hwVec a (b + c) idx.1.1 hk))) at hcas
  rw [hcas, smul_comm, tot3Sm_pow_embed23, ← map_smul]
  rfl

lemma tot3Sz_u23 (a b c : ℕ) (idx : CGIdx a (b + c)) :
    tot3Sz a b c (u23 a b c idx) =
      ((((a + b + c - 2 * idx.1.1 : ℕ) : ℂ) / 2) - (idx.2.1 : ℂ)) • u23 a b c idx := by
  unfold u23
  have h := LinearMap.congr_fun (tot3Sz_embed23 a b c) (cgVec a (b + c) idx)
  simp only [LinearMap.comp_apply] at h
  change tot3Sz a b c (embed23LM a b c (cgVec a (b + c) idx)) = _
  rw [h, twoSpinSz_cgVec, map_smul]
  have hM : a + (b + c) - 2 * idx.1.1 = a + b + c - 2 * idx.1.1 := by omega
  congr 1
  congr 1
  exact congrArg (fun n : ℕ => ((n : ℂ) / 2)) hM

end AKLT
