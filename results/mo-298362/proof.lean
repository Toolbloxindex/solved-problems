-- sprint: S126
-- model: gpt-6.2-sol
-- The twisted matrix model adapts the earlier factory attempt on this target.
import OMAStatements.S_mo_298362


open Matrix

namespace OMA

universe u v

lemma mo298362_norm_of_line {F : Type v} [Field F] {V : Type u}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (σ : F ≃+* F) (T : V → V) (x : F)
    (hsmul : ∀ a w, T (a • w) = σ a • T w)
    (hcube : ∀ w, T (T (T w)) = x • w)
    (W : Submodule F V) (hdim : Module.finrank F W = 1)
    (hstable : ∀ w ∈ W, T w ∈ W) :
    ∃ a : F, a * σ a * σ (σ a) = x := by
  let b := Module.finBasisOfFinrankEq F W hdim
  let w : V := (b 0 : W)
  have hw : w ≠ 0 := by
    intro h
    apply b.ne_zero 0
    exact Subtype.ext h
  let t : W := ⟨T w, hstable w (b 0).property⟩
  let a := b.repr t 0
  have ht : a • w = T w := by
    have H := b.sum_repr t
    rw [Fin.sum_univ_one] at H
    exact congrArg (fun z : W => (z : V)) H
  refine ⟨a, ?_⟩
  have ht₂ : T (T w) = (σ a * a) • w := by
    calc
      T (T w) = T (a • w) := congrArg T ht.symm
      _ = σ a • T w := hsmul _ _
      _ = (σ a * a) • w := by rw [← smul_smul, ht]
  have H := hcube w
  rw [ht₂, hsmul] at H
  conv at H => lhs; rw [← ht]
  apply smul_left_injective F hw
  simpa only [map_mul, smul_smul, mul_comm, mul_left_comm, mul_assoc] using H

lemma mo298362_norm_of_singular {F : Type v} [Field F]
    (σ : F ≃+* F) (T : (Fin 3 → F) → Fin 3 → F) (x : F)
    (hsmul : ∀ a w, T (a • w) = σ a • T w)
    (hcube : ∀ w, T (T (T w)) = x • w)
    (A : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
    (hcomm : ∀ w, A (T w) = T (A w))
    (hT0 : T 0 = 0)
    (hA : A ≠ 0) (hs : LinearMap.det A = 0) :
    ∃ a : F, a * σ a * σ (σ a) = x := by
  have hk : A.ker ≠ ⊥ := LinearMap.det_eq_zero_iff_ker_ne_bot.mp hs
  have hr : A.range ≠ ⊥ := fun h => hA (LinearMap.range_eq_bot.mp h)
  have hdim := A.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  have hpk : Module.finrank F A.ker ≠ 0 := fun h => hk (Submodule.finrank_eq_zero.mp h)
  have hpr : Module.finrank F A.range ≠ 0 := fun h => hr (Submodule.finrank_eq_zero.mp h)
  by_cases hh : Module.finrank F A.ker = 1
  · apply mo298362_norm_of_line σ T x hsmul hcube A.ker hh
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    rw [hcomm, hw, hT0]
  · apply mo298362_norm_of_line σ T x hsmul hcube A.range (by omega)
    rintro w ⟨z, rfl⟩
    exact ⟨T z, hcomm z⟩

lemma mo298362_involutions {G : Type u} [Group G]
    (e : G ≃* Equiv.Perm (Fin 3)) (s t : G)
    (hs : (e s).IsSwap) (ht : (e t).IsSwap) (hne : s ≠ t) :
    s * s = 1 ∧ t * t = 1 ∧ (s * t) ^ 3 = 1 ∧ s * (s * t) * s = (s * t)⁻¹ := by
  have Hs : s * s = 1 := by
    apply e.injective
    simpa only [map_mul, map_one, pow_two] using (orderOf_dvd_iff_pow_eq_one.mp
      (show orderOf (e s) ∣ 2 by rw [hs.orderOf]))
  have Ht : t * t = 1 := by
    apply e.injective
    simpa only [map_mul, map_one, pow_two] using (orderOf_dvd_iff_pow_eq_one.mp
      (show orderOf (e t) ∣ 2 by rw [ht.orderOf]))
  have Hsi : s⁻¹ = s := by
    calc
      s⁻¹ = s⁻¹ * (s * s) := by rw [Hs, mul_one]
      _ = s := by simp [← mul_assoc]
  have Hti : t⁻¹ = t := by
    calc
      t⁻¹ = t⁻¹ * (t * t) := by rw [Ht, mul_one]
      _ = t := by simp [← mul_assoc]
  refine ⟨Hs, Ht, ?_, ?_⟩
  · apply e.injective
    rw [map_pow, map_one, map_mul]
    obtain ⟨i, j, hijne, hij⟩ := hs
    obtain ⟨k, l, hklne, hkl⟩ := ht
    rw [hij, hkl]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first | (exfalso; exact hijne (by decide)) | (exfalso; exact hklne (by decide)) | decide
  · rw [_root_.mul_inv_rev, Hsi, Hti, ← mul_assoc, Hs, one_mul]

section MatrixNorm

variable {F : Type v} [Field F]

def mo298362_shift (x : F) : Matrix (Fin 3) (Fin 3) F :=
  !![0, 0, x; 1, 0, 0; 0, 1, 0]

def mo298362_shiftInv (x : F) : Matrix (Fin 3) (Fin 3) F :=
  !![0, 1, 0; 0, 0, 1; x⁻¹, 0, 0]

def mo298362_reflection (x : F) : Matrix (Fin 3) (Fin 3) F :=
  !![1, 0, 0; 0, 0, x⁻¹; 0, x⁻¹, 0]

def mo298362_fixed (σ s : F ≃+* F) (x : F) : Subring (Matrix (Fin 3) (Fin 3) F) where
  carrier := {A | A * mo298362_shift x = mo298362_shift x * A.map σ ∧
                  A * mo298362_reflection x = mo298362_reflection x * A.map s}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change _ ∧ _ at hA hB ⊢
    constructor
    · rw [add_mul, Matrix.map_add, mul_add, hA.1, hB.1] <;> simp
    · rw [add_mul, Matrix.map_add, mul_add, hA.2, hB.2] <;> simp
  neg_mem' {A} hA := by
    change _ ∧ _ at hA ⊢
    constructor
    · rw [neg_mul, Matrix.map_neg, mul_neg, hA.1] <;> simp
    · rw [neg_mul, Matrix.map_neg, mul_neg, hA.2] <;> simp
  mul_mem' {A B} hA hB := by
    change _ ∧ _ at hA hB ⊢
    constructor
    · rw [mul_assoc, hB.1, ← mul_assoc, hA.1, mul_assoc, Matrix.map_mul]
    · rw [mul_assoc, hB.2, ← mul_assoc, hA.2, mul_assoc, Matrix.map_mul]

lemma mo298362_semilinear {n : Type u} [Fintype n] (σ : F ≃+* F)
    (Q : Matrix n n F) (a : F) (w : n → F) :
    Q *ᵥ (fun i => σ ((a • w) i)) = σ a • (Q *ᵥ (fun i => σ (w i))) := by
  rw [← Matrix.mulVec_smul]
  congr 1
  funext i
  simp [Pi.smul_apply]

lemma mo298362_twist_comm {n : Type u} [Fintype n] (σ : F ≃+* F)
    (Q A : Matrix n n F) (h : A * Q = Q * A.map σ) (w : n → F) :
    A *ᵥ (Q *ᵥ (fun i => σ (w i))) = Q *ᵥ (fun i => σ ((A *ᵥ w) i)) := by
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]
  congr 1
  funext i
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

lemma mo298362_shift_apply (x : F) (w : Fin 3 → F) :
    mo298362_shift x *ᵥ w = ![x * w 2, w 0, w 1] := by
  funext i
  fin_cases i <;>
    simp [mo298362_shift, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma mo298362_twist_cube (σ : F ≃+* F) (x : F)
    (hfix : σ x = x) (hσ : ∀ a, σ (σ (σ a)) = a) (w : Fin 3 → F) :
    let T := fun (y : Fin 3 → F) => mo298362_shift x *ᵥ (fun i => σ (y i))
    T (T (T w)) = x • w := by
  dsimp only
  simp only [mo298362_shift_apply]
  funext i
  fin_cases i <;> simp [hfix, hσ, Pi.smul_apply, map_mul]

lemma mo298362_fixed_nonsing (σ s : F ≃+* F) (x : F)
    (hfix : σ x = x) (hσ : ∀ a, σ (σ (σ a)) = a)
    (hnorm : ¬ ∃ a : F, a * σ a * σ (σ a) = x)
    {A : Matrix (Fin 3) (Fin 3) F} (hA : A ∈ mo298362_fixed σ s x)
    (hne : A ≠ 0) : A.det ≠ 0 := by
  intro hd
  apply hnorm
  have hc : A * mo298362_shift x = mo298362_shift x * A.map σ := hA.1
  have H := mo298362_norm_of_singular σ
    (fun w => mo298362_shift x *ᵥ (fun i => σ (w i))) x
    (mo298362_semilinear σ _) (mo298362_twist_cube σ x hfix hσ) (Matrix.toLin' A)
  apply H
  · exact mo298362_twist_comm σ _ A hc
  · simp [mo298362_shift_apply]
  · exact fun hz => hne (Matrix.toLin'.injective (by simpa using hz))
  · rwa [← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin']

end MatrixNorm


section PureCubic

variable {F : Type v} [Field F]

def mo298362_diag (σ : F ≃+* F) (a : F) : Matrix (Fin 3) (Fin 3) F :=
  diagonal ![a, σ a, σ (σ a)]

def mo298362_pure (σ : F ≃+* F) (x a : F) : Matrix (Fin 3) (Fin 3) F :=
  !![0, a, a*x; σ a, 0, σ a; σ (σ a)*x⁻¹, σ (σ a), 0]

lemma mo298362_diag_fixed (σ s : F ≃+* F) (x t : F)
    (hσ : ∀ a, σ (σ (σ a)) = a)
    (hs₁ : ∀ a, s (σ a) = σ (σ (s a)))
    (hs₂ : ∀ a, s (σ (σ a)) = σ (s a))
    (hst : s t = t) : mo298362_diag σ t ∈ mo298362_fixed σ s x := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [mo298362_diag, mo298362_shift, mo298362_reflection, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.diagonal_apply, hσ, hs₁, hs₂, hst] <;> ring

lemma mo298362_pure_fixed (σ s : F ≃+* F) (x a : F)
    (hx : x ≠ 0) (hfix : σ x = x) (hsx : s x = x⁻¹)
    (hσ : ∀ a, σ (σ (σ a)) = a)
    (hs₁ : ∀ a, s (σ a) = σ (σ (s a)))
    (hs₂ : ∀ a, s (σ (σ a)) = σ (s a))
    (hsa : s a = a) : mo298362_pure σ x a ∈ mo298362_fixed σ s x := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [mo298362_pure, mo298362_shift, mo298362_reflection, Matrix.mul_apply,
      Fin.sum_univ_three, hσ, hs₁, hs₂, hsa, hfix, hsx, map_mul, map_inv₀] <;>
    field_simp [hx]

lemma mo298362_pure_cube (σ : F ≃+* F) (x a : F) (hx : x ≠ 0)
    (h : a * σ a + a * σ (σ a) + σ a * σ (σ a) = 0) :
    mo298362_pure σ x a ^ 3 =
      Matrix.scalar (Fin 3) (a * σ a * σ (σ a) * (x + x⁻¹)) := by
  have H := Matrix.aeval_self_charpoly (mo298362_pure σ x a)
  have hp : (mo298362_pure σ x a).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (a * σ a * σ (σ a) * (x + x⁻¹)) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [Matrix.charmatrix, mo298362_pure, Matrix.scalar_apply,
      Matrix.diagonal_apply, Polynomial.C_mul, Polynomial.C_add]
    have hh := congrArg (Polynomial.C : F →+* Polynomial F) h
    simp only [map_add, map_mul, map_zero] at hh
    have hhx : Polynomial.C x * Polynomial.C (x⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    linear_combination -(Polynomial.X : Polynomial F) * hh -
      Polynomial.X * Polynomial.C a * Polynomial.C (σ (σ a)) * hhx
  rw [hp, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at H
  exact sub_eq_zero.mp H

lemma mo298362_pure_noncomm (σ : F ≃+* F) (x a t : F)
    (ha : a ≠ 0) (ht : σ t ≠ t) :
    mo298362_pure σ x a * mo298362_diag σ t ≠
      mo298362_diag σ t * mo298362_pure σ x a := by
  intro h
  have H := congrArg (fun M : Matrix (Fin 3) (Fin 3) F => M 0 1) h
  apply ht
  simp [mo298362_pure, mo298362_diag, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.diagonal_apply] at H
  exact mul_left_cancel₀ ha (H.trans (mul_comm t a))

lemma mo298362_trace_zero (σ s : F ≃+* F) (t : F)
    (hσ : ∀ a, σ (σ (σ a)) = a)
    (hs₁ : ∀ a, s (σ a) = σ (σ (s a)))
    (hs₂ : ∀ a, s (σ (σ a)) = σ (s a))
    (hst : s t = t) (ht : σ t ≠ t) :
    ∃ a : F, a ≠ 0 ∧ s a = a ∧
      a * σ a + a * σ (σ a) + σ a * σ (σ a) = 0 := by
  by_cases h3 : (3 : F) = 0
  · refine ⟨1, one_ne_zero, map_one s, ?_⟩
    simpa only [map_one, mul_one, show (1 : F) + 1 + 1 = 3 by ring] using h3
  let b := 3 * t - (t + σ t + σ (σ t))
  have hb : b ≠ 0 := by
    intro hz
    have h₁ : 3 * t = t + σ t + σ (σ t) := sub_eq_zero.mp hz
    have h₂ := congrArg σ h₁
    simp only [map_mul, map_ofNat, map_add] at h₂
    rw [hσ t] at h₂
    apply ht
    apply mul_left_cancel₀ h3
    calc
      3 * σ t = σ t + σ (σ t) + t := h₂
      _ = 3 * t := by rw [h₁]; ring
  have hsb : s b = b := by
    dsimp [b]
    simp only [map_sub, map_mul, map_ofNat, map_add, hs₁, hs₂, hst, hσ]
    ring
  have hsum : b + σ b + σ (σ b) = 0 := by
    dsimp [b]
    simp only [map_sub, map_mul, map_ofNat, map_add, hσ, hσ (σ t)]
    ring
  refine ⟨b⁻¹, inv_ne_zero hb, by rw [map_inv₀, hsb], ?_⟩
  simp only [map_inv₀]
  have hb₁ : σ b ≠ 0 := (map_ne_zero σ).mpr hb
  have hb₂ : σ (σ b) ≠ 0 := (map_ne_zero σ).mpr hb₁
  field_simp [hb, hb₁, hb₂]
  linear_combination hsum

end PureCubic

section DivisionModel

variable {F : Type v} [Field F]

lemma mo298362_twist_inv (σ : F ≃+* F) (Q A B : Matrix (Fin 3) (Fin 3) F)
    (h : A * Q = Q * A.map σ) (h₁ : A * B = 1) (h₂ : B * A = 1) :
    B * Q = Q * B.map σ := by
  have H := congrArg σ.toRingHom.mapMatrix h₁
  change (A * B).map σ = (1 : Matrix (Fin 3) (Fin 3) F).map σ at H
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero σ) (map_one σ)] at H
  calc
    B * Q = B * (Q * (A.map σ * B.map σ)) := by rw [H, mul_one]
    _ = B * ((Q * A.map σ) * B.map σ) := by rw [mul_assoc]
    _ = Q * B.map σ := by rw [← h, ← mul_assoc, ← mul_assoc, h₂, one_mul]

noncomputable def mo298362_division (σ s : F ≃+* F) (x : F)
    (hfix : σ x = x) (hσ : ∀ a, σ (σ (σ a)) = a)
    (hnorm : ¬ ∃ a : F, a * σ a * σ (σ a) = x) :
    DivisionRing (mo298362_fixed σ s x) := by
  apply DivisionRing.ofIsUnitOrEqZero
  intro a
  by_cases ha : a = 0
  · exact Or.inr ha
  left
  have hdet := mo298362_fixed_nonsing σ s x hfix hσ hnorm a.property
    (fun h => ha (Subtype.ext h))
  have hi := isUnit_iff_ne_zero.mpr hdet
  have h₁ := Matrix.mul_nonsing_inv a.val hi
  have h₂ := Matrix.nonsing_inv_mul a.val hi
  let b : mo298362_fixed σ s x :=
    ⟨a.val⁻¹, mo298362_twist_inv σ _ _ _ a.property.1 h₁ h₂,
      mo298362_twist_inv s _ _ _ a.property.2 h₁ h₂⟩
  exact ⟨⟨a, b, Subtype.ext h₁, Subtype.ext h₂⟩, rfl⟩

lemma mo298362_scalar_fixed (σ s : F ≃+* F) (x a : F)
    (hσ : σ a = a) (hs : s a = a) :
    Matrix.scalar (Fin 3) a ∈ mo298362_fixed σ s x := by
  have hmap (g : F ≃+* F) (hg : g a = a) :
      (Matrix.scalar (Fin 3) a).map g = Matrix.scalar (Fin 3) a := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, h, hg]
  exact ⟨by rw [hmap σ hσ]; exact Matrix.scalar_commute _ (mul_comm _) _,
    by rw [hmap s hs]; exact Matrix.scalar_commute _ (mul_comm _) _⟩

end DivisionModel

section Mobius

variable {D : Type v} [DivisionRing D]

def mo298362_conj (d : D) (hd : d ≠ 0) : D ≃+* D where
  toFun a := d * a * d⁻¹
  invFun a := d⁻¹ * a * d
  left_inv a := by simp [← mul_assoc, hd]
  right_inv a := by simp [← mul_assoc, hd]
  map_mul' a b := by simp [mul_assoc, ← mul_assoc d⁻¹ d b, hd]
  map_add' a b := by simp [mul_add, add_mul]

lemma mo298362_cycle_of_difference (φ : D ≃+* D)
    (hφ : ∀ a, φ (φ (φ a)) = a) (t : D) (ht : φ t ≠ t) :
    let u := φ t - t
    let z := u⁻¹ * φ u
    z ≠ 0 ∧ z ≠ -1 ∧ φ z = -z⁻¹ - 1 := by
  dsimp only
  let u := φ t - t
  have hu : u ≠ 0 := sub_ne_zero.mpr ht
  have hv : φ u ≠ 0 := (map_ne_zero φ).mpr hu
  have hw : φ (φ u) = -u - φ u := by
    dsimp [u]
    simp only [map_sub, hφ]
    abel
  change u⁻¹ * φ u ≠ 0 ∧ u⁻¹ * φ u ≠ -1 ∧ _
  refine ⟨mul_ne_zero (inv_ne_zero hu) hv, ?_, ?_⟩
  · intro H
    have H' := congrArg (u * ·) H
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul, mul_neg, mul_one] at H'
    exact ((map_ne_zero φ).mpr hv) (by rw [hw, H', sub_neg_eq_add, neg_add_cancel])
  · change φ (u⁻¹ * φ u) = _
    rw [map_mul, map_inv₀, hw, mul_sub, mul_neg, inv_mul_cancel₀ hv,
      _root_.mul_inv_rev, inv_inv]

lemma mo298362_difference_nonscalar {K : Type u} [Field K] [Algebra K D]
    (φ : D ≃+* D) (hφ : ∀ a, φ (φ (φ a)) = a)
    (hs : ∀ c : K, φ (algebraMap K D c) = algebraMap K D c)
    (t : D) (ht : φ t ≠ t) :
    ∃ b : D, φ b ≠ b ∧
      ¬ ∃ c : K, (φ b - b)⁻¹ * φ (φ b - b) = algebraMap K D c := by
  by_contra! H
  let u := φ t - t
  have hu : u ≠ 0 := sub_ne_zero.mpr ht
  obtain ⟨c, hc⟩ := H t ht
  change u⁻¹ * φ u = _ at hc
  have hcomm (a : K) (b : D) : algebraMap K D a * b = b * algebraMap K D a :=
    Algebra.commutes a b
  have he : φ u = algebraMap K D c * u := by
    rw [hcomm]
    have h := congrArg (u * ·) hc
    rwa [← mul_assoc, mul_inv_cancel₀ hu, one_mul] at h
  have hsum (a : D) : (φ a - a) + φ (φ a - a) + φ (φ (φ a - a)) = 0 := by
    simp only [map_sub, hφ]
    abel
  have hquad : ∀ (a : D) (r : K), a ≠ 0 → φ a = algebraMap K D r * a →
      a + φ a + φ (φ a) = 0 → r ^ 2 + r + 1 = 0 := by
    intro a r ha hr hh
    have hr₂ : φ (φ a) = (algebraMap K D r * algebraMap K D r) * a := by
      nth_rw 1 [hr]
      rw [map_mul, hs, hr, mul_assoc]
    rw [hr₂, hr] at hh
    have hh' : algebraMap K D (r ^ 2 + r + 1) * a = 0 := by
      simp only [map_add, map_one, pow_two, map_mul, add_mul, one_mul]
      simpa only [add_comm, add_left_comm, add_assoc] using hh
    exact (algebraMap K D).injective (by simpa using (mul_eq_zero.mp hh').resolve_right ha)
  have hcq : c ^ 2 + c + 1 = 0 := hquad u c hu he (hsum t)
  by_cases hc1 : c = 1
  · have h3 : (3 : K) = 0 := by rw [hc1] at hcq; linear_combination hcq
    have h3D : (3 : D) = 0 := by
      calc
        3 = algebraMap K D 3 := (map_ofNat _ _).symm
        _ = 0 := by rw [h3, map_zero]
    have h2D : (2 : D) ≠ 0 := by
      intro h2
      have hh : (3 : D) = 2 + 1 := by norm_num
      rw [h3D, h2, zero_add] at hh
      exact one_ne_zero hh.symm
    have hufu : φ u = u := by simpa [hc1] using he
    let w := φ (t*t) - t*t
    have hfwt : φ t = u + t := by dsimp [u]; abel
    have hw : φ w - w = 2 * (u*u) := by
      dsimp [w]
      simp only [map_sub, map_mul]
      have hft : φ (φ t) = u + (u+t) := by
        calc
          φ (φ t) = φ (u+t) := congrArg φ hfwt
          _ = u + (u+t) := by rw [map_add, hufu, hfwt]
      rw [hft, hfwt]
      noncomm_ring
    have hwn : φ w - w ≠ 0 := by rw [hw]; exact mul_ne_zero h2D (mul_ne_zero hu hu)
    have hwne : w ≠ 0 := by
      intro hz
      apply hwn
      simp [hz]
    obtain ⟨r, hr⟩ := H (t*t) (sub_ne_zero.mp hwne)
    change w⁻¹ * φ w = _ at hr
    have hre : φ w = algebraMap K D r * w := by
      rw [hcomm]
      have hh := congrArg (w * ·) hr
      rwa [← mul_assoc, mul_inv_cancel₀ hwne, one_mul] at hh
    have hrq := hquad w r hwne hre (hsum (t*t))
    have hr1 : r = 1 := by
      have hh : (r - 1)^2 = 0 := by linear_combination hrq - r * h3
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
    exact hwn (by simp [hre, hr1])
  · have hc0 : c ≠ 0 := by intro h; simp [h] at hcq
    have hcne : c ≠ c⁻¹ := by
      intro h
      have hh : c*c = 1 := by calc
        c*c = c*c⁻¹ := congrArg (c * ·) h
        _ = 1 := mul_inv_cancel₀ hc0
      apply hc1
      calc
        c = c * (c*c) := by rw [hh, mul_one]
        _ = 1 := by linear_combination (c-1)*hcq
    let w := φ u⁻¹ - u⁻¹
    have hw : w ≠ 0 := by
      intro hh
      have hh' := sub_eq_zero.mp hh
      rw [map_inv₀, _root_.inv_inj, he] at hh'
      apply hc1
      exact (algebraMap K D).injective (by simpa using (mul_right_cancel₀ hu (hh'.trans (one_mul u).symm)))
    have heinv : φ u⁻¹ = algebraMap K D c⁻¹ * u⁻¹ := by
      rw [map_inv₀, he, _root_.mul_inv_rev, ← map_inv₀, hcomm]
    have hwe : φ w = algebraMap K D c⁻¹ * w := by
      dsimp [w]
      rw [map_sub, heinv, map_mul, hs, mul_sub, heinv]
    have independ (a b : K) (hh : algebraMap K D a * u + algebraMap K D b * w = 0) :
        a = 0 ∧ b = 0 := by
      have h1 : algebraMap K D a * (algebraMap K D c * u) +
          algebraMap K D b * (algebraMap K D c⁻¹ * w) = 0 := by
        simpa only [map_add, map_mul, map_zero, hs, he, hwe] using congrArg φ hh
      have h2 : algebraMap K D c * (algebraMap K D a * u) +
          algebraMap K D c * (algebraMap K D b * w) = 0 := by
        simpa only [mul_add, mul_zero] using congrArg (algebraMap K D c * ·) hh
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul] at h1 h2
      rw [mul_comm c a] at h2
      have heq := add_left_cancel (h1.trans h2.symm)
      have h0 := (algebraMap K D).injective (mul_right_cancel₀ hw heq)
      have hb : b = 0 := by
        have hmul : b * (c⁻¹ - c) = 0 := by linear_combination h0
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (Ne.symm hcne))
      refine ⟨?_, hb⟩
      rw [hb, map_zero, zero_mul, add_zero] at hh
      exact (algebraMap K D).injective (by simpa using (mul_eq_zero.mp hh).resolve_right hu)
    have huv : u + w ≠ 0 := by
      intro hh
      have := (independ 1 1 (by simpa using hh)).1
      exact one_ne_zero this
    have he' : φ (t + u⁻¹) - (t + u⁻¹) = u + w := by
      rw [map_add]
      dsimp [u, w]
      abel
    obtain ⟨r, hr⟩ := H (t + u⁻¹) (sub_ne_zero.mp (ne_of_eq_of_ne he' huv))
    rw [he'] at hr
    have hh := congrArg ((u+w) * ·) hr
    change (u+w) * ((u+w)⁻¹ * φ (u+w)) = (u+w) * algebraMap K D r at hh
    rw [← mul_assoc (u+w), mul_inv_cancel₀ huv, one_mul] at hh
    rw [map_add, he, hwe, ← hcomm r (u+w), mul_add] at hh
    have hh' : algebraMap K D (c-r)*u + algebraMap K D (c⁻¹-r)*w = 0 := by
      simp only [map_sub, sub_mul]
      apply sub_eq_zero.mpr at hh
      rw [← hh]
      abel
    obtain ⟨ha, hb⟩ := independ _ _ hh'
    exact hcne ((sub_eq_zero.mp ha).trans (sub_eq_zero.mp hb).symm)

end Mobius

section GaloisData

variable {K : Type u} [Field K] {E : Type v} [Field E] [Algebra K E]

set_option maxHeartbeats 1000000 in
lemma mo298362_group_cases {G : Type u} [Group G]
    (e : G ≃* Equiv.Perm (Fin 3)) (s t : G)
    (hs : (e s).IsSwap) (ht : (e t).IsSwap) (hne : s ≠ t) (g : G) :
    g = 1 ∨ g = s ∨ g = t ∨ g = s*t ∨ g = t*s ∨ g = s*t*s := by
  have H (p : Equiv.Perm (Fin 3)) :
      p = 1 ∨ p = e s ∨ p = e t ∨ p = e s * e t ∨
        p = e t * e s ∨ p = e s * e t * e s := by
    obtain ⟨i, j, hijne, hij⟩ := hs
    obtain ⟨k, l, hklne, hkl⟩ := ht
    have Hne : Equiv.swap i j ≠ Equiv.swap k l := by
      intro h
      apply hne
      apply e.injective
      rwa [hij, hkl]
    rw [hij, hkl]
    revert p
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first
      | (exfalso; exact hijne (by decide))
      | (exfalso; exact hklne (by decide))
      | (exfalso; exact Hne (by decide))
      | decide
  simpa only [← map_one e, ← map_mul e, e.injective.eq_iff] using H (e g)

lemma mo298362_fixed_element [FiniteDimensional K E]
    (s t : E ≃ₐ[K] E) (hss : s*s = 1) (hst : s ≠ t) (ht : t ≠ 1) :
    ∃ a : E, s a = a ∧ (s*t) a ≠ a := by
  by_contra! h
  let H := Subgroup.zpowers s
  have Hσ : s*t ∈ H := by
    rw [← IntermediateField.fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
    intro a ha
    apply h a
    exact (IntermediateField.mem_fixedField_iff H a).mp ha s (Subgroup.mem_zpowers s)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp Hσ
  have h2 : s ^ (2 : ℤ) = 1 := by simpa [pow_two] using hss
  rw [zpow_eq_zpow_emod n h2] at hn
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0, zpow_zero] at hn
    apply hst
    apply mul_left_cancel (a := s)
    exact hss.trans hn
  · rw [h1, zpow_one] at hn
    apply ht
    apply mul_left_cancel (a := s)
    simpa using hn.symm

lemma mo298362_charpoly_twist (g : E ≃+* E)
    (A Q : Matrix (Fin 3) (Fin 3) E) (hQ : Q.det ≠ 0)
    (h : A * Q = Q * A.map g) :
    Polynomial.map g.toRingHom A.charpoly = A.charpoly := by
  have h₁ := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ)
  have h₂ := Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hQ)
  rw [← Matrix.charpoly_map]
  calc
    (A.map g).charpoly = ((A.map g) * (Q⁻¹ * Q)).charpoly := by rw [h₂, mul_one]
    _ = (Q * ((A.map g) * Q⁻¹)).charpoly := by rw [← mul_assoc, Matrix.charpoly_mul_comm]
    _ = A.charpoly := by rw [← mul_assoc, ← h, mul_assoc, h₁, mul_one]

lemma mo298362_charpoly_invariant
    (σ s : E ≃+* E) (x : E) (hx : x ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) E) (hA : A ∈ mo298362_fixed σ s x) :
    Polynomial.map σ.toRingHom A.charpoly = A.charpoly ∧
    Polynomial.map s.toRingHom A.charpoly = A.charpoly := by
  refine ⟨mo298362_charpoly_twist σ A _ ?_ hA.1,
    mo298362_charpoly_twist s A _ ?_ hA.2⟩
  · rw [Matrix.det_fin_three]
    simpa [mo298362_shift] using hx
  · rw [Matrix.det_fin_three]
    simpa [mo298362_reflection] using mul_ne_zero (inv_ne_zero hx) (inv_ne_zero hx)

lemma mo298362_all_invariant
    (e : (E ≃ₐ[K] E) ≃* Equiv.Perm (Fin 3)) (s t : E ≃ₐ[K] E)
    (hs : (e s).IsSwap) (ht : (e t).IsSwap) (hne : s ≠ t) (hss : s*s = 1)
    (p : Polynomial E)
    (hσ : Polynomial.map (s*t).toRingHom p = p)
    (hS : Polynomial.map s.toRingHom p = p) :
    ∀ g : E ≃ₐ[K] E, Polynomial.map g.toRingHom p = p := by
  have hm (a b : E ≃ₐ[K] E) :
      Polynomial.map (a*b).toRingHom p =
        Polynomial.map a.toRingHom (Polynomial.map b.toRingHom p) := by
    rw [Polynomial.map_map]
    rfl
  have ht' : Polynomial.map t.toRingHom p = p := by
    have H := hm s (s*t)
    rw [← mul_assoc, hss, one_mul, hσ, hS] at H
    exact H
  intro g
  rcases mo298362_group_cases e s t hs ht hne g with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Polynomial.map_id
  · exact hS
  · exact ht'
  · exact hσ
  · rw [hm, hS, ht']
  · rw [hm, hS, hσ]

end GaloisData

end OMA

open Matrix Polynomial Module End

namespace OMA

universe u v w

abbrev MoCubicMat (E : Type*) := Matrix (Fin 3) (Fin 3) E

section CubicWitness

variable {K : Type u} [Field K] {E : Type v} [Field E] [Algebra K E]

structure MoCubicWitness (σ s : E ≃+* E) (x : E) where
  A : MoCubicMat E
  R : MoCubicMat E
  U : MoCubicMat E
  S : MoCubicMat E
  fixedA : A ∈ mo298362_fixed σ s x
  nonscalar : ∀ a : K, A ≠ Matrix.scalar (Fin 3) (algebraMap K E a)
  leftInvA : R * A = 1
  leftInvU : S * U = 1
  conjugacy : A * U = U * (-R - 1)

private theorem moConj_cube {D : Type*} [DivisionRing D] {d : D} (hd : d ≠ 0)
    (hc : ∀ a : D, Commute (d^3) a) :
    ∀ a, mo298362_conj d hd (mo298362_conj d hd (mo298362_conj d hd a)) = a := by
  intro a
  change d * (d * (d * a * d⁻¹) * d⁻¹) * d⁻¹ = a
  calc
    _ = d^3 * a * (d⁻¹)^3 := by noncomm_ring
    _ = a := by rw [(hc a).eq, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hd), mul_one]

private theorem moConj_fixed {D : Type*} [DivisionRing D] {d : D} (hd : d ≠ 0) (t : D) :
    mo298362_conj d hd t = t ↔ d*t = t*d := by
  change d * t * d⁻¹ = t ↔ d*t = t*d
  constructor
  · intro h
    calc
      d*t = (d*t*d⁻¹)*d := by rw [mul_assoc (d*t), inv_mul_cancel₀ hd, mul_one]
      _ = t*d := congrArg (· * d) h
  · intro h
    rw [h, mul_assoc, mul_inv_cancel₀ hd, mul_one]

private theorem moMap_conjugacy {D R : Type*} [DivisionRing D] [Ring R]
    (j : D →+* R) {d z : D} (hd : d ≠ 0)
    (hz : mo298362_conj d hd z = -z⁻¹ - 1) :
    j z * j d⁻¹ = j d⁻¹ * (-j z⁻¹ - 1) := by
  have he : z * d⁻¹ = d⁻¹ * (-z⁻¹ - 1) := by
    rw [← hz]
    change z * d⁻¹ = d⁻¹ * (d * z * d⁻¹)
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  simpa only [map_mul,map_sub,map_neg,map_one] using congrArg j he

private theorem moCubic_construct (σ s : E ≃ₐ[K] E) (x : E) (hx : x ≠ 0)
    (hfix : σ x = x) (hsx : s x = x⁻¹) (hσ : ∀ a, σ (σ (σ a)) = a)
    (hs₁ : ∀ a, s (σ a) = σ (σ (s a))) (hs₂ : ∀ a, s (σ (σ a)) = σ (s a))
    (hnorm : ¬ ∃ a : E, a * σ a * σ (σ a) = x)
    (t : E) (hst : s t = t) (ht : σ t ≠ t) :
    Nonempty (MoCubicWitness (K := K) σ.toRingEquiv s.toRingEquiv x) := by
  let fiber := mo298362_fixed σ.toRingEquiv s.toRingEquiv x
  let D := ↥fiber
  letI : DivisionRing D := mo298362_division _ _ x hfix hσ hnorm
  let scalar : K →+* D :=
    ((Matrix.scalar (Fin 3)).comp (algebraMap K E)).codRestrict fiber
      (fun a => mo298362_scalar_fixed _ _ _ _ (σ.commutes a) (s.commutes a))
  have hscomm (a : K) (b : D) : scalar a*b = b*scalar a := by
    apply Subtype.ext
    exact Matrix.scalar_commute _ (mul_comm _) _
  letI : Algebra K D := scalar.toAlgebra' hscomm
  obtain ⟨a, ha, hsa, hzero⟩ :=
    mo298362_trace_zero σ.toRingEquiv s.toRingEquiv t hσ hs₁ hs₂ hst ht
  let d : D := ⟨mo298362_pure σ.toRingEquiv x a,
    mo298362_pure_fixed _ _ _ _ hx hfix hsx hσ hs₁ hs₂ hsa⟩
  let tD : D := ⟨mo298362_diag σ.toRingEquiv t, mo298362_diag_fixed _ _ _ _ hσ hs₁ hs₂ hst⟩
  have hnoncomm : d * tD ≠ tD * d := by
    intro he
    exact mo298362_pure_noncomm σ.toRingEquiv x a t ha ht
      (congrArg (fun z : D => z.val) he)
  have hd : d ≠ 0 := by
    intro he
    apply hnoncomm
    rw [he]
    apply Subtype.ext
    change (0 : MoCubicMat E) * tD.val = tD.val * 0
    simp
  let φ := mo298362_conj d hd
  have hφt : φ tD ≠ tD := fun he => hnoncomm ((moConj_fixed hd tD).mp he)
  have hCube (b : D) : Commute (d^3) b := by
    apply Subtype.ext
    change d.val ^ 3 * b.val = b.val * (d.val ^ 3)
    rw [mo298362_pure_cube σ.toRingEquiv x a hx hzero]
    exact Matrix.scalar_commute _ (mul_comm _) _
  have hφ := moConj_cube hd hCube
  have hφscalar (c : K) : φ (algebraMap K D c) = algebraMap K D c := by
    exact (moConj_fixed hd (scalar c)).mpr (hscomm c d).symm
  obtain ⟨b, hb, hnon⟩ := mo298362_difference_nonscalar φ hφ hφscalar tD hφt
  let z : D := (φ b - b)⁻¹ * φ (φ b - b)
  have hz : z ≠ 0 := (mo298362_cycle_of_difference φ hφ b hb).1
  have hzφ : φ z = -z⁻¹ - 1 := (mo298362_cycle_of_difference φ hφ b hb).2.2
  let j : D →+* MoCubicMat E := fiber.subtype
  refine ⟨⟨j z, j z⁻¹, j d⁻¹, j d, z.property, ?_, ?_, ?_, ?_⟩⟩
  · intro c h
    exact hnon ⟨c, Subtype.ext h⟩
  · rw [← map_mul, inv_mul_cancel₀ hz, map_one]
  · rw [← map_mul, mul_inv_cancel₀ hd, map_one]
  · exact moMap_conjugacy j hd hzφ

end CubicWitness

end OMA

open Matrix Polynomial Module End

namespace OMA

universe u v w

section CubicPolynomial

variable {K : Type u} [Field K] {E : Type v} [Field E] [Algebra K E]

private theorem moCharpoly_descend [IsGalois K E] [FiniteDimensional K E]
    (e : (E ≃ₐ[K] E) ≃* Equiv.Perm (Fin 3)) (s t : E ≃ₐ[K] E)
    (hs : (e s).IsSwap) (ht : (e t).IsSwap) (hne : s ≠ t) (hss : s*s = 1)
    (x : E) (hx : x ≠ 0) (hfix : (s*t) x = x) (hσ : ∀ a, (s*t) ((s*t) ((s*t) a)) = a)
    (hnorm : ¬ ∃ a : E, a * (s*t) a * (s*t) ((s*t) a) = x)
    (W : MoCubicWitness (K := K) (s*t).toRingEquiv s.toRingEquiv x) :
    ∃ p : K[X], p.map (algebraMap K E) = W.A.charpoly ∧ p.Monic ∧ p.natDegree = 3 ∧ Irreducible p := by
  obtain ⟨hAσ,hAs⟩ := mo298362_charpoly_invariant _ _ x hx W.A W.fixedA
  have hp := mo298362_all_invariant e s t hs ht hne hss W.A.charpoly hAσ hAs
  have hCoeff (i : ℕ) : ∃ c : K, algebraMap K E c = W.A.charpoly.coeff i := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := E) _).mpr
    intro g
    change g.toRingHom (W.A.charpoly.coeff i) = _
    have H := congrArg (fun p : E[X] => p.coeff i) (hp g)
    simpa only [Polynomial.coeff_map] using H
  choose c hc using hCoeff
  let p : K[X] := ∑ j ∈ Finset.range 4, Polynomial.monomial j (c j)
  have hdegA : W.A.charpoly.natDegree = 3 := by simp
  have hmap : p.map (algebraMap K E) = W.A.charpoly := by
    ext i
    simp only [p, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    by_cases hi : i < 4
    · simpa only [Finset.mem_range, hi, if_pos] using hc i
    · simp [Finset.mem_range, hi,
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := W.A.charpoly)
          (by omega : W.A.charpoly.natDegree < i)]
  have hdeg : p.natDegree = 3 := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective, hmap, hdegA]
  have hmonic : p.Monic :=
    Polynomial.monic_map_iff.mp (hmap.symm ▸ W.A.charpoly_monic)
  refine ⟨p,hmap,hmonic,hdeg,?_⟩
  apply (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega) hdeg.le).mpr
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  have hr : IsRoot p a := (Polynomial.mem_roots hmonic.ne_zero).mp ha
  have hzero : (Matrix.scalar (Fin 3) (algebraMap K E a) - W.A).det = 0 := by
    rw [← Matrix.eval_charpoly, ← hmap, Polynomial.eval_map_apply, hr.eq_zero, map_zero]
  have hmem : (Matrix.scalar (Fin 3) (algebraMap K E a) - W.A) ∈
      mo298362_fixed (s*t).toRingEquiv s.toRingEquiv x :=
    sub_mem (mo298362_scalar_fixed _ _ _ _ ((s*t).commutes a) (s.commutes a)) W.fixedA
  exact mo298362_fixed_nonsing _ _ x hfix hσ hnorm hmem
    (sub_ne_zero.mpr (Ne.symm (W.nonscalar a))) hzero

private theorem moRoot_eigen {L : Type w} [Field L] (A : MoCubicMat L) (r : L) :
    A.charpoly.IsRoot r ↔ ∃ z : Fin 3 → L, z ≠ 0 ∧ A *ᵥ z = r • z := by
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨z,hz,h0⟩
    exact ⟨z,h0,Module.End.mem_eigenspace_iff.mp hz⟩
  · rintro ⟨z,h0,hz⟩
    exact ⟨z,Module.End.mem_eigenspace_iff.mpr hz,h0⟩

private def moMobius {L : Type*} [Field L] (r : L) : L := -r⁻¹ - 1

private theorem moMobius_map {F L : Type*} [Field F] [Field L] (f : F →+* L) (r : F) :
    f (moMobius r) = moMobius (f r) := by simp [moMobius, map_inv₀]

private theorem moMobius_period {L : Type*} [Field L] {r : L} (h0 : r ≠ 0) (h1 : r ≠ -1) :
    moMobius (moMobius (moMobius r)) = r := by
  have h : r + 1 ≠ 0 := by exact fun he => h1 (eq_neg_of_add_eq_zero_left he)
  have h₂ : moMobius (moMobius r) = -(r + 1)⁻¹ := by
    have h₁ : moMobius r = -(r+1) / r := by
      unfold moMobius
      field_simp [h0]
      <;> ring
    rw [moMobius, h₁]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_neg, inv_inv]
    field_simp [h]
    <;> ring
  change moMobius (moMobius (moMobius r)) = r
  rw [h₂]
  unfold moMobius
  rw [inv_neg, inv_inv, neg_neg, add_sub_cancel_right]

private theorem moMatrix_root_properties {L : Type w} [Field L]
    (A R U S : MoCubicMat L) (hA : R * A = 1) (hU : S * U = 1)
    (hC : A * U = U * (-R - 1)) {r : L} (hr : A.charpoly.IsRoot r) :
    r ≠ 0 ∧ A.charpoly.IsRoot (moMobius r) := by
  obtain ⟨z,hz,hzA⟩ := (moRoot_eigen A r).mp hr
  have hW : r • (R *ᵥ z) = z := by
    rw [← Matrix.mulVec_smul, ← hzA, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  have h0 : r ≠ 0 := by
    intro h
    apply hz
    simpa only [h, zero_smul] using hW.symm
  have hR : R *ᵥ z = r⁻¹ • z := by
    calc
      R *ᵥ z = r⁻¹ • (r • (R *ᵥ z)) := (inv_smul_smul₀ h0 _).symm
      _ = r⁻¹ • z := congrArg (r⁻¹ • ·) hW
  have hUz : U *ᵥ z ≠ 0 := by
    intro hh
    apply hz
    calc
      z = S *ᵥ (U *ᵥ z) := by rw [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]
      _ = 0 := by rw [hh,Matrix.mulVec_zero]
  refine ⟨h0,(moRoot_eigen A _).mpr ⟨U *ᵥ z,hUz,?_⟩⟩
  rw [Matrix.mulVec_mulVec, hC, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    Matrix.neg_mulVec, hR, Matrix.one_mulVec]
  have h : -(r⁻¹ • z) - z = moMobius r • z := by simp [moMobius, sub_smul, neg_smul]
  rw [h, Matrix.mulVec_smul]

private theorem moRoot_orbit {L : Type w} [Field L] [Algebra E L]
    (σ s : E ≃+* E) (x : E) (W : MoCubicWitness (K := K) σ s x)
    (p : K[X]) (hmap : p.map (algebraMap K E) = W.A.charpoly)
    (hp : Irreducible p) (hpm : p.Monic) (hp3 : p.natDegree = 3)
    {r : L} (hr : ((p.map (algebraMap K E)).map (algebraMap E L)).IsRoot r) :
    let q := (p.map (algebraMap K E)).map (algebraMap E L)
    r ≠ moMobius r ∧ r ≠ moMobius (moMobius r) ∧
      moMobius r ≠ moMobius (moMobius r) ∧
      moMobius (moMobius (moMobius r)) = r ∧
      (∀ a, q.IsRoot a ↔ a = r ∨ a = moMobius r ∨ a = moMobius (moMobius r)) ∧ q.roots.Nodup := by
  classical
  let q := (p.map (algebraMap K E)).map (algebraMap E L)
  let m : MoCubicMat E →+* MoCubicMat L := (algebraMap E L).mapMatrix
  letI : Algebra K L := ((algebraMap E L).comp (algebraMap K E)).toAlgebra
  have hq : q = (m W.A).charpoly := by
    rw [show (m W.A) = W.A.map (algebraMap E L) from rfl, Matrix.charpoly_map, ← hmap]
  have hn : q.natDegree = 3 := by rw [hq]; simp
  have hq0 : q ≠ 0 := hq.symm ▸ (m W.A).charpoly_monic.ne_zero
  have hstep {a : L} (ha : q.IsRoot a) : a ≠ 0 ∧ q.IsRoot (moMobius a) := by
    rw [hq] at ha ⊢
    refine moMatrix_root_properties _ (m W.R) (m W.U) (m W.S) ?_ ?_ ?_ ha
    · simpa only [map_mul,map_one] using congrArg m W.leftInvA
    · simpa only [map_mul,map_one] using congrArg m W.leftInvU
    · simpa only [map_mul,map_sub,map_neg,map_one] using congrArg m W.conjugacy
  have h01 := hstep hr
  have h12 := hstep h01.2
  have hne1 : r ≠ -1 := by
    intro h
    have hinv : moMobius r = 0 := by rw [h]; simp [moMobius]
    exact h12.1 hinv
  have hper := moMobius_period h01.1 hne1
  have h01n : r ≠ moMobius r := by
    intro he
    have hpoly : r^2 + r + 1 = 0 := by
      rw [moMobius] at he
      field_simp [h01.1] at he
      linear_combination he
    have hpz : aeval r p = 0 := by
      change p.eval₂ ((algebraMap E L).comp (algebraMap K E)) r = 0
      simpa only [q, Polynomial.map_map, Polynomial.eval_map] using hr.eq_zero
    have hm : minpoly K r = p := (minpoly.eq_of_irreducible_of_monic hp hpz hpm).symm
    have hlow : aeval r ((X : K[X])^2 + X + 1) = 0 := by simpa using hpoly
    have hdiv := minpoly.dvd K r hlow
    rw [hm] at hdiv
    have hn0 : (X : K[X])^2 + X + 1 ≠ 0 := by
      intro hh
      have hh' := congrArg (fun f : K[X] => f.coeff 2) hh
      simp [← Polynomial.X_pow_eq_monomial, Polynomial.coeff_X, Polynomial.coeff_one] at hh'
    have hle := Polynomial.natDegree_le_of_dvd hdiv hn0
    rw [hp3] at hle
    have hd' : ((X : K[X])^2 + X + 1).natDegree ≤ 2 := by
      compute_degree
    omega
  have h02n : r ≠ moMobius (moMobius r) := by
    intro h
    exact h01n (hper.symm.trans (congrArg moMobius h).symm)
  have h12n : moMobius r ≠ moMobius (moMobius r) := by
    intro h
    exact h02n (hper.symm.trans (congrArg moMobius h).symm)
  let S : Finset L := {r,moMobius r,moMobius (moMobius r)}
  have hCard : S.card = 3 := by
    simp [S, h01n, h02n, h12n]
  have hSub : S ⊆ q.roots.toFinset := by
    intro a ha
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;>
      rw [Multiset.mem_toFinset,Polynomial.mem_roots hq0]
    · exact hr
    · exact h01.2
    · exact h12.2
  have hCardRoots := q.card_roots'
  rw [hn] at hCardRoots
  have hLe := Multiset.toFinset_card_le (m := q.roots)
  have heq : S = q.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hSub (by omega)
  have heqCard : q.roots.toFinset.card = q.roots.card := by
    have H := congrArg Finset.card heq
    omega
  refine ⟨h01n,h02n,h12n,hper,?_, Multiset.toFinset_card_eq_card_iff_nodup.mp heqCard⟩
  intro a
  rw [← Polynomial.mem_roots hq0, ← Multiset.mem_toFinset, ← heq]
  simp [S]

end CubicPolynomial

end OMA

open Matrix Polynomial Module End

namespace OMA

universe u v

section CubicExtension

variable {K : Type u} [Field K] {E : Type v} [Field E] [Algebra K E]

private theorem moMapped_invariant (p : K[X]) (g : E ≃ₐ[K] E) :
    (p.map (algebraMap K E)).map g.toRingHom = p.map (algebraMap K E) := by
  rw [Polynomial.map_map]
  congr 1
  ext c
  exact g.commutes c

private theorem moNoRootE [IsGalois K E] [FiniteDimensional K E]
    (e : (E ≃ₐ[K] E) ≃* Equiv.Perm (Fin 3)) (s t : E ≃ₐ[K] E)
    (hs : (e s).IsSwap) (ht : (e t).IsSwap) (hst : s ≠ t)
    (hs₂ : s*s = 1) (ht₂ : t*t = 1)
    (x : E) (W : MoCubicWitness (K := K) (s*t).toRingEquiv s.toRingEquiv x)
    (p : K[X]) (hmap : p.map (algebraMap K E) = W.A.charpoly)
    (hp : Irreducible p) (hpm : p.Monic) (hp3 : p.natDegree = 3) :
    Irreducible (p.map (algebraMap K E)) := by
  let q := p.map (algebraMap K E)
  have hpmq : q.Monic := hpm.map _
  have hqdeg : q.natDegree = 3 := by simp [q,hp3]
  apply (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega) hqdeg.le).mpr
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro a ha'
  have ha : q.IsRoot a := (Polynomial.mem_roots hpmq.ne_zero).mp ha'
  have hmap_id : q.map (algebraMap E E) = q := by simp
  obtain ⟨hn₁,hn₂,hn₃,hper,hroots,_⟩ :=
    moRoot_orbit (L := E) _ _ _ W p hmap hp hpm hp3 (hmap_id.symm ▸ ha)
  have hfix (g : E ≃ₐ[K] E) (hg : g*g = 1) : g a = a := by
    have hgRoot : q.IsRoot (g a) := by
      change q.eval (g.toRingHom a) = 0
      have hh : q.map g.toRingHom = q := moMapped_invariant p g
      rw [← hh, Polynomial.eval_map_apply, ha.eq_zero, map_zero]
    have hg₂ : g (g a) = a := DFunLike.congr_fun hg a
    have hcomm (b : E) : g (moMobius b) = moMobius (g b) := moMobius_map g.toRingHom b
    rcases (hroots (g a)).mp (hmap_id.symm ▸ hgRoot) with h | h | h
    · exact h
    · exfalso
      apply hn₂
      calc
        a = g (g a) := hg₂.symm
        _ = g (moMobius a) := congrArg g h
        _ = moMobius (moMobius a) := by rw [hcomm,h]
    · exfalso
      apply hn₁
      calc
        a = g (g a) := hg₂.symm
        _ = g (moMobius (moMobius a)) := congrArg g h
        _ = moMobius a := by rw [hcomm,hcomm,h,hper]
  have hS := hfix s hs₂
  have hT := hfix t ht₂
  have hall (g : E ≃ₐ[K] E) : g a = a := by
    rcases mo298362_group_cases e s t hs ht hst g with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [AlgEquiv.one_apply,AlgEquiv.mul_apply,hS,hT]
  obtain ⟨c,hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := E) a).mpr hall
  have hpc : p.IsRoot c := by
    change p.eval c = 0
    apply (algebraMap K E).injective
    rw [← Polynomial.eval_map_apply, hc, ha.eq_zero, map_zero]
  have hno := (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega) hp3.le).mp hp
  have hm := (Polynomial.mem_roots hpm.ne_zero).mpr hpc
  rw [hno] at hm
  exact Multiset.notMem_zero c hm

private theorem moRoot_equiv_ext {p : E[X]} {f g : AdjoinRoot p ≃ₐ[K] AdjoinRoot p}
    (hcoeff : ∀ a : E, f (algebraMap E (AdjoinRoot p) a) = g (algebraMap E (AdjoinRoot p) a))
    (hroot : f (AdjoinRoot.root p) = g (AdjoinRoot.root p)) : f = g := by
  have hR : f.toRingHom = g.toRingHom :=
    AdjoinRoot.ringHom_ext (RingHom.ext hcoeff) hroot
  exact DFunLike.ext f g fun x => DFunLike.congr_fun hR x

private noncomputable def moLift (p : K[X]) :
    (E ≃ₐ[K] E) →* (AdjoinRoot (p.map (algebraMap K E)) ≃ₐ[K]
      AdjoinRoot (p.map (algebraMap K E))) where
  toFun g := AdjoinRoot.mapAlgEquiv g _ _ (by
    change Associated ((p.map (algebraMap K E)).map g.toRingHom) (p.map (algebraMap K E))
    rw [moMapped_invariant])
  map_one' := by
    apply moRoot_equiv_ext
    · intro a
      simp [AdjoinRoot.algebraMap_eq]
    · simp
  map_mul' f g := by
    apply moRoot_equiv_ext
    · intro a
      simp [AdjoinRoot.algebraMap_eq]
    · simp

private theorem moLift_coeff (p : K[X]) (g : E ≃ₐ[K] E) (a : E) :
    moLift p g (algebraMap E (AdjoinRoot (p.map (algebraMap K E))) a) =
      algebraMap E (AdjoinRoot (p.map (algebraMap K E))) (g a) := by
  simp [moLift,AdjoinRoot.algebraMap_eq]

private theorem moLift_root (p : K[X]) (g : E ≃ₐ[K] E) :
    moLift p g (AdjoinRoot.root (p.map (algebraMap K E))) =
      AdjoinRoot.root (p.map (algebraMap K E)) := by
  simp [moLift]

end CubicExtension

end OMA

open Matrix Polynomial Module End

namespace OMA

universe u v w

section NormTransfer

variable {K : Type u} [Field K] {E : Type v} [Field E] [Algebra K E]
  {L : Type w} [Field L] [Algebra E L] [Algebra K L] [IsScalarTower K E L]

private theorem moNormTransfer
    (σ s : E ≃ₐ[K] E) (g : L ≃ₐ[K] L) (x : E)
    (hfix : σ x = x)
    (hg : ∀ a, g (algebraMap E L a) = algebraMap E L (σ a))
    (hggg : ∀ a, g (g (g a)) = a)
    (W : MoCubicWitness (K := K) σ.toRingEquiv s.toRingEquiv x)
    {r : L} (hgr : g r = r)
    (hroot : (W.A.map (algebraMap E L)).charpoly.IsRoot r)
    (hnd : (W.A.map (algebraMap E L)).charpoly.roots.Nodup) :
    ∃ y : L, y * g y * g (g y) = algebraMap E L x := by
  classical
  let m : MoCubicMat E →+* MoCubicMat L := (algebraMap E L).mapMatrix
  let A := m W.A
  let l := algebraMap E L x
  let V := Module.End.eigenspace (Matrix.toLin' A) r
  let T (a : Fin 3 → L) := mo298362_shift l *ᵥ (fun i => g (a i))
  have hs : m (mo298362_shift x) = mo298362_shift l := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [m,l,mo298362_shift]
  have hmap : m (W.A.map σ.toRingEquiv) = A.map g.toRingEquiv := by
    ext i j
    exact (hg (W.A i j)).symm
  have hc : A * mo298362_shift l = mo298362_shift l * A.map g.toRingEquiv := by
    simpa only [map_mul,hs,hmap] using congrArg m W.fixedA.1
  have hV : V ≠ ⊥ := by
    rw [← Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff_isRoot_charpoly,
      Matrix.charpoly_toLin']
    exact hroot
  have hpos : Module.finrank L V ≠ 0 := fun h => hV (Submodule.finrank_eq_zero.mp h)
  have hle : Module.finrank L V ≤ 1 := by
    refine (LinearMap.finrank_eigenspace_le (Matrix.toLin' A) r).trans ?_
    rw [Matrix.charpoly_toLin', ← Polynomial.count_roots]
    exact (Multiset.nodup_iff_count_le_one.mp hnd) r
  refine mo298362_norm_of_line g.toRingEquiv T l
    (mo298362_semilinear g.toRingEquiv _) (mo298362_twist_cube g.toRingEquiv l ?_ hggg) V (by omega) ?_
  · change g (algebraMap E L x) = algebraMap E L x
    rw [hg,hfix]
  · intro v hv
    have hv' : A *ᵥ v = r • v := Module.End.mem_eigenspace_iff.mp hv
    apply Module.End.mem_eigenspace_iff.mpr
    change A *ᵥ T v = r • T v
    rw [show A *ᵥ T v = T (A *ᵥ v) from mo298362_twist_comm _ _ A hc v, hv']
    have hh := mo298362_semilinear g.toRingEquiv (mo298362_shift l) r v
    change T (r • v) = g r • T v at hh
    rw [hgr] at hh
    exact hh

end NormTransfer

end OMA

open Matrix Polynomial Module End

namespace OMA

universe u v

section FinishCubic

variable {K : Type u} [Field K] {E : Type v} [Field E] [Algebra K E]
  [IsGalois K E] [FiniteDimensional K E]

private def moCyclicPower {G : Type*} [Group G] (c : G) (hc : orderOf c = 3) :
    Multiplicative (ZMod 3) →* G where
  toFun n := c ^ n.toAdd.val
  map_one' := by change c ^ (0 : ZMod 3).val = 1; simp
  map_mul' n m := by
    change c ^ (n.toAdd + m.toAdd).val = c ^ n.toAdd.val * c ^ m.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    simpa only [hc] using pow_mod_orderOf c (n.toAdd.val + m.toAdd.val)

private theorem moCyclicPower_injective {G : Type*} [Group G] (c : G) (hc : orderOf c = 3) :
    Function.Injective (moCyclicPower c hc) := by
  intro a b hab
  change c ^ a.toAdd.val = c ^ b.toAdd.val at hab
  have H := (pow_inj_mod (x := c)).mp hab
  rw [hc, Nat.mod_eq_of_lt a.toAdd.val_lt, Nat.mod_eq_of_lt b.toAdd.val_lt] at H
  exact Multiplicative.toAdd.injective (ZMod.val_injective 3 H)

private theorem moBuildExtension (hE : Module.finrank K E = 6)
    (e : (E ≃ₐ[K] E) ≃* Equiv.Perm (Fin 3)) (σ s : E ≃ₐ[K] E)
    (hσ : σ ^ 3 = 1)
    (x : E) (hfix : σ x = x) (W : MoCubicWitness (K := K) σ.toRingEquiv s.toRingEquiv x)
    (p : K[X]) (hmap : p.map (algebraMap K E) = W.A.charpoly)
    (hp : Irreducible p) (hpm : p.Monic) (hp3 : p.natDegree = 3)
    (hqirr : Irreducible (p.map (algebraMap K E))) :
    ∃ (L : Type v) (fieldL : Field L),
      letI := fieldL
      ∃ algebraKL : Algebra K L,
        letI := algebraKL
        ∃ algebraEL : Algebra E L,
          letI := algebraEL
          ∃ tower : IsScalarTower K E L,
            letI := tower
            Module.finrank E L = 3 ∧ IsGalois K L ∧
              Nonempty ((L ≃ₐ[K] L) ≃* (Multiplicative (ZMod 3) × Equiv.Perm (Fin 3))) ∧
              ∃ lift : (E ≃ₐ[K] E) →* (L ≃ₐ[K] L),
                (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E).comp lift =
                  MonoidHom.id (E ≃ₐ[K] E) ∧
                ∃ y : L, y * (lift σ) y * ((lift σ) ^ 2) y = algebraMap E L x := by
  classical
  let q := p.map (algebraMap K E)
  letI : Fact (Irreducible q) := ⟨hqirr⟩
  let L := AdjoinRoot q
  letI : Field L := inferInstanceAs (Field (AdjoinRoot q))
  letI : Algebra E L := inferInstanceAs (Algebra E (AdjoinRoot q))
  letI : Algebra K L := inferInstanceAs (Algebra K (AdjoinRoot q))
  letI : IsScalarTower K E L := inferInstanceAs (IsScalarTower K E (AdjoinRoot q))
  have hqdim : q.natDegree = 3 := by simp [q,hp3]
  have hdeg : Module.finrank E L = 3 := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hqirr.ne_zero), AdjoinRoot.powerBasis_dim, hqdim]
  letI : FiniteDimensional E L := FiniteDimensional.of_finrank_pos (by rw [hdeg]; decide)
  letI : FiniteDimensional K L := FiniteDimensional.trans K E L
  have htotal : Module.finrank K L = 18 := by
    rw [← Module.finrank_mul_finrank K E L, hE, hdeg]
  let r : L := AdjoinRoot.root q
  have hr : (q.map (algebraMap E L)).IsRoot r := by
    change (q.map (algebraMap E L)).eval r = 0
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  obtain ⟨hn₁,hn₂,hn₃,hper,hroots,hnd⟩ := moRoot_orbit _ _ _ W p hmap hp hpm hp3 hr
  let l : (E ≃ₐ[K] E) →* (L ≃ₐ[K] L) := moLift p
  have hlc (g : E ≃ₐ[K] E) (a : E) : l g (algebraMap E L a) = algebraMap E L (g a) :=
    moLift_coeff p g a
  have hlr (g : E ≃ₐ[K] E) : l g r = r := moLift_root p g
  have hnext : q.eval₂ (algebraMap E L) (moMobius r) = 0 := by
    rw [← Polynomial.eval_map]
    exact ((hroots (moMobius r)).mpr (Or.inr (Or.inl rfl))).eq_zero
  let c₀ : L →ₐ[E] L := AdjoinRoot.liftAlgHom q (Algebra.ofId E L) (moMobius r) hnext
  let cE : L ≃ₐ[E] L := AlgEquiv.ofBijective c₀ c₀.bijective
  let c : L ≃ₐ[K] L := cE.restrictScalars K
  have hcc (a : E) : c (algebraMap E L a) = algebraMap E L a := cE.commutes a
  have hcr : c r = moMobius r := by
    exact AdjoinRoot.lift_root hnext
  have hComm (f : L ≃ₐ[K] L) (a : L) : f (moMobius a) = moMobius (f a) :=
    moMobius_map f.toRingHom a
  have hc3 : c^3 = 1 := by
    apply moRoot_equiv_ext
    · intro a
      change (c ^ 3) (algebraMap E L a) = algebraMap E L a
      simp only [pow_succ,pow_zero,one_mul,AlgEquiv.mul_apply,hcc]
    · change (c^3) r = r
      rw [show (3:ℕ) = 2+1 by decide, pow_succ, pow_two]
      simp only [AlgEquiv.mul_apply, hcr,hComm,hper]
  have hco : orderOf c = 3 := by
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    refine orderOf_eq_prime hc3 fun h => hn₁ ?_
    simpa only [h,AlgEquiv.one_apply] using hcr
  have hcl (g : E ≃ₐ[K] E) : Commute c (l g) := by
    apply moRoot_equiv_ext
    · intro a
      change c (l g (algebraMap E L a)) = l g (c (algebraMap E L a))
      simp only [AlgEquiv.mul_apply,hlc,hcc]
    · change c (l g r) = l g (c r)
      rw [hlr,hcr,hComm,hlr]
  let ρ := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E
  have hρl (g : E ≃ₐ[K] E) : ρ (l g) = g := by
    ext a
    apply (algebraMap E L).injective
    exact ((l g).restrictNormal_commutes E a).trans (hlc g a)
  have hρc : ρ c = 1 := by
    ext a
    apply (algebraMap E L).injective
    exact (c.restrictNormal_commutes E a).trans (hcc a)
  let P := (moCyclicPower c hco).noncommCoprod (l.comp e.symm.toMonoidHom)
      (fun a b => (hcl (e.symm b)).pow_left a.toAdd.val)
  have hproj (a : Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)) : ρ (P a) = e.symm a.2 := by
    change ρ (c ^ a.1.toAdd.val * l (e.symm a.2)) = _
    simp only [map_mul,map_pow,hρl,hρc,one_pow,one_mul]
  have hP : Function.Injective P := by
    intro a b h
    have h₂ : a.2 = b.2 := e.symm.injective (by simpa only [hproj] using congrArg ρ h)
    have h₁ : a.1 = b.1 := moCyclicPower_injective c hco (by
      change moCyclicPower c hco a.1 * l (e.symm a.2) =
        moCyclicPower c hco b.1 * l (e.symm b.2) at h
      rw [h₂] at h
      exact mul_right_cancel h)
    exact Prod.ext h₁ h₂
  have h18 : Nat.card (Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)) = 18 := by
    change Nat.card (ZMod 3 × Equiv.Perm (Fin 3)) = 18
    rw [Nat.card_prod, Nat.card_perm, Nat.card_eq_fintype_card (α := ZMod 3),ZMod.card,Nat.card_fin]
    decide
  have hCard : Nat.card (L ≃ₐ[K] L) = 18 := by
    have hl := Nat.card_le_card_of_injective P hP
    have hu : Nat.card (L ≃ₐ[K] L) ≤ Module.finrank K L := by
      rw [Nat.card_eq_fintype_card]
      exact AlgEquiv.card_le
    omega
  have hGal : IsGalois K L := IsGalois.of_card_aut_eq_finrank K L (hCard.trans htotal.symm)
  have hbij : Function.Bijective P := (Nat.bijective_iff_injective_and_card _).mpr
    ⟨hP,h18.trans hCard.symm⟩
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,hdeg,hGal,
    ⟨(MulEquiv.ofBijective P hbij).symm⟩,l,?_,?_⟩
  · exact MonoidHom.ext hρl
  · let g := l σ
    have hg₃ : g^3 = 1 := by change (l σ)^3 = 1; rw [← map_pow,hσ,map_one]
    have hg (a : L) : g (g (g a)) = a := by
      simpa only [pow_succ,pow_zero,one_mul,AlgEquiv.mul_apply,AlgEquiv.one_apply] using
        DFunLike.congr_fun hg₃ a
    have hmap' : q.map (algebraMap E L) = (W.A.map (algebraMap E L)).charpoly := by
      rw [Matrix.charpoly_map, ← hmap]
    obtain ⟨y,hy⟩ := moNormTransfer σ s g x hfix (hlc σ) hg W (hlr σ)
      (hmap' ▸ hr) (hmap' ▸ hnd)
    exact ⟨y, by simpa only [pow_two,AlgEquiv.mul_apply] using hy⟩

end FinishCubic

end OMA

open OMA Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_298362.main := by
  intro K _ E _ _ _ hE e s t hs ht hne x hsx htx hnorm
  haveI : FiniteDimensional K E := FiniteDimensional.of_finrank_pos (by rw [hE]; decide)
  obtain ⟨hss,htt,hσ,hconj⟩ := mo298362_involutions e s t hs ht hne
  let σ := s*t
  have hs₂ (a : E) : s (s a) = a := DFunLike.congr_fun hss a
  have hσ₃ (a : E) : σ (σ (σ a)) = a := by
    simpa only [σ,pow_succ,pow_zero,one_mul,AlgEquiv.mul_apply,AlgEquiv.one_apply] using
      DFunLike.congr_fun hσ a
  have hx : x ≠ 0 := by
    intro h
    apply hnorm
    exact ⟨0, by simp [h]⟩
  have hfix : σ x = x := by
    change s (t x) = x
    rw [htx,map_inv₀,hsx,inv_inv]
  have hσinv : σ⁻¹ = σ^2 := by
    apply mul_left_cancel (a := σ)
    rw [mul_inv_cancel, ← pow_succ', hσ]
  have hconj' : s * σ = σ^2 * s := by
    calc
      s * σ = (s * σ * s) * s := by rw [mul_assoc (s*σ),hss,mul_one]
      _ = σ^2*s := by rw [hconj,hσinv]
  have hσs (a : E) : s (σ a) = σ (σ (s a)) := by
    simpa only [pow_two,AlgEquiv.mul_apply] using DFunLike.congr_fun hconj' a
  have hσss (a : E) : s (σ (σ a)) = σ (s a) := by
    rw [hσs, hσs, hσ₃]
  have hno : ¬ ∃ a : E, a * σ a * σ (σ a) = x := by
    simpa only [σ,pow_two,AlgEquiv.mul_apply] using hnorm
  have ht1 : t ≠ 1 := by
    intro ht'
    have H := ht.orderOf
    rw [ht',map_one,orderOf_one] at H
    omega
  obtain ⟨z,hzs,hzσ⟩ := mo298362_fixed_element (K := K) s t hss hne ht1
  obtain ⟨W⟩ := moCubic_construct σ s x hx hfix hsx hσ₃ hσs hσss hno z hzs hzσ
  obtain ⟨p,hmap,hpm,hp3,hp⟩ := moCharpoly_descend e s t hs ht hne hss x hx hfix hσ₃ hno W
  have hq := moNoRootE e s t hs ht hne hss htt x W p hmap hp hpm hp3
  exact moBuildExtension hE e σ s hσ x hfix W p hmap hp hpm hp3 hq
