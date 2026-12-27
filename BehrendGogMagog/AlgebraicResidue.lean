module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Tactic
public import BehrendGogMagog.PolynomialCore

@[expose] public section

namespace BehrendGogMagog

open MvPolynomial
open scoped LaurentSeries

/-!
# Algebraic Residue Engine and Weighted Two-Variable Residue Invariance (Lemma 3.1)

This module develops a purely algebraic formal-Laurent-series residue engine:
1. Univariate residue `ratRes0 : RatFunc F → F` at the origin via a bundled Laurent-series
   embedding `ratFuncToLaurent : RatFunc F →+* LaurentSeries F`, with functoriality
   `ratRes0_mapField`, the exact reflection defect formula `ratRes0_sub_ratFlip_defect`,
   and one-variable invariance `ratRes0_ratFlip_eq`.
2. Multivariate rational function fields `RatField k := FractionRing (MvPolynomial (Fin k) ℚ)`,
   iterated origin residue `iterRes : RatField k → ℚ`, hyperoctahedral action `wbRatAction`,
   formal power series compatibility (`iterRes_eq_mvPowerSeries_coeff`, `iterRes_wbPerm_of_regular`),
   and disjoint-block shuffle factorization (`iterRes_mul_shuffle`).
3. Purely algebraic proof of **Lemma 3.1** (`lemma_3_1_two_var_invariance`): for positive integers
   `a, b, c, d` and exponents `p ≤ a + b - c - 1`, `q ≤ c + d - a - 1`, the iterated origin residue
   of `u^p v^q / (u^a (1-u)^b v^c (1-v)^d (1-uv))` is invariant under all eight elements of `W(B_2)`.
-/

/-! ## Part 1: Univariate Algebraic Residue, Functoriality, and Reflection Formula -/

/-- Bundled ring homomorphism embedding `RatFunc F` into `LaurentSeries F`. -/
noncomputable def ratFuncToLaurent {F : Type*} [Field F] : RatFunc F →+* LaurentSeries F :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial F))
    (g := (HahnSeries.ofPowerSeries ℤ F).comp Polynomial.coeToPowerSeries.ringHom)
    (fun ⟨q, hq⟩ => by
      rw [mem_nonZeroDivisors_iff_ne_zero] at hq
      rw [isUnit_iff_ne_zero]
      intro h0
      have h0' : HahnSeries.ofPowerSeries ℤ F (q : PowerSeries F) =
          HahnSeries.ofPowerSeries ℤ F 0 := by
        simpa using h0
      have h1 : (q : PowerSeries F) = 0 := HahnSeries.ofPowerSeries_injective h0'
      exact hq (Polynomial.coe_eq_zero_iff.mp h1))

lemma ratFuncToLaurent_poly {F : Type*} [Field F] (p : Polynomial F) :
    ratFuncToLaurent (algebraMap (Polynomial F) (RatFunc F) p) =
      ((p : PowerSeries F) : LaurentSeries F) := by
  exact IsLocalization.lift_eq _ p

lemma ratFuncToLaurent_X {F : Type*} [Field F] :
    ratFuncToLaurent (RatFunc.X : RatFunc F) = HahnSeries.single 1 (1 : F) := by
  rw [← RatFunc.algebraMap_X, ratFuncToLaurent_poly, Polynomial.coe_X, PowerSeries.coe_X]

lemma ratFuncToLaurent_C {F : Type*} [Field F] (c : F) :
    ratFuncToLaurent (RatFunc.C c) = HahnSeries.C c := by
  rw [← RatFunc.algebraMap_C, ratFuncToLaurent_poly, Polynomial.coe_C, PowerSeries.coe_C]

/-- Univariate algebraic residue at the origin `X = 0` on `RatFunc F`. -/
noncomputable def ratRes0 {F : Type*} [Field F] (f : RatFunc F) : F :=
  (ratFuncToLaurent f).coeff (-1)

lemma ratRes0_zero {F : Type*} [Field F] : ratRes0 (0 : RatFunc F) = 0 := by
  simp [ratRes0]

lemma ratRes0_add {F : Type*} [Field F] (f g : RatFunc F) :
    ratRes0 (f + g) = ratRes0 f + ratRes0 g := by
  simp [ratRes0]

lemma ratRes0_neg {F : Type*} [Field F] (f : RatFunc F) :
    ratRes0 (-f) = -ratRes0 f := by
  simp [ratRes0]

lemma ratRes0_sub {F : Type*} [Field F] (f g : RatFunc F) :
    ratRes0 (f - g) = ratRes0 f - ratRes0 g := by
  simp [ratRes0]

lemma ratRes0_sum {F : Type*} [Field F] {ι : Type*} (s : Finset ι) (f : ι → RatFunc F) :
    ratRes0 (∑ i ∈ s, f i) = ∑ i ∈ s, ratRes0 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ratRes0_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ratRes0_add, ih]

lemma ratRes0_C_mul {F : Type*} [Field F] (c : F) (f : RatFunc F) :
    ratRes0 (RatFunc.C c * f) = c * ratRes0 f := by
  unfold ratRes0
  rw [map_mul, ratFuncToLaurent_C]
  change (HahnSeries.single (0 : ℤ) c * ratFuncToLaurent f).coeff (-1) = _
  rw [HahnSeries.coeff_single_mul]
  simp

lemma ratRes0_mul_C {F : Type*} [Field F] (f : RatFunc F) (c : F) :
    ratRes0 (f * RatFunc.C c) = ratRes0 f * c := by
  rw [mul_comm, ratRes0_C_mul, mul_comm]

/-- Lift a field homomorphism `φ : F →+* G` to `RatFunc F →+* RatFunc G`. -/
noncomputable def ratFuncMapField {F G : Type*} [Field F] [Field G] (φ : F →+* G) :
    RatFunc F →+* RatFunc G :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial F))
    (g := (algebraMap (Polynomial G) (RatFunc G)).comp (Polynomial.mapRingHom φ))
    (fun ⟨q, hq⟩ => by
      rw [mem_nonZeroDivisors_iff_ne_zero] at hq
      rw [isUnit_iff_ne_zero]
      intro h0
      have h1 : q.map φ = 0 :=
        (IsFractionRing.injective (Polynomial G) (RatFunc G)) (by simpa using h0)
      exact hq (Polynomial.map_injective φ φ.injective (by simpa using h1)))

lemma ratFuncMapField_poly {F G : Type*} [Field F] [Field G] (φ : F →+* G) (p : Polynomial F) :
    ratFuncMapField φ (algebraMap (Polynomial F) (RatFunc F) p) =
      algebraMap (Polynomial G) (RatFunc G) (p.map φ) :=
  IsLocalization.lift_eq _ p

lemma ratFuncMapField_X {F G : Type*} [Field F] [Field G] (φ : F →+* G) :
    ratFuncMapField φ RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncMapField_poly, Polynomial.map_X, RatFunc.algebraMap_X]

lemma ratFuncMapField_C {F G : Type*} [Field F] [Field G] (φ : F →+* G) (c : F) :
    ratFuncMapField φ (RatFunc.C c) = RatFunc.C (φ c) := by
  rw [← RatFunc.algebraMap_C, ratFuncMapField_poly, Polynomial.map_C, RatFunc.algebraMap_C]

/-- Functoriality of `LaurentSeries` along a field homomorphism `φ : F →+* G`. -/
noncomputable def laurentMapField {F G : Type*} [Field F] [Field G] (φ : F →+* G) :
    LaurentSeries F →+* LaurentSeries G :=
  IsLocalization.lift (M := Submonoid.powers (PowerSeries.X : PowerSeries F))
    (g := (HahnSeries.ofPowerSeries ℤ G).comp (PowerSeries.map φ))
    (fun ⟨p, n, hn⟩ => by
      subst hn
      rw [isUnit_iff_ne_zero]
      simp only [RingHom.comp_apply, map_pow, PowerSeries.map_X, PowerSeries.coe_X]
      exact pow_ne_zero n (by
        intro h0
        have := congrArg (fun s : LaurentSeries G => s.coeff 1) h0
        simp at this))

lemma laurentMapField_coeff {F G : Type*} [Field F] [Field G] (φ : F →+* G)
    (s : LaurentSeries F) (d : ℤ) :
    (laurentMapField φ s).coeff d = φ (s.coeff d) := by
  -- Express `s` as `p / X^n` via `of_powerSeries_localization`!
  rcases IsLocalization.surj (Submonoid.powers (PowerSeries.X : PowerSeries F)) s with
    ⟨⟨p, ⟨_, n, rfl⟩⟩, hs⟩
  have hXn : algebraMap (PowerSeries F) (LaurentSeries F) (PowerSeries.X ^ n) =
      HahnSeries.single (n : ℤ) (1 : F) := by
    rw [map_pow, LaurentSeries.coe_algebraMap, PowerSeries.coe_X, ← RatFunc.single_one_eq_pow]
  have hXnG : laurentMapField φ (HahnSeries.single (n : ℤ) (1 : F)) =
      HahnSeries.single (n : ℤ) (1 : G) := by
    rw [← hXn]
    unfold laurentMapField
    rw [IsLocalization.lift_eq, RingHom.comp_apply, map_pow, PowerSeries.map_X, map_pow,
      PowerSeries.coe_X, ← RatFunc.single_one_eq_pow]
  have hpG : laurentMapField φ (algebraMap (PowerSeries F) (LaurentSeries F) p) =
      ((PowerSeries.map φ p : PowerSeries G) : LaurentSeries G) :=
    IsLocalization.lift_eq _ p
  have hs' : s = ((p : LaurentSeries F)) * HahnSeries.single (-(n : ℤ)) (1 : F) := by
    have h1 : s * HahnSeries.single (n : ℤ) (1 : F) = (p : LaurentSeries F) := by
      simpa [hXn] using hs
    calc s = s * (HahnSeries.single (n : ℤ) (1 : F) * HahnSeries.single (-(n : ℤ)) (1 : F)) := by
            rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one, mul_one]
      _ = (s * HahnSeries.single (n : ℤ) (1 : F)) * HahnSeries.single (-(n : ℤ)) (1 : F) := by ring
      _ = (p : LaurentSeries F) * HahnSeries.single (-(n : ℤ)) (1 : F) := by rw [h1]
  have hmap_neg : laurentMapField φ (HahnSeries.single (-(n : ℤ)) (1 : F)) =
      HahnSeries.single (-(n : ℤ)) (1 : G) := by
    have hmul : HahnSeries.single (n : ℤ) (1 : G) *
        laurentMapField φ (HahnSeries.single (-(n : ℤ)) (1 : F)) = 1 := by
      rw [← hXnG, ← map_mul, HahnSeries.single_mul_single, add_neg_cancel, mul_one,
        HahnSeries.single_zero_one, map_one]
    calc laurentMapField φ (HahnSeries.single (-(n : ℤ)) (1 : F))
        = (HahnSeries.single (-(n : ℤ)) (1 : G) * HahnSeries.single (n : ℤ) (1 : G)) *
            laurentMapField φ (HahnSeries.single (-(n : ℤ)) (1 : F)) := by
            rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one, one_mul]
      _ = HahnSeries.single (-(n : ℤ)) (1 : G) *
            (HahnSeries.single (n : ℤ) (1 : G) * laurentMapField φ (HahnSeries.single (-(n : ℤ)) (1 : F))) := by ring
      _ = HahnSeries.single (-(n : ℤ)) (1 : G) := by rw [hmul, mul_one]
  rw [hs', map_mul, hmap_neg]
  change (laurentMapField φ (algebraMap (PowerSeries F) (LaurentSeries F) p) *
      HahnSeries.single (-(n : ℤ)) (1 : G)).coeff d =
    φ (((p : LaurentSeries F) * HahnSeries.single (-(n : ℤ)) (1 : F)).coeff d)
  rw [hpG, HahnSeries.coeff_mul_single, HahnSeries.coeff_mul_single, mul_one, mul_one,
    PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs
  · exact (map_zero φ).symm
  · exact PowerSeries.coeff_map φ _ p

/-- **Functoriality of `ratRes0`**: any field homomorphism `φ : F →+* G` commutes with `ratRes0`. -/
theorem ratRes0_mapField {F G : Type*} [Field F] [Field G] (φ : F →+* G) (f : RatFunc F) :
    ratRes0 (ratFuncMapField φ f) = φ (ratRes0 f) := by
  unfold ratRes0
  rw [← laurentMapField_coeff φ]
  congr 1
  have hcomm : ratFuncToLaurent.comp (ratFuncMapField φ) =
      (laurentMapField φ).comp ratFuncToLaurent := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial F))
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, ratFuncMapField_poly, ratFuncToLaurent_poly]
    change ((p.map φ : PowerSeries G) : LaurentSeries G) =
      laurentMapField φ (algebraMap (PowerSeries F) (LaurentSeries F) (p : PowerSeries F))
    unfold laurentMapField
    rw [IsLocalization.lift_eq]
    simp only [RingHom.comp_apply]
    congr 1
    ext n
    simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
  exact RingHom.congr_fun hcomm f

lemma ratFuncToLaurent_div_regular {F : Type*} [Field F] (p q : Polynomial F) (hq : q.coeff 0 ≠ 0) :
    ratFuncToLaurent
      (algebraMap (Polynomial F) (RatFunc F) p / algebraMap (Polynomial F) (RatFunc F) q) =
    (((p : PowerSeries F) * (q : PowerSeries F)⁻¹ : PowerSeries F) : LaurentSeries F) := by
  have hqc : (q : PowerSeries F).constantCoeff ≠ 0 := by
    rw [Polynomial.constantCoeff_coe]; exact hq
  have hinv_ps : (q : PowerSeries F) * (q : PowerSeries F)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hqc
  have hq_nz : ((q : PowerSeries F) : LaurentSeries F) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : PowerSeries F => (x : LaurentSeries F)) hinv_ps
    rw [PowerSeries.coe_mul, PowerSeries.coe_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  rw [map_div₀, ratFuncToLaurent_poly, ratFuncToLaurent_poly, PowerSeries.coe_mul, div_eq_iff hq_nz]
  rw [mul_assoc, ← PowerSeries.coe_mul, mul_comm _ (q : PowerSeries F), hinv_ps,
    PowerSeries.coe_one, mul_one]

/-- A rational function whose denominator has nonzero constant term has zero residue at `X = 0`. -/
lemma ratRes0_of_regular {F : Type*} [Field F] (p q : Polynomial F) (hq : q.coeff 0 ≠ 0) :
    ratRes0 (algebraMap (Polynomial F) (RatFunc F) p / algebraMap (Polynomial F) (RatFunc F) q) = 0 := by
  unfold ratRes0
  rw [ratFuncToLaurent_div_regular p q hq, PowerSeries.coeff_coe]
  simp

/-- A polynomial has zero residue at `X = 0`. -/
lemma ratRes0_poly {F : Type*} [Field F] (p : Polynomial F) :
    ratRes0 (algebraMap (Polynomial F) (RatFunc F) p) = 0 := by
  have h := ratRes0_of_regular p 1 (by simp)
  simpa using h

/-- Residue of `p / (X^a * q)` with `a ≥ 1` and `q(0) ≠ 0` extracts the `(a - 1)`-th Taylor coefficient
of `p * q⁻¹`. -/
lemma ratRes0_div_X_pow_mul_regular {F : Type*} [Field F] (p q : Polynomial F)
    (hq : q.coeff 0 ≠ 0) {a : ℕ} (ha : 1 ≤ a) :
    ratRes0 (algebraMap (Polynomial F) (RatFunc F) p /
      (RatFunc.X ^ a * algebraMap (Polynomial F) (RatFunc F) q)) =
    PowerSeries.coeff (a - 1) ((p : PowerSeries F) * (q : PowerSeries F)⁻¹) := by
  unfold ratRes0
  have hdiv : algebraMap (Polynomial F) (RatFunc F) p /
      (RatFunc.X ^ a * algebraMap (Polynomial F) (RatFunc F) q) =
      (RatFunc.X ^ a)⁻¹ * (algebraMap (Polynomial F) (RatFunc F) p /
        algebraMap (Polynomial F) (RatFunc F) q) := by
    ring
  rw [hdiv, map_mul, map_inv₀, map_pow, ratFuncToLaurent_div_regular p q hq]
  have hX : (ratFuncToLaurent (RatFunc.X : RatFunc F) ^ a)⁻¹ =
      HahnSeries.single (-(a : ℤ)) (1 : F) := by
    rw [ratFuncToLaurent_X, ← RatFunc.single_one_eq_pow, HahnSeries.inv_single, inv_one]
  rw [hX, HahnSeries.coeff_single_mul]
  simp only [one_mul, PowerSeries.coeff_coe]
  have hnonneg : ¬ (-1 - -(a : ℤ) < 0) := by omega
  rw [ite_eq_right hnonneg]
  have hnat : (-1 - -(a : ℤ)).natAbs = a - 1 := by omega
  rw [hnat]

/-- Residue of `p / X^a` with `a ≥ 1` is `p.coeff (a - 1)`. -/
lemma ratRes0_div_X_pow {F : Type*} [Field F] (p : Polynomial F) {a : ℕ} (ha : 1 ≤ a) :
    ratRes0 (algebraMap (Polynomial F) (RatFunc F) p / RatFunc.X ^ a) = p.coeff (a - 1) := by
  have h := ratRes0_div_X_pow_mul_regular p 1 (by simp) ha
  simp only [map_one, mul_one] at h
  rw [h, Polynomial.coe_one, inv_one, mul_one, Polynomial.coeff_coe]

/-- Polynomial reflection automorphism `X ↦ 1 - X` on `Polynomial F`. -/
noncomputable def polyFlip {F : Type*} [CommRing F] : Polynomial F ≃ₐ[F] Polynomial F :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (1 - Polynomial.X))
    (Polynomial.aeval (1 - Polynomial.X))
    (by apply Polynomial.algHom_ext; simp)
    (by apply Polynomial.algHom_ext; simp)

lemma polyFlip_X {F : Type*} [CommRing F] :
    polyFlip (F := F) Polynomial.X = 1 - Polynomial.X := by
  simp [polyFlip]

lemma polyFlip_C {F : Type*} [CommRing F] (c : F) :
    polyFlip (Polynomial.C c) = Polynomial.C c := by
  simp [polyFlip]

lemma polyFlip_involutive {F : Type*} [CommRing F] (p : Polynomial F) :
    polyFlip (polyFlip p) = p :=
  polyFlip.symm_apply_apply p

lemma one_sub_X_pow_natDegree_le {F : Type*} [CommRing F] (m : ℕ) :
    ((1 - Polynomial.X : Polynomial F) ^ m).natDegree ≤ m := by
  have h1X : (1 - Polynomial.X : Polynomial F).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) Polynomial.natDegree_X_le)
  calc ((1 - Polynomial.X : Polynomial F) ^ m).natDegree
      ≤ m * (1 - Polynomial.X : Polynomial F).natDegree := Polynomial.natDegree_pow_le
    _ ≤ m * 1 := Nat.mul_le_mul_left _ h1X
    _ = m := mul_one _

lemma one_sub_X_pow_coeff_top {F : Type*} [CommRing F] (m : ℕ) :
    ((1 - Polynomial.X : Polynomial F) ^ m).coeff m = (-1 : F) ^ m := by
  have h1 : (1 - Polynomial.X : Polynomial F) =
      Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 := by
    simp; ring
  rw [h1]
  clear h1
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_add, Polynomial.coeff_add]
    have hdeg : ((Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 : Polynomial F) ^ k).natDegree ≤ k := by
      have h1' : (Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 : Polynomial F) = 1 - Polynomial.X := by
        simp; ring
      rw [h1']; exact one_sub_X_pow_natDegree_le k
    have hzero : ((Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 : Polynomial F) ^ k *
        Polynomial.C 1).coeff (k + 1) = 0 := by
      simp only [map_one, mul_one]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg)
    rw [hzero, add_zero, ← mul_assoc, Polynomial.coeff_mul_X, mul_comm _ (Polynomial.C (-1)),
      Polynomial.coeff_C_mul, ih, pow_succ]
    ring

lemma polyFlip_coeff_top {F : Type*} [CommRing F] (p : Polynomial F) {d : ℕ} (hd : p.natDegree ≤ d) :
    (polyFlip p).coeff d = (-1 : F) ^ d * p.coeff d := by
  have hdecomp : polyFlip p = ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (p.coeff k) * (1 - Polynomial.X) ^ k := by
    have hp : p = ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k :=
      Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hd)
    conv_lhs => rw [hp]
    simp [map_sum, map_mul, map_pow, polyFlip_C, polyFlip_X]
  rw [hdecomp, Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
  · rw [Polynomial.coeff_C_mul, one_sub_X_pow_coeff_top d, mul_comm]
  · intro k hk hkd
    have hklt : k < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
    rw [Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (one_sub_X_pow_natDegree_le k) hklt),
      mul_zero]
  · intro hdmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hdmem

/-- Rational-function reflection automorphism `X ↦ 1 - X` on `RatFunc F`. -/
noncomputable def ratFlip {F : Type*} [Field F] : RatFunc F ≃+* RatFunc F :=
  let φ : RatFunc F →+* RatFunc F :=
    IsLocalization.lift (M := nonZeroDivisors (Polynomial F))
      (g := (algebraMap (Polynomial F) (RatFunc F)).comp (polyFlip (F := F)).toRingHom)
      (fun ⟨q, hq⟩ => by
        rw [mem_nonZeroDivisors_iff_ne_zero] at hq
        rw [isUnit_iff_ne_zero]
        intro h0
        have h1 : polyFlip q = 0 :=
          (IsFractionRing.injective (Polynomial F) (RatFunc F)) (by simpa using h0)
        exact hq (polyFlip.injective (by rw [h1, map_zero])))
  have hinv : ∀ f : RatFunc F, φ (φ f) = f := by
    intro f
    rcases IsFractionRing.div_surjective (A := Polynomial F) f with ⟨p, q, _, rfl⟩
    have hstep : ∀ r : Polynomial F,
        φ (algebraMap (Polynomial F) (RatFunc F) r) =
          algebraMap (Polynomial F) (RatFunc F) (polyFlip r) := fun r => IsLocalization.lift_eq _ r
    rw [map_div₀, map_div₀, hstep p, hstep q, hstep, hstep, polyFlip_involutive, polyFlip_involutive]
  { toFun := φ
    invFun := φ
    left_inv := hinv
    right_inv := hinv
    map_mul' := φ.map_mul
    map_add' := φ.map_add }

lemma ratFlip_algebraMap {F : Type*} [Field F] (p : Polynomial F) :
    ratFlip (algebraMap (Polynomial F) (RatFunc F) p) =
      algebraMap (Polynomial F) (RatFunc F) (polyFlip p) := by
  exact IsLocalization.lift_eq _ p

lemma ratFlip_X {F : Type*} [Field F] :
    ratFlip (RatFunc.X : RatFunc F) = 1 - RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFlip_algebraMap, polyFlip_X, map_sub, map_one, RatFunc.algebraMap_X]

lemma ratFlip_C {F : Type*} [Field F] (c : F) :
    ratFlip (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C, ratFlip_algebraMap, polyFlip_C, RatFunc.algebraMap_C]

lemma ratFlip_involutive {F : Type*} [Field F] (f : RatFunc F) :
    ratFlip (ratFlip f) = f :=
  ratFlip.left_inv f

lemma ratFunc_one_sub_X_ne_zero {F : Type*} [Field F] : (1 - RatFunc.X : RatFunc F) ≠ 0 := by
  intro h0
  have h1 : algebraMap (Polynomial F) (RatFunc F) (1 - Polynomial.X) = 0 := by
    simpa [RatFunc.algebraMap_X] using h0
  have h2 : (1 - Polynomial.X : Polynomial F) = 0 :=
    (IsFractionRing.injective (Polynomial F) (RatFunc F)) (by rw [h1, map_zero])
  have h3 := congrArg (Polynomial.eval 0) h2
  simp at h3

/-- **One-variable algebraic reflection defect formula**: for `a, b ≥ 1` and `deg P ≤ a + b - 1`,
`Res_{u=0} P/(u^a (1-u)^b) - Res_{u=0} P(1-u)/((1-u)^a u^b) = (-1)^b * P.coeff (a + b - 1)`. -/
theorem ratRes0_sub_ratFlip_defect {F : Type*} [Field F] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (P : Polynomial F) (hdeg : P.natDegree ≤ a + b - 1) :
    ratRes0 (algebraMap (Polynomial F) (RatFunc F) P /
        (RatFunc.X ^ a * (1 - RatFunc.X) ^ b)) -
      ratRes0 (ratFlip (algebraMap (Polynomial F) (RatFunc F) P /
        (RatFunc.X ^ a * (1 - RatFunc.X) ^ b))) =
      (-1 : F) ^ b * P.coeff (a + b - 1) := by
  have hcop1 : IsCoprime (Polynomial.X : Polynomial F) (1 - Polynomial.X) := ⟨1, 1, by ring⟩
  have hcop : IsCoprime (Polynomial.X ^ a : Polynomial F) ((1 - Polynomial.X) ^ b) :=
    (hcop1.pow_left (m := a)).pow_right (n := b)
  rcases hcop with ⟨u, v, huv⟩
  have hmon : (Polynomial.X ^ a : Polynomial F).Monic := Polynomial.monic_X_pow a
  let A : Polynomial F := (P * v) %ₘ (Polynomial.X ^ a)
  let Q : Polynomial F := (P * v) /ₘ (Polynomial.X ^ a)
  let B : Polynomial F := P * u + Q * (1 - Polynomial.X) ^ b
  have hAB : A * (1 - Polynomial.X) ^ b + B * Polynomial.X ^ a = P := by
    have hdiv := Polynomial.modByMonic_add_div (P * v) (Polynomial.X ^ a)
    change A + Polynomial.X ^ a * Q = P * v at hdiv
    calc A * (1 - Polynomial.X) ^ b + B * Polynomial.X ^ a
        = (A + Polynomial.X ^ a * Q) * (1 - Polynomial.X) ^ b + (P * u) * Polynomial.X ^ a := by ring
      _ = (P * v) * (1 - Polynomial.X) ^ b + (P * u) * Polynomial.X ^ a := by rw [hdiv]
      _ = P * (u * Polynomial.X ^ a + v * (1 - Polynomial.X) ^ b) := by ring
      _ = P := by rw [huv, mul_one]
  have hA_deg : A.natDegree ≤ a - 1 := by
    by_cases hA0 : A = 0
    · simp [hA0]
    · have hlt := Polynomial.degree_modByMonic_lt (P * v) hmon
      rw [Polynomial.degree_eq_natDegree hA0, Polynomial.degree_X_pow] at hlt
      have hlt' : A.natDegree < a := WithBot.coe_lt_coe.mp hlt
      omega
  have h1X_deg : ((1 - Polynomial.X : Polynomial F) ^ b).natDegree ≤ b :=
    one_sub_X_pow_natDegree_le b
  have hB_deg : B.natDegree ≤ b - 1 := by
    by_cases hB0 : B = 0
    · simp [hB0]
    · have hBX : B * Polynomial.X ^ a = P - A * (1 - Polynomial.X) ^ b := by
        linear_combination hAB
      have hdeg_rhs : (P - A * (1 - Polynomial.X) ^ b).natDegree ≤ a + b - 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg ?_)
        calc (A * (1 - Polynomial.X : Polynomial F) ^ b).natDegree
            ≤ A.natDegree + ((1 - Polynomial.X : Polynomial F) ^ b).natDegree := Polynomial.natDegree_mul_le
          _ ≤ (a - 1) + b := Nat.add_le_add hA_deg h1X_deg
          _ = a + b - 1 := by omega
      rw [← hBX, Polynomial.natDegree_mul_X_pow a hB0] at hdeg_rhs
      omega
  have hXa_nz : (RatFunc.X : RatFunc F) ^ a ≠ 0 := pow_ne_zero a RatFunc.X_ne_zero
  have h1X_nz : (1 - RatFunc.X : RatFunc F) ^ b ≠ 0 := pow_ne_zero b ratFunc_one_sub_X_ne_zero
  have hsplit : algebraMap (Polynomial F) (RatFunc F) P /
      (RatFunc.X ^ a * (1 - RatFunc.X) ^ b) =
      algebraMap (Polynomial F) (RatFunc F) A / RatFunc.X ^ a +
      algebraMap (Polynomial F) (RatFunc F) B / (1 - RatFunc.X) ^ b := by
    have hmap := congrArg (algebraMap (Polynomial F) (RatFunc F)) hAB
    simp only [map_add, map_mul, map_pow, map_sub, map_one, RatFunc.algebraMap_X] at hmap
    rw [← hmap]
    field_simp [hXa_nz, h1X_nz]
  have h1X_coeff0 : ∀ m : ℕ, ((1 - Polynomial.X : Polynomial F) ^ m).coeff 0 ≠ 0 := by
    intro m
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, sub_zero, one_pow]
    exact one_ne_zero
  have hres1 : ratRes0 (algebraMap (Polynomial F) (RatFunc F) P /
      (RatFunc.X ^ a * (1 - RatFunc.X) ^ b)) = A.coeff (a - 1) := by
    rw [hsplit, ratRes0_add, ratRes0_div_X_pow A ha]
    have hreg : (1 - RatFunc.X : RatFunc F) ^ b =
        algebraMap (Polynomial F) (RatFunc F) ((1 - Polynomial.X) ^ b) := by
      simp [RatFunc.algebraMap_X]
    rw [hreg, ratRes0_of_regular B _ (h1X_coeff0 b), add_zero]
  have hres2 : ratRes0 (ratFlip (algebraMap (Polynomial F) (RatFunc F) P /
      (RatFunc.X ^ a * (1 - RatFunc.X) ^ b))) = (-1 : F) ^ (b - 1) * B.coeff (b - 1) := by
    rw [hsplit, map_add, map_div₀, map_div₀, map_pow, map_pow, map_sub, map_one,
      ratFlip_algebraMap, ratFlip_algebraMap, ratFlip_X, sub_sub_cancel, ratRes0_add]
    have hreg : (1 - RatFunc.X : RatFunc F) ^ a =
        algebraMap (Polynomial F) (RatFunc F) ((1 - Polynomial.X) ^ a) := by
      simp [RatFunc.algebraMap_X]
    rw [hreg, ratRes0_of_regular _ _ (h1X_coeff0 a), zero_add,
      ratRes0_div_X_pow (polyFlip B) hb, polyFlip_coeff_top B hB_deg]
  rw [hres1, hres2]
  have hPcoeff : P.coeff (a + b - 1) = (-1 : F) ^ b * A.coeff (a - 1) + B.coeff (b - 1) := by
    rw [← hAB, Polynomial.coeff_add]
    have hterm2 : (B * Polynomial.X ^ a).coeff (a + b - 1) = B.coeff (b - 1) := by
      have heq : a + b - 1 = (b - 1) + a := by omega
      rw [heq, Polynomial.coeff_mul_X_pow]
    have hterm1 : (A * (1 - Polynomial.X) ^ b).coeff (a + b - 1) =
        (-1 : F) ^ b * A.coeff (a - 1) := by
      rw [Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun r s => A.coeff r * ((1 - Polynomial.X : Polynomial F) ^ b).coeff s),
        Finset.sum_eq_single (a - 1)]
      · have hsub : a + b - 1 - (a - 1) = b := by omega
        rw [hsub, one_sub_X_pow_coeff_top b, mul_comm]
      · intro r hr hrne
        have hrle : r ≤ a + b - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases h1 : a - 1 < r
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA_deg h1), zero_mul]
        · have h2 : b < a + b - 1 - r := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1X_deg h2), mul_zero]
      · intro hmem
        exfalso; apply hmem
        exact Finset.mem_range.mpr (by omega)
    rw [hterm1, hterm2]
  rw [hPcoeff]
  have hneg1 : (-1 : F) ^ b * (-1 : F) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hneg2 : (-1 : F) ^ b = -((-1 : F) ^ (b - 1)) := by
    have hb' : b = (b - 1) + 1 := by omega
    conv_lhs => rw [hb', pow_succ]
    ring
  calc A.coeff (a - 1) - (-1 : F) ^ (b - 1) * B.coeff (b - 1)
      = 1 * A.coeff (a - 1) + (-((-1 : F) ^ (b - 1))) * B.coeff (b - 1) := by ring
    _ = ((-1 : F) ^ b * (-1 : F) ^ b) * A.coeff (a - 1) + (-1 : F) ^ b * B.coeff (b - 1) := by
        rw [hneg1, hneg2]
    _ = (-1 : F) ^ b * ((-1 : F) ^ b * A.coeff (a - 1) + B.coeff (b - 1)) := by ring

/-- **One-variable Lemma 3.1**: if `a, b ≥ 1` and `deg P ≤ a + b - 2`, then
`Res_{u=0} P(1-u)/((1-u)^a u^b) = Res_{u=0} P(u)/(u^a (1-u)^b)`. -/
theorem ratRes0_ratFlip_eq {F : Type*} [Field F] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (P : Polynomial F) (hdeg : P.natDegree ≤ a + b - 2) :
    ratRes0 (ratFlip (algebraMap (Polynomial F) (RatFunc F) P /
        (RatFunc.X ^ a * (1 - RatFunc.X) ^ b))) =
      ratRes0 (algebraMap (Polynomial F) (RatFunc F) P /
        (RatFunc.X ^ a * (1 - RatFunc.X) ^ b)) := by
  have hdef := ratRes0_sub_ratFlip_defect ha hb P (by omega)
  have hzero : P.coeff (a + b - 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hzero, mul_zero, sub_eq_zero] at hdef
  exact hdef.symm

/-! ## Part 2: Multivariate Rational Function Fields, Iterated Residues, and Formal Power Series -/

/-- The `k`-variable rational function field over `ℚ`. -/
abbrev RatField (k : ℕ) := FractionRing (MvPolynomial (Fin k) ℚ)

/-- Canonical ring embedding `MvPolynomial (Fin k) ℚ →+* RatField k`. -/
noncomputable abbrev toRat {k : ℕ} : MvPolynomial (Fin k) ℚ →+* RatField k :=
  algebraMap (MvPolynomial (Fin k) ℚ) (RatField k)

/-- Indeterminate `x_i` in `RatField k`. -/
noncomputable abbrev ratX {k : ℕ} (i : Fin k) : RatField k := toRat (X i)

/-- Canonical ring embedding `MvPolynomial (Fin k) ℤ →+* RatField k`. -/
noncomputable def intPolyToRat {k : ℕ} : MvPolynomial (Fin k) ℤ →+* RatField k :=
  toRat.comp (MvPolynomial.map (Int.castRingHom ℚ))

lemma mvPoly_fin0_eq_C (q : MvPolynomial (Fin 0) ℚ) :
    q = MvPolynomial.C (MvPolynomial.constantCoeff q) := by
  ext d
  have hd : d = 0 := by ext i; exact Fin.elim0 i
  subst hd
  rw [MvPolynomial.coeff_C, ite_eq_left rfl, MvPolynomial.constantCoeff_eq]

/-- Equivalence `RatField 0 ≃+* ℚ`. -/
noncomputable def ratFieldZeroEquiv : RatField 0 ≃+* ℚ :=
  let toQ : RatField 0 →+* ℚ :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 0) ℚ))
      (g := MvPolynomial.constantCoeff (σ := Fin 0) (R := ℚ))
      (fun ⟨q, hq⟩ => by
        rw [mem_nonZeroDivisors_iff_ne_zero] at hq
        rw [isUnit_iff_ne_zero]
        intro h0
        have heq := mvPoly_fin0_eq_C q
        rw [h0, map_zero] at heq
        exact hq heq)
  let fromQ : ℚ →+* RatField 0 := toRat.comp MvPolynomial.C
  { toFun := toQ
    invFun := fromQ
    left_inv := fun f => by
      rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin 0) ℚ) f with ⟨p, q, _, rfl⟩
      have hp : toQ (toRat p) = MvPolynomial.constantCoeff p := IsLocalization.lift_eq _ p
      have hq : toQ (toRat q) = MvPolynomial.constantCoeff q := IsLocalization.lift_eq _ q
      rw [map_div₀, hp, hq, map_div₀]
      simp only [fromQ, RingHom.comp_apply, ← mvPoly_fin0_eq_C]
    right_inv := fun c => by
      change toQ (toRat (MvPolynomial.C c)) = c
      rw [show toQ (toRat (MvPolynomial.C c)) = MvPolynomial.constantCoeff (MvPolynomial.C c) from
        IsLocalization.lift_eq _ (MvPolynomial.C c)]
      simp
    map_mul' := toQ.map_mul
    map_add' := toQ.map_add }

lemma ratFieldZeroEquiv_toRat (p : MvPolynomial (Fin 0) ℚ) :
    ratFieldZeroEquiv (toRat p) = MvPolynomial.constantCoeff p :=
  IsLocalization.lift_eq _ p

lemma finSuccEquiv_C_eq (k : ℕ) (c : ℚ) :
    MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  have h := (MvPolynomial.finSuccEquiv ℚ k).commutes c
  simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using h

/-- Ring homomorphism isolating variable `0` of `RatField (k + 1)` into `RatFunc (RatField k)`. -/
noncomputable def toRatFuncZero (k : ℕ) : RatField (k + 1) →+* RatFunc (RatField k) :=
  let φ : MvPolynomial (Fin (k + 1)) ℚ →+* RatFunc (RatField k) :=
    ((algebraMap (Polynomial (RatField k)) (RatFunc (RatField k))).comp
      (Polynomial.mapRingHom (toRat (k := k)))).comp
      (MvPolynomial.finSuccEquiv ℚ k).toRingHom
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin (k + 1)) ℚ)) (g := φ) (by
    intro ⟨p, hp⟩
    rw [mem_nonZeroDivisors_iff_ne_zero] at hp
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 : Polynomial.map (toRat (k := k)) (MvPolynomial.finSuccEquiv ℚ k p) = 0 :=
      (IsFractionRing.injective (Polynomial (RatField k)) (RatFunc (RatField k)))
        (by simpa [φ] using h0)
    have h2 : MvPolynomial.finSuccEquiv ℚ k p = 0 :=
      Polynomial.map_injective (toRat (k := k)) (IsFractionRing.injective _ _) (by simpa using h1)
    exact hp ((MvPolynomial.finSuccEquiv ℚ k).injective (by rw [h2, map_zero])))

lemma toRatFuncZero_toRat (k : ℕ) (p : MvPolynomial (Fin (k + 1)) ℚ) :
    toRatFuncZero k (toRat p) =
      algebraMap (Polynomial (RatField k)) (RatFunc (RatField k))
        (Polynomial.map (toRat (k := k)) (MvPolynomial.finSuccEquiv ℚ k p)) :=
  IsLocalization.lift_eq _ p

lemma toRatFuncZero_ratX_zero (k : ℕ) :
    toRatFuncZero k (ratX (0 : Fin (k + 1))) = RatFunc.X := by
  rw [toRatFuncZero_toRat, MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, RatFunc.algebraMap_X]

lemma toRatFuncZero_ratX_succ (k : ℕ) (j : Fin k) :
    toRatFuncZero k (ratX j.succ) = RatFunc.C (ratX j) := by
  rw [toRatFuncZero_toRat, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, RatFunc.algebraMap_C]

/-- Residue in variable `0` mapping `RatField (k + 1) → RatField k`. -/
noncomputable def mvResZero (k : ℕ) (f : RatField (k + 1)) : RatField k :=
  ratRes0 (toRatFuncZero k f)

lemma mvResZero_zero (k : ℕ) : mvResZero k 0 = 0 := by
  simp [mvResZero, ratRes0_zero]

lemma mvResZero_add (k : ℕ) (f g : RatField (k + 1)) :
    mvResZero k (f + g) = mvResZero k f + mvResZero k g := by
  simp [mvResZero, ratRes0_add]

lemma mvResZero_neg (k : ℕ) (f : RatField (k + 1)) :
    mvResZero k (-f) = -mvResZero k f := by
  simp [mvResZero, ratRes0_neg]

lemma mvResZero_sub (k : ℕ) (f g : RatField (k + 1)) :
    mvResZero k (f - g) = mvResZero k f - mvResZero k g := by
  simp [mvResZero, ratRes0_sub]

lemma mvResZero_sum (k : ℕ) {ι : Type*} (s : Finset ι) (f : ι → RatField (k + 1)) :
    mvResZero k (∑ i ∈ s, f i) = ∑ i ∈ s, mvResZero k (f i) := by
  simp [mvResZero, map_sum, ratRes0_sum]

/-- Iterated algebraic origin residue `Res_{x_{k-1}=0} ... Res_{x_0=0} : RatField k → ℚ`
(taking variable `0` innermost up to variable `k - 1` outermost). -/
noncomputable def iterRes : ∀ {k : ℕ}, RatField k → ℚ
  | 0, f => ratFieldZeroEquiv f
  | k + 1, f => iterRes (mvResZero k f)

lemma iterRes_zero {k : ℕ} : iterRes (0 : RatField k) = 0 := by
  induction k with
  | zero => simp [iterRes]
  | succ k ih => simp [iterRes, mvResZero_zero, ih]

lemma iterRes_add {k : ℕ} (f g : RatField k) : iterRes (f + g) = iterRes f + iterRes g := by
  induction k with
  | zero => simp [iterRes]
  | succ k ih => simp [iterRes, mvResZero_add, ih]

lemma iterRes_neg {k : ℕ} (f : RatField k) : iterRes (-f) = -iterRes f := by
  induction k with
  | zero => simp [iterRes]
  | succ k ih => simp [iterRes, mvResZero_neg, ih]

lemma iterRes_sub {k : ℕ} (f g : RatField k) : iterRes (f - g) = iterRes f - iterRes g := by
  induction k with
  | zero => simp [iterRes]
  | succ k ih => simp [iterRes, mvResZero_sub, ih]

lemma iterRes_sum {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RatField k) :
    iterRes (∑ i ∈ s, f i) = ∑ i ∈ s, iterRes (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterRes_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, iterRes_add, ih]

lemma iterRes_ratCast_mul {k : ℕ} (c : ℚ) (f : RatField k) :
    iterRes ((c : RatField k) * f) = c * iterRes f := by
  induction k with
  | zero =>
    simp only [iterRes, map_mul, map_ratCast, Rat.cast_id]
  | succ k ih =>
    simp only [iterRes]
    have hmul : mvResZero k ((c : RatField (k + 1)) * f) = (c : RatField k) * mvResZero k f := by
      unfold mvResZero
      rw [map_mul, map_ratCast]
      have hC : (c : RatFunc (RatField k)) = RatFunc.C (c : RatField k) := by
        rw [map_ratCast]
      rw [hC, ratRes0_C_mul]
    rw [hmul, ih]

/-- Lift an injective variable map `ι : Fin m ↪ Fin k` to a ring homomorphism `RatField m →+* RatField k`. -/
noncomputable def embedRat {m k : ℕ} (ι : Fin m ↪ Fin k) : RatField m →+* RatField k :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin m) ℚ))
    (g := toRat.comp (MvPolynomial.rename ι).toRingHom) (by
      intro ⟨p, hp⟩
      rw [mem_nonZeroDivisors_iff_ne_zero] at hp
      rw [isUnit_iff_ne_zero]
      intro h0
      have h1 : MvPolynomial.rename ι p = 0 :=
        (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RatField k)) (by simpa using h0)
      exact hp ((MvPolynomial.rename_injective ι ι.injective) (by rw [h1, map_zero])))

lemma embedRat_toRat {m k : ℕ} (ι : Fin m ↪ Fin k) (p : MvPolynomial (Fin m) ℚ) :
    embedRat ι (toRat p) = toRat (MvPolynomial.rename ι p) :=
  IsLocalization.lift_eq _ p

lemma embedRat_ratX {m k : ℕ} (ι : Fin m ↪ Fin k) (i : Fin m) :
    embedRat ι (ratX i) = ratX (ι i) := by
  rw [embedRat_toRat, MvPolynomial.rename_X]

lemma embedRat_comp {l m k : ℕ} (ι₁ : Fin l ↪ Fin m) (ι₂ : Fin m ↪ Fin k) (f : RatField l) :
    embedRat ι₂ (embedRat ι₁ f) = embedRat (ι₁.trans ι₂) f := by
  rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin l) ℚ) f with ⟨p, q, _, rfl⟩
  simp only [map_div₀, embedRat_toRat, MvPolynomial.rename_rename]
  rfl

/-- Underlying ring homomorphism lifting `wbAction g` to `RatField k`. -/
noncomputable def wbRatActionHom {k : ℕ} (g : WB k) : RatField k →+* RatField k :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin k) ℚ))
    (g := toRat.comp (wbAction g).toRingHom)
    (fun ⟨q, hq⟩ => by
      rw [mem_nonZeroDivisors_iff_ne_zero] at hq
      rw [isUnit_iff_ne_zero]
      intro h0
      have h1 : wbAction (R := ℚ) g q = 0 :=
        (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RatField k)) (by simpa using h0)
      have h2 := congrArg (wbAction (R := ℚ) (wbInv g)) h1
      rw [← wbAction_mul, wbMul_inv_left, wbAction_one, map_zero] at h2
      exact hq h2)

lemma wbRatActionHom_toRat {k : ℕ} (g : WB k) (p : MvPolynomial (Fin k) ℚ) :
    wbRatActionHom g (toRat p) = toRat (wbAction g p) :=
  IsLocalization.lift_eq _ p

/-- Lift `wbAction g` on `MvPolynomial (Fin k) ℚ` to a ring automorphism `wbRatAction g` on `RatField k`. -/
noncomputable def wbRatAction {k : ℕ} (g : WB k) : RatField k ≃+* RatField k :=
  have hcomp : ∀ h₁ h₂ : WB k, ∀ f : RatField k,
      wbRatActionHom h₁ (wbRatActionHom h₂ f) = wbRatActionHom (wbMul h₁ h₂) f := by
    intro h₁ h₂ f
    rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℚ) f with ⟨p, q, _, rfl⟩
    simp only [map_div₀, wbRatActionHom_toRat, ← wbAction_mul]
  have hone : ∀ f : RatField k, wbRatActionHom (wbOne k) f = f := by
    intro f
    rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℚ) f with ⟨p, q, _, rfl⟩
    simp only [map_div₀, wbRatActionHom_toRat, wbAction_one]
  { toFun := wbRatActionHom g
    invFun := wbRatActionHom (wbInv g)
    left_inv := fun f => by rw [hcomp, wbMul_inv_left, hone]
    right_inv := fun f => by rw [hcomp, wbMul_inv_right, hone]
    map_mul' := (wbRatActionHom g).map_mul
    map_add' := (wbRatActionHom g).map_add }

lemma wbRatAction_toRat {k : ℕ} (g : WB k) (p : MvPolynomial (Fin k) ℚ) :
    wbRatAction g (toRat p) = toRat (wbAction g p) :=
  wbRatActionHom_toRat g p

lemma wbRatAction_ratX {k : ℕ} (g : WB k) (i : Fin k) :
    wbRatAction g (ratX i) = flipExpr (g.2 i) (ratX (g.1 i)) := by
  rw [wbRatAction_toRat, wbAction_X]
  cases g.2 i <;> simp [flipExpr]

lemma wbRatAction_one {k : ℕ} (f : RatField k) : wbRatAction (wbOne k) f = f := by
  rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℚ) f with ⟨p, q, _, rfl⟩
  simp [map_div₀, wbRatAction_toRat, wbAction_one]

lemma wbRatAction_mul {k : ℕ} (g₁ g₂ : WB k) (f : RatField k) :
    wbRatAction (wbMul g₁ g₂) f = wbRatAction g₁ (wbRatAction g₂ f) := by
  rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℚ) f with ⟨p, q, _, rfl⟩
  simp [map_div₀, wbRatAction_toRat, wbAction_mul]

lemma toRatFuncZero_embedRat_succ (k : ℕ) (f : RatField k) :
    toRatFuncZero k (embedRat ⟨Fin.succ, Fin.succ_injective k⟩ f) = RatFunc.C f := by
  rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℚ) f with ⟨p, q, _, rfl⟩
  have hstep : ∀ r : MvPolynomial (Fin k) ℚ,
      toRatFuncZero k (embedRat ⟨Fin.succ, Fin.succ_injective k⟩ (toRat r)) =
        RatFunc.C (toRat r) := by
    intro r
    rw [embedRat_toRat, toRatFuncZero_toRat]
    have hfin : MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.rename Fin.succ r) = Polynomial.C r := by
      have hcomp : (MvPolynomial.finSuccEquiv ℚ k).toRingHom.comp (MvPolynomial.rename Fin.succ).toRingHom =
          Polynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [finSuccEquiv_C_eq]
        · intro j; simp [MvPolynomial.finSuccEquiv_X_succ]
      exact RingHom.congr_fun hcomp r
    change algebraMap (Polynomial (RatField k)) (RatFunc (RatField k))
        (Polynomial.map toRat (MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.rename Fin.succ r))) =
      RatFunc.C (toRat r)
    rw [hfin, Polynomial.map_C, RatFunc.algebraMap_C]
  rw [map_div₀, map_div₀, map_div₀, hstep p, hstep q]

lemma mvResZero_embedRat_succ_mul (k : ℕ) (c : RatField k) (f : RatField (k + 1)) :
    mvResZero k (embedRat ⟨Fin.succ, Fin.succ_injective k⟩ c * f) = c * mvResZero k f := by
  unfold mvResZero
  rw [map_mul, toRatFuncZero_embedRat_succ, ratRes0_C_mul]

lemma toRatFuncZero_wbFlip_zero (k : ℕ) (f : RatField (k + 1)) :
    toRatFuncZero k (wbRatAction (wbFlip (0 : Fin (k + 1))) f) = ratFlip (toRatFuncZero k f) := by
  rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin (k + 1)) ℚ) f with ⟨p, q, _, rfl⟩
  have hpoly : ∀ r : MvPolynomial (Fin (k + 1)) ℚ,
      toRatFuncZero k (wbRatAction (wbFlip 0) (toRat r)) = ratFlip (toRatFuncZero k (toRat r)) := by
    intro r
    have hcomp : ((toRatFuncZero k).comp (wbRatAction (wbFlip 0)).toRingHom).comp toRat =
        (ratFlip.toRingHom.comp (toRatFuncZero k)).comp toRat := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          wbRatAction_toRat, toRatFuncZero_toRat]
        have hwbC : wbAction (R := ℚ) (wbFlip (0 : Fin (k + 1))) (MvPolynomial.C c) = MvPolynomial.C c := by
          simp [wbAction]
        rw [hwbC, finSuccEquiv_C_eq, Polynomial.map_C, RatFunc.algebraMap_C, ratFlip_C]
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
          change toRatFuncZero k (wbRatAction (wbFlip 0) (ratX 0)) = ratFlip (toRatFuncZero k (ratX 0))
          rw [wbRatAction_ratX, toRatFuncZero_ratX_zero, ratFlip_X]
          simp [wbFlip, flipExpr, toRatFuncZero_ratX_zero]
        · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
          change toRatFuncZero k (wbRatAction (wbFlip 0) (ratX j.succ)) = ratFlip (toRatFuncZero k (ratX j.succ))
          rw [wbRatAction_ratX, toRatFuncZero_ratX_succ, ratFlip_C]
          simp [wbFlip, flipExpr, toRatFuncZero_ratX_succ]
    exact RingHom.congr_fun hcomp r
  rw [map_div₀, map_div₀, map_div₀, map_div₀, hpoly p, hpoly q]

/-! ### Compatibility of `iterRes` with `MvPowerSeries` and `S_k` Invariance at Zero Reflections -/

/-- Recursive polynomial numerator sequence for dividing a power series in `u` over a ring `A`
by a polynomial `q` whose `u = 0` coefficient is `q₀`. -/
noncomputable def divNumSeq {A : Type*} [CommRing A] (p q : Polynomial A) : ℕ → A
  | 0 => p.coeff 0
  | m + 1 =>
    p.coeff (m + 1) * (q.coeff 0) ^ (m + 1) -
      ∑ r : Fin (m + 1), q.coeff (m + 1 - r.val) * (q.coeff 0) ^ (m - r.val) * divNumSeq p q r.val

/-- Universal characterization of `divNumSeq`: in any commutative ring `R` where the image of `q.coeff 0`
is invertible (with inverse `q₀_inv`), the sequence `c m = φ(divNumSeq p q m) * q₀_inv^(m + 1)`
satisfies the Cauchy-product identity `∑_{r=0}^m φ(q.coeff (m - r)) * c r = φ(p.coeff m)`. -/
lemma divNumSeq_spec {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R)
    (p q : Polynomial A) (q₀_inv : R) (hinv : φ (q.coeff 0) * q₀_inv = 1) (m : ℕ) :
    (∑ r ∈ Finset.range (m + 1),
      φ (q.coeff (m - r)) * (φ (divNumSeq p q r) * q₀_inv ^ (r + 1))) = φ (p.coeff m) := by
  cases m with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, divNumSeq, zero_add, pow_one]
    rw [mul_left_comm, hinv, mul_one]
  | succ m =>
    rw [Finset.sum_range_succ, Nat.sub_self]
    have hpow : ∀ r : ℕ, r ≤ m →
        φ (q.coeff 0) ^ (m - r) * q₀_inv ^ (m + 1) = q₀_inv ^ (r + 1) := by
      intro r hr
      have heq : m + 1 = (m - r) + (r + 1) := by omega
      rw [heq, pow_add, ← mul_assoc, ← mul_pow, hinv, one_pow, one_mul]
    have hlast : φ (q.coeff 0) * (φ (divNumSeq p q (m + 1)) * q₀_inv ^ (m + 2)) =
        φ (p.coeff (m + 1)) -
        ∑ r ∈ Finset.range (m + 1),
          φ (q.coeff (m + 1 - r)) * (φ (divNumSeq p q r) * q₀_inv ^ (r + 1)) := by
      simp only [divNumSeq, map_sub, map_mul, map_pow, map_sum]
      have hqinv : φ (q.coeff 0) * q₀_inv ^ (m + 2) = q₀_inv ^ (m + 1) := by
        rw [pow_succ', ← mul_assoc, hinv, one_mul]
      calc φ (q.coeff 0) *
            ((φ (p.coeff (m + 1)) * φ (q.coeff 0) ^ (m + 1) -
              ∑ r : Fin (m + 1), φ (q.coeff (m + 1 - r.val)) * φ (q.coeff 0) ^ (m - r.val) *
                φ (divNumSeq p q r.val)) * q₀_inv ^ (m + 2))
          = (φ (p.coeff (m + 1)) * φ (q.coeff 0) ^ (m + 1) -
              ∑ r : Fin (m + 1), φ (q.coeff (m + 1 - r.val)) * φ (q.coeff 0) ^ (m - r.val) *
                φ (divNumSeq p q r.val)) * (φ (q.coeff 0) * q₀_inv ^ (m + 2)) := by ring
        _ = (φ (p.coeff (m + 1)) * φ (q.coeff 0) ^ (m + 1)) * q₀_inv ^ (m + 1) -
            (∑ r : Fin (m + 1), φ (q.coeff (m + 1 - r.val)) * φ (q.coeff 0) ^ (m - r.val) *
              φ (divNumSeq p q r.val)) * q₀_inv ^ (m + 1) := by rw [hqinv, sub_mul]
        _ = φ (p.coeff (m + 1)) -
            ∑ r : Fin (m + 1), φ (q.coeff (m + 1 - r.val)) * (φ (divNumSeq p q r.val) * q₀_inv ^ (r.val + 1)) := by
              congr 1
              · rw [mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
              · rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun r _ => ?_
                have hr : r.val ≤ m := Nat.lt_succ_iff.mp r.isLt
                calc φ (q.coeff (m + 1 - r.val)) * φ (q.coeff 0) ^ (m - r.val) *
                      φ (divNumSeq p q r.val) * q₀_inv ^ (m + 1)
                    = φ (q.coeff (m + 1 - r.val)) * (φ (divNumSeq p q r.val) *
                        (φ (q.coeff 0) ^ (m - r.val) * q₀_inv ^ (m + 1))) := by ring
                  _ = φ (q.coeff (m + 1 - r.val)) * (φ (divNumSeq p q r.val) * q₀_inv ^ (r.val + 1)) := by
                        rw [hpow r.val hr]
        _ = φ (p.coeff (m + 1)) -
            ∑ r ∈ Finset.range (m + 1),
              φ (q.coeff (m + 1 - r)) * (φ (divNumSeq p q r) * q₀_inv ^ (r + 1)) := by
              congr 1
              rw [Fin.sum_univ_eq_sum_range (fun r =>
                φ (q.coeff (m + 1 - r)) * (φ (divNumSeq p q r) * q₀_inv ^ (r + 1))) (m + 1)]
    rw [hlast]; ring

/-- Uniqueness of power-series division coefficients in `PowerSeries R` when `constantCoeff q` is a unit. -/
lemma powerSeries_coeff_eq_divNumSeq {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R)
    (p q : Polynomial A) (q₀_inv : R) (hinv : φ (q.coeff 0) * q₀_inv = 1)
    (S : PowerSeries R)
    (hS : ((q.map φ : Polynomial R) : PowerSeries R) * S = ((p.map φ : Polynomial R) : PowerSeries R))
    (m : ℕ) :
    PowerSeries.coeff m S = φ (divNumSeq p q m) * q₀_inv ^ (m + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hcm := congrArg (PowerSeries.coeff m) hS
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a ((q.map φ : Polynomial R) : PowerSeries R) * PowerSeries.coeff b S) m,
      ← Finset.sum_range_reflect, Polynomial.coeff_coe, Polynomial.coeff_map] at hcm
    have hsum_anti :
        (∑ r ∈ Finset.range (m + 1),
          PowerSeries.coeff (m + 1 - 1 - r) ((q.map φ : Polynomial R) : PowerSeries R) *
            PowerSeries.coeff (m - (m + 1 - 1 - r)) S) =
        ∑ r ∈ Finset.range (m + 1), φ (q.coeff (m - r)) * PowerSeries.coeff r S := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have h1 : m + 1 - 1 - r = m - r := by omega
      have h2 : m - (m - r) = r := by omega
      rw [h1, h2, Polynomial.coeff_coe, Polynomial.coeff_map]
    rw [hsum_anti] at hcm
    have hspec := divNumSeq_spec φ p q q₀_inv hinv m
    rw [Finset.sum_range_succ, Nat.sub_self] at hcm hspec
    have hprev :
        (∑ r ∈ Finset.range m, φ (q.coeff (m - r)) * PowerSeries.coeff r S) =
        ∑ r ∈ Finset.range m, φ (q.coeff (m - r)) * (φ (divNumSeq p q r) * q₀_inv ^ (r + 1)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [ih r (Finset.mem_range.mp hr)]
    rw [hprev] at hcm
    have hdiff : φ (q.coeff 0) * PowerSeries.coeff m S =
        φ (q.coeff 0) * (φ (divNumSeq p q m) * q₀_inv ^ (m + 1)) := by
      linear_combination hcm - hspec
    have := congrArg (fun t => q₀_inv * t) hdiff
    simp only [← mul_assoc, mul_comm q₀_inv (φ (q.coeff 0)), hinv, one_mul] at this
    exact this

/-- Embedding `MvPolynomial σ ℚ →+* MvPowerSeries σ ℚ` as a bundled ring homomorphism. -/
noncomputable def mvPolyToPS {σ : Type*} : MvPolynomial σ ℚ →+* MvPowerSeries σ ℚ :=
  MvPolynomial.coeToMvPowerSeries.ringHom

lemma mvPolyToPS_constantCoeff {σ : Type*} (p : MvPolynomial σ ℚ) :
    MvPowerSeries.constantCoeff (mvPolyToPS p) = MvPolynomial.constantCoeff p := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact MvPolynomial.coeff_coe p 0

/-- **Power-Series Compatibility Theorem**: for any polynomials `p, q ∈ ℚ[x_0, ..., x_{k-1}]` with
`q(0) ≠ 0` and positive integers `e_i ≥ 1`, the iterated origin residue of
`p / ((∏ x_i^{e_i}) * q)` equals the `[∏ x_i^{e_i - 1}]` coefficient of `p * q⁻¹` in `ℚ[[x_0, ..., x_{k-1}]]`. -/
theorem iterRes_eq_mvPowerSeries_coeff :
    ∀ {k : ℕ} (p q : MvPolynomial (Fin k) ℚ) (_hq : MvPolynomial.constantCoeff q ≠ 0)
      (e : Fin k → ℕ) (_he : ∀ i, 1 ≤ e i),
      iterRes (toRat p / ((∏ i : Fin k, ratX i ^ e i) * toRat q)) =
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (fun i => e i - 1))
          (mvPolyToPS p * (mvPolyToPS q)⁻¹)
  | 0, p, q, hq, e, _ => by
    simp only [iterRes, Finset.univ_eq_empty, Finset.prod_empty, one_mul, map_div₀,
      ratFieldZeroEquiv_toRat]
    have h0 : Finsupp.equivFunOnFinite.symm (fun i : Fin 0 => e i - 1) = 0 := by
      ext i; exact Fin.elim0 i
    rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      MvPowerSeries.constantCoeff_inv, mvPolyToPS_constantCoeff, mvPolyToPS_constantCoeff,
      div_eq_mul_inv]
  | k + 1, p, q, hq, e, he => by
    simp only [iterRes]
    let p_u : Polynomial (MvPolynomial (Fin k) ℚ) := MvPolynomial.finSuccEquiv ℚ k p
    let q_u : Polynomial (MvPolynomial (Fin k) ℚ) := MvPolynomial.finSuccEquiv ℚ k q
    let q₀ : MvPolynomial (Fin k) ℚ := q_u.coeff 0
    have hq₀_cc : MvPolynomial.constantCoeff q₀ ≠ 0 := by
      have hcc : MvPolynomial.constantCoeff q₀ = MvPolynomial.constantCoeff q := by
        have hcomp :
            (MvPolynomial.constantCoeff (σ := Fin k) (R := ℚ)).comp
              ((Polynomial.evalRingHom (0 : MvPolynomial (Fin k) ℚ)).comp
                (MvPolynomial.finSuccEquiv ℚ k).toRingHom) =
            MvPolynomial.constantCoeff (σ := Fin (k + 1)) (R := ℚ) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [finSuccEquiv_C_eq]
          · intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [MvPolynomial.finSuccEquiv_X_zero]
            · simp [MvPolynomial.finSuccEquiv_X_succ]
        have h1 := RingHom.congr_fun hcomp q
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coe_evalRingHom] at h1
        rw [← Polynomial.coeff_zero_eq_eval_zero] at h1
        exact h1
      rw [hcc]; exact hq
    have hq₀_nz : q₀ ≠ 0 := fun h0 => hq₀_cc (by rw [h0, map_zero])
    have hq₀_rat_nz : toRat q₀ ≠ 0 := fun h0 =>
      hq₀_nz ((IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RatField k)) (by rw [h0, map_zero]))
    -- Compute `mvResZero k`
    let d_rest : RatField k := ∏ j : Fin k, ratX j ^ e j.succ
    have hd_embed : (∏ i : Fin (k + 1), ratX i ^ e i) =
        ratX (0 : Fin (k + 1)) ^ e 0 * embedRat ⟨Fin.succ, Fin.succ_injective k⟩ d_rest := by
      rw [Fin.prod_univ_succ]
      congr 1
      simp only [d_rest, map_prod, map_pow, embedRat_ratX]
      rfl
    have hmv : mvResZero k (toRat p / ((∏ i : Fin (k + 1), ratX i ^ e i) * toRat q)) =
        toRat (divNumSeq p_u q_u (e 0 - 1)) / (d_rest * toRat (q₀ ^ e 0)) := by
      rw [hd_embed]
      have hrearr : toRat p / ((ratX 0 ^ e 0 * embedRat ⟨Fin.succ, Fin.succ_injective k⟩ d_rest) * toRat q) =
          embedRat ⟨Fin.succ, Fin.succ_injective k⟩ d_rest⁻¹ *
            (toRat p / (ratX 0 ^ e 0 * toRat q)) := by
        rw [map_inv₀]; ring
      rw [hrearr, mvResZero_embedRat_succ_mul]
      have hres_inner : mvResZero k (toRat p / (ratX 0 ^ e 0 * toRat q)) =
          toRat (divNumSeq p_u q_u (e 0 - 1)) / toRat (q₀ ^ e 0) := by
        unfold mvResZero
        rw [map_div₀, map_mul, map_pow, toRatFuncZero_ratX_zero, toRatFuncZero_toRat,
          toRatFuncZero_toRat]
        have hq_c0 : (Polynomial.map (toRat (k := k)) q_u).coeff 0 ≠ 0 := by
          rw [Polynomial.coeff_map]; exact hq₀_rat_nz
        rw [ratRes0_div_X_pow_mul_regular _ _ hq_c0 (he 0)]
        have hS_eq : ((Polynomial.map (toRat (k := k)) q_u : Polynomial (RatField k)) : PowerSeries (RatField k)) *
            (((Polynomial.map (toRat (k := k)) p_u : Polynomial (RatField k)) : PowerSeries (RatField k)) *
              ((Polynomial.map (toRat (k := k)) q_u : Polynomial (RatField k)) : PowerSeries (RatField k))⁻¹) =
            ((Polynomial.map (toRat (k := k)) p_u : Polynomial (RatField k)) : PowerSeries (RatField k)) := by
          have hqc : ((Polynomial.map (toRat (k := k)) q_u : Polynomial (RatField k)) : PowerSeries (RatField k)).constantCoeff ≠ 0 := by
            rw [Polynomial.constantCoeff_coe]; exact hq_c0
          rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hqc, mul_one]
        have hcoeff := powerSeries_coeff_eq_divNumSeq (toRat (k := k)) p_u q_u (toRat q₀)⁻¹
          (mul_inv_cancel₀ hq₀_rat_nz) _ hS_eq (e 0 - 1)
        rw [hcoeff]
        have he0 : (e 0 - 1) + 1 = e 0 := by have := he 0; omega
        rw [he0, map_pow, div_eq_mul_inv, inv_pow]
      rw [hres_inner]; ring
    rw [hmv]
    have hqpow_cc : MvPolynomial.constantCoeff (q₀ ^ e 0) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero _ hq₀_cc
    rw [iterRes_eq_mvPowerSeries_coeff (divNumSeq p_u q_u (e 0 - 1)) (q₀ ^ e 0) hqpow_cc
      (fun j => e j.succ) (fun j => he j.succ)]
    have hfin_comm : ∀ r : MvPolynomial (Fin (k + 1)) ℚ,
        MvPowerSeries.finSuccEquiv ℚ k (mvPolyToPS r) =
          (((MvPolynomial.finSuccEquiv ℚ k r).map mvPolyToPS : Polynomial (MvPowerSeries (Fin k) ℚ)) :
            PowerSeries (MvPowerSeries (Fin k) ℚ)) := by
      intro r
      have hcomp :
          (MvPowerSeries.finSuccEquiv ℚ k).toRingHom.comp (mvPolyToPS (σ := Fin (k + 1))) =
          ((Polynomial.coeToPowerSeries.ringHom (R := MvPowerSeries (Fin k) ℚ)).comp
            (Polynomial.mapRingHom (mvPolyToPS (σ := Fin k)))).comp
            (MvPolynomial.finSuccEquiv ℚ k).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change MvPowerSeries.finSuccEquiv ℚ k (mvPolyToPS (MvPolynomial.C c)) =
            ((Polynomial.map (mvPolyToPS (σ := Fin k)) (MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.C c)) :
              Polynomial (MvPowerSeries (Fin k) ℚ)) : PowerSeries (MvPowerSeries (Fin k) ℚ))
          rw [show mvPolyToPS (MvPolynomial.C c) = MvPowerSeries.C c by simp [mvPolyToPS],
            MvPowerSeries.finSuccEquiv_C, finSuccEquiv_C_eq, Polynomial.map_C, Polynomial.coe_C]
          simp [mvPolyToPS]
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [mvPolyToPS, MvPolynomial.finSuccEquiv_X_zero, MvPowerSeries.finSuccEquiv_X_zero,
              Polynomial.coeToPowerSeries.ringHom]
          · simp [mvPolyToPS, MvPolynomial.finSuccEquiv_X_succ, MvPowerSeries.finSuccEquiv_X_succ,
              Polynomial.coeToPowerSeries.ringHom]
      exact RingHom.congr_fun hcomp r
    have hq_ps_cc : MvPowerSeries.constantCoeff (mvPolyToPS q) ≠ 0 := by
      rw [mvPolyToPS_constantCoeff]; exact hq
    have hq₀_ps_cc : MvPowerSeries.constantCoeff (mvPolyToPS q₀) ≠ 0 := by
      rw [mvPolyToPS_constantCoeff]; exact hq₀_cc
    let S : PowerSeries (MvPowerSeries (Fin k) ℚ) :=
      MvPowerSeries.finSuccEquiv ℚ k (mvPolyToPS p * (mvPolyToPS q)⁻¹)
    have hS_eq : ((q_u.map mvPolyToPS : Polynomial (MvPowerSeries (Fin k) ℚ)) :
          PowerSeries (MvPowerSeries (Fin k) ℚ)) * S =
        ((p_u.map mvPolyToPS : Polynomial (MvPowerSeries (Fin k) ℚ)) :
          PowerSeries (MvPowerSeries (Fin k) ℚ)) := by
      rw [← hfin_comm q, ← hfin_comm p]
      dsimp only [S]
      rw [← map_mul, mul_left_comm, MvPowerSeries.mul_inv_cancel _ hq_ps_cc, mul_one]
    have hcoeff_S := powerSeries_coeff_eq_divNumSeq (mvPolyToPS (σ := Fin k)) p_u q_u
      (mvPolyToPS q₀)⁻¹ (MvPowerSeries.mul_inv_cancel _ hq₀_ps_cc) S hS_eq (e 0 - 1)
    have hfin_coeff := MvPowerSeries.coeff_coeff_finSuccEquiv (R := ℚ) (n := k)
      (mvPolyToPS p * (mvPolyToPS q)⁻¹) (k := e 0 - 1)
      (x := Finsupp.equivFunOnFinite.symm (fun j : Fin k => e j.succ - 1))
    have hexp_eq :
        Finsupp.cons (e 0 - 1) (Finsupp.equivFunOnFinite.symm (fun j : Fin k => e j.succ - 1)) =
        Finsupp.equivFunOnFinite.symm (fun i : Fin (k + 1) => e i - 1) := by
      ext i
      refine Fin.cases (by simp) (fun j => by simp) i
    rw [← hexp_eq, ← hfin_coeff]
    change MvPowerSeries.coeff _ (mvPolyToPS (divNumSeq p_u q_u (e 0 - 1)) * (mvPolyToPS (q₀ ^ e 0))⁻¹) =
      MvPowerSeries.coeff _ (PowerSeries.coeff (e 0 - 1) S)
    rw [hcoeff_S]
    have he0 : (e 0 - 1) + 1 = e 0 := by have := he 0; omega
    rw [he0, map_pow]
    have hinv_pow : ((mvPolyToPS q₀) ^ e 0)⁻¹ = ((mvPolyToPS q₀)⁻¹) ^ e 0 := by
      have h1 : (mvPolyToPS q₀) ^ e 0 * ((mvPolyToPS q₀)⁻¹) ^ e 0 = 1 := by
        rw [← mul_pow, MvPowerSeries.mul_inv_cancel _ hq₀_ps_cc, one_pow]
      exact (MvPowerSeries.inv_eq_iff_mul_eq_one (by
        rw [map_pow]; exact pow_ne_zero _ hq₀_ps_cc)).mpr (by rw [mul_comm]; exact h1)
    rw [hinv_pow]

/-- **`S_k` Permutation Invariance at Zero Reflections**: if `q(0) ≠ 0` and all `e_i ≥ 1`,
then permuting variables by any `π ∈ S_k` leaves `iterRes` unchanged. -/
theorem iterRes_wbPerm_of_regular {k : ℕ} (p q : MvPolynomial (Fin k) ℚ)
    (hq : MvPolynomial.constantCoeff q ≠ 0) (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (π : Equiv.Perm (Fin k)) :
    iterRes (wbRatAction (wbPerm π) (toRat p / ((∏ i : Fin k, ratX i ^ e i) * toRat q))) =
      iterRes (toRat p / ((∏ i : Fin k, ratX i ^ e i) * toRat q)) := by
  have hact : wbRatAction (wbPerm π) (toRat p / ((∏ i : Fin k, ratX i ^ e i) * toRat q)) =
      toRat (MvPolynomial.rename π p) /
        ((∏ j : Fin k, ratX j ^ e (π.symm j)) * toRat (MvPolynomial.rename π q)) := by
    rw [map_div₀, map_mul, map_prod, wbRatAction_toRat, wbRatAction_toRat,
      wbAction_perm, wbAction_perm]
    congr 2
    have hX : ∀ i : Fin k, wbRatAction (wbPerm π) (ratX i ^ e i) = ratX (π i) ^ e i := fun i => by
      rw [map_pow, wbRatAction_ratX]; simp [wbPerm, flipExpr]
    simp_rw [hX]
    exact Fintype.prod_equiv π (fun i => ratX (π i) ^ e i) (fun j => ratX j ^ e (π.symm j))
      (fun i => by simp)
  rw [hact]
  have hq_ren : MvPolynomial.constantCoeff (MvPolynomial.rename π q) ≠ 0 := by
    rwa [MvPolynomial.constantCoeff_rename]
  rw [iterRes_eq_mvPowerSeries_coeff (MvPolynomial.rename π p) (MvPolynomial.rename π q) hq_ren
      (fun j => e (π.symm j)) (fun j => he (π.symm j)),
    iterRes_eq_mvPowerSeries_coeff p q hq e he]
  have hren_ps : ∀ r : MvPolynomial (Fin k) ℚ,
      mvPolyToPS (MvPolynomial.rename π r) = MvPowerSeries.rename π (mvPolyToPS r) := by
    intro r
    have hcomp : (mvPolyToPS (σ := Fin k)).comp (MvPolynomial.rename π).toRingHom =
        (MvPowerSeries.rename π).toRingHom.comp (mvPolyToPS (σ := Fin k)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [mvPolyToPS, MvPowerSeries.rename_C]
      · intro i; simp [mvPolyToPS, MvPowerSeries.rename_X]
    exact RingHom.congr_fun hcomp r
  rw [hren_ps p, hren_ps q]
  have hq_ps_cc : MvPowerSeries.constantCoeff (mvPolyToPS q) ≠ 0 := by
    rw [mvPolyToPS_constantCoeff]; exact hq
  have hren_inv : (MvPowerSeries.rename π (mvPolyToPS q))⁻¹ =
      MvPowerSeries.rename π (mvPolyToPS q)⁻¹ := by
    apply (MvPowerSeries.inv_eq_iff_mul_eq_one ?_).mpr
    · rw [← map_mul, MvPowerSeries.inv_mul_cancel _ hq_ps_cc, map_one]
    · rw [← hren_ps q, mvPolyToPS_constantCoeff]; exact hq_ren
  rw [hren_inv, ← map_mul]
  have hexp :
      Finsupp.equivFunOnFinite.symm (fun j : Fin k => e (π.symm j) - 1) =
      Finsupp.embDomain π.toEmbedding (Finsupp.equivFunOnFinite.symm (fun i : Fin k => e i - 1)) := by
    ext j
    have hj : j = π.toEmbedding (π.symm j) := by simp
    conv_rhs => rw [hj]
    rw [Finsupp.embDomain_apply_self]
    simp
  rw [hexp]
  exact MvPowerSeries.coeff_embDomain_rename π.toEmbedding _ _

/-! ### Disjoint-Block Shuffle Factorization for `iterRes` -/

/-- Helper: `mvResZero` commutes with any embedding `ι : Fin (m + 1) ↪ Fin (k + 1)` that maps `0 ↦ 0`
and lifts `ι' : Fin m ↪ Fin k` on successors. -/
lemma mvResZero_embedRat_cons {m k : ℕ} (ι : Fin (m + 1) ↪ Fin (k + 1)) (ι' : Fin m ↪ Fin k)
    (h0 : ι 0 = 0) (hsucc : ∀ j : Fin m, ι j.succ = (ι' j).succ) (A : RatField (m + 1)) :
    mvResZero k (embedRat ι A) = embedRat ι' (mvResZero m A) := by
  unfold mvResZero
  rw [← ratRes0_mapField (embedRat ι')]
  congr 1
  rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin (m + 1)) ℚ) A with ⟨p, q, _, rfl⟩
  have hpoly : ∀ r : MvPolynomial (Fin (m + 1)) ℚ,
      toRatFuncZero k (embedRat ι (toRat r)) =
        ratFuncMapField (embedRat ι') (toRatFuncZero m (toRat r)) := by
    intro r
    have hc : ((toRatFuncZero k).comp (embedRat ι)).comp toRat =
        ((ratFuncMapField (embedRat ι')).comp (toRatFuncZero m)).comp toRat := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, embedRat_toRat, MvPolynomial.rename_C, toRatFuncZero_toRat,
          finSuccEquiv_C_eq, Polynomial.map_C, RatFunc.algebraMap_C, ratFuncMapField_C]
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [RingHom.comp_apply]
          change toRatFuncZero k (embedRat ι (ratX 0)) =
            ratFuncMapField (embedRat ι') (toRatFuncZero m (ratX 0))
          rw [embedRat_ratX, h0, toRatFuncZero_ratX_zero, toRatFuncZero_ratX_zero, ratFuncMapField_X]
        · simp only [RingHom.comp_apply]
          change toRatFuncZero k (embedRat ι (ratX j.succ)) =
            ratFuncMapField (embedRat ι') (toRatFuncZero m (ratX j.succ))
          rw [embedRat_ratX, hsucc j, toRatFuncZero_ratX_succ, toRatFuncZero_ratX_succ,
            ratFuncMapField_C, embedRat_ratX]
    exact RingHom.congr_fun hc r
  rw [map_div₀, map_div₀, map_div₀, map_div₀, hpoly p, hpoly q]

/-- **Shuffle Factorization of `iterRes`**: If `e : Fin m ⊕ Fin n ≃ Fin k` is strictly monotone on
both `Fin m` and `Fin n`, then for any `A : RatField m` and `B : RatField n`,
`iterRes (embedRat (e ∘ inl) A * embedRat (e ∘ inr) B) = iterRes A * iterRes B`. -/
theorem iterRes_mul_shuffle :
    ∀ {k m n : ℕ} (e : Fin m ⊕ Fin n ≃ Fin k)
      (_hml : StrictMono (fun i : Fin m => e (Sum.inl i)))
      (_hmr : StrictMono (fun j : Fin n => e (Sum.inr j)))
      (A : RatField m) (B : RatField n),
      iterRes (embedRat ⟨fun i => e (Sum.inl i), e.injective.comp Sum.inl_injective⟩ A *
               embedRat ⟨fun j => e (Sum.inr j), e.injective.comp Sum.inr_injective⟩ B) =
        iterRes A * iterRes B
  | 0, m, n, e, _, _, A, B => by
    have hm : m = 0 := by
      by_contra h; exact Fin.elim0 (e (Sum.inl ⟨0, Nat.pos_of_ne_zero h⟩))
    have hn : n = 0 := by
      by_contra h; exact Fin.elim0 (e (Sum.inr ⟨0, Nat.pos_of_ne_zero h⟩))
    subst hm hn
    simp only [iterRes, map_mul]
    have hA : ratFieldZeroEquiv
        (embedRat ⟨fun i => e (Sum.inl i), e.injective.comp Sum.inl_injective⟩ A) =
        ratFieldZeroEquiv A := by
      rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin 0) ℚ) A with ⟨p, q, _, rfl⟩
      simp only [map_div₀, embedRat_toRat, ratFieldZeroEquiv_toRat, MvPolynomial.constantCoeff_rename]
    have hB : ratFieldZeroEquiv
        (embedRat ⟨fun j => e (Sum.inr j), e.injective.comp Sum.inr_injective⟩ B) =
        ratFieldZeroEquiv B := by
      rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin 0) ℚ) B with ⟨p, q, _, rfl⟩
      simp only [map_div₀, embedRat_toRat, ratFieldZeroEquiv_toRat, MvPolynomial.constantCoeff_rename]
    rw [hA, hB]
  | k + 1, m, n, e, hml, hmr, A, B => by
    simp only [iterRes]
    cases h0 : e.symm 0 with
    | inl a =>
      have ha0 : a.val = 0 := by
        by_contra hne
        have hlt : (⟨0, by omega⟩ : Fin m) < a := by simp [Fin.lt_def]; omega
        have hlt_e : e (Sum.inl ⟨0, by omega⟩) < e (Sum.inl a) := hml hlt
        have he_a : e (Sum.inl a) = 0 := by rw [← h0, Equiv.apply_symm_apply]
        rw [he_a] at hlt_e
        exact absurd hlt_e (Fin.not_lt_zero _)
      cases m with
      | zero => exact Fin.elim0 a
      | succ m' =>
        have ha_eq : a = 0 := Fin.ext ha0
        have he0 : e (Sum.inl 0) = 0 := by rw [← ha_eq, ← h0, Equiv.apply_symm_apply]
        have hl_ne0 : ∀ i : Fin m', e (Sum.inl i.succ) ≠ 0 := fun i heq => by
          have := e.injective (heq.trans he0.symm); simp at this
        have hr_ne0 : ∀ j : Fin n, e (Sum.inr j) ≠ 0 := fun j heq => by
          have := e.injective (heq.trans he0.symm); simp at this
        let toFunL : Fin m' ⊕ Fin n → Fin k := fun s => match s with
          | Sum.inl i => (e (Sum.inl i.succ)).pred (hl_ne0 i)
          | Sum.inr j => (e (Sum.inr j)).pred (hr_ne0 j)
        have htoL_inj : Function.Injective toFunL := by
          intro s₁ s₂ h
          have hsucc : (toFunL s₁).succ = (toFunL s₂).succ := congrArg Fin.succ h
          cases s₁ with
          | inl i₁ =>
            cases s₂ with
            | inl i₂ =>
              simp only [toFunL, Fin.succ_pred] at hsucc
              exact congrArg Sum.inl (Fin.succ_injective m' (Sum.inl.inj (e.injective hsucc)))
            | inr j₂ =>
              simp only [toFunL, Fin.succ_pred] at hsucc
              exact absurd (e.injective hsucc) Sum.inl_ne_inr
          | inr j₁ =>
            cases s₂ with
            | inl i₂ =>
              simp only [toFunL, Fin.succ_pred] at hsucc
              exact absurd (e.injective hsucc) Sum.inr_ne_inl
            | inr j₂ =>
              simp only [toFunL, Fin.succ_pred] at hsucc
              exact congrArg Sum.inr (Sum.inr.inj (e.injective hsucc))
        have hcardL : Fintype.card (Fin m' ⊕ Fin n) = Fintype.card (Fin k) := by
          have htot := Fintype.card_congr e
          simp only [Fintype.card_sum, Fintype.card_fin] at htot ⊢
          omega
        let e' : Fin m' ⊕ Fin n ≃ Fin k :=
          Equiv.ofBijective toFunL ((Fintype.bijective_iff_injective_and_card toFunL).mpr ⟨htoL_inj, hcardL⟩)
        have hml' : StrictMono (fun i : Fin m' => e' (Sum.inl i)) := fun i₁ i₂ hlt => by
          have h1 := hml (Fin.succ_lt_succ_iff.mpr hlt)
          exact Fin.succ_lt_succ_iff.mp (by simpa [e', toFunL, Fin.succ_pred] using h1)
        have hmr' : StrictMono (fun j : Fin n => e' (Sum.inr j)) := fun j₁ j₂ hlt => by
          have h1 := hmr hlt
          exact Fin.succ_lt_succ_iff.mp (by simpa [e', toFunL, Fin.succ_pred] using h1)
        let ιL : Fin (m' + 1) ↪ Fin (k + 1) := ⟨fun i => e (Sum.inl i), e.injective.comp Sum.inl_injective⟩
        let ιL' : Fin m' ↪ Fin k := ⟨fun i => e' (Sum.inl i), e'.injective.comp Sum.inl_injective⟩
        let ιR' : Fin n ↪ Fin k := ⟨fun j => e' (Sum.inr j), e'.injective.comp Sum.inr_injective⟩
        have hB_fac : embedRat ⟨fun j => e (Sum.inr j), e.injective.comp Sum.inr_injective⟩ B =
            embedRat ⟨Fin.succ, Fin.succ_injective k⟩ (embedRat ιR' B) := by
          have hι : (⟨fun j => e (Sum.inr j), e.injective.comp Sum.inr_injective⟩ : Fin n ↪ Fin (k + 1)) =
              ιR'.trans ⟨Fin.succ, Fin.succ_injective k⟩ := by
            ext j; simp [ιR', e', toFunL]
          rw [hι, ← embedRat_comp]
        rw [hB_fac, mul_comm, mvResZero_embedRat_succ_mul]
        have hA_res : mvResZero k (embedRat ιL A) = embedRat ιL' (mvResZero m' A) :=
          mvResZero_embedRat_cons ιL ιL' he0 (fun j => by simp [ιL, ιL', e', toFunL]) A
        rw [hA_res, mul_comm]
        exact iterRes_mul_shuffle e' hml' hmr' (mvResZero m' A) B
    | inr b =>
      have hb0 : b.val = 0 := by
        by_contra hne
        have hlt : (⟨0, by omega⟩ : Fin n) < b := by simp [Fin.lt_def]; omega
        have hlt_e : e (Sum.inr ⟨0, by omega⟩) < e (Sum.inr b) := hmr hlt
        have he_b : e (Sum.inr b) = 0 := by rw [← h0, Equiv.apply_symm_apply]
        rw [he_b] at hlt_e
        exact absurd hlt_e (Fin.not_lt_zero _)
      cases n with
      | zero => exact Fin.elim0 b
      | succ n' =>
        have hb_eq : b = 0 := Fin.ext hb0
        have he0 : e (Sum.inr 0) = 0 := by rw [← hb_eq, ← h0, Equiv.apply_symm_apply]
        have hl_ne0 : ∀ i : Fin m, e (Sum.inl i) ≠ 0 := fun i heq => by
          have := e.injective (heq.trans he0.symm); simp at this
        have hr_ne0 : ∀ j : Fin n', e (Sum.inr j.succ) ≠ 0 := fun j heq => by
          have := e.injective (heq.trans he0.symm); simp at this
        let toFunR : Fin m ⊕ Fin n' → Fin k := fun s => match s with
          | Sum.inl i => (e (Sum.inl i)).pred (hl_ne0 i)
          | Sum.inr j => (e (Sum.inr j.succ)).pred (hr_ne0 j)
        have htoR_inj : Function.Injective toFunR := by
          intro s₁ s₂ h
          have hsucc : (toFunR s₁).succ = (toFunR s₂).succ := congrArg Fin.succ h
          cases s₁ with
          | inl i₁ =>
            cases s₂ with
            | inl i₂ =>
              simp only [toFunR, Fin.succ_pred] at hsucc
              exact congrArg Sum.inl (Sum.inl.inj (e.injective hsucc))
            | inr j₂ =>
              simp only [toFunR, Fin.succ_pred] at hsucc
              exact absurd (e.injective hsucc) Sum.inl_ne_inr
          | inr j₁ =>
            cases s₂ with
            | inl i₂ =>
              simp only [toFunR, Fin.succ_pred] at hsucc
              exact absurd (e.injective hsucc) Sum.inr_ne_inl
            | inr j₂ =>
              simp only [toFunR, Fin.succ_pred] at hsucc
              exact congrArg Sum.inr (Fin.succ_injective n' (Sum.inr.inj (e.injective hsucc)))
        have hcardR : Fintype.card (Fin m ⊕ Fin n') = Fintype.card (Fin k) := by
          have htot := Fintype.card_congr e
          simp only [Fintype.card_sum, Fintype.card_fin] at htot ⊢
          omega
        let e' : Fin m ⊕ Fin n' ≃ Fin k :=
          Equiv.ofBijective toFunR ((Fintype.bijective_iff_injective_and_card toFunR).mpr ⟨htoR_inj, hcardR⟩)
        have hml' : StrictMono (fun i : Fin m => e' (Sum.inl i)) := fun i₁ i₂ hlt => by
          have h1 := hml hlt
          exact Fin.succ_lt_succ_iff.mp (by simpa [e', toFunR, Fin.succ_pred] using h1)
        have hmr' : StrictMono (fun j : Fin n' => e' (Sum.inr j)) := fun j₁ j₂ hlt => by
          have h1 := hmr (Fin.succ_lt_succ_iff.mpr hlt)
          exact Fin.succ_lt_succ_iff.mp (by simpa [e', toFunR, Fin.succ_pred] using h1)
        let ιR : Fin (n' + 1) ↪ Fin (k + 1) := ⟨fun j => e (Sum.inr j), e.injective.comp Sum.inr_injective⟩
        let ιL' : Fin m ↪ Fin k := ⟨fun i => e' (Sum.inl i), e'.injective.comp Sum.inl_injective⟩
        let ιR' : Fin n' ↪ Fin k := ⟨fun j => e' (Sum.inr j), e'.injective.comp Sum.inr_injective⟩
        have hA_fac : embedRat ⟨fun i => e (Sum.inl i), e.injective.comp Sum.inl_injective⟩ A =
            embedRat ⟨Fin.succ, Fin.succ_injective k⟩ (embedRat ιL' A) := by
          have hι : (⟨fun i => e (Sum.inl i), e.injective.comp Sum.inl_injective⟩ : Fin m ↪ Fin (k + 1)) =
              ιL'.trans ⟨Fin.succ, Fin.succ_injective k⟩ := by
            ext i; simp [ιL', e', toFunR]
          rw [hι, ← embedRat_comp]
        rw [hA_fac, mvResZero_embedRat_succ_mul]
        have hB_res : mvResZero k (embedRat ιR B) = embedRat ιR' (mvResZero n' B) :=
          mvResZero_embedRat_cons ιR ιR' he0 (fun j => by simp [ιR, ιR', e', toFunR]) B
        rw [hB_res]
        exact iterRes_mul_shuffle e' hml' hmr' A (mvResZero n' B)

/-! ## Part 3: Purely Algebraic Proof of Lemma 3.1 (Two-Variable Residue Invariance) -/

/-- Two-variable monomial kernel `x_0^p x_1^q / (x_0^a (1 - x_0)^b x_1^c (1 - x_1)^d (1 - x_0 x_1))`
in `RatField 2`. -/
noncomputable def twoVarKernel (a b c d p q : ℕ) : RatField 2 :=
  (ratX 0 ^ p * ratX 1 ^ q) /
    (ratX 0 ^ a * (1 - ratX 0) ^ b * ratX 1 ^ c * (1 - ratX 1) ^ d * (1 - ratX 0 * ratX 1))

/-- Identification `RatField 1 →+* RatFunc ℚ` matching `iterRes` with `ratRes0`. -/
noncomputable def ratFieldOneToRatFunc : RatField 1 →+* RatFunc ℚ :=
  (ratFuncMapField ratFieldZeroEquiv.toRingHom).comp (toRatFuncZero 0)

lemma iterRes_one_eq_ratRes0 (f : RatField 1) :
    iterRes f = ratRes0 (ratFieldOneToRatFunc f) := by
  change ratFieldZeroEquiv (ratRes0 (toRatFuncZero 0 f)) =
    ratRes0 (ratFuncMapField ratFieldZeroEquiv.toRingHom (toRatFuncZero 0 f))
  exact (ratRes0_mapField ratFieldZeroEquiv.toRingHom (toRatFuncZero 0 f)).symm

/-- Inner-variable flip invariance for `twoVarKernel` (Lemma 3.1, Step A). -/
lemma twoVarKernel_flip0 {a b c d p q : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (_hd : 1 ≤ d)
    (hp : p + c + 1 ≤ a + b) (hq : q + a + 1 ≤ c + d) (ε1 : Bool) :
    iterRes (wbRatAction (1, ![true, ε1]) (twoVarKernel a b c d p q)) =
      iterRes (wbRatAction (1, ![false, ε1]) (twoVarKernel a b c d p q)) := by
  have hflip_rel : wbRatAction (1, ![true, ε1]) (twoVarKernel a b c d p q) =
      wbRatAction (wbFlip 0) (wbRatAction (1, ![false, ε1]) (twoVarKernel a b c d p q)) := by
    rw [← wbRatAction_mul]
    have hg : ((1 : Equiv.Perm (Fin 2)), ![true, ε1]) = wbMul (wbFlip 0) (1, ![false, ε1]) := by
      refine Prod.ext (by simp [wbMul, wbFlip]) (funext fun i => ?_)
      fin_cases i <;> simp [wbMul, wbFlip]
    rw [hg]
  rw [hflip_rel]
  let w : RatField 1 := flipExpr ε1 (ratX 0)
  have hx0_nz : (ratX (0 : Fin 1)) ≠ 0 := by
    intro h0
    have h1 : (X 0 : MvPolynomial (Fin 1) ℚ) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin 1) ℚ) (RatField 1)) (by rw [map_zero]; exact h0)
    have := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) h1; simp at this
  have h1x0_nz : (1 - ratX (0 : Fin 1)) ≠ 0 := by
    intro h0
    have h1 : (1 - X 0 : MvPolynomial (Fin 1) ℚ) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin 1) ℚ) (RatField 1))
        (by rw [map_sub, map_one, map_zero]; exact h0)
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h1; simp at this
  have hw_nz : w ≠ 0 := by
    cases ε1
    · exact hx0_nz
    · exact h1x0_nz
  have h1w_nz : 1 - w ≠ 0 := by
    cases ε1
    · exact h1x0_nz
    · simp only [w, flipExpr, ↓reduceIte, sub_sub_cancel]; exact hx0_nz
  let F0 : RatField 2 := wbRatAction (1, ![false, ε1]) (twoVarKernel a b c d p q)
  have hF0_rf : toRatFuncZero 1 F0 =
      RatFunc.C (w ^ q / (w ^ c * (1 - w) ^ d)) *
        (algebraMap (Polynomial (RatField 1)) (RatFunc (RatField 1)) (Polynomial.X ^ p) /
          (RatFunc.X ^ a * (1 - RatFunc.X) ^ b * (1 - RatFunc.C w * RatFunc.X))) := by
    dsimp only [F0, twoVarKernel]
    rw [map_div₀, map_mul, map_pow, map_pow, map_mul, map_mul, map_mul, map_mul,
      map_pow, map_pow, map_pow, map_pow, map_sub, map_sub, map_sub, map_one, map_mul]
    simp only [wbRatAction_ratX, Equiv.Perm.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : flipExpr false (ratX (0 : Fin 2)) = ratX 0 := rfl
    have h1_succ : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [h0, h1_succ]
    cases ε1
    · simp only [w, flipExpr, Bool.false_eq_true, ↓reduceIte, map_mul, map_pow, map_inv₀, map_sub,
        map_one, toRatFuncZero_ratX_zero, toRatFuncZero_ratX_succ, RatFunc.algebraMap_X,
        div_eq_mul_inv, mul_inv]
      ring
    · simp only [w, flipExpr, ↓reduceIte, sub_sub_cancel, map_mul, map_pow, map_inv₀, map_sub,
        map_one, toRatFuncZero_ratX_zero, toRatFuncZero_ratX_succ, RatFunc.algebraMap_X,
        div_eq_mul_inv, mul_inv]
      ring
  let Cval : RatField 1 := (w⁻¹) ^ p / ((w⁻¹) ^ a * (1 - w⁻¹) ^ b)
  have h1winv_nz : 1 - w⁻¹ ≠ 0 := by
    intro h0
    have h1 : w * (1 - w⁻¹) = 0 := by rw [h0, mul_zero]
    rw [mul_sub, mul_one, mul_inv_cancel₀ hw_nz] at h1
    exact h1w_nz (by linear_combination -h1)
  let Npoly : Polynomial (RatField 1) :=
    Polynomial.X ^ p - Polynomial.C Cval * Polynomial.X ^ a * (1 - Polynomial.X) ^ b
  have hN_root : Npoly.eval w⁻¹ = 0 := by
    simp only [Npoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Cval]
    have hden : (w⁻¹) ^ a * (1 - w⁻¹) ^ b ≠ 0 :=
      mul_ne_zero (pow_ne_zero a (inv_ne_zero hw_nz)) (pow_ne_zero b h1winv_nz)
    rw [mul_assoc, div_mul_cancel₀ _ hden, sub_self]
  have hdvd_1w : (1 - Polynomial.C w * Polynomial.X) ∣ Npoly := by
    rcases Polynomial.dvd_iff_isRoot.mpr hN_root with ⟨A', hA'⟩
    refine ⟨-Polynomial.C w⁻¹ * A', ?_⟩
    have h1 : (1 - Polynomial.C w * Polynomial.X) * (-Polynomial.C w⁻¹) =
        Polynomial.X - Polynomial.C w⁻¹ := by
      calc (1 - Polynomial.C w * Polynomial.X) * (-Polynomial.C w⁻¹)
          = Polynomial.C (w * w⁻¹) * Polynomial.X - Polynomial.C w⁻¹ := by simp [map_mul]; ring
        _ = Polynomial.X - Polynomial.C w⁻¹ := by rw [mul_inv_cancel₀ hw_nz, map_one, one_mul]
    calc Npoly = (Polynomial.X - Polynomial.C w⁻¹) * A' := hA'
      _ = (1 - Polynomial.C w * Polynomial.X) * (-Polynomial.C w⁻¹) * A' := by rw [h1]
      _ = (1 - Polynomial.C w * Polynomial.X) * (-Polynomial.C w⁻¹ * A') := by ring
  rcases hdvd_1w with ⟨Apoly, hApoly⟩
  have h1w_deg : (1 - Polynomial.C w * Polynomial.X : Polynomial (RatField 1)).natDegree = 1 := by
    apply le_antisymm
    · exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp)
        (le_trans Polynomial.natDegree_mul_le (by simp)))
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right one_ne_zero, zero_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, neg_ne_zero]
      exact hw_nz
  have h1w_nz_poly : (1 - Polynomial.C w * Polynomial.X : Polynomial (RatField 1)) ≠ 0 := by
    intro h0; have := congrArg Polynomial.natDegree h0
    rw [h1w_deg, Polynomial.natDegree_zero] at this; exact one_ne_zero this
  have hN_deg : Npoly.natDegree ≤ a + b := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [Polynomial.natDegree_X_pow]; omega
    · calc (Polynomial.C Cval * Polynomial.X ^ a * (1 - Polynomial.X) ^ b).natDegree
          ≤ (Polynomial.C Cval * Polynomial.X ^ a).natDegree +
              ((1 - Polynomial.X : Polynomial (RatField 1)) ^ b).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (0 + a) + b := Nat.add_le_add
            (le_trans Polynomial.natDegree_mul_le (by simp)) (one_sub_X_pow_natDegree_le b)
        _ = a + b := by omega
  have hA_deg : Apoly.natDegree ≤ a + b - 1 := by
    by_cases hA0 : Apoly = 0
    · simp [hA0]
    · have hmul := Polynomial.natDegree_mul h1w_nz_poly hA0
      rw [← hApoly, h1w_deg] at hmul
      omega
  have hA_top : Apoly.coeff (a + b - 1) = (-1 : RatField 1) ^ b * Cval * w⁻¹ := by
    have hcoeff_ab := congrArg (fun r => r.coeff (a + b)) hApoly
    have hN_top : Npoly.coeff (a + b) = -((-1 : RatField 1) ^ b * Cval) := by
      simp only [Npoly, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
      have hp_ne : a + b ≠ p := by omega
      rw [ite_eq_right hp_ne, zero_sub, mul_assoc, Polynomial.coeff_C_mul]
      have hXa : (Polynomial.X ^ a * (1 - Polynomial.X) ^ b : Polynomial (RatField 1)).coeff (a + b) =
          (-1 : RatField 1) ^ b := by
        rw [Polynomial.coeff_X_pow_mul', ite_eq_left (by omega : a ≤ a + b),
          show a + b - a = b by omega, one_sub_X_pow_coeff_top b]
      rw [hXa]; ring
    have hRHS_top : ((1 - Polynomial.C w * Polynomial.X) * Apoly).coeff (a + b) =
        -w * Apoly.coeff (a + b - 1) := by
      rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hA_ab : Apoly.coeff (a + b) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hXA : (Polynomial.X * Apoly).coeff (a + b) = Apoly.coeff (a + b - 1) := by
        have hab : a + b = (a + b - 1) + 1 := by omega
        conv_lhs => rw [hab]
        rw [Polynomial.coeff_X_mul]
      rw [hA_ab, hXA]; ring
    rw [hN_top, hRHS_top] at hcoeff_ab
    have hmul := congrArg (fun t => (-w⁻¹) * t) hcoeff_ab
    have hwinv : (-w⁻¹) * (-w) = 1 := by
      calc (-w⁻¹) * (-w) = w⁻¹ * w := by ring
        _ = 1 := inv_mul_cancel₀ hw_nz
    calc Apoly.coeff (a + b - 1)
        = (-w⁻¹) * (-w * Apoly.coeff (a + b - 1)) := by rw [← mul_assoc, hwinv, one_mul]
      _ = (-w⁻¹) * (-((-1 : RatField 1) ^ b * Cval)) := hmul.symm
      _ = (-1 : RatField 1) ^ b * Cval * w⁻¹ := by ring
  have h1wX_nz : (1 - RatFunc.C w * RatFunc.X : RatFunc (RatField 1)) ≠ 0 := by
    intro h0
    have h1 : algebraMap (Polynomial (RatField 1)) (RatFunc (RatField 1))
        (1 - Polynomial.C w * Polynomial.X) = 0 := by
      simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h0
    exact h1w_nz_poly ((IsFractionRing.injective _ _) (by rw [h1, map_zero]))
  have hinner_split :
      algebraMap (Polynomial (RatField 1)) (RatFunc (RatField 1)) (Polynomial.X ^ p) /
        (RatFunc.X ^ a * (1 - RatFunc.X) ^ b * (1 - RatFunc.C w * RatFunc.X)) =
      algebraMap (Polynomial (RatField 1)) (RatFunc (RatField 1)) Apoly /
        (RatFunc.X ^ a * (1 - RatFunc.X) ^ b) +
      RatFunc.C Cval / (1 - RatFunc.C w * RatFunc.X) := by
    have hmap := congrArg (algebraMap (Polynomial (RatField 1)) (RatFunc (RatField 1))) hApoly
    simp only [Npoly, map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X] at hmap
    have hXa_nz : (RatFunc.X : RatFunc (RatField 1)) ^ a ≠ 0 := pow_ne_zero a RatFunc.X_ne_zero
    have h1X_nz : (1 - RatFunc.X : RatFunc (RatField 1)) ^ b ≠ 0 := pow_ne_zero b ratFunc_one_sub_X_ne_zero
    have hXp : algebraMap (Polynomial (RatField 1)) (RatFunc (RatField 1)) (Polynomial.X ^ p) =
        (RatFunc.X : RatFunc (RatField 1)) ^ p := by
      rw [map_pow, RatFunc.algebraMap_X]
    have hXp' : (RatFunc.X : RatFunc (RatField 1)) ^ p =
        (1 - RatFunc.C w * RatFunc.X) * algebraMap (Polynomial (RatField 1)) (RatFunc (RatField 1)) Apoly +
        RatFunc.C Cval * RatFunc.X ^ a * (1 - RatFunc.X) ^ b := by
      linear_combination hmap
    rw [hXp, hXp']
    field_simp [hXa_nz, h1X_nz, h1wX_nz]
  have hreg1 : ratRes0 (RatFunc.C Cval / (1 - RatFunc.C w * RatFunc.X)) = 0 := by
    have heq : RatFunc.C Cval / (1 - RatFunc.C w * RatFunc.X) =
        algebraMap (Polynomial (RatField 1)) (RatFunc (RatField 1)) (Polynomial.C Cval) /
        algebraMap (Polynomial (RatField 1)) (RatFunc (RatField 1)) (1 - Polynomial.C w * Polynomial.X) := by
      simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [heq]
    exact ratRes0_of_regular _ _ (by simp)
  have hreg2 : ratRes0 (ratFlip (RatFunc.C Cval / (1 - RatFunc.C w * RatFunc.X))) = 0 := by
    rw [map_div₀, map_sub, map_one, map_mul, ratFlip_C, ratFlip_C, ratFlip_X]
    have heq : RatFunc.C Cval / (1 - RatFunc.C w * (1 - RatFunc.X)) =
        algebraMap (Polynomial (RatField 1)) (RatFunc (RatField 1)) (Polynomial.C Cval) /
        algebraMap (Polynomial (RatField 1)) (RatFunc (RatField 1))
          (Polynomial.C (1 - w) + Polynomial.C w * Polynomial.X) := by
      simp only [map_add, map_sub, map_one, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      congr 1; ring
    rw [heq]
    exact ratRes0_of_regular _ _ (by simp [h1w_nz])
  have hdiff_mv : mvResZero 1 F0 - mvResZero 1 (wbRatAction (wbFlip 0) F0) =
      (-1 : RatField 1) ^ b * (w ^ (a + b - c - 1 - p + q) / (1 - w) ^ (b + d)) := by
    unfold mvResZero
    rw [toRatFuncZero_wbFlip_zero, hF0_rf, map_mul, ratFlip_C, ratRes0_C_mul, ratRes0_C_mul,
      ← mul_sub, hinner_split, map_add, ratRes0_add, ratRes0_add, hreg1, hreg2, add_zero, add_zero,
      ratRes0_sub_ratFlip_defect ha hb Apoly hA_deg, hA_top]
    have hneg_sq : (-1 : RatField 1) ^ b * (-1 : RatField 1) ^ b = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hCw : Cval * w⁻¹ = (-1 : RatField 1) ^ b * (w ^ (a + b - 1 - p) / (1 - w) ^ b) := by
      dsimp only [Cval]
      have h1mw : 1 - w⁻¹ = -(1 - w) * w⁻¹ := by
        calc 1 - w⁻¹ = (w - 1) * w⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hw_nz, one_mul]
          _ = -(1 - w) * w⁻¹ := by ring
      rw [h1mw, mul_pow, neg_eq_neg_one_mul, mul_pow]
      have hexp : a + b - 1 - p + (p + 1) = a + b := by omega
      have hpow_w : w ^ (a + b - 1 - p) * (w⁻¹) ^ a * (w⁻¹) ^ b = (w⁻¹) ^ (p + 1) := by
        have h1 : w ^ (a + b - 1 - p) * (w⁻¹) ^ (a + b - 1 - p) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hw_nz, one_pow]
        have h2 : (w⁻¹) ^ a * (w⁻¹) ^ b = (w⁻¹) ^ (a + b - 1 - p) * (w⁻¹) ^ (p + 1) := by
          rw [← pow_add, ← pow_add, hexp]
        calc w ^ (a + b - 1 - p) * (w⁻¹) ^ a * (w⁻¹) ^ b
            = w ^ (a + b - 1 - p) * ((w⁻¹) ^ a * (w⁻¹) ^ b) := by ring
          _ = w ^ (a + b - 1 - p) * ((w⁻¹) ^ (a + b - 1 - p) * (w⁻¹) ^ (p + 1)) := by rw [h2]
          _ = (w ^ (a + b - 1 - p) * (w⁻¹) ^ (a + b - 1 - p)) * (w⁻¹) ^ (p + 1) := by ring
          _ = (w⁻¹) ^ (p + 1) := by rw [h1, one_mul]
      have hwinv_p1 : (w⁻¹) ^ p * w⁻¹ = (w⁻¹) ^ (p + 1) := by rw [pow_succ]
      have hden1 : (w⁻¹) ^ a * ((-1 : RatField 1) ^ b * (1 - w) ^ b * (w⁻¹) ^ b) ≠ 0 :=
        mul_ne_zero (pow_ne_zero a (inv_ne_zero hw_nz))
          (mul_ne_zero (mul_ne_zero (pow_ne_zero b (by norm_num)) (pow_ne_zero b h1w_nz))
            (pow_ne_zero b (inv_ne_zero hw_nz)))
      have hden2 : (1 - w) ^ b ≠ 0 := pow_ne_zero b h1w_nz
      rw [div_mul_eq_mul_div, hwinv_p1, mul_div_assoc', div_eq_div_iff hden1 hden2]
      calc (w⁻¹) ^ (p + 1) * (1 - w) ^ b
          = (w ^ (a + b - 1 - p) * (w⁻¹) ^ a * (w⁻¹) ^ b) * (1 - w) ^ b := by rw [hpow_w]
        _ = 1 * (w ^ (a + b - 1 - p) * (w⁻¹) ^ a * (w⁻¹) ^ b * (1 - w) ^ b) := by ring
        _ = ((-1 : RatField 1) ^ b * (-1 : RatField 1) ^ b) *
            (w ^ (a + b - 1 - p) * (w⁻¹) ^ a * (w⁻¹) ^ b * (1 - w) ^ b) := by rw [hneg_sq]
        _ = (-1 : RatField 1) ^ b * w ^ (a + b - 1 - p) *
            ((w⁻¹) ^ a * ((-1 : RatField 1) ^ b * (1 - w) ^ b * (w⁻¹) ^ b)) := by ring
    calc w ^ q / (w ^ c * (1 - w) ^ d) * ((-1 : RatField 1) ^ b * ((-1 : RatField 1) ^ b * Cval * w⁻¹))
        = w ^ q / (w ^ c * (1 - w) ^ d) * (((-1 : RatField 1) ^ b * (-1 : RatField 1) ^ b) * (Cval * w⁻¹)) := by ring
      _ = w ^ q / (w ^ c * (1 - w) ^ d) * (1 * ((-1 : RatField 1) ^ b * (w ^ (a + b - 1 - p) / (1 - w) ^ b))) := by
            rw [hneg_sq, hCw]
      _ = (-1 : RatField 1) ^ b * (w ^ (a + b - c - 1 - p + q) / (1 - w) ^ (b + d)) := by
            have hpow_num : a + b - 1 - p = (a + b - c - 1 - p) + c := by omega
            have hwc_nz : w ^ c ≠ 0 := pow_ne_zero c hw_nz
            have h1wd_nz : (1 - w) ^ d ≠ 0 := pow_ne_zero d h1w_nz
            have h1wb_nz : (1 - w) ^ b ≠ 0 := pow_ne_zero b h1w_nz
            rw [one_mul, pow_add, hpow_num, pow_add]
            field_simp [hwc_nz, h1wd_nz, h1wb_nz]
            ring
  suffices hzero : iterRes (mvResZero 1 F0 - mvResZero 1 (wbRatAction (wbFlip 0) F0)) = 0 by
    rw [iterRes_sub] at hzero
    exact (sub_eq_zero.mp hzero).symm
  rw [hdiff_mv]
  have hcast : (-1 : RatField 1) ^ b = (((-1 : ℚ) ^ b : ℚ) : RatField 1) := by simp
  rw [hcast, iterRes_ratCast_mul, iterRes_one_eq_ratRes0]
  suffices h0 : ratRes0 (ratFieldOneToRatFunc (w ^ (a + b - c - 1 - p + q) / (1 - w) ^ (b + d))) = 0 by
    rw [h0, mul_zero]
  have hratX0 : ratFieldOneToRatFunc (ratX (0 : Fin 1)) = RatFunc.X := by
    simp [ratFieldOneToRatFunc, toRatFuncZero_ratX_zero, ratFuncMapField_X]
  set N := a + b - c - 1 - p + q
  have hN_le : N ≤ b + d - 2 := by omega
  cases ε1
  · simp only [w, flipExpr, Bool.false_eq_true, ↓reduceIte, map_div₀, map_pow, map_sub, map_one, hratX0]
    have heq : (RatFunc.X : RatFunc ℚ) ^ N / (1 - RatFunc.X) ^ (b + d) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ N) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) ((1 - Polynomial.X) ^ (b + d)) := by
      simp [RatFunc.algebraMap_X]
    rw [heq]
    exact ratRes0_of_regular _ _ (by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, sub_zero, one_pow]
      exact one_ne_zero)
  · simp only [w, flipExpr, ↓reduceIte, sub_sub_cancel, map_div₀, map_pow, map_sub, map_one, hratX0]
    have heq : (1 - RatFunc.X : RatFunc ℚ) ^ N / RatFunc.X ^ (b + d) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) ((1 - Polynomial.X) ^ N) / RatFunc.X ^ (b + d) := by
      simp [RatFunc.algebraMap_X]
    rw [heq, ratRes0_div_X_pow _ (by omega : 1 ≤ b + d)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (one_sub_X_pow_natDegree_le N) (by omega))

/-- Commutation of the two residues of `twoVarKernel` when at least one variable is unreflected
(Lemma 3.1, Step B). -/
lemma twoVarKernel_swap_of_not_both {a b c d p q : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (ε0 ε1 : Bool) (hnot : ¬ (ε0 = true ∧ ε1 = true)) :
    iterRes (wbRatAction (Equiv.swap 0 1, ![ε0, ε1]) (twoVarKernel a b c d p q)) =
      iterRes (wbRatAction (1, ![ε0, ε1]) (twoVarKernel a b c d p q)) := by
  have hmul : (Equiv.swap 0 1, ![ε0, ε1]) =
      wbMul (wbPerm (Equiv.swap 0 1)) (1, ![ε0, ε1]) := by
    refine Prod.ext (by simp [wbMul, wbPerm]) (funext fun i => ?_)
    fin_cases i <;> simp [wbMul, wbPerm]
  rw [hmul, wbRatAction_mul]
  let u : MvPolynomial (Fin 2) ℚ := flipExpr ε0 (X 0)
  let v : MvPolynomial (Fin 2) ℚ := flipExpr ε1 (X 1)
  let P : MvPolynomial (Fin 2) ℚ := u ^ p * v ^ q
  let e : Fin 2 → ℕ := ![if ε0 then b else a, if ε1 then d else c]
  let Q : MvPolynomial (Fin 2) ℚ :=
    (1 - X 0) ^ (if ε0 then a else b) * (1 - X 1) ^ (if ε1 then c else d) * (1 - u * v)
  have he : ∀ i : Fin 2, 1 ≤ e i := by
    intro i; fin_cases i <;> cases ε0 <;> cases ε1 <;> simp [e] <;> omega
  have hQ_cc : MvPolynomial.constantCoeff Q ≠ 0 := by
    have huv0 : MvPolynomial.constantCoeff (u * v) = 0 := by
      cases ε0 <;> cases ε1
      · simp [u, v, flipExpr]
      · simp [u, v, flipExpr]
      · simp [u, v, flipExpr]
      · exact absurd ⟨rfl, rfl⟩ hnot
    simp only [Q, map_mul, map_pow, map_sub, map_one, constantCoeff_X, sub_zero, one_pow,
      one_mul, huv0]
    exact one_ne_zero
  have hform : wbRatAction (1, ![ε0, ε1]) (twoVarKernel a b c d p q) =
      toRat P / ((∏ i : Fin 2, ratX i ^ e i) * toRat Q) := by
    dsimp only [twoVarKernel, P, Q, e, u, v]
    rw [Fin.prod_univ_two]
    cases ε0 <;> cases ε1 <;>
      simp only [map_div₀, map_mul, map_pow, map_sub, map_one, wbRatAction_ratX, Equiv.Perm.one_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, flipExpr, Bool.false_eq_true,
        ↓reduceIte, sub_sub_cancel] <;> ring
  rw [hform]
  exact iterRes_wbPerm_of_regular P Q hQ_cc e he (Equiv.swap 0 1)

/-- Swapping the two coordinates of `twoVarKernel a b c d p q` yields `twoVarKernel c d a b q p`. -/
lemma wbRatAction_swap_twoVarKernel (a b c d p q : ℕ) (ε0 ε1 : Bool) :
    wbRatAction (Equiv.swap 0 1, ![ε0, ε1]) (twoVarKernel a b c d p q) =
      wbRatAction (1, ![ε1, ε0]) (twoVarKernel c d a b q p) := by
  dsimp only [twoVarKernel]
  simp only [map_div₀, map_mul, map_pow, map_sub, map_one, wbRatAction_ratX,
    Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Lemma 3.1 (Weighted Two-Variable Residue Invariance, `paper.tex` Section 3):**
For all positive integers `a, b, c, d`, monomial exponents `p + c + 1 ≤ a + b` and
`q + a + 1 ≤ c + d`, and every signed permutation `g ∈ W(B_2)` (all eight combinations of
reflection choices and residue order), the iterated origin residue of `twoVarKernel a b c d p q`
is unchanged under `wbRatAction g`. -/
theorem lemma_3_1_two_var_invariance {a b c d p q : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hp : p + c + 1 ≤ a + b) (hq : q + a + 1 ≤ c + d) (g : WB 2) :
    iterRes (wbRatAction g (twoVarKernel a b c d p q)) =
      iterRes (twoVarKernel a b c d p q) := by
  rcases g with ⟨π, ε⟩
  have hε_eq : ε = ![ε 0, ε 1] := by
    ext i; fin_cases i <;> rfl
  rw [hε_eq]
  have hbase : wbRatAction (1, ![false, false]) (twoVarKernel a b c d p q) =
      twoVarKernel a b c d p q := by
    have h1 : ((1 : Equiv.Perm (Fin 2)), ![false, false]) = wbOne 2 :=
      Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
    rw [h1, wbRatAction_one]
  have hI_tf : iterRes (wbRatAction (1, ![true, false]) (twoVarKernel a b c d p q)) =
      iterRes (wbRatAction (1, ![false, false]) (twoVarKernel a b c d p q)) :=
    twoVarKernel_flip0 ha hb hc hd hp hq false
  have hI_ff_J : iterRes (wbRatAction (Equiv.swap 0 1, ![false, false]) (twoVarKernel a b c d p q)) =
      iterRes (wbRatAction (1, ![false, false]) (twoVarKernel a b c d p q)) :=
    twoVarKernel_swap_of_not_both ha hb hc hd false false (by simp)
  have hJ_ft_ff : iterRes (wbRatAction (Equiv.swap 0 1, ![false, true]) (twoVarKernel a b c d p q)) =
      iterRes (wbRatAction (Equiv.swap 0 1, ![false, false]) (twoVarKernel a b c d p q)) := by
    rw [wbRatAction_swap_twoVarKernel, wbRatAction_swap_twoVarKernel]
    exact twoVarKernel_flip0 hc hd ha hb hq hp false
  have hI_ft_J : iterRes (wbRatAction (Equiv.swap 0 1, ![false, true]) (twoVarKernel a b c d p q)) =
      iterRes (wbRatAction (1, ![false, true]) (twoVarKernel a b c d p q)) :=
    twoVarKernel_swap_of_not_both ha hb hc hd false true (by simp)
  have hI_tt : iterRes (wbRatAction (1, ![true, true]) (twoVarKernel a b c d p q)) =
      iterRes (wbRatAction (1, ![false, true]) (twoVarKernel a b c d p q)) :=
    twoVarKernel_flip0 ha hb hc hd hp hq true
  have hJ_tf_I : iterRes (wbRatAction (Equiv.swap 0 1, ![true, false]) (twoVarKernel a b c d p q)) =
      iterRes (wbRatAction (1, ![true, false]) (twoVarKernel a b c d p q)) :=
    twoVarKernel_swap_of_not_both ha hb hc hd true false (by simp)
  have hJ_tt_tf : iterRes (wbRatAction (Equiv.swap 0 1, ![true, true]) (twoVarKernel a b c d p q)) =
      iterRes (wbRatAction (Equiv.swap 0 1, ![true, false]) (twoVarKernel a b c d p q)) := by
    rw [wbRatAction_swap_twoVarKernel, wbRatAction_swap_twoVarKernel]
    exact twoVarKernel_flip0 hc hd ha hb hq hp true
  have hπ_cases : π = 1 ∨ π = Equiv.swap 0 1 := by
    have h0 : π 0 = 0 ∨ π 0 = 1 := by
      have := (π 0).isLt
      by_cases hv : (π 0).val = 0
      · left; exact Fin.ext hv
      · right; exact Fin.ext (by omega)
    have h1 : π 1 = 0 ∨ π 1 = 1 := by
      have := (π 1).isLt
      by_cases hv : (π 1).val = 0
      · left; exact Fin.ext hv
      · right; exact Fin.ext (by omega)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exfalso; exact absurd (π.injective (h1.trans h0.symm)) (by decide)
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; ext i; fin_cases i <;> simp [h0, h1]
    · exfalso; exact absurd (π.injective (h1.trans h0.symm)) (by decide)
  conv_rhs => rw [← hbase]
  suffices hF : ∀ (F : Equiv.Perm (Fin 2) → Bool → Bool → ℚ),
      F 1 true false = F 1 false false →
      F (Equiv.swap 0 1) false false = F 1 false false →
      F (Equiv.swap 0 1) false true = F (Equiv.swap 0 1) false false →
      F (Equiv.swap 0 1) false true = F 1 false true →
      F 1 true true = F 1 false true →
      F (Equiv.swap 0 1) true false = F 1 true false →
      F (Equiv.swap 0 1) true true = F (Equiv.swap 0 1) true false →
      F π (ε 0) (ε 1) = F 1 false false by
    exact hF (fun σ b0 b1 => iterRes (wbRatAction (σ, ![b0, b1]) (twoVarKernel a b c d p q)))
      hI_tf hI_ff_J hJ_ft_ff hI_ft_J hI_tt hJ_tf_I hJ_tt_tf
  intro F h1 h2 h3 h4 h5 h6 h7
  generalize ε 0 = b0
  generalize ε 1 = b1
  rcases hπ_cases with rfl | rfl
  · cases b0 <;> cases b1
    · rfl
    · rw [← h4, h3, h2]
    · exact h1
    · rw [h5, ← h4, h3, h2]
  · cases b0 <;> cases b1
    · exact h2
    · rw [h3, h2]
    · rw [h6, h1]
    · rw [h7, h6, h1]

/-! ## Part 4: Arbitrary-Position One-Variable and Two-Variable Flip Corollaries -/

/-- Flipping coordinate `R` leaves `iterRes` invariant on a product `(X_R^p / (X_R^a (1 - X_R)^b)) * B`
where `B` does not depend on coordinate `R` and `p ≤ a + b - 2`. -/
theorem iterRes_wbFlip_oneVar_block {k : ℕ} (R : Fin (k + 1)) {a b p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : p ≤ a + b - 2) (B : RatField k) :
    iterRes (wbRatAction (wbFlip R)
      ((ratX R ^ p / (ratX R ^ a * (1 - ratX R) ^ b)) *
        embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ B)) =
    iterRes ((ratX R ^ p / (ratX R ^ a * (1 - ratX R) ^ b)) *
        embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ B) := by
  let e : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
    { toFun := fun s => match s with
        | Sum.inl _ => R
        | Sum.inr j => R.succAbove j
      invFun := fun r => if h : r = R then Sum.inl 0 else
        Sum.inr (if hlt : r.val < R.val then ⟨r.val, by have := R.isLt; omega⟩
          else ⟨r.val - 1, by
            have hr := r.isLt; have hne : r.val ≠ R.val := fun heq => h (Fin.ext heq); omega⟩)
      left_inv := fun s => by
        cases s with
        | inl i => fin_cases i; simp
        | inr j =>
          dsimp only
          have hne : R.succAbove j ≠ R := Fin.succAbove_ne R j
          rw [dite_eq_right hne]
          congr 1
          by_cases hlt : j.castSucc < R
          · have heq := Fin.succAbove_of_castSucc_lt R j hlt
            have hval : (R.succAbove j).val < R.val := by rw [heq]; exact hlt
            rw [dite_eq_left hval]; exact Fin.ext (by simp [heq])
          · have hle := not_lt.mp hlt
            have heq := Fin.succAbove_of_le_castSucc R j hle
            have hnot : ¬ (R.succAbove j).val < R.val := by
              rw [heq]; simp [Fin.le_def] at hle ⊢; omega
            rw [dite_eq_right hnot]; exact Fin.ext (by simp [heq])
      right_inv := fun r => by
        dsimp only
        by_cases h : r = R
        · subst h; simp
        · rw [dite_eq_right h]
          dsimp only
          by_cases hlt : r.val < R.val
          · rw [dite_eq_left hlt]
            rw [Fin.succAbove_of_castSucc_lt R ⟨r.val, _⟩ hlt]
            exact Fin.ext rfl
          · rw [dite_eq_right hlt]
            have hne : r.val ≠ R.val := fun heq => h (Fin.ext heq)
            rw [Fin.succAbove_of_le_castSucc R ⟨r.val - 1, _⟩ (by simp [Fin.le_def]; omega)]
            exact Fin.ext (by simp; omega) }
  have hml : StrictMono (fun i : Fin 1 => e (Sum.inl i)) := fun a b h => by
    fin_cases a; fin_cases b; exact absurd h (lt_irrefl _)
  have hmr : StrictMono (fun j : Fin k => e (Sum.inr j)) := R.strictMono_succAbove
  let A : RatField 1 := ratX 0 ^ p / (ratX 0 ^ a * (1 - ratX 0) ^ b)
  let A' : RatField 1 := wbRatAction (wbFlip 0) A
  have hL : wbRatAction (wbFlip R) ((ratX R ^ p / (ratX R ^ a * (1 - ratX R) ^ b)) *
        embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ B) =
      embedRat ⟨fun i => e (Sum.inl i), e.injective.comp Sum.inl_injective⟩ A' *
      embedRat ⟨fun j => e (Sum.inr j), e.injective.comp Sum.inr_injective⟩ B := by
    rw [map_mul]
    congr 1
    · simp only [A', A, map_div₀, map_mul, map_pow, map_sub, map_one, wbRatAction_ratX,
        embedRat_ratX, wbFlip, Equiv.Perm.one_apply, decide_true, flipExpr, ↓reduceIte]
      rfl
    · rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℚ) B with ⟨p0, q0, _, rfl⟩
      have hpoly : ∀ r : MvPolynomial (Fin k) ℚ,
          wbRatAction (wbFlip R) (embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ (toRat r)) =
            embedRat ⟨fun j => e (Sum.inr j), e.injective.comp Sum.inr_injective⟩ (toRat r) := by
        intro r
        rw [embedRat_toRat, embedRat_toRat, wbRatAction_toRat]
        congr 1
        have hc : (wbAction (R := ℚ) (wbFlip R)).comp (MvPolynomial.rename R.succAbove) =
            MvPolynomial.rename (fun j => e (Sum.inr j)) := by
          apply MvPolynomial.algHom_ext
          intro j
          simp [wbAction_X, wbFlip, Fin.succAbove_ne R j, flipExpr, e]
        exact AlgHom.congr_fun hc r
      rw [map_div₀, map_div₀, map_div₀, hpoly p0, hpoly q0]
  have hR : (ratX R ^ p / (ratX R ^ a * (1 - ratX R) ^ b)) *
        embedRat ⟨R.succAbove, Fin.succAbove_right_injective⟩ B =
      embedRat ⟨fun i => e (Sum.inl i), e.injective.comp Sum.inl_injective⟩ A *
      embedRat ⟨fun j => e (Sum.inr j), e.injective.comp Sum.inr_injective⟩ B := by
    congr 1
    simp only [A, map_div₀, map_mul, map_pow, map_sub, map_one, embedRat_ratX]
    rfl
  rw [hL, hR, iterRes_mul_shuffle e hml hmr A' B, iterRes_mul_shuffle e hml hmr A B]
  congr 1
  rw [iterRes_one_eq_ratRes0 A', iterRes_one_eq_ratRes0 A]
  have hratX0 : ratFieldOneToRatFunc (ratX (0 : Fin 1)) = RatFunc.X := by
    simp [ratFieldOneToRatFunc, toRatFuncZero_ratX_zero, ratFuncMapField_X]
  have hA1 : ratFieldOneToRatFunc A =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ p) /
        (RatFunc.X ^ a * (1 - RatFunc.X) ^ b) := by
    simp [A, map_div₀, map_mul, map_pow, map_sub, map_one, hratX0, RatFunc.algebraMap_X]
  have hA1' : ratFieldOneToRatFunc A' = ratFlip (ratFieldOneToRatFunc A) := by
    simp [A', A, map_div₀, map_mul, map_pow, map_sub, map_one, wbRatAction_ratX, wbFlip,
      flipExpr, hratX0, ratFlip_X]
  rw [hA1', hA1]
  exact ratRes0_ratFlip_eq ha hb (Polynomial.X ^ p) (by rw [Polynomial.natDegree_X_pow]; exact hp)

/-- Flipping coordinate `R` leaves `iterRes` invariant on a product of an arbitrarily reflected
two-variable kernel in distinct coordinates `(R, I)` with any rational function `B` of the
remaining `k` coordinates. -/
theorem iterRes_wbFlip_twoVar_block {k : ℕ} (R I : Fin (k + 2)) (hRI : R ≠ I)
    {a b c d p q : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hp : p + c + 1 ≤ a + b) (hq : q + a + 1 ≤ c + d)
    (εR εI : Bool) (ιRest : Fin k ↪ Fin (k + 2))
    (hι_mono : StrictMono ιRest)
    (hι_disj : ∀ j : Fin k, ιRest j ≠ R ∧ ιRest j ≠ I)
    (B : RatField k) :
    let u : RatField (k + 2) := flipExpr εR (ratX R)
    let v : RatField (k + 2) := flipExpr εI (ratX I)
    let F2 : RatField (k + 2) :=
      (u ^ p * v ^ q) / (u ^ a * (1 - u) ^ b * v ^ c * (1 - v) ^ d * (1 - u * v))
    iterRes (wbRatAction (wbFlip R) (F2 * embedRat ιRest B)) =
      iterRes (F2 * embedRat ιRest B) := by
  intro u v F2
  let lo : Fin (k + 2) := min R I
  let hi : Fin (k + 2) := max R I
  have hlo_lt_hi : lo < hi := by
    rcases lt_or_gt_of_ne hRI with hlt | hgt
    · simpa [lo, hi, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] using hlt
    · simpa [lo, hi, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] using hgt
  let f : Fin 2 ⊕ Fin k → Fin (k + 2) := fun s => match s with
    | Sum.inl 0 => lo
    | Sum.inl 1 => hi
    | Sum.inr j => ιRest j
  have hf_inj : Function.Injective f := by
    intro x y hxy
    cases x with
    | inl i1 =>
      cases y with
      | inl i2 =>
        fin_cases i1 <;> fin_cases i2
        · rfl
        · exfalso; exact ne_of_lt hlo_lt_hi hxy
        · exfalso; exact ne_of_gt hlo_lt_hi hxy
        · rfl
      | inr j2 =>
        exfalso
        fin_cases i1
        · rcases lt_or_gt_of_ne hRI with hlt | hgt
          · exact (hι_disj j2).1 (hxy.symm.trans (min_eq_left (le_of_lt hlt)))
          · exact (hι_disj j2).2 (hxy.symm.trans (min_eq_right (le_of_lt hgt)))
        · rcases lt_or_gt_of_ne hRI with hlt | hgt
          · exact (hι_disj j2).2 (hxy.symm.trans (max_eq_right (le_of_lt hlt)))
          · exact (hι_disj j2).1 (hxy.symm.trans (max_eq_left (le_of_lt hgt)))
    | inr j1 =>
      cases y with
      | inl i2 =>
        exfalso
        fin_cases i2
        · rcases lt_or_gt_of_ne hRI with hlt | hgt
          · exact (hι_disj j1).1 (hxy.trans (min_eq_left (le_of_lt hlt)))
          · exact (hι_disj j1).2 (hxy.trans (min_eq_right (le_of_lt hgt)))
        · rcases lt_or_gt_of_ne hRI with hlt | hgt
          · exact (hι_disj j1).2 (hxy.trans (max_eq_right (le_of_lt hlt)))
          · exact (hι_disj j1).1 (hxy.trans (max_eq_left (le_of_lt hgt)))
      | inr j2 => exact congrArg Sum.inr (ιRest.injective hxy)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by simp [Fintype.card_sum]; omega⟩
  let e : Fin 2 ⊕ Fin k ≃ Fin (k + 2) := Equiv.ofBijective f hf_bij
  have hml : StrictMono (fun i : Fin 2 => e (Sum.inl i)) := fun i₁ i₂ hlt => by
    fin_cases i₁ <;> fin_cases i₂ <;> simp at hlt ⊢
    exact hlo_lt_hi
  have hmr : StrictMono (fun j : Fin k => e (Sum.inr j)) := hι_mono
  let ι2 : Fin 2 ↪ Fin (k + 2) := ⟨fun i => e (Sum.inl i), e.injective.comp Sum.inl_injective⟩
  have hB_fix : wbRatAction (wbFlip R) (embedRat ιRest B) = embedRat ιRest B := by
    rcases IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℚ) B with ⟨p0, q0, _, rfl⟩
    have hpoly : ∀ r : MvPolynomial (Fin k) ℚ,
        wbRatAction (wbFlip R) (embedRat ιRest (toRat r)) = embedRat ιRest (toRat r) := by
      intro r
      rw [embedRat_toRat, wbRatAction_toRat]
      congr 1
      have hc : (wbAction (R := ℚ) (wbFlip R)).comp (MvPolynomial.rename ιRest) =
          MvPolynomial.rename ιRest := by
        apply MvPolynomial.algHom_ext
        intro j
        simp [wbAction_X, wbFlip, (hι_disj j).1, flipExpr]
      exact AlgHom.congr_fun hc r
    rw [map_div₀, map_div₀, hpoly p0, hpoly q0]
  have hιR_eq : (⟨fun j => e (Sum.inr j), e.injective.comp Sum.inr_injective⟩ : Fin k ↪ Fin (k + 2)) = ιRest := by
    ext j; rfl
  rcases lt_or_gt_of_ne hRI with hlt | hgt
  · have hι0 : ι2 0 = R := min_eq_left (le_of_lt hlt)
    have hι1 : ι2 1 = I := max_eq_right (le_of_lt hlt)
    let g1 : WB 2 := (1, ![εR, εI])
    let g2 : WB 2 := (1, ![!εR, εI])
    have hF2 : F2 = embedRat ι2 (wbRatAction g1 (twoVarKernel a b c d p q)) := by
      cases εR <;> cases εI <;>
        simp [F2, u, v, twoVarKernel, g1, flipExpr, wbRatAction_ratX, embedRat_ratX, hι0, hι1]
    have hF2' : wbRatAction (wbFlip R) F2 = embedRat ι2 (wbRatAction g2 (twoVarKernel a b c d p q)) := by
      cases εR <;> cases εI <;>
        simp [F2, u, v, twoVarKernel, g2, flipExpr, wbRatAction_ratX, embedRat_ratX, wbFlip,
          hι0, hι1, hRI.symm]
    rw [map_mul, hB_fix, hF2', hF2, ← hιR_eq,
      iterRes_mul_shuffle e hml hmr _ B, iterRes_mul_shuffle e hml hmr _ B,
      lemma_3_1_two_var_invariance ha hb hc hd hp hq g2,
      lemma_3_1_two_var_invariance ha hb hc hd hp hq g1]
  · have hι0 : ι2 0 = I := min_eq_right (le_of_lt hgt)
    have hι1 : ι2 1 = R := max_eq_left (le_of_lt hgt)
    let g1 : WB 2 := (Equiv.swap 0 1, ![εR, εI])
    let g2 : WB 2 := (Equiv.swap 0 1, ![!εR, εI])
    have hF2 : F2 = embedRat ι2 (wbRatAction g1 (twoVarKernel a b c d p q)) := by
      cases εR <;> cases εI <;>
        simp [F2, u, v, twoVarKernel, g1, flipExpr, wbRatAction_ratX, embedRat_ratX, hι0, hι1]
    have hF2' : wbRatAction (wbFlip R) F2 = embedRat ι2 (wbRatAction g2 (twoVarKernel a b c d p q)) := by
      cases εR <;> cases εI <;>
        simp [F2, u, v, twoVarKernel, g2, flipExpr, wbRatAction_ratX, embedRat_ratX, wbFlip,
          hι0, hι1, hRI.symm]
    rw [map_mul, hB_fix, hF2', hF2, ← hιR_eq,
      iterRes_mul_shuffle e hml hmr _ B, iterRes_mul_shuffle e hml hmr _ B,
      lemma_3_1_two_var_invariance ha hb hc hd hp hq g2,
      lemma_3_1_two_var_invariance ha hb hc hd hp hq g1]

end BehrendGogMagog
