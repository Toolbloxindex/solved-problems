module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Tactic

@[expose] public section

namespace ReaddyModuli

open Finset PowerSeries HahnSeries

section LaurentResidue

variable {R : Type*} [CommRing R]

/-- Residue of a formal Laurent series: coefficient of `X⁻¹`. -/
def laurentRes (L : LaurentSeries R) : R :=
  L.coeff (-1)

@[simp]
theorem laurentRes_zero : laurentRes (0 : LaurentSeries R) = 0 := by
  simp [laurentRes]

@[simp]
theorem laurentRes_add (L₁ L₂ : LaurentSeries R) :
    laurentRes (L₁ + L₂) = laurentRes L₁ + laurentRes L₂ := by
  simp [laurentRes]

@[simp]
theorem laurentRes_sub (L₁ L₂ : LaurentSeries R) :
    laurentRes (L₁ - L₂) = laurentRes L₁ - laurentRes L₂ := by
  simp [laurentRes]

@[simp]
theorem laurentRes_neg (L : LaurentSeries R) :
    laurentRes (-L) = -laurentRes L := by
  simp [laurentRes]

@[simp]
theorem laurentRes_smul (c : R) (L : LaurentSeries R) :
    laurentRes (c • L) = c * laurentRes L := by
  simp [laurentRes]

theorem laurentRes_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries R) :
    laurentRes (∑ i ∈ s, f i) = ∑ i ∈ s, laurentRes (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Every power series cast to a Laurent series has zero residue. -/
theorem laurentRes_coe_powerSeries (f : PowerSeries R) :
    laurentRes (f : LaurentSeries R) = 0 := by
  simp [laurentRes, PowerSeries.coeff_coe]

/-- Derivative of a Laurent series has coefficient `(n + 1) • coeff (n + 1)`. -/
theorem laurentDeriv_coeff (L : LaurentSeries R) (n : ℤ) :
    (LaurentSeries.derivative R L).coeff n = (n + 1) • L.coeff (n + 1) := by
  simp [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]

/-- Fundamental residue theorem: the residue of any formal derivative is zero. -/
theorem laurentRes_derivative (L : LaurentSeries R) :
    laurentRes (LaurentSeries.derivative R L) = 0 := by
  rw [laurentRes, laurentDeriv_coeff]
  simp

/-- Derivative of a cast power series matches the power-series derivative. -/
theorem laurentDeriv_coe_powerSeries (f : PowerSeries R) :
    LaurentSeries.derivative R (f : LaurentSeries R) =
      ((PowerSeries.derivative f : PowerSeries R) : LaurentSeries R) := by
  ext n
  rw [laurentDeriv_coeff]
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast]
    have h1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_derivative]
    simp [zsmul_eq_mul, mul_comm]
  | negSucc k =>
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    cases k with
    | zero =>
      simp
    | succ m =>
      have hneg : (Int.negSucc (m + 1) + 1 : ℤ) = Int.negSucc m := by omega
      rw [hneg]
      simp

/-- Product rule for `LaurentSeries.derivative`. -/
theorem laurentDeriv_mul (L₁ L₂ : LaurentSeries R) :
    LaurentSeries.derivative R (L₁ * L₂) =
      LaurentSeries.derivative R L₁ * L₂ + L₁ * LaurentSeries.derivative R L₂ := by
  ext n
  rw [laurentDeriv_coeff, HahnSeries.coeff_add, HahnSeries.coeff_mul, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul]
  simp_rw [laurentDeriv_coeff]
  have hL :
      (n + 1) • ∑ ij ∈ Finset.antidiagonal L₁.isPWO_support L₂.isPWO_support (n + 1),
        L₁.coeff ij.1 * L₂.coeff ij.2 =
      ∑ ij ∈ Finset.antidiagonal L₁.isPWO_support L₂.isPWO_support (n + 1),
        (ij.1 • L₁.coeff ij.1 * L₂.coeff ij.2 + L₁.coeff ij.1 * (ij.2 • L₂.coeff ij.2)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hsum : ij.1 + ij.2 = n + 1 := (Finset.mem_antidiagonal.mp hij).2.2
    rw [← hsum, add_smul, smul_mul_assoc, mul_smul_comm]
  rw [hL, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_bij_ne_zero (fun ij _ _ => (ij.1 - 1, ij.2)) ?_ ?_ ?_ ?_
    · intro ij hij hnz
      have hmem := Finset.mem_antidiagonal.mp hij
      rw [Finset.mem_antidiagonal]
      refine ⟨?_, hmem.2.1, by dsimp; omega⟩
      dsimp
      rw [HahnSeries.mem_support, ← LaurentSeries.derivative_apply, laurentDeriv_coeff, sub_add_cancel]
      intro h0
      exact hnz (by rw [h0, zero_mul])
    · intro ij₁ _ _ ij₂ _ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (by omega) h2
    · intro ab hab hnz
      have hmem := Finset.mem_antidiagonal.mp hab
      refine ⟨(ab.1 + 1, ab.2), ?_, ?_, by simp⟩
      · rw [Finset.mem_antidiagonal]
        refine ⟨?_, hmem.2.1, by dsimp; omega⟩
        dsimp
        rw [HahnSeries.mem_support]
        intro h0
        exact hnz (by rw [h0, smul_zero, zero_mul])
      · exact hnz
    · intro ij _ _
      simp
  · refine Finset.sum_bij_ne_zero (fun ij _ _ => (ij.1, ij.2 - 1)) ?_ ?_ ?_ ?_
    · intro ij hij hnz
      have hmem := Finset.mem_antidiagonal.mp hij
      rw [Finset.mem_antidiagonal]
      refine ⟨hmem.1, ?_, by dsimp; omega⟩
      dsimp
      rw [HahnSeries.mem_support, ← LaurentSeries.derivative_apply, laurentDeriv_coeff, sub_add_cancel]
      intro h0
      exact hnz (by rw [h0, mul_zero])
    · intro ij₁ _ _ ij₂ _ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext h1 (by omega)
    · intro ab hab hnz
      have hmem := Finset.mem_antidiagonal.mp hab
      refine ⟨(ab.1, ab.2 + 1), ?_, ?_, by simp⟩
      · rw [Finset.mem_antidiagonal]
        refine ⟨hmem.1, ?_, by dsimp; omega⟩
        dsimp
        rw [HahnSeries.mem_support]
        intro h0
        exact hnz (by rw [h0, smul_zero, mul_zero])
      · exact hnz
    · intro ij _ _
      simp

theorem laurentDeriv_one : LaurentSeries.derivative R (1 : LaurentSeries R) = 0 := by
  ext n
  rw [laurentDeriv_coeff]
  change (n + 1) • (HahnSeries.single (0 : ℤ) (1 : R)).coeff (n + 1) = 0
  rw [HahnSeries.coeff_single]
  split_ifs with h
  · rw [h]; simp
  · simp

theorem laurentDeriv_pow (L : LaurentSeries R) (k : ℕ) :
    LaurentSeries.derivative R (L ^ k) = (k : R) • (L ^ (k - 1) * LaurentSeries.derivative R L) := by
  induction k with
  | zero =>
    rw [pow_zero, laurentDeriv_one, Nat.cast_zero, zero_smul]
  | succ k ih =>
    rw [pow_succ, laurentDeriv_mul, ih]
    cases k with
    | zero =>
      simp
    | succ m =>
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      rw [Nat.add_sub_cancel, hsub, Nat.cast_succ, add_smul, one_smul, pow_succ]
      rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul]
      rw [Nat.cast_succ, Nat.cast_succ, map_add, map_add, map_one]
      ring

theorem laurentDeriv_X :
    LaurentSeries.derivative R (HahnSeries.single (1 : ℤ) (1 : R)) = 1 := by
  ext n
  rw [laurentDeriv_coeff]
  change (n + 1) • (HahnSeries.single (1 : ℤ) (1 : R)).coeff (n + 1) =
    (HahnSeries.single (0 : ℤ) (1 : R)).coeff n
  rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = 0
  · subst h; simp
  · have h1 : ¬ (n + 1 = (1 : ℤ)) := by omega
    simp [h, h1]

theorem single_neg_one_pow (t : ℕ) :
    (HahnSeries.single (-1 : ℤ) (1 : R)) ^ t = HahnSeries.single (-(t : ℤ)) (1 : R) := by
  induction t with
  | zero =>
    rfl
  | succ k ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one]
    have hidx : (-(k : ℤ)) + (-1 : ℤ) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx]

end LaurentResidue

section LagrangeInversion

/-- Truncation identity: `f = (∑_{n ≤ t} c_n X^n) + X^{t+1} * Q`. -/
private theorem powerSeries_split_trunc {R : Type*} [CommRing R] (f : PowerSeries R) (t : ℕ) :
    ∃ Q : PowerSeries R,
      f = (∑ n ∈ range (t + 1), PowerSeries.C (PowerSeries.coeff n f) * PowerSeries.X ^ n) +
        PowerSeries.X ^ (t + 1) * Q := by
  refine ⟨PowerSeries.mk fun m => PowerSeries.coeff (m + (t + 1)) f, ?_⟩
  ext k
  rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
  simp_rw [PowerSeries.coeff_C_mul_X_pow]
  by_cases hk : k < t + 1
  · have hnot : ¬ (t + 1 ≤ k) := by omega
    rw [ite_eq_right hnot, add_zero]
    rw [Finset.sum_eq_single k]
    · simp
    · intro n _ hne; simp [hne.symm]
    · intro hnotmem; exact absurd (Finset.mem_range.mpr hk) hnotmem
  · have hle : t + 1 ≤ k := by omega
    rw [ite_eq_left hle, PowerSeries.coeff_mk]
    have hsum : ∑ n ∈ range (t + 1), (if k = n then PowerSeries.coeff n f else 0) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_range] at hn
      have hne : k ≠ n := by omega
      simp [hne]
    rw [hsum, zero_add, Nat.sub_add_cancel hle]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem laurent_res_Ginv_pow_mul_deriv
    {Φ Φ_inv : PowerSeries R} (hΦ_mul : Φ * Φ_inv = 1) :
    let G : PowerSeries R := PowerSeries.X * Φ_inv
    let Gl : LaurentSeries R := (G : LaurentSeries R)
    let Ginv : LaurentSeries R := HahnSeries.single (-1 : ℤ) (1 : R) * (Φ : LaurentSeries R)
    let G' : LaurentSeries R := LaurentSeries.derivative R Gl
    Ginv * Gl = 1 ∧
    (∀ k : ℕ, 1 ≤ k →
      LaurentSeries.derivative R (Ginv ^ k) = -((k : R) • (Ginv ^ (k + 1) * G'))) ∧
    (∀ m : ℕ, 2 ≤ m → laurentRes (Ginv ^ m * G') = 0) ∧
    laurentRes (Ginv * G') = 1 := by
  intro G Gl Ginv G'
  have hGl_mul : Ginv * Gl = 1 := by
    dsimp only [Ginv, Gl, G]
    rw [PowerSeries.coe_mul, PowerSeries.coe_X]
    have h1 : HahnSeries.single (-1 : ℤ) (1 : R) * (Φ : LaurentSeries R) *
        (HahnSeries.single (1 : ℤ) (1 : R) * (Φ_inv : LaurentSeries R)) =
        (HahnSeries.single (-1 : ℤ) (1 : R) * HahnSeries.single (1 : ℤ) (1 : R)) *
        ((Φ : LaurentSeries R) * (Φ_inv : LaurentSeries R)) := by ring
    rw [h1, HahnSeries.single_mul_single, neg_add_cancel, mul_one, ← PowerSeries.coe_mul,
      hΦ_mul, PowerSeries.coe_one, mul_one]
    rfl
  have hGl_mul' : Gl * Ginv = 1 := by rw [mul_comm]; exact hGl_mul
  have hGinv_deriv : LaurentSeries.derivative R Ginv = -(Ginv ^ 2 * G') := by
    have h0 : LaurentSeries.derivative R (Ginv * Gl) = 0 := by
      rw [hGl_mul, laurentDeriv_one]
    rw [laurentDeriv_mul] at h0
    have h1 : LaurentSeries.derivative R Ginv * Gl = -(Ginv * G') :=
      eq_neg_of_add_eq_zero_left h0
    calc
      LaurentSeries.derivative R Ginv
        = LaurentSeries.derivative R Ginv * (Gl * Ginv) := by rw [hGl_mul', mul_one]
      _ = (LaurentSeries.derivative R Ginv * Gl) * Ginv := by rw [mul_assoc]
      _ = -(Ginv * G') * Ginv := by rw [h1]
      _ = -(Ginv ^ 2 * G') := by ring
  have hderiv_pow : ∀ k : ℕ, 1 ≤ k →
      LaurentSeries.derivative R (Ginv ^ k) = -((k : R) • (Ginv ^ (k + 1) * G')) := by
    intro k hk
    rw [laurentDeriv_pow, hGinv_deriv]
    have hk1 : k - 1 + 2 = k + 1 := by omega
    have halg : Ginv ^ (k - 1) * -(Ginv ^ 2 * G') = -(Ginv ^ (k + 1) * G') := by
      rw [← hk1, pow_add]
      ring
    rw [halg, smul_neg]
  have hres_ge2 : ∀ m : ℕ, 2 ≤ m → laurentRes (Ginv ^ m * G') = 0 := by
    intro m hm
    set k := m - 1
    have hk1 : 1 ≤ k := by omega
    have hkm : k + 1 = m := by omega
    have h0 := laurentRes_derivative (Ginv ^ k)
    rw [hderiv_pow k hk1, hkm, laurentRes_neg, laurentRes_smul, neg_eq_zero] at h0
    have hinv : algebraMap ℚ R (1 / (k : ℚ)) * (k : R) = 1 := by
      have hk0 : (k : ℚ) ≠ 0 := by positivity
      rw [show (k : R) = algebraMap ℚ R (k : ℚ) by simp, ← map_mul, one_div_mul_cancel hk0,
        map_one]
    calc
      laurentRes (Ginv ^ m * G')
        = 1 * laurentRes (Ginv ^ m * G') := (one_mul _).symm
      _ = (algebraMap ℚ R (1 / (k : ℚ)) * (k : R)) * laurentRes (Ginv ^ m * G') := by rw [hinv]
      _ = algebraMap ℚ R (1 / (k : ℚ)) * ((k : R) * laurentRes (Ginv ^ m * G')) := by rw [mul_assoc]
      _ = 0 := by rw [h0, mul_zero]
  have hres_one : laurentRes (Ginv * G') = 1 := by
    have hG'_ps : G' = ((Φ_inv + PowerSeries.X * PowerSeries.derivative Φ_inv : PowerSeries R) :
        LaurentSeries R) := by
      dsimp only [G', Gl, G]
      rw [laurentDeriv_coe_powerSeries]
      congr 1
      rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one]
      ring
    rw [hG'_ps]
    dsimp only [Ginv]
    have hsplit :
        HahnSeries.single (-1 : ℤ) (1 : R) * (Φ : LaurentSeries R) *
          ((Φ_inv + PowerSeries.X * PowerSeries.derivative Φ_inv : PowerSeries R) :
            LaurentSeries R) =
        HahnSeries.single (-1 : ℤ) (1 : R) +
          ((Φ * PowerSeries.derivative Φ_inv : PowerSeries R) : LaurentSeries R) := by
      rw [PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_X]
      have h1 : HahnSeries.single (-1 : ℤ) (1 : R) * (Φ : LaurentSeries R) *
          ((Φ_inv : LaurentSeries R) +
            HahnSeries.single (1 : ℤ) (1 : R) * ((PowerSeries.derivative Φ_inv : PowerSeries R) :
              LaurentSeries R)) =
          HahnSeries.single (-1 : ℤ) (1 : R) * ((Φ : LaurentSeries R) * (Φ_inv : LaurentSeries R)) +
          (HahnSeries.single (-1 : ℤ) (1 : R) * HahnSeries.single (1 : ℤ) (1 : R)) *
            ((Φ : LaurentSeries R) * ((PowerSeries.derivative Φ_inv : PowerSeries R) :
              LaurentSeries R)) := by ring
      rw [h1, ← PowerSeries.coe_mul, hΦ_mul, PowerSeries.coe_one, mul_one,
        HahnSeries.single_mul_single, neg_add_cancel, mul_one, ← PowerSeries.coe_mul]
      have hsingle0 : HahnSeries.single (0 : ℤ) (1 : R) = 1 := rfl
      rw [hsingle0, one_mul]
    rw [hsplit, laurentRes_add, laurentRes_coe_powerSeries, add_zero]
    simp [laurentRes]
  exact ⟨hGl_mul, hderiv_pow, hres_ge2, hres_one⟩

private theorem lagrange_coeff_formula
    {Φ Φ_inv Z : PowerSeries R} (hΦ_mul : Φ * Φ_inv = 1)
    (hZG : Z.subst (PowerSeries.X * Φ_inv) = PowerSeries.X)
    (hG_hs : PowerSeries.HasSubst (PowerSeries.X * Φ_inv))
    (t : ℕ) (ht : 1 ≤ t) :
    (t : R) * PowerSeries.coeff t Z = PowerSeries.coeff (t - 1) (Φ ^ t) := by
  let G : PowerSeries R := PowerSeries.X * Φ_inv
  let Gl : LaurentSeries R := (G : LaurentSeries R)
  let Ginv : LaurentSeries R := HahnSeries.single (-1 : ℤ) (1 : R) * (Φ : LaurentSeries R)
  let G' : LaurentSeries R := LaurentSeries.derivative R Gl
  obtain ⟨hGl_mul, hderiv_pow, hres_ge2, hres_one⟩ := laurent_res_Ginv_pow_mul_deriv hΦ_mul
  have hGl_mul' : Gl * Ginv = 1 := by rw [mul_comm]; exact hGl_mul
  obtain ⟨Q, hQ⟩ := powerSeries_split_trunc Z t
  have hX_split :
      PowerSeries.X =
        (∑ n ∈ range (t + 1), PowerSeries.C (PowerSeries.coeff n Z) * G ^ n) +
        G ^ (t + 1) * Q.subst G := by
    have h1 := congrArg (PowerSeries.substAlgHom hG_hs) hQ
    rw [map_add, map_sum, map_mul, map_pow, PowerSeries.substAlgHom_X] at h1
    have hsum_eq :
        ∑ n ∈ range (t + 1),
          PowerSeries.substAlgHom hG_hs (PowerSeries.C (PowerSeries.coeff n Z) * PowerSeries.X ^ n) =
        ∑ n ∈ range (t + 1), PowerSeries.C (PowerSeries.coeff n Z) * G ^ n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, map_pow, PowerSeries.substAlgHom_X]
      congr 1
      exact AlgHom.commutes (PowerSeries.substAlgHom hG_hs) (PowerSeries.coeff n Z)
    rw [hsum_eq, PowerSeries.coe_substAlgHom hG_hs, hZG] at h1
    exact h1
  have hcast :
      HahnSeries.single (1 : ℤ) (1 : R) =
        (∑ n ∈ range (t + 1), HahnSeries.C (PowerSeries.coeff n Z) * Gl ^ n) +
        Gl ^ (t + 1) * ((Q.subst G : PowerSeries R) : LaurentSeries R) := by
    have h1 := congrArg (HahnSeries.ofPowerSeries ℤ R) hX_split
    simpa [Gl, PowerSeries.coe_X, PowerSeries.coe_add, PowerSeries.coe_mul,
      PowerSeries.coe_pow, PowerSeries.coe_C, map_sum] using h1
  have hres_eq :
      laurentRes (HahnSeries.single (1 : ℤ) (1 : R) * (Ginv ^ (t + 1) * G')) =
        PowerSeries.coeff t Z := by
    rw [hcast, add_mul, Finset.sum_mul, laurentRes_add, laurentRes_sum]
    have htail :
        laurentRes (Gl ^ (t + 1) * ((Q.subst G : PowerSeries R) : LaurentSeries R) *
          (Ginv ^ (t + 1) * G')) = 0 := by
      have hcancel : Gl ^ (t + 1) * Ginv ^ (t + 1) = 1 := by
        rw [← mul_pow, hGl_mul', one_pow]
      have hrearr :
          Gl ^ (t + 1) * ((Q.subst G : PowerSeries R) : LaurentSeries R) *
            (Ginv ^ (t + 1) * G') =
          ((Q.subst G * PowerSeries.derivative G : PowerSeries R) : LaurentSeries R) := by
        dsimp only [G', Gl]
        rw [laurentDeriv_coe_powerSeries]
        calc
          (G : LaurentSeries R) ^ (t + 1) * ((Q.subst G : PowerSeries R) : LaurentSeries R) *
              (Ginv ^ (t + 1) * ((PowerSeries.derivative G : PowerSeries R) : LaurentSeries R))
            = ((G : LaurentSeries R) ^ (t + 1) * Ginv ^ (t + 1)) *
                (((Q.subst G : PowerSeries R) : LaurentSeries R) *
                  ((PowerSeries.derivative G : PowerSeries R) : LaurentSeries R)) := by ring
          _ = (((Q.subst G : PowerSeries R) : LaurentSeries R) *
                ((PowerSeries.derivative G : PowerSeries R) : LaurentSeries R)) := by
              rw [hcancel, one_mul]
          _ = ((Q.subst G * PowerSeries.derivative G : PowerSeries R) : LaurentSeries R) :=
              (PowerSeries.coe_mul (Q.subst G) (PowerSeries.derivative G)).symm
      rw [hrearr, laurentRes_coe_powerSeries]
    rw [htail, add_zero]
    rw [Finset.sum_eq_single t]
    · have hcancel : Gl ^ t * Ginv ^ (t + 1) = Ginv := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, hGl_mul', one_pow, one_mul]
      have hterm :
          HahnSeries.C (PowerSeries.coeff t Z) * Gl ^ t * (Ginv ^ (t + 1) * G') =
          PowerSeries.coeff t Z • (Ginv * G') := by
        rw [← HahnSeries.C_mul_eq_smul]
        calc
          HahnSeries.C (PowerSeries.coeff t Z) * Gl ^ t * (Ginv ^ (t + 1) * G')
            = HahnSeries.C (PowerSeries.coeff t Z) * ((Gl ^ t * Ginv ^ (t + 1)) * G') := by ring
          _ = HahnSeries.C (PowerSeries.coeff t Z) * (Ginv * G') := by rw [hcancel]
      rw [hterm, laurentRes_smul, hres_one, mul_one]
    · intro n hn hne
      rw [Finset.mem_range] at hn
      have hm : 2 ≤ t + 1 - n := by omega
      have hcancel : Gl ^ n * Ginv ^ (t + 1) = Ginv ^ (t + 1 - n) := by
        have hexp : t + 1 = n + (t + 1 - n) := by omega
        conv_lhs => rw [hexp, pow_add, ← mul_assoc, ← mul_pow, hGl_mul', one_pow, one_mul]
      have hterm :
          HahnSeries.C (PowerSeries.coeff n Z) * Gl ^ n * (Ginv ^ (t + 1) * G') =
          PowerSeries.coeff n Z • (Ginv ^ (t + 1 - n) * G') := by
        rw [← HahnSeries.C_mul_eq_smul]
        calc
          HahnSeries.C (PowerSeries.coeff n Z) * Gl ^ n * (Ginv ^ (t + 1) * G')
            = HahnSeries.C (PowerSeries.coeff n Z) * ((Gl ^ n * Ginv ^ (t + 1)) * G') := by ring
          _ = HahnSeries.C (PowerSeries.coeff n Z) * (Ginv ^ (t + 1 - n) * G') := by rw [hcancel]
      rw [hterm, laurentRes_smul, hres_ge2 (t + 1 - n) hm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) hnot
  have hibp :
      laurentRes (Ginv ^ t) =
        (t : R) * laurentRes (HahnSeries.single (1 : ℤ) (1 : R) * (Ginv ^ (t + 1) * G')) := by
    have h0 := laurentRes_derivative (HahnSeries.single (1 : ℤ) (1 : R) * Ginv ^ t)
    rw [laurentDeriv_mul, laurentDeriv_X, one_mul, hderiv_pow t ht, mul_neg] at h0
    have hsmul : HahnSeries.single (1 : ℤ) (1 : R) * ((t : R) • (Ginv ^ (t + 1) * G')) =
        (t : R) • (HahnSeries.single (1 : ℤ) (1 : R) * (Ginv ^ (t + 1) * G')) := by
      rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul]
      ring
    rw [hsmul, laurentRes_add, laurentRes_neg, laurentRes_smul] at h0
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
  have hres_Ginv_t : laurentRes (Ginv ^ t) = PowerSeries.coeff (t - 1) (Φ ^ t) := by
    dsimp only [Ginv]
    rw [mul_pow, ← PowerSeries.coe_pow, single_neg_one_pow, laurentRes]
    have hidx : (-1 : ℤ) = ((t - 1 : ℕ) : ℤ) + -(t : ℤ) := by omega
    conv_lhs => rw [hidx]
    rw [HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries]
  rw [← hres_eq, ← hibp, hres_Ginv_t]

omit [Algebra ℚ R] in
private theorem coeff_pow_congr_of_le {f g : PowerSeries R} {n : ℕ}
    (h : ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g) (d : ℕ) :
    PowerSeries.coeff n (f ^ d) = PowerSeries.coeff n (g ^ d) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ih (fun i hi => h i (le_trans hi hk')), h (n - k) (Nat.sub_le n k)]

omit [Algebra ℚ R] in
private theorem lagrange_unique_aux
    {Φ Z Z' : PowerSeries R}
    (hZ_const : PowerSeries.constantCoeff Z = 0)
    (hZ_eq : Z = PowerSeries.X * Φ.subst Z)
    (hZ'_const : PowerSeries.constantCoeff Z' = 0)
    (hZ'_eq : Z' = PowerSeries.X * Φ.subst Z') :
    Z' = Z := by
  have hZ_hs : PowerSeries.HasSubst Z := PowerSeries.HasSubst.of_constantCoeff_zero' hZ_const
  have hZ'_hs : PowerSeries.HasSubst Z' := PowerSeries.HasSubst.of_constantCoeff_zero' hZ'_const
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        hZ_const, hZ'_const]
    | succ m =>
      rw [hZ'_eq, hZ_eq, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      rw [PowerSeries.coeff_subst' hZ'_hs, PowerSeries.coeff_subst' hZ_hs]
      refine finsum_congr fun d => ?_
      congr 1
      exact coeff_pow_congr_of_le (fun k hk => ih k (Nat.lt_succ_of_le hk)) d

/-- Formal Lagrange-Burmann Inversion Theorem over any commutative `ℚ`-algebra `R`.
    Given `Φ ∈ R[[X]]` with `constantCoeff Φ = 1`, there exists a unique `Z ∈ R[[X]]`
    with `constantCoeff Z = 0` and `Z = X * Φ.subst Z`, and for every `t ≥ 1`,
    `(t : R) * coeff t Z = coeff (t - 1) (Φ ^ t)`. -/
theorem formal_lagrange_inversion (Φ : PowerSeries R) (hΦ : PowerSeries.constantCoeff Φ = 1) :
    ∃! Z : PowerSeries R,
      PowerSeries.constantCoeff Z = 0 ∧ Z = PowerSeries.X * Φ.subst Z ∧
      (∀ t : ℕ, 1 ≤ t →
        (t : R) * PowerSeries.coeff t Z = PowerSeries.coeff (t - 1) (Φ ^ t)) := by
  have hΦ_unit : IsUnit Φ :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hΦ]; exact isUnit_one)
  let Φu : (PowerSeries R)ˣ := hΦ_unit.unit
  let Φ_inv : PowerSeries R := (Φu⁻¹ : (PowerSeries R)ˣ).val
  have hΦ_mul : Φ * Φ_inv = 1 := Units.mul_inv Φu
  have hΦ_inv_mul : Φ_inv * Φ = 1 := by rw [mul_comm]; exact hΦ_mul
  have hΦ_inv_const : PowerSeries.constantCoeff Φ_inv = 1 := by
    have h1 := congrArg PowerSeries.constantCoeff hΦ_mul
    rw [map_mul, map_one, hΦ, one_mul] at h1
    exact h1
  let G : PowerSeries R := PowerSeries.X * Φ_inv
  have hG_const : PowerSeries.constantCoeff G = 0 := by simp [G]
  have hG_coeff1 : PowerSeries.coeff 1 G = 1 := by
    dsimp only [G]
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hΦ_inv_const]
  have hG1_unit : IsUnit (PowerSeries.coeff 1 G) := by rw [hG_coeff1]; exact isUnit_one
  let Z : PowerSeries R := G.substInvOfIsUnit hG1_unit
  have hZ_const : PowerSeries.constantCoeff Z = 0 :=
    PowerSeries.constantCoeff_substInvOfIsUnit G hG1_unit
  have hZ_hs : PowerSeries.HasSubst Z := PowerSeries.HasSubst.of_constantCoeff_zero' hZ_const
  have hG_hs : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero' hG_const
  have hGZ : G.subst Z = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_right G hG_const hG1_unit
  have hZG : Z.subst G = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_left G hG_const hG1_unit
  have hZ_eq : Z = PowerSeries.X * Φ.subst Z := by
    calc
      Z = PowerSeries.X.subst Z := (PowerSeries.subst_X hZ_hs).symm
      _ = (G * Φ).subst Z := by
        have hGF : G * Φ = PowerSeries.X := by dsimp only [G]; rw [mul_assoc, hΦ_inv_mul, mul_one]
        rw [hGF]
      _ = G.subst Z * Φ.subst Z := PowerSeries.subst_mul hZ_hs G Φ
      _ = PowerSeries.X * Φ.subst Z := by rw [hGZ]
  refine ⟨Z, ⟨hZ_const, hZ_eq, fun t ht => lagrange_coeff_formula hΦ_mul hZG hG_hs t ht⟩, ?_⟩
  rintro Z' ⟨hZ'_const, hZ'_eq, _⟩
  exact lagrange_unique_aux hZ_const hZ_eq hZ'_const hZ'_eq

end LagrangeInversion

end ReaddyModuli
