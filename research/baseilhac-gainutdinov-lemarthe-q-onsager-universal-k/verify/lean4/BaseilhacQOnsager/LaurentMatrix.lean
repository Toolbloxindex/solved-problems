import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Ring.Center
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.HahnSeries.Addition
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.Tactic

/-!
# Formal Laurent Series and 2x2 Matrix Algebra over Noncommutative Algebras

This module builds the algebraic foundation for the spin-1/2 evaluation of the
universal K-matrix for the alternating central extension of the q-Onsager algebra:

1. Standing parameter structure `QOnsagerParams K` over a field `K` (non-root-of-unity
   deformation parameter `q`, chosen square root `qhalf`, nonzero boundary parameters
   `kp, km`, and all derived nonvanishing scalars `q - q⁻¹`, `q + q⁻¹`, `1 + q^n`,
   `ρ`, `ρ_T`, `α`, and `F_0`).
2. Formal Laurent series `LaurentNC R := HahnSeries ℤ R` in `u⁻¹` over an arbitrary
   noncommutative associative ring `R`, with spectral scaling automorphism `scaleArg`
   (`u ↦ c u`), power-series and even-series predicates, central-series characterization,
   and explicit recursive two-sided inversion for power series and Laurent series with
   invertible leading coefficient over any noncommutative ring.
3. The ring isomorphism `matrixLaurentEquiv : Matrix ι ι (LaurentNC R) ≃+* LaurentNC (Matrix ι ι R)`
   and lift of matrix operations.
4. Explicit 2x2 evaluated Chevalley coaction matrices `D0` and `D1` in both spectral
   orientations (`w = u` and `w = u⁻¹`), the constant matrix `K0Const`, and formal
   power-series invertibility of the fundamental current K-operator `K0(u)`.
-/

open Finset Matrix HahnSeries

noncomputable section

namespace BaseilhacQOnsager

/-! ## 1. Standing Parameter Conventions -/

/-- Standing deformation and boundary parameters over a field `K`.
The deformation parameter `q` is nonzero and not a root of unity, `qhalf` is a chosen
square root of `q`, and `kp, km` are nonzero boundary parameters. -/
structure QOnsagerParams (K : Type*) [Field K] where
  q : K
  qhalf : K
  kp : K
  km : K
  two_ne_zero : (2 : K) ≠ 0
  q_ne_zero : q ≠ 0
  qhalf_sq : qhalf ^ 2 = q
  q_not_root_of_unity : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1
  kp_ne_zero : kp ≠ 0
  km_ne_zero : km ≠ 0

namespace QOnsagerParams

variable {K : Type*} [Field K] (p : QOnsagerParams K)

lemma qhalf_ne_zero : p.qhalf ≠ 0 := by
  intro h
  have : p.q = 0 := by rw [← p.qhalf_sq, h]; norm_num
  exact p.q_ne_zero this

lemma q_sq_ne_one : p.q ^ 2 ≠ 1 := by
  simpa using p.q_not_root_of_unity 2 (by norm_num)

lemma q_four_ne_one : p.q ^ 4 ≠ 1 := by
  simpa using p.q_not_root_of_unity 4 (by norm_num)

lemma q_sub_inv_ne_zero : p.q - p.q⁻¹ ≠ 0 := by
  intro h
  have h1 : p.q = p.q⁻¹ := sub_eq_zero.mp h
  have h2 : p.q ^ 2 = 1 := by
    calc p.q ^ 2 = p.q * p.q := sq p.q
      _ = p.q * p.q⁻¹ := by nth_rw 2 [h1]
      _ = 1 := mul_inv_cancel₀ p.q_ne_zero
  exact p.q_sq_ne_one h2

lemma q_add_inv_ne_zero : p.q + p.q⁻¹ ≠ 0 := by
  intro h
  have h1 : p.q = -p.q⁻¹ := eq_neg_of_add_eq_zero_left h
  have h2 : p.q ^ 2 = -1 := by
    calc p.q ^ 2 = p.q * p.q := sq p.q
      _ = p.q * (-p.q⁻¹) := by nth_rw 2 [h1]
      _ = -(p.q * p.q⁻¹) := mul_neg _ _
      _ = -1 := by rw [mul_inv_cancel₀ p.q_ne_zero]
  have h4 : p.q ^ 4 = 1 := by
    calc p.q ^ 4 = (p.q ^ 2) ^ 2 := by ring
      _ = (-1 : K) ^ 2 := by rw [h2]
      _ = 1 := by ring
  exact p.q_four_ne_one h4

lemma q_sq_sub_inv_sq_ne_zero : p.q ^ 2 - (p.q⁻¹) ^ 2 ≠ 0 := by
  have hfac : p.q ^ 2 - (p.q⁻¹) ^ 2 = (p.q - p.q⁻¹) * (p.q + p.q⁻¹) := by ring
  rw [hfac]
  exact mul_ne_zero p.q_sub_inv_ne_zero p.q_add_inv_ne_zero

lemma one_add_zpow_ne_zero (n : ℤ) : 1 + p.q ^ n ≠ 0 := by
  by_cases hn : n = 0
  · subst hn
    simpa [one_add_one_eq_two] using p.two_ne_zero
  · intro h
    have hqn : p.q ^ n = -1 := eq_neg_of_add_eq_zero_right h
    have h2n : (2 : ℤ) * n ≠ 0 := mul_ne_zero (by norm_num) hn
    have hpow : p.q ^ ((2 : ℤ) * n) = 1 := by
      rw [mul_comm, zpow_mul, hqn]
      norm_num
    exact p.q_not_root_of_unity (2 * n) h2n hpow

/-- Boundary parameter `ρ = k_+ k_- (q + q⁻¹)^2`. -/
def rho : K := p.kp * p.km * (p.q + p.q⁻¹) ^ 2

lemma rho_ne_zero : p.rho ≠ 0 := by
  unfold rho
  exact mul_ne_zero (mul_ne_zero p.kp_ne_zero p.km_ne_zero) (pow_ne_zero 2 p.q_add_inv_ne_zero)

/-- Terwilliger normalized boundary parameter `ρ_T = -(q^2 - q^{-2})^2`. -/
def rhoT : K := -(p.q ^ 2 - (p.q⁻¹) ^ 2) ^ 2

lemma rhoT_ne_zero : p.rhoT ≠ 0 := by
  unfold rhoT
  exact neg_ne_zero.mpr (pow_ne_zero 2 p.q_sq_sub_inv_sq_ne_zero)

/-- Constant-matrix prefactor `α = (q + q⁻¹) / (q - q⁻¹)`. -/
def alpha : K := (p.q + p.q⁻¹) / (p.q - p.q⁻¹)

lemma alpha_ne_zero : p.alpha ≠ 0 :=
  div_ne_zero p.q_add_inv_ne_zero p.q_sub_inv_ne_zero

/-- Leading constant term `F_0 = -ρ q^{1/2} / (q - q⁻¹)^2` of `F(u) = μ_{1/2}(q u^2) Γ(u)`. -/
def F0 : K := -(p.rho * p.qhalf) / (p.q - p.q⁻¹) ^ 2

lemma F0_ne_zero : p.F0 ≠ 0 := by
  unfold F0
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero p.rho_ne_zero p.qhalf_ne_zero))
    (pow_ne_zero 2 p.q_sub_inv_ne_zero)

/-- Trigonometric weight `c(x) = x - x⁻¹`. -/
def cVal (x : K) : K := x - x⁻¹

lemma cVal_q_ne_zero : cVal p.q ≠ 0 := p.q_sub_inv_ne_zero

end QOnsagerParams

/-! ## 2. Formal Laurent Series over Noncommutative Rings -/

/-- Formal Laurent series `R((u⁻¹))` with coefficients in an arbitrary (possibly
noncommutative) ring `R`, indexed by `ℤ` so that `coeff n` is the coefficient of `u^{-n}`. -/
abbrev LaurentNC (R : Type*) [Zero R] := HahnSeries ℤ R

/-- The formal indeterminate `u⁻¹` of valuation `+1`. -/
def uInv {R : Type*} [Zero R] [One R] : LaurentNC R :=
  HahnSeries.single (1 : ℤ) (1 : R)

/-- The formal indeterminate `u` of valuation `-1`. -/
def uVar {R : Type*} [Zero R] [One R] : LaurentNC R :=
  HahnSeries.single (-1 : ℤ) (1 : R)

lemma uVar_mul_uInv {R : Type*} [Semiring R] : (uVar : LaurentNC R) * uInv = 1 := by
  simp [uVar, uInv, HahnSeries.single_mul_single]

lemma uInv_mul_uVar {R : Type*} [Semiring R] : (uInv : LaurentNC R) * uVar = 1 := by
  simp [uVar, uInv, HahnSeries.single_mul_single]

/-- Power series predicate: zero for all negative `u⁻¹`-exponents (i.e. lies in `R[[u⁻¹]]`). -/
def IsPowerSeries {R : Type*} [Zero R] (f : LaurentNC R) : Prop :=
  ∀ n : ℤ, n < 0 → f.coeff n = 0

/-- Even Laurent series predicate: zero at every odd `u⁻¹`-exponent (i.e. lies in `R((u⁻²))`). -/
def IsEvenSeries {R : Type*} [Zero R] (f : LaurentNC R) : Prop :=
  ∀ n : ℤ, Odd n → f.coeff n = 0

/-- Even power series predicate: lies in `R[[u⁻²]]`. -/
def IsEvenPowerSeries {R : Type*} [Zero R] (f : LaurentNC R) : Prop :=
  IsPowerSeries f ∧ IsEvenSeries f

/-- Central Laurent series predicate: every coefficient belongs to the center `Z(B)`. -/
def IsCentralSeries {B : Type*} [Ring B] (f : LaurentNC B) : Prop :=
  ∀ n : ℤ, f.coeff n ∈ Subring.center B

/-- Construct a formal power series in `LaurentNC R` from a sequence `ℕ → R`. -/
def ofNatSeq {R : Type*} [Zero R] (c : ℕ → R) : LaurentNC R :=
  HahnSeries.ofSuppBddBelow (fun n : ℤ => if 0 ≤ n then c n.toNat else 0) <| by
    refine ⟨0, fun n hn => ?_⟩
    by_contra hlt
    push Not at hlt
    have hnot : ¬ (0 ≤ n) := not_le.mpr hlt
    simp [Function.mem_support, hnot] at hn

@[simp]
lemma coeff_ofNatSeq_ofNat {R : Type*} [Zero R] (c : ℕ → R) (n : ℕ) :
    (ofNatSeq c).coeff (n : ℤ) = c n := by
  change (if 0 ≤ (n : ℤ) then c (n : ℤ).toNat else 0) = c n
  simp

lemma coeff_ofNatSeq_neg {R : Type*} [Zero R] (c : ℕ → R) {n : ℤ} (hn : n < 0) :
    (ofNatSeq c).coeff n = 0 := by
  change (if 0 ≤ n then c n.toNat else 0) = 0
  have hnot : ¬ (0 ≤ n) := not_le.mpr hn
  simp [hnot]

lemma isPowerSeries_ofNatSeq {R : Type*} [Zero R] (c : ℕ → R) :
    IsPowerSeries (ofNatSeq c) :=
  fun _ hn => coeff_ofNatSeq_neg c hn

lemma ofNatSeq_eq_self {R : Type*} [Zero R] {f : LaurentNC R} (hf : IsPowerSeries f) :
    ofNatSeq (fun n : ℕ => f.coeff n) = f := by
  ext n
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    simp
  · rw [coeff_ofNatSeq_neg _ (not_le.mp hn), hf n (not_le.mp hn)]

lemma isPowerSeries_zero {R : Type*} [Zero R] : IsPowerSeries (0 : LaurentNC R) :=
  fun _ _ => rfl

lemma isPowerSeries_one {R : Type*} [Zero R] [One R] : IsPowerSeries (1 : LaurentNC R) := by
  intro n hn
  have hne : n ≠ 0 := ne_of_lt hn
  simp [HahnSeries.coeff_one, hne]

lemma isPowerSeries_C {R : Type*} [Ring R] (r : R) : IsPowerSeries (HahnSeries.C r : LaurentNC R) := by
  intro n hn
  have hne : n ≠ 0 := ne_of_lt hn
  simp [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hne]

lemma isPowerSeries_add {R : Type*} [AddCommMonoid R] {f g : LaurentNC R}
    (hf : IsPowerSeries f) (hg : IsPowerSeries g) : IsPowerSeries (f + g) := by
  intro n hn
  simp [hf n hn, hg n hn]

lemma isPowerSeries_neg {R : Type*} [AddCommGroup R] {f : LaurentNC R}
    (hf : IsPowerSeries f) : IsPowerSeries (-f) := by
  intro n hn
  simp [hf n hn]

lemma isPowerSeries_sub {R : Type*} [AddCommGroup R] {f g : LaurentNC R}
    (hf : IsPowerSeries f) (hg : IsPowerSeries g) : IsPowerSeries (f - g) := by
  intro n hn
  simp [hf n hn, hg n hn]

lemma isPowerSeries_smul {K R : Type*} [Semiring K] [AddCommMonoid R] [Module K R]
    (c : K) {f : LaurentNC R} (hf : IsPowerSeries f) : IsPowerSeries (c • f) := by
  intro n hn
  simp [hf n hn]

lemma isPowerSeries_mul {R : Type*} [Semiring R] {f g : LaurentNC R}
    (hf : IsPowerSeries f) (hg : IsPowerSeries g) : IsPowerSeries (f * g) := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  have hi : 0 ≤ i := by
    by_contra hlt
    exact hij.1 (hf i (not_le.mp hlt))
  have hj : 0 ≤ j := by
    by_contra hlt
    exact hij.2.1 (hg j (not_le.mp hlt))
  omega

/-- Exact finite convolution formula for the product of two formal power series over a
noncommutative semiring. -/
lemma coeff_mul_of_isPowerSeries {R : Type*} [Semiring R] {f g : LaurentNC R}
    (hf : IsPowerSeries f) (hg : IsPowerSeries g) (n : ℕ) :
    (f * g).coeff (n : ℤ) =
      ∑ k ∈ Finset.range (n + 1), f.coeff (k : ℤ) * g.coeff ((n - k : ℕ) : ℤ) := by
  rw [HahnSeries.coeff_mul]
  let S : Finset (ℤ × ℤ) := (Finset.range (n + 1)).image (fun k : ℕ => ((k : ℤ), ((n - k : ℕ) : ℤ)))
  have hsub : Finset.antidiagonal f.isPWO_support g.isPWO_support (n : ℤ) ⊆ S := by
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij
    have hi : 0 ≤ i := by
      by_contra hlt
      exact hij.1 (hf i (not_le.mp hlt))
    have hj : 0 ≤ j := by
      by_contra hlt
      exact hij.2.1 (hg j (not_le.mp hlt))
    lift i to ℕ using hi
    lift j to ℕ using hj
    have hsum : i + j = n := by omega
    rw [Finset.mem_image]
    refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    exact Prod.ext rfl (by omega)
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    intro a _ b _ hab
    have := congrArg Prod.fst hab
    exact Int.ofNat.inj this
  · rintro ⟨i, j⟩ hS hnot
    rw [Finset.mem_image] at hS
    rcases hS with ⟨k, hk, hpair⟩
    have hki : i = (k : ℤ) := (congrArg Prod.fst hpair).symm
    have hkj : j = ((n - k : ℕ) : ℤ) := (congrArg Prod.snd hpair).symm
    have hsum : i + j = (n : ℤ) := by
      rw [hki, hkj]
      have := Finset.mem_range.mp hk
      omega
    rw [Finset.mem_antidiagonal] at hnot
    by_cases hfi : f.coeff i = 0
    · simp [hfi]
    · by_cases hgj : g.coeff j = 0
      · simp [hgj]
      · exact False.elim (hnot ⟨hfi, hgj, hsum⟩)

lemma coeff_mul_zero_of_isPowerSeries {R : Type*} [Semiring R] {f g : LaurentNC R}
    (hf : IsPowerSeries f) (hg : IsPowerSeries g) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  simpa using coeff_mul_of_isPowerSeries hf hg 0

lemma isEvenSeries_zero {R : Type*} [Zero R] : IsEvenSeries (0 : LaurentNC R) :=
  fun _ _ => rfl

lemma isEvenSeries_one {R : Type*} [Zero R] [One R] : IsEvenSeries (1 : LaurentNC R) := by
  intro n hn
  have hne : n ≠ 0 := by
    rintro rfl
    rcases hn with ⟨k, hk⟩
    omega
  simp [HahnSeries.coeff_one, hne]

lemma isEvenSeries_add {R : Type*} [AddCommMonoid R] {f g : LaurentNC R}
    (hf : IsEvenSeries f) (hg : IsEvenSeries g) : IsEvenSeries (f + g) := by
  intro n hn
  simp [hf n hn, hg n hn]

lemma isEvenSeries_neg {R : Type*} [AddCommGroup R] {f : LaurentNC R}
    (hf : IsEvenSeries f) : IsEvenSeries (-f) := by
  intro n hn
  simp [hf n hn]

lemma isEvenSeries_mul {R : Type*} [Semiring R] {f g : LaurentNC R}
    (hf : IsEvenSeries f) (hg : IsEvenSeries g) : IsEvenSeries (f * g) := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  rcases Int.even_or_odd i with ⟨ki, rfl⟩ | hi_odd
  · rcases Int.even_or_odd j with ⟨kj, rfl⟩ | hj_odd
    · rcases hn with ⟨kn, hkn⟩
      have := hij.2.2
      omega
    · simp [hg j hj_odd]
  · simp [hf i hi_odd]

lemma isEvenPowerSeries_one {R : Type*} [Zero R] [One R] :
    IsEvenPowerSeries (1 : LaurentNC R) :=
  ⟨isPowerSeries_one, isEvenSeries_one⟩

lemma isEvenPowerSeries_mul {R : Type*} [Semiring R] {f g : LaurentNC R}
    (hf : IsEvenPowerSeries f) (hg : IsEvenPowerSeries g) : IsEvenPowerSeries (f * g) :=
  ⟨isPowerSeries_mul hf.1 hg.1, isEvenSeries_mul hf.2 hg.2⟩

lemma isEvenPowerSeries_neg {R : Type*} [AddCommGroup R] {f : LaurentNC R}
    (hf : IsEvenPowerSeries f) : IsEvenPowerSeries (-f) :=
  ⟨isPowerSeries_neg hf.1, isEvenSeries_neg hf.2⟩

lemma mem_center_iff_isCentralSeries {B : Type*} [Ring B] {f : LaurentNC B} :
    f ∈ Subring.center (LaurentNC B) ↔ IsCentralSeries f := by
  constructor
  · intro hf n
    rw [Subring.mem_center_iff]
    intro b
    have hcomm := (Subring.mem_center_iff.mp hf) (HahnSeries.C b)
    have hcoeff := congrArg (fun s : LaurentNC B => s.coeff n) hcomm
    simpa [HahnSeries.C_apply, HahnSeries.coeff_single_mul_add, HahnSeries.coeff_mul_single_add]
      using hcoeff
  · intro hf
    rw [Subring.mem_center_iff]
    intro g
    ext n
    simp only [HahnSeries.coeff_mul]
    let swap : ℤ × ℤ → ℤ × ℤ := fun p => (p.2, p.1)
    refine Finset.sum_bij (fun p _ => swap p) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hij
      rw [Finset.mem_antidiagonal] at hij ⊢
      exact ⟨hij.2.1, hij.1, by simp only [swap]; omega⟩
    · rintro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext h2 h1
    · rintro ⟨i, j⟩ hij
      rw [Finset.mem_antidiagonal] at hij
      refine ⟨(j, i), ?_, rfl⟩
      rw [Finset.mem_antidiagonal]
      exact ⟨hij.2.1, hij.1, by omega⟩
    · rintro ⟨i, j⟩ _
      exact (Subring.mem_center_iff.mp (hf j) (g.coeff i))

/-- Embedding `LaurentNC (Subring.center B) →+* LaurentNC B` via coefficient inclusion. -/
def centerLaurentHom {B : Type*} [Ring B] :
    LaurentNC (Subring.center B) →+* LaurentNC B where
  toFun f := f.map (Subring.center B).subtype.toZeroHom
  map_zero' := by ext; simp
  map_one' := by ext n; simp [HahnSeries.coeff_one]; split_ifs <;> rfl
  map_add' x y := by ext n; simp
  map_mul' x y := HahnSeries.map_mul (Subring.center B).subtype.toNonUnitalRingHom

lemma centerLaurentHom_coeff {B : Type*} [Ring B] (f : LaurentNC (Subring.center B)) (n : ℤ) :
    (centerLaurentHom f).coeff n = (f.coeff n : B) := rfl

lemma centerLaurentHom_injective {B : Type*} [Ring B] :
    Function.Injective (centerLaurentHom (B := B)) := by
  intro x y hxy
  ext n
  have := congrArg (fun s : LaurentNC B => s.coeff n) hxy
  exact this

lemma centerLaurentHom_isCentral {B : Type*} [Ring B] (f : LaurentNC (Subring.center B)) :
    IsCentralSeries (centerLaurentHom f) :=
  fun n => (f.coeff n).2

/-- Lift a central series in `LaurentNC B` to `LaurentNC (Subring.center B)`. -/
def liftToCenter {B : Type*} [Ring B] (f : LaurentNC B) (hf : IsCentralSeries f) :
    LaurentNC (Subring.center B) where
  coeff n := ⟨f.coeff n, hf n⟩
  isPWO_support' := by
    refine f.isPWO_support.mono ?_
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn ⊢
    intro h0
    apply hn
    exact Subtype.ext h0

@[simp]
lemma centerLaurentHom_liftToCenter {B : Type*} [Ring B] (f : LaurentNC B)
    (hf : IsCentralSeries f) :
    centerLaurentHom (liftToCenter f hf) = f := by
  ext n
  rfl

@[simp]
lemma liftToCenter_coeff {B : Type*} [Ring B] (f : LaurentNC B) (hf : IsCentralSeries f)
    (n : ℤ) :
    ((liftToCenter f hf).coeff n : B) = f.coeff n := rfl

/-! ## 3. Spectral Scaling Automorphism `u ↦ c u` -/

/-- Spectral rescaling automorphism `f(u) ↦ f(c u)` on `LaurentNC R`, multiplying
the `u^{-n}`-coefficient by `c^{-n}`. -/
def scaleArg {K R : Type*} [Field K] [Ring R] [Algebra K R] (c : K) (hc : c ≠ 0) :
    LaurentNC R →ₐ[K] LaurentNC R where
  toFun f :=
    { coeff n := (c ^ (-n : ℤ)) • f.coeff n
      isPWO_support' := f.isPWO_support.mono fun n hn => by
        simp only [Function.mem_support, ne_eq] at hn ⊢
        intro h0
        exact hn (by simp [h0]) }
  map_one' := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp
    · simp [HahnSeries.coeff_one, hn]
  map_mul' f g := by
    ext n
    simp only [HahnSeries.coeff_mul]
    rw [Finset.smul_sum]
    have hcz : ∀ k : ℤ, c ^ (-k : ℤ) ≠ 0 := fun k => zpow_ne_zero _ hc
    refine Finset.sum_congr ?_ ?_
    · ext ⟨i, j⟩
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq]
      have hi : (c ^ (-i : ℤ) • f.coeff i = 0) ↔ f.coeff i = 0 := by
        constructor
        · intro h
          have h1 := congrArg ((c ^ (-i : ℤ))⁻¹ • ·) h
          rw [smul_smul, inv_mul_cancel₀ (hcz i), one_smul, smul_zero] at h1
          exact h1
        · intro h; simp [h]
      have hj : (c ^ (-j : ℤ) • g.coeff j = 0) ↔ g.coeff j = 0 := by
        constructor
        · intro h
          have h1 := congrArg ((c ^ (-j : ℤ))⁻¹ • ·) h
          rw [smul_smul, inv_mul_cancel₀ (hcz j), one_smul, smul_zero] at h1
          exact h1
        · intro h; simp [h]
      change (¬ f.coeff i = 0 ∧ ¬ g.coeff j = 0 ∧ i + j = n) ↔
        (¬ c ^ (-i : ℤ) • f.coeff i = 0 ∧ ¬ c ^ (-j : ℤ) • g.coeff j = 0 ∧ i + j = n)
      rw [hi, hj]
    · rintro ⟨i, j⟩ hij
      rw [Finset.mem_antidiagonal] at hij
      have hneg : (-n : ℤ) = (-i) + (-j) := by omega
      rw [hneg, zpow_add₀ hc, mul_smul, smul_mul_assoc, mul_smul_comm]
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp [smul_add]
  commutes' r := by
    ext n
    by_cases hn : n = 0
    · subst hn
      simp [HahnSeries.algebraMap_apply, HahnSeries.C_apply]
    · simp [HahnSeries.algebraMap_apply, HahnSeries.C_apply,
        HahnSeries.coeff_single_of_ne hn]

@[simp]
lemma scaleArg_coeff {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (c : K) (hc : c ≠ 0) (f : LaurentNC R) (n : ℤ) :
    (scaleArg c hc f).coeff n = (c ^ (-n : ℤ)) • f.coeff n := rfl

lemma scaleArg_comp {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (c₁ c₂ : K) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (f : LaurentNC R) :
    scaleArg c₁ hc₁ (scaleArg c₂ hc₂ f) = scaleArg (c₁ * c₂) (mul_ne_zero hc₁ hc₂) f := by
  ext n
  rw [scaleArg_coeff, scaleArg_coeff, scaleArg_coeff, smul_smul, ← mul_zpow]

lemma scaleArg_comm {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (c₁ c₂ : K) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (f : LaurentNC R) :
    scaleArg c₁ hc₁ (scaleArg c₂ hc₂ f) = scaleArg c₂ hc₂ (scaleArg c₁ hc₁ f) := by
  rw [scaleArg_comp, scaleArg_comp]
  ext n
  simp only [scaleArg_coeff]
  congr 1
  rw [mul_comm]

lemma isPowerSeries_scaleArg {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (c : K) (hc : c ≠ 0) {f : LaurentNC R} (hf : IsPowerSeries f) :
    IsPowerSeries (scaleArg c hc f) := by
  intro n hn
  simp [hf n hn]

lemma isEvenSeries_scaleArg {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (c : K) (hc : c ≠ 0) {f : LaurentNC R} (hf : IsEvenSeries f) :
    IsEvenSeries (scaleArg c hc f) := by
  intro n hn
  simp [hf n hn]

lemma scaleArg_order {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (c : K) (hc : c ≠ 0) (f : LaurentNC R) :
    (scaleArg c hc f).order = f.order := by
  have hsupp : (scaleArg c hc f).support = f.support := by
    ext n
    simp only [HahnSeries.mem_support, scaleArg_coeff, ne_eq]
    constructor
    · intro h hf0; exact h (by simp [hf0])
    · intro hf0 h
      have hcz : c ^ (-n : ℤ) ≠ 0 := zpow_ne_zero _ hc
      have h1 := congrArg ((c ^ (-n : ℤ))⁻¹ • ·) h
      rw [smul_smul, inv_mul_cancel₀ hcz, one_smul, smul_zero] at h1
      exact hf0 h1
  by_cases hf : f = 0
  · subst hf; simp
  · have hsf : scaleArg c hc f ≠ 0 := by
      rw [← HahnSeries.support_nonempty_iff, hsupp, HahnSeries.support_nonempty_iff]
      exact hf
    rw [HahnSeries.order_of_ne hf, HahnSeries.order_of_ne hsf]
    congr 1

lemma scaleArg_neg_one_eq_self_iff {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (h2 : (2 : K) ≠ 0) (f : LaurentNC R) :
    scaleArg (-1 : K) (by norm_num) f = f ↔ IsEvenSeries f := by
  constructor
  · intro h n hn
    have hcoeff := congrArg (fun s : LaurentNC R => s.coeff n) h
    simp only [scaleArg_coeff] at hcoeff
    have hodd : Odd (-n) := hn.neg
    have hpow : (-1 : K) ^ (-n : ℤ) = -1 := hodd.neg_one_zpow
    rw [hpow, neg_one_smul] at hcoeff
    have htwo : (2 : K) • f.coeff n = 0 := by
      have : f.coeff n + f.coeff n = 0 := by
        calc f.coeff n + f.coeff n = -(f.coeff n) + f.coeff n := by nth_rw 1 [← hcoeff]
          _ = 0 := neg_add_cancel _
      rwa [two_smul]
    have := congrArg ((2 : K)⁻¹ • ·) htwo
    simpa [smul_smul, inv_mul_cancel₀ h2] using this
  · intro hev
    ext n
    simp only [scaleArg_coeff]
    rcases Int.even_or_odd n with hne | hno
    · have hpow : (-1 : K) ^ (-n : ℤ) = 1 := hne.neg.neg_one_zpow
      rw [hpow, one_smul]
    · rw [hev n hno, smul_zero]

/-! ## 4. Noncommutative Formal Power-Series and Laurent-Series Inversion -/

/-- Recursive right-inverse coefficient sequence for a noncommutative formal power series
`A` whose constant term has two-sided inverse `a0Inv`. -/
def invRightSeq {R : Type*} [Ring R] (A : LaurentNC R) (a0Inv : R) : ℕ → R
  | 0 => a0Inv
  | n + 1 =>
    -a0Inv * ∑ k ∈ (Finset.range (n + 1)).attach,
      A.coeff ((n + 1 - k.1 : ℕ) : ℤ) * invRightSeq A a0Inv k.1
termination_by n => n
decreasing_by
  exact Finset.mem_range.mp k.2

lemma invRightSeq_zero {R : Type*} [Ring R] (A : LaurentNC R) (a0Inv : R) :
    invRightSeq A a0Inv 0 = a0Inv := by
  rw [invRightSeq]

lemma invRightSeq_succ {R : Type*} [Ring R] (A : LaurentNC R) (a0Inv : R) (n : ℕ) :
    invRightSeq A a0Inv (n + 1) =
      -a0Inv * ∑ k ∈ Finset.range (n + 1),
        A.coeff ((n + 1 - k : ℕ) : ℤ) * invRightSeq A a0Inv k := by
  rw [invRightSeq]
  congr 1
  exact Finset.sum_attach (Finset.range (n + 1))
    (fun k => A.coeff ((n + 1 - k : ℕ) : ℤ) * invRightSeq A a0Inv k)

/-- Recursive left-inverse coefficient sequence for a noncommutative formal power series
`A` whose constant term has two-sided inverse `a0Inv`. -/
def invLeftSeq {R : Type*} [Ring R] (A : LaurentNC R) (a0Inv : R) : ℕ → R
  | 0 => a0Inv
  | n + 1 =>
    -(∑ k ∈ (Finset.range (n + 1)).attach,
      invLeftSeq A a0Inv k.1 * A.coeff ((n + 1 - k.1 : ℕ) : ℤ)) * a0Inv
termination_by n => n
decreasing_by
  exact Finset.mem_range.mp k.2

lemma invLeftSeq_zero {R : Type*} [Ring R] (A : LaurentNC R) (a0Inv : R) :
    invLeftSeq A a0Inv 0 = a0Inv := by
  rw [invLeftSeq]

lemma invLeftSeq_succ {R : Type*} [Ring R] (A : LaurentNC R) (a0Inv : R) (n : ℕ) :
    invLeftSeq A a0Inv (n + 1) =
      -(∑ k ∈ Finset.range (n + 1),
        invLeftSeq A a0Inv k * A.coeff ((n + 1 - k : ℕ) : ℤ)) * a0Inv := by
  rw [invLeftSeq]
  congr 1
  congr 1
  exact Finset.sum_attach (Finset.range (n + 1))
    (fun k => invLeftSeq A a0Inv k * A.coeff ((n + 1 - k : ℕ) : ℤ))

lemma mul_ofNatSeq_invRightSeq {R : Type*} [Ring R] {A : LaurentNC R}
    (hA : IsPowerSeries A) {a0Inv : R} (hmul : A.coeff 0 * a0Inv = 1) :
    A * ofNatSeq (invRightSeq A a0Inv) = 1 := by
  ext m
  by_cases hm : m < 0
  · rw [isPowerSeries_mul hA (isPowerSeries_ofNatSeq _) m hm, isPowerSeries_one m hm]
  · lift m to ℕ using (not_lt.mp hm)
    rw [coeff_mul_of_isPowerSeries hA (isPowerSeries_ofNatSeq _) m]
    cases m with
    | zero =>
      simp only [Nat.cast_zero, HahnSeries.coeff_one, ↓reduceIte]
      rw [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.cast_zero]
      have h0 : (ofNatSeq (invRightSeq A a0Inv)).coeff (0 : ℕ) = invRightSeq A a0Inv 0 :=
        coeff_ofNatSeq_ofNat _ 0
      rw [Nat.cast_zero] at h0
      rw [h0, invRightSeq_zero, hmul]
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.cast_zero, coeff_ofNatSeq_ofNat]
      have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [HahnSeries.coeff_one, if_neg hne]
      have hflip :
          ∑ k ∈ Finset.range (n + 1),
            A.coeff ((k + 1 : ℕ) : ℤ) * invRightSeq A a0Inv (n + 1 - (k + 1)) =
          ∑ j ∈ Finset.range (n + 1),
            A.coeff ((n + 1 - j : ℕ) : ℤ) * invRightSeq A a0Inv j := by
        rw [← Finset.sum_range_reflect (fun j => A.coeff ((n + 1 - j : ℕ) : ℤ) *
          invRightSeq A a0Inv j) (n + 1)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k < n + 1 := Finset.mem_range.mp hk
        have h1 : n + 1 - (n + 1 - 1 - k) = k + 1 := by omega
        have h2 : n + 1 - (k + 1) = n + 1 - 1 - k := by omega
        rw [h1, h2]
      rw [hflip, invRightSeq_succ]
      rw [neg_mul, mul_neg, ← mul_assoc, hmul, one_mul]
      abel

lemma ofNatSeq_invLeftSeq_mul {R : Type*} [Ring R] {A : LaurentNC R}
    (hA : IsPowerSeries A) {a0Inv : R} (hmul : a0Inv * A.coeff 0 = 1) :
    ofNatSeq (invLeftSeq A a0Inv) * A = 1 := by
  ext m
  by_cases hm : m < 0
  · rw [isPowerSeries_mul (isPowerSeries_ofNatSeq _) hA m hm, isPowerSeries_one m hm]
  · lift m to ℕ using (not_lt.mp hm)
    rw [coeff_mul_of_isPowerSeries (isPowerSeries_ofNatSeq _) hA m]
    cases m with
    | zero =>
      simp only [Nat.cast_zero, HahnSeries.coeff_one, ↓reduceIte]
      rw [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.cast_zero]
      have h0 : (ofNatSeq (invLeftSeq A a0Inv)).coeff (0 : ℕ) = invLeftSeq A a0Inv 0 :=
        coeff_ofNatSeq_ofNat _ 0
      rw [Nat.cast_zero] at h0
      rw [h0, invLeftSeq_zero, hmul]
    | succ n =>
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, coeff_ofNatSeq_ofNat]
      have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [HahnSeries.coeff_one, if_neg hne, invLeftSeq_succ]
      rw [neg_mul, neg_mul, mul_assoc, hmul, mul_one]
      abel

/-- Every formal power series over a noncommutative ring `R` with invertible constant term
has a unique two-sided power-series inverse in `R[[u⁻¹]]`. -/
theorem powerSeries_exists_inv {R : Type*} [Ring R] {A : LaurentNC R}
    (hA : IsPowerSeries A) (hu : IsUnit (A.coeff 0)) :
    ∃! B : LaurentNC R, IsPowerSeries B ∧ A * B = 1 ∧ B * A = 1 := by
  rcases hu with ⟨u, hu⟩
  let a0Inv : R := ↑u⁻¹
  have hR : A.coeff 0 * a0Inv = 1 := by rw [← hu]; exact u.mul_inv
  have hL : a0Inv * A.coeff 0 = 1 := by rw [← hu]; exact u.inv_mul
  let BR : LaurentNC R := ofNatSeq (invRightSeq A a0Inv)
  let BL : LaurentNC R := ofNatSeq (invLeftSeq A a0Inv)
  have hAB : A * BR = 1 := mul_ofNatSeq_invRightSeq hA hR
  have hBA : BL * A = 1 := ofNatSeq_invLeftSeq_mul hA hL
  have hEq : BL = BR := by
    calc BL = BL * 1 := (mul_one BL).symm
      _ = BL * (A * BR) := by rw [hAB]
      _ = (BL * A) * BR := (mul_assoc BL A BR).symm
      _ = 1 * BR := by rw [hBA]
      _ = BR := one_mul BR
  refine ⟨BR, ⟨isPowerSeries_ofNatSeq _, hAB, hEq ▸ hBA⟩, ?_⟩
  rintro C ⟨_, _, hCA⟩
  calc C = C * 1 := (mul_one C).symm
    _ = C * (A * BR) := by rw [hAB]
    _ = (C * A) * BR := (mul_assoc C A BR).symm
    _ = 1 * BR := by rw [hCA]
    _ = BR := one_mul BR

lemma invRightSeq_odd_eq_zero {R : Type*} [Ring R] {A : LaurentNC R}
    (heven : IsEvenSeries A) (a0Inv : R) :
    ∀ n : ℕ, Odd n → invRightSeq A a0Inv n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hodd
    cases n with
    | zero => exact False.elim (Nat.not_odd_zero hodd)
    | succ m =>
      rw [invRightSeq_succ]
      have hsum : ∑ k ∈ Finset.range (m + 1),
          A.coeff ((m + 1 - k : ℕ) : ℤ) * invRightSeq A a0Inv k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hlt : k < m + 1 := Finset.mem_range.mp hk
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hk_odd
        · have hd_odd : Odd ((m + 1 - (j + j) : ℕ) : ℤ) := by
            rcases hodd with ⟨t, ht⟩
            refine ⟨(t - j : ℕ), ?_⟩
            omega
          rw [heven _ hd_odd, zero_mul]
        · rw [ih k hlt hk_odd, mul_zero]
      rw [hsum, mul_zero]

/-- Every even formal power series over a noncommutative ring `R` with invertible constant
term has a unique two-sided inverse that is also an even power series in `R[[u⁻²]]`. -/
theorem evenPowerSeries_exists_inv {R : Type*} [Ring R] {A : LaurentNC R}
    (hA : IsEvenPowerSeries A) (hu : IsUnit (A.coeff 0)) :
    ∃! B : LaurentNC R, IsEvenPowerSeries B ∧ A * B = 1 ∧ B * A = 1 := by
  obtain ⟨B, ⟨hBps, hAB, hBA⟩, huniq⟩ := powerSeries_exists_inv hA.1 hu
  rcases hu with ⟨u, hu⟩
  let a0Inv : R := ↑u⁻¹
  have hR : A.coeff 0 * a0Inv = 1 := by rw [← hu]; exact u.mul_inv
  have hL : a0Inv * A.coeff 0 = 1 := by rw [← hu]; exact u.inv_mul
  have hBeq : B = ofNatSeq (invRightSeq A a0Inv) := by
    have hAB' := mul_ofNatSeq_invRightSeq hA.1 hR
    calc B = B * 1 := (mul_one B).symm
      _ = B * (A * ofNatSeq (invRightSeq A a0Inv)) := by rw [hAB']
      _ = (B * A) * ofNatSeq (invRightSeq A a0Inv) := (mul_assoc _ _ _).symm
      _ = ofNatSeq (invRightSeq A a0Inv) := by rw [hBA, one_mul]
  have hBeven : IsEvenSeries B := by
    rw [hBeq]
    intro z hz
    by_cases hneg : z < 0
    · exact coeff_ofNatSeq_neg _ hneg
    · lift z to ℕ using (not_lt.mp hneg)
      rw [coeff_ofNatSeq_ofNat]
      have hz_odd : Odd z := by
        rcases hz with ⟨t, ht⟩
        refine ⟨t.toNat, ?_⟩
        omega
      exact invRightSeq_odd_eq_zero hA.2 a0Inv z hz_odd
  refine ⟨B, ⟨⟨hBps, hBeven⟩, hAB, hBA⟩, ?_⟩
  rintro C ⟨hC, hAC, hCA⟩
  exact huniq C ⟨hC.1, hAC, hCA⟩

/-- Any formal Laurent series over a noncommutative ring `R` whose leading
coefficient is a unit in `R` is a unit in `LaurentNC R`. -/
theorem laurent_isUnit_of_leadingCoeff_isUnit {R : Type*} [Ring R] {A : LaurentNC R}
    (hu : IsUnit A.leadingCoeff) : IsUnit A := by
  let m : ℤ := A.order
  let S : LaurentNC R := HahnSeries.single (-m) (1 : R) * A
  have hSps : IsPowerSeries S := by
    intro n hn
    have hcoeff : S.coeff n = A.coeff (n + m) := by
      have h1 : n = (n + m) + (-m) := by omega
      rw [h1]
      simpa [S] using (HahnSeries.coeff_single_mul_add (r := (1 : R)) (x := A) (a := n + m) (b := -m))
    rw [hcoeff]
    have hlt : n + m < A.order := by omega
    exact HahnSeries.coeff_eq_zero_of_lt_order hlt
  have hS0 : S.coeff 0 = A.leadingCoeff := by
    have h1 : (0 : ℤ) = m + (-m) := by omega
    rw [h1]
    have := HahnSeries.coeff_single_mul_add (r := (1 : R)) (x := A) (a := m) (b := -m)
    simpa [S, m, HahnSeries.leadingCoeff_eq] using this
  rw [← hS0] at hu
  obtain ⟨B, ⟨_, hSB, hBS⟩, _⟩ := powerSeries_exists_inv hSps hu
  let Ainv : LaurentNC R := B * HahnSeries.single (-m) (1 : R)
  have hleft : Ainv * A = 1 := by
    calc Ainv * A = B * (HahnSeries.single (-m) (1 : R) * A) := mul_assoc _ _ _
      _ = B * S := rfl
      _ = 1 := hBS
  have hright : A * Ainv = 1 := by
    have hAeq : A = HahnSeries.single m (1 : R) * S := by
      calc A = 1 * A := (one_mul A).symm
        _ = (HahnSeries.single m (1 : R) * HahnSeries.single (-m) (1 : R)) * A := by
            simp [HahnSeries.single_mul_single]
        _ = HahnSeries.single m (1 : R) * S := mul_assoc _ _ _
    calc A * Ainv = HahnSeries.single m (1 : R) * (S * B) * HahnSeries.single (-m) (1 : R) := by
            rw [hAeq]; simp [Ainv, mul_assoc]
      _ = HahnSeries.single m (1 : R) * HahnSeries.single (-m) (1 : R) := by rw [hSB, mul_one]
      _ = 1 := by simp [HahnSeries.single_mul_single]
  exact ⟨⟨A, Ainv, hright, hleft⟩, rfl⟩

/-! ## 5. Matrix-Laurent Ring Isomorphism -/

/-- Entrywise power-series predicate for matrices over `LaurentNC R`. -/
def matIsPowerSeries {ι R : Type*} [Zero R] (M : Matrix ι ι (LaurentNC R)) : Prop :=
  ∀ i j, IsPowerSeries (M i j)

lemma isPWO_biUnion_finset {α Γ : Type*} [PartialOrder Γ] (s : Finset α)
    (f : α → Set Γ) (hf : ∀ a ∈ s, (f a).IsPWO) :
    (⋃ a ∈ s, f a).IsPWO := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hEq : (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x := by
      ext y; simp
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Canonical ring isomorphism `Matrix ι ι (LaurentNC R) ≃+* LaurentNC (Matrix ι ι R)`. -/
def matrixLaurentEquiv {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R] :
    Matrix ι ι (LaurentNC R) ≃+* LaurentNC (Matrix ι ι R) where
  toFun M :=
    { coeff n := Matrix.of fun i j => (M i j).coeff n
      isPWO_support' := by
        have hPWO : (⋃ p ∈ (Finset.univ : Finset (ι × ι)), (M p.1 p.2).support).IsPWO :=
          isPWO_biUnion_finset Finset.univ _ (fun p _ => (M p.1 p.2).isPWO_support)
        refine hPWO.mono ?_
        intro n hn
        simp only [Function.mem_support, ne_eq] at hn
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
        by_contra hnone
        push Not at hnone
        apply hn
        ext i j
        have h := hnone (i, j)
        simp only [HahnSeries.mem_support, ne_eq, not_not] at h
        exact h }
  invFun F := Matrix.of fun i j =>
    { coeff n := F.coeff n i j
      isPWO_support' := F.isPWO_support.mono fun n hn => by
        simp only [Function.mem_support, ne_eq] at hn ⊢
        intro hF0
        exact hn (by simp [hF0]) }
  left_inv M := by
    ext i j n
    rfl
  right_inv F := by
    ext n i j
    rfl
  map_add' M N := by
    ext n i j
    simp
  map_mul' M N := by
    ext n i j
    simp only [HahnSeries.coeff_mul, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [HahnSeries.coeff_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_subset ?_ ?_
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab ⊢
      refine ⟨?_, ?_, hab.2.2⟩
      · intro h0
        have := congrFun (congrFun h0 i) k
        exact hab.1 this
      · intro h0
        have := congrFun (congrFun h0 k) j
        exact hab.2.1 this
    · rintro ⟨a, b⟩ hab hnot
      rw [Finset.mem_antidiagonal] at hab hnot
      by_cases h1 : (M i k).coeff a = 0
      · simp [h1]
      · by_cases h2 : (N k j).coeff b = 0
        · simp [h2]
        · exact False.elim (hnot ⟨h1, h2, hab.2.2⟩)

@[simp]
lemma matrixLaurentEquiv_coeff {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (M : Matrix ι ι (LaurentNC R)) (n : ℤ) (i j : ι) :
    (matrixLaurentEquiv M).coeff n i j = (M i j).coeff n := rfl

@[simp]
lemma matrixLaurentEquiv_symm_coeff {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (F : LaurentNC (Matrix ι ι R)) (i j : ι) (n : ℤ) :
    (matrixLaurentEquiv.symm F i j).coeff n = F.coeff n i j := rfl

lemma matIsPowerSeries_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (M : Matrix ι ι (LaurentNC R)) :
    matIsPowerSeries M ↔ IsPowerSeries (matrixLaurentEquiv M) := by
  constructor
  · intro h n hn
    ext i j
    exact h i j n hn
  · intro h i j n hn
    have := h n hn
    exact congrFun (congrFun this i) j

/-- Power-series inversion for matrices over a noncommutative ring `R`. -/
theorem mat_powerSeries_exists_inv {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    {M : Matrix ι ι (LaurentNC R)} (hM : matIsPowerSeries M)
    (hu : IsUnit ((matrixLaurentEquiv M).coeff 0)) :
    ∃! N : Matrix ι ι (LaurentNC R), matIsPowerSeries N ∧ M * N = 1 ∧ N * M = 1 := by
  obtain ⟨F, ⟨hFps, hMF, hFM⟩, huniq⟩ :=
    powerSeries_exists_inv ((matIsPowerSeries_iff M).mp hM) hu
  let N := matrixLaurentEquiv.symm F
  have hNps : matIsPowerSeries N := (matIsPowerSeries_iff N).mpr (by simpa [N] using hFps)
  have hMN : M * N = 1 := matrixLaurentEquiv.injective (by simp [N, hMF])
  have hNM : N * M = 1 := matrixLaurentEquiv.injective (by simp [N, hFM])
  refine ⟨N, ⟨hNps, hMN, hNM⟩, ?_⟩
  rintro P ⟨hPps, hMP, hPM⟩
  have hEq : matrixLaurentEquiv P = F :=
    huniq (matrixLaurentEquiv P) ⟨(matIsPowerSeries_iff P).mp hPps,
      by rw [← map_mul, hMP, map_one], by rw [← map_mul, hPM, map_one]⟩
  exact matrixLaurentEquiv.injective (by simp [N, hEq])

/-- Laurent-series matrix inversion when the leading matrix coefficient is invertible. -/
theorem mat_laurent_isUnit_of_leadingCoeff_isUnit {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    {M : Matrix ι ι (LaurentNC R)}
    (hu : IsUnit (matrixLaurentEquiv M).leadingCoeff) : IsUnit M := by
  obtain ⟨u, hu⟩ := laurent_isUnit_of_leadingCoeff_isUnit hu
  refine ⟨⟨M, matrixLaurentEquiv.symm ↑u⁻¹, ?_, ?_⟩, rfl⟩
  · apply (matrixLaurentEquiv (ι := ι) (R := R)).injective
    rw [map_mul, map_one, RingEquiv.apply_symm_apply, ← hu, Units.mul_inv]
  · apply (matrixLaurentEquiv (ι := ι) (R := R)).injective
    rw [map_mul, map_one, RingEquiv.apply_symm_apply, ← hu, Units.inv_mul]

/-- Entrywise spectral rescaling `M(u) ↦ M(c u)` on matrices over `LaurentNC B`. -/
def matScaleArg {K B ι : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Ring B] [Algebra K B]
    (c : K) (hc : c ≠ 0) :
    Matrix ι ι (LaurentNC B) →+* Matrix ι ι (LaurentNC B) :=
  (scaleArg c hc).toRingHom.mapMatrix

@[simp]
lemma matScaleArg_apply {K B ι : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Ring B] [Algebra K B]
    (c : K) (hc : c ≠ 0) (M : Matrix ι ι (LaurentNC B)) (i j : ι) :
    matScaleArg c hc M i j = scaleArg c hc (M i j) := rfl

lemma matScaleArg_coeff {K B ι : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Ring B] [Algebra K B]
    (c : K) (hc : c ≠ 0) (M : Matrix ι ι (LaurentNC B)) (n : ℤ) :
    (matrixLaurentEquiv (matScaleArg c hc M)).coeff n =
      (c ^ (-n : ℤ)) • (matrixLaurentEquiv M).coeff n := by
  ext i j
  simp

/-! ## 6. Evaluated Chevalley Coactions `D0(w), D1(w)` and `K0Const` -/

/-- Lift a scalar matrix in `M_ι(K)` to `M_ι(B)` via `algebraMap K B`. -/
def liftMat {K B ι : Type*} [CommSemiring K] [Semiring B] [Algebra K B]
    (M : Matrix ι ι K) : Matrix ι ι B :=
  M.map (algebraMap K B)

/-- Lift a scalar matrix in `M_ι(K)` to constant Laurent series in `M_ι(LaurentNC B)`. -/
def liftLaurentMat {K B ι : Type*} [CommSemiring K] [Ring B] [Algebra K B]
    (M : Matrix ι ι K) : Matrix ι ι (LaurentNC B) :=
  M.map (algebraMap K (LaurentNC B))

@[simp]
lemma liftMat_apply {K B ι : Type*} [CommSemiring K] [Semiring B] [Algebra K B]
    (M : Matrix ι ι K) (i j : ι) :
    liftMat (B := B) M i j = algebraMap K B (M i j) := rfl

@[simp]
lemma liftLaurentMat_apply {K B ι : Type*} [CommSemiring K] [Ring B] [Algebra K B]
    (M : Matrix ι ι K) (i j : ι) :
    liftLaurentMat (B := B) M i j = HahnSeries.C (algebraMap K B (M i j)) := rfl

lemma liftMat_mul {K B ι : Type*} [Fintype ι] [CommSemiring K] [Semiring B] [Algebra K B]
    (M N : Matrix ι ι K) :
    liftMat (B := B) (M * N) = liftMat M * liftMat N := by
  ext i j
  simp [liftMat, Matrix.mul_apply, map_sum, map_mul]

lemma liftMat_one {K B ι : Type*} [DecidableEq ι] [CommSemiring K] [Semiring B] [Algebra K B] :
    liftMat (B := B) (1 : Matrix ι ι K) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [liftMat]
  · simp [liftMat, h]

lemma liftLaurentMat_mul {K B ι : Type*} [Fintype ι] [CommSemiring K] [Ring B] [Algebra K B]
    (M N : Matrix ι ι K) :
    liftLaurentMat (B := B) (M * N) = liftLaurentMat M * liftLaurentMat N := by
  ext i j
  simp [liftLaurentMat, Matrix.mul_apply, map_sum, map_mul]

lemma liftLaurentMat_one {K B ι : Type*} [DecidableEq ι] [CommSemiring K] [Ring B] [Algebra K B] :
    liftLaurentMat (B := B) (1 : Matrix ι ι K) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [liftLaurentMat]
  · simp [liftLaurentMat, h]

/-- Standard 2x2 matrix unit `E = e_{12}`. -/
def matE (K : Type*) [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, 1; 0, 0]

/-- Standard 2x2 matrix unit `F = e_{21}`. -/
def matF (K : Type*) [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, 0; 1, 0]

/-- Finite Cartan diagonal matrix `T = diag(q, q⁻¹)`. -/
def matT {K : Type*} [Field K] (q : K) : Matrix (Fin 2) (Fin 2) K :=
  !![q, 0; 0, q⁻¹]

/-- Inverse Cartan diagonal matrix `T⁻¹ = diag(q⁻¹, q)`. -/
def matTInv {K : Type*} [Field K] (q : K) : Matrix (Fin 2) (Fin 2) K :=
  !![q⁻¹, 0; 0, q]

/-- Spectral orientation `w = u` or `w = u⁻¹` for the evaluated coactions `D_i(w)`. -/
inductive Orientation where
  | u
  | uInv
  deriving DecidableEq, Repr

/-- Leading (`u^1`, index `-1`) scalar matrix coefficient `M_0` of `D_0(w)`. -/
def leadMat0 {K : Type*} [Field K] (p : QOnsagerParams K) :
    Orientation → Matrix (Fin 2) (Fin 2) K
  | .u => p.km • matF K
  | .uInv => p.kp • matE K

/-- Leading (`u^1`, index `-1`) scalar matrix coefficient `M_1` of `D_1(w)`. -/
def leadMat1 {K : Type*} [Field K] (p : QOnsagerParams K) :
    Orientation → Matrix (Fin 2) (Fin 2) K
  | .u => p.kp • matE K
  | .uInv => p.km • matF K

/-- Trailing (`u⁻¹`, index `+1`) scalar matrix coefficient `N_0` of `D_0(w)`. -/
def trailMat0 {K : Type*} [Field K] (p : QOnsagerParams K) :
    Orientation → Matrix (Fin 2) (Fin 2) K
  | .u => p.kp • matE K
  | .uInv => p.km • matF K

/-- Trailing (`u⁻¹`, index `+1`) scalar matrix coefficient `N_1` of `D_1(w)`. -/
def trailMat1 {K : Type*} [Field K] (p : QOnsagerParams K) :
    Orientation → Matrix (Fin 2) (Fin 2) K
  | .u => p.km • matF K
  | .uInv => p.kp • matE K

/-- Evaluated spin-1/2 coaction `D_0(w) = w k_- F + W_0 T + w⁻¹ k_+ E` in `M_2(B((u⁻¹)))`. -/
def D0 {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) (W0 : B) (o : Orientation) :
    Matrix (Fin 2) (Fin 2) (LaurentNC B) :=
  matrixLaurentEquiv.symm
    (HahnSeries.single (-1 : ℤ) (liftMat (B := B) (leadMat0 p o))
     + HahnSeries.single (0 : ℤ) (W0 • liftMat (B := B) (matT p.q))
     + HahnSeries.single (1 : ℤ) (liftMat (B := B) (trailMat0 p o)))

/-- Evaluated spin-1/2 coaction `D_1(w) = w k_+ E + W_1 T⁻¹ + w⁻¹ k_- F` in `M_2(B((u⁻¹)))`. -/
def D1 {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) (W1 : B) (o : Orientation) :
    Matrix (Fin 2) (Fin 2) (LaurentNC B) :=
  matrixLaurentEquiv.symm
    (HahnSeries.single (-1 : ℤ) (liftMat (B := B) (leadMat1 p o))
     + HahnSeries.single (0 : ℤ) (W1 • liftMat (B := B) (matTInv p.q))
     + HahnSeries.single (1 : ℤ) (liftMat (B := B) (trailMat1 p o)))

lemma D0_laurent_eq {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) (W0 : B) (o : Orientation) :
    matrixLaurentEquiv (D0 p W0 o) =
      HahnSeries.single (-1 : ℤ) (liftMat (B := B) (leadMat0 p o))
      + HahnSeries.single (0 : ℤ) (W0 • liftMat (B := B) (matT p.q))
      + HahnSeries.single (1 : ℤ) (liftMat (B := B) (trailMat0 p o)) := by
  simp [D0]

lemma D1_laurent_eq {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) (W1 : B) (o : Orientation) :
    matrixLaurentEquiv (D1 p W1 o) =
      HahnSeries.single (-1 : ℤ) (liftMat (B := B) (leadMat1 p o))
      + HahnSeries.single (0 : ℤ) (W1 • liftMat (B := B) (matTInv p.q))
      + HahnSeries.single (1 : ℤ) (liftMat (B := B) (trailMat1 p o)) := by
  simp [D1]

/-- Constant (`u^0`) term of the fundamental current K-operator:
`K_{0,const} = ((q + q⁻¹)/(q - q⁻¹)) * [[0, k_+], [k_-, 0]]`. -/
def K0Const {K : Type*} [Field K] (p : QOnsagerParams K) : Matrix (Fin 2) (Fin 2) K :=
  p.alpha • !![0, p.kp; p.km, 0]

/-- Explicit two-sided inverse of `K_{0,const}` over `K`. -/
def K0ConstInv {K : Type*} [Field K] (p : QOnsagerParams K) : Matrix (Fin 2) (Fin 2) K :=
  p.alpha⁻¹ • !![0, p.km⁻¹; p.kp⁻¹, 0]

lemma K0Const_det {K : Type*} [Field K] (p : QOnsagerParams K) :
    Matrix.det (K0Const p) = -p.rho / (p.q - p.q⁻¹) ^ 2 := by
  simp only [K0Const, Matrix.det_fin_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
    QOnsagerParams.alpha, QOnsagerParams.rho]
  have hsub : p.q - p.q⁻¹ ≠ 0 := p.q_sub_inv_ne_zero
  field_simp [hsub]
  ring

lemma K0Const_mul_inv {K : Type*} [Field K] (p : QOnsagerParams K) :
    K0Const p * K0ConstInv p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K0Const, K0ConstInv, Matrix.mul_apply, Fin.sum_univ_two]
  · calc p.alpha * p.kp * (p.alpha⁻¹ * p.kp⁻¹)
        = (p.alpha * p.alpha⁻¹) * (p.kp * p.kp⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ p.alpha_ne_zero, mul_inv_cancel₀ p.kp_ne_zero, one_mul]
  · calc p.alpha * p.km * (p.alpha⁻¹ * p.km⁻¹)
        = (p.alpha * p.alpha⁻¹) * (p.km * p.km⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ p.alpha_ne_zero, mul_inv_cancel₀ p.km_ne_zero, one_mul]

lemma K0ConstInv_mul {K : Type*} [Field K] (p : QOnsagerParams K) :
    K0ConstInv p * K0Const p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K0Const, K0ConstInv, Matrix.mul_apply, Fin.sum_univ_two]
  · calc p.alpha⁻¹ * p.km⁻¹ * (p.alpha * p.km)
        = (p.alpha⁻¹ * p.alpha) * (p.km⁻¹ * p.km) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ p.alpha_ne_zero, inv_mul_cancel₀ p.km_ne_zero, one_mul]
  · calc p.alpha⁻¹ * p.kp⁻¹ * (p.alpha * p.kp)
        = (p.alpha⁻¹ * p.alpha) * (p.kp⁻¹ * p.kp) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ p.alpha_ne_zero, inv_mul_cancel₀ p.kp_ne_zero, one_mul]

lemma liftMat_K0Const_isUnit {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) :
    IsUnit (liftMat (B := B) (K0Const p)) := by
  refine ⟨⟨liftMat (K0Const p), liftMat (K0ConstInv p), ?_, ?_⟩, rfl⟩
  · rw [← liftMat_mul, K0Const_mul_inv, liftMat_one]
  · rw [← liftMat_mul, K0ConstInv_mul, liftMat_one]

/-- Any fundamental current K-operator `K0(u) ∈ M_2(B[[u⁻¹]])` whose `u^0` constant term is
`K_{0,const}` has a unique two-sided power-series inverse in `M_2(B[[u⁻¹]])`. -/
theorem K0_exists_powerSeries_inv {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) {K0 : Matrix (Fin 2) (Fin 2) (LaurentNC B)}
    (hK0ps : matIsPowerSeries K0)
    (hK0c : (matrixLaurentEquiv K0).coeff 0 = liftMat (B := B) (K0Const p)) :
    ∃! K0inv : Matrix (Fin 2) (Fin 2) (LaurentNC B),
      matIsPowerSeries K0inv ∧ K0 * K0inv = 1 ∧ K0inv * K0 = 1 := by
  apply mat_powerSeries_exists_inv hK0ps
  rw [hK0c]
  exact liftMat_K0Const_isUnit p

end BaseilhacQOnsager
