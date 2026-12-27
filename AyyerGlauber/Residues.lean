module

public import AyyerGlauber.Pfaffian
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Rank-2 Residues, Simple-Pole Bound, and Rational Integrality

Incorporates the residue-recurrence and exterior-algebra theorems from `Residue.lean`,
constructs the `(s, d)` coordinate representation over `ℚ`, establishes exact rank-2 wedge
residues on every singleton hyperplane `s_k = 0` and pair hyperplane `s_p + s_q = 0`, proves
nonzero residue witnesses `B_{0,k} ≠ 0` and `B_{p,q} ≠ 0` (via `d_p = 0`), deduces the
simple-pole bound `t * Pf(Ω_T) ∈ V_t` via `exterior_pole_affine`, and concludes that
`Z_L * W(S)` and `Z_L * v_L(η)` lie in `ℚ[α, β]` while no factor of `Z_L` cancels.
-/

@[expose] public section

namespace AyyerGlauber

noncomputable section

-- ============================================================================
-- 1. Abstract Residue Recurrence and Exterior-Algebra Cancellation (from Residue.lean)
-- ============================================================================

def wedge {K : Type*} [CommRing K] (f g : ℕ → K) (i j : ℕ) : K :=
  f i * g j - g i * f j

def step {K : Type*} [CommRing K] (s d f : ℕ → K) (i : ℕ) : K :=
  d i * f (i - 1) - s i * f i

def Homogeneous {K : Type*} [CommRing K] (L : ℕ) (s d : ℕ → K)
    (B : ℕ → ℕ → K) : Prop :=
  ∀ i j, i < j → j ≤ L →
    (s i + s j) * B i j = d i * B (i - 1) j + d j * B i (j - 1)

theorem wedge_step {K : Type*} [CommRing K] (s d f g : ℕ → K) (i j : ℕ) :
    d i * wedge f g (i - 1) j + d j * wedge f g i (j - 1) -
      (s i + s j) * wedge f g i j =
      wedge (step s d f) g i j + wedge f (step s d g) i j := by
  unfold wedge step
  ring

theorem pair_wedge {K : Type*} [CommRing K] (L : ℕ) (s d f g : ℕ → K)
    (a b : K) (hab : a + b = 0)
    (hf : ∀ i, step s d f i = a * f i)
    (hg : ∀ i, step s d g i = b * g i) :
    Homogeneous L s d (wedge f g) := by
  intro i j _ _
  symm
  apply eq_of_sub_eq_zero
  rw [wedge_step]
  simp only [wedge, hf, hg]
  linear_combination (f i * g j - g i * f j) * hab

theorem singleton_wedge {K : Type*} [CommRing K] (L : ℕ) (s d f g : ℕ → K)
    (c : K) (hf : ∀ i, step s d f i = 0)
    (hg : ∀ i, step s d g i = c * f i) :
    Homogeneous L s d (wedge g f) := by
  intro i j _ _
  symm
  apply eq_of_sub_eq_zero
  rw [wedge_step]
  simp only [wedge, hf, hg]
  ring

theorem residue_unique {K : Type*} [Field K] (L p q : ℕ) (s d : ℕ → K)
    (B C : ℕ → ℕ → K) (h0 : d 0 = 0)
    (hcoeff : ∀ i j, i < j → j ≤ L → (i, j) ≠ (p, q) → s i + s j ≠ 0)
    (hB : Homogeneous L s d B) (hC : Homogeneous L s d C)
    (hBd : ∀ i, B i i = 0) (hCd : ∀ i, C i i = 0) (hpq : B p q = C p q) :
    ∀ i j, i < j → j ≤ L → B i j = C i j := by
  suffices h : ∀ n i j, i + j = n → i < j → j ≤ L → B i j = C i j by
    exact fun i j hij hj => h (i + j) i j rfl hij hj
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j hn hij hj
    by_cases hmatch : (i, j) = (p, q)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hmatch
      exact hpq
    · have hleft : d i * B (i - 1) j = d i * C (i - 1) j := by
        by_cases hi : i = 0
        · simp [hi, h0]
        · rw [ih (i - 1 + j) (by omega) (i - 1) j rfl (by omega) hj]
      have hright : B i (j - 1) = C i (j - 1) := by
        by_cases he : i = j - 1
        · simp [← he, hBd, hCd]
        · exact ih (i + (j - 1)) (by omega) i (j - 1) rfl (by omega) (by omega)
      apply mul_left_cancel₀ (hcoeff i j hij hj hmatch)
      rw [hB i j hij hj, hC i j hij hj, hleft, hright]

theorem wedge_plucker {K : Type*} [CommRing K] (f g : ℕ → K) (i j k l : ℕ) :
    wedge f g i j * wedge f g k l - wedge f g i k * wedge f g j l +
      wedge f g i l * wedge f g j k = 0 := by
  unfold wedge
  ring

theorem decomposable_square {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (u v : M) :
    (ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v) ^ 2 = 0 := by
  have huv := ExteriorAlgebra.ι_add_mul_swap (R := K) u v
  have hswap : ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K u =
      -(ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v) := by
    exact eq_neg_of_add_eq_zero_right huv
  calc
    (ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v) ^ 2 =
        ExteriorAlgebra.ι K u * (ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K u) *
          ExteriorAlgebra.ι K v := by simp only [pow_two, mul_assoc]
    _ = 0 := by
      rw [hswap, mul_neg, neg_mul, ← mul_assoc (ExteriorAlgebra.ι K u) (ExteriorAlgebra.ι K u),
        ExteriorAlgebra.ι_sq_zero]
      simp

theorem square_zero_binomial {A : Type*} [Ring A] (x y : A) (h : Commute y x)
    (hy : y * y = 0) (n : ℕ) :
    (x + y) ^ (n + 1) = x ^ (n + 1) + (n + 1) • (x ^ n * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcross : (x ^ n * y) * x = x ^ (n + 1) * y := by
      rw [mul_assoc, h.eq, ← mul_assoc, ← pow_succ]
    have hnil : (x ^ n * y) * y = 0 := by rw [mul_assoc, hy, mul_zero]
    have hmul (a b : A) (m : ℕ) : (m • a) * b = m • (a * b) := by
      simp only [nsmul_eq_mul, mul_assoc]
    rw [pow_succ (x + y), ih, add_mul, mul_add, mul_add, hmul, hmul,
      hcross, hnil, nsmul_zero, add_zero, ← pow_succ]
    simp only [add_nsmul, one_nsmul]
    ac_rfl

private theorem generator_pair_commute {K M : Type*}
    [CommRing K] [AddCommGroup M] [Module K M] (u v w : M) :
    Commute (ExteriorAlgebra.ι K u) (ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K w) := by
  have swap (a b : M) :
      ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b =
        -(ExteriorAlgebra.ι K b * ExteriorAlgebra.ι K a) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := K) a b)
  show ExteriorAlgebra.ι K u * (ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K w) =
    (ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K w) * ExteriorAlgebra.ι K u
  calc
    _ = -(ExteriorAlgebra.ι K v * (ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K w)) := by
      rw [← mul_assoc, swap u v, neg_mul, mul_assoc]
    _ = _ := by
      rw [swap u w, mul_neg, neg_neg, mul_assoc]

theorem exterior_pole_affine {K M I : Type*}
    [CommRing K] [AddCommGroup M] [Module K M]
    (T : Finset I) (a : I → K) (f g : I → M) (u v : M) (n : ℕ) :
    let x := ∑ i ∈ T, a i • (ExteriorAlgebra.ι K (f i) * ExteriorAlgebra.ι K (g i))
    let y := ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v
    (x + y) ^ (n + 1) = x ^ (n + 1) + (n + 1) • (x ^ n * y) := by
  dsimp only
  apply square_zero_binomial
  · apply Commute.sum_right
    intro i _
    exact ((generator_pair_commute u (f i) (g i)).mul_left
      (generator_pair_commute v (f i) (g i))).smul_right (a i)
  · simpa only [pow_two] using (decomposable_square (K := K) u v)

-- ============================================================================
-- 2. General Linear-Substitution Kernel Lemma (Works over Both ℚ and ℤ)
-- ============================================================================

/-- Single-variable substitution endomorphism sending `X v₀ ↦ c` and fixing all other variables. -/
def substVar {R σ : Type*} [CommRing R] [DecidableEq σ]
    (v₀ : σ) (c : MvPolynomial σ R) : MvPolynomial σ R →+* MvPolynomial σ R :=
  (MvPolynomial.aeval (fun v : σ => if v = v₀ then c else MvPolynomial.X v)).toRingHom

lemma substVar_X {R σ : Type*} [CommRing R] [DecidableEq σ]
    (v₀ : σ) (c : MvPolynomial σ R) (v : σ) :
    substVar v₀ c (MvPolynomial.X v) = if v = v₀ then c else MvPolynomial.X v := by
  simp [substVar]

lemma substVar_C {R σ : Type*} [CommRing R] [DecidableEq σ]
    (v₀ : σ) (c : MvPolynomial σ R) (r : R) :
    substVar v₀ c (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [substVar]

lemma substVar_idem {R σ : Type*} [CommRing R] [DecidableEq σ]
    (v₀ : σ) (c : MvPolynomial σ R) (hc : substVar v₀ c c = c) (P : MvPolynomial σ R) :
    substVar v₀ c (substVar v₀ c P) = substVar v₀ c P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [substVar_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp, substVar_X]
    by_cases hv : v = v₀
    · subst hv; rw [ite_eq_left rfl, hc]
    · rw [ite_eq_right hv, substVar_X, ite_eq_right hv]

/-- Fundamental remainder theorem for linear forms `X v₀ - c`:
for every multivariate polynomial `P`, `(X v₀ - c) ∣ (P - substVar v₀ c P)`. -/
theorem dvd_sub_substVar {R σ : Type*} [CommRing R] [DecidableEq σ]
    (v₀ : σ) (c : MvPolynomial σ R) (P : MvPolynomial σ R) :
    (MvPolynomial.X v₀ - c) ∣ (P - substVar v₀ c P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [substVar_C, sub_self]
    exact dvd_zero _
  | add p q hp hq =>
    obtain ⟨qp, hqp⟩ := hp
    obtain ⟨qq, hqq⟩ := hq
    refine ⟨qp + qq, ?_⟩
    rw [map_add]
    linear_combination hqp + hqq
  | mul_X p v hp =>
    obtain ⟨qp, hqp⟩ := hp
    rw [map_mul, substVar_X]
    by_cases hv : v = v₀
    · subst hv
      rw [ite_eq_left rfl]
      refine ⟨qp * MvPolynomial.X v + substVar v c p, ?_⟩
      linear_combination hqp * MvPolynomial.X v
    · rw [ite_eq_right hv]
      refine ⟨qp * MvPolynomial.X v, ?_⟩
      linear_combination hqp * MvPolynomial.X v

lemma substVar_eq_zero_iff_dvd {R σ : Type*} [CommRing R] [DecidableEq σ]
    (v₀ : σ) (c : MvPolynomial σ R) (hc : substVar v₀ c c = c) (P : MvPolynomial σ R) :
    substVar v₀ c P = 0 ↔ (MvPolynomial.X v₀ - c) ∣ P := by
  constructor
  · intro h0
    have hd := dvd_sub_substVar v₀ c P
    rwa [h0, sub_zero] at hd
  · rintro ⟨Q, rfl⟩
    rw [map_mul, map_sub, substVar_X, ite_eq_left rfl, hc, sub_self, zero_mul]

/-- Every monic linear form `X v₀ - c` (where `c` does not depend on `v₀`) is prime in
`MvPolynomial σ R` over any integral domain `R`. -/
theorem prime_X_sub_of_substVar {R σ : Type*} [CommRing R] [IsDomain R] [DecidableEq σ]
    (v₀ : σ) (c : MvPolynomial σ R) (hc : substVar v₀ c c = c)
    (hcoeff : c.coeff (Finsupp.single v₀ 1) = 0) :
    Prime (MvPolynomial.X v₀ - c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun p => p.coeff (Finsupp.single v₀ 1)) h0
    simp [MvPolynomial.coeff_X, hcoeff] at h1
  · rintro ⟨u, hu⟩
    have hmul : (MvPolynomial.X v₀ - c) * (↑(u⁻¹) : MvPolynomial σ R) = 1 := by
      rw [← hu]; exact Units.mul_inv u
    have h1 := congrArg (substVar v₀ c) hmul
    rw [map_mul, map_sub, substVar_X, ite_eq_left rfl, hc, sub_self, zero_mul, map_one] at h1
    exact zero_ne_one h1
  · intro a b hab
    rw [← substVar_eq_zero_iff_dvd v₀ c hc] at hab
    rw [← substVar_eq_zero_iff_dvd v₀ c hc, ← substVar_eq_zero_iff_dvd v₀ c hc]
    rw [map_mul] at hab
    exact mul_eq_zero.mp hab

-- ============================================================================
-- 3. Rational Polynomial Ring `QPoly L` and `(s, d)` Coordinates
-- ============================================================================

/-- Rational polynomial ring `ℚ[X_0, ..., X_{2L-1}]`. -/
abbrev QPoly (L : ℕ) := MvPolynomial (Fin (2 * L)) ℚ

/-- Fraction field `Frac(QPoly L)`. -/
abbrev QField (L : ℕ) := FractionRing (QPoly L)

/-- Canonical ring homomorphism `ℚ[α, β] →+* RateField L`. -/
def qPolyToRateField (L : ℕ) : QPoly L →+* RateField L :=
  MvPolynomial.eval₂Hom (algebraMap ℚ (RateField L))
    (fun idx => algebraMap (RatePoly L) (RateField L) (MvPolynomial.X idx))

lemma qPolyToRateField_map_int (L : ℕ) (P : RatePoly L) :
    qPolyToRateField L (MvPolynomial.map (Int.castRingHom ℚ) P) =
      algebraMap (RatePoly L) (RateField L) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [qPolyToRateField]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [qPolyToRateField]

/-- Clear rational denominators of a multivariate polynomial over `ℚ`. -/
lemma exists_pos_nat_mul_eq_map_int {σ : Type*} (Q : MvPolynomial σ ℚ) :
    ∃ (n : ℕ) (P : MvPolynomial σ ℤ),
      0 < n ∧ MvPolynomial.C (n : ℚ) * Q = MvPolynomial.map (Int.castRingHom ℚ) P := by
  classical
  let n : ℕ := Q.support.lcm (fun m => (Q.coeff m).den)
  have hn_pos : 0 < n := by
    refine Nat.pos_of_ne_zero ?_
    intro h0
    have hex : ∃ m ∈ Q.support, (Q.coeff m).den = 0 := by
      have := Finset.lcm_eq_zero_iff.mp h0
      exact this
    obtain ⟨m, _, hm⟩ := hex
    exact (Q.coeff m).den_nz hm
  have hdvd : ∀ m : σ →₀ ℕ, (Q.coeff m).den ∣ n := by
    intro m
    by_cases hm : m ∈ Q.support
    · exact Finset.dvd_lcm hm
    · have h0 : Q.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
      rw [h0]
      simp
  let P : MvPolynomial σ ℤ :=
    ∑ m ∈ Q.support,
      MvPolynomial.monomial m ((Q.coeff m).num * ((n / (Q.coeff m).den : ℕ) : ℤ))
  refine ⟨n, P, hn_pos, ?_⟩
  ext m
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hm : m ∈ Q.support
  · rw [ite_eq_left hm]
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
    have hmul : (n / (Q.coeff m).den : ℕ) * (Q.coeff m).den = n := Nat.div_mul_cancel (hdvd m)
    have hq : ((Q.coeff m).num : ℚ) = Q.coeff m * ((Q.coeff m).den : ℚ) :=
      (div_eq_iff (Nat.cast_ne_zero.mpr (Q.coeff m).den_nz)).mp (Rat.num_div_den (Q.coeff m))
    rw [hq, mul_assoc, mul_comm ((Q.coeff m).den : ℚ), ← Nat.cast_mul, hmul, mul_comm]
  · rw [ite_eq_right hm]
    have h0 : Q.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    simp [h0]

lemma qPolyToRateField_injective (L : ℕ) : Function.Injective (qPolyToRateField L) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  obtain ⟨n, P, hn, hP⟩ := exists_pos_nat_mul_eq_map_int Q
  have hP0 : algebraMap (RatePoly L) (RateField L) P = 0 := by
    rw [← qPolyToRateField_map_int, ← hP, map_mul, hQ, mul_zero]
  have hPzero : P = 0 := (IsFractionRing.injective (RatePoly L) (RateField L)) (by simpa using hP0)
  rw [hPzero, map_zero] at hP
  have hnQ : (MvPolynomial.C (n : ℚ) : QPoly L) ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff 0) h
    simp only [MvPolynomial.coeff_C, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Nat.cast_eq_zero] at this
    omega
  exact (mul_eq_zero.mp hP).resolve_left hnQ

/-- Invertible `(s, d) ↦ (α, β)` coordinate change `QPoly L →+* QPoly L` sending
`X (αIdx i) ↦ X (αIdx i) + X (βIdx i)` and `X (βIdx i) ↦ X (αIdx i) - X (βIdx i)`. -/
def sdToαβ (L : ℕ) : QPoly L →+* QPoly L :=
  (MvPolynomial.aeval (fun idx : Fin (2 * L) =>
    if h : idx.val < L then
      MvPolynomial.X (αIdx ⟨idx.val, h⟩) + MvPolynomial.X (βIdx ⟨idx.val, h⟩)
    else
      MvPolynomial.X (αIdx ⟨idx.val - L, by omega⟩) - MvPolynomial.X (βIdx ⟨idx.val - L, by omega⟩))).toRingHom

/-- Inverse `(α, β) ↦ (s, d)` coordinate change `QPoly L →+* QPoly L`. -/
def αβToSD (L : ℕ) : QPoly L →+* QPoly L :=
  (MvPolynomial.aeval (fun idx : Fin (2 * L) =>
    if h : idx.val < L then
      MvPolynomial.C (1 / 2 : ℚ) *
        (MvPolynomial.X (αIdx ⟨idx.val, h⟩) + MvPolynomial.X (βIdx ⟨idx.val, h⟩))
    else
      MvPolynomial.C (1 / 2 : ℚ) *
        (MvPolynomial.X (αIdx ⟨idx.val - L, by omega⟩) -
          MvPolynomial.X (βIdx ⟨idx.val - L, by omega⟩)))).toRingHom

lemma sdToαβ_X_α (L : ℕ) (i : Fin L) :
    sdToαβ L (MvPolynomial.X (αIdx i)) = MvPolynomial.X (αIdx i) + MvPolynomial.X (βIdx i) := by
  simp [sdToαβ, αIdx, i.isLt]

lemma sdToαβ_X_β (L : ℕ) (i : Fin L) :
    sdToαβ L (MvPolynomial.X (βIdx i)) = MvPolynomial.X (αIdx i) - MvPolynomial.X (βIdx i) := by
  have hnot : ¬ (L + i.val < L) := by omega
  have hsub : L + i.val - L = i.val := by omega
  simp [sdToαβ, βIdx, hnot, hsub]

lemma αβToSD_X_α (L : ℕ) (i : Fin L) :
    αβToSD L (MvPolynomial.X (αIdx i)) =
      MvPolynomial.C (1 / 2 : ℚ) * (MvPolynomial.X (αIdx i) + MvPolynomial.X (βIdx i)) := by
  simp [αβToSD, αIdx, i.isLt]

lemma αβToSD_X_β (L : ℕ) (i : Fin L) :
    αβToSD L (MvPolynomial.X (βIdx i)) =
      MvPolynomial.C (1 / 2 : ℚ) * (MvPolynomial.X (αIdx i) - MvPolynomial.X (βIdx i)) := by
  have hnot : ¬ (L + i.val < L) := by omega
  have hsub : L + i.val - L = i.val := by omega
  simp [αβToSD, βIdx, hnot, hsub]

lemma sdToαβ_αβToSD (L : ℕ) (P : QPoly L) : sdToαβ L (αβToSD L P) = P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [sdToαβ, αβToSD]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases hv : v.val < L
    · have hv' : v = αIdx ⟨v.val, hv⟩ := Fin.ext rfl
      rw [hv', αβToSD_X_α, map_mul, map_add, sdToαβ_X_α, sdToαβ_X_β]
      simp only [sdToαβ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
        ← MvPolynomial.C_eq_algebraMap]
      have h2 : MvPolynomial.C (1 / 2 : ℚ) * ((MvPolynomial.X (αIdx ⟨v.val, hv⟩) +
          MvPolynomial.X (βIdx ⟨v.val, hv⟩)) + (MvPolynomial.X (αIdx ⟨v.val, hv⟩) -
          MvPolynomial.X (βIdx ⟨v.val, hv⟩))) =
          (MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.C (2 : ℚ)) * MvPolynomial.X (αIdx ⟨v.val, hv⟩) := by
        rw [map_ofNat]; ring
      rw [h2, ← map_mul]
      norm_num
    · let j : Fin L := ⟨v.val - L, by have := v.isLt; omega⟩
      have hv' : v = βIdx j := Fin.ext (by change v.val = L + (v.val - L); omega)
      rw [hv', αβToSD_X_β, map_mul, map_sub, sdToαβ_X_α, sdToαβ_X_β]
      simp only [sdToαβ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
        ← MvPolynomial.C_eq_algebraMap]
      have h2 : MvPolynomial.C (1 / 2 : ℚ) * ((MvPolynomial.X (αIdx j) +
          MvPolynomial.X (βIdx j)) - (MvPolynomial.X (αIdx j) -
          MvPolynomial.X (βIdx j))) =
          (MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.C (2 : ℚ)) *
            MvPolynomial.X (βIdx j) := by
        rw [map_ofNat]; ring
      rw [h2, ← map_mul]
      norm_num

lemma αβToSD_sdToαβ (L : ℕ) (P : QPoly L) : αβToSD L (sdToαβ L P) = P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [sdToαβ, αβToSD]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases hv : v.val < L
    · have hv' : v = αIdx ⟨v.val, hv⟩ := Fin.ext rfl
      rw [hv', sdToαβ_X_α, map_add, αβToSD_X_α, αβToSD_X_β]
      have h2 : MvPolynomial.C (1 / 2 : ℚ) * (MvPolynomial.X (αIdx ⟨v.val, hv⟩) +
          MvPolynomial.X (βIdx ⟨v.val, hv⟩)) + MvPolynomial.C (1 / 2 : ℚ) *
          (MvPolynomial.X (αIdx ⟨v.val, hv⟩) - MvPolynomial.X (βIdx ⟨v.val, hv⟩)) =
          (MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.C (2 : ℚ)) * MvPolynomial.X (αIdx ⟨v.val, hv⟩) := by
        rw [map_ofNat]; ring
      rw [h2, ← map_mul]
      norm_num
    · let j : Fin L := ⟨v.val - L, by have := v.isLt; omega⟩
      have hv' : v = βIdx j := Fin.ext (by change v.val = L + (v.val - L); omega)
      rw [hv', sdToαβ_X_β, map_sub, αβToSD_X_α, αβToSD_X_β]
      have h2 : MvPolynomial.C (1 / 2 : ℚ) * (MvPolynomial.X (αIdx j) +
          MvPolynomial.X (βIdx j)) - MvPolynomial.C (1 / 2 : ℚ) *
          (MvPolynomial.X (αIdx j) - MvPolynomial.X (βIdx j)) =
          (MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.C (2 : ℚ)) *
            MvPolynomial.X (βIdx j) := by
        rw [map_ofNat]; ring
      rw [h2, ← map_mul]
      norm_num

/-- Embedding of `(s, d)` rational polynomials into `RateField L`:
`X (αIdx i) ↦ s_i = α_i + β_i` and `X (βIdx i) ↦ d_i = α_i - β_i`. -/
def sdToRateField (L : ℕ) : QPoly L →+* RateField L :=
  (qPolyToRateField L).comp (sdToαβ L)

lemma sdToRateField_injective (L : ℕ) : Function.Injective (sdToRateField L) := by
  intro a b h
  have h1 : sdToαβ L a = sdToαβ L b := qPolyToRateField_injective L h
  have h2 := congrArg (αβToSD L) h1
  rwa [αβToSD_sdToαβ, αβToSD_sdToαβ] at h2

lemma sdToRateField_X_α (L : ℕ) (i : Fin L) :
    sdToRateField L (MvPolynomial.X (αIdx i)) = sFrac L i := by
  simp [sdToRateField, sdToαβ_X_α, qPolyToRateField, sFrac, sPoly, αPoly, βPoly]

lemma sdToRateField_X_β (L : ℕ) (i : Fin L) :
    sdToRateField L (MvPolynomial.X (βIdx i)) = dFrac L i := by
  simp [sdToRateField, sdToαβ_X_β, qPolyToRateField, dFrac, dPoly, αPoly, βPoly]

/-- Field embedding `QField L →+* RateField L` identifying `(S_i, D_i)` with `(s_i, d_i)`. -/
def sdFieldEmb (L : ℕ) : QField L →+* RateField L :=
  IsFractionRing.lift (sdToRateField_injective L)

lemma sdFieldEmb_algebraMap (L : ℕ) (P : QPoly L) :
    sdFieldEmb L (algebraMap (QPoly L) (QField L) P) = sdToRateField L P :=
  IsFractionRing.lift_algebraMap (sdToRateField_injective L) P

-- ============================================================================
-- 4. `(S, D)` Coordinates, Hyperplanes `t_{p,q}`, and Localization Subrings `V_t`
-- ============================================================================

/-- Coordinate variable `S_i` (`1 ≤ i ≤ L`) with `S_0 = 0` in `QPoly L`. -/
def sQPolyExt (L : ℕ) (i : ℕ) : QPoly L :=
  if h : 0 < i ∧ i ≤ L then MvPolynomial.X (αIdx ⟨i - 1, by omega⟩) else 0

/-- Coordinate variable `D_i` (`1 ≤ i ≤ L`) with `D_0 = 0` in `QPoly L`. -/
def dQPolyExt (L : ℕ) (i : ℕ) : QPoly L :=
  if h : 0 < i ∧ i ≤ L then MvPolynomial.X (βIdx ⟨i - 1, by omega⟩) else 0

/-- Linear denominator factor `t_{p,q} = S_p + S_q` (`0 ≤ p < q ≤ L`) in `QPoly L`. -/
def tPolyQ (L : ℕ) (p q : ℕ) : QPoly L := sQPolyExt L p + sQPolyExt L q

/-- Extended sum rate `S_i` in `QField L`. -/
def sQExt (L : ℕ) (i : ℕ) : QField L := algebraMap (QPoly L) (QField L) (sQPolyExt L i)

/-- Extended difference rate `D_i` in `QField L`. -/
def dQExt (L : ℕ) (i : ℕ) : QField L := algebraMap (QPoly L) (QField L) (dQPolyExt L i)

/-- Proposed normalization polynomial `Z_Q` in `(S, D)` coordinates. -/
def partitionPolyQ (L : ℕ) : QPoly L :=
  (∏ i : Fin L, MvPolynomial.X (αIdx i)) *
    ∏ p ∈ pairFinset L, (MvPolynomial.X (αIdx p.1) + MvPolynomial.X (αIdx p.2))

lemma sdToRateField_sQPolyExt (L : ℕ) (i : ℕ) :
    sdToRateField L (sQPolyExt L i) = sExt L i := by
  unfold sQPolyExt sExt
  split_ifs with h
  · exact sdToRateField_X_α L ⟨i - 1, by omega⟩
  · simp

lemma sdToRateField_dQPolyExt (L : ℕ) (i : ℕ) :
    sdToRateField L (dQPolyExt L i) = dExt L i := by
  unfold dQPolyExt dExt
  split_ifs with h
  · exact sdToRateField_X_β L ⟨i - 1, by omega⟩
  · simp

lemma sdToRateField_partitionPolyQ (L : ℕ) :
    sdToRateField L (partitionPolyQ L) =
      algebraMap (RatePoly L) (RateField L) (partitionPoly L) := by
  unfold partitionPolyQ partitionPoly
  simp only [map_mul, map_prod, map_add, sdToRateField_X_α, sFrac]

lemma sQPolyExt_zero (L : ℕ) : sQPolyExt L 0 = 0 := by simp [sQPolyExt]
lemma dQPolyExt_zero (L : ℕ) : dQPolyExt L 0 = 0 := by simp [dQPolyExt]
lemma sQExt_zero (L : ℕ) : sQExt L 0 = 0 := by simp [sQExt, sQPolyExt_zero]
lemma dQExt_zero (L : ℕ) : dQExt L 0 = 0 := by simp [dQExt, dQPolyExt_zero]

lemma coeff_sQPolyExt_αIdx (L : ℕ) (i : ℕ) (j : Fin L) :
    (sQPolyExt L i).coeff (Finsupp.single (αIdx j) 1) =
      if i = j.val + 1 then 1 else 0 := by
  unfold sQPolyExt
  split_ifs with h1 h2 h2
  · have heq : (⟨i - 1, by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
    rw [heq, MvPolynomial.coeff_X]
    simp
  · have hne : αIdx (⟨i - 1, by omega⟩ : Fin L) ≠ αIdx j := by
      intro h; have hv := congrArg Fin.val h; simp [αIdx] at hv; omega
    simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hne]
  · exfalso; have := j.isLt; omega
  · simp

lemma coeff_dQPolyExt_βIdx (L : ℕ) (i : ℕ) (j : Fin L) :
    (dQPolyExt L i).coeff (Finsupp.single (βIdx j) 1) =
      if i = j.val + 1 then 1 else 0 := by
  unfold dQPolyExt
  split_ifs with h1 h2 h2
  · have heq : (⟨i - 1, by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
    rw [heq, MvPolynomial.coeff_X]
    simp
  · have hne : βIdx (⟨i - 1, by omega⟩ : Fin L) ≠ βIdx j := by
      intro h; have hv := congrArg Fin.val h; simp [βIdx] at hv; omega
    simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hne]
  · exfalso; have := j.isLt; omega
  · simp

lemma tPolyQ_ne_zero (L : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ L) :
    tPolyQ L i j ≠ 0 := by
  intro h0
  let jFin : Fin L := ⟨j - 1, by omega⟩
  have h1 := congrArg (fun p => p.coeff (Finsupp.single (αIdx jFin) 1)) h0
  rw [tPolyQ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sQPolyExt_αIdx, coeff_sQPolyExt_αIdx,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  have hne : i ≠ jFin.val + 1 := by dsimp [jFin]; omega
  have heq : j = jFin.val + 1 := by dsimp [jFin]; omega
  simp [hne, heq] at h1

lemma sQExt_add_ne_zero (L : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ L) :
    sQExt L i + sQExt L j ≠ 0 := by
  intro h0
  apply tPolyQ_ne_zero L hij hj
  have h' : algebraMap (QPoly L) (QField L) (tPolyQ L i j) = 0 := by
    simpa [tPolyQ, sQExt, map_add] using h0
  exact (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h')

/-- Upper-triangular kernel `Ω^Q_{i,j}` over `QField L` in `(S, D)` coordinates. -/
def omegaQUpper (L : ℕ) (i j : ℕ) : QField L :=
  if i < j ∧ j ≤ L then
    (sQExt L i + sQExt L j)⁻¹ *
      (dQExt L i * (if i = 0 then 0 else omegaQUpper L (i - 1) j) +
       dQExt L j * (if i = j - 1 then 1 else omegaQUpper L i (j - 1)))
  else 0
termination_by i + j
decreasing_by
  · omega
  · omega

/-- Full skew-symmetric kernel `Ω^Q_{i,j}` over `QField L`. -/
def omegaQ (L : ℕ) (i j : ℕ) : QField L :=
  if i < j then omegaQUpper L i j
  else if j < i then - omegaQUpper L j i
  else 0

/-- Upper-triangular kernel with diagonal boundary `U^Q_{i,i} = 1` over `QField L`. -/
def omegaQU (L : ℕ) (i j : ℕ) : QField L :=
  if i = j then 1 else omegaQ L i j

lemma omegaQ_of_lt (L : ℕ) {i j : ℕ} (h : i < j) : omegaQ L i j = omegaQUpper L i j := by
  simp [omegaQ, h]

lemma omegaQ_diag (L : ℕ) (i : ℕ) : omegaQ L i i = 0 := by simp [omegaQ]

lemma omegaQU_diag (L : ℕ) (i : ℕ) : omegaQU L i i = 1 := by simp [omegaQU]

lemma omegaQU_of_lt (L : ℕ) {i j : ℕ} (h : i < j) : omegaQU L i j = omegaQ L i j := by
  have hne : i ≠ j := by omega
  simp [omegaQU, hne]

lemma omegaQ_recurrence (L : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ L) :
    (sQExt L i + sQExt L j) * omegaQ L i j =
      dQExt L i * omegaQ L (i - 1) j + dQExt L j * omegaQU L i (j - 1) := by
  rw [omegaQ_of_lt L hij]
  conv_lhs => rw [omegaQUpper]
  rw [ite_eq_left ⟨hij, hj⟩, ← mul_assoc, mul_inv_cancel₀ (sQExt_add_ne_zero L hij hj), one_mul]
  congr 1
  · by_cases hi : i = 0
    · subst hi; simp [dQExt_zero]
    · rw [ite_eq_right hi, omegaQ_of_lt L (by omega)]
  · by_cases he : i = j - 1
    · rw [ite_eq_left he, ← he, omegaQU_diag]
    · rw [ite_eq_right he, omegaQU_of_lt L (by omega), omegaQ_of_lt L (by omega)]

lemma sdFieldEmb_omegaQUpper (L : ℕ) (i j : ℕ) :
    sdFieldEmb L (omegaQUpper L i j) = omegaUpper L i j := by
  suffices h : ∀ n i j, i + j = n → sdFieldEmb L (omegaQUpper L i j) = omegaUpper L i j from
    h (i + j) i j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j hn
    conv_lhs => rw [omegaQUpper]
    conv_rhs => rw [omegaUpper]
    by_cases hcond : i < j ∧ j ≤ L
    · rw [ite_eq_left hcond, ite_eq_left hcond, map_mul, map_inv₀, map_add, map_add, map_mul, map_mul]
      have hs : ∀ k, sdFieldEmb L (sQExt L k) = sExt L k := fun k => by
        rw [sQExt, sdFieldEmb_algebraMap, sdToRateField_sQPolyExt]
      have hd : ∀ k, sdFieldEmb L (dQExt L k) = dExt L k := fun k => by
        rw [dQExt, sdFieldEmb_algebraMap, sdToRateField_dQPolyExt]
      rw [hs i, hs j, hd i, hd j]
      congr 2
      · by_cases hi : i = 0
        · simp [hi]
        · rw [ite_eq_right hi, ite_eq_right hi, ih (i - 1 + j) (by omega) (i - 1) j rfl]
      · by_cases he : i = j - 1
        · simp [he]
        · rw [ite_eq_right he, ite_eq_right he, ih (i + (j - 1)) (by omega) i (j - 1) rfl]
    · rw [ite_eq_right hcond, ite_eq_right hcond, map_zero]

lemma sdFieldEmb_omegaQ (L : ℕ) (i j : ℕ) :
    sdFieldEmb L (omegaQ L i j) = omega L i j := by
  unfold omegaQ omega
  split_ifs
  · exact sdFieldEmb_omegaQUpper L i j
  · rw [map_neg, sdFieldEmb_omegaQUpper L j i]
  · simp

lemma sdFieldEmb_pfaffian (L m : ℕ) (T : Fin (2 * m) → ℕ) :
    sdFieldEmb L (pfaffian m (fun u v => omegaQ L (T u) (T v))) =
      pfaffian m (fun u v => omega L (T u) (T v)) := by
  unfold pfaffian edgeProd
  simp only [map_sum, map_mul, map_prod, map_intCast, sdFieldEmb_omegaQ]

/-- Every entry `Ω^Q_{i,j}` has denominator a power of `partitionPolyQ L`. -/
lemma omegaQ_eq_div_partitionPolyQ_pow (L : ℕ) (i j : ℕ) :
    ∃ (P : QPoly L) (k : ℕ),
      omegaQ L i j =
        algebraMap (QPoly L) (QField L) P /
          algebraMap (QPoly L) (QField L) (partitionPolyQ L ^ k) := by
  have hdvd_Z : ∀ a b, a < b → b ≤ L → tPolyQ L a b ∣ partitionPolyQ L := by
    intro a b hab hb
    unfold partitionPolyQ tPolyQ
    by_cases ha : a = 0
    · subst ha
      rw [sQPolyExt_zero, zero_add]
      have hcond : 0 < b ∧ b ≤ L := ⟨by omega, hb⟩
      simp only [sQPolyExt, dite_eq_left hcond]
      exact dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨b - 1, by omega⟩ : Fin L))) _
    · have ha' : 0 < a ∧ a ≤ L := ⟨by omega, by omega⟩
      have hb' : 0 < b ∧ b ≤ L := ⟨by omega, hb⟩
      simp only [sQPolyExt, dite_eq_left ha', dite_eq_left hb']
      refine dvd_mul_of_dvd_right ?_ _
      let pPair : Fin L × Fin L := (⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩)
      have hpMem : pPair ∈ pairFinset L := by
        simp only [pairFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        show a - 1 < b - 1
        omega
      refine ⟨∏ p ∈ (pairFinset L).erase pPair,
        (MvPolynomial.X (αIdx p.1) + MvPolynomial.X (αIdx p.2)), ?_⟩
      exact (Finset.mul_prod_erase (pairFinset L)
        (fun p : Fin L × Fin L => MvPolynomial.X (αIdx p.1) + MvPolynomial.X (αIdx p.2)) hpMem).symm
  have hupper : ∀ n a b, a + b = n →
      ∃ (P : QPoly L) (k : ℕ),
        omegaQUpper L a b =
          algebraMap (QPoly L) (QField L) P /
            algebraMap (QPoly L) (QField L) (partitionPolyQ L ^ k) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hn
      by_cases hcond : a < b ∧ b ≤ L
      · obtain ⟨Q, hQ⟩ := hdvd_Z a b hcond.1 hcond.2
        have hdef : omegaQUpper L a b =
            (sQExt L a + sQExt L b)⁻¹ *
              (dQExt L a * (if a = 0 then 0 else omegaQUpper L (a - 1) b) +
               dQExt L b * (if a = b - 1 then 1 else omegaQUpper L a (b - 1))) := by
          conv_lhs => rw [omegaQUpper]
          rw [ite_eq_left hcond]
        rw [hdef]
        have hleft : ∃ P1 k1,
            (if a = 0 then (0 : QField L) else omegaQUpper L (a - 1) b) =
              algebraMap (QPoly L) (QField L) P1 /
                algebraMap (QPoly L) (QField L) (partitionPolyQ L ^ k1) := by
          by_cases ha : a = 0
          · exact ⟨0, 0, by simp [ha]⟩
          · rw [ite_eq_right ha]; exact ih (a - 1 + b) (by omega) (a - 1) b rfl
        have hright : ∃ P2 k2,
            (if a = b - 1 then (1 : QField L) else omegaQUpper L a (b - 1)) =
              algebraMap (QPoly L) (QField L) P2 /
                algebraMap (QPoly L) (QField L) (partitionPolyQ L ^ k2) := by
          by_cases he : a = b - 1
          · exact ⟨1, 0, by simp [he]⟩
          · rw [ite_eq_right he]; exact ih (a + (b - 1)) (by omega) a (b - 1) rfl
        obtain ⟨P1, k1, hP1⟩ := hleft
        obtain ⟨P2, k2, hP2⟩ := hright
        rw [hP1, hP2]
        have hZne : algebraMap (QPoly L) (QField L) (partitionPolyQ L) ≠ 0 := by
          intro hZ0
          have hZpoly : partitionPolyQ L = 0 :=
            (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using hZ0)
          have hZne_poly : partitionPolyQ L ≠ 0 := by
            unfold partitionPolyQ
            refine mul_ne_zero ?_ ?_
            · rw [Finset.prod_ne_zero_iff]
              intro r _
              exact MvPolynomial.X_ne_zero _
            · rw [Finset.prod_ne_zero_iff]
              intro p hp
              have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
              have ht := tPolyQ_ne_zero L (show p.1.val + 1 < p.2.val + 1 by omega)
                (by have := p.2.isLt; omega)
              have heq : tPolyQ L (p.1.val + 1) (p.2.val + 1) =
                  MvPolynomial.X (αIdx p.1) + MvPolynomial.X (αIdx p.2) := by
                have h1 : 0 < p.1.val + 1 ∧ p.1.val + 1 ≤ L := ⟨by omega, by omega⟩
                have h2 : 0 < p.2.val + 1 ∧ p.2.val + 1 ≤ L := ⟨by omega, by omega⟩
                simp [tPolyQ, sQPolyExt, h1, h2]
              rwa [← heq]
          exact hZne_poly hZpoly
        have hinv' : (sQExt L a + sQExt L b)⁻¹ =
            algebraMap (QPoly L) (QField L) Q / algebraMap (QPoly L) (QField L) (partitionPolyQ L) := by
          have ht : sQExt L a + sQExt L b = algebraMap (QPoly L) (QField L) (tPolyQ L a b) := by
            simp [tPolyQ, sQExt]
          have htne : algebraMap (QPoly L) (QField L) (tPolyQ L a b) ≠ 0 := by
            rw [← ht]; exact sQExt_add_ne_zero L hcond.1 hcond.2
          rw [ht, eq_div_iff hZne]
          apply mul_left_cancel₀ htne
          rw [← mul_assoc, mul_inv_cancel₀ htne, one_mul, ← map_mul, ← hQ]
        refine ⟨Q * (dQPolyExt L a * P1 * partitionPolyQ L ^ k2 +
          dQPolyExt L b * P2 * partitionPolyQ L ^ k1), k1 + k2 + 1, ?_⟩
        rw [hinv']
        simp only [dQExt, map_mul, map_add, map_pow, pow_add, pow_one]
        field_simp [hZne]
      · refine ⟨0, 0, ?_⟩
        conv_lhs => rw [omegaQUpper]
        simp [hcond]
  unfold omegaQ
  split_ifs
  · exact hupper (i + j) i j rfl
  · obtain ⟨P, k, hP⟩ := hupper (j + i) j i rfl
    exact ⟨-P, k, by rw [hP, map_neg, neg_div]⟩
  · exact ⟨0, 0, by simp⟩

lemma pfaffian_omegaQ_eq_div_partitionPolyQ_pow (L m : ℕ) (T : Fin (2 * m) → ℕ) :
    ∃ (P : QPoly L) (k : ℕ),
      pfaffian m (fun u v => omegaQ L (T u) (T v)) =
        algebraMap (QPoly L) (QField L) P /
          algebraMap (QPoly L) (QField L) (partitionPolyQ L ^ k) := by
  let S : Subring (QField L) :=
    { carrier := { x | ∃ (P : QPoly L) (k : ℕ),
        x = algebraMap (QPoly L) (QField L) P /
          algebraMap (QPoly L) (QField L) (partitionPolyQ L ^ k) }
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro a b ⟨P1, k1, rfl⟩ ⟨P2, k2, rfl⟩
        refine ⟨P1 * partitionPolyQ L ^ k2 + P2 * partitionPolyQ L ^ k1, k1 + k2, ?_⟩
        have hZne : algebraMap (QPoly L) (QField L) (partitionPolyQ L) ≠ 0 := by
          intro h0
          have hZpoly : partitionPolyQ L = 0 :=
            (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h0)
          unfold partitionPolyQ at hZpoly
          rcases mul_eq_zero.mp hZpoly with h1 | h2
          · rw [Finset.prod_eq_zero_iff] at h1
            obtain ⟨r, _, hr⟩ := h1; exact MvPolynomial.X_ne_zero _ hr
          · rw [Finset.prod_eq_zero_iff] at h2
            obtain ⟨p, hp, hpeq⟩ := h2
            have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            have ht := tPolyQ_ne_zero L (show p.1.val + 1 < p.2.val + 1 by omega)
              (by have := p.2.isLt; omega)
            have heq : tPolyQ L (p.1.val + 1) (p.2.val + 1) =
                MvPolynomial.X (αIdx p.1) + MvPolynomial.X (αIdx p.2) := by
              have h1' : 0 < p.1.val + 1 ∧ p.1.val + 1 ≤ L := ⟨by omega, by omega⟩
              have h2' : 0 < p.2.val + 1 ∧ p.2.val + 1 ≤ L := ⟨by omega, by omega⟩
              simp [tPolyQ, sQPolyExt, h1', h2']
            exact ht (heq.trans hpeq)
        simp only [map_add, map_mul, map_pow, pow_add]
        field_simp [hZne]
      neg_mem' := by
        rintro a ⟨P, k, rfl⟩
        exact ⟨-P, k, by simp [neg_div]⟩
      mul_mem' := by
        rintro a b ⟨P1, k1, rfl⟩ ⟨P2, k2, rfl⟩
        refine ⟨P1 * P2, k1 + k2, ?_⟩
        simp only [map_mul, map_pow, pow_add]
        ring }
  change pfaffian m (fun u v => omegaQ L (T u) (T v)) ∈ S
  unfold pfaffian edgeProd
  refine S.sum_mem ?_
  intro σ _
  refine S.mul_mem (intCast_mem S _) ?_
  refine S.prod_mem ?_
  intro k _
  exact omegaQ_eq_div_partitionPolyQ_pow L _ _

-- ============================================================================
-- 5. Hyperplane Reduction `π_{p,q}` and Localization Subring `V_{p,q}`
-- ============================================================================

/-- Hyperplane reduction endomorphism `π_{p,q} : QPoly L →+* QPoly L` sending
`S_q ↦ -S_p` (and `S_k ↦ 0` when `p = 0, q = k`). -/
def piHyp (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) : QPoly L →+* QPoly L :=
  substVar (αIdx ⟨q - 1, by omega⟩) (- sQPolyExt L p)

lemma piHyp_self_c (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) :
    piHyp L p q ⟨by omega, hq⟩ (- sQPolyExt L p) = - sQPolyExt L p := by
  unfold piHyp sQPolyExt
  by_cases hp : 0 < p ∧ p ≤ L
  · rw [dite_eq_left hp, map_neg, substVar_X]
    have hne : αIdx (⟨p - 1, by omega⟩ : Fin L) ≠ αIdx ⟨q - 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp [αIdx] at hv; omega
    rw [ite_eq_right hne]
  · rw [dite_eq_right hp, neg_zero, map_zero]

lemma tPolyQ_eq_X_sub (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) :
    tPolyQ L p q = MvPolynomial.X (αIdx ⟨q - 1, by omega⟩) - (- sQPolyExt L p) := by
  unfold tPolyQ
  have hq' : 0 < q ∧ q ≤ L := ⟨by omega, hq⟩
  have hsq : sQPolyExt L q = MvPolynomial.X (αIdx ⟨q - 1, by omega⟩) := by
    simp [sQPolyExt, hq']
  rw [hsq]; ring

lemma piHyp_idem (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) (P : QPoly L) :
    piHyp L p q ⟨by omega, hq⟩ (piHyp L p q ⟨by omega, hq⟩ P) =
      piHyp L p q ⟨by omega, hq⟩ P :=
  substVar_idem _ _ (piHyp_self_c L p q hpq hq) P

lemma piHyp_eq_zero_iff_dvd (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) (P : QPoly L) :
    piHyp L p q ⟨by omega, hq⟩ P = 0 ↔ tPolyQ L p q ∣ P := by
  rw [tPolyQ_eq_X_sub L p q hpq hq]
  exact substVar_eq_zero_iff_dvd _ _ (piHyp_self_c L p q hpq hq) P

/-- Every linear factor `t_{p,q} = S_p + S_q` (`0 ≤ p < q ≤ L`) is prime in `QPoly L`. -/
theorem prime_tPolyQ (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) :
    Prime (tPolyQ L p q) := by
  rw [tPolyQ_eq_X_sub L p q hpq hq]
  refine prime_X_sub_of_substVar _ _ (piHyp_self_c L p q hpq hq) ?_
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_sQPolyExt_αIdx]
  have hne : p ≠ (⟨q - 1, by omega⟩ : Fin L).val + 1 := by dsimp; omega
  simp [hne]

lemma piHyp_sQPolyExt (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) (i : ℕ) :
    piHyp L p q ⟨by omega, hq⟩ (sQPolyExt L i) =
      if i = q then - sQPolyExt L p else sQPolyExt L i := by
  unfold piHyp sQPolyExt
  by_cases hi : 0 < i ∧ i ≤ L
  · rw [dite_eq_left hi, substVar_X]
    by_cases hiq : i = q
    · have hidx : (⟨i - 1, by omega⟩ : Fin L) = ⟨q - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ite_eq_left hiq, hidx, ite_eq_left rfl]
    · have hne : αIdx (⟨i - 1, by omega⟩ : Fin L) ≠ αIdx ⟨q - 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; simp [αIdx] at hv; omega
      rw [ite_eq_right hiq, ite_eq_right hne]
  · rw [dite_eq_right hi, map_zero]
    have hiq : i ≠ q := by omega
    rw [ite_eq_right hiq]

lemma piHyp_dQPolyExt (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) (i : ℕ) :
    piHyp L p q ⟨by omega, hq⟩ (dQPolyExt L i) = dQPolyExt L i := by
  unfold piHyp dQPolyExt
  by_cases hi : 0 < i ∧ i ≤ L
  · rw [dite_eq_left hi, substVar_X, ite_eq_right (αIdx_ne_βIdx _ _).symm]
  · rw [dite_eq_right hi, map_zero]

/-- Distinct hyperplane factors `t_{i,j}` do not vanish under `π_{p,q}` when `(i, j) ≠ (p, q)`. -/
lemma piHyp_tPolyQ_ne_zero (L p q : ℕ) (hpq : p < q) (hq : q ≤ L)
    {i j : ℕ} (hij : i < j) (hj : j ≤ L) (hne : (i, j) ≠ (p, q)) :
    piHyp L p q ⟨by omega, hq⟩ (tPolyQ L i j) ≠ 0 := by
  rw [tPolyQ, map_add, piHyp_sQPolyExt L p q hpq hq i, piHyp_sQPolyExt L p q hpq hq j]
  intro h0
  by_cases hjq : j = q
  · subst hjq
    have hiq : i ≠ j := by omega
    have hip : i ≠ p := fun h => hne (Prod.ext h rfl)
    rw [ite_eq_right hiq, ite_eq_left rfl] at h0
    by_cases hi0 : i = 0
    · subst hi0
      rw [sQPolyExt_zero, zero_add] at h0
      let pFin : Fin L := ⟨p - 1, by omega⟩
      have h1 := congrArg (fun p => p.coeff (Finsupp.single (αIdx pFin) 1)) h0
      rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_sQPolyExt_αIdx, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
      have hpval : p = pFin.val + 1 := by dsimp [pFin]; omega
      simp [hpval] at h1
    · let iFin : Fin L := ⟨i - 1, by omega⟩
      have h1 := congrArg (fun p => p.coeff (Finsupp.single (αIdx iFin) 1)) h0
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
        coeff_sQPolyExt_αIdx, coeff_sQPolyExt_αIdx, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
      have hival : i = iFin.val + 1 := by dsimp [iFin]; omega
      have hpval : p ≠ iFin.val + 1 := by dsimp [iFin]; omega
      simp [hival, hpval] at h1
  · rw [ite_eq_right hjq] at h0
    let jFin : Fin L := ⟨j - 1, by omega⟩
    have h1 := congrArg (fun p => p.coeff (Finsupp.single (αIdx jFin) 1)) h0
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    by_cases hiq : i = q
    · rw [ite_eq_left hiq, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_sQPolyExt_αIdx, coeff_sQPolyExt_αIdx] at h1
      have hpval : p ≠ jFin.val + 1 := by dsimp [jFin]; omega
      have hjval : j = jFin.val + 1 := by dsimp [jFin]; omega
      simp [hpval, hjval] at h1
    · rw [ite_eq_right hiq, coeff_sQPolyExt_αIdx, coeff_sQPolyExt_αIdx] at h1
      have hival : i ≠ jFin.val + 1 := by dsimp [jFin]; omega
      have hjval : j = jFin.val + 1 := by dsimp [jFin]; omega
      simp [hival, hjval] at h1

/-- Subring `V_{p,q} ⊆ QField L` of rational functions regular on the hyperplane `t_{p,q} = 0`. -/
def regSubring (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) : Subring (QField L) where
  carrier :=
    { x : QField L | ∃ (num den : QPoly L),
        piHyp L p q hq den ≠ 0 ∧
        x = algebraMap (QPoly L) (QField L) num / algebraMap (QPoly L) (QField L) den }
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨n1, d1, hd1, rfl⟩ ⟨n2, d2, hd2, rfl⟩
    have h1 : algebraMap (QPoly L) (QField L) d1 ≠ 0 := by
      intro h; apply hd1
      have : d1 = 0 := (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
      simp [this]
    have h2 : algebraMap (QPoly L) (QField L) d2 ≠ 0 := by
      intro h; apply hd2
      have : d2 = 0 := (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
      simp [this]
    refine ⟨n1 * d2 + n2 * d1, d1 * d2, by rw [map_mul]; exact mul_ne_zero hd1 hd2, ?_⟩
    simp only [map_add, map_mul]
    field_simp [h1, h2]
  neg_mem' := by
    rintro a ⟨n, d, hd, rfl⟩
    exact ⟨-n, d, hd, by simp [neg_div]⟩
  mul_mem' := by
    rintro a b ⟨n1, d1, hd1, rfl⟩ ⟨n2, d2, hd2, rfl⟩
    refine ⟨n1 * n2, d1 * d2, by rw [map_mul]; exact mul_ne_zero hd1 hd2, ?_⟩
    simp only [map_mul]
    ring

lemma algebraMap_mem_regSubring (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) (P : QPoly L) :
    algebraMap (QPoly L) (QField L) P ∈ regSubring L p q hq :=
  ⟨P, 1, by simp, by simp⟩

lemma inv_algebraMap_mem_regSubring (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) (P : QPoly L)
    (hP : piHyp L p q hq P ≠ 0) :
    (algebraMap (QPoly L) (QField L) P)⁻¹ ∈ regSubring L p q hq :=
  ⟨1, P, hP, by rw [map_one, one_div]⟩

/-- Reduction value `redVal x ∈ QField L` for `x ∈ V_{p,q}` (totalized to `0` outside `V_{p,q}`). -/
def redVal (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) (x : QField L) : QField L :=
  open Classical in
  if hx : x ∈ regSubring L p q hq then
    let num := Classical.choose hx
    let den := Classical.choose (Classical.choose_spec hx)
    algebraMap (QPoly L) (QField L) (piHyp L p q hq num) /
      algebraMap (QPoly L) (QField L) (piHyp L p q hq den)
  else 0

lemma redVal_eq_div (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) {x : QField L}
    (num den : QPoly L) (hden : piHyp L p q hq den ≠ 0)
    (hx : x = algebraMap (QPoly L) (QField L) num / algebraMap (QPoly L) (QField L) den) :
    redVal L p q hq x =
      algebraMap (QPoly L) (QField L) (piHyp L p q hq num) /
        algebraMap (QPoly L) (QField L) (piHyp L p q hq den) := by
  have hmem : x ∈ regSubring L p q hq := ⟨num, den, hden, hx⟩
  unfold redVal
  rw [dite_eq_left hmem]
  set n0 := Classical.choose hmem
  set d0 := Classical.choose (Classical.choose_spec hmem)
  have hd0 : piHyp L p q hq d0 ≠ 0 := (Classical.choose_spec (Classical.choose_spec hmem)).1
  have hx0 : x = algebraMap (QPoly L) (QField L) n0 / algebraMap (QPoly L) (QField L) d0 :=
    (Classical.choose_spec (Classical.choose_spec hmem)).2
  have hne_d0 : algebraMap (QPoly L) (QField L) d0 ≠ 0 := by
    intro h; apply hd0
    have : d0 = 0 := (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
    simp [this]
  have hne_den : algebraMap (QPoly L) (QField L) den ≠ 0 := by
    intro h; apply hden
    have : den = 0 := (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
    simp [this]
  have hcross_field : algebraMap (QPoly L) (QField L) (n0 * den) =
      algebraMap (QPoly L) (QField L) (num * d0) := by
    rw [map_mul, map_mul]
    have hdiv : algebraMap (QPoly L) (QField L) n0 / algebraMap (QPoly L) (QField L) d0 =
        algebraMap (QPoly L) (QField L) num / algebraMap (QPoly L) (QField L) den :=
      hx0.symm.trans hx
    exact (div_eq_div_iff hne_d0 hne_den).mp hdiv
  have hcross : n0 * den = num * d0 :=
    IsFractionRing.injective (QPoly L) (QField L) hcross_field
  have hpi : piHyp L p q hq n0 * piHyp L p q hq den =
      piHyp L p q hq num * piHyp L p q hq d0 := by
    rw [← map_mul, ← map_mul, hcross]
  have hpi_d0 : algebraMap (QPoly L) (QField L) (piHyp L p q hq d0) ≠ 0 := by
    intro h; apply hd0
    exact (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
  have hpi_den : algebraMap (QPoly L) (QField L) (piHyp L p q hq den) ≠ 0 := by
    intro h; apply hden
    exact (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
  rw [div_eq_div_iff hpi_d0 hpi_den]
  change algebraMap (QPoly L) (QField L) (piHyp L p q hq n0) *
      algebraMap (QPoly L) (QField L) (piHyp L p q hq den) =
    algebraMap (QPoly L) (QField L) (piHyp L p q hq num) *
      algebraMap (QPoly L) (QField L) (piHyp L p q hq d0)
  rw [← map_mul (algebraMap (QPoly L) (QField L)),
    ← map_mul (algebraMap (QPoly L) (QField L)), hpi]

lemma redVal_algebraMap (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) (P : QPoly L) :
    redVal L p q hq (algebraMap (QPoly L) (QField L) P) =
      algebraMap (QPoly L) (QField L) (piHyp L p q hq P) := by
  rw [redVal_eq_div L p q hq P 1 (by simp) (by simp)]
  simp

lemma redVal_zero (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) : redVal L p q hq 0 = 0 := by
  simpa using redVal_algebraMap L p q hq 0

lemma redVal_one (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) : redVal L p q hq 1 = 1 := by
  simpa using redVal_algebraMap L p q hq 1

lemma redVal_add (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) {x y : QField L}
    (hx : x ∈ regSubring L p q hq) (hy : y ∈ regSubring L p q hq) :
    redVal L p q hq (x + y) = redVal L p q hq x + redVal L p q hq y := by
  rcases hx with ⟨n1, d1, hd1, rfl⟩
  rcases hy with ⟨n2, d2, hd2, rfl⟩
  have h1 : algebraMap (QPoly L) (QField L) d1 ≠ 0 := fun h => hd1 <| by
    have : d1 = 0 := (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
    simp [this]
  have h2 : algebraMap (QPoly L) (QField L) d2 ≠ 0 := fun h => hd2 <| by
    have : d2 = 0 := (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
    simp [this]
  have hpi1 : algebraMap (QPoly L) (QField L) (piHyp L p q hq d1) ≠ 0 := fun h => hd1 <|
    (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
  have hpi2 : algebraMap (QPoly L) (QField L) (piHyp L p q hq d2) ≠ 0 := fun h => hd2 <|
    (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
  rw [redVal_eq_div L p q hq n1 d1 hd1 rfl, redVal_eq_div L p q hq n2 d2 hd2 rfl]
  rw [redVal_eq_div L p q hq (n1 * d2 + n2 * d1) (d1 * d2)
    (by rw [map_mul]; exact mul_ne_zero hd1 hd2) (by simp only [map_add, map_mul]; field_simp [h1, h2])]
  simp only [map_add, map_mul]
  field_simp [hpi1, hpi2]

lemma redVal_mul (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) {x y : QField L}
    (hx : x ∈ regSubring L p q hq) (hy : y ∈ regSubring L p q hq) :
    redVal L p q hq (x * y) = redVal L p q hq x * redVal L p q hq y := by
  rcases hx with ⟨n1, d1, hd1, rfl⟩
  rcases hy with ⟨n2, d2, hd2, rfl⟩
  rw [redVal_eq_div L p q hq n1 d1 hd1 rfl, redVal_eq_div L p q hq n2 d2 hd2 rfl]
  rw [redVal_eq_div L p q hq (n1 * n2) (d1 * d2)
    (by rw [map_mul]; exact mul_ne_zero hd1 hd2) (by simp only [map_mul]; ring)]
  simp only [map_mul]
  ring

lemma redVal_sub (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) {x y : QField L}
    (hx : x ∈ regSubring L p q hq) (hy : y ∈ regSubring L p q hq) :
    redVal L p q hq (x - y) = redVal L p q hq x - redVal L p q hq y := by
  have hneg1 : redVal L p q hq (-1) = -1 := by
    have h := redVal_algebraMap L p q hq (-1)
    simpa using h
  have hneg : redVal L p q hq (-y) = - redVal L p q hq y := by
    have := redVal_mul L p q hq (algebraMap_mem_regSubring L p q hq (-1)) hy
    rw [map_neg, map_one, neg_one_mul, hneg1, neg_one_mul] at this
    exact this
  rw [sub_eq_add_neg, redVal_add L p q hq hx ((regSubring L p q hq).neg_mem hy), hneg,
    sub_eq_add_neg]

lemma redVal_mem_regSubring (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) {x : QField L}
    (hx : x ∈ regSubring L p q ⟨by omega, hq⟩) :
    redVal L p q ⟨by omega, hq⟩ x ∈ regSubring L p q ⟨by omega, hq⟩ := by
  rcases hx with ⟨n, d, hd, rfl⟩
  rw [redVal_eq_div L p q ⟨by omega, hq⟩ n d hd rfl]
  exact ⟨piHyp L p q ⟨by omega, hq⟩ n, piHyp L p q ⟨by omega, hq⟩ d,
    by rw [piHyp_idem L p q hpq hq]; exact hd, rfl⟩

lemma redVal_idem (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) {x : QField L}
    (hx : x ∈ regSubring L p q ⟨by omega, hq⟩) :
    redVal L p q ⟨by omega, hq⟩ (redVal L p q ⟨by omega, hq⟩ x) =
      redVal L p q ⟨by omega, hq⟩ x := by
  rcases hx with ⟨n, d, hd, rfl⟩
  rw [redVal_eq_div L p q ⟨by omega, hq⟩ n d hd rfl]
  rw [redVal_eq_div L p q ⟨by omega, hq⟩ (piHyp L p q ⟨by omega, hq⟩ n)
    (piHyp L p q ⟨by omega, hq⟩ d) (by rw [piHyp_idem L p q hpq hq]; exact hd) rfl]
  rw [piHyp_idem L p q hpq hq, piHyp_idem L p q hpq hq]

lemma div_t_mem_regSubring_of_redVal_eq_zero (L p q : ℕ) (hpq : p < q) (hq : q ≤ L)
    {x : QField L} (hx : x ∈ regSubring L p q ⟨by omega, hq⟩)
    (h0 : redVal L p q ⟨by omega, hq⟩ x = 0) :
    x / algebraMap (QPoly L) (QField L) (tPolyQ L p q) ∈ regSubring L p q ⟨by omega, hq⟩ := by
  rcases hx with ⟨n, d, hd, rfl⟩
  rw [redVal_eq_div L p q ⟨by omega, hq⟩ n d hd rfl] at h0
  have hpi_d : algebraMap (QPoly L) (QField L) (piHyp L p q ⟨by omega, hq⟩ d) ≠ 0 := fun h =>
    hd ((IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h))
  have hpi_n : piHyp L p q ⟨by omega, hq⟩ n = 0 := by
    have hnum0 : algebraMap (QPoly L) (QField L) (piHyp L p q ⟨by omega, hq⟩ n) = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right hpi_d
    exact (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using hnum0)
  obtain ⟨n', hn'⟩ := (piHyp_eq_zero_iff_dvd L p q hpq hq n).mp hpi_n
  have htne : algebraMap (QPoly L) (QField L) (tPolyQ L p q) ≠ 0 := by
    intro h
    exact tPolyQ_ne_zero L hpq hq ((IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h))
  refine ⟨n', d, hd, ?_⟩
  rw [hn', map_mul]
  field_simp [htne]

/-- Elements of the coefficient subfield `im(π_{p,q}) ⊆ V_{p,q}` fixed by reduction `redVal`. -/
def FixedByRed (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) (x : QField L) : Prop :=
  x ∈ regSubring L p q hq ∧ redVal L p q hq x = x

lemma fixedByRed_zero (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) : FixedByRed L p q hq 0 :=
  ⟨(regSubring L p q hq).zero_mem, redVal_zero L p q hq⟩

lemma fixedByRed_one (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) : FixedByRed L p q hq 1 :=
  ⟨(regSubring L p q hq).one_mem, redVal_one L p q hq⟩

lemma fixedByRed_redVal (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) {x : QField L}
    (hx : x ∈ regSubring L p q ⟨by omega, hq⟩) :
    FixedByRed L p q ⟨by omega, hq⟩ (redVal L p q ⟨by omega, hq⟩ x) :=
  ⟨redVal_mem_regSubring L p q hpq hq hx, redVal_idem L p q hpq hq hx⟩

lemma fixedByRed_add (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) {x y : QField L}
    (hx : FixedByRed L p q hq x) (hy : FixedByRed L p q hq y) :
    FixedByRed L p q hq (x + y) :=
  ⟨(regSubring L p q hq).add_mem hx.1 hy.1,
   by rw [redVal_add L p q hq hx.1 hy.1, hx.2, hy.2]⟩

lemma fixedByRed_sub (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) {x y : QField L}
    (hx : FixedByRed L p q hq x) (hy : FixedByRed L p q hq y) :
    FixedByRed L p q hq (x - y) :=
  ⟨(regSubring L p q hq).sub_mem hx.1 hy.1,
   by rw [redVal_sub L p q hq hx.1 hy.1, hx.2, hy.2]⟩

lemma fixedByRed_mul (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) {x y : QField L}
    (hx : FixedByRed L p q hq x) (hy : FixedByRed L p q hq y) :
    FixedByRed L p q hq (x * y) :=
  ⟨(regSubring L p q hq).mul_mem hx.1 hy.1,
   by rw [redVal_mul L p q hq hx.1 hy.1, hx.2, hy.2]⟩

lemma fixedByRed_inv (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) {x : QField L}
    (hx : FixedByRed L p q hq x) (hne : x ≠ 0) :
    FixedByRed L p q hq x⁻¹ := by
  rcases hx.1 with ⟨n, d, hd, hxeq⟩
  have hpi_n : piHyp L p q hq n ≠ 0 := by
    intro h0
    apply hne
    rw [← hx.2, redVal_eq_div L p q hq n d hd hxeq, h0, map_zero, zero_div]
  have hinv_mem : x⁻¹ ∈ regSubring L p q hq :=
    ⟨d, n, hpi_n, by rw [hxeq, inv_div]⟩
  refine ⟨hinv_mem, ?_⟩
  have hmul : redVal L p q hq x⁻¹ * x = 1 := by
    have h1 : redVal L p q hq x⁻¹ * redVal L p q hq x = 1 := by
      rw [← redVal_mul L p q hq hinv_mem ⟨n, d, hd, hxeq⟩, inv_mul_cancel₀ hne, redVal_one]
    rwa [hx.2] at h1
  exact eq_inv_of_mul_eq_one_left hmul

lemma fixedByRed_div (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) {x y : QField L}
    (hx : FixedByRed L p q hq x) (hy : FixedByRed L p q hq y) (hne : y ≠ 0) :
    FixedByRed L p q hq (x / y) := by
  rw [div_eq_mul_inv]
  exact fixedByRed_mul L p q hq hx (fixedByRed_inv L p q hq hy hne)

-- ============================================================================
-- 6. Simple Poles of `Ω^Q`, Residue Matrix `B`, and Rank-2 Wedge Formulas
-- ============================================================================

/-- Reduced sum rates `s_bar_i = redVal (S_i)` on the hyperplane `t_{p,q} = 0`. -/
def sBar (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) (i : ℕ) : QField L :=
  algebraMap (QPoly L) (QField L) (piHyp L p q hq (sQPolyExt L i))

/-- Reduced difference rates `d_bar_i = D_i` on the hyperplane `t_{p,q} = 0`. -/
def dBar (L : ℕ) (i : ℕ) : QField L := dQExt L i

lemma fixedByRed_sBar (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) (i : ℕ) :
    FixedByRed L p q ⟨by omega, hq⟩ (sBar L p q ⟨by omega, hq⟩ i) := by
  have h := fixedByRed_redVal L p q hpq hq (algebraMap_mem_regSubring L p q ⟨by omega, hq⟩ (sQPolyExt L i))
  simpa [sBar, redVal_algebraMap] using h

lemma fixedByRed_dBar (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) (i : ℕ) :
    FixedByRed L p q ⟨by omega, hq⟩ (dBar L i) := by
  have h := fixedByRed_redVal L p q hpq hq (algebraMap_mem_regSubring L p q ⟨by omega, hq⟩ (dQPolyExt L i))
  simpa [dBar, dQExt, redVal_algebraMap, piHyp_dQPolyExt L p q hpq hq i] using h

lemma sBar_add_ne_zero (L p q : ℕ) (hpq : p < q) (hq : q ≤ L)
    {i j : ℕ} (hij : i < j) (hj : j ≤ L) (hne : (i, j) ≠ (p, q)) :
    sBar L p q ⟨by omega, hq⟩ i + sBar L p q ⟨by omega, hq⟩ j ≠ 0 := by
  intro h0
  apply piHyp_tPolyQ_ne_zero L p q hpq hq hij hj hne
  have h1 : algebraMap (QPoly L) (QField L) (piHyp L p q ⟨by omega, hq⟩ (tPolyQ L i j)) = 0 := by
    simpa [sBar, tPolyQ, map_add] using h0
  exact (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h1)

/-- Entries of `Ω^Q` outside the upper-right quadrant `p ≤ i ∧ q ≤ j` are regular on `t_{p,q} = 0`. -/
lemma omegaQ_mem_regSubring_of_not_ge (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) :
    ∀ (i j : ℕ), i < j → j ≤ L → ¬ (p ≤ i ∧ q ≤ j) →
      omegaQ L i j ∈ regSubring L p q ⟨by omega, hq⟩ := by
  suffices h : ∀ n i j, i + j = n → i < j → j ≤ L → ¬ (p ≤ i ∧ q ≤ j) →
      omegaQ L i j ∈ regSubring L p q ⟨by omega, hq⟩ from
    fun i j hij hj hnot => h (i + j) i j rfl hij hj hnot
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j hn hij hj hnot
    have hne : (i, j) ≠ (p, q) := by
      intro h; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; exact hnot ⟨le_rfl, le_rfl⟩
    have hrec := omegaQ_recurrence L hij hj
    have hts : sQExt L i + sQExt L j = algebraMap (QPoly L) (QField L) (tPolyQ L i j) := by
      simp [sQExt, tPolyQ]
    have hinv : (sQExt L i + sQExt L j)⁻¹ ∈ regSubring L p q ⟨by omega, hq⟩ := by
      rw [hts]
      exact inv_algebraMap_mem_regSubring L p q ⟨by omega, hq⟩ (tPolyQ L i j)
        (piHyp_tPolyQ_ne_zero L p q hpq hq hij hj hne)
    have hEq : omegaQ L i j =
        (sQExt L i + sQExt L j)⁻¹ *
          (dQExt L i * omegaQ L (i - 1) j + dQExt L j * omegaQU L i (j - 1)) := by
      rw [← hrec, ← mul_assoc, inv_mul_cancel₀ (sQExt_add_ne_zero L hij hj), one_mul]
    rw [hEq]
    refine (regSubring L p q ⟨by omega, hq⟩).mul_mem hinv
      ((regSubring L p q ⟨by omega, hq⟩).add_mem ?_ ?_)
    · by_cases hi : i = 0
      · subst hi; rw [dQExt_zero, zero_mul]; exact (regSubring L p q ⟨by omega, hq⟩).zero_mem
      · refine (regSubring L p q ⟨by omega, hq⟩).mul_mem
          (algebraMap_mem_regSubring L p q ⟨by omega, hq⟩ _) ?_
        exact ih (i - 1 + j) (by omega) (i - 1) j rfl (by omega) hj (by omega)
    · refine (regSubring L p q ⟨by omega, hq⟩).mul_mem
        (algebraMap_mem_regSubring L p q ⟨by omega, hq⟩ _) ?_
      by_cases he : i = j - 1
      · rw [← he, omegaQU_diag]; exact (regSubring L p q ⟨by omega, hq⟩).one_mem
      · rw [omegaQU_of_lt L (by omega)]
        exact ih (i + (j - 1)) (by omega) i (j - 1) rfl (by omega) (by omega) (by omega)

/-- Every entry `Ω^Q_{i,j}` has at most a simple pole on `t_{p,q} = 0`:
`t_{p,q} * Ω^Q_{i,j} ∈ V_{p,q}`. -/
theorem t_mul_omegaQ_mem_regSubring (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) :
    ∀ (i j : ℕ), i < j → j ≤ L →
      algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L i j ∈
        regSubring L p q ⟨by omega, hq⟩ := by
  suffices h : ∀ n i j, i + j = n → i < j → j ≤ L →
      algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L i j ∈
        regSubring L p q ⟨by omega, hq⟩ from
    fun i j hij hj => h (i + j) i j rfl hij hj
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j hn hij hj
    by_cases hmatch : (i, j) = (p, q)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hmatch
      have hts : algebraMap (QPoly L) (QField L) (tPolyQ L i j) = sQExt L i + sQExt L j := by
        simp [tPolyQ, sQExt]
      rw [hts, omegaQ_recurrence L hij hj]
      refine (regSubring L i j ⟨by omega, hq⟩).add_mem ?_ ?_
      · by_cases hi : i = 0
        · subst hi; rw [dQExt_zero, zero_mul]; exact (regSubring L 0 j ⟨by omega, hq⟩).zero_mem
        · exact (regSubring L i j ⟨by omega, hq⟩).mul_mem
            (algebraMap_mem_regSubring L i j ⟨by omega, hq⟩ _)
            (omegaQ_mem_regSubring_of_not_ge L i j hpq hq (i - 1) j (by omega) hj (by omega))
      · refine (regSubring L i j ⟨by omega, hq⟩).mul_mem
          (algebraMap_mem_regSubring L i j ⟨by omega, hq⟩ _) ?_
        by_cases he : i = j - 1
        · rw [← he, omegaQU_diag]; exact (regSubring L i j ⟨by omega, hq⟩).one_mem
        · rw [omegaQU_of_lt L (by omega)]
          exact omegaQ_mem_regSubring_of_not_ge L i j hpq hq i (j - 1) (by omega) (by omega)
            (by omega)
    · have hts : sQExt L i + sQExt L j = algebraMap (QPoly L) (QField L) (tPolyQ L i j) := by
        simp [sQExt, tPolyQ]
      have hinv : (sQExt L i + sQExt L j)⁻¹ ∈ regSubring L p q ⟨by omega, hq⟩ := by
        rw [hts]
        exact inv_algebraMap_mem_regSubring L p q ⟨by omega, hq⟩ (tPolyQ L i j)
          (piHyp_tPolyQ_ne_zero L p q hpq hq hij hj hmatch)
      have hrec := omegaQ_recurrence L hij hj
      have hEq :
          algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L i j =
          (sQExt L i + sQExt L j)⁻¹ *
            (dQExt L i * (algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L (i - 1) j) +
             dQExt L j * (algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQU L i (j - 1))) := by
        apply mul_left_cancel₀ (sQExt_add_ne_zero L hij hj)
        rw [← mul_assoc (sQExt L i + sQExt L j) (sQExt L i + sQExt L j)⁻¹,
          mul_inv_cancel₀ (sQExt_add_ne_zero L hij hj), one_mul]
        calc
          (sQExt L i + sQExt L j) *
              (algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L i j)
              = algebraMap (QPoly L) (QField L) (tPolyQ L p q) *
                  ((sQExt L i + sQExt L j) * omegaQ L i j) := by ring
          _ = algebraMap (QPoly L) (QField L) (tPolyQ L p q) *
                (dQExt L i * omegaQ L (i - 1) j + dQExt L j * omegaQU L i (j - 1)) := by
              rw [hrec]
          _ = _ := by ring
      rw [hEq]
      refine (regSubring L p q ⟨by omega, hq⟩).mul_mem hinv
        ((regSubring L p q ⟨by omega, hq⟩).add_mem ?_ ?_)
      · by_cases hi : i = 0
        · subst hi; rw [dQExt_zero, zero_mul]; exact (regSubring L p q ⟨by omega, hq⟩).zero_mem
        · exact (regSubring L p q ⟨by omega, hq⟩).mul_mem
            (algebraMap_mem_regSubring L p q ⟨by omega, hq⟩ _)
            (ih (i - 1 + j) (by omega) (i - 1) j rfl (by omega) hj)
      · refine (regSubring L p q ⟨by omega, hq⟩).mul_mem
          (algebraMap_mem_regSubring L p q ⟨by omega, hq⟩ _) ?_
        by_cases he : i = j - 1
        · rw [← he, omegaQU_diag, mul_one]
          exact algebraMap_mem_regSubring L p q ⟨by omega, hq⟩ _
        · rw [omegaQU_of_lt L (by omega)]
          exact ih (i + (j - 1)) (by omega) i (j - 1) rfl (by omega) (by omega)

/-- Residue matrix `B_{i,j} = redVal (t_{p,q} * Ω^Q_{i,j})` on the hyperplane `t_{p,q} = 0`. -/
def resMat (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) (i j : ℕ) : QField L :=
  if i < j then redVal L p q hq (algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L i j)
  else if j < i then - redVal L p q hq (algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L j i)
  else 0

lemma resMat_diag (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) (i : ℕ) : resMat L p q hq i i = 0 := by
  simp [resMat]

lemma resMat_of_lt (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) {i j : ℕ} (h : i < j) :
    resMat L p q hq i j =
      redVal L p q hq (algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L i j) := by
  simp [resMat, h]

/-- The residue matrix `B` satisfies the homogeneous recurrence Eq. (4). -/
theorem resMat_homogeneous (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) :
    Homogeneous L (sBar L p q ⟨by omega, hq⟩) (dBar L) (resMat L p q ⟨by omega, hq⟩) := by
  intro i j hij hj
  have hmem_ij := t_mul_omegaQ_mem_regSubring L p q hpq hq i j hij hj
  have hmem_s : sQExt L i + sQExt L j ∈ regSubring L p q ⟨by omega, hq⟩ :=
    (regSubring L p q ⟨by omega, hq⟩).add_mem
      (algebraMap_mem_regSubring L p q ⟨by omega, hq⟩ _)
      (algebraMap_mem_regSubring L p q ⟨by omega, hq⟩ _)
  have hred_s : redVal L p q ⟨by omega, hq⟩ (sQExt L i + sQExt L j) =
      sBar L p q ⟨by omega, hq⟩ i + sBar L p q ⟨by omega, hq⟩ j := by
    rw [sQExt, sQExt, redVal_add L p q ⟨by omega, hq⟩ (algebraMap_mem_regSubring _ _ _ _ _)
      (algebraMap_mem_regSubring _ _ _ _ _), redVal_algebraMap, redVal_algebraMap]
    rfl
  have hrec := congrArg (fun z => algebraMap (QPoly L) (QField L) (tPolyQ L p q) * z)
    (omegaQ_recurrence L hij hj)
  have hmul_eq :
      (sQExt L i + sQExt L j) * (algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L i j) =
      dQExt L i * (algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L (i - 1) j) +
      dQExt L j * (algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQU L i (j - 1)) := by
    linear_combination hrec
  have hmem_left :
      dQExt L i * (algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L (i - 1) j) ∈
        regSubring L p q ⟨by omega, hq⟩ := by
    by_cases hi : i = 0
    · subst hi; rw [dQExt_zero, zero_mul]; exact (regSubring L p q ⟨by omega, hq⟩).zero_mem
    · exact (regSubring L p q ⟨by omega, hq⟩).mul_mem
        (algebraMap_mem_regSubring _ _ _ _ _)
        (t_mul_omegaQ_mem_regSubring L p q hpq hq (i - 1) j (by omega) hj)
  have hmem_right :
      dQExt L j * (algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQU L i (j - 1)) ∈
        regSubring L p q ⟨by omega, hq⟩ := by
    refine (regSubring L p q ⟨by omega, hq⟩).mul_mem (algebraMap_mem_regSubring _ _ _ _ _) ?_
    by_cases he : i = j - 1
    · rw [← he, omegaQU_diag, mul_one]; exact algebraMap_mem_regSubring _ _ _ _ _
    · rw [omegaQU_of_lt L (by omega)]
      exact t_mul_omegaQ_mem_regSubring L p q hpq hq i (j - 1) (by omega) (by omega)
  have hred := congrArg (redVal L p q ⟨by omega, hq⟩) hmul_eq
  rw [redVal_mul L p q ⟨by omega, hq⟩ hmem_s hmem_ij, hred_s,
    redVal_add L p q ⟨by omega, hq⟩ hmem_left hmem_right] at hred
  rw [resMat_of_lt L p q ⟨by omega, hq⟩ hij, hred]
  congr 1
  · by_cases hi : i = 0
    · subst hi; simp [dQExt_zero, dBar, redVal_zero]
    · rw [dQExt, redVal_mul L p q ⟨by omega, hq⟩ (algebraMap_mem_regSubring _ _ _ _ _)
        (t_mul_omegaQ_mem_regSubring L p q hpq hq (i - 1) j (by omega) hj),
        redVal_algebraMap, piHyp_dQPolyExt L p q hpq hq i,
        resMat_of_lt L p q ⟨by omega, hq⟩ (by omega)]
      rfl
  · by_cases he : i = j - 1
    · rw [← he, omegaQU_diag, mul_one, dQExt, redVal_mul L p q ⟨by omega, hq⟩
        (algebraMap_mem_regSubring _ _ _ _ _) (algebraMap_mem_regSubring _ _ _ _ _)]
      have ht0 : redVal L p q ⟨by omega, hq⟩ (algebraMap (QPoly L) (QField L) (tPolyQ L p q)) = 0 := by
        rw [redVal_algebraMap, (piHyp_eq_zero_iff_dvd L p q hpq hq _).mpr dvd_rfl, map_zero]
      rw [ht0, mul_zero, resMat_diag, mul_zero]
    · rw [omegaQU_of_lt L (by omega), dQExt, redVal_mul L p q ⟨by omega, hq⟩
        (algebraMap_mem_regSubring _ _ _ _ _)
        (t_mul_omegaQ_mem_regSubring L p q hpq hq i (j - 1) (by omega) (by omega)),
        redVal_algebraMap, piHyp_dQPolyExt L p q hpq hq j,
        resMat_of_lt L p q ⟨by omega, hq⟩ (by omega)]
      rfl

-- ============================================================================
-- 7. Pair-Factor Wedge Representation (`1 ≤ p < q ≤ L`) & Nonzero Witness
-- ============================================================================

/-- Eigenvector `f^{(r)}` for the pair resonance `t_{p,q} = S_p + S_q`:
`f^{(r)}_i = 0` for `i < r`, `f^{(r)}_r = 1`, `f^{(r)}_i = d_i f^{(r)}_{i-1} / (s_bar_i - s_bar_r)`
for `r < i ≤ L`. -/
def pairEigenvec (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) (r : ℕ) : ℕ → QField L
  | 0 => if r = 0 then 1 else 0
  | i + 1 =>
    if i + 1 < r then 0
    else if i + 1 = r then 1
    else if i + 1 ≤ L then
      dBar L (i + 1) * pairEigenvec L p q hq r i /
        (sBar L p q hq (i + 1) - sBar L p q hq r)
    else 0

lemma pairEigenvec_lt (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) (r i : ℕ) (h : i < r) :
    pairEigenvec L p q hq r i = 0 := by
  cases i with
  | zero => simp [pairEigenvec, show r ≠ 0 by omega]
  | succ i => simp [pairEigenvec, h]

lemma pairEigenvec_self (L p q : ℕ) (hq : 0 < q ∧ q ≤ L) (r : ℕ) :
    pairEigenvec L p q hq r r = 1 := by
  cases r with
  | zero => simp [pairEigenvec]
  | succ r => simp [pairEigenvec]

lemma sBar_sub_sBar_ne_zero (L p q : ℕ) (hp : 0 < p) (hpq : p < q) (hq : q ≤ L)
    (r i : ℕ) (hr : r = p ∨ r = q) (hri : r < i) (hi : i ≤ L) :
    sBar L p q ⟨by omega, hq⟩ i - sBar L p q ⟨by omega, hq⟩ r ≠ 0 := by
  intro h0
  have hpoly : piHyp L p q ⟨by omega, hq⟩ (sQPolyExt L i) -
      piHyp L p q ⟨by omega, hq⟩ (sQPolyExt L r) = 0 := by
    apply IsFractionRing.injective (QPoly L) (QField L)
    simpa [sBar, map_sub] using h0
  rw [piHyp_sQPolyExt L p q hpq hq i, piHyp_sQPolyExt L p q hpq hq r] at hpoly
  rcases hr with rfl | rfl
  · have hrq : r ≠ q := by omega
    rw [ite_eq_right hrq] at hpoly
    by_cases hiq : i = q
    · rw [ite_eq_left hiq] at hpoly
      let rFin : Fin L := ⟨r - 1, by omega⟩
      have hc := congrArg (fun p => p.coeff (Finsupp.single (αIdx rFin) 1)) hpoly
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
        coeff_sQPolyExt_αIdx, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      have hrv : r = rFin.val + 1 := by dsimp [rFin]; omega
      simp [hrv] at hc
      norm_num at hc
    · rw [ite_eq_right hiq] at hpoly
      let iFin : Fin L := ⟨i - 1, by omega⟩
      have hc := congrArg (fun p => p.coeff (Finsupp.single (αIdx iFin) 1)) hpoly
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_sQPolyExt_αIdx, coeff_sQPolyExt_αIdx,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      have hiv : i = iFin.val + 1 := by dsimp [iFin]; omega
      have hrv : r ≠ iFin.val + 1 := by dsimp [iFin]; omega
      simp [hiv, hrv] at hc
  · have hiq : i ≠ r := by omega
    rw [ite_eq_right hiq, ite_eq_left rfl] at hpoly
    let iFin : Fin L := ⟨i - 1, by omega⟩
    have hc := congrArg (fun p => p.coeff (Finsupp.single (αIdx iFin) 1)) hpoly
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
      coeff_sQPolyExt_αIdx, coeff_sQPolyExt_αIdx, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    have hiv : i = iFin.val + 1 := by dsimp [iFin]; omega
    have hpv : p ≠ iFin.val + 1 := by dsimp [iFin]; omega
    simp [hiv, hpv] at hc

lemma pairEigenvec_fixed (L p q : ℕ) (hp : 0 < p) (hpq : p < q) (hq : q ≤ L)
    (r : ℕ) (hr : r = p ∨ r = q) (i : ℕ) :
    FixedByRed L p q ⟨by omega, hq⟩ (pairEigenvec L p q ⟨by omega, hq⟩ r i) := by
  induction i with
  | zero =>
    unfold pairEigenvec
    split_ifs
    · exact fixedByRed_one _ _ _ _
    · exact fixedByRed_zero _ _ _ _
  | succ i ih =>
    unfold pairEigenvec
    split_ifs with h1 h2 h3
    · exact fixedByRed_zero _ _ _ _
    · exact fixedByRed_one _ _ _ _
    · exact fixedByRed_div L p q ⟨by omega, hq⟩
        (fixedByRed_mul L p q ⟨by omega, hq⟩ (fixedByRed_dBar L p q hpq hq (i + 1)) ih)
        (fixedByRed_sub L p q ⟨by omega, hq⟩ (fixedByRed_sBar L p q hpq hq (i + 1))
          (fixedByRed_sBar L p q hpq hq r))
        (sBar_sub_sBar_ne_zero L p q hp hpq hq r (i + 1) hr (by omega) h3)
    · exact fixedByRed_zero _ _ _ _

lemma pairEigenvec_step (L p q : ℕ) (hp : 0 < p) (hpq : p < q) (hq : q ≤ L)
    (r : ℕ) (hr : r = p ∨ r = q) (i : ℕ) (hi : i ≤ L) :
    step (sBar L p q ⟨by omega, hq⟩) (dBar L) (pairEigenvec L p q ⟨by omega, hq⟩ r) i =
      (- sBar L p q ⟨by omega, hq⟩ r) * pairEigenvec L p q ⟨by omega, hq⟩ r i := by
  unfold step
  cases i with
  | zero =>
    rw [dBar, dQExt_zero, zero_mul, pairEigenvec_lt L p q _ r 0 (by omega)]
    ring
  | succ i =>
    simp only [Nat.add_sub_cancel]
    by_cases hlt : i + 1 < r
    · rw [pairEigenvec_lt L p q _ r (i + 1) hlt, pairEigenvec_lt L p q _ r i (by omega)]
      ring
    · by_cases heq : i + 1 = r
      · rw [heq, pairEigenvec_self, pairEigenvec_lt L p q _ r i (by omega)]
        ring
      · have hgt : r < i + 1 := by omega
        have hdef : pairEigenvec L p q ⟨by omega, hq⟩ r (i + 1) =
            dBar L (i + 1) * pairEigenvec L p q ⟨by omega, hq⟩ r i /
              (sBar L p q ⟨by omega, hq⟩ (i + 1) - sBar L p q ⟨by omega, hq⟩ r) := by
          simp [pairEigenvec, hlt, heq, hi]
        rw [hdef]
        have hne := sBar_sub_sBar_ne_zero L p q hp hpq hq r (i + 1) hr hgt hi
        field_simp [hne]
        ring

/-- Exact rank-2 pair-resonance residue factorization `B = B_{p,q} (f^{(p)} ∧ f^{(q)})`. -/
theorem resMat_eq_pair_wedge (L p q : ℕ) (hp : 0 < p) (hpq : p < q) (hq : q ≤ L) :
    ∀ i j, i < j → j ≤ L →
      resMat L p q ⟨by omega, hq⟩ i j =
        wedge (fun k => resMat L p q ⟨by omega, hq⟩ p q * pairEigenvec L p q ⟨by omega, hq⟩ p k)
          (pairEigenvec L p q ⟨by omega, hq⟩ q) i j := by
  let fp := pairEigenvec L p q ⟨by omega, hq⟩ p
  let fq := pairEigenvec L p q ⟨by omega, hq⟩ q
  let Bpq := resMat L p q ⟨by omega, hq⟩ p q
  have hhom_base : Homogeneous L (sBar L p q ⟨by omega, hq⟩) (dBar L) (wedge fp fq) := by
    intro i j hij hj
    have hsum : (- sBar L p q ⟨by omega, hq⟩ p) + (- sBar L p q ⟨by omega, hq⟩ q) = 0 := by
      have h0 : sBar L p q ⟨by omega, hq⟩ p + sBar L p q ⟨by omega, hq⟩ q = 0 := by
        have ht : sBar L p q ⟨by omega, hq⟩ p + sBar L p q ⟨by omega, hq⟩ q =
            algebraMap (QPoly L) (QField L) (piHyp L p q ⟨by omega, hq⟩ (tPolyQ L p q)) := by
          simp [sBar, tPolyQ, map_add]
        rw [ht, (piHyp_eq_zero_iff_dvd L p q hpq hq _).mpr dvd_rfl, map_zero]
      linear_combination -h0
    have hstep_eq := wedge_step (sBar L p q ⟨by omega, hq⟩) (dBar L) fp fq i j
    have hfp : step (sBar L p q ⟨by omega, hq⟩) (dBar L) fp i =
        (- sBar L p q ⟨by omega, hq⟩ p) * fp i :=
      pairEigenvec_step L p q hp hpq hq p (Or.inl rfl) i (by omega)
    have hfpj : step (sBar L p q ⟨by omega, hq⟩) (dBar L) fp j =
        (- sBar L p q ⟨by omega, hq⟩ p) * fp j :=
      pairEigenvec_step L p q hp hpq hq p (Or.inl rfl) j hj
    have hfq : step (sBar L p q ⟨by omega, hq⟩) (dBar L) fq i =
        (- sBar L p q ⟨by omega, hq⟩ q) * fq i :=
      pairEigenvec_step L p q hp hpq hq q (Or.inr rfl) i (by omega)
    have hfqj : step (sBar L p q ⟨by omega, hq⟩) (dBar L) fq j =
        (- sBar L p q ⟨by omega, hq⟩ q) * fq j :=
      pairEigenvec_step L p q hp hpq hq q (Or.inr rfl) j hj
    symm
    apply eq_of_sub_eq_zero
    rw [hstep_eq]
    unfold wedge
    rw [hfp, hfpj, hfq, hfqj]
    linear_combination (fp i * fq j - fq i * fp j) * hsum
  have hhom_scaled :
      Homogeneous L (sBar L p q ⟨by omega, hq⟩) (dBar L)
        (wedge (fun k => Bpq * fp k) fq) := by
    intro i j hij hj
    have hwedge_sc : ∀ a b, wedge (fun k => Bpq * fp k) fq a b = Bpq * wedge fp fq a b := by
      intro a b; unfold wedge; ring
    rw [hwedge_sc, hwedge_sc, hwedge_sc]
    have hb := hhom_base i j hij hj
    linear_combination Bpq * hb
  refine residue_unique L p q (sBar L p q ⟨by omega, hq⟩) (dBar L)
    (resMat L p q ⟨by omega, hq⟩) (wedge (fun k => Bpq * fp k) fq)
    (by simp [dBar, dQExt_zero])
    (fun i j hij hj hne => sBar_add_ne_zero L p q hpq hq hij hj hne)
    (resMat_homogeneous L p q hpq hq) hhom_scaled
    (resMat_diag L p q ⟨by omega, hq⟩) (fun i => by unfold wedge; ring) ?_
  change Bpq = Bpq * fp p * fq q - fq p * (Bpq * fp q)
  have h1 : fp p = 1 := pairEigenvec_self L p q ⟨by omega, hq⟩ p
  have h2 : fq q = 1 := pairEigenvec_self L p q ⟨by omega, hq⟩ q
  have h3 : fq p = 0 := pairEigenvec_lt L p q ⟨by omega, hq⟩ q p hpq
  rw [h1, h2, h3]
  ring

/-- Nonzero residue witness for pair hyperplanes (`1 ≤ p < q ≤ L`) via `d_p = 0` specialization:
`B_{p,q} ≠ 0` and `Ω^Q_{p,q} ∉ V_{p,q}`. -/
theorem resMat_pair_ne_zero (L p q : ℕ) (hp : 0 < p) (hpq : p < q) (hq : q ≤ L) :
    resMat L p q ⟨by omega, hq⟩ p q ≠ 0 := by
  classical
  let evalDp0 : QPoly L →+* QPoly L := substVar (βIdx ⟨p - 1, by omega⟩) 0
  let φ : QPoly L →+* QPoly L := evalDp0.comp (piHyp L p q ⟨by omega, hq⟩)
  -- Helper: `φ` fixes `piHyp (tPolyQ a b)` since `tPolyQ` has no `D`-variables!
  have hevalDp0_s : ∀ k, evalDp0 (sQPolyExt L k) = sQPolyExt L k := by
    intro k
    unfold sQPolyExt evalDp0
    split_ifs with hk
    · rw [substVar_X, ite_eq_right (αIdx_ne_βIdx _ _)]
    · rw [map_zero]
  have hφ_t_eq : ∀ a b, φ (tPolyQ L a b) = piHyp L p q ⟨by omega, hq⟩ (tPolyQ L a b) := by
    intro a b
    simp only [φ, RingHom.comp_apply, tPolyQ, map_add, piHyp_sQPolyExt L p q hpq hq]
    split_ifs <;> simp [map_neg, hevalDp0_s]
  have hφ_d : ∀ k, φ (dQPolyExt L k) = if k = p then 0 else dQPolyExt L k := by
    intro k
    simp only [φ, RingHom.comp_apply, piHyp_dQPolyExt L p q hpq hq k]
    unfold evalDp0 dQPolyExt
    by_cases hk : 0 < k ∧ k ≤ L
    · rw [dite_eq_left hk, substVar_X]
      by_cases hkp : k = p
      · have hidx : (⟨k - 1, by omega⟩ : Fin L) = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ite_eq_left hkp, hidx, ite_eq_left rfl]
      · have hne : βIdx (⟨k - 1, by omega⟩ : Fin L) ≠ βIdx ⟨p - 1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; simp [βIdx] at hv; omega
        rw [ite_eq_right hkp, ite_eq_right hne]
    · rw [dite_eq_right hk, map_zero]
      have hkp : k ≠ p := by omega
      rw [ite_eq_right hkp]
  -- Subring of `QField L` of fractions whose denominator is not killed by `φ`.
  let Sφ : Subring (QField L) :=
    { carrier := { x | ∃ (n d : QPoly L), φ d ≠ 0 ∧
        x = algebraMap (QPoly L) (QField L) n / algebraMap (QPoly L) (QField L) d }
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨n1, d1, hd1, rfl⟩ ⟨n2, d2, hd2, rfl⟩
        have h1 : algebraMap (QPoly L) (QField L) d1 ≠ 0 := fun h => hd1 <| by
          have : d1 = 0 := (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
          simp [this]
        have h2 : algebraMap (QPoly L) (QField L) d2 ≠ 0 := fun h => hd2 <| by
          have : d2 = 0 := (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
          simp [this]
        refine ⟨n1 * d2 + n2 * d1, d1 * d2, by rw [map_mul]; exact mul_ne_zero hd1 hd2, ?_⟩
        simp only [map_add, map_mul]; field_simp [h1, h2]
      neg_mem' := by rintro a ⟨n, d, hd, rfl⟩; exact ⟨-n, d, hd, by simp [neg_div]⟩
      mul_mem' := by
        rintro a b ⟨n1, d1, hd1, rfl⟩ ⟨n2, d2, hd2, rfl⟩
        refine ⟨n1 * n2, d1 * d2, by rw [map_mul]; exact mul_ne_zero hd1 hd2, ?_⟩
        simp only [map_mul]; ring }
  -- Every `Ω^Q_{i,j}` with `¬ (p ≤ i ∧ q ≤ j)` lies in `Sφ`.
  have hmem_Sφ : ∀ (i j : ℕ), i < j → j ≤ L → ¬ (p ≤ i ∧ q ≤ j) → omegaQ L i j ∈ Sφ := by
    suffices h : ∀ n i j, i + j = n → i < j → j ≤ L → ¬ (p ≤ i ∧ q ≤ j) → omegaQ L i j ∈ Sφ from
      fun i j hij hj hnot => h (i + j) i j rfl hij hj hnot
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i j hn hij hj hnot
      have hne : (i, j) ≠ (p, q) := by
        intro h; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; exact hnot ⟨le_rfl, le_rfl⟩
      have hrec := omegaQ_recurrence L hij hj
      have hEq : omegaQ L i j =
          (algebraMap (QPoly L) (QField L) (tPolyQ L i j))⁻¹ *
            (dQExt L i * omegaQ L (i - 1) j + dQExt L j * omegaQU L i (j - 1)) := by
        have hts : algebraMap (QPoly L) (QField L) (tPolyQ L i j) = sQExt L i + sQExt L j := by
          simp [tPolyQ, sQExt]
        rw [hts, ← hrec, ← mul_assoc, inv_mul_cancel₀ (sQExt_add_ne_zero L hij hj), one_mul]
      rw [hEq]
      have hinv : (algebraMap (QPoly L) (QField L) (tPolyQ L i j))⁻¹ ∈ Sφ :=
        ⟨1, tPolyQ L i j, by rw [hφ_t_eq]; exact piHyp_tPolyQ_ne_zero L p q hpq hq hij hj hne,
          by rw [map_one, one_div]⟩
      refine Sφ.mul_mem hinv (Sφ.add_mem ?_ ?_)
      · by_cases hi : i = 0
        · subst hi; rw [dQExt_zero, zero_mul]; exact Sφ.zero_mem
        · exact Sφ.mul_mem ⟨dQPolyExt L i, 1, by simp, by simp [dQExt]⟩
            (ih (i - 1 + j) (by omega) (i - 1) j rfl (by omega) hj (by omega))
      · refine Sφ.mul_mem ⟨dQPolyExt L j, 1, by simp, by simp [dQExt]⟩ ?_
        by_cases he : i = j - 1
        · rw [← he, omegaQU_diag]; exact Sφ.one_mem
        · rw [omegaQU_of_lt L (by omega)]
          exact ih (i + (j - 1)) (by omega) i (j - 1) rfl (by omega) (by omega) (by omega)
  -- Construct `valφ : Sφ →+* QField L` (as an explicit function via `redφ`).
  let valφ : QField L → QField L := fun x =>
    if hx : x ∈ Sφ then
      let n := Classical.choose hx
      let d := Classical.choose (Classical.choose_spec hx)
      algebraMap (QPoly L) (QField L) (φ n) / algebraMap (QPoly L) (QField L) (φ d)
    else 0
  have hvalφ_eq : ∀ {x : QField L} (n d : QPoly L), φ d ≠ 0 →
      x = algebraMap (QPoly L) (QField L) n / algebraMap (QPoly L) (QField L) d →
      valφ x = algebraMap (QPoly L) (QField L) (φ n) / algebraMap (QPoly L) (QField L) (φ d) := by
    intro x n d hd hx
    have hmem : x ∈ Sφ := ⟨n, d, hd, hx⟩
    change (if hx' : x ∈ Sφ then _ else 0) = _
    rw [dite_eq_left hmem]
    set n0 := Classical.choose hmem
    set d0 := Classical.choose (Classical.choose_spec hmem)
    have hd0 : φ d0 ≠ 0 := (Classical.choose_spec (Classical.choose_spec hmem)).1
    have hx0 : x = algebraMap (QPoly L) (QField L) n0 / algebraMap (QPoly L) (QField L) d0 :=
      (Classical.choose_spec (Classical.choose_spec hmem)).2
    have hne_d0 : algebraMap (QPoly L) (QField L) d0 ≠ 0 := fun h => hd0 <| by
      have : d0 = 0 := (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
      simp [this]
    have hne_d : algebraMap (QPoly L) (QField L) d ≠ 0 := fun h => hd <| by
      have : d = 0 := (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
      simp [this]
    have hcross : n0 * d = n * d0 := IsFractionRing.injective (QPoly L) (QField L) <| by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hne_d0 hne_d).mp (hx0.symm.trans hx)
    have hφcross : φ n0 * φ d = φ n * φ d0 := by rw [← map_mul, ← map_mul, hcross]
    have hφd0 : algebraMap (QPoly L) (QField L) (φ d0) ≠ 0 := fun h => hd0 <|
      (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
    have hφd : algebraMap (QPoly L) (QField L) (φ d) ≠ 0 := fun h => hd <|
      (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
    rw [div_eq_div_iff hφd0 hφd]
    change algebraMap (QPoly L) (QField L) (φ n0) * algebraMap (QPoly L) (QField L) (φ d) =
      algebraMap (QPoly L) (QField L) (φ n) * algebraMap (QPoly L) (QField L) (φ d0)
    rw [← map_mul (algebraMap (QPoly L) (QField L)),
      ← map_mul (algebraMap (QPoly L) (QField L)), hφcross]
  have hvalφ_add : ∀ {x y}, x ∈ Sφ → y ∈ Sφ → valφ (x + y) = valφ x + valφ y := by
    rintro x y ⟨n1, d1, hd1, rfl⟩ ⟨n2, d2, hd2, rfl⟩
    have h1 : algebraMap (QPoly L) (QField L) d1 ≠ 0 := fun h => hd1 <| by
      have : d1 = 0 := (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h); simp [this]
    have h2 : algebraMap (QPoly L) (QField L) d2 ≠ 0 := fun h => hd2 <| by
      have : d2 = 0 := (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h); simp [this]
    have hφ1 : algebraMap (QPoly L) (QField L) (φ d1) ≠ 0 := fun h => hd1 <|
      (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
    have hφ2 : algebraMap (QPoly L) (QField L) (φ d2) ≠ 0 := fun h => hd2 <|
      (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
    rw [hvalφ_eq n1 d1 hd1 rfl, hvalφ_eq n2 d2 hd2 rfl,
      hvalφ_eq (n1 * d2 + n2 * d1) (d1 * d2) (by rw [map_mul]; exact mul_ne_zero hd1 hd2)
        (by simp only [map_add, map_mul]; field_simp [h1, h2])]
    simp only [map_add, map_mul]; field_simp [hφ1, hφ2]
  have hvalφ_mul : ∀ {x y}, x ∈ Sφ → y ∈ Sφ → valφ (x * y) = valφ x * valφ y := by
    rintro x y ⟨n1, d1, hd1, rfl⟩ ⟨n2, d2, hd2, rfl⟩
    rw [hvalφ_eq n1 d1 hd1 rfl, hvalφ_eq n2 d2 hd2 rfl,
      hvalφ_eq (n1 * n2) (d1 * d2) (by rw [map_mul]; exact mul_ne_zero hd1 hd2)
        (by simp only [map_mul]; ring)]
    simp only [map_mul]; ring
  have hvalφ_alg : ∀ P, valφ (algebraMap (QPoly L) (QField L) P) =
      algebraMap (QPoly L) (QField L) (φ P) := fun P => by
    rw [hvalφ_eq P 1 (by simp) (by simp)]; simp
  have hd_mem : ∀ r, dQExt L r ∈ Sφ := fun r => ⟨dQPolyExt L r, 1, by simp, by simp [dQExt]⟩
  have hvalφ_d : ∀ r, valφ (dQExt L r) = algebraMap (QPoly L) (QField L) (φ (dQPolyExt L r)) :=
    fun r => hvalφ_alg (dQPolyExt L r)
  have hU_ne_zero : ∀ j, p ≤ j → j < q → valφ (omegaQU L p j) ≠ 0 := by
    intro j hpj hjq
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : p = j + 1
      · rw [← he, omegaQU_diag]
        have h1 : valφ (1 : QField L) = 1 := by simpa using hvalφ_alg 1
        rw [h1]; exact one_ne_zero
      · have hlt : p < j + 1 := by omega
        rw [omegaQU_of_lt L hlt]
        have hrec := omegaQ_recurrence L hlt (by omega)
        have hts : sQExt L p + sQExt L (j + 1) =
            algebraMap (QPoly L) (QField L) (tPolyQ L p (j + 1)) := by simp [sQExt, tPolyQ]
        have hmem_pq : omegaQ L p (j + 1) ∈ Sφ := hmem_Sφ p (j + 1) hlt (by omega) (by omega)
        have hmem_t : algebraMap (QPoly L) (QField L) (tPolyQ L p (j + 1)) ∈ Sφ :=
          ⟨tPolyQ L p (j + 1), 1, by simp, by simp⟩
        have hmem_l : dQExt L p * omegaQ L (p - 1) (j + 1) ∈ Sφ :=
          Sφ.mul_mem (hd_mem p) (hmem_Sφ (p - 1) (j + 1) (by omega) (by omega) (by omega))
        have hmem_u : omegaQU L p j ∈ Sφ := by
          by_cases hep : p = j
          · rw [← hep, omegaQU_diag]; exact Sφ.one_mem
          · rw [omegaQU_of_lt L (by omega)]
            exact hmem_Sφ p j (by omega) (by omega) (by omega)
        have hmem_r : dQExt L (j + 1) * omegaQU L p j ∈ Sφ :=
          Sφ.mul_mem (hd_mem (j + 1)) hmem_u
        have hv := congrArg valφ hrec
        rw [hts, Nat.add_sub_cancel, hvalφ_mul hmem_t hmem_pq, hvalφ_add hmem_l hmem_r,
          hvalφ_mul (hd_mem p) (hmem_Sφ (p - 1) (j + 1) (by omega) (by omega) (by omega)),
          hvalφ_mul (hd_mem (j + 1)) hmem_u,
          hvalφ_d p, hφ_d p, ite_eq_left rfl, map_zero, zero_mul, zero_add,
          hvalφ_d (j + 1), hφ_d (j + 1), ite_eq_right (by omega)] at hv
        intro h0
        rw [h0, mul_zero] at hv
        have hdne : algebraMap (QPoly L) (QField L) (dQPolyExt L (j + 1)) ≠ 0 := by
          intro h
          have hd0 : dQPolyExt L (j + 1) = 0 :=
            (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
          let jFin : Fin L := ⟨j, by omega⟩
          have hc := congrArg (fun p => p.coeff (Finsupp.single (βIdx jFin) 1)) hd0
          rw [coeff_dQPolyExt_βIdx, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          simp [jFin] at hc
        exact mul_ne_zero hdne (ih (by omega) (by omega)) hv.symm
  have ht_om_eq :
      algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L p q =
        dQExt L p * omegaQ L (p - 1) q + dQExt L q * omegaQU L p (q - 1) := by
    have hts : algebraMap (QPoly L) (QField L) (tPolyQ L p q) = sQExt L p + sQExt L q := by
      simp [tPolyQ, sQExt]
    rw [hts, omegaQ_recurrence L hpq hq]
  have hmem_l : dQExt L p * omegaQ L (p - 1) q ∈ Sφ :=
    Sφ.mul_mem (hd_mem p) (hmem_Sφ (p - 1) q (by omega) hq (by omega))
  have hmem_u : omegaQU L p (q - 1) ∈ Sφ := by
    by_cases he : p = q - 1
    · rw [← he, omegaQU_diag]; exact Sφ.one_mem
    · rw [omegaQU_of_lt L (by omega)]
      exact hmem_Sφ p (q - 1) (by omega) (by omega) (by omega)
  have hmem_r : dQExt L q * omegaQU L p (q - 1) ∈ Sφ :=
    Sφ.mul_mem (hd_mem q) hmem_u
  have hval_ne : valφ (algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L p q) ≠ 0 := by
    rw [ht_om_eq, hvalφ_add hmem_l hmem_r,
      hvalφ_mul (hd_mem p) (hmem_Sφ (p - 1) q (by omega) hq (by omega)),
      hvalφ_mul (hd_mem q) hmem_u,
      hvalφ_d p, hφ_d p, ite_eq_left rfl, map_zero, zero_mul, zero_add,
      hvalφ_d q, hφ_d q, ite_eq_right (by omega)]
    have hdq : algebraMap (QPoly L) (QField L) (dQPolyExt L q) ≠ 0 := by
      intro h
      have hd0 : dQPolyExt L q = 0 :=
        (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
      let qFin : Fin L := ⟨q - 1, by omega⟩
      have hc := congrArg (fun p => p.coeff (Finsupp.single (βIdx qFin) 1)) hd0
      rw [coeff_dQPolyExt_βIdx, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      have hqv : q = qFin.val + 1 := by dsimp [qFin]; omega
      simp [hqv] at hc
    exact mul_ne_zero hdq (hU_ne_zero (q - 1) (by omega) (by omega))
  -- Finally, connect `resMat L p q _ p q = 0` to `valφ (t_{p,q} * Ω^Q_{p,q}) = 0`!
  intro hres0
  rw [resMat_of_lt L p q ⟨by omega, hq⟩ hpq] at hres0
  have hmem_all : algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L p q ∈ Sφ := by
    rw [ht_om_eq]; exact Sφ.add_mem hmem_l hmem_r
  rcases hmem_all with ⟨n, d, hdφ, hxeq⟩
  have hdpi : piHyp L p q ⟨by omega, hq⟩ d ≠ 0 := by
    intro h0; apply hdφ; simp [φ, h0]
  rw [redVal_eq_div L p q ⟨by omega, hq⟩ n d hdpi hxeq] at hres0
  have hpi_d : algebraMap (QPoly L) (QField L) (piHyp L p q ⟨by omega, hq⟩ d) ≠ 0 := fun h =>
    hdpi ((IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h))
  have hpi_n : piHyp L p q ⟨by omega, hq⟩ n = 0 := by
    have h0 : algebraMap (QPoly L) (QField L) (piHyp L p q ⟨by omega, hq⟩ n) = 0 :=
      (div_eq_zero_iff.mp hres0).resolve_right hpi_d
    exact (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h0)
  have hφn : φ n = 0 := by simp [φ, hpi_n]
  apply hval_ne
  rw [hvalφ_eq n d hdφ hxeq, hφn, map_zero, zero_div]

-- ============================================================================
-- 8. Singleton-Factor Generalized Eigenvector (`p = 0, q = k`) & Nonzero Witness
-- ============================================================================

lemma sQExt_ne_zero (L r : ℕ) (hr1 : 0 < r) (hr2 : r ≤ L) : sQExt L r ≠ 0 := by
  have h := sQExt_add_ne_zero L (i := 0) (j := r) hr1 hr2
  simpa [sQExt_zero] using h

lemma dQExt_ne_zero (L r : ℕ) (hr1 : 0 < r) (hr2 : r ≤ L) : dQExt L r ≠ 0 := by
  intro h0
  have hd0 : dQPolyExt L r = 0 :=
    (IsFractionRing.injective (QPoly L) (QField L)) (by simpa [dQExt] using h0)
  let rFin : Fin L := ⟨r - 1, by omega⟩
  have hc := congrArg (fun p => p.coeff (Finsupp.single (βIdx rFin) 1)) hd0
  rw [coeff_dQPolyExt_βIdx, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have hrv : r = rFin.val + 1 := by dsimp [rFin]; omega
  simp [hrv] at hc

lemma sBar_singleton_ne_zero (L k r : ℕ) (hk1 : 0 < k) (hk2 : k ≤ L)
    (hr1 : 0 < r) (hr2 : r ≤ L) (hrk : r ≠ k) :
    sBar L 0 k ⟨hk1, hk2⟩ r ≠ 0 := by
  have h := sBar_add_ne_zero L 0 k hk1 hk2 (i := 0) (j := r) hr1 hr2 (by
    intro heq; exact hrk (Prod.ext_iff.mp heq).2)
  have h0 : sBar L 0 k ⟨hk1, hk2⟩ 0 = 0 := by
    simp [sBar, sQPolyExt_zero]
  rwa [h0, zero_add] at h

/-- Closed-form boundary entry `U^Q_{0, j} = (∏_{r=1}^j D_r) / (∏_{r=1}^j S_r)` (`0 ≤ j ≤ L`). -/
lemma omegaQU_zero_eq_prod (L j : ℕ) (hj : j ≤ L) :
    omegaQU L 0 j =
      (∏ r ∈ Finset.Icc 1 j, dQExt L r) / (∏ r ∈ Finset.Icc 1 j, sQExt L r) := by
  induction j with
  | zero => simp [omegaQU_diag]
  | succ j ih =>
    rw [omegaQU_of_lt L (Nat.succ_pos j)]
    have hrec := omegaQ_recurrence L (Nat.succ_pos j) hj
    rw [sQExt_zero, zero_add, dQExt_zero, zero_mul, zero_add, Nat.succ_sub_one] at hrec
    have hsne : sQExt L (j + 1) ≠ 0 := sQExt_ne_zero L (j + 1) (Nat.succ_pos j) hj
    have hEq : omegaQ L 0 (j + 1) = (dQExt L (j + 1) / sQExt L (j + 1)) * omegaQU L 0 j := by
      apply mul_left_cancel₀ hsne
      rw [hrec]
      field_simp [hsne]
    rw [hEq, ih (by omega)]
    have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : j + 1 ∉ Finset.Icc 1 j := by simp
    rw [hIcc, Finset.prod_insert hnot, Finset.prod_insert hnot]
    ring

/-- Explicit formula and nonvanishing for the singleton residue `c = B_{0, k}` (`1 ≤ k ≤ L`). -/
lemma resMat_singleton_eq (L k : ℕ) (hk1 : 0 < k) (hk2 : k ≤ L) :
    resMat L 0 k ⟨hk1, hk2⟩ 0 k =
      (∏ r ∈ Finset.Icc 1 k, dBar L r) /
        (∏ r ∈ Finset.Icc 1 (k - 1), sBar L 0 k ⟨hk1, hk2⟩ r) := by
  rw [resMat_of_lt L 0 k ⟨hk1, hk2⟩ hk1]
  have hts : algebraMap (QPoly L) (QField L) (tPolyQ L 0 k) = sQExt L k := by
    simp [tPolyQ, sQExt, sQPolyExt_zero]
  have hom : omegaQ L 0 k = omegaQU L 0 k := (omegaQU_of_lt L hk1).symm
  rw [hts, hom, omegaQU_zero_eq_prod L k hk2]
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
  have hprod_s :
      ∏ r ∈ Finset.Icc 1 k, sQExt L r =
        sQExt L k * ∏ r ∈ Finset.Icc 1 (k - 1), sQExt L r := by
    rw [hIcc, Finset.prod_insert hnot]
  have hsk : algebraMap (QPoly L) (QField L) (sQPolyExt L k) ≠ 0 := sQExt_ne_zero L k hk1 hk2
  have hsimp :
      sQExt L k * ((∏ r ∈ Finset.Icc 1 k, dQExt L r) / (∏ r ∈ Finset.Icc 1 k, sQExt L r)) =
        algebraMap (QPoly L) (QField L) (∏ r ∈ Finset.Icc 1 k, dQPolyExt L r) /
          algebraMap (QPoly L) (QField L) (∏ r ∈ Finset.Icc 1 (k - 1), sQPolyExt L r) := by
    rw [hprod_s, map_prod, map_prod]
    simp only [dQExt, sQExt]
    have hprod_ne : (∏ r ∈ Finset.Icc 1 (k - 1), algebraMap (QPoly L) (QField L) (sQPolyExt L r)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro r hr
      simp only [Finset.mem_Icc] at hr
      exact sQExt_ne_zero L r hr.1 (by omega)
    field_simp [hsk, hprod_ne]
  have hden_ne : piHyp L 0 k ⟨hk1, hk2⟩ (∏ r ∈ Finset.Icc 1 (k - 1), sQPolyExt L r) ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have hrk : r ≠ k := by omega
    have hs := sBar_singleton_ne_zero L k r hk1 hk2 hr.1 (by omega) hrk
    intro h0; apply hs; simp [sBar, h0]
  rw [redVal_eq_div L 0 k ⟨hk1, hk2⟩ _ _ hden_ne hsimp]
  rw [map_prod, map_prod, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro r _
  rw [piHyp_dQPolyExt L 0 k hk1 hk2 r]; rfl

theorem resMat_singleton_ne_zero (L k : ℕ) (hk1 : 0 < k) (hk2 : k ≤ L) :
    resMat L 0 k ⟨hk1, hk2⟩ 0 k ≠ 0 := by
  rw [resMat_singleton_eq L k hk1 hk2]
  refine div_ne_zero ?_ ?_
  · rw [Finset.prod_ne_zero_iff]
    intro r hr
    simp only [Finset.mem_Icc] at hr
    exact dQExt_ne_zero L r hr.1 (by omega)
  · rw [Finset.prod_ne_zero_iff]
    intro r hr
    simp only [Finset.mem_Icc] at hr
    exact sBar_singleton_ne_zero L k r hk1 hk2 hr.1 (by omega) (by omega)

/-- Zero eigenvector `f` for the singleton resonance `t_{0, k} = S_k`:
`f_i = 0` for `i < k`, `f_k = 1`, `f_i = d_i f_{i-1} / s_bar_i` for `k < i ≤ L`. -/
def singF (L k : ℕ) (hk : 0 < k ∧ k ≤ L) : ℕ → QField L
  | 0 => 0
  | i + 1 =>
    if i + 1 < k then 0
    else if i + 1 = k then 1
    else if i + 1 ≤ L then dBar L (i + 1) * singF L k hk i / sBar L 0 k hk (i + 1)
    else 0

/-- Generalized eigenvector `g` for the singleton resonance `t_{0, k} = S_k`:
`g_0 = 1`, `g_i = d_i g_{i-1} / s_bar_i` (`0 < i < k`), `g_k = 0`,
`g_i = (d_i g_{i-1} - c f_i) / s_bar_i` (`k < i ≤ L`), where `c = B_{0, k}`. -/
def singG (L k : ℕ) (hk : 0 < k ∧ k ≤ L) : ℕ → QField L
  | 0 => 1
  | i + 1 =>
    if i + 1 < k then dBar L (i + 1) * singG L k hk i / sBar L 0 k hk (i + 1)
    else if i + 1 = k then 0
    else if i + 1 ≤ L then
      (dBar L (i + 1) * singG L k hk i -
        resMat L 0 k hk 0 k * singF L k hk (i + 1)) / sBar L 0 k hk (i + 1)
    else 0

lemma singF_lt (L k : ℕ) (hk : 0 < k ∧ k ≤ L) (i : ℕ) (h : i < k) :
    singF L k hk i = 0 := by
  cases i with
  | zero => rfl
  | succ i => simp [singF, h]

lemma singF_self (L k : ℕ) (hk : 0 < k ∧ k ≤ L) : singF L k hk k = 1 := by
  cases k with
  | zero => omega
  | succ k' => simp [singF]

lemma singG_self (L k : ℕ) (hk : 0 < k ∧ k ≤ L) : singG L k hk k = 0 := by
  cases k with
  | zero => omega
  | succ k' => simp [singG]

lemma singG_lt_eq_prod (L k : ℕ) (hk : 0 < k ∧ k ≤ L) (i : ℕ) (hi : i < k) :
    singG L k hk i =
      (∏ r ∈ Finset.Icc 1 i, dBar L r) / (∏ r ∈ Finset.Icc 1 i, sBar L 0 k hk r) := by
  induction i with
  | zero => simp [singG]
  | succ i ih =>
    have hdef : singG L k hk (i + 1) =
        dBar L (i + 1) * singG L k hk i / sBar L 0 k hk (i + 1) := by
      simp [singG, hi]
    rw [hdef, ih (by omega)]
    have hIcc : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : i + 1 ∉ Finset.Icc 1 i := by simp
    rw [hIcc, Finset.prod_insert hnot, Finset.prod_insert hnot]
    ring

lemma singF_fixed (L k : ℕ) (hk1 : 0 < k) (hk2 : k ≤ L) (i : ℕ) :
    FixedByRed L 0 k ⟨hk1, hk2⟩ (singF L k ⟨hk1, hk2⟩ i) := by
  induction i with
  | zero => exact fixedByRed_zero _ _ _ _
  | succ i ih =>
    unfold singF
    split_ifs with h1 h2 h3
    · exact fixedByRed_zero _ _ _ _
    · exact fixedByRed_one _ _ _ _
    · exact fixedByRed_div L 0 k ⟨hk1, hk2⟩
        (fixedByRed_mul L 0 k ⟨hk1, hk2⟩ (fixedByRed_dBar L 0 k hk1 hk2 (i + 1)) ih)
        (fixedByRed_sBar L 0 k hk1 hk2 (i + 1))
        (sBar_singleton_ne_zero L k (i + 1) hk1 hk2 (Nat.succ_pos i) h3 (by omega))
    · exact fixedByRed_zero _ _ _ _

lemma singG_fixed (L k : ℕ) (hk1 : 0 < k) (hk2 : k ≤ L) (i : ℕ) :
    FixedByRed L 0 k ⟨hk1, hk2⟩ (singG L k ⟨hk1, hk2⟩ i) := by
  have hc_fixed : FixedByRed L 0 k ⟨hk1, hk2⟩ (resMat L 0 k ⟨hk1, hk2⟩ 0 k) := by
    rw [resMat_of_lt L 0 k ⟨hk1, hk2⟩ hk1]
    exact fixedByRed_redVal L 0 k hk1 hk2 (t_mul_omegaQ_mem_regSubring L 0 k hk1 hk2 0 k hk1 hk2)
  induction i with
  | zero => exact fixedByRed_one _ _ _ _
  | succ i ih =>
    unfold singG
    split_ifs with h1 h2 h3
    · exact fixedByRed_div L 0 k ⟨hk1, hk2⟩
        (fixedByRed_mul L 0 k ⟨hk1, hk2⟩ (fixedByRed_dBar L 0 k hk1 hk2 (i + 1)) ih)
        (fixedByRed_sBar L 0 k hk1 hk2 (i + 1))
        (sBar_singleton_ne_zero L k (i + 1) hk1 hk2 (Nat.succ_pos i) (by omega) (by omega))
    · exact fixedByRed_zero _ _ _ _
    · exact fixedByRed_div L 0 k ⟨hk1, hk2⟩
        (fixedByRed_sub L 0 k ⟨hk1, hk2⟩
          (fixedByRed_mul L 0 k ⟨hk1, hk2⟩ (fixedByRed_dBar L 0 k hk1 hk2 (i + 1)) ih)
          (fixedByRed_mul L 0 k ⟨hk1, hk2⟩ hc_fixed (singF_fixed L k hk1 hk2 (i + 1))))
        (fixedByRed_sBar L 0 k hk1 hk2 (i + 1))
        (sBar_singleton_ne_zero L k (i + 1) hk1 hk2 (Nat.succ_pos i) h3 (by omega))
    · exact fixedByRed_zero _ _ _ _

lemma singF_step (L k : ℕ) (hk1 : 0 < k) (hk2 : k ≤ L) (i : ℕ) (hi : i ≤ L) :
    step (sBar L 0 k ⟨hk1, hk2⟩) (dBar L) (singF L k ⟨hk1, hk2⟩) i = 0 := by
  unfold step
  cases i with
  | zero => simp [dBar, dQExt_zero, singF]
  | succ i =>
    simp only [Nat.add_sub_cancel]
    by_cases hlt : i + 1 < k
    · rw [singF_lt L k _ (i + 1) hlt, singF_lt L k _ i (by omega)]; ring
    · by_cases heq : i + 1 = k
      · have hsk0 : sBar L 0 k ⟨hk1, hk2⟩ k = 0 := by
          simp [sBar, piHyp_sQPolyExt L 0 k hk1 hk2 k, sQPolyExt_zero]
        rw [heq, singF_self, singF_lt L k _ i (by omega), hsk0]; ring
      · have hdef : singF L k ⟨hk1, hk2⟩ (i + 1) =
            dBar L (i + 1) * singF L k ⟨hk1, hk2⟩ i / sBar L 0 k ⟨hk1, hk2⟩ (i + 1) := by
          simp [singF, hlt, heq, hi]
        rw [hdef]
        have hne := sBar_singleton_ne_zero L k (i + 1) hk1 hk2 (Nat.succ_pos i) hi (by omega)
        field_simp [hne]; ring

lemma singG_step (L k : ℕ) (hk1 : 0 < k) (hk2 : k ≤ L) (i : ℕ) (hi : i ≤ L) :
    step (sBar L 0 k ⟨hk1, hk2⟩) (dBar L) (singG L k ⟨hk1, hk2⟩) i =
      resMat L 0 k ⟨hk1, hk2⟩ 0 k * singF L k ⟨hk1, hk2⟩ i := by
  unfold step
  cases i with
  | zero =>
    have hs0 : sBar L 0 k ⟨hk1, hk2⟩ 0 = 0 := by simp [sBar, sQPolyExt_zero]
    simp [dBar, dQExt_zero, hs0, singF]
  | succ i =>
    simp only [Nat.add_sub_cancel]
    by_cases hlt : i + 1 < k
    · have hdef : singG L k ⟨hk1, hk2⟩ (i + 1) =
          dBar L (i + 1) * singG L k ⟨hk1, hk2⟩ i / sBar L 0 k ⟨hk1, hk2⟩ (i + 1) := by
        simp [singG, hlt]
      rw [hdef, singF_lt L k _ (i + 1) hlt, mul_zero]
      have hne := sBar_singleton_ne_zero L k (i + 1) hk1 hk2 (Nat.succ_pos i) hi (by omega)
      field_simp [hne]; ring
    · by_cases heq : i + 1 = k
      · rw [heq, singG_self, singF_self, mul_zero, sub_zero, mul_one]
        have hi_eq : i = k - 1 := by omega
        rw [hi_eq, singG_lt_eq_prod L k ⟨hk1, hk2⟩ (k - 1) (by omega),
          resMat_singleton_eq L k hk1 hk2]
        have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
        rw [hIcc, Finset.prod_insert hnot]
        ring
      · have hdef : singG L k ⟨hk1, hk2⟩ (i + 1) =
            (dBar L (i + 1) * singG L k ⟨hk1, hk2⟩ i -
              resMat L 0 k ⟨hk1, hk2⟩ 0 k * singF L k ⟨hk1, hk2⟩ (i + 1)) /
              sBar L 0 k ⟨hk1, hk2⟩ (i + 1) := by
          simp [singG, hlt, heq, hi]
        rw [hdef]
        have hne := sBar_singleton_ne_zero L k (i + 1) hk1 hk2 (Nat.succ_pos i) hi (by omega)
        field_simp [hne]; ring

/-- Exact rank-2 singleton-resonance residue factorization `B = c (g ∧ f)`. -/
theorem resMat_eq_singleton_wedge (L k : ℕ) (hk1 : 0 < k) (hk2 : k ≤ L) :
    ∀ i j, i < j → j ≤ L →
      resMat L 0 k ⟨hk1, hk2⟩ i j =
        wedge (fun r => resMat L 0 k ⟨hk1, hk2⟩ 0 k * singG L k ⟨hk1, hk2⟩ r)
          (singF L k ⟨hk1, hk2⟩) i j := by
  let f := singF L k ⟨hk1, hk2⟩
  let g := singG L k ⟨hk1, hk2⟩
  let c := resMat L 0 k ⟨hk1, hk2⟩ 0 k
  have hhom_base : Homogeneous L (sBar L 0 k ⟨hk1, hk2⟩) (dBar L) (wedge g f) := by
    intro i j hij hj
    have hstep := wedge_step (sBar L 0 k ⟨hk1, hk2⟩) (dBar L) g f i j
    symm
    apply eq_of_sub_eq_zero
    rw [hstep]
    unfold wedge
    rw [singF_step L k hk1 hk2 i (by omega), singF_step L k hk1 hk2 j hj,
      singG_step L k hk1 hk2 i (by omega), singG_step L k hk1 hk2 j hj]
    ring
  have hhom_scaled :
      Homogeneous L (sBar L 0 k ⟨hk1, hk2⟩) (dBar L) (wedge (fun r => c * g r) f) := by
    intro i j hij hj
    have hsc : ∀ a b, wedge (fun r => c * g r) f a b = c * wedge g f a b := fun a b => by
      unfold wedge; ring
    rw [hsc, hsc, hsc]
    linear_combination c * hhom_base i j hij hj
  refine residue_unique L 0 k (sBar L 0 k ⟨hk1, hk2⟩) (dBar L)
    (resMat L 0 k ⟨hk1, hk2⟩) (wedge (fun r => c * g r) f)
    (by simp [dBar, dQExt_zero])
    (fun i j hij hj hne => sBar_add_ne_zero L 0 k hk1 hk2 hij hj hne)
    (resMat_homogeneous L 0 k hk1 hk2) hhom_scaled
    (resMat_diag L 0 k ⟨hk1, hk2⟩) (fun i => by unfold wedge; ring) ?_
  unfold wedge
  simp only [g, f, singG, singF, singF_self, singG_self]
  ring

-- ============================================================================
-- 9. Unified Rank-2 Decomposition and Exterior-Power Simple-Pole Bound
-- ============================================================================

/-- On every hyperplane `t_{p,q} = 0` (`0 ≤ p < q ≤ L`), the kernel decomposes as
`Ω^Q = t_{p,q}⁻¹ (u ∧ v) + D` with `u, v, D` regular in `V_{p,q}`. -/
theorem exists_rank2_decomp (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) :
    ∃ (u v : ℕ → QField L),
      (∀ i, u i ∈ regSubring L p q ⟨by omega, hq⟩) ∧
      (∀ i, v i ∈ regSubring L p q ⟨by omega, hq⟩) ∧
      (∀ i j, i < j → j ≤ L →
        omegaQ L i j - (algebraMap (QPoly L) (QField L) (tPolyQ L p q))⁻¹ * wedge u v i j ∈
          regSubring L p q ⟨by omega, hq⟩) := by
  have htne : algebraMap (QPoly L) (QField L) (tPolyQ L p q) ≠ 0 := fun h =>
    tPolyQ_ne_zero L hpq hq ((IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h))
  by_cases hp : p = 0
  · subst hp
    let c := resMat L 0 q ⟨hpq, hq⟩ 0 q
    let u : ℕ → QField L := fun r => c * singG L q ⟨hpq, hq⟩ r
    let v : ℕ → QField L := singF L q ⟨hpq, hq⟩
    have hc_fix : FixedByRed L 0 q ⟨hpq, hq⟩ c := by
      rw [show c = redVal L 0 q ⟨hpq, hq⟩
        (algebraMap (QPoly L) (QField L) (tPolyQ L 0 q) * omegaQ L 0 q) from
        resMat_of_lt L 0 q ⟨hpq, hq⟩ hpq]
      exact fixedByRed_redVal L 0 q hpq hq (t_mul_omegaQ_mem_regSubring L 0 q hpq hq 0 q hpq hq)
    have hu_fix : ∀ i, FixedByRed L 0 q ⟨hpq, hq⟩ (u i) := fun i =>
      fixedByRed_mul L 0 q ⟨hpq, hq⟩ hc_fix (singG_fixed L q hpq hq i)
    have hv_fix : ∀ i, FixedByRed L 0 q ⟨hpq, hq⟩ (v i) := fun i =>
      singF_fixed L q hpq hq i
    refine ⟨u, v, fun i => (hu_fix i).1, fun i => (hv_fix i).1, ?_⟩
    intro i j hij hj
    have hwedge_fix : FixedByRed L 0 q ⟨hpq, hq⟩ (wedge u v i j) :=
      fixedByRed_sub L 0 q ⟨hpq, hq⟩
        (fixedByRed_mul L 0 q ⟨hpq, hq⟩ (hu_fix i) (hv_fix j))
        (fixedByRed_mul L 0 q ⟨hpq, hq⟩ (hv_fix i) (hu_fix j))
    have hdiff_mem :
        algebraMap (QPoly L) (QField L) (tPolyQ L 0 q) * omegaQ L i j - wedge u v i j ∈
          regSubring L 0 q ⟨hpq, hq⟩ :=
      (regSubring L 0 q ⟨hpq, hq⟩).sub_mem
        (t_mul_omegaQ_mem_regSubring L 0 q hpq hq i j hij hj) hwedge_fix.1
    have hdiff_red :
        redVal L 0 q ⟨hpq, hq⟩
          (algebraMap (QPoly L) (QField L) (tPolyQ L 0 q) * omegaQ L i j - wedge u v i j) = 0 := by
      rw [redVal_sub L 0 q ⟨hpq, hq⟩ (t_mul_omegaQ_mem_regSubring L 0 q hpq hq i j hij hj)
        hwedge_fix.1, hwedge_fix.2, ← resMat_of_lt L 0 q ⟨hpq, hq⟩ hij,
        resMat_eq_singleton_wedge L q hpq hq i j hij hj, sub_self]
    have hdiv := div_t_mem_regSubring_of_redVal_eq_zero L 0 q hpq hq hdiff_mem hdiff_red
    have heq :
        omegaQ L i j - (algebraMap (QPoly L) (QField L) (tPolyQ L 0 q))⁻¹ * wedge u v i j =
        (algebraMap (QPoly L) (QField L) (tPolyQ L 0 q) * omegaQ L i j - wedge u v i j) /
          algebraMap (QPoly L) (QField L) (tPolyQ L 0 q) := by
      field_simp [htne]
    rwa [heq]
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
    let Bpq := resMat L p q ⟨by omega, hq⟩ p q
    let u : ℕ → QField L := fun r => Bpq * pairEigenvec L p q ⟨by omega, hq⟩ p r
    let v : ℕ → QField L := pairEigenvec L p q ⟨by omega, hq⟩ q
    have hB_fix : FixedByRed L p q ⟨by omega, hq⟩ Bpq := by
      rw [show Bpq = redVal L p q ⟨by omega, hq⟩
        (algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L p q) from
        resMat_of_lt L p q ⟨by omega, hq⟩ hpq]
      exact fixedByRed_redVal L p q hpq hq (t_mul_omegaQ_mem_regSubring L p q hpq hq p q hpq hq)
    have hu_fix : ∀ i, FixedByRed L p q ⟨by omega, hq⟩ (u i) := fun i =>
      fixedByRed_mul L p q ⟨by omega, hq⟩ hB_fix (pairEigenvec_fixed L p q hp_pos hpq hq p (Or.inl rfl) i)
    have hv_fix : ∀ i, FixedByRed L p q ⟨by omega, hq⟩ (v i) := fun i =>
      pairEigenvec_fixed L p q hp_pos hpq hq q (Or.inr rfl) i
    refine ⟨u, v, fun i => (hu_fix i).1, fun i => (hv_fix i).1, ?_⟩
    intro i j hij hj
    have hwedge_fix : FixedByRed L p q ⟨by omega, hq⟩ (wedge u v i j) :=
      fixedByRed_sub L p q ⟨by omega, hq⟩
        (fixedByRed_mul L p q ⟨by omega, hq⟩ (hu_fix i) (hv_fix j))
        (fixedByRed_mul L p q ⟨by omega, hq⟩ (hv_fix i) (hu_fix j))
    have hdiff_mem :
        algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L i j - wedge u v i j ∈
          regSubring L p q ⟨by omega, hq⟩ :=
      (regSubring L p q ⟨by omega, hq⟩).sub_mem
        (t_mul_omegaQ_mem_regSubring L p q hpq hq i j hij hj) hwedge_fix.1
    have hdiff_red :
        redVal L p q ⟨by omega, hq⟩
          (algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L i j - wedge u v i j) = 0 := by
      rw [redVal_sub L p q ⟨by omega, hq⟩ (t_mul_omegaQ_mem_regSubring L p q hpq hq i j hij hj)
        hwedge_fix.1, hwedge_fix.2, ← resMat_of_lt L p q ⟨by omega, hq⟩ hij,
        resMat_eq_pair_wedge L p q hp_pos hpq hq i j hij hj, sub_self]
    have hdiv := div_t_mem_regSubring_of_redVal_eq_zero L p q hpq hq hdiff_mem hdiff_red
    have heq :
        omegaQ L i j - (algebraMap (QPoly L) (QField L) (tPolyQ L p q))⁻¹ * wedge u v i j =
        (algebraMap (QPoly L) (QField L) (tPolyQ L p q) * omegaQ L i j - wedge u v i j) /
          algebraMap (QPoly L) (QField L) (tPolyQ L p q) := by
      field_simp [htne]
    rwa [heq]

/-- Simple-pole bound for every principal Pfaffian `Pf(Ω^Q_T)` on every hyperplane `t_{p,q} = 0`,
proved via `exterior_pole_affine` and `topCoeff_bivector_pow`. -/
theorem t_mul_pfaffian_omegaQ_mem_regSubring (L p q : ℕ) (hpq : p < q) (hq : q ≤ L)
    (m : ℕ) (T : Fin (2 * m) ↪o ℕ) (hTle : ∀ a, T a ≤ L) :
    algebraMap (QPoly L) (QField L) (tPolyQ L p q) *
      pfaffian m (fun a b => omegaQ L (T a) (T b)) ∈
      regSubring L p q ⟨by omega, hq⟩ := by
  let tF : QField L := algebraMap (QPoly L) (QField L) (tPolyQ L p q)
  have htne : tF ≠ 0 := fun h =>
    tPolyQ_ne_zero L hpq hq ((IsFractionRing.injective (QPoly L) (QField L)) (by simpa [tF] using h))
  cases m with
  | zero =>
    rw [pfaffian_zero, mul_one]
    exact algebraMap_mem_regSubring L p q ⟨by omega, hq⟩ (tPolyQ L p q)
  | succ k =>
    obtain ⟨u, v, hu, hv, hD⟩ := exists_rank2_decomp L p q hpq hq
    let D : Fin (2 * (k + 1)) → Fin (2 * (k + 1)) → QField L :=
      fun a b => omegaQ L (T a) (T b) - tF⁻¹ * wedge u v (T a) (T b)
    let uT : Fin (2 * (k + 1)) → QField L := fun a => u (T a)
    let vT : Fin (2 * (k + 1)) → QField L := fun a => v (T a)
    let W : Fin (2 * (k + 1)) → Fin (2 * (k + 1)) → QField L :=
      fun a b => uT a * vT b - vT a * uT b
    let X := bivector (QField L) (2 * (k + 1)) D
    let Y := bivector (QField L) (2 * (k + 1)) W
    have hY_eq : Y = ExteriorAlgebra.ι (QField L) uT * ExteriorAlgebra.ι (QField L) vT :=
      bivector_wedge (QField L) (2 * (k + 1)) uT vT
    have hSplit :
        bivector (QField L) (2 * (k + 1)) (fun a b => omegaQ L (T a) (T b)) =
          X + ExteriorAlgebra.ι (QField L) (tF⁻¹ • uT) * ExteriorAlgebra.ι (QField L) vT := by
      have hdecomp : (fun a b => omegaQ L (T a) (T b)) = fun a b => D a b + tF⁻¹ * W a b := by
        funext a b; dsimp [D, W, uT, vT, wedge]; ring
      rw [hdecomp, bivector_add, bivector_smul]
      change X + tF⁻¹ • Y = _
      rw [hY_eq]
      congr 1
      rw [map_smul, smul_mul_assoc]
    have hpow :
        (bivector (QField L) (2 * (k + 1)) (fun a b => omegaQ L (T a) (T b))) ^ (k + 1) =
          X ^ (k + 1) + (k + 1) •
            (X ^ k * (ExteriorAlgebra.ι (QField L) (tF⁻¹ • uT) * ExteriorAlgebra.ι (QField L) vT)) := by
      rw [hSplit]
      exact exterior_pole_affine (upperPairs (2 * (k + 1)))
        (fun e => D e.1 e.2) (fun e => stdBasis e.1) (fun e => stdBasis e.2)
        (tF⁻¹ • uT) vT k
    have ht_pow :
        tF • (bivector (QField L) (2 * (k + 1)) (fun a b => omegaQ L (T a) (T b))) ^ (k + 1) =
          tF • X ^ (k + 1) + (k + 1) • (X ^ k * Y) := by
      rw [hpow, smul_add]
      congr 1
      rw [smul_comm, ← mul_smul_comm, map_smul, smul_mul_assoc, ← mul_smul,
        mul_inv_cancel₀ htne, one_smul, hY_eq]
    -- Apply `topCoeff` to `ht_pow`.
    have htop := congrArg (topCoeff (QField L) (2 * (k + 1))) ht_pow
    rw [map_smul, smul_eq_mul, topCoeff_bivector_pow, map_add, map_smul, smul_eq_mul,
      map_nsmul] at htop
    have hX_mem :
        topCoeff (QField L) (2 * (k + 1)) (X ^ (k + 1)) ∈ regSubring L p q ⟨by omega, hq⟩ := by
      rw [bivector_pow_eq_list_prod]
      refine topCoeff_list_prod_bivector_mem_subring (regSubring L p q ⟨by omega, hq⟩) (k + 1)
        (fun _ => D) ?_
      intro _ a b hab
      exact hD (T a) (T b) (T.strictMono hab) (hTle b)
    have hXY_mem :
        topCoeff (QField L) (2 * (k + 1)) (X ^ k * Y) ∈ regSubring L p q ⟨by omega, hq⟩ := by
      let Aseq : Fin (k + 1) → Fin (2 * (k + 1)) → Fin (2 * (k + 1)) → QField L :=
        fun r => if r.val < k then D else W
      have hprod_eq : X ^ k * Y =
          (List.ofFn (fun r : Fin (k + 1) => bivector (QField L) (2 * (k + 1)) (Aseq r))).prod := by
        have hlist :
            List.ofFn (fun r : Fin (k + 1) => bivector (QField L) (2 * (k + 1)) (Aseq r)) =
              List.ofFn (fun _ : Fin k => X) ++ [Y] := by
          refine List.ext_getElem ?_ ?_
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
            by_cases hik : i < k
            · rw [dite_eq_left hik]
              simp [Aseq, hik, X]
            · rw [dite_eq_right hik]
              have hik' : i = k := by simp at hi1; omega
              simp [Aseq, hik', Y]
        rw [hlist, List.prod_append, List.prod_singleton, ← bivector_pow_eq_list_prod]
      rw [hprod_eq]
      refine topCoeff_list_prod_bivector_mem_subring (regSubring L p q ⟨by omega, hq⟩) (k + 1)
        Aseq ?_
      intro r a b hab
      dsimp [Aseq]
      split_ifs
      · exact hD (T a) (T b) (T.strictMono hab) (hTle b)
      · exact (regSubring L p q ⟨by omega, hq⟩).sub_mem
          ((regSubring L p q ⟨by omega, hq⟩).mul_mem (hu (T a)) (hv (T b)))
          ((regSubring L p q ⟨by omega, hq⟩).mul_mem (hv (T a)) (hu (T b)))
    have hrhs_mem :
        tF * (((k + 1).factorial : QField L) *
          pfaffian (k + 1) (fun a b => omegaQ L (T a) (T b))) ∈
          regSubring L p q ⟨by omega, hq⟩ := by
      rw [htop]
      refine (regSubring L p q ⟨by omega, hq⟩).add_mem
        ((regSubring L p q ⟨by omega, hq⟩).mul_mem
          (algebraMap_mem_regSubring L p q ⟨by omega, hq⟩ (tPolyQ L p q)) hX_mem) ?_
      rw [nsmul_eq_mul]
      exact (regSubring L p q ⟨by omega, hq⟩).mul_mem (natCast_mem _ (k + 1)) hXY_mem
    -- Divide out `(k + 1)!` using `algebraMap (C (((k + 1).factorial : ℚ)⁻¹)) ∈ regSubring`.
    have hfact_inv_mem :
        algebraMap (QPoly L) (QField L) (MvPolynomial.C (((k + 1).factorial : ℚ)⁻¹)) ∈
          regSubring L p q ⟨by omega, hq⟩ :=
      algebraMap_mem_regSubring L p q ⟨by omega, hq⟩ _
    have hfact_ne : ((k + 1).factorial : QField L) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    have hmul_inv :
        algebraMap (QPoly L) (QField L) (MvPolynomial.C (((k + 1).factorial : ℚ)⁻¹)) *
          (tF * (((k + 1).factorial : QField L) *
            pfaffian (k + 1) (fun a b => omegaQ L (T a) (T b)))) =
          tF * pfaffian (k + 1) (fun a b => omegaQ L (T a) (T b)) := by
      have hcast : algebraMap (QPoly L) (QField L) (MvPolynomial.C (((k + 1).factorial : ℚ)⁻¹)) *
          ((k + 1).factorial : QField L) = 1 := by
        have h1 : ((k + 1).factorial : QField L) =
            algebraMap (QPoly L) (QField L) (MvPolynomial.C ((k + 1).factorial : ℚ)) := by
          simp
        rw [h1, ← map_mul, ← map_mul, inv_mul_cancel₀
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))), map_one, map_one]
      calc
        _ = (algebraMap (QPoly L) (QField L) (MvPolynomial.C (((k + 1).factorial : ℚ)⁻¹)) *
              ((k + 1).factorial : QField L)) *
            (tF * pfaffian (k + 1) (fun a b => omegaQ L (T a) (T b))) := by ring
        _ = _ := by rw [hcast, one_mul]
    rw [← hmul_inv]
    exact (regSubring L p q ⟨by omega, hq⟩).mul_mem hfact_inv_mem hrhs_mem

-- ============================================================================
-- 10. Global Rational Polynomial Bound `Z_L * W(S), Z_L * v_L(η) ∈ ℚ[α, β]`
--     and Exact Non-Cancellation Witnesses
-- ============================================================================

/-- Euclid-style prime-power divisibility helper in any integral domain. -/
lemma prime_pow_dvd_of_dvd_mul_of_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    {p a b : R} (hp : Prime p) (hnb : ¬ p ∣ b) :
    ∀ k : ℕ, p ^ k ∣ a * b → p ^ k ∣ a
  | 0, _ => by rw [pow_zero]; exact one_dvd a
  | k + 1, hdvd => by
    have hp1 : p ∣ a * b := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) hdvd
    have hpa : p ∣ a := (hp.dvd_or_dvd hp1).resolve_right hnb
    obtain ⟨a', rfl⟩ := hpa
    have hk : p ^ k ∣ a' * b := by
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, ?_⟩
      apply mul_left_cancel₀ hp.ne_zero
      calc
        p * (a' * b) = p * a' * b := by ring
        _ = p ^ (k + 1) * c := hc
        _ = p * (p ^ k * c) := by rw [pow_succ']; ring
    obtain ⟨q, hq⟩ := prime_pow_dvd_of_dvd_mul_of_not_dvd hp hnb k hk
    exact ⟨q, by rw [hq, pow_succ']; ring⟩

/-- Product of pairwise non-associate primes divides `P` whenever every factor divides `P`. -/
lemma prod_dvd_of_prime_list {R : Type*} [CommRing R] [IsDomain R]
    (fs : List R) (hprime : ∀ f ∈ fs, Prime f)
    (hcoprime : fs.Pairwise (fun f g => ¬ f ∣ g))
    (k : ℕ) (P : R) (hdvd : ∀ f ∈ fs, f ^ k ∣ P) :
    (fs.map (· ^ k)).prod ∣ P := by
  induction fs generalizing P with
  | nil => simp
  | cons f rest ih =>
    simp only [List.map_cons, List.prod_cons]
    have hf_prime : Prime f := hprime f List.mem_cons_self
    have hfk : f ^ k ∣ P := hdvd f List.mem_cons_self
    obtain ⟨Q, rfl⟩ := hfk
    refine mul_dvd_mul_left (f ^ k) ?_
    refine ih (fun g hg => hprime g (List.mem_cons_of_mem f hg))
      (List.pairwise_cons.mp hcoprime).2 Q ?_
    intro g hg
    have hg_prime : Prime g := hprime g (List.mem_cons_of_mem f hg)
    have hnot_fg : ¬ f ∣ g := (List.pairwise_cons.mp hcoprime).1 g hg
    have hnot_gf : ¬ g ∣ f := by
      intro hgf
      -- If `g ∣ f` and `f` is prime, then `g` is associate to `f`, so `f ∣ g`!
      obtain ⟨u, hu⟩ := hgf
      rcases hf_prime.irreducible.isUnit_or_isUnit hu with hgu | huu
      · exact hg_prime.not_isUnit hgu
      · obtain ⟨u', hu'⟩ := huu.exists_right_inv
        exact hnot_fg ⟨u', by rw [hu, mul_assoc, hu', mul_one]⟩
    have hnot_gfk : ¬ g ∣ f ^ k := fun h => hnot_gf (hg_prime.dvd_of_dvd_pow h)
    have hgk : g ^ k ∣ Q * f ^ k := by
      rw [mul_comm]; exact hdvd g (List.mem_cons_of_mem f hg)
    exact prime_pow_dvd_of_dvd_mul_of_not_dvd hg_prime hnot_gfk k hgk

/-- List of all `L + L*(L-1)/2` index pairs `(p, q)` with `0 ≤ p < q ≤ L`. -/
def allHyperplanePairs (L : ℕ) : List (ℕ × ℕ) :=
  ((Finset.Icc 0 L ×ˢ Finset.Icc 0 L).filter (fun e : ℕ × ℕ => e.1 < e.2)).toList

lemma mem_allHyperplanePairs (L : ℕ) (e : ℕ × ℕ) :
    e ∈ allHyperplanePairs L ↔ e.1 < e.2 ∧ e.2 ≤ L := by
  simp only [allHyperplanePairs, Finset.mem_toList, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc]
  omega

lemma nodup_allHyperplanePairs (L : ℕ) : (allHyperplanePairs L).Nodup :=
  Finset.nodup_toList _

lemma prod_tPolyQ_allHyperplanePairs (L : ℕ) :
    ((allHyperplanePairs L).map (fun e => tPolyQ L e.1 e.2)).prod = partitionPolyQ L := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.Icc 0 L ×ˢ Finset.Icc 0 L).filter (fun e : ℕ × ℕ => e.1 < e.2)
  have hlist : ((allHyperplanePairs L).map (fun e => tPolyQ L e.1 e.2)).prod =
      ∏ e ∈ S, tPolyQ L e.1 e.2 := by
    rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← Multiset.map_coe, allHyperplanePairs,
      Finset.coe_toList]
  rw [hlist, ← Finset.prod_filter_mul_prod_filter_not S (fun e => e.1 = 0)]
  unfold partitionPolyQ
  congr 1
  · symm
    refine Finset.prod_nbij (fun i : Fin L => (0, i.val + 1)) ?_ ?_ ?_ ?_
    · intro i _
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, trivial⟩
    · intro a _ b _ h
      have hv : a.val + 1 = b.val + 1 := congrArg Prod.snd h
      exact Fin.ext (by omega)
    · intro e he
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at he
      refine ⟨⟨e.2 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      · exact he.2.symm
      · dsimp; omega
    · intro i _
      have hi : 0 < i.val + 1 ∧ i.val + 1 ≤ L := ⟨by omega, by omega⟩
      simp [tPolyQ, sQPolyExt, hi]
  · symm
    refine Finset.prod_nbij (fun p : Fin L × Fin L => (p.1.val + 1, p.2.val + 1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [pairFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩
    · intro a _ b _ h
      have h1 : a.1.val + 1 = b.1.val + 1 := congrArg Prod.fst h
      have h2 : a.2.val + 1 = b.2.val + 1 := congrArg Prod.snd h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro e he
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at he
      refine ⟨(⟨e.1 - 1, by omega⟩, ⟨e.2 - 1, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_coe, pairFinset, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and]
        show e.1 - 1 < e.2 - 1
        omega
      · ext <;> dsimp <;> omega
    · intro p _
      have h1 : 0 < p.1.val + 1 ∧ p.1.val + 1 ≤ L := ⟨by omega, by omega⟩
      have h2 : 0 < p.2.val + 1 ∧ p.2.val + 1 ≤ L := ⟨by omega, by omega⟩
      simp [tPolyQ, sQPolyExt, h1, h2]

lemma partitionPolyQ_eq_t_mul_rest (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) :
    ∃ Zrest : QPoly L,
      partitionPolyQ L = tPolyQ L p q * Zrest ∧
      piHyp L p q ⟨by omega, hq⟩ Zrest ≠ 0 := by
  have hmem : (p, q) ∈ allHyperplanePairs L := (mem_allHyperplanePairs L (p, q)).mpr ⟨hpq, hq⟩
  have hnodup := nodup_allHyperplanePairs L
  let rest := (allHyperplanePairs L).erase (p, q)
  have hperm : (allHyperplanePairs L).Perm ((p, q) :: rest) :=
    List.perm_cons_erase hmem
  refine ⟨(rest.map (fun e => tPolyQ L e.1 e.2)).prod, ?_, ?_⟩
  · rw [← prod_tPolyQ_allHyperplanePairs L]
    have hmap : ((allHyperplanePairs L).map (fun e => tPolyQ L e.1 e.2)).Perm
        (tPolyQ L p q :: rest.map (fun e => tPolyQ L e.1 e.2)) :=
      hperm.map _
    exact (hmap.prod_eq).trans (List.prod_cons)
  · rw [map_list_prod]
    refine List.prod_ne_zero ?_
    intro hx
    obtain ⟨y, hy, hy0⟩ := List.mem_map.mp hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    have hmem_e : e ∈ allHyperplanePairs L := List.mem_of_mem_erase he
    have hne : e ≠ (p, q) := by
      intro heq
      subst heq
      have hnd := (List.nodup_cons.mp (hperm.nodup_iff.mp hnodup)).1
      exact hnd he
    have hcond := (mem_allHyperplanePairs L e).mp hmem_e
    exact piHyp_tPolyQ_ne_zero L p q hpq hq hcond.1 hcond.2 hne hy0

/-- Global rational polynomial bound in `(S, D)` coordinates:
for every strictly increasing sublist `T` of `{0, ..., L}` of even length `2m`,
`Z_Q * Pf(Ω^Q_T)` lies in `QPoly L`. -/
theorem partitionPolyQ_mul_pfaffian_mem_QPoly (L m : ℕ)
    (T : Fin (2 * m) ↪o ℕ) (hTle : ∀ a, T a ≤ L) :
    ∃ P : QPoly L,
      algebraMap (QPoly L) (QField L) (partitionPolyQ L) *
        pfaffian m (fun a b => omegaQ L (T a) (T b)) =
      algebraMap (QPoly L) (QField L) P := by
  obtain ⟨P0, k, hPk⟩ := pfaffian_omegaQ_eq_div_partitionPolyQ_pow L m T
  have hZne_poly : partitionPolyQ L ≠ 0 := by
    rw [← prod_tPolyQ_allHyperplanePairs L]
    refine List.prod_ne_zero ?_
    intro hx
    obtain ⟨e, he, he0⟩ := List.mem_map.mp hx
    have hc := (mem_allHyperplanePairs L e).mp he
    exact tPolyQ_ne_zero L hc.1 hc.2 he0
  have hZne : algebraMap (QPoly L) (QField L) (partitionPolyQ L) ≠ 0 := fun h =>
    hZne_poly ((IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h))
  cases k with
  | zero =>
    refine ⟨partitionPolyQ L * P0, ?_⟩
    rw [hPk, pow_zero, map_one, div_one, map_mul]
  | succ k' =>
    -- Show every hyperplane prime power `t_{p,q}^{k'}` divides `P0`.
    have hdvd_each : ∀ e ∈ allHyperplanePairs L, (tPolyQ L e.1 e.2) ^ k' ∣ P0 := by
      intro e he
      have hc := (mem_allHyperplanePairs L e).mp he
      have hreg := t_mul_pfaffian_omegaQ_mem_regSubring L e.1 e.2 hc.1 hc.2 m T hTle
      rcases hreg with ⟨num, den, hden, hreq⟩
      obtain ⟨Zrest, hZeq, hZrest_ne⟩ := partitionPolyQ_eq_t_mul_rest L e.1 e.2 hc.1 hc.2
      have hden_ne : algebraMap (QPoly L) (QField L) den ≠ 0 := fun h => hden <| by
        have : den = 0 := (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
        simp [this]
      rw [hPk] at hreq
      have hcross_field :
          algebraMap (QPoly L) (QField L) (tPolyQ L e.1 e.2 * P0 * den) =
            algebraMap (QPoly L) (QField L) (num * partitionPolyQ L ^ (k' + 1)) := by
        simp only [map_mul, map_pow]
        have h1 : algebraMap (QPoly L) (QField L) (tPolyQ L e.1 e.2) *
            (algebraMap (QPoly L) (QField L) P0 /
              algebraMap (QPoly L) (QField L) (partitionPolyQ L) ^ (k' + 1)) =
            algebraMap (QPoly L) (QField L) num / algebraMap (QPoly L) (QField L) den := by
          simpa [map_pow] using hreq
        have hZpow : algebraMap (QPoly L) (QField L) (partitionPolyQ L) ^ (k' + 1) ≠ 0 :=
          pow_ne_zero _ hZne
        calc
          algebraMap (QPoly L) (QField L) (tPolyQ L e.1 e.2) *
              algebraMap (QPoly L) (QField L) P0 * algebraMap (QPoly L) (QField L) den
              = (algebraMap (QPoly L) (QField L) (tPolyQ L e.1 e.2) *
                  (algebraMap (QPoly L) (QField L) P0 /
                    algebraMap (QPoly L) (QField L) (partitionPolyQ L) ^ (k' + 1))) *
                algebraMap (QPoly L) (QField L) den *
                algebraMap (QPoly L) (QField L) (partitionPolyQ L) ^ (k' + 1) := by
                field_simp [hZpow]
          _ = (algebraMap (QPoly L) (QField L) num / algebraMap (QPoly L) (QField L) den) *
                algebraMap (QPoly L) (QField L) den *
                algebraMap (QPoly L) (QField L) (partitionPolyQ L) ^ (k' + 1) := by rw [h1]
          _ = algebraMap (QPoly L) (QField L) num *
                algebraMap (QPoly L) (QField L) (partitionPolyQ L) ^ (k' + 1) := by
                field_simp [hden_ne]
      have hcross : tPolyQ L e.1 e.2 * P0 * den = num * partitionPolyQ L ^ (k' + 1) :=
        IsFractionRing.injective (QPoly L) (QField L) hcross_field
      rw [hZeq, mul_pow, pow_succ' (tPolyQ L e.1 e.2) k'] at hcross
      have hcancel : P0 * den = (tPolyQ L e.1 e.2) ^ k' * (num * Zrest ^ (k' + 1)) := by
        apply mul_left_cancel₀ (tPolyQ_ne_zero L hc.1 hc.2)
        linear_combination hcross
      have hnot_dvd_den : ¬ tPolyQ L e.1 e.2 ∣ den := by
        rw [← piHyp_eq_zero_iff_dvd L e.1 e.2 hc.1 hc.2]
        exact hden
      exact prime_pow_dvd_of_dvd_mul_of_not_dvd (prime_tPolyQ L e.1 e.2 hc.1 hc.2)
        hnot_dvd_den k' ⟨num * Zrest ^ (k' + 1), hcancel⟩
    -- Combine all prime-power divisibilities into `(partitionPolyQ L) ^ k' ∣ P0`.
    have hprime_list : ∀ f ∈ (allHyperplanePairs L).map (fun e => tPolyQ L e.1 e.2), Prime f := by
      intro f hf
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
      have hc := (mem_allHyperplanePairs L e).mp he
      exact prime_tPolyQ L e.1 e.2 hc.1 hc.2
    have hcoprime_list :
        ((allHyperplanePairs L).map (fun e => tPolyQ L e.1 e.2)).Pairwise (fun f g => ¬ f ∣ g) := by
      rw [List.pairwise_map]
      have hpw : (allHyperplanePairs L).Pairwise (fun e₁ e₂ => e₁ ≠ e₂) :=
        nodup_allHyperplanePairs L
      have hsub : ∀ e₁ ∈ allHyperplanePairs L, ∀ e₂ ∈ allHyperplanePairs L,
          e₁ ≠ e₂ → ¬ tPolyQ L e₁.1 e₁.2 ∣ tPolyQ L e₂.1 e₂.2 := by
        intro e₁ h1 e₂ h2 hne
        have hc1 := (mem_allHyperplanePairs L e₁).mp h1
        have hc2 := (mem_allHyperplanePairs L e₂).mp h2
        rw [← piHyp_eq_zero_iff_dvd L e₁.1 e₁.2 hc1.1 hc1.2]
        exact piHyp_tPolyQ_ne_zero L e₁.1 e₁.2 hc1.1 hc1.2 hc2.1 hc2.2 hne.symm
      exact hpw.imp_of_mem (fun {a b} ha hb hab => hsub a ha b hb hab)
    have hpow_dvd :
        (((allHyperplanePairs L).map (fun e => tPolyQ L e.1 e.2)).map (· ^ k')).prod ∣ P0 := by
      refine prod_dvd_of_prime_list _ hprime_list hcoprime_list k' P0 ?_
      intro f hf
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
      exact hdvd_each e he
    have hprod_pow :
        (((allHyperplanePairs L).map (fun e => tPolyQ L e.1 e.2)).map (· ^ k')).prod =
          partitionPolyQ L ^ k' := by
      rw [← prod_tPolyQ_allHyperplanePairs L]
      clear hpow_dvd hcoprime_list hprime_list hdvd_each
      induction ((allHyperplanePairs L).map (fun e => tPolyQ L e.1 e.2)) with
      | nil => simp
      | cons a l ih => simp [mul_pow, ih]
    rw [hprod_pow] at hpow_dvd
    obtain ⟨Q, hQ⟩ := hpow_dvd
    refine ⟨Q, ?_⟩
    rw [hPk, hQ, pow_succ' (partitionPolyQ L) k', map_mul, map_mul, map_pow]
    have hZpow : algebraMap (QPoly L) (QField L) (partitionPolyQ L) ^ k' ≠ 0 :=
      pow_ne_zero _ hZne
    field_simp [hZne, hZpow]

/-- Every scaled spin moment `Z_L * W(S)` lies in `ℚ[α, β]` (via `qPolyToRateField L`). -/
theorem partitionPoly_mul_stationarySpinMoment_mem_QPoly (L : ℕ) (S : Finset (Fin L)) :
    ∃ Q : QPoly L,
      algebraMap (RatePoly L) (RateField L) (partitionPoly L) * stationarySpinMoment L S =
        qPolyToRateField L Q := by
  rw [stationarySpinMoment_eq_pfaffian]
  unfold pfaffianSpinMoment
  obtain ⟨P, hP⟩ := partitionPolyQ_mul_pfaffian_mem_QPoly L (halfCard S) (paddedEnum S)
    (paddedEnum_le S)
  refine ⟨sdToαβ L P, ?_⟩
  have h := congrArg (sdFieldEmb L) hP
  rw [map_mul, sdFieldEmb_algebraMap, sdFieldEmb_algebraMap, sdToRateField_partitionPolyQ,
    sdFieldEmb_pfaffian] at h
  exact h

/-- Every scaled stationary probability `Z_L * v_L(η)` lies in `ℚ[α, β]`. -/
theorem partitionPoly_mul_stationaryDist_mem_QPoly (L : ℕ) (η : Config L) :
    ∃ Q : QPoly L,
      algebraMap (RatePoly L) (RateField L) (partitionPoly L) * stationaryDist L η =
        qPolyToRateField L Q := by
  have hW : ∀ S : Finset (Fin L), ∃ Q : QPoly L,
      algebraMap (RatePoly L) (RateField L) (partitionPoly L) * stationarySpinMoment L S =
        qPolyToRateField L Q :=
    fun S => partitionPoly_mul_stationarySpinMoment_mem_QPoly L S
  choose Qfun hQfun using hW
  let Qsum : QPoly L :=
    MvPolynomial.C (((2 : ℚ) ^ L)⁻¹) *
      ∑ S : Finset (Fin L), spinProd (R := QPoly L) S η * Qfun S
  refine ⟨Qsum, ?_⟩
  have hspin : ∀ S : Finset (Fin L),
      qPolyToRateField L (spinProd (R := QPoly L) S η) = spinProd (R := RateField L) S η := by
    intro S
    unfold spinProd
    rw [map_prod]
    refine Finset.prod_congr rfl ?_
    intro i _
    cases η i <;> simp [spinSign]
  have h2pow : qPolyToRateField L (MvPolynomial.C (((2 : ℚ) ^ L)⁻¹)) =
      ((2 : RateField L) ^ L)⁻¹ := by
    simp [qPolyToRateField]
  unfold stationaryDist
  dsimp only [Qsum]
  rw [map_mul, h2pow, map_sum, ← mul_assoc, mul_comm (algebraMap _ _ _), mul_assoc,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro S _
  rw [map_mul, hspin S, ← hQfun S]
  ring

/-- Non-cancellation witness for every hyperplane `t_{p,q} = S_p + S_q` (`0 ≤ p < q ≤ L`):
`Ω^Q_{p,q} ∉ V_{p,q}`. -/
lemma omegaQ_notMem_regSubring (L p q : ℕ) (hpq : p < q) (hq : q ≤ L) :
    omegaQ L p q ∉ regSubring L p q ⟨by omega, hq⟩ := by
  intro hmem
  have hres0 : resMat L p q ⟨by omega, hq⟩ p q = 0 := by
    rw [resMat_of_lt L p q ⟨by omega, hq⟩ hpq,
      redVal_mul L p q ⟨by omega, hq⟩ (algebraMap_mem_regSubring L p q ⟨by omega, hq⟩ _) hmem,
      redVal_algebraMap, (piHyp_eq_zero_iff_dvd L p q hpq hq _).mpr dvd_rfl, map_zero, zero_mul]
  by_cases hp : p = 0
  · subst hp
    exact resMat_singleton_ne_zero L q hpq hq hres0
  · exact resMat_pair_ne_zero L p q (Nat.pos_of_ne_zero hp) hpq hq hres0

/-- Non-cancellation of singleton factor `s_k` in `Z_L * W({k})`. -/
theorem not_dvd_partitionPoly_mul_omega_singleton (L : ℕ) (k : Fin L) :
    ¬ ∃ R : RatePoly L,
      algebraMap (RatePoly L) (RateField L) (partitionPoly L) * omega L 0 (k.val + 1) =
        algebraMap (RatePoly L) (RateField L) (sPoly L k * R) := by
  rintro ⟨R, hR⟩
  have hk1 : 0 < k.val + 1 := Nat.succ_pos k.val
  have hk2 : k.val + 1 ≤ L := by omega
  obtain ⟨Zrest, hZeq, hZrest_ne⟩ := partitionPolyQ_eq_t_mul_rest L 0 (k.val + 1) hk1 hk2
  let RQ : QPoly L := αβToSD L (MvPolynomial.map (Int.castRingHom ℚ) R)
  have hRQ : sdToRateField L RQ = algebraMap (RatePoly L) (RateField L) R := by
    rw [sdToRateField, RingHom.comp_apply, sdToαβ_αβToSD, qPolyToRateField_map_int]
  have ht_eq : sdToRateField L (tPolyQ L 0 (k.val + 1)) =
      algebraMap (RatePoly L) (RateField L) (sPoly L k) := by
    have hk' : 0 < k.val + 1 ∧ k.val + 1 ≤ L := ⟨hk1, hk2⟩
    rw [tPolyQ, sQPolyExt_zero, zero_add]
    simp only [sQPolyExt, dite_eq_left hk']
    have hfin : (⟨k.val + 1 - 1, by omega⟩ : Fin L) = k := Fin.ext (Nat.add_sub_cancel k.val 1)
    rw [hfin, sdToRateField_X_α, sFrac]
  have hQeq :
      algebraMap (QPoly L) (QField L) (partitionPolyQ L) * omegaQ L 0 (k.val + 1) =
        algebraMap (QPoly L) (QField L) (tPolyQ L 0 (k.val + 1) * RQ) := by
    apply (sdFieldEmb L).injective
    rw [map_mul, sdFieldEmb_algebraMap, sdToRateField_partitionPolyQ, sdFieldEmb_omegaQ,
      sdFieldEmb_algebraMap, map_mul, ht_eq, hRQ, ← map_mul]
    exact hR
  rw [hZeq, map_mul, map_mul] at hQeq
  have htne : algebraMap (QPoly L) (QField L) (tPolyQ L 0 (k.val + 1)) ≠ 0 := fun h =>
    tPolyQ_ne_zero L hk1 hk2 ((IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h))
  have hZrest_field_ne : algebraMap (QPoly L) (QField L) Zrest ≠ 0 := fun h => hZrest_ne <| by
    have : Zrest = 0 := (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
    simp [this]
  have hcancel :
      algebraMap (QPoly L) (QField L) Zrest * omegaQ L 0 (k.val + 1) =
        algebraMap (QPoly L) (QField L) RQ := by
    apply mul_left_cancel₀ htne
    linear_combination hQeq
  have hmem : omegaQ L 0 (k.val + 1) ∈ regSubring L 0 (k.val + 1) ⟨hk1, hk2⟩ := by
    refine ⟨RQ, Zrest, hZrest_ne, ?_⟩
    exact (eq_div_iff hZrest_field_ne).mpr (by rw [mul_comm, hcancel])
  exact omegaQ_notMem_regSubring L 0 (k.val + 1) hk1 hk2 hmem

/-- Non-cancellation of pair factor `s_p + s_q` (`p < q`) in `Z_L * W({p, q})`. -/
theorem not_dvd_partitionPoly_mul_omega_pair (L : ℕ) {p q : Fin L} (hpq : p < q) :
    ¬ ∃ R : RatePoly L,
      algebraMap (RatePoly L) (RateField L) (partitionPoly L) * omega L (p.val + 1) (q.val + 1) =
        algebraMap (RatePoly L) (RateField L) ((sPoly L p + sPoly L q) * R) := by
  rintro ⟨R, hR⟩
  have hlt : p.val + 1 < q.val + 1 := by omega
  have hq2 : q.val + 1 ≤ L := by omega
  obtain ⟨Zrest, hZeq, hZrest_ne⟩ := partitionPolyQ_eq_t_mul_rest L (p.val + 1) (q.val + 1) hlt hq2
  let RQ : QPoly L := αβToSD L (MvPolynomial.map (Int.castRingHom ℚ) R)
  have hRQ : sdToRateField L RQ = algebraMap (RatePoly L) (RateField L) R := by
    rw [sdToRateField, RingHom.comp_apply, sdToαβ_αβToSD, qPolyToRateField_map_int]
  have ht_eq : sdToRateField L (tPolyQ L (p.val + 1) (q.val + 1)) =
      algebraMap (RatePoly L) (RateField L) (sPoly L p + sPoly L q) := by
    have hp' : 0 < p.val + 1 ∧ p.val + 1 ≤ L := ⟨by omega, by omega⟩
    have hq' : 0 < q.val + 1 ∧ q.val + 1 ≤ L := ⟨by omega, hq2⟩
    simp only [tPolyQ, sQPolyExt, dite_eq_left hp', dite_eq_left hq', map_add]
    have hfp : (⟨p.val + 1 - 1, by omega⟩ : Fin L) = p := Fin.ext (Nat.add_sub_cancel p.val 1)
    have hfq : (⟨q.val + 1 - 1, by omega⟩ : Fin L) = q := Fin.ext (Nat.add_sub_cancel q.val 1)
    rw [hfp, hfq, sdToRateField_X_α, sdToRateField_X_α, sFrac, sFrac]
  have hQeq :
      algebraMap (QPoly L) (QField L) (partitionPolyQ L) * omegaQ L (p.val + 1) (q.val + 1) =
        algebraMap (QPoly L) (QField L) (tPolyQ L (p.val + 1) (q.val + 1) * RQ) := by
    apply (sdFieldEmb L).injective
    rw [map_mul, sdFieldEmb_algebraMap, sdToRateField_partitionPolyQ, sdFieldEmb_omegaQ,
      sdFieldEmb_algebraMap, map_mul, ht_eq, hRQ, ← map_mul]
    exact hR
  rw [hZeq, map_mul, map_mul] at hQeq
  have htne : algebraMap (QPoly L) (QField L) (tPolyQ L (p.val + 1) (q.val + 1)) ≠ 0 := fun h =>
    tPolyQ_ne_zero L hlt hq2 ((IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h))
  have hZrest_field_ne : algebraMap (QPoly L) (QField L) Zrest ≠ 0 := fun h => hZrest_ne <| by
    have : Zrest = 0 := (IsFractionRing.injective (QPoly L) (QField L)) (by simpa using h)
    simp [this]
  have hcancel :
      algebraMap (QPoly L) (QField L) Zrest * omegaQ L (p.val + 1) (q.val + 1) =
        algebraMap (QPoly L) (QField L) RQ := by
    apply mul_left_cancel₀ htne
    linear_combination hQeq
  have hmem : omegaQ L (p.val + 1) (q.val + 1) ∈ regSubring L (p.val + 1) (q.val + 1) ⟨by omega, hq2⟩ := by
    refine ⟨RQ, Zrest, hZrest_ne, ?_⟩
    exact (eq_div_iff hZrest_field_ne).mpr (by rw [mul_comm, hcancel])
  exact omegaQ_notMem_regSubring L (p.val + 1) (q.val + 1) hlt hq2 hmem

end

end AyyerGlauber

