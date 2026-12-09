import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Tactic

/-!
Algebraic steps in the pole argument. Natural-number indices make decreasing
index sums explicit. Stationarity and the matching expansion are in the written proof.
-/

namespace Glauber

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
  | h n ih =>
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

/-- All powers of a regular part plus a commuting square-zero pole part
are affine in the pole part. The scalar pole parameter can be absorbed in y. -/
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

/-- At every degree, adding a decomposable bivector to a two-form produces
only terms affine in that bivector. -/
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

#print axioms pair_wedge
#print axioms singleton_wedge
#print axioms residue_unique
#print axioms wedge_plucker
#print axioms decomposable_square
#print axioms square_zero_binomial
#print axioms exterior_pole_affine

end Glauber
