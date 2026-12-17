module

public import RefinedBMV.Basic

/-!
# Bidegree (4, 4) for Arbitrary Hermitian B (Proposition 3.2 and Corollary 1.1)

Formalizes Proposition 3.2, Table 1 (all 84 degree-6 monomials), the explicit 5x5
positive definite Gram matrix `M44` (with leading principal minors `[6, 23, 204, 364, 264]`),
the opposite-vertex PSD kernel decomposition, Corollary 1.1 (valid for EVERY positive semidefinite
`A >= 0` and EVERY Hermitian `B = B*`), and the complete equality characterization (`A B = B A`).
-/

@[expose] public section

namespace RefinedBMV

open Matrix Finset BigOperators
open scoped MatrixOrder ComplexOrder

noncomputable section

/-- Explicit 5x5 symmetric integer Gram matrix `M` of Proposition 3.2. -/
def M44 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![ 6, -1,  4, -4, -3;
     -1,  4, -2,  0,  0;
      4, -2, 12, -6, -6;
     -4,  0, -6,  6,  2;
     -3,  0, -6,  2,  6]

lemma M44_isHermitian : M44.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M44]

/-- Exact rational LDL^T sum-of-squares identity for `v^T M44 v`. -/
lemma M44_quad_eq (v : Fin 5 → ℝ) :
    v ⬝ᵥ (M44 *ᵥ v) =
      6 * (v 0 - 1 / 6 * v 1 + 2 / 3 * v 2 - 2 / 3 * v 3 - 1 / 2 * v 4) ^ 2 +
      23 / 6 * (v 1 - 8 / 23 * v 2 - 4 / 23 * v 3 - 3 / 23 * v 4) ^ 2 +
      204 / 23 * (v 2 - 41 / 102 * v 3 - 8 / 17 * v 4) ^ 2 +
      91 / 51 * (v 3 - 90 / 91 * v 4) ^ 2 +
      66 / 91 * (v 4) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, M44, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val]
  ring

/-- `M44` is strictly positive definite (`M ≻ 0`), certified by exact Cholesky/LDL^T pivots
`[6, 23/6, 204/23, 91/51, 66/91]` (corresponding to leading minors `[6, 23, 204, 364, 264]`). -/
theorem M44_posDef : M44.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨M44_isHermitian, fun v hv => ?_⟩
  simp only [star_trivial]
  rw [M44_quad_eq]
  have h0 : 0 ≤ 6 * (v 0 - 1 / 6 * v 1 + 2 / 3 * v 2 - 2 / 3 * v 3 - 1 / 2 * v 4) ^ 2 := by positivity
  have h1 : 0 ≤ 23 / 6 * (v 1 - 8 / 23 * v 2 - 4 / 23 * v 3 - 3 / 23 * v 4) ^ 2 := by positivity
  have h2 : 0 ≤ 204 / 23 * (v 2 - 41 / 102 * v 3 - 8 / 17 * v 4) ^ 2 := by positivity
  have h3 : 0 ≤ 91 / 51 * (v 3 - 90 / 91 * v 4) ^ 2 := by positivity
  have h4 : 0 ≤ 66 / 91 * (v 4) ^ 2 := by positivity
  have hnn : 0 ≤
      6 * (v 0 - 1 / 6 * v 1 + 2 / 3 * v 2 - 2 / 3 * v 3 - 1 / 2 * v 4) ^ 2 +
      23 / 6 * (v 1 - 8 / 23 * v 2 - 4 / 23 * v 3 - 3 / 23 * v 4) ^ 2 +
      204 / 23 * (v 2 - 41 / 102 * v 3 - 8 / 17 * v 4) ^ 2 +
      91 / 51 * (v 3 - 90 / 91 * v 4) ^ 2 +
      66 / 91 * (v 4) ^ 2 := by linarith
  rcases lt_or_eq_of_le hnn with hlt | heq
  · exact hlt
  · exfalso
    have e4 : v 4 = 0 := by nlinarith
    have e3 : v 3 = 0 := by nlinarith
    have e2 : v 2 = 0 := by nlinarith
    have e1 : v 1 = 0 := by nlinarith
    have e0 : v 0 = 0 := by nlinarith
    apply hv
    funext k; fin_cases k <;> assumption

/-- Explicit feature vector `f_{a,b}(u) = (b^2 - a^2, ab - a^2, bu - a^2, au - a^2, u^2 - a^2)`. -/
def f44 (a b u : ℝ) : Fin 5 → ℝ :=
  ![b ^ 2 - a ^ 2, a * b - a ^ 2, b * u - a ^ 2, a * u - a ^ 2, u ^ 2 - a ^ 2]

/-- Single ordered block in Proposition 3.2. -/
def block44 (a b y w : ℝ) : ℝ :=
  2 * y * w * (6 * b ^ 2 + 8 * a * b) * (y - a) * (w - a) +
    (y + w) * a * (f44 a b y ⬝ᵥ (M44 *ᵥ f44 a b w))

/-- Homogeneous degree-6 opposite-vertex polynomial `R_{x,z}(y, w)` of Proposition 3.2. -/
def R44 (x z y w : ℝ) : ℝ :=
  block44 x z y w + block44 z x y w

/-- Opposite-vertex PSD kernel `R_{x,z}(y, w) / (2 (x + z) (y + w))`. -/
def K44 (x z y w : ℝ) : ℝ :=
  R44 x z y w / (2 * (x + z) * (y + w))

/-- Recurrence for `homSym` peeling off the first coordinate. -/
lemma homSym_four (n : ℕ) (x y z w : ℝ) :
    homSym n 4 ![x, y, z, w] =
      ∑ k ∈ Finset.range (n + 1), x ^ k * homSym (n - k) 3 ![y, z, w] := by
  unfold homSym
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
  · intro ⟨k, c'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, compositions, Finset.mem_filter,
      Fintype.mem_piFinset] at hp ⊢
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · exact hp.1
      · simp only [Fin.cons_succ]; have := hp.2.1 i; omega
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hp.2.2]
      omega
  · intro ⟨k1, c1⟩ _ ⟨k2, c2⟩ _ h
    have hk : k1 = k2 := by simpa using congrFun h 0
    subst hk
    congr 1
    funext i
    simpa using congrFun h i.succ
  · intro c hc
    simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hc
    have hsum := hc.2
    rw [Fin.sum_univ_succ] at hsum
    refine ⟨⟨c 0, fun i => c i.succ⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, compositions, Finset.mem_filter,
        Fintype.mem_piFinset]
      refine ⟨by omega, fun i => ?_, by omega⟩
      have hle : c i.succ ≤ ∑ j : Fin 3, c j.succ :=
        Finset.single_le_sum (f := fun j : Fin 3 => c j.succ)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · funext j; refine Fin.cases ?_ ?_ j <;> simp
  · intro ⟨k, c'⟩ _
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]

/-- Exact 35-monomial expansion of `D_{4,4}(x, y, z, w) = h_4(x, y, z, w) - 35 x y z w`. -/
lemma defectD_four_four (x y z w : ℝ) :
    defectD 4 4 ![x, y, z, w] =
      x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4 +
      x ^ 3 * y + x ^ 3 * z + x ^ 3 * w + y ^ 3 * x + y ^ 3 * z + y ^ 3 * w +
      z ^ 3 * x + z ^ 3 * y + z ^ 3 * w + w ^ 3 * x + w ^ 3 * y + w ^ 3 * z +
      x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + x ^ 2 * w ^ 2 + y ^ 2 * z ^ 2 + y ^ 2 * w ^ 2 + z ^ 2 * w ^ 2 +
      x ^ 2 * y * z + x ^ 2 * y * w + x ^ 2 * z * w +
      y ^ 2 * x * z + y ^ 2 * x * w + y ^ 2 * z * w +
      z ^ 2 * x * y + z ^ 2 * x * w + z ^ 2 * y * w +
      w ^ 2 * x * y + w ^ 2 * x * z + w ^ 2 * y * z -
      34 * x * y * z * w := by
  unfold defectD
  rw [homSym_four, compCount_44, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
  have hdiv : (4 : ℝ) / (4 : ℝ) = 1 := by norm_num
  rw [hdiv, Real.rpow_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, homSym_three]
  norm_num
  ring

/-- Exact 84-monomial identity (Equation 3.2):
`2 (x + z) (y + w) D_{4,4}(x, y, z, w) = R_{x,z}(y, w) + R_{y,w}(x, z)`. -/
theorem eq_44_split (x y z w : ℝ) :
    2 * (x + z) * (y + w) * defectD 4 4 ![x, y, z, w] = R44 x z y w + R44 y w x z := by
  rw [defectD_four_four]
  unfold R44 block44 f44 M44
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val]
  ring

/-- Helper identity: quadratic form of a linear combination of feature vectors. -/
lemma quad_M44_sum {κ : Type*} [Fintype κ] (f : κ → Fin 5 → ℝ) (c : κ → ℝ) :
    ∑ i : κ, ∑ j : κ, c i * (f i ⬝ᵥ (M44 *ᵥ f j)) * c j =
      (fun p => ∑ i : κ, c i * f i p) ⬝ᵥ (M44 *ᵥ fun p => ∑ j : κ, c j * f j p) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  calc
    ∑ i : κ, ∑ j : κ, ∑ p : Fin 5, ∑ q : Fin 5, c i * (f i p * (M44 p q * f j q)) * c j
      = ∑ i : κ, ∑ p : Fin 5, ∑ j : κ, ∑ q : Fin 5,
          c i * f i p * (M44 p q * (c j * f j q)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ p : Fin 5, ∑ i : κ, ∑ j : κ, ∑ q : Fin 5,
          c i * f i p * (M44 p q * (c j * f j q)) := Finset.sum_comm
    _ = ∑ p : Fin 5, ∑ i : κ, ∑ q : Fin 5, ∑ j : κ,
          c i * f i p * (M44 p q * (c j * f j q)) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ p : Fin 5, ∑ q : Fin 5, ∑ j : κ, ∑ i : κ,
          c i * f i p * (M44 p q * (c j * f j q)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_comm

/-- The Gram kernel `u, v ↦ f44 a b u ⬝ᵥ (M44 *ᵥ f44 a b v)` is PSD on all of `ℝ`. -/
lemma gram44_isPSDKernel (a b : ℝ) :
    IsPSDKernel Set.univ (fun y w => f44 a b y ⬝ᵥ (M44 *ᵥ f44 a b w)) := by
  rw [isPSDKernel_iff_quadratic]
  refine ⟨fun y _ w _ => ?_, fun r x c _ => ?_⟩
  · have hsym : ∀ p q : Fin 5, M44 p q = M44 q p := fun p q => by
      have := congrArg (fun N : Matrix (Fin 5) (Fin 5) ℝ => N p q) M44_isHermitian.eq
      simpa [Matrix.conjTranspose_apply] using this.symm
    simp only [dotProduct, Matrix.mulVec]
    calc
      ∑ p : Fin 5, f44 a b y p * ∑ q : Fin 5, M44 p q * f44 a b w q
        = ∑ p : Fin 5, ∑ q : Fin 5, f44 a b y p * (M44 p q * f44 a b w q) := by
          simp_rw [Finset.mul_sum]
      _ = ∑ q : Fin 5, ∑ p : Fin 5, f44 a b w q * (M44 q p * f44 a b y p) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by
            rw [hsym p q]; ring
      _ = ∑ q : Fin 5, f44 a b w q * ∑ p : Fin 5, M44 q p * f44 a b y p := by
          simp_rw [Finset.mul_sum]
  · rw [quad_M44_sum (fun i => f44 a b (x i)) c]
    simpa using M44_posDef.posSemidef.dotProduct_mulVec_nonneg (fun p => ∑ i : Fin r, c i * f44 a b (x i) p)

/-- Opposite-vertex kernel `K44 x z` is PSD on `(0, ∞)` for all `x, z > 0`. -/
lemma K44_isPSDKernel {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    IsPSDKernel (Set.Ioi (0 : ℝ)) (K44 x z) := by
  have hblock : ∀ a b : ℝ, 0 < a → 0 < b →
      IsPSDKernel (Set.Ioi (0 : ℝ))
        (fun y w => block44 a b y w / (2 * (x + z) * (y + w))) := by
    intro a b ha hb
    have h1 : IsPSDKernel (Set.Ioi (0 : ℝ))
        (fun y w => ((6 * b ^ 2 + 8 * a * b) / (x + z)) *
          ((y * (y - a)) * (w * (w - a)) * (1 / (y + w)))) :=
      isPSDKernel_smul (div_nonneg (by positivity) (by linarith))
        (isPSDKernel_congr (fun y => y * (y - a)) isPSDKernel_cauchy)
    have h2 : IsPSDKernel (Set.Ioi (0 : ℝ))
        (fun y w => (a / (2 * (x + z))) * (f44 a b y ⬝ᵥ (M44 *ᵥ f44 a b w))) :=
      isPSDKernel_smul (div_nonneg ha.le (by linarith))
        (isPSDKernel_mono_set (Set.subset_univ _) (gram44_isPSDKernel a b))
    have hsum := isPSDKernel_add h1 h2
    rw [isPSDKernel_iff_quadratic] at hsum ⊢
    refine ⟨fun y hy w hw => ?_, fun r u c hu => ?_⟩
    · have hyw : y + w ≠ 0 := by linarith [Set.mem_Ioi.mp hy, Set.mem_Ioi.mp hw]
      have hwy : w + y ≠ 0 := by linarith [Set.mem_Ioi.mp hy, Set.mem_Ioi.mp hw]
      have hxz : x + z ≠ 0 := by linarith [hx, hz]
      have hEq : ∀ y' w', y' + w' ≠ 0 →
          block44 a b y' w' / (2 * (x + z) * (y' + w')) =
            ((6 * b ^ 2 + 8 * a * b) / (x + z)) * ((y' * (y' - a)) * (w' * (w' - a)) * (1 / (y' + w'))) +
            (a / (2 * (x + z))) * (f44 a b y' ⬝ᵥ (M44 *ᵥ f44 a b w')) := by
        intro y' w' hyw'
        unfold block44
        field_simp [hxz, hyw']
      rw [hEq y w hyw, hEq w y hwy, hsum.1 y hy w hw]
    · have hxz : x + z ≠ 0 := by linarith [hx, hz]
      have hEq : ∑ i : Fin r, ∑ j : Fin r,
            c i * (block44 a b (u i) (u j) / (2 * (x + z) * (u i + u j))) * c j =
          ∑ i : Fin r, ∑ j : Fin r,
            c i * (((6 * b ^ 2 + 8 * a * b) / (x + z)) *
                ((u i * (u i - a)) * (u j * (u j - a)) * (1 / (u i + u j))) +
              (a / (2 * (x + z))) * (f44 a b (u i) ⬝ᵥ (M44 *ᵥ f44 a b (u j)))) * c j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have huij : u i + u j ≠ 0 := by linarith [Set.mem_Ioi.mp (hu i), Set.mem_Ioi.mp (hu j)]
        unfold block44
        congr 1; congr 1
        field_simp [hxz, huij]
      rw [hEq]
      exact hsum.2 r u c hu
  have hadd := isPSDKernel_add (hblock x z hx hz) (hblock z x hz hx)
  have hEq : K44 x z = fun y w =>
      block44 x z y w / (2 * (x + z) * (y + w)) + block44 z x y w / (2 * (x + z) * (y + w)) := by
    funext y w; unfold K44 R44; ring
  rwa [hEq]

/-- Opposite-vertex quadratic form at fixed `(i, k)` is nonnegative for arbitrary Hermitian `B`. -/
lemma opposite_vertex_term_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    {a : ι → ℝ} (ha : ∀ t, 0 < a t) (i k : ι) :
    0 ≤ (∑ j : ι, ∑ l : ι, B i j * B j k * B k l * B l i * (K44 (a i) (a k) (a j) (a l) : ℂ)).re := by
  let eqv := Fintype.equivFin ι
  have hKfin := K44_isPSDKernel (ha i) (ha k) (Fintype.card ι) (a ∘ eqv.symm) (fun t => ha _)
  have hKmat : (Matrix.of fun j l : ι => K44 (a i) (a k) (a j) (a l)).PosSemidef := by
    have hsub := hKfin.submatrix eqv
    convert hsub using 1
    ext j l; simp [Function.comp_apply]
  have hKC : ((Matrix.of fun j l : ι => K44 (a i) (a k) (a j) (a l)).map Complex.ofReal).PosSemidef :=
    posSemidef_ofReal hKmat
  -- Notice `B k l * B l i = star (B i l * B l k)` since `B` is Hermitian!
  let v : ι → ℂ := fun j => star (B i j * B j k)
  have hquad : star v ⬝ᵥ
      (((Matrix.of fun j l : ι => K44 (a i) (a k) (a j) (a l)).map Complex.ofReal) *ᵥ v) =
      ∑ j : ι, ∑ l : ι, B i j * B j k * B k l * B l i * (K44 (a i) (a k) (a j) (a l) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.of_apply, Pi.star_apply,
      v, star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have hstar : star (B i l * B l k) = B k l * B l i := by
      rw [star_mul]
      have h1 : star (B l k) = B k l := by
        have := congrArg (fun M : Matrix ι ι ℂ => M k l) hB.eq
        simpa [Matrix.conjTranspose_apply] using this
      have h2 : star (B i l) = B l i := by
        have := congrArg (fun M : Matrix ι ι ℂ => M l i) hB.eq
        simpa [Matrix.conjTranspose_apply] using this
      rw [h1, h2]
    rw [hstar]; ring
  have hnn := hKC.dotProduct_mulVec_nonneg v
  rw [hquad] at hnn
  exact (Complex.nonneg_iff.mp hnn).1

/-- Diagonal opposite-vertex expansion at `(4, 4)` for `a > 0` and arbitrary Hermitian `B`. -/
lemma bmv_44_diag_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∀ t, 0 < a t) {B : Matrix ι ι ℂ} :
    (35 : ℂ) * (wordAvg 4 4 (Matrix.diagonal (Complex.ofReal ∘ a)) B -
        altTrace 4 4 (Matrix.diagonal (Complex.ofReal ∘ a)) B) =
      2 * ∑ i : ι, ∑ k : ι, ∑ j : ι, ∑ l : ι,
        B i j * B j k * B k l * B l i * (K44 (a i) (a k) (a j) (a l) : ℂ) := by
  have hspec := spectral_expansion 4 4 (by omega) (fun t => (ha t).le) B
  rw [compCount_44] at hspec
  simp only [Nat.cast_ofNat] at hspec
  rw [hspec]
  let e : (Fin 4 → ι) ≃ (ι × ι) × (ι × ι) :=
    { toFun := fun idx => ((idx 0, idx 2), (idx 1, idx 3))
      invFun := fun ⟨⟨i, k⟩, ⟨j, l⟩⟩ => ![i, j, k, l]
      left_inv := fun idx => by ext t; fin_cases t <;> rfl
      right_inv := fun ⟨⟨i, k⟩, ⟨j, l⟩⟩ => rfl }
  rw [Fintype.sum_equiv e _
    (fun p : (ι × ι) × (ι × ι) =>
      B p.1.1 p.2.1 * B p.2.1 p.1.2 * B p.1.2 p.2.2 * B p.2.2 p.1.1 *
        ((K44 (a p.1.1) (a p.1.2) (a p.2.1) (a p.2.2) +
          K44 (a p.2.1) (a p.2.2) (a p.1.1) (a p.1.2) : ℝ) : ℂ)) fun idx => ?_]
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
    have hrot :
        ∑ i : ι, ∑ k : ι, ∑ j : ι, ∑ l : ι,
          B i j * B j k * B k l * B l i * (K44 (a j) (a l) (a i) (a k) : ℂ) =
        ∑ i : ι, ∑ k : ι, ∑ j : ι, ∑ l : ι,
          B i j * B j k * B k l * B l i * (K44 (a i) (a k) (a j) (a l) : ℂ) := by
      -- Swap `(i, k) ↔ (j, l)` by cyclic rotation `(i, j, k, l) ↦ (j, k, l, i)`
      calc
        ∑ i : ι, ∑ k : ι, ∑ j : ι, ∑ l : ι,
            B i j * B j k * B k l * B l i * (K44 (a j) (a l) (a i) (a k) : ℂ)
          = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
              B i j * B j k * B k l * B l i * (K44 (a j) (a l) (a i) (a k) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ j : ι, ∑ i : ι, ∑ k : ι, ∑ l : ι,
              B i j * B j k * B k l * B l i * (K44 (a j) (a l) (a i) (a k) : ℂ) := Finset.sum_comm
        _ = ∑ j : ι, ∑ k : ι, ∑ i : ι, ∑ l : ι,
              B i j * B j k * B k l * B l i * (K44 (a j) (a l) (a i) (a k) : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ i : ι,
              B i j * B j k * B k l * B l i * (K44 (a j) (a l) (a i) (a k) : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ j : ι, ∑ l : ι, ∑ k : ι, ∑ i : ι,
              B j k * B k l * B l i * B i j * (K44 (a j) (a l) (a k) (a i) : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun i _ => ?_
            have hsym : K44 (a j) (a l) (a i) (a k) = K44 (a j) (a l) (a k) (a i) :=
              (isPSDKernel_iff_quadratic.mp (K44_isPSDKernel (ha j) (ha l))).1 _ (ha i) _ (ha k)
            rw [hsym]; ring
    rw [hrot]; ring
  · have hcyc : cycProd B idx =
        B (idx 0) (idx 1) * B (idx 1) (idx 2) * B (idx 2) (idx 3) * B (idx 3) (idx 0) := by
      unfold cycProd
      rw [Fin.prod_univ_four]
      rfl
    have hcomp : a ∘ idx = ![a (idx 0), a (idx 1), a (idx 2), a (idx 3)] := by
      ext t; fin_cases t <;> rfl
    have hsplit : defectD 4 4 ![a (idx 0), a (idx 1), a (idx 2), a (idx 3)] =
        K44 (a (idx 0)) (a (idx 2)) (a (idx 1)) (a (idx 3)) +
        K44 (a (idx 1)) (a (idx 3)) (a (idx 0)) (a (idx 2)) := by
      unfold K44
      have h1 : a (idx 0) + a (idx 2) ≠ 0 := by linarith [ha (idx 0), ha (idx 2)]
      have h2 : a (idx 1) + a (idx 3) ≠ 0 := by linarith [ha (idx 1), ha (idx 3)]
      have heq := eq_44_split (a (idx 0)) (a (idx 1)) (a (idx 2)) (a (idx 3))
      field_simp [h1, h2]
      linarith
    rw [hcyc, hcomp, hsplit]
    rfl

lemma altTrace_44_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (B : Matrix ι ι ℂ) :
    altTrace 4 4 A B = ((A * B) ^ 4).trace := by
  unfold altTrace
  have hdiv : ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 := by norm_num
  rw [hdiv, matRpow_one hA]

/-- Proposition 3.2 & Corollary 1.1: For EVERY finite dimension, EVERY `A >= 0`, and
EVERY Hermitian `B = B*` (no positivity needed on `B`), `Tr((A B)^4) <= A_{4,4}(A, B)`. -/
theorem bmv_44_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.IsHermitian) :
    ((A * B) ^ 4).trace.re ≤ (wordAvg 4 4 A B).re := by
  rw [← altTrace_44_eq hA B]
  refine bmv_posSemidef_of_posDef (n := 4) (m := 4) (by omega) (by omega) (fun A' hA' => ?_) hA
  let U : Matrix.unitaryGroup ι ℂ := hA'.isHermitian.eigenvectorUnitary
  let a : ι → ℝ := hA'.isHermitian.eigenvalues
  let B' : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)
  have hU1 := unitary_mul_conjTranspose U
  have hA_eq : A' = (U : Matrix ι ι ℂ) * Matrix.diagonal (Complex.ofReal ∘ a) * (U : Matrix ι ι ℂ)ᴴ :=
    spectral_eq hA'.isHermitian
  have hB_eq : B = (U : Matrix ι ι ℂ) * B' * (U : Matrix ι ι ℂ)ᴴ := by
    simp only [B']
    calc
      B = 1 * B * 1 := by simp
      _ = ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * B * ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) := by
        rw [hU1]
      _ = (U : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
  have hB'_herm : B'.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [B', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB.eq,
      Matrix.mul_assoc]
  have hdiag_herm : (Matrix.diagonal (Complex.ofReal ∘ a)).IsHermitian := by
    ext i j; by_cases h : i = j <;> simp [h, Ne.symm]
  rw [hA_eq, hB_eq, wordAvg_conj_unitary, altTrace_conj_unitary _ _ _ hdiag_herm]
  have hexp := bmv_44_diag_expansion hA'.eigenvalues_pos (B := B')
  have hre := congrArg Complex.re hexp
  rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.sub_re,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.re_sum] at hre
  have hrhs : 0 ≤ ∑ i : ι, (∑ k : ι, ∑ j : ι, ∑ l : ι,
      B' i j * B' j k * B' k l * B' l i * (K44 (a i) (a k) (a j) (a l) : ℂ)).re := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun k _ => opposite_vertex_term_nonneg hB'_herm hA'.eigenvalues_pos i k
  nlinarith

/-- Lower bound retaining only the single diagonal Gram summand at `(i, i)` (used for equality iff `AB = BA`). -/
lemma bmv_44_single_gram_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∀ t, 0 ≤ a t) {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (i : ι) :
    let v : Fin 5 → ℝ := fun p => ∑ j : ι, Complex.normSq (B i j) * f44 (a i) (a i) (a j) p
    v ⬝ᵥ (M44 *ᵥ v) ≤
      35 * (wordAvg 4 4 (Matrix.diagonal (Complex.ofReal ∘ a)) B -
        altTrace 4 4 (Matrix.diagonal (Complex.ofReal ∘ a)) B).re := by
  intro v
  have hpos_bound : ∀ ε : ℝ, 0 < ε →
      let aε : ι → ℝ := fun t => a t + ε
      let vε : Fin 5 → ℝ := fun p => ∑ j : ι, Complex.normSq (B i j) * f44 (aε i) (aε i) (aε j) p
      vε ⬝ᵥ (M44 *ᵥ vε) ≤
        35 * (wordAvg 4 4 (Matrix.diagonal (Complex.ofReal ∘ aε)) B -
          altTrace 4 4 (Matrix.diagonal (Complex.ofReal ∘ aε)) B).re := by
    intro ε hε aε vε
    have haε : ∀ t, 0 < aε t := fun t => by dsimp [aε]; linarith [ha t]
    have hexp := bmv_44_diag_expansion haε (B := B)
    have hre := congrArg Complex.re hexp
    rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.re_sum] at hre
    have hsingle : (∑ j : ι, ∑ l : ι,
          B i j * B j i * B i l * B l i * (K44 (aε i) (aε i) (aε j) (aε l) : ℂ)).re ≤
        ∑ i' : ι, (∑ k' : ι, ∑ j : ι, ∑ l : ι,
          B i' j * B j k' * B k' l * B l i' * (K44 (aε i') (aε k') (aε j) (aε l) : ℂ)).re := by
      have h1 := Finset.single_le_sum
        (f := fun i' : ι => (∑ k' : ι, ∑ j : ι, ∑ l : ι,
          B i' j * B j k' * B k' l * B l i' * (K44 (aε i') (aε k') (aε j) (aε l) : ℂ)).re)
        (fun i' _ => by
          rw [Complex.re_sum]
          exact Finset.sum_nonneg fun k' _ => opposite_vertex_term_nonneg hB haε i' k')
        (Finset.mem_univ i)
      have h2 := Finset.single_le_sum
        (f := fun k' : ι => (∑ j : ι, ∑ l : ι,
          B i j * B j k' * B k' l * B l i * (K44 (aε i) (aε k') (aε j) (aε l) : ℂ)).re)
        (fun k' _ => opposite_vertex_term_nonneg hB haε i k')
        (Finset.mem_univ i)
      rw [Complex.re_sum] at h1
      exact h2.trans h1
    have hterm_ge : (1 / 2 : ℝ) * (vε ⬝ᵥ (M44 *ᵥ vε)) ≤
        (∑ j : ι, ∑ l : ι,
          B i j * B j i * B i l * B l i * (K44 (aε i) (aε i) (aε j) (aε l) : ℂ)).re := by
      have hBnorm : ∀ j : ι, B i j * B j i = (Complex.normSq (B i j) : ℂ) := by
        intro j
        have hconj : B j i = star (B i j) := by
          have := congrArg (fun M : Matrix ι ι ℂ => M j i) hB.eq
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hconj, Complex.star_def, Complex.mul_conj]
      have hK_split : ∀ j l : ι,
          K44 (aε i) (aε i) (aε j) (aε l) =
            (14 * aε i) * ((aε j * (aε j - aε i)) * (aε l * (aε l - aε i)) * (1 / (aε j + aε l))) +
            (1 / 2) * (f44 (aε i) (aε i) (aε j) ⬝ᵥ (M44 *ᵥ f44 (aε i) (aε i) (aε l))) := by
        intro j l
        unfold K44 R44 block44
        have hi0 : aε i ≠ 0 := (haε i).ne'
        have hjl0 : aε j + aε l ≠ 0 := (add_pos (haε j) (haε l)).ne'
        field_simp [hi0, hjl0]
        ring
      have hre_eq :
          (∑ j : ι, ∑ l : ι,
            B i j * B j i * B i l * B l i * (K44 (aε i) (aε i) (aε j) (aε l) : ℂ)).re =
          (14 * aε i) * (∑ j : ι, ∑ l : ι,
            (Complex.normSq (B i j) * (aε j * (aε j - aε i))) *
            (1 / (aε j + aε l)) *
            (Complex.normSq (B i l) * (aε l * (aε l - aε i)))) +
          (1 / 2) * (vε ⬝ᵥ (M44 *ᵥ vε)) := by
        have h1 : ∀ j l : ι,
            (B i j * B j i * B i l * B l i * (K44 (aε i) (aε i) (aε j) (aε l) : ℂ)).re =
            Complex.normSq (B i j) * Complex.normSq (B i l) * K44 (aε i) (aε i) (aε j) (aε l) := by
          intro j l
          have hassoc : B i j * B j i * B i l * B l i = (B i j * B j i) * (B i l * B l i) := by ring
          rw [hassoc, hBnorm j, hBnorm l, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            Complex.ofReal_re]
        simp_rw [Complex.re_sum, h1, hK_split, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        · rw [← quad_M44_sum (fun j => f44 (aε i) (aε i) (aε j)) (fun j => Complex.normSq (B i j)),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
      rw [hre_eq]
      have hcauchy_nn : 0 ≤ ∑ j : ι, ∑ l : ι,
          (Complex.normSq (B i j) * (aε j * (aε j - aε i))) *
          (1 / (aε j + aε l)) *
          (Complex.normSq (B i l) * (aε l * (aε l - aε i))) := by
        let eqv := Fintype.equivFin ι
        have hC := (isPSDKernel_iff_quadratic.mp isPSDKernel_cauchy).2 (Fintype.card ι)
          (aε ∘ eqv.symm)
          (fun t => Complex.normSq (B i (eqv.symm t)) * (aε (eqv.symm t) * (aε (eqv.symm t) - aε i)))
          (fun t => haε _)
        have hEq : ∑ j : ι, ∑ l : ι,
              (Complex.normSq (B i j) * (aε j * (aε j - aε i))) *
              (1 / (aε j + aε l)) *
              (Complex.normSq (B i l) * (aε l * (aε l - aε i))) =
            ∑ t1 : Fin (Fintype.card ι), ∑ t2 : Fin (Fintype.card ι),
              (Complex.normSq (B i (eqv.symm t1)) * (aε (eqv.symm t1) * (aε (eqv.symm t1) - aε i))) *
              (1 / (aε (eqv.symm t1) + aε (eqv.symm t2))) *
              (Complex.normSq (B i (eqv.symm t2)) * (aε (eqv.symm t2) * (aε (eqv.symm t2) - aε i))) := by
          refine Fintype.sum_equiv eqv _ _ fun j => ?_
          refine Fintype.sum_equiv eqv _ _ fun l => ?_
          simp
        rw [hEq]; exact hC
      have h14nn : 0 ≤ (14 * aε i) * ∑ j : ι, ∑ l : ι,
          (Complex.normSq (B i j) * (aε j * (aε j - aε i))) *
          (1 / (aε j + aε l)) *
          (Complex.normSq (B i l) * (aε l * (aε l - aε i))) :=
        mul_nonneg (by linarith [haε i]) hcauchy_nn
      linarith
    have hgap : (35 : ℝ) * (wordAvg 4 4 (Matrix.diagonal (Complex.ofReal ∘ aε)) B -
        altTrace 4 4 (Matrix.diagonal (Complex.ofReal ∘ aε)) B).re =
        2 * ∑ i' : ι, (∑ k' : ι, ∑ j : ι, ∑ l : ι,
          B i' j * B j k' * B k' l * B l i' * (K44 (aε i') (aε k') (aε j) (aε l) : ℂ)).re := hre
    linarith
  -- Pass to the limit `ε → 0⁺`!
  have hdiag_add : ∀ ε : ℝ,
      Matrix.diagonal (Complex.ofReal ∘ fun t => a t + ε) =
      Matrix.diagonal (Complex.ofReal ∘ a) + (ε : ℂ) • 1 := by
    intro ε; ext p q; by_cases h : p = q <;> simp [h, Complex.ofReal_add]
  have hcont_lhs : Continuous fun ε : ℝ =>
      (fun p : Fin 5 => ∑ j : ι, Complex.normSq (B i j) * f44 (a i + ε) (a i + ε) (a j + ε) p) ⬝ᵥ
      (M44 *ᵥ (fun p : Fin 5 => ∑ j : ι, Complex.normSq (B i j) * f44 (a i + ε) (a i + ε) (a j + ε) p)) := by
    have hcoord : ∀ p : Fin 5, Continuous fun ε : ℝ =>
        ∑ j : ι, Complex.normSq (B i j) * f44 (a i + ε) (a i + ε) (a j + ε) p := by
      intro p
      refine continuous_finsetSum Finset.univ fun j _ => continuous_const.mul ?_
      fin_cases p <;> (dsimp [f44]; fun_prop)
    unfold dotProduct Matrix.mulVec
    refine continuous_finsetSum Finset.univ fun p _ => (hcoord p).mul ?_
    refine continuous_finsetSum Finset.univ fun q _ => continuous_const.mul (hcoord q)
  have hcont_rhs : Continuous fun ε : ℝ =>
      35 * (wordAvg 4 4 (Matrix.diagonal (Complex.ofReal ∘ a) + (ε : ℂ) • 1) B -
        altTrace 4 4 (Matrix.diagonal (Complex.ofReal ∘ a) + (ε : ℂ) • 1) B).re := by
    have halt4 : ∀ ε : ℝ,
        altTrace 4 4 (Matrix.diagonal (Complex.ofReal ∘ a) + (ε : ℂ) • 1) B =
        (((Matrix.diagonal (Complex.ofReal ∘ a) + (ε : ℂ) • 1) * B) ^ 4).trace := by
      intro ε
      rw [← hdiag_add ε]
      unfold altTrace
      rw [matRpow_diagonal]
      have hdiv : ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 := by norm_num
      simp only [hdiv, Real.rpow_one]
    simp_rw [halt4]
    refine continuous_const.mul (Complex.continuous_re.comp (Continuous.sub ?_ ?_))
    · refine continuous_const.mul ?_
      unfold Matrix.trace Matrix.diag
      refine continuous_finsetSum Finset.univ fun p _ => ?_
      have hws : Continuous fun ε : ℝ => wordSum 4 4 (Matrix.diagonal (Complex.ofReal ∘ a) + (ε : ℂ) • 1) B := by
        unfold wordSum
        refine continuous_finsetSum _ fun S _ => ?_
        unfold wordProd
        have hlist : ∀ l : List (Fin (4 + 4)),
            Continuous fun ε : ℝ =>
              (l.map fun k => if k ∈ S then B else Matrix.diagonal (Complex.ofReal ∘ a) + (ε : ℂ) • 1).prod := by
          intro l
          induction l with
          | nil => simpa using continuous_const
          | cons x xs ih =>
            simp only [List.map_cons, List.prod_cons]
            refine Continuous.mul ?_ ih
            split_ifs
            · exact continuous_const
            · exact continuous_const.add ((Complex.continuous_ofReal).smul continuous_const)
        exact hlist _
      exact (continuous_apply p).comp ((continuous_apply p).comp hws)
    · unfold Matrix.trace Matrix.diag
      refine continuous_finsetSum Finset.univ fun p _ => ?_
      have hpow : Continuous fun ε : ℝ => ((Matrix.diagonal (Complex.ofReal ∘ a) + (ε : ℂ) • 1) * B) ^ 4 :=
        ((continuous_const.add ((Complex.continuous_ofReal).smul continuous_const)).mul continuous_const).pow 4
      exact (continuous_apply p).comp ((continuous_apply p).comp hpow)
  have ht1 := (hcont_lhs.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have ht2 := (hcont_rhs.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hfreq : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (fun p : Fin 5 => ∑ j : ι, Complex.normSq (B i j) * f44 (a i + ε) (a i + ε) (a j + ε) p) ⬝ᵥ
        (M44 *ᵥ (fun p : Fin 5 => ∑ j : ι, Complex.normSq (B i j) * f44 (a i + ε) (a i + ε) (a j + ε) p)) ≤
      35 * (wordAvg 4 4 (Matrix.diagonal (Complex.ofReal ∘ a) + (ε : ℂ) • 1) B -
        altTrace 4 4 (Matrix.diagonal (Complex.ofReal ∘ a) + (ε : ℂ) • 1) B).re := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← hdiag_add ε]
    exact hpos_bound ε (Set.mem_Ioi.mp hε)
  have hlim := le_of_tendsto_of_tendsto ht1 ht2 hfreq
  simpa [v] using hlim

/-- Block additivity of `wordAvg` and `altTrace` when a predicate `P` reduces both `A = diag(a)` and `B`. -/
lemma bmv_block_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n m : ℕ) (hm : 1 ≤ m) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {B : Matrix ι ι ℂ}
    (P : ι → Prop) [DecidablePred P]
    (hred : ∀ i j, P i → ¬ P j → B i j = 0) :
    let A := Matrix.diagonal (Complex.ofReal ∘ a)
    let A1 : Matrix {i : ι // P i} {i : ι // P i} ℂ := Matrix.diagonal (Complex.ofReal ∘ fun i => a i.val)
    let A2 : Matrix {i : ι // ¬ P i} {i : ι // ¬ P i} ℂ := Matrix.diagonal (Complex.ofReal ∘ fun i => a i.val)
    let B1 : Matrix {i : ι // P i} {i : ι // P i} ℂ := B.submatrix Subtype.val Subtype.val
    let B2 : Matrix {i : ι // ¬ P i} {i : ι // ¬ P i} ℂ := B.submatrix Subtype.val Subtype.val
    (compCount n m : ℂ) * (wordAvg n m A B - altTrace n m A B) =
      (compCount n m : ℂ) * (wordAvg n m A1 B1 - altTrace n m A1 B1) +
      (compCount n m : ℂ) * (wordAvg n m A2 B2 - altTrace n m A2 B2) := by
  intro A A1 A2 B1 B2
  rw [spectral_expansion n m hm ha B,
    spectral_expansion n m hm (fun i => ha i.val) B1,
    spectral_expansion n m hm (fun i => ha i.val) B2]
  -- Split `Fin m → ι` into: all in `P`, all in `¬ P`, and mixed (where `cycProd B idx = 0`!)
  let S1 : Finset (Fin m → ι) := Finset.univ.filter fun idx => ∀ k, P (idx k)
  let S2 : Finset (Fin m → ι) := Finset.univ.filter fun idx => ∀ k, ¬ P (idx k)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    have hm0 : 0 < m := by omega
    exact (Finset.mem_filter.mp h2).2 ⟨0, hm0⟩ ((Finset.mem_filter.mp h1).2 ⟨0, hm0⟩)
  have hzero_mix : ∀ idx : Fin m → ι, idx ∉ S1 ∪ S2 → cycProd B idx = 0 := by
    intro idx hmix
    rw [Finset.mem_union, not_or] at hmix
    have hnot1 : ∃ k1 : Fin m, ¬ P (idx k1) := by
      by_contra hall; push Not at hall
      exact hmix.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    have hnot2 : ∃ k2 : Fin m, P (idx k2) := by
      by_contra hall; push Not at hall
      exact hmix.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    obtain ⟨k1, hk1⟩ := hnot1
    obtain ⟨k2, hk2⟩ := hnot2
    have hex : ∃ k : Fin m, P (idx k) ∧ ¬ P (idx ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
      by_contra hall
      push Not at hall
      have hstep : ∀ d : ℕ, P (idx ⟨(k2.val + d) % m, Nat.mod_lt _ (by omega)⟩) := by
        intro d
        induction d with
        | zero =>
          have : (⟨(k2.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k2 := by
            ext; simp [Nat.mod_eq_of_lt k2.isLt]
          rwa [this]
        | succ d ih =>
          have h := hall ⟨(k2.val + d) % m, Nat.mod_lt _ (by omega)⟩ ih
          have hEq : (⟨((k2.val + d) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
              ⟨(k2.val + (d + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
            ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
          rwa [← hEq]
      let d := if k2.val ≤ k1.val then k1.val - k2.val else k1.val + m - k2.val
      have hd : (⟨(k2.val + d) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k1 := by
        ext; dsimp only [d]; split_ifs with h
        · have : k2.val + (k1.val - k2.val) = k1.val := by omega
          rw [this, Nat.mod_eq_of_lt k1.isLt]
        · have : k2.val + (k1.val + m - k2.val) = k1.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k1.isLt]
      exact hk1 (hd ▸ hstep d)
    obtain ⟨k, hPk, hnotP⟩ := hex
    unfold cycProd
    exact Finset.prod_eq_zero (Finset.mem_univ k) (hred _ _ hPk hnotP)
  rw [← Finset.sum_subset (Finset.subset_univ (S1 ∪ S2)), Finset.sum_union hdisj]
  · congr 1
    · symm
      refine Finset.sum_bij (fun idx _ k => (idx k).val) ?_ ?_ ?_ ?_
      · intro idx _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => (idx k).property⟩
      · intro i1 _ i2 _ h; funext k; exact Subtype.ext (congrFun h k)
      · intro idx hidx
        have hall := (Finset.mem_filter.mp hidx).2
        exact ⟨fun k => ⟨idx k, hall k⟩, Finset.mem_univ _, rfl⟩
      · intro idx _; rfl
    · symm
      refine Finset.sum_bij (fun idx _ k => (idx k).val) ?_ ?_ ?_ ?_
      · intro idx _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => (idx k).property⟩
      · intro i1 _ i2 _ h; funext k; exact Subtype.ext (congrFun h k)
      · intro idx hidx
        have hall := (Finset.mem_filter.mp hidx).2
        exact ⟨fun k => ⟨idx k, hall k⟩, Finset.mem_univ _, rfl⟩
      · intro idx _; rfl
  · intro idx _ hnot
    rw [hzero_mix idx hnot, zero_mul]

/-- Complete equality characterization for Corollary 1.1 (`(4, 4)` with arbitrary Hermitian `B`):
equality holds iff `A * B = B * A`. -/
theorem bmv_44_hermitian_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.IsHermitian) :
    ((A * B) ^ 4).trace.re = (wordAvg 4 4 A B).re ↔ A * B = B * A := by
  constructor
  · intro heq
    suffices hind : ∀ (d : ℕ) {κ : Type _} [Fintype κ] [DecidableEq κ], Fintype.card κ = d →
        ∀ {A' B' : Matrix κ κ ℂ}, A'.PosSemidef → B'.IsHermitian →
        ((A' * B') ^ 4).trace.re = (wordAvg 4 4 A' B').re → A' * B' = B' * A' by
      exact hind (Fintype.card ι) rfl hA hB heq
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro κ _ _ hcard A' B' hA' hB' heq'
      by_cases hempty : IsEmpty κ
      · ext i; exact (hempty.false i).elim
      have hne : Nonempty κ := not_isEmpty_iff.mp hempty
      let U : Matrix.unitaryGroup κ ℂ := hA'.isHermitian.eigenvectorUnitary
      let a : κ → ℝ := hA'.isHermitian.eigenvalues
      let B0 : Matrix κ κ ℂ := (U : Matrix κ κ ℂ)ᴴ * B' * (U : Matrix κ κ ℂ)
      have hU1 := unitary_mul_conjTranspose U
      have hU2 := unitary_conjTranspose_mul U
      have hA'_eq : A' = (U : Matrix κ κ ℂ) * Matrix.diagonal (Complex.ofReal ∘ a) * (U : Matrix κ κ ℂ)ᴴ :=
        spectral_eq hA'.isHermitian
      have hB'_eq : B' = (U : Matrix κ κ ℂ) * B0 * (U : Matrix κ κ ℂ)ᴴ := by
        simp only [B0]
        calc
          B' = 1 * B' * 1 := by simp
          _ = ((U : Matrix κ κ ℂ) * (U : Matrix κ κ ℂ)ᴴ) * B' * ((U : Matrix κ κ ℂ) * (U : Matrix κ κ ℂ)ᴴ) := by
            rw [hU1]
          _ = (U : Matrix κ κ ℂ) * ((U : Matrix κ κ ℂ)ᴴ * B' * (U : Matrix κ κ ℂ)) * (U : Matrix κ κ ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
      have hB0_herm : B0.IsHermitian := by
        unfold Matrix.IsHermitian
        simp only [B0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB'.eq,
          Matrix.mul_assoc]
      have hdiag_psd : (Matrix.diagonal (Complex.ofReal ∘ a)).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro t; exact Complex.zero_le_real.mpr (hA'.eigenvalues_nonneg t)
      have heq_diag : (altTrace 4 4 (Matrix.diagonal (Complex.ofReal ∘ a)) B0).re =
          (wordAvg 4 4 (Matrix.diagonal (Complex.ofReal ∘ a)) B0).re := by
        rw [← altTrace_44_eq hA' B'] at heq'
        rw [hA'_eq, hB'_eq, wordAvg_conj_unitary,
          altTrace_conj_unitary _ _ _ hdiag_psd.isHermitian] at heq'
        exact heq'
      suffices hcomm_diag : Matrix.diagonal (Complex.ofReal ∘ a) * B0 =
          B0 * Matrix.diagonal (Complex.ofReal ∘ a) by
        rw [hA'_eq, hB'_eq]
        calc
          (U : Matrix κ κ ℂ) * Matrix.diagonal (Complex.ofReal ∘ a) * (U : Matrix κ κ ℂ)ᴴ *
              ((U : Matrix κ κ ℂ) * B0 * (U : Matrix κ κ ℂ)ᴴ)
            = (U : Matrix κ κ ℂ) * (Matrix.diagonal (Complex.ofReal ∘ a) *
                ((U : Matrix κ κ ℂ)ᴴ * (U : Matrix κ κ ℂ)) * B0) * (U : Matrix κ κ ℂ)ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = (U : Matrix κ κ ℂ) * (B0 * ((U : Matrix κ κ ℂ)ᴴ * (U : Matrix κ κ ℂ)) *
                Matrix.diagonal (Complex.ofReal ∘ a)) * (U : Matrix κ κ ℂ)ᴴ := by
              rw [hU2, Matrix.mul_one, Matrix.mul_one, hcomm_diag]
          _ = (U : Matrix κ κ ℂ) * B0 * (U : Matrix κ κ ℂ)ᴴ *
              ((U : Matrix κ κ ℂ) * Matrix.diagonal (Complex.ofReal ∘ a) * (U : Matrix κ κ ℂ)ᴴ) := by
              simp only [Matrix.mul_assoc]
      obtain ⟨imax, _, hmax⟩ := Finset.univ.exists_max_image a Finset.univ_nonempty
      let z : ℝ := a imax
      have hz_nn : 0 ≤ z := hA'.eigenvalues_nonneg imax
      rcases eq_or_lt_of_le hz_nn with hz0 | hz_pos
      · have ha0 : ∀ t, a t = 0 := fun t => le_antisymm (by linarith [hmax t (Finset.mem_univ t)]) (hA'.eigenvalues_nonneg t)
        have hD0 : Matrix.diagonal (Complex.ofReal ∘ a) = 0 := by
          ext p q; by_cases h : p = q <;> simp [h, ha0]
        rw [hD0, Matrix.zero_mul, Matrix.mul_zero]
      · have hred : ∀ i j : κ, a i = z → a j ≠ z → B0 i j = 0 := by
          intro i j hai haj
          have hbound := bmv_44_single_gram_lower_bound hA'.eigenvalues_nonneg hB0_herm i
          dsimp only at hbound
          rw [Complex.sub_re, heq_diag, sub_self, mul_zero] at hbound
          set v : Fin 5 → ℝ := fun p => ∑ t : κ, Complex.normSq (B0 i t) * f44 (a i) (a i) (a t) p
          have hv0 : v = 0 := by
            by_contra hvne
            have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp M44_posDef).2 hvne
            simp only [star_trivial] at hpos
            linarith
          have hv3 : v 3 = 0 := congrFun hv0 3
          have hsum_neg : ∑ t : κ, Complex.normSq (B0 i t) * (z * (z - a t)) = 0 := by
            have hEq : ∑ t : κ, Complex.normSq (B0 i t) * (z * (z - a t)) = -(v 3) := by
              simp only [v, f44, Matrix.cons_val, hai, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun t _ => by ring
            rw [hEq, hv3, neg_zero]
          have hterm0 : Complex.normSq (B0 i j) * (z * (z - a j)) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
              mul_nonneg (Complex.normSq_nonneg _)
                (mul_nonneg hz_pos.le (sub_nonneg.mpr (hmax t (Finset.mem_univ t))))).mp
              hsum_neg j (Finset.mem_univ j)
          have hlt : a j < z := lt_of_le_of_ne (hmax j (Finset.mem_univ j)) haj
          have hfac : z * (z - a j) ≠ 0 := (mul_pos hz_pos (sub_pos.mpr hlt)).ne'
          exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_right hfac)
        have hred' : ∀ i j : κ, a i ≠ z → a j = z → B0 i j = 0 := by
          intro i j hai haj
          have hconj : B0 i j = star (B0 j i) := by
            have := congrArg (fun M : Matrix κ κ ℂ => M i j) hB0_herm.eq
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hconj, hred j i haj hai, star_zero]
        have hsplit := bmv_block_split 4 4 (by omega) hA'.eigenvalues_nonneg
          (fun t : κ => a t = z) hred
        dsimp only at hsplit
        have hre_split := congrArg Complex.re hsplit
        rw [compCount_44] at hre_split
        simp only [Nat.cast_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, sub_zero, Complex.add_re, Complex.sub_re] at hre_split
        rw [heq_diag, sub_self, mul_zero] at hre_split
        let A1 : Matrix {t : κ // a t = z} {t : κ // a t = z} ℂ :=
          Matrix.diagonal (Complex.ofReal ∘ fun t => a t.val)
        let A2 : Matrix {t : κ // a t ≠ z} {t : κ // a t ≠ z} ℂ :=
          Matrix.diagonal (Complex.ofReal ∘ fun t => a t.val)
        let B1 : Matrix {t : κ // a t = z} {t : κ // a t = z} ℂ :=
          B0.submatrix Subtype.val Subtype.val
        let B2 : Matrix {t : κ // a t ≠ z} {t : κ // a t ≠ z} ℂ :=
          B0.submatrix Subtype.val Subtype.val
        have hA1_psd : A1.PosSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]
          intro t; exact Complex.zero_le_real.mpr (hA'.eigenvalues_nonneg t.val)
        have hA2_psd : A2.PosSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]
          intro t; exact Complex.zero_le_real.mpr (hA'.eigenvalues_nonneg t.val)
        have hB1_herm : B1.IsHermitian := hB0_herm.submatrix Subtype.val
        have hB2_herm : B2.IsHermitian := hB0_herm.submatrix Subtype.val
        have hgap1_nn : 0 ≤ (wordAvg 4 4 A1 B1).re - (altTrace 4 4 A1 B1).re := by
          rw [altTrace_44_eq hA1_psd B1]; linarith [bmv_44_hermitian hA1_psd hB1_herm]
        have hgap2_nn : 0 ≤ (wordAvg 4 4 A2 B2).re - (altTrace 4 4 A2 B2).re := by
          rw [altTrace_44_eq hA2_psd B2]; linarith [bmv_44_hermitian hA2_psd hB2_herm]
        have hgap2_zero : ((A2 * B2) ^ 4).trace.re = (wordAvg 4 4 A2 B2).re := by
          rw [← altTrace_44_eq hA2_psd B2]
          linarith
        have hcard2_lt : Fintype.card {t : κ // a t ≠ z} < d := by
          rw [← hcard]
          have hlt : (Finset.univ.filter fun t : κ => a t ≠ z).card < (Finset.univ : Finset κ).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => by
              have hmem : imax ∈ Finset.univ.filter (fun t : κ => a t ≠ z) := h.symm ▸ Finset.mem_univ imax
              exact (Finset.mem_filter.mp hmem).2 rfl⟩)
          simpa [Fintype.card_subtype] using hlt
        have hcomm2 : A2 * B2 = B2 * A2 :=
          ih _ hcard2_lt rfl hA2_psd hB2_herm hgap2_zero
        ext i j
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply]
        by_cases hi : a i = z <;> by_cases hj : a j = z
        · rw [hi, hj, mul_comm]
        · rw [hred i j hi hj, mul_zero, zero_mul]
        · rw [hred' i j hi hj, mul_zero, zero_mul]
        · have h2 := congrArg (fun M => M ⟨i, hi⟩ ⟨j, hj⟩) hcomm2
          simpa [A2, B2, Matrix.diagonal_mul, Matrix.mul_diagonal] using h2
  · intro hcomm
    rw [← altTrace_44_eq hA B, wordAvg_of_commute 4 4 hcomm, altTrace_of_commute (by omega) (by omega) hA hcomm]

end
end RefinedBMV
