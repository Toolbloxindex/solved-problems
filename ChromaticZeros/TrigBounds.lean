module

public import ChromaticZeros.CertKernel
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace ChromaticZeros

open Real Complex

/-! ## Strict evaluation barrier identities -/

lemma seqInt_eq {α : Type} (x : Int) (f : Int → α) : seqInt x f = f x := by
  cases x <;> rfl

lemma seqListInt_eq {α : Type} (xs : List Int) (f : List Int → α) : seqListInt xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp only [seqListInt, ih]

lemma seqWeights_eq {α : Type} (w : InterpWeights) (f : InterpWeights → α) :
    seqWeights w f = f w := by
  cases w
  simp [seqWeights, seqInt_eq]

lemma seqArc_eq {α : Type} (arc : ArcData) (f : ArcData → α) :
    seqArc arc f = f arc := by
  cases arc with
  | mk scale w0 w1 insideLo insideLen wide =>
    cases wide <;> simp [seqArc, seqInt_eq, seqWeights_eq]

lemma maxInt_eq (a b : Int) : maxInt a b = max a b := by
  simp only [maxInt, seqInt_eq, max_def]

/-! ## Exact integer division and fixed-point rounding lemmas -/

lemma scaleS_pos : (0 : ℝ) < (scaleS : ℝ) := by
  norm_num [scaleS]

lemma halfTurnP_pos : (0 : ℝ) < (halfTurnP : ℝ) := by
  norm_num [halfTurnP]

lemma scaleQ_pos : (0 : ℝ) < (scaleQ : ℝ) := by
  norm_num [scaleQ]

lemma fdiv_le_real (n d : ℤ) (hd : 0 < d) :
    ((fdiv n d : ℤ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdR]
  have h1 : fdiv n d * d ≤ n := by
    have hmod : 0 ≤ n % d := Int.emod_nonneg n (ne_of_gt hd)
    have hdiv : n / d * d + n % d = n := Int.ediv_mul_add_emod n d
    change n / d * d ≤ n
    linarith
  exact_mod_cast h1

lemma real_lt_fdiv_add_one (n d : ℤ) (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) < ((fdiv n d : ℤ) : ℝ) + 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_lt_iff₀ hdR]
  have h1 : n < (fdiv n d + 1) * d := by
    have hmod : n % d < d := Int.emod_lt_of_pos n hd
    have hdiv : n / d * d + n % d = n := Int.ediv_mul_add_emod n d
    change n < (n / d + 1) * d
    linarith
  have h1R : (n : ℝ) < (((fdiv n d + 1) * d : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at h1R
  linarith

lemma real_le_cdiv (n d : ℤ) (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ ((cdiv n d : ℤ) : ℝ) := by
  have h := fdiv_le_real (-n) d hd
  dsimp [cdiv, fdiv] at h ⊢
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

lemma cdiv_lt_real_add_one (n d : ℤ) (hd : 0 < d) :
    ((cdiv n d : ℤ) : ℝ) < (n : ℝ) / (d : ℝ) + 1 := by
  have h := real_lt_fdiv_add_one (-n) d hd
  dsimp [cdiv, fdiv] at h ⊢
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

lemma mul_le_mulUp_real (a b : ℤ) :
    ((a : ℝ) / scaleS) * ((b : ℝ) / scaleS) ≤ ((mulUp a b : ℤ) : ℝ) / scaleS := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hc := real_le_cdiv (a * b) scaleS (by decide : (0 : ℤ) < scaleS)
  dsimp [mulUp]
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]
  push_cast at hc
  have hmul : (a : ℝ) * (b : ℝ) ≤ ((cdiv (a * b) scaleS : ℤ) : ℝ) * (scaleS : ℝ) := by
    exact (div_le_iff₀ hS).mp hc
  nlinarith

lemma rat_le_hiRat_real (n d : ℤ) (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ ((hiRat n d : ℤ) : ℝ) / scaleS := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hc := real_le_cdiv (n * scaleS) d hd
  dsimp [hiRat]
  push_cast at hc
  rw [div_le_div_iff₀ hdR hS]
  exact (div_le_iff₀ hdR).mp hc

lemma loRat_real_le_rat (n d : ℤ) (hd : 0 < d) :
    ((loRat n d : ℤ) : ℝ) / scaleS ≤ (n : ℝ) / (d : ℝ) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hf := fdiv_le_real (n * scaleS) d hd
  dsimp [loRat]
  push_cast at hf
  rw [div_le_div_iff₀ hS hdR]
  exact (le_div_iff₀ hdR).mp hf

/-! ## Bounds on `Real.pi`, `cosUp`, `cosMax`, and `expUp` -/

lemma piQ_lt_pi : (piQ : ℝ) / scaleQ < Real.pi := by
  have h := Real.pi_gt_d20
  norm_num [piQ, scaleQ] at h ⊢
  linarith

lemma pi_lt_piQ_succ : Real.pi < ((piQ : ℝ) + 1) / scaleQ := by
  have h := Real.pi_lt_d20
  norm_num [piQ, scaleQ] at h ⊢
  linarith

private lemma step_term_err {t x2 d : ℤ} {T r2 : ℝ}
    (hd : 2 ≤ d) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hx0 : 0 ≤ (x2 : ℝ) / scaleQ) (hx1 : (x2 : ℝ) / scaleQ ≤ 1)
    (heT : |(t : ℝ) / scaleQ - T| ≤ 3 / (scaleQ : ℝ))
    (heX : |(x2 : ℝ) / scaleQ - r2| ≤ 1 / (scaleQ : ℝ)) :
    |((fdiv (t * x2) (d * scaleQ) : ℤ) : ℝ) / scaleQ - T * r2 / (d : ℝ)| ≤ 3 / (scaleQ : ℝ) := by
  have hQ : (0 : ℝ) < (scaleQ : ℝ) := scaleQ_pos
  have hdpos : (0 : ℤ) < d * scaleQ := mul_pos (by omega) (by decide)
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdRpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hf1 := fdiv_le_real (t * x2) (d * scaleQ) hdpos
  have hf2 := real_lt_fdiv_add_one (t * x2) (d * scaleQ) hdpos
  have hdiv_err : |((fdiv (t * x2) (d * scaleQ) : ℤ) : ℝ) / scaleQ -
      ((t : ℝ) / scaleQ) * ((x2 : ℝ) / scaleQ) / (d : ℝ)| ≤ 1 / (scaleQ : ℝ) := by
    have heq : ((t : ℝ) / scaleQ) * ((x2 : ℝ) / scaleQ) / (d : ℝ) =
        ((t * x2 : ℤ) : ℝ) / ((d * scaleQ : ℤ) : ℝ) / scaleQ := by
      push_cast; field_simp
    rw [heq, abs_le]
    constructor
    · have : (((t * x2 : ℤ) : ℝ) / ((d * scaleQ : ℤ) : ℝ) - 1) / scaleQ ≤
          ((fdiv (t * x2) (d * scaleQ) : ℤ) : ℝ) / scaleQ := by
        apply div_le_div_of_nonneg_right _ hQ.le
        linarith
      linarith [sub_div (((t * x2 : ℤ) : ℝ) / ((d * scaleQ : ℤ) : ℝ)) 1 (scaleQ : ℝ)]
    · have : ((fdiv (t * x2) (d * scaleQ) : ℤ) : ℝ) / scaleQ ≤
          (((t * x2 : ℤ) : ℝ) / ((d * scaleQ : ℤ) : ℝ)) / scaleQ :=
        div_le_div_of_nonneg_right hf1 hQ.le
      have hnonneg : (0 : ℝ) ≤ 1 / (scaleQ : ℝ) := by positivity
      linarith
  have hprod_err : |((t : ℝ) / scaleQ) * ((x2 : ℝ) / scaleQ) - T * r2| ≤ 4 / (scaleQ : ℝ) := by
    have hsplit : ((t : ℝ) / scaleQ) * ((x2 : ℝ) / scaleQ) - T * r2 =
        ((t : ℝ) / scaleQ - T) * ((x2 : ℝ) / scaleQ) + T * ((x2 : ℝ) / scaleQ - r2) := by ring
    rw [hsplit]
    calc |((t : ℝ) / scaleQ - T) * ((x2 : ℝ) / scaleQ) + T * ((x2 : ℝ) / scaleQ - r2)|
        ≤ |((t : ℝ) / scaleQ - T) * ((x2 : ℝ) / scaleQ)| + |T * ((x2 : ℝ) / scaleQ - r2)| :=
          abs_add_le _ _
      _ = |(t : ℝ) / scaleQ - T| * |(x2 : ℝ) / scaleQ| + |T| * |(x2 : ℝ) / scaleQ - r2| := by
          rw [abs_mul, abs_mul]
      _ = |(t : ℝ) / scaleQ - T| * ((x2 : ℝ) / scaleQ) + T * |(x2 : ℝ) / scaleQ - r2| := by
          rw [abs_of_nonneg hx0, abs_of_nonneg hT0]
      _ ≤ (3 / (scaleQ : ℝ)) * 1 + 1 * (1 / (scaleQ : ℝ)) := by
          gcongr
      _ = 4 / (scaleQ : ℝ) := by ring
  have hdiv2 : |((t : ℝ) / scaleQ) * ((x2 : ℝ) / scaleQ) / (d : ℝ) - T * r2 / (d : ℝ)| ≤
      2 / (scaleQ : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hdRpos]
    calc |((t : ℝ) / scaleQ) * ((x2 : ℝ) / scaleQ) - T * r2| / (d : ℝ)
        ≤ (4 / (scaleQ : ℝ)) / (d : ℝ) := div_le_div_of_nonneg_right hprod_err hdRpos.le
      _ ≤ (4 / (scaleQ : ℝ)) / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hdR
      _ = 2 / (scaleQ : ℝ) := by ring
  calc |((fdiv (t * x2) (d * scaleQ) : ℤ) : ℝ) / scaleQ - T * r2 / (d : ℝ)|
      = |(((fdiv (t * x2) (d * scaleQ) : ℤ) : ℝ) / scaleQ -
          ((t : ℝ) / scaleQ) * ((x2 : ℝ) / scaleQ) / (d : ℝ)) +
         (((t : ℝ) / scaleQ) * ((x2 : ℝ) / scaleQ) / (d : ℝ) - T * r2 / (d : ℝ))| := by ring_nf
    _ ≤ |((fdiv (t * x2) (d * scaleQ) : ℤ) : ℝ) / scaleQ -
          ((t : ℝ) / scaleQ) * ((x2 : ℝ) / scaleQ) / (d : ℝ)| +
        |((t : ℝ) / scaleQ) * ((x2 : ℝ) / scaleQ) / (d : ℝ) - T * r2 / (d : ℝ)| := abs_add_le _ _
    _ ≤ 1 / (scaleQ : ℝ) + 2 / (scaleQ : ℝ) := add_le_add hdiv_err hdiv2
    _ = 3 / (scaleQ : ℝ) := by ring

private lemma cos_taylor16 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |Real.cos r - (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 -
      r ^ 10 / 3628800 + r ^ 12 / 479001600 - r ^ 14 / 87178291200)| ≤ 100 / (scaleQ : ℝ) := by
  have hnorm : ‖(r : ℂ) * Complex.I‖ = r := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hx : ‖(r : ℂ) * Complex.I‖ / (16 + 1 : ℕ) ≤ 1 / 2 := by
    rw [hnorm]; norm_num; linarith
  have hbd := Complex.exp_bound' (x := (r : ℂ) * Complex.I) (n := 16) hx
  have hre : (Complex.exp ((r : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 16, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re =
      Real.cos r - (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 -
      r ^ 10 / 3628800 + r ^ 12 / 479001600 - r ^ 14 / 87178291200) := by
    rw [Complex.sub_re, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im]
    simp only [mul_zero, zero_mul, sub_zero, add_zero]
    congr 1
    simp [Finset.sum_range_succ, Nat.factorial, Complex.add_re, Complex.div_ofNat_re,
      Complex.mul_re, Complex.mul_im, pow_succ]
    ring
  calc |Real.cos r - (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 -
          r ^ 10 / 3628800 + r ^ 12 / 479001600 - r ^ 14 / 87178291200)|
      = |(Complex.exp ((r : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range 16, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re| := by rw [hre]
    _ ≤ ‖Complex.exp ((r : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range 16, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖(r : ℂ) * Complex.I‖ ^ 16 / (Nat.factorial 16 : ℝ) * 2 := hbd
    _ = r ^ 16 / (Nat.factorial 16 : ℝ) * 2 := by rw [hnorm]
    _ ≤ 1 ^ 16 / (Nat.factorial 16 : ℝ) * 2 := by
        gcongr
    _ ≤ 100 / (scaleQ : ℝ) := by
        norm_num [Nat.factorial, scaleQ]

private lemma sin_taylor16 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880 -
      r ^ 11 / 39916800 + r ^ 13 / 6227020800 - r ^ 15 / 1307674368000)| ≤ 100 / (scaleQ : ℝ) := by
  have hnorm : ‖(r : ℂ) * Complex.I‖ = r := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hx : ‖(r : ℂ) * Complex.I‖ / (16 + 1 : ℕ) ≤ 1 / 2 := by
    rw [hnorm]; norm_num; linarith
  have hbd := Complex.exp_bound' (x := (r : ℂ) * Complex.I) (n := 16) hx
  have him : (Complex.exp ((r : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 16, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im =
      Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880 -
      r ^ 11 / 39916800 + r ^ 13 / 6227020800 - r ^ 15 / 1307674368000) := by
    rw [Complex.sub_im, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, Complex.sin_ofReal_re, Complex.I_im, Complex.sin_ofReal_im, Complex.I_re]
    simp only [mul_zero, mul_one, zero_add, add_zero]
    congr 1
    simp [Finset.sum_range_succ, Nat.factorial, Complex.add_im, Complex.div_ofNat_im,
      Complex.mul_re, Complex.mul_im, pow_succ]
    ring
  calc |Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880 -
          r ^ 11 / 39916800 + r ^ 13 / 6227020800 - r ^ 15 / 1307674368000)|
      = |(Complex.exp ((r : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range 16, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im| := by rw [him]
    _ ≤ ‖Complex.exp ((r : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range 16, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ :=
        Complex.abs_im_le_norm _
    _ ≤ ‖(r : ℂ) * Complex.I‖ ^ 16 / (Nat.factorial 16 : ℝ) * 2 := hbd
    _ = r ^ 16 / (Nat.factorial 16 : ℝ) * 2 := by rw [hnorm]
    _ ≤ 1 ^ 16 / (Nat.factorial 16 : ℝ) * 2 := by gcongr
    _ ≤ 100 / (scaleQ : ℝ) := by norm_num [Nat.factorial, scaleQ]

private lemma arg_approx_bounds (a : ℤ) (ha0 : 0 ≤ a) (ha1 : a ≤ 60000) :
    let xj := fdiv (a * piQ) halfTurnP
    let r : ℝ := (xj : ℝ) / scaleQ
    let x2 := fdiv (xj * xj) scaleQ
    0 ≤ r ∧ r ≤ 1 ∧
    |(a : ℝ) * Real.pi / halfTurnP - r| ≤ 2 / (scaleQ : ℝ) ∧
    0 ≤ (x2 : ℝ) / scaleQ ∧ (x2 : ℝ) / scaleQ ≤ 1 ∧
    |(x2 : ℝ) / scaleQ - r ^ 2| ≤ 1 / (scaleQ : ℝ) := by
  intro xj r x2
  have hP : (0 : ℤ) < halfTurnP := by decide
  have hQ : (0 : ℤ) < scaleQ := by decide
  have hPR : (0 : ℝ) < halfTurnP := halfTurnP_pos
  have hQR : (0 : ℝ) < scaleQ := scaleQ_pos
  have ha0R : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
  have ha1R : (a : ℝ) ≤ 60000 := by exact_mod_cast ha1
  have hxj0 : 0 ≤ xj := Int.ediv_nonneg (mul_nonneg ha0 (by decide)) (by decide)
  have hxj_le : (xj : ℝ) ≤ (a : ℝ) * (piQ : ℝ) / halfTurnP := by
    have h := fdiv_le_real (a * piQ) halfTurnP hP
    push_cast at h; exact h
  have hxj_gt : (a : ℝ) * (piQ : ℝ) / halfTurnP < (xj : ℝ) + 1 := by
    have h := real_lt_fdiv_add_one (a * piQ) halfTurnP hP
    push_cast at h; exact h
  have hr0 : 0 ≤ r := div_nonneg (by exact_mod_cast hxj0) hQR.le
  have hr1 : r ≤ 1 := by
    dsimp [r]
    rw [div_le_one hQR]
    have hpi : (piQ : ℝ) / halfTurnP ≤ (scaleQ : ℝ) / 60000 := by
      norm_num [piQ, halfTurnP, scaleQ]
    have hmul : (a : ℝ) * (piQ : ℝ) / halfTurnP = (a : ℝ) * ((piQ : ℝ) / halfTurnP) := by ring
    nlinarith
  have harg : |(a : ℝ) * Real.pi / halfTurnP - r| ≤ 2 / (scaleQ : ℝ) := by
    have hpi1 := piQ_lt_pi
    have hpi2 := pi_lt_piQ_succ
    rw [abs_le]
    have hdiff1' : (a : ℝ) * ((piQ : ℝ) / scaleQ) / halfTurnP ≤ (a : ℝ) * Real.pi / halfTurnP := by
      have : (piQ : ℝ) / scaleQ ≤ Real.pi := hpi1.le
      gcongr
    have hdiff2 : (a : ℝ) * Real.pi / halfTurnP ≤
        (a : ℝ) * (((piQ : ℝ) + 1) / scaleQ) / halfTurnP := by
      have : Real.pi ≤ ((piQ : ℝ) + 1) / scaleQ := hpi2.le
      gcongr
    have h_ap : (a : ℝ) / halfTurnP ≤ 1 := by
      rw [div_le_one hPR]; norm_num [halfTurnP]; linarith
    constructor
    · have : r ≤ (a : ℝ) * ((piQ : ℝ) / scaleQ) / halfTurnP := by
        dsimp [r]
        have heq : (a : ℝ) * ((piQ : ℝ) / scaleQ) / halfTurnP =
            ((a : ℝ) * (piQ : ℝ) / halfTurnP) / scaleQ := by ring
        rw [heq]
        exact div_le_div_of_nonneg_right hxj_le hQR.le
      have : (0 : ℝ) ≤ 2 / (scaleQ : ℝ) := by positivity
      linarith
    · have hr_lb : ((a : ℝ) * (piQ : ℝ) / halfTurnP - 1) / scaleQ < r := by
        dsimp [r]; exact div_lt_div_of_pos_right (by linarith) hQR
      have heq1 : ((a : ℝ) * (piQ : ℝ) / halfTurnP - 1) / scaleQ =
          (a : ℝ) * ((piQ : ℝ) / scaleQ) / halfTurnP - 1 / (scaleQ : ℝ) := by ring
      have heq2 : (a : ℝ) * (((piQ : ℝ) + 1) / scaleQ) / halfTurnP -
          (a : ℝ) * ((piQ : ℝ) / scaleQ) / halfTurnP =
          ((a : ℝ) / halfTurnP) * (1 / (scaleQ : ℝ)) := by ring
      have hle1 : ((a : ℝ) / halfTurnP) * (1 / (scaleQ : ℝ)) ≤ 1 / (scaleQ : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (scaleQ : ℝ) := by positivity
        nlinarith
      have h2Q : (2 : ℝ) / scaleQ = 1 / (scaleQ : ℝ) + 1 / (scaleQ : ℝ) := by ring
      linarith
  have hx2_0 : 0 ≤ (x2 : ℝ) / scaleQ := by
    have : 0 ≤ x2 := Int.ediv_nonneg (mul_nonneg hxj0 hxj0) (by decide)
    exact div_nonneg (by exact_mod_cast this) hQR.le
  have hx2_le : (x2 : ℝ) / scaleQ ≤ r ^ 2 := by
    have hf := fdiv_le_real (xj * xj) scaleQ hQ
    dsimp [x2, r]
    push_cast at hf
    have : ((fdiv (xj * xj) scaleQ : ℤ) : ℝ) / scaleQ ≤ ((xj : ℝ) * (xj : ℝ) / scaleQ) / scaleQ :=
      div_le_div_of_nonneg_right hf hQR.le
    calc ((fdiv (xj * xj) scaleQ : ℤ) : ℝ) / scaleQ
        ≤ ((xj : ℝ) * (xj : ℝ) / scaleQ) / scaleQ := this
      _ = ((xj : ℝ) / scaleQ) ^ 2 := by ring
  have hx2_1 : (x2 : ℝ) / scaleQ ≤ 1 := by nlinarith
  have hx2_err : |(x2 : ℝ) / scaleQ - r ^ 2| ≤ 1 / (scaleQ : ℝ) := by
    have hf := real_lt_fdiv_add_one (xj * xj) scaleQ hQ
    dsimp [x2, r] at hx2_le ⊢
    push_cast at hf
    rw [abs_le]
    constructor
    · have : ((xj : ℝ) * (xj : ℝ) / scaleQ - 1) / scaleQ <
          ((fdiv (xj * xj) scaleQ : ℤ) : ℝ) / scaleQ :=
        div_lt_div_of_pos_right (by linarith) hQR
      have heq : ((xj : ℝ) * (xj : ℝ) / scaleQ - 1) / scaleQ =
          ((xj : ℝ) / scaleQ) ^ 2 - 1 / (scaleQ : ℝ) := by ring
      linarith
    · have : (0 : ℝ) ≤ 1 / (scaleQ : ℝ) := by positivity
      linarith
  exact ⟨hr0, hr1, harg, hx2_0, hx2_1, hx2_err⟩

lemma cosApproxQ_err (a : ℤ) (ha0 : 0 ≤ a) (ha1 : a ≤ 60000) :
    |Real.cos ((a : ℝ) * Real.pi / halfTurnP) - (cosApproxQ a : ℝ) / scaleQ| ≤
      200 / (scaleQ : ℝ) := by
  obtain ⟨hr0, hr1, harg, hx0, hx1, hxerr⟩ := arg_approx_bounds a ha0 ha1
  set xj := fdiv (a * piQ) halfTurnP
  set r : ℝ := (xj : ℝ) / scaleQ
  set x2 := fdiv (xj * xj) scaleQ
  set t1 := fdiv (scaleQ * x2) (2 * scaleQ)
  set t2 := fdiv (t1 * x2) (12 * scaleQ)
  set t3 := fdiv (t2 * x2) (30 * scaleQ)
  set t4 := fdiv (t3 * x2) (56 * scaleQ)
  set t5 := fdiv (t4 * x2) (90 * scaleQ)
  set t6 := fdiv (t5 * x2) (132 * scaleQ)
  set t7 := fdiv (t6 * x2) (182 * scaleQ)
  have hQ : (0 : ℝ) < (scaleQ : ℝ) := scaleQ_pos
  have he0 : |(scaleQ : ℝ) / scaleQ - 1| ≤ 3 / (scaleQ : ℝ) := by
    rw [div_self hQ.ne', sub_self, abs_zero]; positivity
  have he1 : |(t1 : ℝ) / scaleQ - r ^ 2 / 2| ≤ 3 / (scaleQ : ℝ) := by
    have h := step_term_err (t := scaleQ) (x2 := x2) (d := 2) (T := 1) (r2 := r ^ 2)
      (by omega) (by norm_num) (by norm_num) hx0 hx1 he0 hxerr
    convert h using 2; push_cast; ring
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have he2 : |(t2 : ℝ) / scaleQ - r ^ 4 / 24| ≤ 3 / (scaleQ : ℝ) := by
    have h := step_term_err (t := t1) (x2 := x2) (d := 12) (T := r ^ 2 / 2) (r2 := r ^ 2)
      (by omega) (by positivity) (by linarith) hx0 hx1 he1 hxerr
    convert h using 2; push_cast; ring
  have hr4 : r ^ 4 ≤ 1 := by nlinarith [sq_nonneg r]
  have he3 : |(t3 : ℝ) / scaleQ - r ^ 6 / 720| ≤ 3 / (scaleQ : ℝ) := by
    have h := step_term_err (t := t2) (x2 := x2) (d := 30) (T := r ^ 4 / 24) (r2 := r ^ 2)
      (by omega) (by positivity) (by linarith) hx0 hx1 he2 hxerr
    convert h using 2; push_cast; ring
  have hr6 : r ^ 6 ≤ 1 := by nlinarith [sq_nonneg r]
  have he4 : |(t4 : ℝ) / scaleQ - r ^ 8 / 40320| ≤ 3 / (scaleQ : ℝ) := by
    have h := step_term_err (t := t3) (x2 := x2) (d := 56) (T := r ^ 6 / 720) (r2 := r ^ 2)
      (by omega) (by positivity) (by linarith) hx0 hx1 he3 hxerr
    convert h using 2; push_cast; ring
  have hr8 : r ^ 8 ≤ 1 := by nlinarith [sq_nonneg r]
  have he5 : |(t5 : ℝ) / scaleQ - r ^ 10 / 3628800| ≤ 3 / (scaleQ : ℝ) := by
    have h := step_term_err (t := t4) (x2 := x2) (d := 90) (T := r ^ 8 / 40320) (r2 := r ^ 2)
      (by omega) (by positivity) (by linarith) hx0 hx1 he4 hxerr
    convert h using 2; push_cast; ring
  have hr10 : r ^ 10 ≤ 1 := by nlinarith [sq_nonneg r]
  have he6 : |(t6 : ℝ) / scaleQ - r ^ 12 / 479001600| ≤ 3 / (scaleQ : ℝ) := by
    have h := step_term_err (t := t5) (x2 := x2) (d := 132) (T := r ^ 10 / 3628800) (r2 := r ^ 2)
      (by omega) (by positivity) (by linarith) hx0 hx1 he5 hxerr
    convert h using 2; push_cast; ring
  have hr12 : r ^ 12 ≤ 1 := by nlinarith [sq_nonneg r]
  have he7 : |(t7 : ℝ) / scaleQ - r ^ 14 / 87178291200| ≤ 3 / (scaleQ : ℝ) := by
    have h := step_term_err (t := t6) (x2 := x2) (d := 182) (T := r ^ 12 / 479001600) (r2 := r ^ 2)
      (by omega) (by positivity) (by linarith) hx0 hx1 he6 hxerr
    convert h using 2; push_cast; ring
  have hval : (cosApproxQ a : ℝ) / scaleQ =
      1 - (t1 : ℝ) / scaleQ + (t2 : ℝ) / scaleQ - (t3 : ℝ) / scaleQ +
      (t4 : ℝ) / scaleQ - (t5 : ℝ) / scaleQ + (t6 : ℝ) / scaleQ - (t7 : ℝ) / scaleQ := by
    simp only [cosApproxQ, seqInt_eq]
    change (((scaleQ - t1 + t2 - t3 + t4 - t5 + t6 - t7 : ℤ) : ℝ) / scaleQ) = _
    push_cast
    field_simp [hQ.ne']
  have hpoly_err : |(1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 -
      r ^ 10 / 3628800 + r ^ 12 / 479001600 - r ^ 14 / 87178291200) -
      (cosApproxQ a : ℝ) / scaleQ| ≤ 21 / (scaleQ : ℝ) := by
    rw [hval]
    have h1 := abs_le.mp he1
    have h2 := abs_le.mp he2
    have h3 := abs_le.mp he3
    have h4 := abs_le.mp he4
    have h5 := abs_le.mp he5
    have h6 := abs_le.mp he6
    have h7 := abs_le.mp he7
    have h21 : (21 : ℝ) / scaleQ = 7 * (3 / (scaleQ : ℝ)) := by ring
    rw [abs_le]
    constructor <;> linarith
  have hlip : |Real.cos ((a : ℝ) * Real.pi / halfTurnP) - Real.cos r| ≤ 2 / (scaleQ : ℝ) :=
    (Real.abs_cos_sub_cos_le _ _).trans harg
  have htay := cos_taylor16 r hr0 hr1
  have h1 := abs_le.mp hlip
  have h2 := abs_le.mp htay
  have h3 := abs_le.mp hpoly_err
  have h200 : 2 / (scaleQ : ℝ) + 100 / (scaleQ : ℝ) + 21 / (scaleQ : ℝ) ≤ 200 / (scaleQ : ℝ) := by
    have : (0 : ℝ) < (scaleQ : ℝ) := scaleQ_pos
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) this.le
  rw [abs_le]
  constructor <;> linarith

lemma sinApproxQ_err (a : ℤ) (ha0 : 0 ≤ a) (ha1 : a ≤ 60000) :
    |Real.sin ((a : ℝ) * Real.pi / halfTurnP) - (sinApproxQ a : ℝ) / scaleQ| ≤
      200 / (scaleQ : ℝ) := by
  obtain ⟨hr0, hr1, harg, hx0, hx1, hxerr⟩ := arg_approx_bounds a ha0 ha1
  set xj := fdiv (a * piQ) halfTurnP
  set r : ℝ := (xj : ℝ) / scaleQ
  set x2 := fdiv (xj * xj) scaleQ
  set u1 := fdiv (xj * x2) (6 * scaleQ)
  set u2 := fdiv (u1 * x2) (20 * scaleQ)
  set u3 := fdiv (u2 * x2) (42 * scaleQ)
  set u4 := fdiv (u3 * x2) (72 * scaleQ)
  set u5 := fdiv (u4 * x2) (110 * scaleQ)
  set u6 := fdiv (u5 * x2) (156 * scaleQ)
  set u7 := fdiv (u6 * x2) (210 * scaleQ)
  have hQ : (0 : ℝ) < (scaleQ : ℝ) := scaleQ_pos
  have he0 : |(xj : ℝ) / scaleQ - r| ≤ 3 / (scaleQ : ℝ) := by
    simp only [r, sub_self, abs_zero]; positivity
  have he1 : |(u1 : ℝ) / scaleQ - r ^ 3 / 6| ≤ 3 / (scaleQ : ℝ) := by
    have h := step_term_err (t := xj) (x2 := x2) (d := 6) (T := r) (r2 := r ^ 2)
      (by omega) hr0 hr1 hx0 hx1 he0 hxerr
    convert h using 2; push_cast; ring
  have hr3 : r ^ 3 ≤ 1 := by nlinarith [sq_nonneg r]
  have he2 : |(u2 : ℝ) / scaleQ - r ^ 5 / 120| ≤ 3 / (scaleQ : ℝ) := by
    have h := step_term_err (t := u1) (x2 := x2) (d := 20) (T := r ^ 3 / 6) (r2 := r ^ 2)
      (by omega) (by positivity) (by linarith) hx0 hx1 he1 hxerr
    convert h using 2; push_cast; ring
  have hr5 : r ^ 5 ≤ 1 := by nlinarith [sq_nonneg r]
  have he3 : |(u3 : ℝ) / scaleQ - r ^ 7 / 5040| ≤ 3 / (scaleQ : ℝ) := by
    have h := step_term_err (t := u2) (x2 := x2) (d := 42) (T := r ^ 5 / 120) (r2 := r ^ 2)
      (by omega) (by positivity) (by linarith) hx0 hx1 he2 hxerr
    convert h using 2; push_cast; ring
  have hr7 : r ^ 7 ≤ 1 := by nlinarith [sq_nonneg r]
  have he4 : |(u4 : ℝ) / scaleQ - r ^ 9 / 362880| ≤ 3 / (scaleQ : ℝ) := by
    have h := step_term_err (t := u3) (x2 := x2) (d := 72) (T := r ^ 7 / 5040) (r2 := r ^ 2)
      (by omega) (by positivity) (by linarith) hx0 hx1 he3 hxerr
    convert h using 2; push_cast; ring
  have hr9 : r ^ 9 ≤ 1 := by nlinarith [sq_nonneg r]
  have he5 : |(u5 : ℝ) / scaleQ - r ^ 11 / 39916800| ≤ 3 / (scaleQ : ℝ) := by
    have h := step_term_err (t := u4) (x2 := x2) (d := 110) (T := r ^ 9 / 362880) (r2 := r ^ 2)
      (by omega) (by positivity) (by linarith) hx0 hx1 he4 hxerr
    convert h using 2; push_cast; ring
  have hr11 : r ^ 11 ≤ 1 := by nlinarith [sq_nonneg r]
  have he6 : |(u6 : ℝ) / scaleQ - r ^ 13 / 6227020800| ≤ 3 / (scaleQ : ℝ) := by
    have h := step_term_err (t := u5) (x2 := x2) (d := 156) (T := r ^ 11 / 39916800) (r2 := r ^ 2)
      (by omega) (by positivity) (by linarith) hx0 hx1 he5 hxerr
    convert h using 2; push_cast; ring
  have hr13 : r ^ 13 ≤ 1 := by nlinarith [sq_nonneg r]
  have he7 : |(u7 : ℝ) / scaleQ - r ^ 15 / 1307674368000| ≤ 3 / (scaleQ : ℝ) := by
    have h := step_term_err (t := u6) (x2 := x2) (d := 210) (T := r ^ 13 / 6227020800) (r2 := r ^ 2)
      (by omega) (by positivity) (by linarith) hx0 hx1 he6 hxerr
    convert h using 2; push_cast; ring
  have hval : (sinApproxQ a : ℝ) / scaleQ =
      r - (u1 : ℝ) / scaleQ + (u2 : ℝ) / scaleQ - (u3 : ℝ) / scaleQ +
      (u4 : ℝ) / scaleQ - (u5 : ℝ) / scaleQ + (u6 : ℝ) / scaleQ - (u7 : ℝ) / scaleQ := by
    simp only [sinApproxQ, seqInt_eq]
    change (((xj - u1 + u2 - u3 + u4 - u5 + u6 - u7 : ℤ) : ℝ) / scaleQ) = _
    dsimp [r]
    push_cast
    field_simp [hQ.ne']
  have hpoly_err : |(r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880 -
      r ^ 11 / 39916800 + r ^ 13 / 6227020800 - r ^ 15 / 1307674368000) -
      (sinApproxQ a : ℝ) / scaleQ| ≤ 21 / (scaleQ : ℝ) := by
    rw [hval]
    have h1 := abs_le.mp he1
    have h2 := abs_le.mp he2
    have h3 := abs_le.mp he3
    have h4 := abs_le.mp he4
    have h5 := abs_le.mp he5
    have h6 := abs_le.mp he6
    have h7 := abs_le.mp he7
    have h21 : (21 : ℝ) / scaleQ = 7 * (3 / (scaleQ : ℝ)) := by ring
    rw [abs_le]
    constructor <;> linarith
  have hlip : |Real.sin ((a : ℝ) * Real.pi / halfTurnP) - Real.sin r| ≤ 2 / (scaleQ : ℝ) :=
    (Real.abs_sin_sub_sin_le _ _).trans harg
  have htay := sin_taylor16 r hr0 hr1
  have h1 := abs_le.mp hlip
  have h2 := abs_le.mp htay
  have h3 := abs_le.mp hpoly_err
  have h200 : 2 / (scaleQ : ℝ) + 100 / (scaleQ : ℝ) + 21 / (scaleQ : ℝ) ≤ 200 / (scaleQ : ℝ) := by
    have : (0 : ℝ) < (scaleQ : ℝ) := scaleQ_pos
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) this.le
  rw [abs_le]
  constructor <;> linarith

lemma cos_le_cosUp (j : ℤ) :
    Real.cos ((j : ℝ) * Real.pi / halfTurnP) ≤ ((cosUp j : ℤ) : ℝ) / scaleS := by
  simp only [cosUp, seqInt_eq]
  set r := Int.emod (j + halfTurnP) (2 * halfTurnP) - halfTurnP
  set a : ℤ := Int.ofNat r.natAbs
  have hr_mod : ∃ k : ℤ, j = r + k * (2 * halfTurnP) := by
    refine ⟨(j + halfTurnP) / (2 * halfTurnP), ?_⟩
    have hdiv := Int.ediv_mul_add_emod (j + halfTurnP) (2 * halfTurnP)
    change j = ((j + halfTurnP) % (2 * halfTurnP) - halfTurnP) + (j + halfTurnP) / (2 * halfTurnP) * (2 * halfTurnP)
    linarith
  have hcos_eq : Real.cos ((j : ℝ) * Real.pi / halfTurnP) =
      Real.cos ((a : ℝ) * Real.pi / halfTurnP) := by
    obtain ⟨k, hk⟩ := hr_mod
    have h1 : (j : ℝ) * Real.pi / halfTurnP =
        (r : ℝ) * Real.pi / halfTurnP + (k : ℝ) * (2 * Real.pi) := by
      rw [hk]; push_cast; field_simp [halfTurnP_pos.ne']
    rw [h1, Real.cos_add_int_mul_two_pi]
    have ha_eq : (a : ℝ) = |(r : ℝ)| := by
      dsimp [a]; exact_mod_cast (Int.natCast_natAbs r)
    rw [ha_eq]
    rcases le_or_gt (0 : ℝ) (r : ℝ) with hr0 | hr0
    · rw [abs_of_nonneg hr0]
    · rw [abs_of_neg hr0, neg_mul, neg_div, Real.cos_neg]
  have ha0 : 0 ≤ a := by dsimp [a]; omega
  have ha_le : a ≤ 240000 := by
    have h1 : 0 ≤ Int.emod (j + halfTurnP) (2 * halfTurnP) :=
      Int.emod_nonneg _ (by decide)
    have h2 : Int.emod (j + halfTurnP) (2 * halfTurnP) < 2 * halfTurnP :=
      Int.emod_lt_of_pos _ (by decide)
    dsimp [a, r, halfTurnP] at h1 h2 ⊢
    omega
  set val : ℤ :=
    if a ≤ 60000 then cosApproxQ a
    else if a ≤ 120000 then sinApproxQ (120000 - a)
    else if a ≤ 180000 then -(sinApproxQ (a - 120000))
    else -(cosApproxQ (240000 - a))
  have herr : |Real.cos ((a : ℝ) * Real.pi / halfTurnP) - (val : ℝ) / scaleQ| ≤
      200 / (scaleQ : ℝ) := by
    dsimp [val]
    split_ifs with h1 h2 h3
    · exact cosApproxQ_err a ha0 h1
    · have harg : (a : ℝ) * Real.pi / halfTurnP =
          Real.pi / 2 - (((120000 - a : ℤ) : ℝ) * Real.pi / halfTurnP) := by
        push_cast; norm_num [halfTurnP]; ring
      rw [harg, Real.cos_pi_div_two_sub]
      exact sinApproxQ_err (120000 - a) (by omega) (by omega)
    · have harg : (a : ℝ) * Real.pi / halfTurnP =
          (((a - 120000 : ℤ) : ℝ) * Real.pi / halfTurnP) + Real.pi / 2 := by
        push_cast; norm_num [halfTurnP]; ring
      rw [harg, Real.cos_add_pi_div_two]
      have hs := sinApproxQ_err (a - 120000) (by omega) (by omega)
      rw [Int.cast_neg, neg_div, sub_neg_eq_add]
      have hneg : -Real.sin (((a - 120000 : ℤ) : ℝ) * Real.pi / halfTurnP) +
          (sinApproxQ (a - 120000) : ℝ) / scaleQ =
          -(Real.sin (((a - 120000 : ℤ) : ℝ) * Real.pi / halfTurnP) -
            (sinApproxQ (a - 120000) : ℝ) / scaleQ) := by ring
      rw [hneg, abs_neg]
      exact hs
    · have harg : (a : ℝ) * Real.pi / halfTurnP =
          Real.pi - (((240000 - a : ℤ) : ℝ) * Real.pi / halfTurnP) := by
        push_cast; norm_num [halfTurnP]; ring
      rw [harg, Real.cos_pi_sub]
      have hc := cosApproxQ_err (240000 - a) (by omega) (by omega)
      rw [Int.cast_neg, neg_div, sub_neg_eq_add]
      have hneg : -Real.cos (((240000 - a : ℤ) : ℝ) * Real.pi / halfTurnP) +
          (cosApproxQ (240000 - a) : ℝ) / scaleQ =
          -(Real.cos (((240000 - a : ℤ) : ℝ) * Real.pi / halfTurnP) -
            (cosApproxQ (240000 - a) : ℝ) / scaleQ) := by ring
      rw [hneg, abs_neg]
      exact hc
  rw [hcos_eq]
  have hle1 : Real.cos ((a : ℝ) * Real.pi / halfTurnP) ≤ ((val + 200 : ℤ) : ℝ) / scaleQ := by
    have := (abs_le.mp herr).2
    push_cast
    linarith [add_div (val : ℝ) 200 (scaleQ : ℝ)]
  have hcdiv := real_le_cdiv (val + 200) 100000 (by decide)
  have hQS : (scaleQ : ℝ) = (100000 : ℝ) * (scaleS : ℝ) := by norm_num [scaleQ, scaleS]
  calc Real.cos ((a : ℝ) * Real.pi / halfTurnP)
      ≤ ((val + 200 : ℤ) : ℝ) / scaleQ := hle1
    _ = (((val + 200 : ℤ) : ℝ) / 100000) / scaleS := by rw [hQS, div_div]
    _ ≤ ((cdiv (val + 200) 100000 : ℤ) : ℝ) / scaleS := by
        apply div_le_div_of_nonneg_right _ scaleS_pos.le
        exact_mod_cast hcdiv

lemma cos_le_cosMax (l r : ℤ) (θ : ℝ)
    (hl : (l : ℝ) * Real.pi / halfTurnP ≤ θ)
    (hr : θ ≤ (r : ℝ) * Real.pi / halfTurnP) :
    Real.cos θ ≤ ((cosMax l r : ℤ) : ℝ) / scaleS := by
  unfold cosMax
  split_ifs with hhit
  · rw [div_self scaleS_pos.ne']
    exact Real.cos_le_one θ
  · rw [maxInt_eq]
    have hnot : r < cdiv l (2 * halfTurnP) * (2 * halfTurnP) := not_le.mp hhit
    set k : ℤ := cdiv l (2 * halfTurnP) - 1
    have hkl : k * (2 * halfTurnP) < l := by
      have hlt := cdiv_lt_real_add_one l (2 * halfTurnP) (by decide)
      have hP : (0 : ℝ) < (2 * halfTurnP : ℤ) := by norm_num [halfTurnP]
      have h1 : ((cdiv l (2 * halfTurnP) - 1 : ℤ) : ℝ) < (l : ℝ) / ((2 * halfTurnP : ℤ) : ℝ) := by
        push_cast at hlt ⊢; linarith
      have h2 := (lt_div_iff₀ hP).mp h1
      have h3 : ((k * (2 * halfTurnP) : ℤ) : ℝ) < (l : ℝ) := by
        dsimp [k]; push_cast at h2 ⊢; linarith
      exact_mod_cast h3
    have hkr : r < (k + 1) * (2 * halfTurnP) := by
      dsimp [k]; linarith
    set a : ℝ := (l : ℝ) * Real.pi / halfTurnP - (k : ℝ) * (2 * Real.pi)
    set b : ℝ := (r : ℝ) * Real.pi / halfTurnP - (k : ℝ) * (2 * Real.pi)
    set t : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have ha_pos : 0 < a := by
      dsimp [a]
      have hklR : ((k * (2 * halfTurnP) : ℤ) : ℝ) < (l : ℝ) := by exact_mod_cast hkl
      push_cast at hklR
      have h1 : (l : ℝ) * Real.pi / halfTurnP - (k : ℝ) * (2 * Real.pi) =
          ((l : ℝ) - (k : ℝ) * (2 * halfTurnP)) * (Real.pi / halfTurnP) := by
        field_simp [halfTurnP_pos.ne']
      rw [h1]
      exact mul_pos (by linarith) (div_pos Real.pi_pos halfTurnP_pos)
    have hb_lt : b < 2 * Real.pi := by
      dsimp [b]
      have hkrR : (r : ℝ) < (((k + 1) * (2 * halfTurnP) : ℤ) : ℝ) := by exact_mod_cast hkr
      push_cast at hkrR
      have h1 : 2 * Real.pi - ((r : ℝ) * Real.pi / halfTurnP - (k : ℝ) * (2 * Real.pi)) =
          (((k : ℝ) + 1) * (2 * halfTurnP) - (r : ℝ)) * (Real.pi / halfTurnP) := by
        field_simp [halfTurnP_pos.ne']; ring
      have hpos : 0 < 2 * Real.pi - ((r : ℝ) * Real.pi / halfTurnP - (k : ℝ) * (2 * Real.pi)) := by
        rw [h1]; exact mul_pos (by linarith) (div_pos Real.pi_pos halfTurnP_pos)
      linarith
    have hta : a ≤ t := by dsimp [a, t]; linarith
    have htb : t ≤ b := by dsimp [b, t]; linarith
    have hcos_t : Real.cos θ = Real.cos t := by
      have : θ = t + (k : ℝ) * (2 * Real.pi) := by dsimp [t]; ring
      rw [this, Real.cos_add_int_mul_two_pi]
    have hcos_a : Real.cos ((l : ℝ) * Real.pi / halfTurnP) = Real.cos a := by
      have : (l : ℝ) * Real.pi / halfTurnP = a + (k : ℝ) * (2 * Real.pi) := by dsimp [a]; ring
      rw [this, Real.cos_add_int_mul_two_pi]
    have hcos_b : Real.cos ((r : ℝ) * Real.pi / halfTurnP) = Real.cos b := by
      have : (r : ℝ) * Real.pi / halfTurnP = b + (k : ℝ) * (2 * Real.pi) := by dsimp [b]; ring
      rw [this, Real.cos_add_int_mul_two_pi]
    have hcos_le : Real.cos t ≤ max (Real.cos a) (Real.cos b) := by
      rcases le_or_gt t Real.pi with htpi | htpi
      · exact le_max_of_le_left
          (Real.strictAntiOn_cos.antitoneOn ⟨ha_pos.le, by linarith⟩ ⟨by linarith, htpi⟩ hta)
      · apply le_max_of_le_right
        have h1 : Real.cos t = Real.cos (2 * Real.pi - t) := by rw [Real.cos_two_pi_sub]
        have h2 : Real.cos b = Real.cos (2 * Real.pi - b) := by rw [Real.cos_two_pi_sub]
        rw [h1, h2]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [hcos_t]
    calc Real.cos t ≤ max (Real.cos a) (Real.cos b) := hcos_le
      _ = max (Real.cos ((l : ℝ) * Real.pi / halfTurnP))
              (Real.cos ((r : ℝ) * Real.pi / halfTurnP)) := by rw [hcos_a, hcos_b]
      _ ≤ max (((cosUp l : ℤ) : ℝ) / scaleS) (((cosUp r : ℤ) : ℝ) / scaleS) :=
          max_le_max (cos_le_cosUp l) (cos_le_cosUp r)
      _ = ((max (cosUp l) (cosUp r) : ℤ) : ℝ) / scaleS := by
          rw [Int.cast_max]
          rcases le_total (cosUp l) (cosUp r) with hle | hle
          · have hleR : ((cosUp l : ℤ) : ℝ) / scaleS ≤ ((cosUp r : ℤ) : ℝ) / scaleS :=
              div_le_div_of_nonneg_right (by exact_mod_cast hle) scaleS_pos.le
            rw [max_eq_right hleR, max_eq_right (by exact_mod_cast hle : ((cosUp l : ℤ) : ℝ) ≤ (cosUp r : ℤ))]
          · have hleR : ((cosUp r : ℤ) : ℝ) / scaleS ≤ ((cosUp l : ℤ) : ℝ) / scaleS :=
              div_le_div_of_nonneg_right (by exact_mod_cast hle) scaleS_pos.le
            rw [max_eq_left hleR, max_eq_left (by exact_mod_cast hle : ((cosUp r : ℤ) : ℝ) ≤ (cosUp l : ℤ))]

private lemma expUpLoop_ge (yQ : ℤ) (hy0 : 0 ≤ yQ) (k : ℕ) (hk : k ≤ 15)
    (t acc : ℤ) (n : ℕ) (hn : n = 15 - k)
    (ht : ((yQ : ℝ) / scaleQ) ^ n / (n.factorial : ℝ) ≤ (t : ℝ) / scaleQ)
    (hacc : (∑ m ∈ Finset.range (n + 1), ((yQ : ℝ) / scaleQ) ^ m / (m.factorial : ℝ)) ≤
      (acc : ℝ) / scaleQ) :
    (∑ m ∈ Finset.range 16, ((yQ : ℝ) / scaleQ) ^ m / (m.factorial : ℝ)) ≤
      ((expUpLoop yQ k t acc : ℤ) : ℝ) / scaleQ := by
  induction k generalizing t acc n with
  | zero =>
    have hn15 : n = 15 := by omega
    subst hn15
    simpa [expUpLoop] using hacc
  | succ k' ih =>
    simp only [expUpLoop, seqInt_eq]
    have hidx : (16 - (k' + 1) : ℕ) = n + 1 := by omega
    set t' := cdiv (t * yQ) ((Int.ofNat (16 - (k' + 1))) * scaleQ)
    have hQ : (0 : ℝ) < (scaleQ : ℝ) := scaleQ_pos
    have hidx_pos : (0 : ℤ) < (Int.ofNat (16 - (k' + 1))) * scaleQ := by
      have hpos : (0 : ℤ) < ((16 - (k' + 1) : ℕ) : ℤ) := by omega
      exact mul_pos hpos (by decide)
    have ht' : ((yQ : ℝ) / scaleQ) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ (t' : ℝ) / scaleQ := by
      have hc := real_le_cdiv (t * yQ) ((Int.ofNat (16 - (k' + 1))) * scaleQ) hidx_pos
      have hy0R : 0 ≤ (yQ : ℝ) / scaleQ := div_nonneg (by exact_mod_cast hy0) hQ.le
      have hidxZ : Int.ofNat (16 - (k' + 1)) = ((n + 1 : ℕ) : ℤ) := by
        change ((16 - (k' + 1) : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ); omega
      have hidxR : ((Int.ofNat (16 - (k' + 1)) : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        rw [hidxZ]; push_cast; ring
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      calc ((yQ : ℝ) / scaleQ) ^ (n + 1) / ((n + 1).factorial : ℝ)
          = (((yQ : ℝ) / scaleQ) ^ n / (n.factorial : ℝ)) * ((yQ : ℝ) / scaleQ) / ((n + 1 : ℕ) : ℝ) := by
            rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp [hn1_pos.ne']
        _ ≤ ((t : ℝ) / scaleQ) * ((yQ : ℝ) / scaleQ) / ((n + 1 : ℕ) : ℝ) := by
            gcongr
        _ = ((t * yQ : ℤ) : ℝ) / (((Int.ofNat (16 - (k' + 1))) * scaleQ : ℤ) : ℝ) / scaleQ := by
            rw [Int.cast_mul, Int.cast_mul, hidxR]; field_simp [hQ.ne', hn1_pos.ne']
        _ ≤ (t' : ℝ) / scaleQ := div_le_div_of_nonneg_right hc hQ.le
    have hacc' : (∑ m ∈ Finset.range (n + 2), ((yQ : ℝ) / scaleQ) ^ m / (m.factorial : ℝ)) ≤
        ((acc + t' : ℤ) : ℝ) / scaleQ := by
      rw [Finset.sum_range_succ]
      push_cast
      rw [add_div]
      exact add_le_add hacc ht'
    exact ih (by omega) t' (acc + t') (n + 1) (by omega) ht' hacc'

lemma exp_le_expUp (num den : ℤ) (h0 : 0 ≤ num) (h2 : num ≤ 2 * den) (hd : 0 < den) :
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ ((expUp num den : ℤ) : ℝ) / scaleS := by
  simp only [expUp, seqInt_eq]
  set yQ := cdiv (num * scaleQ) (4 * den)
  have hQ : (0 : ℝ) < (scaleQ : ℝ) := scaleQ_pos
  have hS : (0 : ℝ) < (scaleS : ℝ) := scaleS_pos
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
  have hyQ_ge : (num : ℝ) / (4 * (den : ℝ)) ≤ (yQ : ℝ) / scaleQ := by
    have hc := real_le_cdiv (num * scaleQ) (4 * den) (by omega)
    push_cast at hc
    rw [div_le_div_iff₀ (by positivity) hQ]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (den : ℝ))).mp hc
    linarith
  have hyQ_nonneg : 0 ≤ yQ := by
    have : (0 : ℝ) ≤ (yQ : ℝ) / scaleQ := le_trans (by positivity) hyQ_ge
    have : (0 : ℝ) ≤ (yQ : ℝ) := (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
    exact_mod_cast this
  have hyQ_le : (yQ : ℝ) / scaleQ ≤ 1 := by
    have hlt := cdiv_lt_real_add_one (num * scaleQ) (4 * den) (by omega)
    push_cast at hlt
    have h2R : (num : ℝ) ≤ 2 * (den : ℝ) := by exact_mod_cast h2
    have h1 : (num : ℝ) * (scaleQ : ℝ) / (4 * (den : ℝ)) ≤ (scaleQ : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2' : (yQ : ℝ) ≤ (scaleQ : ℝ) / 2 + 1 := by linarith
    rw [div_le_one hQ]
    norm_num [scaleQ] at h2' ⊢
    linarith
  have hsum_le : (∑ m ∈ Finset.range 16, ((yQ : ℝ) / scaleQ) ^ m / (m.factorial : ℝ)) ≤
      ((expUpLoop yQ 15 scaleQ scaleQ : ℤ) : ℝ) / scaleQ := by
    refine expUpLoop_ge yQ hyQ_nonneg 15 (le_refl 15) scaleQ scaleQ 0 rfl ?_ ?_
    · simp [div_self hQ.ne']
    · simp [div_self hQ.ne']
  have hexp_yQ : Real.exp ((yQ : ℝ) / scaleQ) ≤
      ((expUpLoop yQ 15 scaleQ scaleQ + 1 : ℤ) : ℝ) / scaleQ := by
    set y : ℝ := (yQ : ℝ) / scaleQ
    have hy0 : 0 ≤ y := div_nonneg (by exact_mod_cast hyQ_nonneg) hQ.le
    have hbd := Real.exp_bound (x := y) (by rw [abs_of_nonneg hy0]; exact hyQ_le) (n := 16) (by omega)
    have hrem : y ^ 16 * ((16 + 1 : ℕ) * ((Nat.factorial 16 : ℝ) * 16)⁻¹) ≤ 1 / (scaleQ : ℝ) := by
      have hy_half : y ≤ 3 / 4 := by
        have hlt := cdiv_lt_real_add_one (num * scaleQ) (4 * den) (by omega)
        push_cast at hlt
        have h2R : (num : ℝ) ≤ 2 * (den : ℝ) := by exact_mod_cast h2
        have h1 : (num : ℝ) * (scaleQ : ℝ) / (4 * (den : ℝ)) ≤ (scaleQ : ℝ) / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        dsimp [y]
        rw [div_le_iff₀ hQ]
        have hlt2 : (yQ : ℝ) ≤ (scaleQ : ℝ) / 2 + 1 := by linarith
        norm_num [scaleQ] at hlt2 ⊢
        linarith
      calc y ^ 16 * ((16 + 1 : ℕ) * ((Nat.factorial 16 : ℝ) * 16)⁻¹)
          ≤ (3 / 4 : ℝ) ^ 16 * ((16 + 1 : ℕ) * ((Nat.factorial 16 : ℝ) * 16)⁻¹) := by gcongr
        _ ≤ 1 / (scaleQ : ℝ) := by norm_num [Nat.factorial, scaleQ]
    have hdiff := (abs_le.mp hbd).2
    dsimp [y] at hdiff hrem
    have hdiff' : Real.exp ((yQ : ℝ) / scaleQ) -
        ∑ m ∈ Finset.range 16, ((yQ : ℝ) / scaleQ) ^ m / (m.factorial : ℝ) ≤
        1 / (scaleQ : ℝ) := by
      refine (abs_le.mp hbd).2.trans ?_
      have habs : |(yQ : ℝ) / scaleQ| = (yQ : ℝ) / scaleQ :=
        abs_of_nonneg (div_nonneg (by exact_mod_cast hyQ_nonneg) hQ.le)
      have hcast : ((Nat.succ 16 : ℕ) : ℝ) / ((Nat.factorial 16 : ℝ) * (16 : ℕ)) =
          ((16 + 1 : ℕ) : ℝ) * ((Nat.factorial 16 : ℝ) * 16)⁻¹ := by
        rw [div_eq_mul_inv, Nat.succ_eq_add_one]
        norm_num
      dsimp only [y]
      rw [habs, hcast]
      exact hrem
    push_cast
    rw [add_div]
    linarith
  set e1 := expUpLoop yQ 15 scaleQ scaleQ + 1
  set e2 := cdiv (e1 * e1) scaleQ
  set e4 := cdiv (e2 * e2) scaleQ
  have he1_ge : Real.exp ((num : ℝ) / (4 * (den : ℝ))) ≤ (e1 : ℝ) / scaleQ :=
    (Real.exp_le_exp.mpr hyQ_ge).trans hexp_yQ
  have he1_pos : (0 : ℝ) ≤ (e1 : ℝ) / scaleQ := le_trans (Real.exp_pos _).le he1_ge
  have he2_ge : Real.exp ((num : ℝ) / (2 * (den : ℝ))) ≤ (e2 : ℝ) / scaleQ := by
    have hsq : Real.exp ((num : ℝ) / (2 * (den : ℝ))) =
        Real.exp ((num : ℝ) / (4 * (den : ℝ))) * Real.exp ((num : ℝ) / (4 * (den : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsq]
    have hc := real_le_cdiv (e1 * e1) scaleQ (by decide)
    push_cast at hc
    calc Real.exp ((num : ℝ) / (4 * (den : ℝ))) * Real.exp ((num : ℝ) / (4 * (den : ℝ)))
        ≤ ((e1 : ℝ) / scaleQ) * ((e1 : ℝ) / scaleQ) := mul_le_mul he1_ge he1_ge (Real.exp_pos _).le he1_pos
      _ = ((e1 : ℝ) * (e1 : ℝ) / scaleQ) / scaleQ := by ring
      _ ≤ (e2 : ℝ) / scaleQ := div_le_div_of_nonneg_right hc hQ.le
  have he2_pos : (0 : ℝ) ≤ (e2 : ℝ) / scaleQ := le_trans (Real.exp_pos _).le he2_ge
  have he4_ge : Real.exp ((num : ℝ) / (den : ℝ)) ≤ (e4 : ℝ) / scaleQ := by
    have hsq : Real.exp ((num : ℝ) / (den : ℝ)) =
        Real.exp ((num : ℝ) / (2 * (den : ℝ))) * Real.exp ((num : ℝ) / (2 * (den : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsq]
    have hc := real_le_cdiv (e2 * e2) scaleQ (by decide)
    push_cast at hc
    calc Real.exp ((num : ℝ) / (2 * (den : ℝ))) * Real.exp ((num : ℝ) / (2 * (den : ℝ)))
        ≤ ((e2 : ℝ) / scaleQ) * ((e2 : ℝ) / scaleQ) := mul_le_mul he2_ge he2_ge (Real.exp_pos _).le he2_pos
      _ = ((e2 : ℝ) * (e2 : ℝ) / scaleQ) / scaleQ := by ring
      _ ≤ (e4 : ℝ) / scaleQ := div_le_div_of_nonneg_right hc hQ.le
  have hc4 := real_le_cdiv e4 100000 (by decide)
  have hQS : (scaleQ : ℝ) = (100000 : ℝ) * (scaleS : ℝ) := by norm_num [scaleQ, scaleS]
  calc Real.exp ((num : ℝ) / (den : ℝ))
      ≤ (e4 : ℝ) / scaleQ := he4_ge
    _ = ((e4 : ℝ) / 100000) / scaleS := by rw [hQS, div_div]
    _ ≤ ((cdiv e4 100000 : ℤ) : ℝ) / scaleS := by
        apply div_le_div_of_nonneg_right _ hS.le
        exact_mod_cast hc4

/-! ## Directional projections, Lemma 5.1, and soundness of `mkWeights`/`arcBound`/`arcSweep` -/

/-- Directional projection `π_φ(w) = Re(e^{-iφ} w)`. -/
noncomputable def projDir (φ : ℝ) (w : ℂ) : ℝ :=
  (Complex.exp (-(φ : ℂ) * Complex.I) * w).re

lemma projDir_eq (φ : ℝ) (w : ℂ) :
    projDir φ w = Real.cos φ * w.re + Real.sin φ * w.im := by
  unfold projDir
  rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp only [add_mul, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
  ring

lemma projDir_add (φ : ℝ) (w₁ w₂ : ℂ) :
    projDir φ (w₁ + w₂) = projDir φ w₁ + projDir φ w₂ := by
  simp only [projDir_eq, Complex.add_re, Complex.add_im]; ring

lemma projDir_sub (φ : ℝ) (w₁ w₂ : ℂ) :
    projDir φ (w₁ - w₂) = projDir φ w₁ - projDir φ w₂ := by
  simp only [projDir_eq, Complex.sub_re, Complex.sub_im]; ring

lemma projDir_smul_real (φ c : ℝ) (w : ℂ) :
    projDir φ ((c : ℂ) * w) = c * projDir φ w := by
  simp only [projDir_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

lemma projDir_zero (φ : ℝ) : projDir φ 0 = 0 := by
  simp [projDir_eq]

lemma projDir_one (φ : ℝ) : projDir φ 1 = Real.cos φ := by
  simp [projDir_eq]

lemma projDir_pi (w : ℂ) : projDir Real.pi w = -w.re := by
  simp [projDir_eq]

lemma projDir_add_pi (φ : ℝ) (w : ℂ) : projDir (φ + Real.pi) w = -projDir φ w := by
  simp [projDir_eq, Real.cos_add_pi, Real.sin_add_pi]; ring

lemma projDir_add_int_mul_two_pi (φ : ℝ) (k : ℤ) (w : ℂ) :
    projDir (φ + (k : ℝ) * (2 * Real.pi)) w = projDir φ w := by
  simp [projDir_eq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma projDir_le_norm (φ : ℝ) (w : ℂ) : projDir φ w ≤ ‖w‖ := by
  unfold projDir
  calc (Complex.exp (-(φ : ℂ) * Complex.I) * w).re
      ≤ ‖Complex.exp (-(φ : ℂ) * Complex.I) * w‖ := Complex.re_le_norm _
    _ = ‖Complex.exp (-(φ : ℂ) * Complex.I)‖ * ‖w‖ := norm_mul _ _
    _ = 1 * ‖w‖ := by
        rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        rw [Complex.norm_exp_ofReal_mul_I]
    _ = ‖w‖ := one_mul _

lemma exists_projDir_eq_norm (w : ℂ) : ∃ φ : ℝ, projDir φ w = ‖w‖ := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw, projDir_eq]⟩
  · refine ⟨Complex.arg w, ?_⟩
    rw [projDir_eq]
    have hcos := Complex.cos_arg hw
    have hsin := Complex.sin_arg w
    have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hsq : w.re * w.re + w.im * w.im = ‖w‖ * ‖w‖ := by
      have := Complex.sq_norm w
      rw [Complex.normSq_apply] at this
      linarith
    rw [hcos, hsin]
    field_simp [hnorm]
    linarith

lemma projDir_rot_mul (φ θ : ℝ) (w : ℂ) :
    projDir φ (Complex.exp ((θ : ℂ) * Complex.I) * w) = projDir (φ - θ) w := by
  unfold projDir
  rw [← mul_assoc, ← Complex.exp_add]
  have hexp : -(φ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = -((φ - θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp]

/-- Exact two-direction interpolation identity (Lemma 5.1, eq:interp). -/
lemma projDir_interp (α H u : ℝ) (hsin : Real.sin H ≠ 0) (w : ℂ) :
    projDir (α + u) w =
      (Real.sin (H - u) / Real.sin H) * projDir α w +
      (Real.sin u / Real.sin H) * projDir (α + H) w := by
  simp only [projDir_eq]
  have hcos : Real.cos (α + u) =
      (Real.sin (H - u) / Real.sin H) * Real.cos α +
      (Real.sin u / Real.sin H) * Real.cos (α + H) := by
    field_simp [hsin]
    rw [Real.sin_sub, Real.cos_add, Real.cos_add]
    ring
  have hsin_eq : Real.sin (α + u) =
      (Real.sin (H - u) / Real.sin H) * Real.sin α +
      (Real.sin u / Real.sin H) * Real.sin (α + H) := by
    field_simp [hsin]
    rw [Real.sin_sub, Real.sin_add, Real.sin_add]
    ring
  rw [hcos, hsin_eq]
  ring

/-- Sum of interpolation weights lies in `[1, sec(H/2)]` (Lemma 5.1). -/
lemma interp_weights_sum_bounds {H u : ℝ} (hH0 : 0 < H) (hHpi : H < Real.pi)
    (hu0 : 0 ≤ u) (huH : u ≤ H) :
    1 ≤ Real.sin (H - u) / Real.sin H + Real.sin u / Real.sin H ∧
    Real.sin (H - u) / Real.sin H + Real.sin u / Real.sin H ≤ 1 / Real.cos (H / 2) := by
  have hsinH : 0 < Real.sin H := Real.sin_pos_of_pos_of_lt_pi hH0 hHpi
  have hsin_half : 0 < Real.sin (H / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_half : 0 < Real.cos (H / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsum_eq : Real.sin (H - u) / Real.sin H + Real.sin u / Real.sin H =
      Real.cos (u - H / 2) / Real.cos (H / 2) := by
    rw [← add_div]
    have hnum : Real.sin (H - u) + Real.sin u = 2 * Real.sin (H / 2) * Real.cos (u - H / 2) := by
      have := Real.sin_add_sin (H - u) u
      rw [show H - u + u = H by ring,
          show (H - u - u) / 2 = -(u - H / 2) by ring, Real.cos_neg] at this
      linarith
    have hden : Real.sin H = 2 * Real.sin (H / 2) * Real.cos (H / 2) := by
      have := Real.sin_two_mul (H / 2)
      rw [show 2 * (H / 2) = H by ring] at this
      exact this
    rw [hnum, hden]
    field_simp [hsin_half.ne', hcos_half.ne']
  rw [hsum_eq]
  constructor
  · rw [one_le_div hcos_half]
    have habs : |u - H / 2| ≤ H / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← Real.cos_abs (u - H / 2)]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith⟩ ⟨by linarith, by linarith⟩ habs
  · exact div_le_div_of_nonneg_right (Real.cos_le_one _) hcos_half.le

lemma sin_angle_from_cos (z : ℤ) :
    Real.sin ((z : ℝ) * Real.pi / halfTurnP) =
      Real.cos (((halfTurnP / 2 - z : ℤ) : ℝ) * Real.pi / halfTurnP) := by
  have harg : ((halfTurnP / 2 - z : ℤ) : ℝ) * Real.pi / halfTurnP =
      Real.pi / 2 - (z : ℝ) * Real.pi / halfTurnP := by
    push_cast; norm_num [halfTurnP]; ring
  rw [harg, Real.cos_pi_div_two_sub]

lemma neg_sin_angle_from_cos (z : ℤ) :
    -Real.sin ((z : ℝ) * Real.pi / halfTurnP) =
      Real.cos (((halfTurnP / 2 + z : ℤ) : ℝ) * Real.pi / halfTurnP) := by
  have harg : ((halfTurnP / 2 + z : ℤ) : ℝ) * Real.pi / halfTurnP =
      (z : ℝ) * Real.pi / halfTurnP + Real.pi / 2 := by
    push_cast; norm_num [halfTurnP]; ring
  rw [harg, Real.cos_add_pi_div_two]

lemma cos_le_neg_cosUp (j : ℤ) :
    ((-cosUp (halfTurnP - j) : ℤ) : ℝ) / scaleS ≤ Real.cos ((j : ℝ) * Real.pi / halfTurnP) := by
  have h := cos_le_cosUp (halfTurnP - j)
  have harg : ((halfTurnP - j : ℤ) : ℝ) * Real.pi / halfTurnP =
      Real.pi - (j : ℝ) * Real.pi / halfTurnP := by
    push_cast; field_simp [halfTurnP_pos.ne']
  rw [harg, Real.cos_pi_sub] at h
  push_cast
  rw [neg_div]
  linarith

lemma neg_cosUp_add_P_le_cos (j : ℤ) :
    ((-cosUp (halfTurnP + j) : ℤ) : ℝ) / scaleS ≤ Real.cos ((j : ℝ) * Real.pi / halfTurnP) := by
  have h := cos_le_cosUp (halfTurnP + j)
  have harg : ((halfTurnP + j : ℤ) : ℝ) * Real.pi / halfTurnP =
      (j : ℝ) * Real.pi / halfTurnP + Real.pi := by
    push_cast; field_simp [halfTurnP_pos.ne']; ring
  rw [harg, Real.cos_add_pi] at h
  push_cast
  rw [neg_div]
  linarith

lemma mkWeights_bounds (angle h : ℤ) (hh0 : 0 < h) (hhP : h < halfTurnP / 2)
    (hdenHi : 0 < -(cosUp (halfTurnP / 2 + h))) :
    let w := mkWeights angle h
    let j := Int.emod angle h
    let c1 := Real.sin (((h - j : ℤ) : ℝ) * Real.pi / halfTurnP) /
              Real.sin ((h : ℝ) * Real.pi / halfTurnP)
    let c2 := Real.sin ((j : ℝ) * Real.pi / halfTurnP) /
              Real.sin ((h : ℝ) * Real.pi / halfTurnP)
    w.idx = fdiv angle h ∧
    0 ≤ c1 ∧ 0 ≤ c2 ∧
    ((w.aLo : ℝ) / scaleS ≤ c1 ∧ c1 ≤ (w.aHi : ℝ) / scaleS) ∧
    ((w.bLo : ℝ) / scaleS ≤ c2 ∧ c2 ≤ (w.bHi : ℝ) / scaleS) := by
  intro w j c1 c2
  have hS : (0 : ℝ) < scaleS := scaleS_pos
  have hj0 : 0 ≤ j := Int.emod_nonneg angle (ne_of_gt hh0)
  have hjh : j < h := Int.emod_lt_of_pos angle hh0
  have hsinH_pos : 0 < Real.sin ((h : ℝ) * Real.pi / halfTurnP) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
      exact div_pos (mul_pos this Real.pi_pos) halfTurnP_pos
    · have : (h : ℝ) < (halfTurnP : ℝ) / 2 := by
        have : (h : ℝ) < ((halfTurnP / 2 : ℤ) : ℝ) := by exact_mod_cast hhP
        norm_num [halfTurnP] at this ⊢; linarith
      have hPR := halfTurnP_pos
      rw [div_lt_iff₀ hPR]
      nlinarith [Real.pi_pos]
  have hdenHi_le : ((-(cosUp (halfTurnP / 2 + h)) : ℤ) : ℝ) / scaleS ≤
      Real.sin ((h : ℝ) * Real.pi / halfTurnP) := by
    have h1 := cos_le_cosUp (halfTurnP / 2 + h)
    rw [← neg_sin_angle_from_cos h] at h1
    push_cast; rw [neg_div]; linarith
  have hdenLo_ge : Real.sin ((h : ℝ) * Real.pi / halfTurnP) ≤
      ((cosUp (halfTurnP / 2 - h) : ℤ) : ℝ) / scaleS := by
    rw [sin_angle_from_cos h]
    exact cos_le_cosUp (halfTurnP / 2 - h)
  have hdenLo_pos_Z : (0 : ℤ) < cosUp (halfTurnP / 2 - h) := by
    have : (0 : ℝ) < ((cosUp (halfTurnP / 2 - h) : ℤ) : ℝ) / scaleS := lt_of_lt_of_le hsinH_pos hdenLo_ge
    have : (0 : ℝ) < (cosUp (halfTurnP / 2 - h) : ℝ) := (div_pos_iff_of_pos_right hS).mp this
    exact_mod_cast this
  have hterm : ∀ z : ℤ, 0 ≤ z → z ≤ h →
      let cz := Real.sin ((z : ℝ) * Real.pi / halfTurnP) / Real.sin ((h : ℝ) * Real.pi / halfTurnP)
      0 ≤ cz ∧
      ((fdiv (-(scaleS * cosUp (halfTurnP / 2 + z))) (cosUp (halfTurnP / 2 - h)) : ℤ) : ℝ) / scaleS ≤ cz ∧
      cz ≤ ((cdiv (scaleS * cosUp (halfTurnP / 2 - z)) (-(cosUp (halfTurnP / 2 + h))) : ℤ) : ℝ) / scaleS := by
    intro z hz0 hzh cz
    have hsinz_nn : 0 ≤ Real.sin ((z : ℝ) * Real.pi / halfTurnP) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · have : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
        exact div_nonneg (mul_nonneg this Real.pi_pos.le) halfTurnP_pos.le
      · have hzhR : (z : ℝ) ≤ (h : ℝ) := by exact_mod_cast hzh
        have hhPR : (h : ℝ) < (halfTurnP : ℝ) := by
          have : (h : ℝ) < ((halfTurnP / 2 : ℤ) : ℝ) := by exact_mod_cast hhP
          norm_num [halfTurnP] at this ⊢; linarith
        rw [div_le_iff₀ halfTurnP_pos]
        nlinarith [Real.pi_pos]
    refine ⟨div_nonneg hsinz_nn hsinH_pos.le, ?_, ?_⟩
    · have hf := fdiv_le_real (-(scaleS * cosUp (halfTurnP / 2 + z))) (cosUp (halfTurnP / 2 - h)) hdenLo_pos_Z
      have hnum_le : ((-(cosUp (halfTurnP / 2 + z)) : ℤ) : ℝ) / scaleS ≤
          Real.sin ((z : ℝ) * Real.pi / halfTurnP) := by
        have h1 := cos_le_cosUp (halfTurnP / 2 + z)
        rw [← neg_sin_angle_from_cos z] at h1
        push_cast; rw [neg_div]; linarith
      have hdenLoR : (0 : ℝ) < ((cosUp (halfTurnP / 2 - h) : ℤ) : ℝ) := by exact_mod_cast hdenLo_pos_Z
      have hstep1 : ((fdiv (-(scaleS * cosUp (halfTurnP / 2 + z))) (cosUp (halfTurnP / 2 - h)) : ℤ) : ℝ) / scaleS ≤
          (((-(cosUp (halfTurnP / 2 + z)) : ℤ) : ℝ) / scaleS) / (((cosUp (halfTurnP / 2 - h) : ℤ) : ℝ) / scaleS) := by
        have hf' : ((fdiv (-(scaleS * cosUp (halfTurnP / 2 + z))) (cosUp (halfTurnP / 2 - h)) : ℤ) : ℝ) ≤
            (-(scaleS : ℝ) * (cosUp (halfTurnP / 2 + z) : ℝ)) / (cosUp (halfTurnP / 2 - h) : ℝ) := by
          simpa [Int.cast_neg, Int.cast_mul, neg_mul] using hf
        push_cast
        rw [div_div_div_cancel_right₀ hS.ne']
        calc ((fdiv (-(scaleS * cosUp (halfTurnP / 2 + z))) (cosUp (halfTurnP / 2 - h)) : ℤ) : ℝ) / scaleS
            ≤ (-(scaleS : ℝ) * (cosUp (halfTurnP / 2 + z) : ℝ) / (cosUp (halfTurnP / 2 - h) : ℝ)) / scaleS :=
              div_le_div_of_nonneg_right hf' hS.le
          _ = -(cosUp (halfTurnP / 2 + z) : ℝ) / (cosUp (halfTurnP / 2 - h) : ℝ) := by
              field_simp [hS.ne', hdenLoR.ne']
      refine hstep1.trans ?_
      by_cases hneg : ((-(cosUp (halfTurnP / 2 + z)) : ℤ) : ℝ) / scaleS ≤ 0
      · exact (div_nonpos_of_nonpos_of_nonneg hneg (div_nonneg hdenLoR.le hS.le)).trans
          (div_nonneg hsinz_nn hsinH_pos.le)
      · push Not at hneg
        exact div_le_div₀ hsinz_nn hnum_le hsinH_pos hdenLo_ge
    · have hc := real_le_cdiv (scaleS * cosUp (halfTurnP / 2 - z)) (-(cosUp (halfTurnP / 2 + h))) hdenHi
      have hnum_ge : Real.sin ((z : ℝ) * Real.pi / halfTurnP) ≤
          ((cosUp (halfTurnP / 2 - z) : ℤ) : ℝ) / scaleS := by
        rw [sin_angle_from_cos z]; exact cos_le_cosUp (halfTurnP / 2 - z)
      have hdenHiR : (0 : ℝ) < ((-(cosUp (halfTurnP / 2 + h)) : ℤ) : ℝ) := by exact_mod_cast hdenHi
      have hdenHiR_S : (0 : ℝ) < ((-(cosUp (halfTurnP / 2 + h)) : ℤ) : ℝ) / scaleS :=
        div_pos hdenHiR hS
      have hstep1 : cz ≤ (((cosUp (halfTurnP / 2 - z) : ℤ) : ℝ) / scaleS) /
          (((-(cosUp (halfTurnP / 2 + h)) : ℤ) : ℝ) / scaleS) :=
        div_le_div₀ (le_trans hsinz_nn hnum_ge) hnum_ge hdenHiR_S hdenHi_le
      refine hstep1.trans ?_
      rw [div_div_div_cancel_right₀ hS.ne']
      push_cast at hc ⊢
      calc ((cosUp (halfTurnP / 2 - z) : ℤ) : ℝ) / (-(cosUp (halfTurnP / 2 + h) : ℝ))
          = ((scaleS : ℝ) * (cosUp (halfTurnP / 2 - z) : ℝ) / (-(cosUp (halfTurnP / 2 + h) : ℝ))) / scaleS := by
            field_simp [hS.ne', hdenHiR.ne']
        _ ≤ ((cdiv (scaleS * cosUp (halfTurnP / 2 - z)) (-(cosUp (halfTurnP / 2 + h))) : ℤ) : ℝ) / scaleS :=
            div_le_div_of_nonneg_right hc hS.le
  obtain ⟨hc1_0, haLo, haHi⟩ := hterm (h - j) (by omega) (by omega)
  obtain ⟨hc2_0, hbLo, hbHi⟩ := hterm j hj0 (by omega)
  refine ⟨by simp [w, mkWeights, seqInt_eq], hc1_0, hc2_0, ?_, ?_⟩
  · simp only [w, mkWeights, seqInt_eq]
    exact ⟨haLo, haHi⟩
  · simp only [w, mkWeights, seqInt_eq]
    exact ⟨hbLo, hbHi⟩

lemma getWrap_eq (xs : List Int) (hm : 0 < xs.length) (i : ℤ) :
    getWrap xs i = xs.getD (Int.emod i (Int.ofNat xs.length)).toNat 0 := by
  unfold getWrap
  have hne : (xs.length == 0) = false := by
    simp [Nat.ne_of_gt hm]
  simp [hne]

lemma rotateList_length (xs : List Int) (shift : ℕ) :
    (rotateList xs shift).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    simp only [rotateList, List.length_append, List.length_drop, List.length_take]
    omega

lemma rotateList_getD (xs : List Int) (hm : 0 < xs.length) (shift k : ℕ) (hk : k < xs.length) :
    (rotateList xs shift).getD k 0 = xs.getD ((k + shift) % xs.length) 0 := by
  cases xs with
  | nil => simp at hm
  | cons x rest =>
    set l := x :: rest
    set m := l.length
    set s := shift % m
    have hs : s < m := Nat.mod_lt shift hm
    have hrot : rotateList l shift = l.drop s ++ l.take s := rfl
    rw [hrot]
    have hldrop : (l.drop s).length = m - s := List.length_drop
    have hltake : (l.take s).length = s := by rw [List.length_take, Nat.min_eq_left hs.le]
    by_cases hlt : k < m - s
    · have h1 : (l.drop s ++ l.take s).getD k 0 = (l.drop s).getD k 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : k < (l.drop s).length)]
      rw [h1]
      have h2 : (l.drop s).getD k 0 = l.getD (s + k) 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [h2]
      have hmod : (k + shift) % m = s + k := by
        rw [Nat.add_mod, show shift % m = s from rfl, Nat.mod_eq_of_lt hk]
        rw [Nat.mod_eq_of_lt (by omega : k + s < m)]
        omega
      rw [hmod]
    · have hge : m - s ≤ k := not_lt.mp hlt
      have h1 : (l.drop s ++ l.take s).getD k 0 = (l.take s).getD (k - (m - s)) 0 := by
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : (l.drop s).length ≤ k), hldrop]
      rw [h1]
      have h2 : (l.take s).getD (k - (m - s)) 0 = l.getD (k - (m - s)) 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : k - (m - s) < s)]
      rw [h2]
      have hmod : (k + shift) % m = k - (m - s) := by
        rw [Nat.add_mod, show shift % m = s from rfl, Nat.mod_eq_of_lt hk]
        have hks : k + s = (k - (m - s)) + m := by omega
        rw [hks, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]

lemma singleBound_ge_real (row : List Int)
    (h : ℤ) (hh0 : 0 < h) (hhP : h < halfTurnP / 2)
    (hdenHi : 0 < -(cosUp (halfTurnP / 2 + h)))
    (angle k : ℤ) :
    let w := mkWeights angle h
    let j := Int.emod angle h
    let c1 := Real.sin (((h - j : ℤ) : ℝ) * Real.pi / halfTurnP) /
              Real.sin ((h : ℝ) * Real.pi / halfTurnP)
    let c2 := Real.sin ((j : ℝ) * Real.pi / halfTurnP) /
              Real.sin ((h : ℝ) * Real.pi / halfTurnP)
    c1 * ((getWrap row (w.idx + k) : ℝ) / scaleS) +
    c2 * ((getWrap row (w.idx + k + 1) : ℝ) / scaleS) ≤
      ((singleBound row w k : ℤ) : ℝ) / scaleS := by
  intro w j c1 c2
  obtain ⟨_, _, _, ⟨haLo, haHi⟩, ⟨hbLo, hbHi⟩⟩ := mkWeights_bounds angle h hh0 hhP hdenHi
  simp only [singleBound, seqInt_eq]
  set x := getWrap row (w.idx + k)
  set y := getWrap row (w.idx + k + 1)
  set cx := if x ≥ 0 then w.aHi else w.aLo
  set cy := if y ≥ 0 then w.bHi else w.bLo
  have hx : c1 * ((x : ℝ) / scaleS) ≤ ((cx : ℝ) / scaleS) * ((x : ℝ) / scaleS) := by
    dsimp [cx]
    split_ifs with hx0
    · exact mul_le_mul_of_nonneg_right haHi (div_nonneg (by exact_mod_cast hx0) scaleS_pos.le)
    · have hxn : (x : ℝ) / scaleS ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_lt (not_le.mp hx0))) scaleS_pos.le
      exact mul_le_mul_of_nonpos_right haLo hxn
  have hy : c2 * ((y : ℝ) / scaleS) ≤ ((cy : ℝ) / scaleS) * ((y : ℝ) / scaleS) := by
    dsimp [cy]
    split_ifs with hy0
    · exact mul_le_mul_of_nonneg_right hbHi (div_nonneg (by exact_mod_cast hy0) scaleS_pos.le)
    · have hyn : (y : ℝ) / scaleS ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_lt (not_le.mp hy0))) scaleS_pos.le
      exact mul_le_mul_of_nonpos_right hbLo hyn
  have hc := real_le_cdiv (cx * x + cy * y) scaleS (by decide)
  have hS := scaleS_pos
  calc c1 * ((x : ℝ) / scaleS) + c2 * ((y : ℝ) / scaleS)
      ≤ ((cx : ℝ) / scaleS) * ((x : ℝ) / scaleS) + ((cy : ℝ) / scaleS) * ((y : ℝ) / scaleS) :=
        add_le_add hx hy
    _ = (((cx * x + cy * y : ℤ) : ℝ) / scaleS) / scaleS := by push_cast; ring
    _ ≤ ((cdiv (cx * x + cy * y) scaleS : ℤ) : ℝ) / scaleS :=
        div_le_div_of_nonneg_right hc hS.le

/-- Soundness of `singleBound` for a point `w` satisfying grid projections `≤ row / S`. -/
lemma projDir_le_singleBound {m : ℕ} (hm0 : 0 < m)
    (hdiv : Int.emod (2 * halfTurnP) (Int.ofNat m) = 0)
    (h : ℤ) (hh : h = fdiv (2 * halfTurnP) (Int.ofNat m))
    (hh0 : 0 < h) (hhP : h < halfTurnP / 2)
    (hdenHi : 0 < -(cosUp (halfTurnP / 2 + h)))
    (row : List Int) (hrow : row.length = m)
    (z : ℂ) (hz : ∀ r : ℕ, r < m →
      projDir ((r : ℝ) * (h : ℝ) * Real.pi / halfTurnP) z ≤ (row.getD r 0 : ℝ) / scaleS)
    (angle k : ℤ) :
    projDir (((angle + k * h : ℤ) : ℝ) * Real.pi / halfTurnP) z ≤
      ((singleBound row (mkWeights angle h) k : ℤ) : ℝ) / scaleS := by
  set w := mkWeights angle h
  set i := fdiv angle h
  set j := Int.emod angle h
  have hij : angle = i * h + j := by
    have h1 := Int.ediv_mul_add_emod angle h
    change angle = angle / h * h + angle % h; linarith
  have hmh : (m : ℤ) * h = 2 * halfTurnP := by
    have h1 : (2 * halfTurnP) / (m : ℤ) * (m : ℤ) + (2 * halfTurnP) % (m : ℤ) = 2 * halfTurnP :=
      Int.ediv_mul_add_emod (2 * halfTurnP) (m : ℤ)
    have hdiv' : (2 * halfTurnP) % (m : ℤ) = 0 := hdiv
    have hh' : h = (2 * halfTurnP) / (m : ℤ) := hh
    rw [hdiv', add_zero] at h1
    rw [hh']; linarith
  have hgrid : ∀ t : ℤ,
      projDir ((t : ℝ) * (h : ℝ) * Real.pi / halfTurnP) z ≤
        ((getWrap row t : ℤ) : ℝ) / scaleS := by
    intro t
    rw [getWrap_eq row (by omega)]
    set idx := (t % (m : ℤ)).toNat
    have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm0
    have hmod_nn : 0 ≤ t % (m : ℤ) := Int.emod_nonneg t hmZ.ne'
    have hmod_lt : t % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos t hmZ
    have hidx_lt : idx < m := by omega
    have hidx_eq : (idx : ℤ) = t % (m : ℤ) := Int.toNat_of_nonneg hmod_nn
    set q := t / (m : ℤ)
    have ht_eq : t = (idx : ℤ) + q * (m : ℤ) := by
      have h1 := Int.ediv_mul_add_emod t (m : ℤ)
      rw [← hidx_eq] at h1; dsimp [q]; linarith
    have hang : (t : ℝ) * (h : ℝ) * Real.pi / halfTurnP =
        (idx : ℝ) * (h : ℝ) * Real.pi / halfTurnP + (q : ℝ) * (2 * Real.pi) := by
      have hmhR : (m : ℝ) * (h : ℝ) = 2 * (halfTurnP : ℝ) := by exact_mod_cast hmh
      rw [ht_eq]; push_cast
      have hP : (halfTurnP : ℝ) ≠ 0 := halfTurnP_pos.ne'
      calc ((idx : ℝ) + (q : ℝ) * (m : ℝ)) * (h : ℝ) * Real.pi / halfTurnP
          = (idx : ℝ) * (h : ℝ) * Real.pi / halfTurnP +
            (q : ℝ) * (((m : ℝ) * (h : ℝ)) * Real.pi / halfTurnP) := by ring
        _ = (idx : ℝ) * (h : ℝ) * Real.pi / halfTurnP +
            (q : ℝ) * ((2 * (halfTurnP : ℝ)) * Real.pi / halfTurnP) := by rw [hmhR]
        _ = (idx : ℝ) * (h : ℝ) * Real.pi / halfTurnP + (q : ℝ) * (2 * Real.pi) := by
            field_simp [hP]
    rw [hang, projDir_add_int_mul_two_pi]
    have hidx_rw : (Int.emod t (Int.ofNat row.length)).toNat = idx := by rw [hrow]; rfl
    rw [hidx_rw]
    exact hz idx hidx_lt
  have hsinH_ne : Real.sin ((h : ℝ) * Real.pi / halfTurnP) ≠ 0 := by
    apply ne_of_gt
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
      exact div_pos (mul_pos this Real.pi_pos) halfTurnP_pos
    · have : (h : ℝ) < (halfTurnP : ℝ) / 2 := by
        have : (h : ℝ) < ((halfTurnP / 2 : ℤ) : ℝ) := by exact_mod_cast hhP
        norm_num [halfTurnP] at this ⊢; linarith
      rw [div_lt_iff₀ halfTurnP_pos]; nlinarith [Real.pi_pos, halfTurnP_pos]
  have hang_split : (((angle + k * h : ℤ) : ℝ) * Real.pi / halfTurnP) =
      (((i + k : ℤ) : ℝ) * (h : ℝ) * Real.pi / halfTurnP) +
      ((j : ℝ) * Real.pi / halfTurnP) := by
    rw [hij]; push_cast; ring
  have hnext : (((i + k : ℤ) : ℝ) * (h : ℝ) * Real.pi / halfTurnP) +
      ((h : ℝ) * Real.pi / halfTurnP) =
      (((i + k + 1 : ℤ) : ℝ) * (h : ℝ) * Real.pi / halfTurnP) := by
    push_cast; ring
  have hsub : (h : ℝ) * Real.pi / halfTurnP - (j : ℝ) * Real.pi / halfTurnP =
      (((h - j : ℤ) : ℝ) * Real.pi / halfTurnP) := by
    push_cast; ring
  obtain ⟨hwidx, hc1_0, hc2_0, _, _⟩ := mkWeights_bounds angle h hh0 hhP hdenHi
  rw [hang_split, projDir_interp _ ((h : ℝ) * Real.pi / halfTurnP) _ hsinH_ne, hnext, hsub]
  have hsb := singleBound_ge_real row h hh0 hhP hdenHi angle k
  dsimp only at hsb
  rw [hwidx] at hsb
  calc (Real.sin (((h - j : ℤ) : ℝ) * Real.pi / halfTurnP) /
          Real.sin ((h : ℝ) * Real.pi / halfTurnP)) *
          projDir (((i + k : ℤ) : ℝ) * (h : ℝ) * Real.pi / halfTurnP) z +
       (Real.sin ((j : ℝ) * Real.pi / halfTurnP) /
          Real.sin ((h : ℝ) * Real.pi / halfTurnP)) *
          projDir (((i + k + 1 : ℤ) : ℝ) * (h : ℝ) * Real.pi / halfTurnP) z
      ≤ (Real.sin (((h - j : ℤ) : ℝ) * Real.pi / halfTurnP) /
          Real.sin ((h : ℝ) * Real.pi / halfTurnP)) *
          (((getWrap row (i + k) : ℤ) : ℝ) / scaleS) +
        (Real.sin ((j : ℝ) * Real.pi / halfTurnP) /
          Real.sin ((h : ℝ) * Real.pi / halfTurnP)) *
          (((getWrap row (i + k + 1) : ℤ) : ℝ) / scaleS) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hgrid (i + k)) hc1_0)
          (mul_le_mul_of_nonneg_left (hgrid (i + k + 1)) hc2_0)
    _ ≤ ((singleBound row (mkWeights angle h) k : ℤ) : ℝ) / scaleS := hsb

private lemma arcBoundInside_ge (row : List Int) (k lo : ℤ) (len : ℕ) (init : ℤ) :
    init ≤ arcBoundInside row k lo len init ∧
    ∀ r : ℕ, r < len → getWrap row (k + lo + Int.ofNat r) ≤ arcBoundInside row k lo len init := by
  induction len generalizing init with
  | zero => exact ⟨le_refl init, fun _ hr => by omega⟩
  | succ cnt ih =>
    simp only [arcBoundInside, seqInt_eq, maxInt_eq]
    obtain ⟨h1, h2⟩ := ih (max init (getWrap row (k + lo + Int.ofNat cnt)))
    refine ⟨le_trans (le_max_left _ _) h1, fun r hr => ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
    · exact h2 r hlt
    · exact le_trans (le_max_right _ _) h1

private lemma listMaxAux_ge (acc : ℤ) (xs : List Int) :
    acc ≤ listMaxAux acc xs ∧ ∀ x ∈ xs, x ≤ listMaxAux acc xs := by
  induction xs generalizing acc with
  | nil => exact ⟨le_refl acc, by simp⟩
  | cons y rest ih =>
    simp only [listMaxAux, seqInt_eq, maxInt_eq]
    obtain ⟨h1, h2⟩ := ih (max acc y)
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hmem

lemma listMax_ge (xs : List Int) (k : ℕ) (hk : k < xs.length) :
    xs.getD k 0 ≤ listMax xs := by
  cases xs with
  | nil => simp at hk
  | cons x rest =>
    have hmem : (x :: rest).getD k 0 ∈ x :: rest := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact List.getElem_mem hk
    rcases List.mem_cons.mp hmem with h1 | h2
    · rw [h1]; exact (listMaxAux_ge x rest).1
    · exact (listMaxAux_ge x rest).2 _ h2

private lemma zipWith_maxInt_length (xs ys : List Int) :
    (List.zipWith maxInt xs ys).length = min xs.length ys.length :=
  List.length_zipWith

private lemma zipWith_maxInt_getD (xs ys : List Int) (k : ℕ)
    (hkx : k < xs.length) (hky : k < ys.length) :
    (List.zipWith maxInt xs ys).getD k 0 = max (xs.getD k 0) (ys.getD k 0) := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_zipWith, List.getElem?_eq_getElem hkx, List.getElem?_eq_getElem hky]
  simp [maxInt_eq]

private lemma windowMaxLoop_spec (len fuel span : ℕ) (base cur : List Int)
    (hm : cur.length = base.length) (hm0 : 0 < base.length)
    (hspan : 0 < span) (hspan_le : span ≤ len) (hfuel : len < span + fuel + 1)
    (hinv : ∀ k < base.length, ∀ r < span, base.getD ((k + r) % base.length) 0 ≤ cur.getD k 0) :
    (windowMaxLoop len fuel span cur).length = base.length ∧
    ∀ k < base.length, ∀ r < len,
      base.getD ((k + r) % base.length) 0 ≤ (windowMaxLoop len fuel span cur).getD k 0 := by
  induction fuel generalizing span cur with
  | zero =>
    have hlen : span = len := by omega
    subst hlen
    exact ⟨hm, hinv⟩
  | succ fuel' ih =>
    unfold windowMaxLoop
    split_ifs with h1 h2
    · rw [seqListInt_eq]
      set cur' := List.zipWith maxInt cur (rotateList cur span)
      have hlen' : cur'.length = base.length := by
        simp [cur', rotateList_length, hm]
      refine ih (2 * span) cur' hlen' (by omega) h1 (by omega) ?_
      intro k hk r hr
      have hk_cur : k < cur.length := by omega
      have hrot_len : (rotateList cur span).length = base.length := by
        rw [rotateList_length, hm]
      rw [zipWith_maxInt_getD cur (rotateList cur span) k hk_cur (by omega)]
      by_cases hrs : r < span
      · exact le_trans (hinv k hk r hrs) (le_max_left _ _)
      · have hr' : r - span < span := by omega
        rw [rotateList_getD cur (by omega) span k hk_cur, hm]
        have hidx : ((k + span) % base.length + (r - span)) % base.length =
            (k + r) % base.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        have hstep := hinv ((k + span) % base.length) (Nat.mod_lt _ hm0) (r - span) hr'
        rw [hidx] at hstep
        exact le_trans hstep (le_max_right _ _)
    · have hlen : span = len := by simpa using h2
      subst hlen
      exact ⟨hm, hinv⟩
    · set cur' := List.zipWith maxInt cur (rotateList cur (len - span))
      have hlen' : cur'.length = base.length := by
        simp [cur', rotateList_length, hm]
      refine ⟨hlen', fun k hk r hr => ?_⟩
      have hk_cur : k < cur.length := by omega
      have hrot_len : (rotateList cur (len - span)).length = base.length := by
        rw [rotateList_length, hm]
      rw [zipWith_maxInt_getD cur (rotateList cur (len - span)) k hk_cur (by omega)]
      by_cases hrs : r < span
      · exact le_trans (hinv k hk r hrs) (le_max_left _ _)
      · have hr' : r - (len - span) < span := by omega
        have hr_ge : len - span ≤ r := by omega
        rw [rotateList_getD cur (by omega) (len - span) k hk_cur, hm]
        have hidx : ((k + (len - span)) % base.length + (r - (len - span))) % base.length =
            (k + r) % base.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        have hstep := hinv ((k + (len - span)) % base.length) (Nat.mod_lt _ hm0)
          (r - (len - span)) hr'
        rw [hidx] at hstep
        exact le_trans hstep (le_max_right _ _)

lemma windowMax_spec (row : List Int) (lo : ℤ) (len : ℕ) (hm0 : 0 < row.length) (hlen0 : 0 < len) :
    (windowMax row lo len).length = row.length ∧
    ∀ k < row.length, ∀ r < len,
      getWrap row (Int.ofNat k + lo + Int.ofNat r) ≤ (windowMax row lo len).getD k 0 := by
  unfold windowMax
  dsimp only
  have h1 : (len == 0 || row.length == 0) = false := by
    simp [Nat.ne_of_gt hlen0, Nat.ne_of_gt hm0]
  rw [h1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with hge
  · refine ⟨by simp, fun k hk r _ => ?_⟩
    rw [getWrap_eq row hm0]
    have hrep : (List.replicate row.length (listMax row)).getD k 0 = listMax row := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hrep]
    have hrlZ : (0 : ℤ) < (row.length : ℤ) := by exact_mod_cast hm0
    have hidx : (Int.emod (Int.ofNat k + lo + Int.ofNat r) (Int.ofNat row.length)).toNat < row.length := by
      change (((k : ℤ) + lo + (r : ℤ)) % (row.length : ℤ)).toNat < row.length
      have hnn := Int.emod_nonneg ((k : ℤ) + lo + (r : ℤ)) hrlZ.ne'
      have hlt := Int.emod_lt_of_pos ((k : ℤ) + lo + (r : ℤ)) hrlZ
      omega
    exact listMax_ge row _ hidx
  · rw [seqListInt_eq]
    set s := (Int.emod lo (Int.ofNat row.length)).toNat
    set base := rotateList row s
    have hbase_len : base.length = row.length := rotateList_length row s
    have hspec := windowMaxLoop_spec len len 1 base base rfl (by omega)
      (by omega) hlen0 (by omega) (fun k hk r hr => by
        have hr0 : r = 0 := by omega
        subst hr0; simp [Nat.mod_eq_of_lt hk])
    refine ⟨hspec.1.trans hbase_len, fun k hk r hr => ?_⟩
    have hstep := hspec.2 k (by omega) r hr
    rw [hbase_len] at hstep
    rw [rotateList_getD row hm0 s ((k + r) % row.length) (Nat.mod_lt _ hm0)] at hstep
    rw [getWrap_eq row hm0]
    have hrlZ : (0 : ℤ) < (row.length : ℤ) := by exact_mod_cast hm0
    have hidx_eq : (Int.emod (Int.ofNat k + lo + Int.ofNat r) (Int.ofNat row.length)).toNat =
        ((k + r) % row.length + s) % row.length := by
      change (((k : ℤ) + lo + (r : ℤ)) % (row.length : ℤ)).toNat = _
      have hs_eq : (s : ℤ) = lo % (row.length : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg lo hrlZ.ne')
      have hmod_nn : 0 ≤ ((k : ℤ) + lo + (r : ℤ)) % (row.length : ℤ) := Int.emod_nonneg _ hrlZ.ne'
      have hcast : (((((k : ℤ) + lo + (r : ℤ)) % (row.length : ℤ))).toNat : ℤ) =
          ((((k + r) % row.length + s) % row.length : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hmod_nn, Int.natCast_emod, Int.natCast_add,
          Int.natCast_emod, Int.natCast_add, hs_eq]
        rw [← Int.add_emod ((k : ℤ) + (r : ℤ)) lo]
        congr 1; ring
      exact_mod_cast hcast
    rw [hidx_eq]
    exact hstep

/-- Core arc-sweep inequality (Lemma 5.1): if `projDir φ w ≤ V` at both endpoints of a subarc
    of length `≤ H_0` and `scale / S ≥ sec(H_0 / 2)`, then `projDir φ w ≤ (if V > 0 then (scale/S)*V else V)`
    everywhere on the subarc. -/
lemma projDir_subarc_bound {φ₁ φ₂ φ H₀ V : ℝ} {scale : ℤ} {w : ℂ}
    (hH0 : 0 < H₀) (hHpi : H₀ < Real.pi)
    (h1 : φ₁ ≤ φ) (h2 : φ ≤ φ₂) (hlen : φ₂ - φ₁ ≤ H₀)
    (hp1 : projDir φ₁ w ≤ V) (hp2 : projDir φ₂ w ≤ V)
    (hscale : 1 / Real.cos (H₀ / 2) ≤ (scale : ℝ) / scaleS) :
    projDir φ w ≤ if 0 < V then ((scale : ℝ) / scaleS) * V else V := by
  by_cases heq : φ₁ = φ₂
  · have hφ : φ = φ₁ := by linarith
    rw [hφ]
    split_ifs with hV
    · have hge1 : (1 : ℝ) ≤ (scale : ℝ) / scaleS := by
        have hcos_pos : 0 < Real.cos (H₀ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have h1' : 1 ≤ 1 / Real.cos (H₀ / 2) := (one_le_div hcos_pos).mpr (Real.cos_le_one _)
        linarith
      nlinarith
    · exact hp1
  · have hlt : φ₁ < φ₂ := lt_of_le_of_ne (le_trans h1 h2) heq
    set v := φ₂ - φ₁
    set u := φ - φ₁
    have hv0 : 0 < v := sub_pos.mpr hlt
    have hvpi : v < Real.pi := lt_of_le_of_lt hlen hHpi
    have hsinv : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 hvpi
    have hφeq : φ = φ₁ + u := by dsimp [u]; ring
    have hφ2eq : φ₁ + v = φ₂ := by dsimp [v]; ring
    rw [hφeq, projDir_interp φ₁ v u hsinv.ne', hφ2eq]
    have hc1_0 : 0 ≤ Real.sin (v - u) / Real.sin v :=
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [u, v]; linarith) (by dsimp [u, v]; linarith))
        hsinv.le
    have hc2_0 : 0 ≤ Real.sin u / Real.sin v :=
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [u]; linarith) (by dsimp [u, v]; linarith))
        hsinv.le
    obtain ⟨hsum1, hsum2⟩ := interp_weights_sum_bounds (H := v) (u := u) hv0 hvpi (by dsimp [u]; linarith) (by dsimp [u, v]; linarith)
    have hcos_mono : 1 / Real.cos (v / 2) ≤ 1 / Real.cos (H₀ / 2) := by
      have hcosH : 0 < Real.cos (H₀ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      apply one_div_le_one_div_of_le hcosH
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hlin : (Real.sin (v - u) / Real.sin v) * projDir φ₁ w +
        (Real.sin u / Real.sin v) * projDir φ₂ w ≤
        (Real.sin (v - u) / Real.sin v + Real.sin u / Real.sin v) * V := by
      have := add_le_add (mul_le_mul_of_nonneg_left hp1 hc1_0) (mul_le_mul_of_nonneg_left hp2 hc2_0)
      linarith
    refine hlin.trans ?_
    split_ifs with hV
    · have hsum_le : Real.sin (v - u) / Real.sin v + Real.sin u / Real.sin v ≤ (scale : ℝ) / scaleS :=
        le_trans (le_trans hsum2 hcos_mono) hscale
      exact mul_le_mul_of_nonneg_right hsum_le hV.le
    · push Not at hV
      have hmul : (Real.sin (v - u) / Real.sin v + Real.sin u / Real.sin v) * V ≤ 1 * V :=
        mul_le_mul_of_nonpos_right hsum1 hV
      linarith

/-- Soundness of `arcBound` on any angle `φ ∈ [(l + k*h)π/P, (r + k*h)π/P]` (Lemma 5.1). -/
lemma projDir_le_arcBound {m : ℕ} (hm0 : 0 < m)
    (hdiv : Int.emod (2 * halfTurnP) (Int.ofNat m) = 0)
    (h : ℤ) (hh : h = fdiv (2 * halfTurnP) (Int.ofNat m))
    (hh0 : 0 < h) (hhP : h < halfTurnP / 2) (hheven : Int.emod h 2 = 0)
    (hdenSec : 0 < -(cosUp (halfTurnP - h / 2)))
    (hdenHi : 0 < -(cosUp (halfTurnP / 2 + h)))
    (row : List Int) (hrow : row.length = m)
    (l r k : ℤ) (hlr : l ≤ r)
    (z : ℂ) (hz : ∀ idx : ℕ, idx < m →
      projDir ((idx : ℝ) * (h : ℝ) * Real.pi / halfTurnP) z ≤ (row.getD idx 0 : ℝ) / scaleS)
    (φ : ℝ)
    (hφ1 : (((l + k * h : ℤ) : ℝ) * Real.pi / halfTurnP) ≤ φ)
    (hφ2 : φ ≤ (((r + k * h : ℤ) : ℝ) * Real.pi / halfTurnP)) :
    projDir φ z ≤ ((arcBound (mkArc m l r) row k : ℤ) : ℝ) / scaleS := by
  have hmh : (m : ℤ) * h = 2 * halfTurnP := by
    have h1 : (2 * halfTurnP) / (m : ℤ) * (m : ℤ) + (2 * halfTurnP) % (m : ℤ) = 2 * halfTurnP :=
      Int.ediv_mul_add_emod (2 * halfTurnP) (m : ℤ)
    have hdiv' : (2 * halfTurnP) % (m : ℤ) = 0 := hdiv
    have hh' : h = (2 * halfTurnP) / (m : ℤ) := hh
    rw [hdiv', add_zero] at h1
    rw [hh']; linarith
  have hgrid : ∀ t : ℤ,
      projDir ((t : ℝ) * (h : ℝ) * Real.pi / halfTurnP) z ≤
        ((getWrap row t : ℤ) : ℝ) / scaleS := by
    intro t
    rw [getWrap_eq row (by omega)]
    set idx := (t % (m : ℤ)).toNat
    have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm0
    have hmod_nn : 0 ≤ t % (m : ℤ) := Int.emod_nonneg t hmZ.ne'
    have hmod_lt : t % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos t hmZ
    have hidx_lt : idx < m := by omega
    have hidx_eq : (idx : ℤ) = t % (m : ℤ) := Int.toNat_of_nonneg hmod_nn
    set q := t / (m : ℤ)
    have ht_eq : t = (idx : ℤ) + q * (m : ℤ) := by
      have h1 := Int.ediv_mul_add_emod t (m : ℤ)
      rw [← hidx_eq] at h1; dsimp [q]; linarith
    have hang : (t : ℝ) * (h : ℝ) * Real.pi / halfTurnP =
        (idx : ℝ) * (h : ℝ) * Real.pi / halfTurnP + (q : ℝ) * (2 * Real.pi) := by
      have hmhR : (m : ℝ) * (h : ℝ) = 2 * (halfTurnP : ℝ) := by exact_mod_cast hmh
      rw [ht_eq]; push_cast
      have hP : (halfTurnP : ℝ) ≠ 0 := halfTurnP_pos.ne'
      calc ((idx : ℝ) + (q : ℝ) * (m : ℝ)) * (h : ℝ) * Real.pi / halfTurnP
          = (idx : ℝ) * (h : ℝ) * Real.pi / halfTurnP +
            (q : ℝ) * (((m : ℝ) * (h : ℝ)) * Real.pi / halfTurnP) := by ring
        _ = (idx : ℝ) * (h : ℝ) * Real.pi / halfTurnP +
            (q : ℝ) * ((2 * (halfTurnP : ℝ)) * Real.pi / halfTurnP) := by rw [hmhR]
        _ = (idx : ℝ) * (h : ℝ) * Real.pi / halfTurnP + (q : ℝ) * (2 * Real.pi) := by
            field_simp [hP]
    rw [hang, projDir_add_int_mul_two_pi]
    have hidx_rw : (Int.emod t (Int.ofNat row.length)).toNat = idx := by rw [hrow]; rfl
    rw [hidx_rw]
    exact hz idx hidx_lt
  simp only [arcBound, mkArc, seqInt_eq, ← hh]
  by_cases hlt : l < r
  · simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set lo := cdiv l h
    set hi := fdiv r h
    set len := if hi < lo then 0 else (hi - lo + 1).toNat
    set scale := cdiv (scaleS * scaleS) (-(cosUp (halfTurnP - h / 2)))
    set v0 := singleBound row (mkWeights l h) k
    set v1 := maxInt v0 (singleBound row (mkWeights r h) k)
    set v2 := arcBoundInside row k lo len v1
    have hstep_v0 : v0 ≤ v2 := le_trans (by dsimp [v1]; rw [maxInt_eq]; exact le_max_left _ _)
      (arcBoundInside_ge row k lo len v1).1
    have hstep_v1 : singleBound row (mkWeights r h) k ≤ v2 :=
      le_trans (by dsimp [v1]; rw [maxInt_eq]; exact le_max_right _ _)
        (arcBoundInside_ge row k lo len v1).1
    have hstep_in : ∀ t : ℤ, lo ≤ t → t ≤ hi → getWrap row (k + t) ≤ v2 := by
      intro t ht1 ht2
      have hnhi : ¬ hi < lo := not_lt.mpr (le_trans ht1 ht2)
      have hlen_eq : len = (hi - lo + 1).toNat := by dsimp [len]; simp [hnhi]
      set u := (t - lo).toNat
      have hu_lt : u < len := by omega
      have hge := (arcBoundInside_ge row k lo len v1).2 u hu_lt
      have heq : k + lo + Int.ofNat u = k + t := by
        change k + lo + (u : ℤ) = k + t; omega
      rwa [heq] at hge
    have hH0_pos : 0 < (h : ℝ) * Real.pi / halfTurnP := by
      have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
      exact div_pos (mul_pos this Real.pi_pos) halfTurnP_pos
    have hH0_pi : (h : ℝ) * Real.pi / halfTurnP < Real.pi := by
      have : (h : ℝ) < (halfTurnP : ℝ) / 2 := by
        have : (h : ℝ) < ((halfTurnP / 2 : ℤ) : ℝ) := by exact_mod_cast hhP
        norm_num [halfTurnP] at this ⊢; linarith
      rw [div_lt_iff₀ halfTurnP_pos]; nlinarith [Real.pi_pos, halfTurnP_pos]
    have hscale_ge : 1 / Real.cos (((h : ℝ) * Real.pi / halfTurnP) / 2) ≤ (scale : ℝ) / scaleS := by
      have hhalf : ((h : ℝ) * Real.pi / halfTurnP) / 2 =
          (((h / 2 : ℤ) : ℝ) * Real.pi / halfTurnP) := by
        have h2 : 2 * (h / 2) = h := by
          have h1 := Int.ediv_mul_add_emod h 2
          have hev : h % 2 = 0 := hheven
          rw [hev, add_zero] at h1
          omega
        have h2R : (2 : ℝ) * ((h / 2 : ℤ) : ℝ) = (h : ℝ) := by exact_mod_cast h2
        rw [← h2R]; ring
      rw [hhalf]
      have hcos_ge := cos_le_neg_cosUp (h / 2)
      have hden_pos : (0 : ℝ) < ((-(cosUp (halfTurnP - h / 2)) : ℤ) : ℝ) / scaleS :=
        div_pos (by exact_mod_cast hdenSec) scaleS_pos
      have hc := real_le_cdiv (scaleS * scaleS) (-(cosUp (halfTurnP - h / 2))) hdenSec
      calc 1 / Real.cos (((h / 2 : ℤ) : ℝ) * Real.pi / halfTurnP)
          ≤ 1 / (((-(cosUp (halfTurnP - h / 2)) : ℤ) : ℝ) / scaleS) :=
            one_div_le_one_div_of_le hden_pos hcos_ge
        _ = ((scaleS * scaleS : ℤ) : ℝ) / ((-(cosUp (halfTurnP - h / 2)) : ℤ) : ℝ) / scaleS := by
            push_cast; field_simp [scaleS_pos.ne']
        _ ≤ (scale : ℝ) / scaleS := div_le_div_of_nonneg_right hc scaleS_pos.le
    -- Find the grid cell containing φ / (π / P) - k*h
    set H₀ := (h : ℝ) * Real.pi / halfTurnP
    set α := φ / H₀ - (k : ℝ)
    set t : ℤ := ⌊α⌋
    set φ₁ := max (((l + k * h : ℤ) : ℝ) * Real.pi / halfTurnP)
                  (((t + k : ℤ) : ℝ) * H₀)
    set φ₂ := min (((r + k * h : ℤ) : ℝ) * Real.pi / halfTurnP)
                  (((t + 1 + k : ℤ) : ℝ) * H₀)
    have hφ₁_le : φ₁ ≤ φ := by
      apply max_le hφ1
      have hfl : (t : ℝ) ≤ α := Int.floor_le α
      dsimp [α, H₀] at hfl ⊢
      push_cast
      have h1 := (le_sub_iff_add_le.mp hfl)
      have h2 := (le_div_iff₀ hH0_pos).mp h1
      linarith
    have hφ_le₂ : φ ≤ φ₂ := by
      apply le_min hφ2
      have hfl : α < (t : ℝ) + 1 := Int.lt_floor_add_one α
      dsimp [α] at hfl
      push_cast
      have h1 : φ / H₀ < (t : ℝ) + 1 + (k : ℝ) := by linarith
      have h2 := (div_lt_iff₀ hH0_pos).mp h1
      linarith
    have hsub_len : φ₂ - φ₁ ≤ H₀ := by
      have h1 : φ₂ ≤ ((t + 1 + k : ℤ) : ℝ) * H₀ := min_le_right _ _
      have h2 : ((t + k : ℤ) : ℝ) * H₀ ≤ φ₁ := le_max_right _ _
      push_cast at h1 h2; linarith
    have hp1 : projDir φ₁ z ≤ (v2 : ℝ) / scaleS := by
      rcases max_choice (((l + k * h : ℤ) : ℝ) * Real.pi / halfTurnP) (((t + k : ℤ) : ℝ) * H₀) with hmax | hmax
      · dsimp [φ₁]; rw [hmax]
        exact (projDir_le_singleBound hm0 hdiv h hh hh0 hhP hdenHi row hrow z hz l k).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hstep_v0) scaleS_pos.le)
      · dsimp [φ₁]; rw [hmax]
        have hlt_t : (((l + k * h : ℤ) : ℝ) * Real.pi / halfTurnP) ≤ ((t + k : ℤ) : ℝ) * H₀ := by
          exact hmax ▸ le_max_left _ _
        have hlo_t : lo ≤ t := by
          have h1 : (l : ℝ) / (h : ℝ) ≤ (t : ℝ) := by
            have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
            have hpiP : 0 < Real.pi / halfTurnP := div_pos Real.pi_pos halfTurnP_pos
            dsimp [H₀] at hlt_t
            push_cast at hlt_t
            have hfac : ((t : ℝ) + (k : ℝ)) * ((h : ℝ) * Real.pi / halfTurnP) -
                ((l : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / halfTurnP =
                ((t : ℝ) * (h : ℝ) - (l : ℝ)) * (Real.pi / halfTurnP) := by ring
            have hnn : 0 ≤ ((t : ℝ) * (h : ℝ) - (l : ℝ)) * (Real.pi / halfTurnP) := by linarith
            have hth : (l : ℝ) ≤ (t : ℝ) * (h : ℝ) := by
              have := nonneg_of_mul_nonneg_left hnn hpiP; linarith
            exact (div_le_iff₀ hhh).mpr hth
          have hc := cdiv_lt_real_add_one l h hh0
          have : (lo : ℝ) < (t : ℝ) + 1 := by dsimp [lo]; linarith
          have hZ : lo < t + 1 := by exact_mod_cast this
          omega
        have ht_hi : t ≤ hi := by
          have h1 : (t : ℝ) ≤ (r : ℝ) / (h : ℝ) := by
            have h2 : ((t + k : ℤ) : ℝ) * H₀ ≤ (((r + k * h : ℤ) : ℝ) * Real.pi / halfTurnP) :=
              le_trans (hmax ▸ hφ₁_le) hφ2
            have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
            have hpiP : 0 < Real.pi / halfTurnP := div_pos Real.pi_pos halfTurnP_pos
            dsimp [H₀] at h2
            push_cast at h2
            have hfac : ((r : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / halfTurnP -
                ((t : ℝ) + (k : ℝ)) * ((h : ℝ) * Real.pi / halfTurnP) =
                ((r : ℝ) - (t : ℝ) * (h : ℝ)) * (Real.pi / halfTurnP) := by ring
            have hnn : 0 ≤ ((r : ℝ) - (t : ℝ) * (h : ℝ)) * (Real.pi / halfTurnP) := by linarith
            have hth : (t : ℝ) * (h : ℝ) ≤ (r : ℝ) := by
              have := nonneg_of_mul_nonneg_left hnn hpiP; linarith
            exact (le_div_iff₀ hhh).mpr hth
          have hf := real_lt_fdiv_add_one r h hh0
          have : (t : ℝ) < (hi : ℝ) + 1 := by dsimp [hi]; linarith
          have hZ : t < hi + 1 := by exact_mod_cast this
          omega
        have hgt := hgrid (k + t)
        have hcomm : ((t + k : ℤ) : ℝ) * H₀ = ((k + t : ℤ) : ℝ) * (h : ℝ) * Real.pi / halfTurnP := by
          dsimp [H₀]; push_cast; ring
        rw [hcomm]
        exact hgt.trans (div_le_div_of_nonneg_right (by exact_mod_cast hstep_in t hlo_t ht_hi) scaleS_pos.le)
    have hp2 : projDir φ₂ z ≤ (v2 : ℝ) / scaleS := by
      rcases min_choice (((r + k * h : ℤ) : ℝ) * Real.pi / halfTurnP) (((t + 1 + k : ℤ) : ℝ) * H₀) with hmin | hmin
      · dsimp [φ₂]; rw [hmin]
        exact (projDir_le_singleBound hm0 hdiv h hh hh0 hhP hdenHi row hrow z hz r k).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hstep_v1) scaleS_pos.le)
      · dsimp [φ₂]; rw [hmin]
        have ht1_r : ((t + 1 + k : ℤ) : ℝ) * H₀ ≤ (((r + k * h : ℤ) : ℝ) * Real.pi / halfTurnP) :=
          hmin ▸ min_le_left _ _
        have hlo_t1 : lo ≤ t + 1 := by
          have h2 : (((l + k * h : ℤ) : ℝ) * Real.pi / halfTurnP) ≤ ((t + 1 + k : ℤ) : ℝ) * H₀ :=
            le_trans hφ1 (hmin ▸ hφ_le₂)
          have h1 : (l : ℝ) / (h : ℝ) ≤ ((t + 1 : ℤ) : ℝ) := by
            have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
            have hpiP : 0 < Real.pi / halfTurnP := div_pos Real.pi_pos halfTurnP_pos
            dsimp [H₀] at h2; push_cast at h2 ⊢
            have hfac : ((t : ℝ) + 1 + (k : ℝ)) * ((h : ℝ) * Real.pi / halfTurnP) -
                ((l : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / halfTurnP =
                (((t : ℝ) + 1) * (h : ℝ) - (l : ℝ)) * (Real.pi / halfTurnP) := by ring
            have hnn : 0 ≤ (((t : ℝ) + 1) * (h : ℝ) - (l : ℝ)) * (Real.pi / halfTurnP) := by linarith
            have hth : (l : ℝ) ≤ ((t : ℝ) + 1) * (h : ℝ) := by
              have := nonneg_of_mul_nonneg_left hnn hpiP; linarith
            exact (div_le_iff₀ hhh).mpr hth
          have hc := cdiv_lt_real_add_one l h hh0
          have : (lo : ℝ) < ((t + 1 : ℤ) : ℝ) + 1 := by dsimp [lo]; linarith
          have hZ : lo < t + 1 + 1 := by exact_mod_cast this
          omega
        have ht1_hi : t + 1 ≤ hi := by
          have h1 : ((t + 1 : ℤ) : ℝ) ≤ (r : ℝ) / (h : ℝ) := by
            have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
            have hpiP : 0 < Real.pi / halfTurnP := div_pos Real.pi_pos halfTurnP_pos
            dsimp [H₀] at ht1_r; push_cast at ht1_r ⊢
            have hfac : ((r : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / halfTurnP -
                ((t : ℝ) + 1 + (k : ℝ)) * ((h : ℝ) * Real.pi / halfTurnP) =
                ((r : ℝ) - ((t : ℝ) + 1) * (h : ℝ)) * (Real.pi / halfTurnP) := by ring
            have hnn : 0 ≤ ((r : ℝ) - ((t : ℝ) + 1) * (h : ℝ)) * (Real.pi / halfTurnP) := by linarith
            have hth : ((t : ℝ) + 1) * (h : ℝ) ≤ (r : ℝ) := by
              have := nonneg_of_mul_nonneg_left hnn hpiP; linarith
            exact (le_div_iff₀ hhh).mpr hth
          have hf := real_lt_fdiv_add_one r h hh0
          have : ((t + 1 : ℤ) : ℝ) < (hi : ℝ) + 1 := by dsimp [hi]; linarith
          have hZ : t + 1 < hi + 1 := by exact_mod_cast this
          omega
        have hgt := hgrid (k + (t + 1))
        have hcomm : ((t + 1 + k : ℤ) : ℝ) * H₀ = ((k + (t + 1) : ℤ) : ℝ) * (h : ℝ) * Real.pi / halfTurnP := by
          dsimp [H₀]; push_cast; ring
        rw [hcomm]
        exact hgt.trans (div_le_div_of_nonneg_right (by exact_mod_cast hstep_in (t + 1) hlo_t1 ht1_hi) scaleS_pos.le)
    have hsub := projDir_subarc_bound hH0_pos hH0_pi hφ₁_le hφ_le₂ hsub_len hp1 hp2 hscale_ge
    refine hsub.trans ?_
    by_cases hv2 : 0 < v2
    · have hv2R : (0 : ℝ) < (v2 : ℝ) / scaleS := div_pos (by exact_mod_cast hv2) scaleS_pos
      simp only [hv2R, hv2, ↓reduceIte]
      simpa [mul_comm] using mul_le_mulUp_real v2 scale
    · have hv2R : ¬ (0 : ℝ) < (v2 : ℝ) / scaleS := by
        intro hpos
        have : (0 : ℝ) < (v2 : ℝ) := (div_pos_iff_of_pos_right scaleS_pos).mp hpos
        exact hv2 (by exact_mod_cast this)
      simp only [hv2R, hv2, ↓reduceIte]
      exact le_refl _
  · have heq : l = r := le_antisymm hlr (not_lt.mp hlt)
    subst heq
    have hφ : φ = (((l + k * h : ℤ) : ℝ) * Real.pi / halfTurnP) := le_antisymm hφ2 hφ1
    rw [hφ]
    simp only [decide_eq_false hlt, Bool.not_false, ↓reduceIte]
    exact projDir_le_singleBound hm0 hdiv h hh hh0 hhP hdenHi row hrow z hz l k

/-- Soundness of `arcSweep`: for every `k < m`, `(arcSweep arc row)[k] / S` bounds `projDir φ z`
    across the entire shifted arc `[(l + k*h)π/P, (r + k*h)π/P]` (Lemma 5.1). -/
lemma arcSweep_length (arc : ArcData) (row : List Int) :
    (arcSweep arc row).length = row.length := by
  unfold arcSweep
  by_cases hm : row.length = 0
  · simp [hm]
  · have hne : (row.length == 0) = false := by simp [hm]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_map]
    have hlen_pair : ∀ (xs ys : List Int) a b c d,
        (combinePair xs ys a b c d).length = min xs.length ys.length := fun _ _ _ _ _ _ => List.length_zipWith
    have hu0 : (rotateList row (Int.emod arc.w0.idx (row.length : ℤ)).toNat).length = row.length :=
      rotateList_length _ _
    have hu1 : (rotateList (rotateList row (Int.emod arc.w0.idx (row.length : ℤ)).toNat) 1).length = row.length := by
      rw [rotateList_length, hu0]
    have hv0 : (rotateList row (Int.emod arc.w1.idx (row.length : ℤ)).toNat).length = row.length :=
      rotateList_length _ _
    have hv1 : (rotateList (rotateList row (Int.emod arc.w1.idx (row.length : ℤ)).toNat) 1).length = row.length := by
      rw [rotateList_length, hv0]
    split_ifs with hin
    · simp [List.length_zipWith, combinePair, hu0, hu1, hv0, hv1]
    · have hlen0 : 0 < arc.insideLen := Nat.pos_of_ne_zero (by simpa using hin)
      have hwlen := (windowMax_spec row arc.insideLo arc.insideLen (Nat.pos_of_ne_zero hm) hlen0).1
      simp [List.length_zipWith, combinePair, hu0, hu1, hv0, hv1, hwlen]

lemma projDir_le_arcSweep {m : ℕ} (hm0 : 0 < m)
    (hdiv : Int.emod (2 * halfTurnP) (Int.ofNat m) = 0)
    (h : ℤ) (hh : h = fdiv (2 * halfTurnP) (Int.ofNat m))
    (hh0 : 0 < h) (hhP : h < halfTurnP / 2) (hheven : Int.emod h 2 = 0)
    (hdenSec : 0 < -(cosUp (halfTurnP - h / 2)))
    (hdenHi : 0 < -(cosUp (halfTurnP / 2 + h)))
    (row : List Int) (hrow : row.length = m)
    (l r : ℤ) (_hlr : l ≤ r)
    (z : ℂ) (hz : ∀ idx : ℕ, idx < m →
      projDir ((idx : ℝ) * (h : ℝ) * Real.pi / halfTurnP) z ≤ (row.getD idx 0 : ℝ) / scaleS)
    (k : ℕ) (hk : k < m) (φ : ℝ)
    (hφ1 : (((l + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / halfTurnP) ≤ φ)
    (hφ2 : φ ≤ (((r + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / halfTurnP)) :
    projDir φ z ≤ (((arcSweep (mkArc m l r) row).getD k 0 : ℤ) : ℝ) / scaleS := by
  set arc := mkArc m l r
  have hm_pos : 0 < row.length := by omega
  have hne : (row.length == 0) = false := by simp [Nat.ne_of_gt hm_pos]
  -- Show that `(arcSweep arc row).getD k 0` is at least `arcBound arc row k`? Even better:
  -- extract the un-divided numerator `t = wAll.getD k 0` and show `t / S^2` dominates both
  -- endpoints and all interior grid points, then apply `projDir_subarc_bound`!
  have hS : (0 : ℝ) < scaleS := scaleS_pos
  have hS2 : (0 : ℝ) < (scaleS : ℝ) * (scaleS : ℝ) := mul_pos hS hS
  have hmh : (m : ℤ) * h = 2 * halfTurnP := by
    have h1 : (2 * halfTurnP) / (m : ℤ) * (m : ℤ) + (2 * halfTurnP) % (m : ℤ) = 2 * halfTurnP :=
      Int.ediv_mul_add_emod (2 * halfTurnP) (m : ℤ)
    have hdiv' : (2 * halfTurnP) % (m : ℤ) = 0 := hdiv
    have hh' : h = (2 * halfTurnP) / (m : ℤ) := hh
    rw [hdiv', add_zero] at h1
    rw [hh']; linarith
  have hgrid : ∀ idx : ℤ,
      projDir ((idx : ℝ) * (h : ℝ) * Real.pi / halfTurnP) z ≤
        ((getWrap row idx : ℤ) : ℝ) / scaleS := by
    intro idx
    rw [getWrap_eq row hm_pos]
    set j := (idx % (row.length : ℤ)).toNat
    have hrlZ : (0 : ℤ) < (row.length : ℤ) := by exact_mod_cast hm_pos
    have hnn : 0 ≤ idx % (row.length : ℤ) := Int.emod_nonneg idx hrlZ.ne'
    have hlt : idx % (row.length : ℤ) < (row.length : ℤ) := Int.emod_lt_of_pos idx hrlZ
    have hj_lt : j < m := by omega
    have hj_eq : (j : ℤ) = idx % (row.length : ℤ) := Int.toNat_of_nonneg hnn
    set q := idx / (row.length : ℤ)
    have hidx_eq : idx = (j : ℤ) + q * (m : ℤ) := by
      have h1 := Int.ediv_mul_add_emod idx (row.length : ℤ)
      rw [← hj_eq] at h1; rw [hrow] at h1; dsimp [q]; rw [hrow]; linarith
    have hang : (idx : ℝ) * (h : ℝ) * Real.pi / halfTurnP =
        (j : ℝ) * (h : ℝ) * Real.pi / halfTurnP + (q : ℝ) * (2 * Real.pi) := by
      have hmhR : (m : ℝ) * (h : ℝ) = 2 * (halfTurnP : ℝ) := by exact_mod_cast hmh
      rw [hidx_eq]; push_cast
      have hP : (halfTurnP : ℝ) ≠ 0 := halfTurnP_pos.ne'
      calc ((j : ℝ) + (q : ℝ) * (m : ℝ)) * (h : ℝ) * Real.pi / halfTurnP
          = (j : ℝ) * (h : ℝ) * Real.pi / halfTurnP +
            (q : ℝ) * (((m : ℝ) * (h : ℝ)) * Real.pi / halfTurnP) := by ring
        _ = (j : ℝ) * (h : ℝ) * Real.pi / halfTurnP +
            (q : ℝ) * ((2 * (halfTurnP : ℝ)) * Real.pi / halfTurnP) := by rw [hmhR]
        _ = (j : ℝ) * (h : ℝ) * Real.pi / halfTurnP + (q : ℝ) * (2 * Real.pi) := by
            field_simp [hP]
    rw [hang, projDir_add_int_mul_two_pi]
    have hj_rw : (Int.emod idx (Int.ofNat row.length)).toNat = j := rfl
    rw [hj_rw]
    exact hz j hj_lt
  have hwrap_rot : ∀ (wIdx : ℤ),
      (rotateList row (Int.emod wIdx (row.length : ℤ)).toNat).getD k 0 =
        getWrap row (wIdx + Int.ofNat k) ∧
      (rotateList (rotateList row (Int.emod wIdx (row.length : ℤ)).toNat) 1).getD k 0 =
        getWrap row (wIdx + Int.ofNat k + 1) := by
    intro wIdx
    set s := (Int.emod wIdx (row.length : ℤ)).toNat
    have hs_eq : (s : ℤ) = Int.emod wIdx (row.length : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg wIdx (by omega))
    have h1 : (rotateList row s).getD k 0 = row.getD ((k + s) % row.length) 0 :=
      rotateList_getD row hm_pos s k (by omega)
    have h2 : (rotateList (rotateList row s) 1).getD k 0 =
        row.getD (((k + 1) % row.length + s) % row.length) 0 := by
      rw [rotateList_getD (rotateList row s) (by rw [rotateList_length]; exact hm_pos) 1 k
            (by rw [rotateList_length]; omega),
          rotateList_length,
          rotateList_getD row hm_pos s ((k + 1) % row.length) (Nat.mod_lt _ hm_pos)]
    rw [h1, h2, getWrap_eq row hm_pos, getWrap_eq row hm_pos]
    constructor
    · congr 1
      have hrlZ : (0 : ℤ) < (row.length : ℤ) := by exact_mod_cast hm_pos
      have hnn : 0 ≤ (wIdx + (k : ℤ)) % (row.length : ℤ) := Int.emod_nonneg _ hrlZ.ne'
      have hs_eq' : (s : ℤ) = wIdx % (row.length : ℤ) := hs_eq
      have hc : (((k + s) % row.length : ℕ) : ℤ) =
          (((wIdx + (k : ℤ)) % (row.length : ℤ)).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hnn, Int.natCast_emod, Int.natCast_add, hs_eq']
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; ring
      exact_mod_cast hc
    · congr 1
      have hrlZ : (0 : ℤ) < (row.length : ℤ) := by exact_mod_cast hm_pos
      have hnn : 0 ≤ (wIdx + (k : ℤ) + 1) % (row.length : ℤ) := Int.emod_nonneg _ hrlZ.ne'
      have hs_eq' : (s : ℤ) = wIdx % (row.length : ℤ) := hs_eq
      have hc : ((((k + 1) % row.length + s) % row.length : ℕ) : ℤ) =
          (((wIdx + (k : ℤ) + 1) % (row.length : ℤ)).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hnn, Int.natCast_emod, Int.natCast_add, Int.natCast_emod,
          Int.natCast_add, hs_eq']
        rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]; congr 1; ring
      exact_mod_cast hc
  -- Helper: un-divided `combinePair` term / S^2 bounds `projDir` at an angle
  have hcomb_bound : ∀ (angle : ℤ),
      let w := mkWeights angle h
      let u0 := rotateList row (Int.emod w.idx (row.length : ℤ)).toNat
      let u1 := rotateList u0 1
      projDir (((angle + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / halfTurnP) z ≤
        (((combinePair u0 u1 w.aHi w.aLo w.bHi w.bLo).getD k 0 : ℤ) : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ)) := by
    intro angle w u0 u1
    have hu0len : u0.length = row.length := rotateList_length _ _
    have hu1len : u1.length = row.length := by rw [rotateList_length, hu0len]
    have hk_u0 : k < u0.length := by omega
    have hk_u1 : k < u1.length := by omega
    have hget : (combinePair u0 u1 w.aHi w.aLo w.bHi w.bLo).getD k 0 =
        (if getWrap row (w.idx + Int.ofNat k) ≥ 0 then w.aHi else w.aLo) *
          getWrap row (w.idx + Int.ofNat k) +
        (if getWrap row (w.idx + Int.ofNat k + 1) ≥ 0 then w.bHi else w.bLo) *
          getWrap row (w.idx + Int.ofNat k + 1) := by
      simp only [combinePair, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
        List.getElem?_eq_getElem hk_u0, List.getElem?_eq_getElem hk_u1, Option.getD_some]
      have ⟨hwr0, hwr1⟩ := hwrap_rot w.idx
      have hwr0' : u0[k] = getWrap row (w.idx + Int.ofNat k) := by
        simpa [u0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_u0] using hwr0
      have hwr1' : u1[k] = getWrap row (w.idx + Int.ofNat k + 1) := by
        simpa [u1, u0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_u1] using hwr1
      rw [hwr0', hwr1']
    rw [hget]
    set i := fdiv angle h
    set j := Int.emod angle h
    have hij : angle = i * h + j := by
      have h1 := Int.ediv_mul_add_emod angle h
      change angle = angle / h * h + angle % h; linarith
    have hsinH_ne : Real.sin ((h : ℝ) * Real.pi / halfTurnP) ≠ 0 := by
      apply ne_of_gt; apply Real.sin_pos_of_pos_of_lt_pi
      · have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
        exact div_pos (mul_pos this Real.pi_pos) halfTurnP_pos
      · have : (h : ℝ) < (halfTurnP : ℝ) / 2 := by
          have : (h : ℝ) < ((halfTurnP / 2 : ℤ) : ℝ) := by exact_mod_cast hhP
          norm_num [halfTurnP] at this ⊢; linarith
        rw [div_lt_iff₀ halfTurnP_pos]; nlinarith [Real.pi_pos, halfTurnP_pos]
    obtain ⟨hwidx, hc1_0, hc2_0, ⟨haLo, haHi⟩, ⟨hbLo, hbHi⟩⟩ := mkWeights_bounds angle h hh0 hhP hdenHi
    have hang_split : (((angle + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / halfTurnP) =
        (((i + Int.ofNat k : ℤ) : ℝ) * (h : ℝ) * Real.pi / halfTurnP) +
        ((j : ℝ) * Real.pi / halfTurnP) := by rw [hij]; push_cast; ring
    have hnext : (((i + Int.ofNat k : ℤ) : ℝ) * (h : ℝ) * Real.pi / halfTurnP) +
        ((h : ℝ) * Real.pi / halfTurnP) =
        (((i + Int.ofNat k + 1 : ℤ) : ℝ) * (h : ℝ) * Real.pi / halfTurnP) := by push_cast; ring
    have hsub : (h : ℝ) * Real.pi / halfTurnP - (j : ℝ) * Real.pi / halfTurnP =
        (((h - j : ℤ) : ℝ) * Real.pi / halfTurnP) := by push_cast; ring
    rw [hang_split, projDir_interp _ ((h : ℝ) * Real.pi / halfTurnP) _ hsinH_ne, hnext, hsub]
    set x := getWrap row (w.idx + Int.ofNat k)
    set y := getWrap row (w.idx + Int.ofNat k + 1)
    set cx := if x ≥ 0 then w.aHi else w.aLo
    set cy := if y ≥ 0 then w.bHi else w.bLo
    have hx_le : (Real.sin (((h - j : ℤ) : ℝ) * Real.pi / halfTurnP) /
        Real.sin ((h : ℝ) * Real.pi / halfTurnP)) *
        projDir (((i + Int.ofNat k : ℤ) : ℝ) * (h : ℝ) * Real.pi / halfTurnP) z ≤
        ((cx : ℝ) / scaleS) * ((x : ℝ) / scaleS) := by
      refine (mul_le_mul_of_nonneg_left (hgrid (i + Int.ofNat k)) hc1_0).trans ?_
      rw [show i + Int.ofNat k = w.idx + Int.ofNat k by rw [hwidx]]
      dsimp [cx]
      split_ifs with hx0
      · exact mul_le_mul_of_nonneg_right haHi (div_nonneg (by exact_mod_cast hx0) hS.le)
      · exact mul_le_mul_of_nonpos_right haLo
          (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_lt (not_le.mp hx0))) hS.le)
    have hy_le : (Real.sin ((j : ℝ) * Real.pi / halfTurnP) /
        Real.sin ((h : ℝ) * Real.pi / halfTurnP)) *
        projDir (((i + Int.ofNat k + 1 : ℤ) : ℝ) * (h : ℝ) * Real.pi / halfTurnP) z ≤
        ((cy : ℝ) / scaleS) * ((y : ℝ) / scaleS) := by
      refine (mul_le_mul_of_nonneg_left (hgrid (i + Int.ofNat k + 1)) hc2_0).trans ?_
      rw [show i + Int.ofNat k + 1 = w.idx + Int.ofNat k + 1 by rw [hwidx]]
      dsimp [cy]
      split_ifs with hy0
      · exact mul_le_mul_of_nonneg_right hbHi (div_nonneg (by exact_mod_cast hy0) hS.le)
      · exact mul_le_mul_of_nonpos_right hbLo
          (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_lt (not_le.mp hy0))) hS.le)
    have hsum := add_le_add hx_le hy_le
    refine hsum.trans (le_of_eq ?_)
    push_cast; ring
  -- Unfold `arcSweep` and get the `k`-th entry `t` of `wAll`
  unfold arcSweep
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  set mI := Int.ofNat row.length
  set u0 := rotateList row (Int.emod arc.w0.idx mI).toNat
  set u1 := rotateList u0 1
  set v0 := rotateList row (Int.emod arc.w1.idx mI).toNat
  set v1 := rotateList v0 1
  set wu := combinePair u0 u1 arc.w0.aHi arc.w0.aLo arc.w0.bHi arc.w0.bLo
  set wv := combinePair v0 v1 arc.w1.aHi arc.w1.aLo arc.w1.bHi arc.w1.bLo
  set wInit := List.zipWith maxInt wu wv
  set wAll :=
    if arc.insideLen == 0 then wInit
    else
      let rmax := windowMax row arc.insideLo arc.insideLen
      List.zipWith (fun s t => maxInt s (t * scaleS)) wInit rmax
  have hu0len : u0.length = row.length := rotateList_length _ _
  have hu1len : u1.length = row.length := by rw [rotateList_length, hu0len]
  have hv0len : v0.length = row.length := rotateList_length _ _
  have hv1len : v1.length = row.length := by rw [rotateList_length, hv0len]
  have hwulen : wu.length = row.length := by simp [wu, combinePair, hu0len, hu1len]
  have hwvlen : wv.length = row.length := by simp [wv, combinePair, hv0len, hv1len]
  have hwInit_len : wInit.length = row.length := by simp [wInit, hwulen, hwvlen]
  have hwAll_len : wAll.length = row.length := by
    dsimp [wAll]
    split_ifs with hin
    · exact hwInit_len
    · have hlen0 : 0 < arc.insideLen := Nat.pos_of_ne_zero (by simpa using hin)
      have hrlen := (windowMax_spec row arc.insideLo arc.insideLen hm_pos hlen0).1
      simp [List.length_zipWith, hwInit_len, hrlen]
  set t := wAll.getD k 0
  have hmap_get : (wAll.map (fun t => seqInt t fun t =>
      if t > 0 then cdiv (t * arc.scale) (scaleS * scaleS) else cdiv t scaleS)).getD k 0 =
      if t > 0 then cdiv (t * arc.scale) (scaleS * scaleS) else cdiv t scaleS := by
    have htk : wAll[k]'(by omega) = t := by
      simp [t, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < wAll.length)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : k < wAll.length), Option.map_some, Option.getD_some,
      seqInt_eq, htk]
  rw [hmap_get]
  have hwu_le : wu.getD k 0 ≤ t := by
    have h1 : wu.getD k 0 ≤ wInit.getD k 0 := by
      dsimp [wInit]; rw [zipWith_maxInt_getD wu wv k (by omega) (by omega)]; exact le_max_left _ _
    refine h1.trans ?_
    dsimp [t, wAll]
    split_ifs with hin
    · exact le_refl _
    · have hlen0 : 0 < arc.insideLen := Nat.pos_of_ne_zero (by simpa using hin)
      have hrlen := (windowMax_spec row arc.insideLo arc.insideLen hm_pos hlen0).1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
        List.getElem?_eq_getElem (by omega : k < wInit.length),
        List.getElem?_eq_getElem (by omega : k < (windowMax row arc.insideLo arc.insideLen).length),
        Option.getD_some, maxInt_eq]
      exact le_max_left _ _
  have hwv_le : wv.getD k 0 ≤ t := by
    have h1 : wv.getD k 0 ≤ wInit.getD k 0 := by
      dsimp [wInit]; rw [zipWith_maxInt_getD wu wv k (by omega) (by omega)]; exact le_max_right _ _
    refine h1.trans ?_
    dsimp [t, wAll]
    split_ifs with hin
    · exact le_refl _
    · have hlen0 : 0 < arc.insideLen := Nat.pos_of_ne_zero (by simpa using hin)
      have hrlen := (windowMax_spec row arc.insideLo arc.insideLen hm_pos hlen0).1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
        List.getElem?_eq_getElem (by omega : k < wInit.length),
        List.getElem?_eq_getElem (by omega : k < (windowMax row arc.insideLo arc.insideLen).length),
        Option.getD_some, maxInt_eq]
      exact le_max_left _ _
  have harc_fields : arc.w0 = mkWeights l h ∧ arc.w1 = mkWeights r h ∧
      arc.insideLo = cdiv l h ∧
      arc.insideLen = (if fdiv r h < cdiv l h then 0 else (fdiv r h - cdiv l h + 1).toNat) ∧
      arc.scale = cdiv (scaleS * scaleS) (-(cosUp (halfTurnP - h / 2))) := by
    have hh' : fdiv (2 * halfTurnP) (m : ℤ) = h := hh.symm
    dsimp [arc, mkArc]; simp only [seqInt_eq]; rw [hh']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hw0_eq, hw1_eq, hlo_eq, hlen_eq, hsc_eq⟩ := harc_fields
  have hin_le : ∀ idx : ℤ, cdiv l h ≤ idx → idx ≤ fdiv r h →
      getWrap row (Int.ofNat k + idx) * scaleS ≤ t := by
    intro idx hi1 hi2
    have hnhi : ¬ fdiv r h < cdiv l h := not_lt.mpr (le_trans hi1 hi2)
    have hlen_pos : 0 < arc.insideLen := by rw [hlen_eq]; simp only [hnhi, ↓reduceIte]; omega
    have hne0 : (arc.insideLen == 0) = false := by simp [Nat.ne_of_gt hlen_pos]
    have hwm := windowMax_spec row arc.insideLo arc.insideLen hm_pos hlen_pos
    set u := (idx - cdiv l h).toNat
    have hu_lt : u < arc.insideLen := by rw [hlen_eq]; simp only [hnhi, ↓reduceIte]; omega
    have hstep := hwm.2 k (by omega) u hu_lt
    have heq : Int.ofNat k + arc.insideLo + Int.ofNat u = Int.ofNat k + idx := by
      rw [hlo_eq]; change (k : ℤ) + cdiv l h + (u : ℤ) = (k : ℤ) + idx; omega
    rw [heq] at hstep
    have hwm_k : k < (windowMax row arc.insideLo arc.insideLen).length := by rw [hwm.1]; omega
    have hstep' : getWrap row (Int.ofNat k + idx) * scaleS ≤
        (windowMax row arc.insideLo arc.insideLen)[k]'hwm_k * scaleS := by
      have h1 := mul_le_mul_of_nonneg_right hstep (by decide : (0 : ℤ) ≤ scaleS)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwm_k] using h1
    dsimp [t, wAll]
    rw [hne0]
    simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      List.getElem?_eq_getElem (by omega : k < wInit.length),
      List.getElem?_eq_getElem hwm_k, Option.getD_some, maxInt_eq]
    exact le_trans hstep' (le_max_right _ _)
  -- Now apply `projDir_subarc_bound` with `V = t / S^2`
  set H₀ := (h : ℝ) * Real.pi / halfTurnP
  have hH0_pos : 0 < H₀ := by
    have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
    exact div_pos (mul_pos this Real.pi_pos) halfTurnP_pos
  have hH0_pi : H₀ < Real.pi := by
    have : (h : ℝ) < (halfTurnP : ℝ) / 2 := by
      have : (h : ℝ) < ((halfTurnP / 2 : ℤ) : ℝ) := by exact_mod_cast hhP
      norm_num [halfTurnP] at this ⊢; linarith
    dsimp [H₀]; rw [div_lt_iff₀ halfTurnP_pos]; nlinarith [Real.pi_pos, halfTurnP_pos]
  have hscale_ge : 1 / Real.cos (H₀ / 2) ≤ (arc.scale : ℝ) / scaleS := by
    have hhalf : H₀ / 2 = (((h / 2 : ℤ) : ℝ) * Real.pi / halfTurnP) := by
      have h2 : 2 * (h / 2) = h := by
        have h1 := Int.ediv_mul_add_emod h 2
        have hev : h % 2 = 0 := hheven
        rw [hev, add_zero] at h1
        omega
      have h2R : (2 : ℝ) * ((h / 2 : ℤ) : ℝ) = (h : ℝ) := by exact_mod_cast h2
      dsimp [H₀]; rw [← h2R]; ring
    rw [hhalf, hsc_eq]
    have hcos_ge := cos_le_neg_cosUp (h / 2)
    have hden_pos : (0 : ℝ) < ((-(cosUp (halfTurnP - h / 2)) : ℤ) : ℝ) / scaleS :=
      div_pos (by exact_mod_cast hdenSec) scaleS_pos
    have hc := real_le_cdiv (scaleS * scaleS) (-(cosUp (halfTurnP - h / 2))) hdenSec
    calc 1 / Real.cos (((h / 2 : ℤ) : ℝ) * Real.pi / halfTurnP)
        ≤ 1 / (((-(cosUp (halfTurnP - h / 2)) : ℤ) : ℝ) / scaleS) :=
          one_div_le_one_div_of_le hden_pos hcos_ge
      _ = ((scaleS * scaleS : ℤ) : ℝ) / ((-(cosUp (halfTurnP - h / 2)) : ℤ) : ℝ) / scaleS := by
          push_cast; field_simp [scaleS_pos.ne']
      _ ≤ ((cdiv (scaleS * scaleS) (-(cosUp (halfTurnP - h / 2))) : ℤ) : ℝ) / scaleS :=
          div_le_div_of_nonneg_right hc scaleS_pos.le
  set α := φ / H₀ - (k : ℝ)
  set idx := ⌊α⌋
  set φ₁ := max (((l + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / halfTurnP)
                (((idx + Int.ofNat k : ℤ) : ℝ) * H₀)
  set φ₂ := min (((r + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / halfTurnP)
                (((idx + 1 + Int.ofNat k : ℤ) : ℝ) * H₀)
  have hφ₁_le : φ₁ ≤ φ := by
    apply max_le hφ1
    have hfl : (idx : ℝ) ≤ φ / H₀ - (k : ℝ) := Int.floor_le α
    have h1 : ((idx + Int.ofNat k : ℤ) : ℝ) ≤ φ / H₀ := by
      simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_natCast]; linarith
    exact (le_div_iff₀ hH0_pos).mp h1
  have hφ_le₂ : φ ≤ φ₂ := by
    apply le_min hφ2
    have hfl : φ / H₀ - (k : ℝ) < (idx : ℝ) + 1 := Int.lt_floor_add_one α
    have h1 : φ / H₀ < ((idx + 1 + Int.ofNat k : ℤ) : ℝ) := by
      simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_one, Int.cast_natCast]; linarith
    exact le_of_lt ((div_lt_iff₀ hH0_pos).mp h1)
  have hsub_len : φ₂ - φ₁ ≤ H₀ := by
    have h1 : φ₂ ≤ ((idx + 1 + Int.ofNat k : ℤ) : ℝ) * H₀ := min_le_right _ _
    have h2 : ((idx + Int.ofNat k : ℤ) : ℝ) * H₀ ≤ φ₁ := le_max_right _ _
    push_cast at h1 h2; linarith
  have hp1 : projDir φ₁ z ≤ (t : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ)) := by
    rcases max_choice (((l + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / halfTurnP)
        (((idx + Int.ofNat k : ℤ) : ℝ) * H₀) with hmax | hmax
    · change projDir (max _ _) z ≤ _; rw [hmax]
      have hcb := hcomb_bound l
      rw [← hw0_eq] at hcb
      exact hcb.trans (div_le_div_of_nonneg_right (by exact_mod_cast hwu_le) hS2.le)
    · change projDir (max _ _) z ≤ _; rw [hmax]
      have hlt_idx : (((l + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / halfTurnP) ≤
          ((idx + Int.ofNat k : ℤ) : ℝ) * H₀ := hmax ▸ le_max_left _ _
      have hlo_idx : cdiv l h ≤ idx := by
        have h1 : (l : ℝ) / (h : ℝ) ≤ (idx : ℝ) := by
          have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
          have hpiP : 0 < Real.pi / halfTurnP := div_pos Real.pi_pos halfTurnP_pos
          dsimp [H₀] at hlt_idx; push_cast at hlt_idx
          have hfac : ((idx : ℝ) + (k : ℝ)) * ((h : ℝ) * Real.pi / halfTurnP) -
              ((l : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / halfTurnP =
              ((idx : ℝ) * (h : ℝ) - (l : ℝ)) * (Real.pi / halfTurnP) := by ring
          have hnn : 0 ≤ ((idx : ℝ) * (h : ℝ) - (l : ℝ)) * (Real.pi / halfTurnP) := by linarith
          exact (div_le_iff₀ hhh).mpr (by linarith [nonneg_of_mul_nonneg_left hnn hpiP])
        have hc := cdiv_lt_real_add_one l h hh0
        have : (cdiv l h : ℝ) < (idx : ℝ) + 1 := by linarith
        have hZ : cdiv l h < idx + 1 := by exact_mod_cast this
        omega
      have hidx_hi : idx ≤ fdiv r h := by
        have h2 : ((idx + Int.ofNat k : ℤ) : ℝ) * H₀ ≤
            (((r + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / halfTurnP) := le_trans (hmax ▸ hφ₁_le) hφ2
        have h1 : (idx : ℝ) ≤ (r : ℝ) / (h : ℝ) := by
          have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
          have hpiP : 0 < Real.pi / halfTurnP := div_pos Real.pi_pos halfTurnP_pos
          dsimp [H₀] at h2; push_cast at h2
          have hfac : ((r : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / halfTurnP -
              ((idx : ℝ) + (k : ℝ)) * ((h : ℝ) * Real.pi / halfTurnP) =
              ((r : ℝ) - (idx : ℝ) * (h : ℝ)) * (Real.pi / halfTurnP) := by ring
          have hnn : 0 ≤ ((r : ℝ) - (idx : ℝ) * (h : ℝ)) * (Real.pi / halfTurnP) := by linarith
          exact (le_div_iff₀ hhh).mpr (by linarith [nonneg_of_mul_nonneg_left hnn hpiP])
        have hf := real_lt_fdiv_add_one r h hh0
        have : (idx : ℝ) < (fdiv r h : ℝ) + 1 := by linarith
        have hZ : idx < fdiv r h + 1 := by exact_mod_cast this
        omega
      have hcomm : ((idx + Int.ofNat k : ℤ) : ℝ) * H₀ =
          ((Int.ofNat k + idx : ℤ) : ℝ) * (h : ℝ) * Real.pi / halfTurnP := by
        dsimp [H₀]; push_cast; ring
      rw [hcomm]
      have hstep := hin_le idx hlo_idx hidx_hi
      have hstepR : ((getWrap row (Int.ofNat k + idx) : ℤ) : ℝ) / scaleS ≤ (t : ℝ) / (scaleS * scaleS) := by
        rw [div_le_div_iff₀ hS hS2]
        have : ((getWrap row (Int.ofNat k + idx) * scaleS : ℤ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hstep
        push_cast at this; nlinarith
      exact (hgrid (Int.ofNat k + idx)).trans hstepR
  have hp2 : projDir φ₂ z ≤ (t : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ)) := by
    rcases min_choice (((r + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / halfTurnP)
        (((idx + 1 + Int.ofNat k : ℤ) : ℝ) * H₀) with hmin | hmin
    · change projDir (min _ _) z ≤ _; rw [hmin]
      have hcb := hcomb_bound r
      rw [← hw1_eq] at hcb
      exact hcb.trans (div_le_div_of_nonneg_right (by exact_mod_cast hwv_le) hS2.le)
    · change projDir (min _ _) z ≤ _; rw [hmin]
      have hidx1_r : ((idx + 1 + Int.ofNat k : ℤ) : ℝ) * H₀ ≤
          (((r + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / halfTurnP) := hmin ▸ min_le_left _ _
      have hlo_idx1 : cdiv l h ≤ idx + 1 := by
        have h2 : (((l + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / halfTurnP) ≤
            ((idx + 1 + Int.ofNat k : ℤ) : ℝ) * H₀ := le_trans hφ1 (hmin ▸ hφ_le₂)
        have h1 : (l : ℝ) / (h : ℝ) ≤ ((idx + 1 : ℤ) : ℝ) := by
          have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
          have hpiP : 0 < Real.pi / halfTurnP := div_pos Real.pi_pos halfTurnP_pos
          dsimp [H₀] at h2; push_cast at h2 ⊢
          have hfac : ((idx : ℝ) + 1 + (k : ℝ)) * ((h : ℝ) * Real.pi / halfTurnP) -
              ((l : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / halfTurnP =
              (((idx : ℝ) + 1) * (h : ℝ) - (l : ℝ)) * (Real.pi / halfTurnP) := by ring
          have hnn : 0 ≤ (((idx : ℝ) + 1) * (h : ℝ) - (l : ℝ)) * (Real.pi / halfTurnP) := by linarith
          exact (div_le_iff₀ hhh).mpr (by linarith [nonneg_of_mul_nonneg_left hnn hpiP])
        have hc := cdiv_lt_real_add_one l h hh0
        have : (cdiv l h : ℝ) < ((idx + 1 : ℤ) : ℝ) + 1 := by linarith
        have hZ : cdiv l h < idx + 1 + 1 := by exact_mod_cast this
        omega
      have hidx1_hi : idx + 1 ≤ fdiv r h := by
        have h1 : ((idx + 1 : ℤ) : ℝ) ≤ (r : ℝ) / (h : ℝ) := by
          have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
          have hpiP : 0 < Real.pi / halfTurnP := div_pos Real.pi_pos halfTurnP_pos
          dsimp [H₀] at hidx1_r; push_cast at hidx1_r ⊢
          have hfac : ((r : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / halfTurnP -
              ((idx : ℝ) + 1 + (k : ℝ)) * ((h : ℝ) * Real.pi / halfTurnP) =
              ((r : ℝ) - ((idx : ℝ) + 1) * (h : ℝ)) * (Real.pi / halfTurnP) := by ring
          have hnn : 0 ≤ ((r : ℝ) - ((idx : ℝ) + 1) * (h : ℝ)) * (Real.pi / halfTurnP) := by linarith
          exact (le_div_iff₀ hhh).mpr (by linarith [nonneg_of_mul_nonneg_left hnn hpiP])
        have hf := real_lt_fdiv_add_one r h hh0
        have : ((idx + 1 : ℤ) : ℝ) < (fdiv r h : ℝ) + 1 := by linarith
        have hZ : idx + 1 < fdiv r h + 1 := by exact_mod_cast this
        omega
      have hcomm : ((idx + 1 + Int.ofNat k : ℤ) : ℝ) * H₀ =
          ((Int.ofNat k + (idx + 1) : ℤ) : ℝ) * (h : ℝ) * Real.pi / halfTurnP := by
        dsimp [H₀]; push_cast; ring
      rw [hcomm]
      have hstep := hin_le (idx + 1) hlo_idx1 hidx1_hi
      have hstepR : ((getWrap row (Int.ofNat k + (idx + 1)) : ℤ) : ℝ) / scaleS ≤ (t : ℝ) / (scaleS * scaleS) := by
        rw [div_le_div_iff₀ hS hS2]
        have : ((getWrap row (Int.ofNat k + (idx + 1)) * scaleS : ℤ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hstep
        push_cast at this; nlinarith
      exact (hgrid (Int.ofNat k + (idx + 1))).trans hstepR
  have hsub := projDir_subarc_bound hH0_pos hH0_pi hφ₁_le hφ_le₂ hsub_len hp1 hp2 hscale_ge
  refine hsub.trans ?_
  by_cases ht : 0 < t
  · have htR : (0 : ℝ) < (t : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ)) :=
      div_pos (by exact_mod_cast ht) hS2
    simp only [htR, ht, ↓reduceIte]
    have hc := real_le_cdiv (t * arc.scale) (scaleS * scaleS) (by decide)
    push_cast at hc
    calc ((arc.scale : ℝ) / scaleS) * ((t : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ)))
        = (((t : ℝ) * (arc.scale : ℝ)) / ((scaleS : ℝ) * (scaleS : ℝ))) / scaleS := by ring
      _ ≤ ((cdiv (t * arc.scale) (scaleS * scaleS) : ℤ) : ℝ) / scaleS :=
          div_le_div_of_nonneg_right hc hS.le
  · have htR : ¬ (0 : ℝ) < (t : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ)) := by
      intro hpos
      have : (0 : ℝ) < (t : ℝ) := (div_pos_iff_of_pos_right hS2).mp hpos
      exact ht (by exact_mod_cast this)
    simp only [htR, ht, ↓reduceIte]
    have hc := real_le_cdiv t scaleS (by decide)
    calc (t : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ))
        = ((t : ℝ) / scaleS) / scaleS := by ring
      _ ≤ ((cdiv t scaleS : ℤ) : ℝ) / scaleS := div_le_div_of_nonneg_right hc hS.le

end ChromaticZeros
