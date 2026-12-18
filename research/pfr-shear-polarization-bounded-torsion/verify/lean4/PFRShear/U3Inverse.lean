module

public import PFRShear.KLPenalty
public import PFRShear.ChainLift
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Weighted-Triangle Direct `U^3(F_p^n)` Inverse Theorem and Energy-to-Subgroup Bound

This module formalizes Theorem 3 and Section 7 of
*Polarizing the Shear in Bounded-Torsion PFR*:

1. Discrete Fourier analysis on `V = Fin n → ZMod p`, additive character `charP`,
   symplectic form `sympForm`, Gowers `U^3` weights `u3Weight` and eighth power
   `u3Norm8` (shown equal to the standard `U^3` cube average `u3CubeAvg`),
   symplectic self-duality (eq. 7.1), Parseval, and coset maximality `P(t + H) ≤ P(H)`.
2. Weighted-triangle subgroup extraction without thinning (eq. 7.2) for general
   `IsDiffCap p b` and the sharpened binary cyclic-cap bound for `p = 2`.
3. Symplectic radical decomposition `H = R ⊕ E ⊕ F_0`, Weyl operators `weylOp`,
   joint eigenspace projections over `R` and `E`, and isotropic reduction (eq. 7.3).
4. Symmetric linear extension and classical / fourth-root quadratic phase extraction
   (Theorem 3, eq. 1.5), including the binary fourth-root to classical splitting.
5. Energy-to-subgroup bounds for general `IsDiffCap m b` (`b ≥ 1`) and binary
   cyclic cap `(3, 6)` (Theorem 3, Section 7 end).
-/

@[expose] public section

namespace PFRShear

open Finset BigOperators

/-! ## Section 1: Additive Characters, Fourier Analysis, and Symplectic Self-Duality -/

section AdditiveCharacters

/-- Additive character `e_p(t) = exp(2 pi i t / p)` on `ZMod p`. -/
noncomputable def charP (p : ℕ) (t : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / (p : ℂ))

lemma charP_zero (p : ℕ) : charP p 0 = 1 := by
  unfold charP
  simp

lemma charP_natCast (p : ℕ) [NeZero p] (k : ℕ) :
    charP p (k : ZMod p) = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (p : ℂ)) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  unfold charP
  rw [ZMod.val_natCast]
  have hdiv : (k : ℂ) = (k % p : ℕ) + (k / p : ℕ) * (p : ℂ) := by
    have h := (Nat.mod_add_div k p).symm
    have h' : (k : ℂ) = ((k % p + p * (k / p) : ℕ) : ℂ) := by exact_mod_cast h
    push_cast at h'
    rw [h']
    ring
  have hexp : 2 * Real.pi * Complex.I * (k : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * ((k % p : ℕ) : ℂ) / (p : ℂ) +
      ((k / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiv]
    field_simp [hp]
  rw [hexp, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

lemma charP_add (p : ℕ) [NeZero p] (a b : ZMod p) :
    charP p (a + b) = charP p a * charP p b := by
  have hab : a + b = ((a.val + b.val : ℕ) : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hab, charP_natCast]
  unfold charP
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma charP_sum {ι : Type*} (p : ℕ) [NeZero p] (s : Finset ι) (f : ι → ZMod p) :
    charP p (∑ i ∈ s, f i) = ∏ i ∈ s, charP p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [charP_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, charP_add, ih]

lemma charP_neg (p : ℕ) [NeZero p] (a : ZMod p) :
    charP p (-a) = (charP p a)⁻¹ := by
  have h : charP p a * charP p (-a) = 1 := by
    rw [← charP_add, add_neg_cancel, charP_zero]
  exact eq_inv_of_mul_eq_one_right h

lemma norm_charP (p : ℕ) (a : ZMod p) : ‖charP p a‖ = 1 := by
  unfold charP
  have hrew : (2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ)) =
      (((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

lemma charP_ne_zero (p : ℕ) (a : ZMod p) : charP p a ≠ 0 := by
  unfold charP
  exact Complex.exp_ne_zero _

lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma star_charP (p : ℕ) [NeZero p] (a : ZMod p) :
    star (charP p a) = charP p (-a) := by
  rw [charP_neg]
  have hmul : charP p a * star (charP p a) = 1 := by
    rw [complex_mul_star_self, norm_charP]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

lemma charP_sub (p : ℕ) [NeZero p] (a b : ZMod p) :
    charP p (a - b) = charP p a * star (charP p b) := by
  rw [sub_eq_add_neg, charP_add, star_charP]

lemma charP_two_one : charP 2 (1 : ZMod 2) = -1 := by
  unfold charP
  have h1 : (1 : ZMod 2).val = 1 := by decide
  rw [h1]
  have hrew : 2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [hrew, Complex.exp_pi_mul_I]

lemma charP_two_natCast (k : ℕ) : charP 2 (k : ZMod 2) = (-1 : ℂ) ^ k := by
  induction k with
  | zero => simp [charP_zero]
  | succ k ih =>
    push_cast
    rw [charP_add, ih, charP_two_one, pow_succ]

lemma charP_eq_one_iff (p : ℕ) [NeZero p] (t : ZMod p) :
    charP p t = 1 ↔ t = 0 := by
  constructor
  · intro h
    unfold charP at h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      have hp' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero h2 hp') Complex.I_ne_zero
    have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    have hdiv : ((t.val : ℂ) / (p : ℂ)) = (k : ℂ) := by
      apply mul_left_cancel₀ hpi
      calc (2 * Real.pi * Complex.I) * ((t.val : ℂ) / (p : ℂ))
          = 2 * Real.pi * Complex.I * (t.val : ℂ) / (p : ℂ) := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
    have heq : (t.val : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hp).mp hdiv
    have heqZ : (t.val : ℤ) = k * (p : ℤ) := by
      exact_mod_cast heq
    have htlt : t.val < p := ZMod.val_lt t
    have hk0 : k = 0 := by
      have hpos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
      nlinarith
    have ht0 : t.val = 0 := by
      rw [hk0, zero_mul] at heqZ
      exact_mod_cast heqZ
    exact (ZMod.val_eq_zero t).mp ht0
  · rintro rfl
    exact charP_zero p

/-- Character orthogonality for any additive homomorphism into `ZMod p`. -/
lemma sum_charP_hom {G : Type*} [AddCommGroup G] [Fintype G]
    (p : ℕ) [NeZero p] (φ : G →+ ZMod p) :
    ∑ x : G, charP p (φ x) = if ∀ x, φ x = 0 then (Fintype.card G : ℂ) else 0 := by
  split_ifs with h
  · simp_rw [h, charP_zero]
    simp
  · push Not at h
    rcases h with ⟨x₀, hx₀⟩
    have hshift : ∑ x : G, charP p (φ x) = (∑ x : G, charP p (φ x)) * charP p (φ x₀) := by
      calc ∑ x : G, charP p (φ x)
          = ∑ x : G, charP p (φ (x + x₀)) :=
              (Fintype.sum_equiv (Equiv.addRight x₀) _ _ (fun _ => rfl)).symm
        _ = ∑ x : G, charP p (φ x) * charP p (φ x₀) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [map_add, charP_add]
        _ = (∑ x : G, charP p (φ x)) * charP p (φ x₀) := (Finset.sum_mul _ _ _).symm
    have hmul : (∑ x : G, charP p (φ x)) * (1 - charP p (φ x₀)) = 0 := by
      linear_combination hshift
    have hne : 1 - charP p (φ x₀) ≠ 0 := by
      intro h0
      have h1 : charP p (φ x₀) = 1 := (sub_eq_zero.mp h0).symm
      exact hx₀ ((charP_eq_one_iff p _).mp h1)
    exact (mul_eq_zero.mp hmul).resolve_right hne

lemma sum_charP_mul (p : ℕ) [NeZero p] (a : ZMod p) :
    ∑ t : ZMod p, charP p (a * t) = if a = 0 then (p : ℂ) else 0 := by
  let φ : ZMod p →+ ZMod p :=
    { toFun := fun t => a * t
      map_zero' := mul_zero a
      map_add' := fun x y => mul_add a x y }
  have h := sum_charP_hom p φ
  have hiff : (∀ x : ZMod p, φ x = 0) ↔ a = 0 := by
    constructor
    · intro hx; simpa [φ] using hx 1
    · rintro rfl x; simp [φ]
  rw [if_congr hiff rfl rfl, ZMod.card] at h
  exact h

end AdditiveCharacters

/-! ## Dot Product, Symplectic Form, and Submodule Structure on `Fin n → ZMod p` -/

section VectorSpaceSetup

/-- Standard dot product on `Fin n → ZMod p`. -/
def dotV {p n : ℕ} (x y : Fin n → ZMod p) : ZMod p :=
  ∑ i : Fin n, x i * y i

lemma dotV_comm {p n : ℕ} (x y : Fin n → ZMod p) : dotV x y = dotV y x := by
  unfold dotV
  exact Finset.sum_congr rfl (fun i _ => mul_comm (x i) (y i))

lemma dotV_zero_left {p n : ℕ} (y : Fin n → ZMod p) : dotV (0 : Fin n → ZMod p) y = 0 := by
  simp [dotV]

lemma dotV_zero_right {p n : ℕ} (x : Fin n → ZMod p) : dotV x (0 : Fin n → ZMod p) = 0 := by
  simp [dotV]

lemma dotV_add_left {p n : ℕ} (x₁ x₂ y : Fin n → ZMod p) :
    dotV (x₁ + x₂) y = dotV x₁ y + dotV x₂ y := by
  unfold dotV
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dotV_add_right {p n : ℕ} (x y₁ y₂ : Fin n → ZMod p) :
    dotV x (y₁ + y₂) = dotV x y₁ + dotV x y₂ := by
  unfold dotV
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dotV_neg_left {p n : ℕ} (x y : Fin n → ZMod p) :
    dotV (-x) y = -dotV x y := by
  unfold dotV
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma dotV_neg_right {p n : ℕ} (x y : Fin n → ZMod p) :
    dotV x (-y) = -dotV x y := by
  unfold dotV
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma dotV_sub_left {p n : ℕ} (x₁ x₂ y : Fin n → ZMod p) :
    dotV (x₁ - x₂) y = dotV x₁ y - dotV x₂ y := by
  rw [sub_eq_add_neg, dotV_add_left, dotV_neg_left, sub_eq_add_neg]

lemma dotV_sub_right {p n : ℕ} (x y₁ y₂ : Fin n → ZMod p) :
    dotV x (y₁ - y₂) = dotV x y₁ - dotV x y₂ := by
  rw [sub_eq_add_neg, dotV_add_right, dotV_neg_right, sub_eq_add_neg]

lemma dotV_smul_left {p n : ℕ} (c : ZMod p) (x y : Fin n → ZMod p) :
    dotV (c • x) y = c * dotV x y := by
  unfold dotV
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dotV_smul_right {p n : ℕ} (c : ZMod p) (x y : Fin n → ZMod p) :
    dotV x (c • y) = c * dotV x y := by
  rw [dotV_comm, dotV_smul_left, dotV_comm]

lemma dotV_single_left {p n : ℕ} (i : Fin n) (y : Fin n → ZMod p) :
    dotV (Pi.single i (1 : ZMod p)) y = y i := by
  unfold dotV
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma dotV_single_right {p n : ℕ} (x : Fin n → ZMod p) (i : Fin n) :
    dotV x (Pi.single i (1 : ZMod p)) = x i := by
  rw [dotV_comm, dotV_single_left]

lemma eq_zero_of_forall_dotV_eq_zero {p n : ℕ} {a : Fin n → ZMod p}
    (h : ∀ x, dotV a x = 0) : a = 0 := by
  funext i
  have hi := h (Pi.single i (1 : ZMod p))
  rwa [dotV_single_right] at hi

lemma sum_charP_dotV {p n : ℕ} [NeZero p] (a : Fin n → ZMod p) :
    ∑ x : Fin n → ZMod p, charP p (dotV a x) =
      if a = 0 then (Fintype.card (Fin n → ZMod p) : ℂ) else 0 := by
  let φ : (Fin n → ZMod p) →+ ZMod p :=
    { toFun := fun x => dotV a x
      map_zero' := dotV_zero_right a
      map_add' := fun x y => dotV_add_right a x y }
  have h := sum_charP_hom p φ
  have hiff : (∀ x, φ x = 0) ↔ a = 0 :=
    ⟨eq_zero_of_forall_dotV_eq_zero, fun ha x => by change dotV a x = 0; rw [ha]; exact dotV_zero_left x⟩
  rw [if_congr hiff rfl rfl] at h
  exact h

/-- Standard symplectic form `[x, y] = x.1 · y.2 - x.2 · y.1` on `V × V`. -/
def sympForm {p n : ℕ} (x y : (Fin n → ZMod p) × (Fin n → ZMod p)) : ZMod p :=
  dotV x.1 y.2 - dotV x.2 y.1

lemma sympForm_self {p n : ℕ} (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    sympForm x x = 0 := by
  unfold sympForm
  rw [dotV_comm x.2 x.1, sub_self]

lemma sympForm_skew {p n : ℕ} (x y : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    sympForm y x = -sympForm x y := by
  unfold sympForm
  rw [dotV_comm y.1 x.2, dotV_comm y.2 x.1]
  ring

lemma sympForm_zero_left {p n : ℕ} (y : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    sympForm 0 y = 0 := by
  simp [sympForm, dotV_zero_left]

lemma sympForm_zero_right {p n : ℕ} (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    sympForm x 0 = 0 := by
  simp [sympForm, dotV_zero_right]

lemma sympForm_add_left {p n : ℕ} (x₁ x₂ y : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    sympForm (x₁ + x₂) y = sympForm x₁ y + sympForm x₂ y := by
  unfold sympForm
  simp only [Prod.fst_add, Prod.snd_add, dotV_add_left]
  ring

lemma sympForm_add_right {p n : ℕ} (x y₁ y₂ : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    sympForm x (y₁ + y₂) = sympForm x y₁ + sympForm x y₂ := by
  unfold sympForm
  simp only [Prod.fst_add, Prod.snd_add, dotV_add_right]
  ring

lemma sympForm_neg_left {p n : ℕ} (x y : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    sympForm (-x) y = -sympForm x y := by
  unfold sympForm
  simp only [Prod.fst_neg, Prod.snd_neg, dotV_neg_left]
  ring

lemma sympForm_neg_right {p n : ℕ} (x y : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    sympForm x (-y) = -sympForm x y := by
  unfold sympForm
  simp only [Prod.fst_neg, Prod.snd_neg, dotV_neg_right]
  ring

lemma sympForm_sub_left {p n : ℕ} (x₁ x₂ y : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    sympForm (x₁ - x₂) y = sympForm x₁ y - sympForm x₂ y := by
  rw [sub_eq_add_neg, sympForm_add_left, sympForm_neg_left, sub_eq_add_neg]

lemma sympForm_sub_right {p n : ℕ} (x y₁ y₂ : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    sympForm x (y₁ - y₂) = sympForm x y₁ - sympForm x y₂ := by
  rw [sub_eq_add_neg, sympForm_add_right, sympForm_neg_right, sub_eq_add_neg]

lemma sympForm_smul_left {p n : ℕ} (c : ZMod p) (x y : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    sympForm (c • x) y = c * sympForm x y := by
  unfold sympForm
  simp only [Prod.smul_fst, Prod.smul_snd, dotV_smul_left]
  ring

lemma sympForm_smul_right {p n : ℕ} (c : ZMod p) (x y : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    sympForm x (c • y) = c * sympForm x y := by
  unfold sympForm
  simp only [Prod.smul_fst, Prod.smul_snd, dotV_smul_right]
  ring

/-- Every `AddSubgroup` of a `ZMod p`-module (`p` nonzero) is automatically a `ZMod p`-submodule. -/
def addSubgroupToSubmodule {p : ℕ} [NeZero p] {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (H : AddSubgroup M) : Submodule (ZMod p) M where
  carrier := H.carrier
  add_mem' := H.add_mem'
  zero_mem' := H.zero_mem'
  smul_mem' := fun c x hx => by
    have hsmul : c • x = c.val • x := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p) c.val x, ZMod.natCast_zmod_val]
    rw [hsmul]
    exact H.nsmul_mem hx c.val

@[simp]
lemma mem_addSubgroupToSubmodule {p : ℕ} [NeZero p] {M : Type*} [AddCommGroup M]
    [Module (ZMod p) M] (H : AddSubgroup M) (x : M) :
    x ∈ addSubgroupToSubmodule (p := p) H ↔ x ∈ H := Iff.rfl

/-- Explicit Riesz representation on `V = Fin n → ZMod p`: every `ZMod p`-linear functional is
    `y ↦ dotV u y`. -/
lemma exists_dotV_repr {p n : ℕ} (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    ∃ u : Fin n → ZMod p, ∀ y : Fin n → ZMod p, dotV u y = φ y := by
  refine ⟨fun i => φ (Pi.single i 1), fun y => ?_⟩
  have hy : y = ∑ i : Fin n, y i • Pi.single i (1 : ZMod p) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy]
  rw [map_sum]
  unfold dotV
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Explicit Riesz representation on `V × V` with respect to `sympForm`: every `ZMod p`-linear
    functional is `y ↦ sympForm z y`. -/
lemma exists_sympForm_repr {p n : ℕ}
    (φ : ((Fin n → ZMod p) × (Fin n → ZMod p)) →ₗ[ZMod p] ZMod p) :
    ∃ z : (Fin n → ZMod p) × (Fin n → ZMod p),
      ∀ y : (Fin n → ZMod p) × (Fin n → ZMod p), sympForm z y = φ y := by
  let a : Fin n → ZMod p := fun i => φ (0, Pi.single i 1)
  let k : Fin n → ZMod p := fun i => -φ (Pi.single i 1, 0)
  refine ⟨(a, k), fun ⟨b, l⟩ => ?_⟩
  have hbl : (b, l) = (∑ i : Fin n, b i • (Pi.single i (1 : ZMod p), (0 : Fin n → ZMod p))) +
      (∑ i : Fin n, l i • ((0 : Fin n → ZMod p), Pi.single i (1 : ZMod p))) := by
    apply Prod.ext
    · funext j
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hbl]
  rw [map_add, map_sum, map_sum]
  unfold sympForm dotV
  simp only [a, k, map_smul, smul_eq_mul, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  · refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)

/-- Symplectic orthogonal `H^⊥ = {x | ∀ y ∈ H, [x, y] = 0}` of a subgroup `H ≤ V × V`. -/
def sympOrth {p n : ℕ} (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p))) :
    AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)) where
  carrier := {x | ∀ y ∈ H, sympForm x y = 0}
  zero_mem' := fun y _ => sympForm_zero_left y
  add_mem' := fun {x₁ x₂} h₁ h₂ y hy => by rw [sympForm_add_left, h₁ y hy, h₂ y hy, add_zero]
  neg_mem' := fun {x} hx y hy => by rw [sympForm_neg_left, hx y hy, neg_zero]

@[simp]
lemma mem_sympOrth {p n : ℕ} (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)))
    (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    x ∈ sympOrth H ↔ ∀ y ∈ H, sympForm x y = 0 := Iff.rfl

/-- Dot-product orthogonal `D^⊥ = {k | ∀ a ∈ D, a · k = 0}` of a subgroup `D ≤ V`. -/
def dotOrth {p n : ℕ} (D : AddSubgroup (Fin n → ZMod p)) : AddSubgroup (Fin n → ZMod p) where
  carrier := {k | ∀ a ∈ D, dotV a k = 0}
  zero_mem' := fun a _ => dotV_zero_right a
  add_mem' := fun {k₁ k₂} h₁ h₂ a ha => by rw [dotV_add_right, h₁ a ha, h₂ a ha, add_zero]
  neg_mem' := fun {k} hk a ha => by rw [dotV_neg_right, hk a ha, neg_zero]

@[simp]
lemma mem_dotOrth {p n : ℕ} (D : AddSubgroup (Fin n → ZMod p)) (k : Fin n → ZMod p) :
    k ∈ dotOrth D ↔ ∀ a ∈ D, dotV a k = 0 := Iff.rfl

/-- Separation lemma for a `ZMod p`-submodule: any element outside `S` is separated by a linear
    functional vanishing on `S`. -/
lemma exists_linear_sep {p : ℕ} [Fact (Nat.Prime p)] {M : Type*} [AddCommGroup M]
    [Module (ZMod p) M] (S : Submodule (ZMod p) M) {y : M} (hy : y ∉ S) :
    ∃ φ : M →ₗ[ZMod p] ZMod p, (∀ s ∈ S, φ s = 0) ∧ φ y ≠ 0 := by
  obtain ⟨C, hSC⟩ := Submodule.exists_isCompl S
  let pC : M →ₗ[ZMod p] C := Submodule.projectionOnto C S hSC.symm
  have hcy : pC y ≠ 0 := by
    intro h0
    have hy_sup : y ∈ S ⊔ C := by rw [hSC.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hy_sup with ⟨s, hs, c, hc, rfl⟩
    have hps : pC s = 0 := Submodule.projectionOnto_apply_right hSC.symm ⟨s, hs⟩
    have hpc : pC c = ⟨c, hc⟩ := Submodule.projectionOnto_apply_left hSC.symm ⟨c, hc⟩
    rw [map_add, hps, zero_add, hpc] at h0
    have hc0 : c = 0 := congrArg Subtype.val h0
    rw [hc0, add_zero] at hy
    exact hy hs
  let L : Submodule (ZMod p) C := Submodule.span (ZMod p) {pC y}
  obtain ⟨C', hLC'⟩ := Submodule.exists_isCompl L
  let pL : C →ₗ[ZMod p] L := Submodule.projectionOnto L C' hLC'
  -- Coordinate functional on the 1-dimensional space L spanned by `pC y ≠ 0`.
  have hcoord : ∀ v : L, ∃! c : ZMod p, c • pC y = v.1 := by
    intro v
    rcases Submodule.mem_span_singleton.mp v.2 with ⟨c, hc⟩
    refine ⟨c, hc, fun c' hc' => ?_⟩
    have hsub : (c' - c) • pC y = 0 := by rw [sub_smul, hc', hc, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hcy
  choose coord hcoord_eq hcoord_uniq using hcoord
  let fL : L →ₗ[ZMod p] ZMod p :=
    { toFun := coord
      map_add' := fun u v => by
        symm
        apply hcoord_uniq (u + v)
        rw [add_smul, hcoord_eq u, hcoord_eq v]; rfl
      map_smul' := fun r u => by
        symm
        apply hcoord_uniq (r • u)
        simp only [RingHom.id_apply, smul_eq_mul, mul_smul, hcoord_eq u]; rfl }
  refine ⟨fL.comp (pL.comp pC), ?_, ?_⟩
  · intro s hs
    have hps : pC s = 0 := Submodule.projectionOnto_apply_right hSC.symm ⟨s, hs⟩
    simp [hps]
  · have hmemL : pC y ∈ L := Submodule.subset_span (Set.mem_singleton _)
    have hpL : pL (pC y) = ⟨pC y, hmemL⟩ :=
      Submodule.projectionOnto_apply_left hLC' ⟨pC y, hmemL⟩
    have hval : coord ⟨pC y, hmemL⟩ = 1 := by
      symm
      apply hcoord_uniq ⟨pC y, hmemL⟩
      simp
    change fL (pL (pC y)) ≠ 0
    rw [hpL]
    change coord ⟨pC y, hmemL⟩ ≠ 0
    rw [hval]
    exact one_ne_zero

/-- Double symplectic orthogonal identity `(H^⊥)^⊥ = H`. -/
lemma sympOrth_sympOrth {p n : ℕ} [Fact (Nat.Prime p)]
    (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p))) :
    sympOrth (sympOrth H) = H := by
  ext y
  constructor
  · intro hy
    by_contra hyH
    obtain ⟨φ, hφ0, hφy⟩ := exists_linear_sep (addSubgroupToSubmodule (p := p) H) hyH
    obtain ⟨z, hz⟩ := exists_sympForm_repr φ
    have hzOrth : z ∈ sympOrth H := fun s hs => by rw [hz s, hφ0 s hs]
    have h0 : sympForm y z = 0 := hy z hzOrth
    have h1 : sympForm z y = 0 := by rw [sympForm_skew, h0, neg_zero]
    rw [hz y] at h1
    exact hφy h1
  · intro hy z hz
    rw [sympForm_skew, hz y hy, neg_zero]

/-- Indicator expansion of a subgroup `H ≤ V × V` in symplectic characters over `H^⊥`. -/
lemma sum_sympOrth_charP {p n : ℕ} [Fact (Nat.Prime p)]
    (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)))
    (y : (Fin n → ZMod p) × (Fin n → ZMod p)) [Decidable (y ∈ H)] :
    ∑ x ∈ subgroupFinset (sympOrth H), charP p (sympForm x y) =
      if y ∈ H then (Nat.card ↥(sympOrth H) : ℂ) else 0 := by
  classical
  have : Fintype ↥(sympOrth H) := Fintype.ofFinite _
  let φ : ↥(sympOrth H) →+ ZMod p :=
    { toFun := fun x => sympForm x.1 y
      map_zero' := sympForm_zero_left y
      map_add' := fun x₁ x₂ => sympForm_add_left x₁.1 x₂.1 y }
  have hsum_sub : ∑ x ∈ subgroupFinset (sympOrth H), charP p (sympForm x y) =
      ∑ x : ↥(sympOrth H), charP p (φ x) := by
    refine Finset.sum_bij (fun x hx => ⟨x, (mem_subgroupFinset _ x).mp hx⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
    · intro x _; exact ⟨x.1, (mem_subgroupFinset _ x.1).mpr x.2, rfl⟩
    · intro _ _; rfl
  rw [hsum_sub, sum_charP_hom p φ]
  have hiff : (∀ x : ↥(sympOrth H), φ x = 0) ↔ y ∈ H := by
    conv_rhs => rw [← sympOrth_sympOrth H]
    constructor
    · intro hx z hz
      have hz0 : sympForm z y = 0 := hx ⟨z, hz⟩
      rw [sympForm_skew, hz0, neg_zero]
    · intro hy ⟨z, hz⟩
      change sympForm z y = 0
      rw [sympForm_skew, hy z hz, neg_zero]
  rw [if_congr hiff rfl rfl, Nat.card_eq_fintype_card]

end VectorSpaceSetup

/-! ## Discrete Derivatives, Fourier Transform, `U^3` Weights, and Self-Duality -/

section U3Fourier

/-- Discrete multiplicative derivative `Delta_a f(x) = f(x + a) * conj(f(x))`. -/
def deriv {p n : ℕ} (f : (Fin n → ZMod p) → ℂ) (a x : Fin n → ZMod p) : ℂ :=
  f (x + a) * star (f x)

/-- Discrete Fourier coefficient `widehat{g}(k) = N^{-1} ∑_x g(x) e_p(-k · x)`. -/
noncomputable def fourierHat {p n : ℕ} [NeZero p]
    (g : (Fin n → ZMod p) → ℂ) (k : Fin n → ZMod p) : ℂ :=
  (Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ *
    ∑ x : Fin n → ZMod p, g x * charP p (-dotV k x)

/-- Gowers `U^3` phase-space weight `w(a, k) = |widehat{Delta_a f}(k)|^2`. -/
noncomputable def u3Weight {p n : ℕ} [NeZero p]
    (f : (Fin n → ZMod p) → ℂ) (z : (Fin n → ZMod p) × (Fin n → ZMod p)) : ℝ :=
  ‖fourierHat (deriv f z.1) z.2‖ ^ 2

/-- Gowers `U^3` norm to the 8th power: `N^{-1} ∑_{z ∈ V^2} w(z)^2`. -/
noncomputable def u3Norm8 {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ) : ℝ :=
  (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ *
    ∑ z : (Fin n → ZMod p) × (Fin n → ZMod p), (u3Weight f z) ^ 2

/-- Standard Gowers `U^3` cube average `E_{x, h_1, h_2, h_3} prod_{w in {0,1}^3} C^{|w|} f(x + w·h)`. -/
noncomputable def u3CubeAvg {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ) : ℂ :=
  ((Fintype.card (Fin n → ZMod p) : ℂ) ^ 4)⁻¹ *
    ∑ x : Fin n → ZMod p, ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p, ∑ h₃ : Fin n → ZMod p,
      f x * star (f (x + h₁)) * star (f (x + h₂)) * star (f (x + h₃)) *
      f (x + h₁ + h₂) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * star (f (x + h₁ + h₂ + h₃))

lemma card_vec_pos (p n : ℕ) [NeZero p] : 0 < Fintype.card (Fin n → ZMod p) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) n

lemma card_vec_ne_zero_complex (p n : ℕ) [NeZero p] :
    (Fintype.card (Fin n → ZMod p) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (ne_of_gt (card_vec_pos p n))

lemma card_vec_pos_real (p n : ℕ) [NeZero p] :
    (0 : ℝ) < (Fintype.card (Fin n → ZMod p) : ℝ) :=
  Nat.cast_pos.mpr (card_vec_pos p n)

/-- Fourier inversion formula: `g(x) = ∑_k widehat{g}(k) e_p(k · x)`. -/
lemma fourier_inversion {p n : ℕ} [NeZero p]
    (g : (Fin n → ZMod p) → ℂ) (x : Fin n → ZMod p) :
    ∑ k : Fin n → ZMod p, fourierHat g k * charP p (dotV k x) = g x := by
  set N : ℂ := (Fintype.card (Fin n → ZMod p) : ℂ)
  have hN : N ≠ 0 := card_vec_ne_zero_complex p n
  unfold fourierHat
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin n → ZMod p,
      ∑ k : Fin n → ZMod p, g y * charP p (-dotV k y) * charP p (dotV k x) =
        if y = x then g x * N else 0 := by
    intro y
    have hrew : ∀ k : Fin n → ZMod p,
        g y * charP p (-dotV k y) * charP p (dotV k x) =
          g y * charP p (dotV (x - y) k) := by
      intro k
      rw [mul_assoc, ← charP_add]
      congr 2
      rw [dotV_sub_left, dotV_comm x k, dotV_comm y k]
      ring
    simp_rw [hrew, ← Finset.mul_sum, sum_charP_dotV]
    by_cases hyx : y = x
    · subst hyx; simp [N]
    · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
      simp [hyx, hne]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp only [Finset.mem_univ, ↓reduceIte]
  change N⁻¹ * (g x * N) = g x
  field_simp [hN]

/-- Complex Parseval identity: `∑_k ‖widehat{g}(k)‖^2 = N^{-1} ∑_x ‖g(x)‖^2`. -/
lemma parseval_complex {p n : ℕ} [NeZero p] (g : (Fin n → ZMod p) → ℂ) :
    (∑ k : Fin n → ZMod p, (‖fourierHat g k‖ ^ 2 : ℂ)) =
      (Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ *
        ∑ x : Fin n → ZMod p, (‖g x‖ ^ 2 : ℂ) := by
  set N : ℂ := (Fintype.card (Fin n → ZMod p) : ℂ)
  have hN : N ≠ 0 := card_vec_ne_zero_complex p n
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
    have := (complex_mul_star_self z).symm
    push_cast at this
    exact this
  simp_rw [hnorm_sq]
  unfold fourierHat
  have hstar_N : star (N⁻¹) = N⁻¹ := by
    simp only [N, star_inv₀, Complex.star_def, map_natCast]
  have hterm : ∀ k : Fin n → ZMod p,
      (N⁻¹ * ∑ x, g x * charP p (-dotV k x)) * star (N⁻¹ * ∑ y, g y * charP p (-dotV k y)) =
        (N⁻¹ * N⁻¹) * ∑ x, ∑ y, g x * star (g y) * charP p (dotV (y - x) k) := by
    intro k
    rw [star_mul', hstar_N, star_sum]
    have hmul : (∑ x, g x * charP p (-dotV k x)) * (∑ y, star (g y * charP p (-dotV k y))) =
        ∑ x, ∑ y, g x * star (g y) * charP p (dotV (y - x) k) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      rw [star_mul', star_charP, neg_neg]
      have hch : charP p (-dotV k x) * charP p (dotV k y) = charP p (dotV (y - x) k) := by
        rw [← charP_add, dotV_sub_left, dotV_comm y k, dotV_comm x k]
        ring_nf
      calc (g x * charP p (-dotV k x)) * (star (g y) * charP p (dotV k y))
          = (g x * star (g y)) * (charP p (-dotV k x) * charP p (dotV k y)) := by ring
        _ = g x * star (g y) * charP p (dotV (y - x) k) := by rw [hch]
    rw [show (N⁻¹ * ∑ x, g x * charP p (-dotV k x)) *
        (N⁻¹ * ∑ y, star (g y * charP p (-dotV k y))) =
        (N⁻¹ * N⁻¹) * ((∑ x, g x * charP p (-dotV k x)) *
        (∑ y, star (g y * charP p (-dotV k y)))) by ring, hmul]
  change ∑ k, (N⁻¹ * ∑ x, g x * charP p (-dotV k x)) *
      star (N⁻¹ * ∑ y, g y * charP p (-dotV k y)) = N⁻¹ * ∑ x, g x * star (g x)
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∑ x : Fin n → ZMod p, ∑ k : Fin n → ZMod p,
        ∑ y : Fin n → ZMod p, g x * star (g y) * charP p (dotV (y - x) k) =
      ∑ x : Fin n → ZMod p, g x * star (g x) * N := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    have hinner : ∀ y : Fin n → ZMod p,
        ∑ k : Fin n → ZMod p, g x * star (g y) * charP p (dotV (y - x) k) =
          if y = x then g x * star (g x) * N else 0 := by
      intro y
      rw [← Finset.mul_sum, sum_charP_dotV]
      by_cases hyx : y = x
      · subst hyx; simp [N]
      · have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
        simp [hyx, hne]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ x]
    simp
  rw [hswap, ← Finset.sum_mul]
  field_simp [hN]

/-- Real Parseval identity: `∑_k ‖widehat{g}(k)‖^2 = N^{-1} ∑_x ‖g(x)‖^2`. -/
lemma parseval {p n : ℕ} [NeZero p] (g : (Fin n → ZMod p) → ℂ) :
    ∑ k : Fin n → ZMod p, ‖fourierHat g k‖ ^ 2 =
      (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ * ∑ x : Fin n → ZMod p, ‖g x‖ ^ 2 := by
  have h := parseval_complex g
  exact Complex.ofReal_inj.mp (by push_cast; exact h)

/-- Parseval slice bound for `u3Weight`: when `|f(x)| ≤ 1`, `∑_k w(a, k) ≤ 1`. -/
lemma sum_u3Weight_slice_le_one {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (a : Fin n → ZMod p) :
    ∑ k : Fin n → ZMod p, u3Weight f (a, k) ≤ 1 := by
  unfold u3Weight
  rw [parseval (deriv f a)]
  have hNpos : (0 : ℝ) < (Fintype.card (Fin n → ZMod p) : ℝ) := card_vec_pos_real p n
  have hsum_le : ∑ x : Fin n → ZMod p, ‖deriv f a x‖ ^ 2 ≤
      (Fintype.card (Fin n → ZMod p) : ℝ) := by
    calc ∑ x : Fin n → ZMod p, ‖deriv f a x‖ ^ 2
        ≤ ∑ _x : Fin n → ZMod p, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          unfold deriv
          rw [norm_mul, norm_star]
          have h0 : 0 ≤ ‖f (x + a)‖ * ‖f x‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
          have h1 : ‖f (x + a)‖ * ‖f x‖ ≤ 1 := by
            have := mul_le_mul (hf (x + a)) (hf x) (norm_nonneg _) zero_le_one
            linarith
          nlinarith
      _ = (Fintype.card (Fin n → ZMod p) : ℝ) := by simp
  calc (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ * ∑ x, ‖deriv f a x‖ ^ 2
      ≤ (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ * (Fintype.card (Fin n → ZMod p) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hNpos))
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hNpos)

lemma u3Weight_nonneg {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) : 0 ≤ u3Weight f z :=
  sq_nonneg _

lemma u3Weight_le_one {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    u3Weight f z ≤ 1 := by
  have h := Finset.single_le_sum (fun k _ => u3Weight_nonneg f (z.1, k)) (Finset.mem_univ z.2)
  exact h.trans (sum_u3Weight_slice_le_one f hf z.1)

lemma sum_u3Weight_le_card {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ z : (Fin n → ZMod p) × (Fin n → ZMod p), u3Weight f z ≤
      (Fintype.card (Fin n → ZMod p) : ℝ) := by
  rw [Fintype.sum_prod_type]
  calc ∑ a : Fin n → ZMod p, ∑ k : Fin n → ZMod p, u3Weight f (a, k)
      ≤ ∑ _a : Fin n → ZMod p, (1 : ℝ) :=
        Finset.sum_le_sum (fun a _ => sum_u3Weight_slice_le_one f hf a)
    _ = (Fintype.card (Fin n → ZMod p) : ℝ) := by simp

/-- Symmetry `w(-z) = w(z)` of Gowers `U^3` weights. -/
lemma u3Weight_neg {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    u3Weight f (-z) = u3Weight f z := by
  rcases z with ⟨a, k⟩
  unfold u3Weight
  have hhat : fourierHat (deriv f (-a)) (-k) =
      charP p (dotV k a) * star (fourierHat (deriv f a) k) := by
    set N : ℂ := (Fintype.card (Fin n → ZMod p) : ℂ)
    have hstarN : star (N⁻¹) = N⁻¹ := by
      simp only [N, star_inv₀, Complex.star_def, map_natCast]
    unfold fourierHat deriv
    change N⁻¹ * ∑ x, f (x + -a) * star (f x) * charP p (-dotV (-k) x) =
      charP p (dotV k a) * star (N⁻¹ * ∑ y, f (y + a) * star (f y) * charP p (-dotV k y))
    rw [star_mul', hstarN, star_sum]
    have hshift : ∑ x : Fin n → ZMod p, f (x + -a) * star (f x) * charP p (-dotV (-k) x) =
        charP p (dotV k a) *
          ∑ y : Fin n → ZMod p, star (f (y + a) * star (f y) * charP p (-dotV k y)) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (-a)) _ _ (fun x => ?_)
      change f (x + -a) * star (f x) * charP p (-dotV (-k) x) =
        charP p (dotV k a) * star (f (x + -a + a) * star (f (x + -a)) * charP p (-dotV k (x + -a)))
      rw [neg_add_cancel_right]
      rw [star_mul', star_mul', star_star, star_charP, neg_neg, dotV_neg_left, neg_neg]
      have hch : charP p (dotV k x) = charP p (dotV k a) * charP p (dotV k (x + -a)) := by
        rw [← charP_add, ← dotV_add_right]
        congr 2; abel
      rw [hch]
      ring
    rw [hshift]
    ring
  change ‖fourierHat (deriv f (-a)) (-k)‖ ^ 2 = ‖fourierHat (deriv f a) k‖ ^ 2
  rw [hhat, norm_mul, norm_charP, one_mul, norm_star]

/-- Expansion of `(u3Weight f (a, k) : ℂ)` as a double sum over `V × V`. -/
lemma u3Weight_complex_expand {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (a k : Fin n → ZMod p) :
    (u3Weight f (a, k) : ℂ) =
      ((Fintype.card (Fin n → ZMod p) : ℂ) ^ 2)⁻¹ *
        ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p,
          deriv f a x * star (deriv f a y) * charP p (dotV k (y - x)) := by
  set N : ℂ := (Fintype.card (Fin n → ZMod p) : ℂ)
  have hstarN : star (N⁻¹) = N⁻¹ := by
    simp only [N, star_inv₀, Complex.star_def, map_natCast]
  unfold u3Weight
  dsimp only
  rw [← complex_mul_star_self]
  unfold fourierHat
  change (N⁻¹ * ∑ x, deriv f a x * charP p (-dotV k x)) *
      star (N⁻¹ * ∑ y, deriv f a y * charP p (-dotV k y)) =
    (N ^ 2)⁻¹ * ∑ x, ∑ y, deriv f a x * star (deriv f a y) * charP p (dotV k (y - x))
  rw [star_mul', hstarN, star_sum]
  have hprod : (∑ x, deriv f a x * charP p (-dotV k x)) *
        (∑ y, star (deriv f a y * charP p (-dotV k y))) =
      ∑ x, ∑ y, deriv f a x * star (deriv f a y) * charP p (dotV k (y - x)) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [star_mul', star_charP, neg_neg]
    have hch : charP p (-dotV k x) * charP p (dotV k y) = charP p (dotV k (y - x)) := by
      rw [← charP_add, dotV_sub_right]; ring_nf
    calc (deriv f a x * charP p (-dotV k x)) * (star (deriv f a y) * charP p (dotV k y))
        = (deriv f a x * star (deriv f a y)) * (charP p (-dotV k x) * charP p (dotV k y)) := by ring
      _ = deriv f a x * star (deriv f a y) * charP p (dotV k (y - x)) := by rw [hch]
  rw [show (N⁻¹ * ∑ x, deriv f a x * charP p (-dotV k x)) *
      (N⁻¹ * ∑ y, star (deriv f a y * charP p (-dotV k y))) =
      (N ^ 2)⁻¹ * ((∑ x, deriv f a x * charP p (-dotV k x)) *
      (∑ y, star (deriv f a y * charP p (-dotV k y)))) by ring]
  rw [hprod]

/-- Equivalence between `u3Norm8` and the standard Gowers `U^3` cube average `u3CubeAvg`. -/
theorem u3Norm8_eq_u3CubeAvg {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ) :
    (u3Norm8 f : ℂ) = u3CubeAvg f := by
  set N : ℂ := (Fintype.card (Fin n → ZMod p) : ℂ)
  have hN : N ≠ 0 := card_vec_ne_zero_complex p n
  -- First compute ∑_k w(h₁, k)^2 for a fixed h₁.
  have hslice : ∀ h₁ : Fin n → ZMod p,
      ∑ k : Fin n → ZMod p, ((u3Weight f (h₁, k) : ℂ) ^ 2) =
        (N ^ 3)⁻¹ * ∑ x : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p, ∑ h₃ : Fin n → ZMod p,
          deriv f h₁ x * star (deriv f h₁ (x + h₂)) *
          deriv f h₁ (x + h₂ + h₃) * star (deriv f h₁ (x + h₃)) := by
    intro h₁
    have hterm : ∀ k : Fin n → ZMod p,
        (u3Weight f (h₁, k) : ℂ) ^ 2 =
          (N ^ 4)⁻¹ * ∑ x, ∑ y, ∑ u, ∑ v,
            deriv f h₁ x * star (deriv f h₁ y) * deriv f h₁ u * star (deriv f h₁ v) *
              charP p (dotV (y - x + v - u) k) := by
      intro k
      rw [sq, u3Weight_complex_expand f h₁ k]
      have hmul : (∑ x, ∑ y, deriv f h₁ x * star (deriv f h₁ y) * charP p (dotV k (y - x))) *
          (∑ u, ∑ v, deriv f h₁ u * star (deriv f h₁ v) * charP p (dotV k (v - u))) =
          ∑ x, ∑ y, ∑ u, ∑ v,
            deriv f h₁ x * star (deriv f h₁ y) * deriv f h₁ u * star (deriv f h₁ v) *
              charP p (dotV (y - x + v - u) k) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ =>
          Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))))
        have hch : charP p (dotV k (y - x)) * charP p (dotV k (v - u)) =
            charP p (dotV (y - x + v - u) k) := by
          rw [← charP_add, ← dotV_add_right, dotV_comm]
          congr 2; abel
        calc deriv f h₁ x * star (deriv f h₁ y) * charP p (dotV k (y - x)) *
              (deriv f h₁ u * star (deriv f h₁ v) * charP p (dotV k (v - u)))
            = deriv f h₁ x * star (deriv f h₁ y) * deriv f h₁ u * star (deriv f h₁ v) *
                (charP p (dotV k (y - x)) * charP p (dotV k (v - u))) := by ring
          _ = _ := by rw [hch]
      calc (N ^ 2)⁻¹ * (∑ x, ∑ y, deriv f h₁ x * star (deriv f h₁ y) * charP p (dotV k (y - x))) *
            ((N ^ 2)⁻¹ * (∑ u, ∑ v, deriv f h₁ u * star (deriv f h₁ v) * charP p (dotV k (v - u))))
          = (N ^ 4)⁻¹ * ((∑ x, ∑ y, deriv f h₁ x * star (deriv f h₁ y) * charP p (dotV k (y - x))) *
            (∑ u, ∑ v, deriv f h₁ u * star (deriv f h₁ v) * charP p (dotV k (v - u)))) := by ring
        _ = _ := by rw [hmul]
    simp_rw [hterm, ← Finset.mul_sum]
    -- Move ∑_k inside all four sums.
    have hswap : ∑ k, ∑ x, ∑ y, ∑ u, ∑ v,
          deriv f h₁ x * star (deriv f h₁ y) * deriv f h₁ u * star (deriv f h₁ v) *
            charP p (dotV (y - x + v - u) k) =
        ∑ x, ∑ y, ∑ v, ∑ u,
          deriv f h₁ x * star (deriv f h₁ y) * deriv f h₁ u * star (deriv f h₁ v) *
            (if y - x + v - u = 0 then N else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.sum_comm]
      have hcomm2 : ∑ u, ∑ k, ∑ v,
            deriv f h₁ x * star (deriv f h₁ y) * deriv f h₁ u * star (deriv f h₁ v) *
              charP p (dotV (y - x + v - u) k) =
          ∑ v, ∑ u, ∑ k,
            deriv f h₁ x * star (deriv f h₁ y) * deriv f h₁ u * star (deriv f h₁ v) *
              charP p (dotV (y - x + v - u) k) := by
        have h1 : ∀ u, ∑ k, ∑ v,
              deriv f h₁ x * star (deriv f h₁ y) * deriv f h₁ u * star (deriv f h₁ v) *
                charP p (dotV (y - x + v - u) k) =
            ∑ v, ∑ k,
              deriv f h₁ x * star (deriv f h₁ y) * deriv f h₁ u * star (deriv f h₁ v) *
                charP p (dotV (y - x + v - u) k) := fun _ => Finset.sum_comm
        simp_rw [h1]
        exact Finset.sum_comm
      rw [hcomm2]
      refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
      rw [← Finset.mul_sum, sum_charP_dotV]
    rw [hswap]
    have hcollapse : ∑ x, ∑ y, ∑ v, ∑ u,
          deriv f h₁ x * star (deriv f h₁ y) * deriv f h₁ u * star (deriv f h₁ v) *
            (if y - x + v - u = 0 then N else 0) =
        N * ∑ x, ∑ h₂, ∑ h₃,
          deriv f h₁ x * star (deriv f h₁ (x + h₂)) *
            deriv f h₁ (x + h₂ + h₃) * star (deriv f h₁ (x + h₃)) := by
      have hu : ∀ x y v, ∑ u,
            deriv f h₁ x * star (deriv f h₁ y) * deriv f h₁ u * star (deriv f h₁ v) *
              (if y - x + v - u = 0 then N else 0) =
          N * (deriv f h₁ x * star (deriv f h₁ y) *
            deriv f h₁ (y - x + v) * star (deriv f h₁ v)) := by
        intro x y v
        have hite : ∀ u, deriv f h₁ x * star (deriv f h₁ y) * deriv f h₁ u * star (deriv f h₁ v) *
              (if y - x + v - u = 0 then N else 0) =
            if u = y - x + v then
              N * (deriv f h₁ x * star (deriv f h₁ y) * deriv f h₁ u * star (deriv f h₁ v))
            else 0 := by
          intro u
          by_cases h : u = y - x + v
          · subst h; simp; ring
          · have hne : y - x + v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
            simp [h, hne]
        simp_rw [hite]
        rw [Finset.sum_ite_eq' Finset.univ (y - x + v)]
        simp
      simp_rw [hu, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      refine Fintype.sum_equiv (Equiv.subRight x) _ _ (fun y => ?_)
      refine Fintype.sum_equiv (Equiv.subRight x) _ _ (fun v => ?_)
      simp only [Equiv.subRight_apply]
      have h1 : x + (y - x) = y := by abel
      have h2 : x + (v - x) = v := by abel
      have h3 : y + (v - x) = y - x + v := by abel
      rw [h1, h2, h3]
    rw [hcollapse]
    field_simp [hN]
  -- Now sum over h₁, multiply by N⁻¹, and take conjugate (since u3Norm8 is real).
  have hreal_eq : (u3Norm8 f : ℂ) = star (u3Norm8 f : ℂ) := by simp
  rw [hreal_eq]
  have hu3_eq : (u3Norm8 f : ℂ) =
      (N ^ 4)⁻¹ * ∑ x, ∑ h₁, ∑ h₂, ∑ h₃,
        star (f x) * f (x + h₁) * f (x + h₂) * f (x + h₃) *
        star (f (x + h₁ + h₂)) * star (f (x + h₁ + h₃)) *
        star (f (x + h₂ + h₃)) * f (x + h₁ + h₂ + h₃) := by
    unfold u3Norm8
    push_cast
    rw [Fintype.sum_prod_type]
    simp_rw [hslice, ← Finset.mul_sum]
    have hcoeff : N⁻¹ * (N ^ 3)⁻¹ = (N ^ 4)⁻¹ := by field_simp [hN]
    rw [← mul_assoc, hcoeff]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun h₁ _ =>
      Finset.sum_congr rfl (fun h₂ _ => Finset.sum_congr rfl (fun h₃ _ => ?_))))
    unfold deriv
    simp only [star_mul', star_star]
    have h12 : x + h₂ + h₁ = x + h₁ + h₂ := by abel
    have h13 : x + h₃ + h₁ = x + h₁ + h₃ := by abel
    have h123 : x + h₂ + h₃ + h₁ = x + h₁ + h₂ + h₃ := by abel
    rw [h12, h13, h123]
    ring
  rw [hu3_eq]
  unfold u3CubeAvg
  rw [star_mul']
  have hstarN4 : star ((N ^ 4)⁻¹) = (N ^ 4)⁻¹ := by
    simp only [N, star_inv₀, star_pow, Complex.star_def, map_natCast]
  rw [hstarN4]
  refine congrArg ((N ^ 4)⁻¹ * ·) ?_
  simp only [star_sum, star_mul', star_star]

/-- Symplectic self-duality identity (eq. 7.1):
    `∑_{y ∈ V^2} w(y) e_p([x, y]) = N w(x)`. -/
theorem u3Weight_symp_self_dual {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    ∑ y : (Fin n → ZMod p) × (Fin n → ZMod p), (u3Weight f y : ℂ) * charP p (sympForm x y) =
      (Fintype.card (Fin n → ZMod p) : ℂ) * (u3Weight f x : ℂ) := by
  rcases x with ⟨a, k⟩
  set N : ℂ := (Fintype.card (Fin n → ZMod p) : ℂ)
  have hN : N ≠ 0 := card_vec_ne_zero_complex p n
  rw [Fintype.sum_prod_type]
  have hterm : ∀ b l : Fin n → ZMod p,
      (u3Weight f (b, l) : ℂ) * charP p (sympForm (a, k) (b, l)) =
        (N ^ 2)⁻¹ * ∑ u : Fin n → ZMod p, ∑ u' : Fin n → ZMod p,
          deriv f b u * star (deriv f b u') * charP p (-dotV k b) *
            charP p (dotV (a - (u - u')) l) := by
    intro b l
    rw [u3Weight_complex_expand f b l, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u' _ => ?_)
    unfold sympForm
    have hch : charP p (dotV l (u' - u)) * charP p (dotV a l - dotV k b) =
        charP p (-dotV k b) * charP p (dotV (a - (u - u')) l) := by
      rw [← charP_add, ← charP_add]
      congr 1
      rw [dotV_sub_right, dotV_sub_left, dotV_sub_left, dotV_comm l u', dotV_comm l u]
      ring
    calc deriv f b u * star (deriv f b u') * charP p (dotV l (u' - u)) *
          charP p (dotV a l - dotV k b)
        = deriv f b u * star (deriv f b u') *
          (charP p (dotV l (u' - u)) * charP p (dotV a l - dotV k b)) := by ring
      _ = deriv f b u * star (deriv f b u') *
          (charP p (-dotV k b) * charP p (dotV (a - (u - u')) l)) := by rw [hch]
      _ = _ := by ring
  simp_rw [hterm, ← Finset.mul_sum]
  -- For each b, sum over l to force u - u' = a, i.e. u = u' + a.
  have hinner_b : ∀ b : Fin n → ZMod p,
      ∑ l : Fin n → ZMod p, ∑ u : Fin n → ZMod p, ∑ u' : Fin n → ZMod p,
          deriv f b u * star (deriv f b u') * charP p (-dotV k b) *
            charP p (dotV (a - (u - u')) l) =
        N * ∑ u' : Fin n → ZMod p,
          deriv f b (u' + a) * star (deriv f b u') * charP p (-dotV k b) := by
    intro b
    rw [Finset.sum_comm]
    have hswap : ∑ u : Fin n → ZMod p, ∑ l : Fin n → ZMod p, ∑ u' : Fin n → ZMod p,
          deriv f b u * star (deriv f b u') * charP p (-dotV k b) *
            charP p (dotV (a - (u - u')) l) =
        ∑ u' : Fin n → ZMod p, ∑ u : Fin n → ZMod p, ∑ l : Fin n → ZMod p,
          deriv f b u * star (deriv f b u') * charP p (-dotV k b) *
            charP p (dotV (a - (u - u')) l) := by
      have h1 : ∀ u, ∑ l, ∑ u',
            deriv f b u * star (deriv f b u') * charP p (-dotV k b) *
              charP p (dotV (a - (u - u')) l) =
          ∑ u', ∑ l,
            deriv f b u * star (deriv f b u') * charP p (-dotV k b) *
              charP p (dotV (a - (u - u')) l) := fun _ => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u' _ => ?_)
    have hl : ∀ u : Fin n → ZMod p,
        ∑ l : Fin n → ZMod p,
          deriv f b u * star (deriv f b u') * charP p (-dotV k b) *
            charP p (dotV (a - (u - u')) l) =
        if u = u' + a then
          N * (deriv f b u * star (deriv f b u') * charP p (-dotV k b))
        else 0 := by
      intro u
      rw [← Finset.mul_sum, sum_charP_dotV]
      by_cases hu : u = u' + a
      · subst hu
        simp [N]; ring
      · have hne : a - (u - u') ≠ 0 := by
          intro h0
          apply hu
          have h1 : a = u - u' := sub_eq_zero.mp h0
          rw [h1]; abel
        simp [hu, hne]
    simp_rw [hl]
    rw [Finset.sum_ite_eq' Finset.univ (u' + a)]
    simp
  simp_rw [hinner_b, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  -- Now reindex (u', b) via y = u', x = u' + b (so b = x - y).
  have hreindex : ∑ u' : Fin n → ZMod p, ∑ b : Fin n → ZMod p,
        deriv f b (u' + a) * star (deriv f b u') * charP p (-dotV k b) =
      ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p,
        deriv f a x * star (deriv f a y) * charP p (dotV k (y - x)) := by
    trans ∑ y : Fin n → ZMod p, ∑ x : Fin n → ZMod p,
        deriv f a x * star (deriv f a y) * charP p (dotV k (y - x))
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      refine Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun b => ?_)
      change deriv f b (y + a) * star (deriv f b y) * charP p (-dotV k b) =
        deriv f a (y + b) * star (deriv f a y) * charP p (dotV k (y - (y + b)))
      unfold deriv
      simp only [star_mul', star_star]
      have h1 : y + a + b = y + b + a := by abel
      have h2 : -dotV k b = dotV k (y - (y + b)) := by
        rw [dotV_sub_right, dotV_add_right]
        ring
      rw [h1, h2]
      ring
    · exact Finset.sum_comm
  rw [hreindex, u3Weight_complex_expand f a k]
  change (N ^ 2)⁻¹ * (N * _) = N * ((N ^ 2)⁻¹ * _)
  field_simp [hN]

/-- The `U^3` subprobability `P(z) = w(z) / N` on `V × V` when `u3Norm8 f > 0`. -/
noncomputable def u3SubLaw {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f) :
    SubLaw ((Fin n → ZMod p) × (Fin n → ZMod p)) where
  p := fun z => u3Weight f z / (Fintype.card (Fin n → ZMod p) : ℝ)
  nonneg := fun z => div_nonneg (u3Weight_nonneg f z) (le_of_lt (card_vec_pos_real p n))
  mass_pos := by
    have hNpos : (0 : ℝ) < (Fintype.card (Fin n → ZMod p) : ℝ) := card_vec_pos_real p n
    rw [← Finset.sum_div]
    refine div_pos ?_ hNpos
    have hsum_sq_pos : 0 < ∑ z : (Fin n → ZMod p) × (Fin n → ZMod p), (u3Weight f z) ^ 2 := by
      unfold u3Norm8 at hpos
      have := mul_pos_iff.mp hpos
      rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exfalso; linarith [inv_pos.mpr hNpos]
    have hle : ∑ z, (u3Weight f z) ^ 2 ≤ ∑ z, u3Weight f z :=
      Finset.sum_le_sum (fun z _ => by
        nlinarith [u3Weight_nonneg f z, u3Weight_le_one f hf z])
    linarith
  mass_le_one := by
    have hNpos : (0 : ℝ) < (Fintype.card (Fin n → ZMod p) : ℝ) := card_vec_pos_real p n
    rw [← Finset.sum_div, div_le_one hNpos]
    exact sum_u3Weight_le_card f hf

/-- Subgroup mass `P(H) = cosetMass P H 0 = ∑_{h ∈ H} P(h)`. -/
noncomputable def subgroupMass {G : Type*} [AddCommGroup G] [Fintype G]
    (P : SubLaw G) (H : AddSubgroup G) : ℝ :=
  cosetMass P H 0

lemma subgroupMass_eq_sum {G : Type*} [AddCommGroup G] [Fintype G]
    (P : SubLaw G) (H : AddSubgroup G) :
    subgroupMass P H = ∑ h ∈ subgroupFinset H, P.p h := by
  unfold subgroupMass cosetMass
  simp

/-- Symplectic Poisson identity for any coset `t + H` of `H ≤ V × V`:
    `|H^⊥| ∑_{h ∈ H} w(t + h) = N ∑_{x ∈ H^⊥} e_p(-[x, t]) w(x)`. -/
lemma sum_u3Weight_coset_eq_orth {p n : ℕ} [Fact (Nat.Prime p)]
    (f : (Fin n → ZMod p) → ℂ)
    (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)))
    (t : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    (Nat.card ↥(sympOrth H) : ℂ) *
        ∑ h ∈ subgroupFinset H, (u3Weight f (t + h) : ℂ) =
      (Fintype.card (Fin n → ZMod p) : ℂ) *
        ∑ x ∈ subgroupFinset (sympOrth H),
          charP p (-sympForm x t) * (u3Weight f x : ℂ) := by
  classical
  set N : ℂ := (Fintype.card (Fin n → ZMod p) : ℂ)
  -- Expand ∑_y w(y) * (∑_{x ∈ H^⊥} e_p([x, y - t])) in two ways.
  have h1 : ∑ y : (Fin n → ZMod p) × (Fin n → ZMod p),
        (u3Weight f y : ℂ) * ∑ x ∈ subgroupFinset (sympOrth H), charP p (sympForm x (y - t)) =
      (Nat.card ↥(sympOrth H) : ℂ) * ∑ h ∈ subgroupFinset H, (u3Weight f (t + h) : ℂ) := by
    simp_rw [sum_sympOrth_charP H]
    rw [Finset.mul_sum]
    have hsplit : ∑ y : (Fin n → ZMod p) × (Fin n → ZMod p),
          (u3Weight f y : ℂ) * (if y - t ∈ H then (Nat.card ↥(sympOrth H) : ℂ) else 0) =
        ∑ y ∈ Finset.univ.filter (fun y => y - t ∈ H),
          (Nat.card ↥(sympOrth H) : ℂ) * (u3Weight f y : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      split_ifs <;> ring
    rw [hsplit]
    refine Finset.sum_bij (fun y _ => y - t) ?_ ?_ ?_ ?_
    · intro y hy
      exact (mem_subgroupFinset H _).mpr (Finset.mem_filter.mp hy).2
    · intro y₁ _ y₂ _ heq; exact sub_left_inj.mp heq
    · intro h hh
      refine ⟨t + h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_left t h⟩
      rw [add_sub_cancel_left]
      exact (mem_subgroupFinset H h).mp hh
    · intro y _
      rw [add_sub_cancel]
  have h2 : ∑ y : (Fin n → ZMod p) × (Fin n → ZMod p),
        (u3Weight f y : ℂ) * ∑ x ∈ subgroupFinset (sympOrth H), charP p (sympForm x (y - t)) =
      N * ∑ x ∈ subgroupFinset (sympOrth H), charP p (-sympForm x t) * (u3Weight f x : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hch : ∀ y, (u3Weight f y : ℂ) * charP p (sympForm x (y - t)) =
        charP p (-sympForm x t) * ((u3Weight f y : ℂ) * charP p (sympForm x y)) := by
      intro y
      rw [sympForm_sub_right, sub_eq_add_neg, charP_add]
      ring
    simp_rw [hch, ← Finset.mul_sum, u3Weight_symp_self_dual f x]
    ring
  exact h1.symm.trans h2

/-- Coset maximality for `u3Weight`: `∑_{h ∈ H} w(t + h) ≤ ∑_{h ∈ H} w(h)`. -/
theorem sum_u3Weight_coset_le {p n : ℕ} [Fact (Nat.Prime p)]
    (f : (Fin n → ZMod p) → ℂ)
    (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)))
    (t : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    ∑ h ∈ subgroupFinset H, u3Weight f (t + h) ≤
      ∑ h ∈ subgroupFinset H, u3Weight f h := by
  have hcard_pos : (0 : ℝ) < (Nat.card ↥(sympOrth H) : ℝ) := by
    rw [← card_subgroupFinset]
    exact Nat.cast_pos.mpr (subgroupFinset_nonempty _).card_pos
  have hN_nonneg : (0 : ℝ) ≤ (Fintype.card (Fin n → ZMod p) : ℝ) := Nat.cast_nonneg _
  have ht := sum_u3Weight_coset_eq_orth f H t
  have h0 := sum_u3Weight_coset_eq_orth f H 0
  simp only [zero_add, sympForm_zero_right, neg_zero, charP_zero, one_mul] at h0
  have hnorm_t : (Nat.card ↥(sympOrth H) : ℝ) * ∑ h ∈ subgroupFinset H, u3Weight f (t + h) =
      ‖(Nat.card ↥(sympOrth H) : ℂ) * ∑ h ∈ subgroupFinset H, (u3Weight f (t + h) : ℂ)‖ := by
    have hnn : 0 ≤ (Nat.card ↥(sympOrth H) : ℝ) * ∑ h ∈ subgroupFinset H, u3Weight f (t + h) :=
      mul_nonneg (le_of_lt hcard_pos) (Finset.sum_nonneg (fun h _ => u3Weight_nonneg f _))
    rw [← Complex.norm_of_nonneg hnn]
    congr 1
    push_cast
    rfl
  have hnorm_0 : (Nat.card ↥(sympOrth H) : ℝ) * ∑ h ∈ subgroupFinset H, u3Weight f h =
      (Fintype.card (Fin n → ZMod p) : ℝ) * ∑ x ∈ subgroupFinset (sympOrth H), u3Weight f x := by
    exact_mod_cast h0
  have hle : (Nat.card ↥(sympOrth H) : ℝ) * ∑ h ∈ subgroupFinset H, u3Weight f (t + h) ≤
      (Nat.card ↥(sympOrth H) : ℝ) * ∑ h ∈ subgroupFinset H, u3Weight f h := by
    rw [hnorm_t, ht, hnorm_0, norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ hN_nonneg
    calc ‖∑ x ∈ subgroupFinset (sympOrth H), charP p (-sympForm x t) * (u3Weight f x : ℂ)‖
        ≤ ∑ x ∈ subgroupFinset (sympOrth H), ‖charP p (-sympForm x t) * (u3Weight f x : ℂ)‖ :=
          norm_sum_le _ _
      _ = ∑ x ∈ subgroupFinset (sympOrth H), u3Weight f x := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [norm_mul, norm_charP, one_mul, Complex.norm_of_nonneg (u3Weight_nonneg f x)]
  exact le_of_mul_le_mul_left hle hcard_pos

/-- Coset maximality for `u3SubLaw`: `cosetMass P H t ≤ subgroupMass P H` and
    `maxCosetMass P H = subgroupMass P H`. -/
theorem u3SubLaw_cosetMass_le {p n : ℕ} [Fact (Nat.Prime p)]
    (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f)
    (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)))
    (t : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    cosetMass (u3SubLaw f hf hpos) H t ≤ subgroupMass (u3SubLaw f hf hpos) H := by
  unfold subgroupMass cosetMass u3SubLaw
  simp only [zero_add]
  rw [← Finset.sum_div, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (sum_u3Weight_coset_le f H t)
    (le_of_lt (card_vec_pos_real p n))

theorem u3SubLaw_maxCosetMass {p n : ℕ} [Fact (Nat.Prime p)]
    (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f)
    (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p))) :
    maxCosetMass (u3SubLaw f hf hpos) H = subgroupMass (u3SubLaw f hf hpos) H := by
  apply le_antisymm
  · obtain ⟨t, ht⟩ := exists_maxCosetMass (u3SubLaw f hf hpos) H
    rw [← ht]
    exact u3SubLaw_cosetMass_le f hf hpos H t
  · exact cosetMass_le_maxCosetMass (u3SubLaw f hf hpos) H 0

end U3Fourier

/-! ## Section 2: Weighted-Triangle Subgroup Extraction Without Thinning -/

section WeightedTriangle

/-- Weighted-triangle partition function `Z = ∑_{x, y ∈ V^2} w(x) w(y) w(-x - y)`. -/
noncomputable def u3TriangleZ {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ) : ℝ :=
  ∑ x : (Fin n → ZMod p) × (Fin n → ZMod p),
    ∑ y : (Fin n → ZMod p) × (Fin n → ZMod p),
      u3Weight f x * u3Weight f y * u3Weight f (-x - y)

/-- Self-duality applied twice yields `Z = N ∑_{x ∈ V^2} w(x)^3`. -/
theorem u3TriangleZ_eq_mul_sum_cube {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ) :
    u3TriangleZ f =
      (Fintype.card (Fin n → ZMod p) : ℝ) *
        ∑ x : (Fin n → ZMod p) × (Fin n → ZMod p), (u3Weight f x) ^ 3 := by
  set N : ℂ := (Fintype.card (Fin n → ZMod p) : ℂ)
  have hN : N ≠ 0 := card_vec_ne_zero_complex p n
  apply Complex.ofReal_inj.mp
  apply mul_left_cancel₀ hN
  have hlhs : N * (u3TriangleZ f : ℂ) =
      ∑ x : (Fin n → ZMod p) × (Fin n → ZMod p),
        ∑ y : (Fin n → ZMod p) × (Fin n → ZMod p),
          (u3Weight f x : ℂ) * (u3Weight f y : ℂ) * (N * (u3Weight f (-x - y) : ℂ)) := by
    unfold u3TriangleZ
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => by ring)
  rw [hlhs]
  have hdual : ∀ x y : (Fin n → ZMod p) × (Fin n → ZMod p),
      N * (u3Weight f (-x - y) : ℂ) =
        ∑ u : (Fin n → ZMod p) × (Fin n → ZMod p),
          (u3Weight f u : ℂ) * charP p (sympForm u x) * charP p (sympForm u y) := by
    intro x y
    rw [← u3Weight_symp_self_dual f (-x - y)]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hsymp : sympForm (-x - y) u = sympForm u x + sympForm u y := by
      rw [sympForm_sub_left, sympForm_neg_left, sympForm_skew u x, sympForm_skew u y]
      ring
    rw [hsymp, charP_add, mul_assoc]
  simp_rw [hdual, Finset.mul_sum]
  -- Swap sums to put u outermost.
  have hswap : ∑ x : (Fin n → ZMod p) × (Fin n → ZMod p),
        ∑ y : (Fin n → ZMod p) × (Fin n → ZMod p),
          ∑ u : (Fin n → ZMod p) × (Fin n → ZMod p),
            (u3Weight f x : ℂ) * (u3Weight f y : ℂ) *
              ((u3Weight f u : ℂ) * charP p (sympForm u x) * charP p (sympForm u y)) =
      ∑ u : (Fin n → ZMod p) × (Fin n → ZMod p),
        (u3Weight f u : ℂ) *
          (∑ x, (u3Weight f x : ℂ) * charP p (sympForm u x)) *
          (∑ y, (u3Weight f y : ℂ) * charP p (sympForm u y)) := by
    have h1 : ∀ x : (Fin n → ZMod p) × (Fin n → ZMod p),
        ∑ y, ∑ u, (u3Weight f x : ℂ) * (u3Weight f y : ℂ) *
            ((u3Weight f u : ℂ) * charP p (sympForm u x) * charP p (sympForm u y)) =
        ∑ u, ∑ y, (u3Weight f x : ℂ) * (u3Weight f y : ℂ) *
            ((u3Weight f u : ℂ) * charP p (sympForm u x) * charP p (sympForm u y)) :=
      fun _ => Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => by ring)
  rw [hswap]
  simp_rw [u3Weight_symp_self_dual f]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  change (u3Weight f u : ℂ) * (N * (u3Weight f u : ℂ)) * (N * (u3Weight f u : ℂ)) =
    N * (N * (u3Weight f u : ℂ) ^ 3)
  ring

/-- Cauchy-Schwarz lower bound `Z ≥ N^2 δ^2`. -/
theorem u3TriangleZ_ge_sq {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (Fintype.card (Fin n → ZMod p) : ℝ) ^ 2 * (u3Norm8 f) ^ 2 ≤ u3TriangleZ f := by
  set N : ℝ := (Fintype.card (Fin n → ZMod p) : ℝ)
  have hNpos : 0 < N := card_vec_pos_real p n
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) => Real.sqrt (u3Weight f z))
    (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) => u3Weight f z * Real.sqrt (u3Weight f z))
  have hlhs : ∑ z : (Fin n → ZMod p) × (Fin n → ZMod p),
        Real.sqrt (u3Weight f z) * (u3Weight f z * Real.sqrt (u3Weight f z)) =
      N * u3Norm8 f := by
    have hpt : ∀ z : (Fin n → ZMod p) × (Fin n → ZMod p),
        Real.sqrt (u3Weight f z) * (u3Weight f z * Real.sqrt (u3Weight f z)) =
          (u3Weight f z) ^ 2 := by
      intro z
      have hsq : Real.sqrt (u3Weight f z) * Real.sqrt (u3Weight f z) = u3Weight f z :=
        Real.mul_self_sqrt (u3Weight_nonneg f z)
      calc Real.sqrt (u3Weight f z) * (u3Weight f z * Real.sqrt (u3Weight f z))
          = u3Weight f z * (Real.sqrt (u3Weight f z) * Real.sqrt (u3Weight f z)) := by ring
        _ = u3Weight f z * u3Weight f z := by rw [hsq]
        _ = (u3Weight f z) ^ 2 := (sq _).symm
    simp_rw [hpt]
    unfold u3Norm8
    change ∑ z, (u3Weight f z) ^ 2 = N * (N⁻¹ * ∑ z, (u3Weight f z) ^ 2)
    field_simp [ne_of_gt hNpos]
  have hrhs1 : ∑ z : (Fin n → ZMod p) × (Fin n → ZMod p), (Real.sqrt (u3Weight f z)) ^ 2 =
      ∑ z, u3Weight f z :=
    Finset.sum_congr rfl (fun z _ => Real.sq_sqrt (u3Weight_nonneg f z))
  have hrhs2 : ∑ z : (Fin n → ZMod p) × (Fin n → ZMod p),
        (u3Weight f z * Real.sqrt (u3Weight f z)) ^ 2 =
      ∑ z, (u3Weight f z) ^ 3 := by
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [mul_pow, Real.sq_sqrt (u3Weight_nonneg f z)]
    ring
  rw [hlhs, hrhs1, hrhs2, mul_pow] at hcs
  have hsum_le : ∑ z : (Fin n → ZMod p) × (Fin n → ZMod p), u3Weight f z ≤ N :=
    sum_u3Weight_le_card f hf
  have hcube_nonneg : 0 ≤ ∑ z : (Fin n → ZMod p) × (Fin n → ZMod p), (u3Weight f z) ^ 3 :=
    Finset.sum_nonneg (fun z _ => pow_nonneg (u3Weight_nonneg f z) 3)
  rw [u3TriangleZ_eq_mul_sum_cube f]
  exact hcs.trans (mul_le_mul_of_nonneg_right hsum_le hcube_nonneg)

lemma u3TriangleZ_pos {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f) :
    0 < u3TriangleZ f := by
  have hge := u3TriangleZ_ge_sq f hf
  have hNpos := card_vec_pos_real p n
  have hprod : 0 < (Fintype.card (Fin n → ZMod p) : ℝ) ^ 2 * (u3Norm8 f) ^ 2 := by positivity
  linarith

/-- Exchangeable weighted-triangle law `(X, Y)` on `(V × V) × (V × V)` proportional to
    `w(x) w(y) w(-x - y)`. -/
noncomputable def u3TriangleLaw {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f) :
    FinLaw (((Fin n → ZMod p) × (Fin n → ZMod p)) ×
            ((Fin n → ZMod p) × (Fin n → ZMod p))) where
  p := fun xy => u3Weight f xy.1 * u3Weight f xy.2 * u3Weight f (-xy.1 - xy.2) / u3TriangleZ f
  nonneg := fun xy => div_nonneg
    (mul_nonneg (mul_nonneg (u3Weight_nonneg f _) (u3Weight_nonneg f _)) (u3Weight_nonneg f _))
    (le_of_lt (u3TriangleZ_pos f hf hpos))
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_div]
    exact div_self (ne_of_gt (u3TriangleZ_pos f hf hpos))

lemma u3TriangleLaw_swap {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f) :
    (u3TriangleLaw f hf hpos).swap = u3TriangleLaw f hf hpos := by
  ext ⟨x, y⟩
  rw [FinLaw.swap_p]
  change u3Weight f y * u3Weight f x * u3Weight f (-y - x) / u3TriangleZ f =
    u3Weight f x * u3Weight f y * u3Weight f (-x - y) / u3TriangleZ f
  have hneg : -y - x = -x - y := by abel
  rw [hneg]
  ring

lemma u3TriangleLaw_map_XT {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f) :
    (u3TriangleLaw f hf hpos).map (fun xy => (xy.1, -xy.1 - xy.2)) =
      u3TriangleLaw f hf hpos := by
  let e : (((Fin n → ZMod p) × (Fin n → ZMod p)) × ((Fin n → ZMod p) × (Fin n → ZMod p))) ≃
          (((Fin n → ZMod p) × (Fin n → ZMod p)) × ((Fin n → ZMod p) × (Fin n → ZMod p))) :=
    { toFun := fun xy => (xy.1, -xy.1 - xy.2)
      invFun := fun xy => (xy.1, -xy.1 - xy.2)
      left_inv := fun ⟨x, y⟩ => Prod.ext rfl (by dsimp only; abel)
      right_inv := fun ⟨x, y⟩ => Prod.ext rfl (by dsimp only; abel) }
  ext ⟨x, t⟩
  change ((u3TriangleLaw f hf hpos).map e).p (x, t) = _
  rw [FinLaw.map_p_of_equiv]
  change u3Weight f x * u3Weight f (-x - t) * u3Weight f (-x - (-x - t)) / u3TriangleZ f =
    u3Weight f x * u3Weight f t * u3Weight f (-x - t) / u3TriangleZ f
  have h1 : -x - (-x - t) = t := by abel
  rw [h1]
  ring

lemma u3TriangleLaw_map_YT {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f) :
    (u3TriangleLaw f hf hpos).map (fun xy => (xy.2, -xy.1 - xy.2)) =
      u3TriangleLaw f hf hpos := by
  have hcomp : (u3TriangleLaw f hf hpos).map (fun xy => (xy.2, -xy.1 - xy.2)) =
      ((u3TriangleLaw f hf hpos).swap).map (fun xy => (xy.1, -xy.1 - xy.2)) := by
    unfold FinLaw.swap
    rw [FinLaw.map_comp]
    congr 1; funext ⟨x, y⟩
    exact Prod.ext rfl (by simp only [Function.comp_apply, Prod.swap_prod_mk]; abel)
  rw [hcomp, u3TriangleLaw_swap, u3TriangleLaw_map_XT]

lemma u3TriangleLaw_snd_eq_fst {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f) :
    (u3TriangleLaw f hf hpos).snd = (u3TriangleLaw f hf hpos).fst := by
  rw [← FinLaw.swap_fst, u3TriangleLaw_swap]

lemma u3TriangleLaw_map_T_eq_fst {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f) :
    (u3TriangleLaw f hf hpos).map (fun xy => -xy.1 - xy.2) =
      (u3TriangleLaw f hf hpos).fst := by
  have h : (u3TriangleLaw f hf hpos).map (fun xy => -xy.1 - xy.2) =
      ((u3TriangleLaw f hf hpos).map (fun xy => (xy.1, -xy.1 - xy.2))).snd := by
    unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
  rw [h, u3TriangleLaw_map_XT, u3TriangleLaw_snd_eq_fst]

lemma u3TriangleLaw_fst_eq_zero_of_weight_zero {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f)
    {x : (Fin n → ZMod p) × (Fin n → ZMod p)} (hx : u3Weight f x = 0) :
    (u3TriangleLaw f hf hpos).fst.p x = 0 := by
  rw [FinLaw.fst_p]
  refine Finset.sum_eq_zero (fun y _ => ?_)
  change u3Weight f x * u3Weight f y * u3Weight f (-x - y) / u3TriangleZ f = 0
  rw [hx, zero_mul, zero_mul, zero_div]

/-- Conditional difference entropy bound on the weighted triangle via common-function
    submodularity: `H(Y_1 - Y_2 | X) ≤ H(Y | X) + 3 I(X : Y)`. -/
theorem u3TriangleLaw_condDiff_le {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f) :
    let J := u3TriangleLaw f hf hpos
    let Ω₂ := J.condCouple
    condH (Ω₂.map (fun t => (t.2.1 - t.2.2, t.1))) ≤ condH J + 3 * mutInfo J := by
  intro J Ω₂
  let W := (Fin n → ZMod p) × (Fin n → ZMod p)
  let Y₁ : W × W × W → W := fun t => t.2.1
  let Y₂ : W × W × W → W := fun t => t.2.2
  let T₁ : W × W × W → W := fun t => -t.1 - t.2.1
  let T₂ : W × W × W → W := fun t => -t.1 - t.2.2
  let D : W × W × W → W := fun t => t.2.1 - t.2.2
  have hsub := common_function_submod Ω₂
    (fun t => (Y₁ t, Y₂ t)) (fun t => (T₁ t, T₂ t)) D
    (fun q => q.1 - q.2) (fun q => q.2 - q.1)
    (fun _ => rfl) (fun t => by simp only [T₁, T₂, D]; abel)
  -- H((Y₁, Y₂), (T₁, T₂)) = H(Ω₂) = H(X) + 2 H(Y | X)
  have hH_all : shannonH (Ω₂.map (fun t => ((Y₁ t, Y₂ t), (T₁ t, T₂ t)))) =
      shannonH J.fst + 2 * condH J := by
    have hbij : shannonH (Ω₂.map (fun t => ((Y₁ t, Y₂ t), (T₁ t, T₂ t)))) = shannonH Ω₂ := by
      refine shannonH_map_eq_self_of_bij Ω₂ _ (fun q => (-q.1.1 - q.2.1, q.1.1, q.1.2)) (fun t => ?_)
      simp only [Y₁, Y₂, T₁]
      exact Prod.ext (by change -t.2.1 - (-t.1 - t.2.1) = t.1; abel) rfl
    rw [hbij]
    let M : FinLaw ((W × W) × W) := Ω₂.map (fun t => ((t.2.1, t.2.2), t.1))
    have hMbij : shannonH Ω₂ = shannonH M := by
      symm
      exact shannonH_map_eq_self_of_bij Ω₂ _ (fun q => (q.2, q.1.1, q.1.2)) (fun _ => rfl)
    have hMsnd : M.snd = J.fst := by
      have h1 : M.snd = Ω₂.map Prod.fst := by unfold M FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [h1]
      have h12 : Ω₂.map (fun t => (t.1, t.2.1)) = J := FinLaw.condCouple_map_12 J
      change Ω₂.map (Prod.fst ∘ fun t => (t.1, t.2.1)) = _
      rw [← FinLaw.map_comp, h12]; rfl
    have hMcond : ∀ x : W, 0 < J.fst.p x → M.condSnd x = (J.condFst x).prod (J.condFst x) := by
      intro x hx
      have hpos' : 0 < M.snd.p x := by rwa [hMsnd]
      ext ⟨y₁, y₂⟩
      rw [M.condSnd_p_of_pos hpos', hMsnd]
      have hMp : M.p ((y₁, y₂), x) = Ω₂.p (x, y₁, y₂) :=
        FinLaw.map_p_of_equiv Ω₂
          { toFun := fun t : W × W × W => ((t.2.1, t.2.2), t.1)
            invFun := fun q : (W × W) × W => (q.2, q.1.1, q.1.2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } ((y₁, y₂), x)
      rw [hMp, FinLaw.condCouple_p, mul_assoc]
      change (J.fst.p x * ((J.condFst x).p y₁ * (J.condFst x).p y₂)) / J.fst.p x = _
      exact mul_div_cancel_left₀ _ (ne_of_gt hx)
    have hcond_eq : condH J = ∑ x : W, J.fst.p x * shannonH (J.condFst x) := by
      have hswap := u3TriangleLaw_swap f hf hpos
      have h1 : condH J = condH J.swap := by rw [hswap]
      rw [h1]
      unfold condH FinLaw.condFst
      rw [FinLaw.swap_snd]
    rw [hMbij, chain_rule M, hMsnd]
    congr 1
    rw [hcond_eq]
    unfold condH
    rw [hMsnd, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rcases eq_or_lt_of_le (J.fst.nonneg x) with h0 | hpos'
    · simp [← h0]
    · rw [hMcond x hpos', shannonH_prod]; ring
  -- Marginals Y₁, Y₂, T₁, T₂ all equal J.fst
  have hY1 : Ω₂.map Y₁ = J.fst := by
    have h12 := FinLaw.condCouple_map_12 J
    change Ω₂.map (Prod.snd ∘ fun t => (t.1, t.2.1)) = _
    rw [← FinLaw.map_comp, h12]
    exact u3TriangleLaw_snd_eq_fst f hf hpos
  have hY2 : Ω₂.map Y₂ = J.fst := by
    have h13 := FinLaw.condCouple_map_13 J
    change Ω₂.map (Prod.snd ∘ fun t => (t.1, t.2.2)) = _
    rw [← FinLaw.map_comp, h13]
    exact u3TriangleLaw_snd_eq_fst f hf hpos
  have hT1 : Ω₂.map T₁ = J.fst := by
    have h12 := FinLaw.condCouple_map_12 J
    have hrew : Ω₂.map T₁ = (Ω₂.map (fun t => (t.1, t.2.1))).map (fun p => -p.1 - p.2) := by
      rw [FinLaw.map_comp]; rfl
    rw [hrew, h12]
    exact u3TriangleLaw_map_T_eq_fst f hf hpos
  have hT2 : Ω₂.map T₂ = J.fst := by
    have h13 := FinLaw.condCouple_map_13 J
    have hrew : Ω₂.map T₂ = (Ω₂.map (fun t => (t.1, t.2.2))).map (fun p => -p.1 - p.2) := by
      rw [FinLaw.map_comp]; rfl
    rw [hrew, h13]
    exact u3TriangleLaw_map_T_eq_fst f hf hpos
  have hHY12 : shannonH (Ω₂.map (fun t => (Y₁ t, Y₂ t))) ≤ 2 * shannonH J.fst := by
    have h := shannonH_le_add_marginals (Ω₂.map (fun t => (Y₁ t, Y₂ t)))
    have hf' : (Ω₂.map (fun t => (Y₁ t, Y₂ t))).fst = Ω₂.map Y₁ := by
      unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    have hs' : (Ω₂.map (fun t => (Y₁ t, Y₂ t))).snd = Ω₂.map Y₂ := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [hf', hs', hY1, hY2] at h; linarith
  have hHT12 : shannonH (Ω₂.map (fun t => (T₁ t, T₂ t))) ≤ 2 * shannonH J.fst := by
    have h := shannonH_le_add_marginals (Ω₂.map (fun t => (T₁ t, T₂ t)))
    have hf' : (Ω₂.map (fun t => (T₁ t, T₂ t))).fst = Ω₂.map T₁ := by
      unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    have hs' : (Ω₂.map (fun t => (T₁ t, T₂ t))).snd = Ω₂.map T₂ := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [hf', hs', hT1, hT2] at h; linarith
  have hcond_le : condH (Ω₂.map (fun t => (D t, t.1))) ≤ shannonH (Ω₂.map D) := by
    have hI := mutInfo_nonneg (Ω₂.map (fun t => (D t, t.1)))
    unfold mutInfo at hI
    rw [chain_rule (Ω₂.map (fun t => (D t, t.1)))] at hI
    have hf' : (Ω₂.map (fun t => (D t, t.1))).fst = Ω₂.map D := by
      unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    rw [hf'] at hI
    linarith
  have hI_eq : mutInfo J = shannonH J.fst - condH J := by
    unfold mutInfo
    rw [chain_rule J]
    ring
  linarith

/-- Weighted-triangle subgroup extraction without thinning (eq. 7.2) from any cyclic cap
    `IsCyclicCap p c₁ c₂` with `0 ≤ c₁ + 2 c₂`. -/
theorem u3_subgroup_of_cyclicCap {p n : ℕ} [Fact (Nat.Prime p)]
    {c₁ c₂ : ℝ} (hc : 0 ≤ c₁ + 2 * c₂) (hcap : IsCyclicCap p c₁ c₂)
    (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f) :
    ∃ H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)),
      Real.logb 2 ((Nat.card ↥H : ℝ) / (Fintype.card (Fin n → ZMod p) : ℝ)) -
          2 * Real.logb 2 (subgroupMass (u3SubLaw f hf hpos) H) ≤
        (2 + c₁ + 2 * c₂) * (-Real.logb 2 (u3Norm8 f)) := by
  let W := (Fin n → ZMod p) × (Fin n → ZMod p)
  set N : ℝ := (Fintype.card (Fin n → ZMod p) : ℝ)
  have hNpos : 0 < N := card_vec_pos_real p n
  set P := u3SubLaw f hf hpos
  set J := u3TriangleLaw f hf hpos
  set Z := u3TriangleZ f
  have hZpos : 0 < Z := u3TriangleZ_pos f hf hpos
  set h := Real.logb 2 N
  set ell := -Real.logb 2 (u3Norm8 f)
  set a := ∑ x : W, J.fst.p x * (-Real.logb 2 (u3Weight f x))
  set KLJ := h + a - shannonH J.fst
  set mi := mutInfo J
  set D0 := 2 * h - Real.logb 2 Z
  -- 1. KLJ = klDiv J.fst.p P.p ≥ 0
  have hKL_eq : KLJ = klDiv J.fst.p P.p := by
    unfold klDiv
    have hterm : ∀ x : W,
        J.fst.p x * Real.logb 2 (J.fst.p x / P.p x) =
          -eta (J.fst.p x) + J.fst.p x * h + J.fst.p x * (-Real.logb 2 (u3Weight f x)) := by
      intro x
      rcases eq_or_lt_of_le (J.fst.nonneg x) with hx0 | hxpos
      · simp [← hx0, eta]
      · have hwx_pos : 0 < u3Weight f x := by
          rcases eq_or_lt_of_le (u3Weight_nonneg f x) with h0 | hp'
          · exfalso; exact ne_of_gt hxpos (u3TriangleLaw_fst_eq_zero_of_weight_zero f hf hpos h0.symm)
          · exact hp'
        change J.fst.p x * Real.logb 2 (J.fst.p x / (u3Weight f x / N)) = _
        have hdiv : J.fst.p x / (u3Weight f x / N) = J.fst.p x * N / u3Weight f x := by
          field_simp [ne_of_gt hNpos, ne_of_gt hwx_pos]
        rw [hdiv, logb_two_div (ne_of_gt (mul_pos hxpos hNpos)) (ne_of_gt hwx_pos),
          logb_two_mul (ne_of_gt hxpos) (ne_of_gt hNpos)]
        unfold eta h
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      J.fst.sum_eq_one, one_mul]
    change h + a - shannonH J.fst = -shannonH J.fst + h + a
    ring
  have hKL_nonneg : 0 ≤ KLJ := by
    rw [hKL_eq]
    refine klDiv_nonneg_of_sum_le J.fst.p P.p J.fst.nonneg P.nonneg ?_ ?_
    · intro x hx
      have hwx : u3Weight f x = 0 := by
        change u3Weight f x / N = 0 at hx
        exact (div_eq_zero_iff.mp hx).resolve_right (ne_of_gt hNpos)
      exact u3TriangleLaw_fst_eq_zero_of_weight_zero f hf hpos hwx
    · rw [J.fst.sum_eq_one]
      exact P.mass_le_one
  -- 2. H(J) = log_2 Z + 3 a
  have hHJ : shannonH J = Real.logb 2 Z + 3 * a := by
    unfold shannonH
    have hterm : ∀ xy : W × W,
        eta (J.p xy) =
          J.p xy * Real.logb 2 Z +
          J.p xy * (-Real.logb 2 (u3Weight f xy.1)) +
          J.p xy * (-Real.logb 2 (u3Weight f xy.2)) +
          J.p xy * (-Real.logb 2 (u3Weight f (-xy.1 - xy.2))) := by
      intro xy
      rcases eq_or_lt_of_le (J.nonneg xy) with h0 | hxypos
      · simp [← h0, eta]
      · have hnum_pos : 0 < u3Weight f xy.1 * u3Weight f xy.2 * u3Weight f (-xy.1 - xy.2) := by
          change 0 < u3Weight f xy.1 * u3Weight f xy.2 * u3Weight f (-xy.1 - xy.2) / Z at hxypos
          exact (div_pos_iff_of_pos_right hZpos).mp hxypos
        have hw1 : 0 < u3Weight f xy.1 := by
          rcases eq_or_lt_of_le (u3Weight_nonneg f xy.1) with h0 | hp'
          · exfalso; rw [← h0, zero_mul, zero_mul] at hnum_pos; exact lt_irrefl 0 hnum_pos
          · exact hp'
        have hw2 : 0 < u3Weight f xy.2 := by
          rcases eq_or_lt_of_le (u3Weight_nonneg f xy.2) with h0 | hp'
          · exfalso; rw [← h0, mul_zero, zero_mul] at hnum_pos; exact lt_irrefl 0 hnum_pos
          · exact hp'
        have hw3 : 0 < u3Weight f (-xy.1 - xy.2) := by
          rcases eq_or_lt_of_le (u3Weight_nonneg f (-xy.1 - xy.2)) with h0 | hp'
          · exfalso; rw [← h0, mul_zero] at hnum_pos; exact lt_irrefl 0 hnum_pos
          · exact hp'
        unfold eta
        have hJp : J.p xy = u3Weight f xy.1 * u3Weight f xy.2 * u3Weight f (-xy.1 - xy.2) / Z := rfl
        conv_lhs => rw [hJp]
        rw [logb_two_div (ne_of_gt hnum_pos) (ne_of_gt hZpos),
          logb_two_mul (ne_of_gt (mul_pos hw1 hw2)) (ne_of_gt hw3),
          logb_two_mul (ne_of_gt hw1) (ne_of_gt hw2), ← hJp]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, J.sum_eq_one, one_mul]
    have hsum1 : ∑ xy : W × W, J.p xy * (-Real.logb 2 (u3Weight f xy.1)) = a := by
      have := FinLaw.sum_map_mul J Prod.fst (fun x => -Real.logb 2 (u3Weight f x))
      exact this.symm
    have hsum2 : ∑ xy : W × W, J.p xy * (-Real.logb 2 (u3Weight f xy.2)) = a := by
      have := FinLaw.sum_map_mul J Prod.snd (fun y => -Real.logb 2 (u3Weight f y))
      change ∑ y : W, J.snd.p y * (-Real.logb 2 (u3Weight f y)) = _ at this
      rw [u3TriangleLaw_snd_eq_fst f hf hpos] at this
      exact this.symm
    have hsum3 : ∑ xy : W × W, J.p xy * (-Real.logb 2 (u3Weight f (-xy.1 - xy.2))) = a := by
      have := FinLaw.sum_map_mul J (fun xy : W × W => -xy.1 - xy.2)
        (fun t => -Real.logb 2 (u3Weight f t))
      rw [u3TriangleLaw_map_T_eq_fst f hf hpos] at this
      exact this.symm
    rw [hsum1, hsum2, hsum3]
    ring
  -- 3. D0 = a + 2 * KLJ + mi
  have hD0_eq : D0 = a + 2 * KLJ + mi := by
    have hmi : mi = 2 * shannonH J.fst - (Real.logb 2 Z + 3 * a) := by
      unfold mi mutInfo
      rw [u3TriangleLaw_snd_eq_fst f hf hpos, hHJ]
      ring
    linarith
  -- 4. D0 ≤ 2 * ell (from Z ≥ N^2 * δ^2)
  have hD0_le : D0 ≤ 2 * ell := by
    have hZge := u3TriangleZ_ge_sq f hf
    have hlog := logb_two_le_logb_two (mul_pos (sq_pos_of_pos hNpos) (sq_pos_of_pos hpos)) hZge
    rw [logb_two_mul (ne_of_gt (sq_pos_of_pos hNpos)) (ne_of_gt (sq_pos_of_pos hpos)),
      logb_two_pow, logb_two_pow] at hlog
    push_cast at hlog
    change 2 * Real.logb 2 N - Real.logb 2 Z ≤ 2 * (-Real.logb 2 (u3Norm8 f))
    linarith
  -- 5. KLJ + a ≥ ell (via KL divergence against Q(x) = w(x)^2 / (N * δ))
  have hKLa_ge : ell ≤ KLJ + a := by
    let Q : FinLaw W :=
      { p := fun x => (u3Weight f x) ^ 2 / (N * u3Norm8 f)
        nonneg := fun x => div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hNpos hpos))
        sum_eq_one := by
          rw [← Finset.sum_div]
          have hsum : ∑ x : W, (u3Weight f x) ^ 2 = N * u3Norm8 f := by
            unfold u3Norm8
            change ∑ x : W, (u3Weight f x) ^ 2 = N * (N⁻¹ * ∑ x : W, (u3Weight f x) ^ 2)
            field_simp [ne_of_gt hNpos]
          rw [hsum, div_self (ne_of_gt (mul_pos hNpos hpos))] }
    have hkl0 : 0 ≤ klDiv J.fst.p Q.p := by
      refine klDiv_nonneg J.fst Q (fun x hx => ?_)
      have hwx : u3Weight f x = 0 := by
        change (u3Weight f x) ^ 2 / (N * u3Norm8 f) = 0 at hx
        have hsq0 : (u3Weight f x) ^ 2 = 0 :=
          (div_eq_zero_iff.mp hx).resolve_right (ne_of_gt (mul_pos hNpos hpos))
        exact sq_eq_zero_iff.mp hsq0
      exact u3TriangleLaw_fst_eq_zero_of_weight_zero f hf hpos hwx
    have hkl_val : klDiv J.fst.p Q.p = KLJ + a - ell := by
      unfold klDiv
      have hterm : ∀ x : W,
          J.fst.p x * Real.logb 2 (J.fst.p x / Q.p x) =
            -eta (J.fst.p x) + J.fst.p x * (h - ell) +
              2 * (J.fst.p x * (-Real.logb 2 (u3Weight f x))) := by
        intro x
        rcases eq_or_lt_of_le (J.fst.nonneg x) with hx0 | hxpos
        · simp [← hx0, eta]
        · have hwx_pos : 0 < u3Weight f x := by
            rcases eq_or_lt_of_le (u3Weight_nonneg f x) with h0 | hp'
            · exfalso; exact ne_of_gt hxpos (u3TriangleLaw_fst_eq_zero_of_weight_zero f hf hpos h0.symm)
            · exact hp'
          change J.fst.p x * Real.logb 2 (J.fst.p x / ((u3Weight f x) ^ 2 / (N * u3Norm8 f))) = _
          have hdiv : J.fst.p x / ((u3Weight f x) ^ 2 / (N * u3Norm8 f)) =
              J.fst.p x * (N * u3Norm8 f) / (u3Weight f x) ^ 2 := by
            field_simp [ne_of_gt hNpos, ne_of_gt hpos, ne_of_gt hwx_pos]
          rw [hdiv, logb_two_div (ne_of_gt (mul_pos hxpos (mul_pos hNpos hpos)))
              (ne_of_gt (sq_pos_of_pos hwx_pos)),
            logb_two_mul (ne_of_gt hxpos) (ne_of_gt (mul_pos hNpos hpos)),
            logb_two_mul (ne_of_gt hNpos) (ne_of_gt hpos), logb_two_pow]
          push_cast
          unfold eta h ell
          ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, J.fst.sum_eq_one, one_mul]
      change -shannonH J.fst + (h - ell) + 2 * a = (h + a - shannonH J.fst) + a - ell
      ring
    linarith
  -- 6. mi ≤ ell
  have hmi_le : mi ≤ ell := by linarith
  -- 7. Apply klPenalty P h and IsCyclicCap p c₁ c₂ to (X, Y, T)
  let F := klPenalty P h
  have hFX : F.val J.fst ≤ KLJ + a := by
    rw [klPenalty_val]
    have hinf : klInf P J.fst ≤ KLJ := by
      rw [hKL_eq]
      refine klInf_le_unsmoothed P J.fst (fun x hx => ?_)
      have hwx : u3Weight f x = 0 := by
        change u3Weight f x / N = 0 at hx
        exact (div_eq_zero_iff.mp hx).resolve_right (ne_of_gt hNpos)
      exact u3TriangleLaw_fst_eq_zero_of_weight_zero f hf hpos hwx
    linarith
  have hFcond : F.condVal J ≤ KLJ + a + mi := by
    have hadm := (abs_le.mp (F.admissible_any J)).2
    linarith
  have htW : IsTorsion p W := by
    intro ⟨u, v⟩
    apply Prod.ext
    · exact isTorsion_pi (isTorsion_zmod p) u
    · exact isTorsion_pi (isTorsion_zmod p) v
  have hcyc := hcap.apply htW J
    (fun xy => xy.1) (fun xy => xy.2) (fun xy => -xy.1 - xy.2)
    (fun xy => by abel) F
  have hmap_XY : J.map (fun xy : W × W => (xy.1, xy.2)) = J := by
    exact FinLaw.map_id J
  have hmap_XT : J.map (fun xy : W × W => (xy.1, -xy.1 - xy.2)) = J :=
    u3TriangleLaw_map_XT f hf hpos
  have hmap_YT : J.map (fun xy : W × W => (xy.2, -xy.1 - xy.2)) = J :=
    u3TriangleLaw_map_YT f hf hpos
  rw [hmap_XY, hmap_XT, hmap_YT] at hcyc
  -- Combine into penMinSubgroup F ≤ (2 + c₁ + 2 c₂) * ell
  have hm0_le : penMinSubgroup F ≤ (2 + c₁ + 2 * c₂) * ell := by
    have h1 : penMinSubgroup F ≤ a + KLJ + (1 + c₁ + 2 * c₂) * mi := by linarith
    have hgap : (2 + c₁ + 2 * c₂) * ell - (a + KLJ + (1 + c₁ + 2 * c₂) * mi) =
        (2 * ell - D0) + KLJ + (c₁ + 2 * c₂) * (ell - mi) := by
      rw [hD0_eq]; ring
    have hnonneg : 0 ≤ (c₁ + 2 * c₂) * (ell - mi) := mul_nonneg hc (by linarith)
    linarith
  obtain ⟨H, hH⟩ := exists_penMinSubgroup F
  refine ⟨H, ?_⟩
  have hFval : F.val (FinLaw.uniformSubgroup H) =
      Real.logb 2 ((Nat.card ↥H : ℝ) / N) - 2 * Real.logb 2 (subgroupMass P H) := by
    rw [klPenalty_uniformSubgroup, u3SubLaw_maxCosetMass f hf hpos H]
    have hHpos : (0 : ℝ) < (Nat.card ↥H : ℝ) := by
      rw [← card_subgroupFinset]; exact Nat.cast_pos.mpr (subgroupFinset_nonempty H).card_pos
    rw [logb_two_div (ne_of_gt hHpos) (ne_of_gt hNpos)]
  linarith

/-- Weighted-triangle subgroup extraction for any diagonal difference cap `IsDiffCap p b`. -/
theorem u3_subgroup_of_diffCap {p n : ℕ} [Fact (Nat.Prime p)]
    {b : ℝ} (hb : IsDiffCap p b)
    (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f) :
    ∃ H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)),
      Real.logb 2 ((Nat.card ↥H : ℝ) / (Fintype.card (Fin n → ZMod p) : ℝ)) -
          2 * Real.logb 2 (subgroupMass (u3SubLaw f hf hpos) H) ≤
        (2 + 3 * b) * (-Real.logb 2 (u3Norm8 f)) := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hb0 : 0 ≤ b := isDiffCap_nonneg hp2 hb
  have hcyc : IsCyclicCap p b b := hb.to_cyclicCap hp2
  simpa [show 2 + b + 2 * b = 2 + 3 * b by ring] using
    u3_subgroup_of_cyclicCap (by linarith) hcyc f hf hpos

/-- Sharpened binary weighted-triangle subgroup extraction under `IsCyclicCap 2 (23 / 5) (23 / 5)`. -/
theorem u3_subgroup_binary_cyclic {n : ℕ}
    (hcap : IsCyclicCap 2 (23 / 5) (23 / 5))
    (f : (Fin n → ZMod 2) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f) :
    ∃ H : AddSubgroup ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
      Real.logb 2 ((Nat.card ↥H : ℝ) / (Fintype.card (Fin n → ZMod 2) : ℝ)) -
          2 * Real.logb 2 (subgroupMass (u3SubLaw f hf hpos) H) ≤
        (79 / 5) * (-Real.logb 2 (u3Norm8 f)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := u3_subgroup_of_cyclicCap (p := 2) (c₁ := 23 / 5) (c₂ := 23 / 5)
    (by norm_num) hcap f hf hpos
  simpa [show (2 : ℝ) + 23 / 5 + 2 * (23 / 5) = 79 / 5 by norm_num] using h

end WeightedTriangle

/-! ## Section 3: Isotropic Reduction, Symplectic Decomposition, and Weyl Operators -/

section IsotropicReduction

/-- Isotropic radical `R = H ∩ H^⊥` of a subgroup `H ≤ V × V`. -/
def sympRad {p n : ℕ} (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p))) :
    AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)) :=
  H ⊓ sympOrth H

lemma sympRad_le {p n : ℕ} (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p))) :
    sympRad H ≤ H := inf_le_left

lemma sympRad_le_sympOrth {p n : ℕ} (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p))) :
    sympRad H ≤ sympOrth H := inf_le_right

lemma sympRad_isotropic {p n : ℕ} (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)))
    {x y : (Fin n → ZMod p) × (Fin n → ZMod p)} (hx : x ∈ sympRad H) (hy : y ∈ sympRad H) :
    sympForm x y = 0 :=
  hx.2 y hy.1

lemma smul_mem_addSubgroup {p : ℕ} [NeZero p] {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (H : AddSubgroup M) (c : ZMod p) {x : M} (hx : x ∈ H) : c • x ∈ H :=
  (addSubgroupToSubmodule (p := p) H).smul_mem c hx

lemma sum_smul_mem_addSubgroup {p : ℕ} [NeZero p] {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    {ι : Type*} (H : AddSubgroup M) (s : Finset ι) (c : ι → ZMod p) (v : ι → M)
    (hv : ∀ i ∈ s, v i ∈ H) : (∑ i ∈ s, c i • v i) ∈ H :=
  H.sum_mem (fun i hi => smul_mem_addSubgroup H (c i) (hv i hi))

lemma sympForm_sum_left {p n : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → (Fin n → ZMod p) × (Fin n → ZMod p))
    (y : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    sympForm (∑ i ∈ s, v i) y = ∑ i ∈ s, sympForm (v i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sympForm_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sympForm_add_left, ih]

lemma sympForm_sum_right {p n : ℕ} {ι : Type*} (s : Finset ι)
    (x : (Fin n → ZMod p) × (Fin n → ZMod p))
    (v : ι → (Fin n → ZMod p) × (Fin n → ZMod p)) :
    sympForm x (∑ i ∈ s, v i) = ∑ i ∈ s, sympForm x (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sympForm_zero_right]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sympForm_add_right, ih]

/-- Symplectic complement decomposition of a subgroup `H ≤ V × V` with radical `R = H ∩ H^⊥`
    and symplectic basis `e, f : Fin d → V × V`. -/
structure SympDecomp {p n : ℕ} [NeZero p]
    (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p))) where
  d : ℕ
  e : Fin d → (Fin n → ZMod p) × (Fin n → ZMod p)
  f : Fin d → (Fin n → ZMod p) × (Fin n → ZMod p)
  e_mem : ∀ i, e i ∈ H
  f_mem : ∀ i, f i ∈ H
  symp_ee : ∀ i j, sympForm (e i) (e j) = 0
  symp_ff : ∀ i j, sympForm (f i) (f j) = 0
  symp_ef : ∀ i j, sympForm (e i) (f j) = if i = j then 1 else 0
  equiv : ↥(sympRad H) × (Fin d → ZMod p) × (Fin d → ZMod p) ≃ ↥H
  equiv_apply : ∀ (r : ↥(sympRad H)) (α β : Fin d → ZMod p),
    (equiv (r, α, β) : (Fin n → ZMod p) × (Fin n → ZMod p)) =
      r.1 + (∑ i : Fin d, α i • e i) + (∑ i : Fin d, β i • f i)

/-- Cardinality identity `|H| = |R| * (p ^ d)^2` from a symplectic decomposition. -/
lemma SympDecomp.card_eq {p n : ℕ} [NeZero p]
    {H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p))} (S : SympDecomp H) :
    Nat.card ↥H = Nat.card ↥(sympRad H) * (p ^ S.d) ^ 2 := by
  have h1 : Nat.card ↥H = Nat.card (↥(sympRad H) × (Fin S.d → ZMod p) × (Fin S.d → ZMod p)) :=
    (Nat.card_congr S.equiv).symm
  rw [h1, Nat.card_prod, Nat.card_prod]
  have hcard : Nat.card (Fin S.d → ZMod p) = p ^ S.d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hcard, sq]

/-- Existence of a symplectic decomposition for every subgroup `H ≤ V × V` over a prime field
    `ZMod p` (including `p = 2`). -/
theorem nonempty_sympDecomp {p n : ℕ} [Fact (Nat.Prime p)]
    (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p))) :
    Nonempty (SympDecomp H) := by
  let W := (Fin n → ZMod p) × (Fin n → ZMod p)
  suffices h : ∀ (k : ℕ) (K : AddSubgroup W), Nat.card ↥K = k → Nonempty (SympDecomp K) from
    h (Nat.card ↥H) H rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro K hKk
    by_cases hiso : ∀ x ∈ K, ∀ y ∈ K, sympForm x y = 0
    · -- Base case: K is isotropic, so sympRad K = K and d = 0.
      have hrad : sympRad K = K := by
        ext x
        exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun y hy => hiso x hx y hy⟩⟩
      let eqv : ↥(sympRad K) × (Fin 0 → ZMod p) × (Fin 0 → ZMod p) ≃ ↥K :=
        { toFun := fun t => ⟨t.1.1, t.1.2.1⟩
          invFun := fun x => (⟨x.1, hrad.symm ▸ x.2⟩, Fin.elim0, Fin.elim0)
          left_inv := fun ⟨⟨r, hr⟩, α, β⟩ =>
            Prod.ext rfl (Prod.ext (funext (fun i => Fin.elim0 i)) (funext (fun i => Fin.elim0 i)))
          right_inv := fun _ => rfl }
      exact ⟨{
        d := 0
        e := Fin.elim0
        f := Fin.elim0
        e_mem := fun i => Fin.elim0 i
        f_mem := fun i => Fin.elim0 i
        symp_ee := fun i => Fin.elim0 i
        symp_ff := fun i => Fin.elim0 i
        symp_ef := fun i => Fin.elim0 i
        equiv := eqv
        equiv_apply := fun r α β => by simp [eqv] }⟩
    · -- Inductive step: split off a hyperbolic plane ⟨e₀, f₀⟩.
      push Not at hiso
      rcases hiso with ⟨u, huK, v, hvK, huv⟩
      let e₀ : W := u
      let f₀ : W := (sympForm u v)⁻¹ • v
      have he₀K : e₀ ∈ K := huK
      have hf₀K : f₀ ∈ K := smul_mem_addSubgroup K _ hvK
      have hef₀ : sympForm e₀ f₀ = 1 := by
        dsimp only [e₀, f₀]
        rw [sympForm_smul_right, inv_mul_cancel₀ huv]
      have hfe₀ : sympForm f₀ e₀ = -1 := by
        rw [sympForm_skew, hef₀]
      -- Symplectic orthogonal complement of ⟨e₀, f₀⟩ inside K.
      let K' : AddSubgroup W :=
        { carrier := {h | h ∈ K ∧ sympForm e₀ h = 0 ∧ sympForm f₀ h = 0}
          zero_mem' := ⟨K.zero_mem, sympForm_zero_right e₀, sympForm_zero_right f₀⟩
          add_mem' := fun {a b} ha hb => ⟨K.add_mem ha.1 hb.1,
            by rw [sympForm_add_right, ha.2.1, hb.2.1, add_zero],
            by rw [sympForm_add_right, ha.2.2, hb.2.2, add_zero]⟩
          neg_mem' := fun {a} ha => ⟨K.neg_mem ha.1,
            by rw [sympForm_neg_right, ha.2.1, neg_zero],
            by rw [sympForm_neg_right, ha.2.2, neg_zero]⟩ }
      have hK'_le : K' ≤ K := fun _ hx => hx.1
      -- Bijection K' × ZMod p × ZMod p ≃ K via (h', a, b) ↦ h' + a • e₀ + b • f₀.
      let toK : ↥K' × ZMod p × ZMod p → ↥K := fun t =>
        ⟨t.1.1 + t.2.1 • e₀ + t.2.2 • f₀,
          K.add_mem (K.add_mem t.1.2.1 (smul_mem_addSubgroup K _ he₀K))
            (smul_mem_addSubgroup K _ hf₀K)⟩
      let fromK : ↥K → ↥K' × ZMod p × ZMod p := fun h =>
        let α := sympForm h.1 f₀
        let β := -sympForm h.1 e₀
        let h' := h.1 - α • e₀ - β • f₀
        (⟨h', K.sub_mem (K.sub_mem h.2 (smul_mem_addSubgroup K _ he₀K))
            (smul_mem_addSubgroup K _ hf₀K),
          by
            change sympForm e₀ (h.1 - α • e₀ - β • f₀) = 0
            rw [sympForm_sub_right, sympForm_sub_right, sympForm_smul_right, sympForm_smul_right,
              sympForm_self, hef₀]
            dsimp only [β]
            rw [sympForm_skew e₀ h.1]
            ring,
          by
            change sympForm f₀ (h.1 - α • e₀ - β • f₀) = 0
            rw [sympForm_sub_right, sympForm_sub_right, sympForm_smul_right, sympForm_smul_right,
              hfe₀, sympForm_self]
            dsimp only [α]
            rw [sympForm_skew f₀ h.1]
            ring⟩, α, β)
      let eqv0 : ↥K' × ZMod p × ZMod p ≃ ↥K :=
        { toFun := toK
          invFun := fromK
          left_inv := fun ⟨⟨h', hh'⟩, α, β⟩ => by
            have hα : sympForm (h' + α • e₀ + β • f₀) f₀ = α := by
              rw [sympForm_add_left, sympForm_add_left, sympForm_smul_left, sympForm_smul_left,
                sympForm_skew f₀ h', hh'.2.2, neg_zero, hef₀, sympForm_self]
              ring
            have hβ : -sympForm (h' + α • e₀ + β • f₀) e₀ = β := by
              rw [sympForm_add_left, sympForm_add_left, sympForm_smul_left, sympForm_smul_left,
                sympForm_skew e₀ h', hh'.2.1, neg_zero, sympForm_self, hfe₀]
              ring
            apply Prod.ext
            · apply Subtype.ext
              change (h' + α • e₀ + β • f₀) - sympForm (h' + α • e₀ + β • f₀) f₀ • e₀ -
                (-sympForm (h' + α • e₀ + β • f₀) e₀) • f₀ = h'
              rw [hα, hβ]
              abel
            · exact Prod.ext hα hβ
          right_inv := fun ⟨h, hh⟩ => by
            apply Subtype.ext
            change (h - sympForm h f₀ • e₀ - (-sympForm h e₀) • f₀) +
              sympForm h f₀ • e₀ + (-sympForm h e₀) • f₀ = h
            abel }
      -- sympRad K' = sympRad K.
      have hrad_eq : sympRad K' = sympRad K := by
        ext x
        constructor
        · intro hx
          refine ⟨hx.1.1, fun h hh => ?_⟩
          have hdecomp := congrArg Subtype.val (eqv0.apply_symm_apply ⟨h, hh⟩)
          set h' := (eqv0.symm ⟨h, hh⟩).1
          set α := (eqv0.symm ⟨h, hh⟩).2.1
          set β := (eqv0.symm ⟨h, hh⟩).2.2
          have hh_eq : h = h'.1 + α • e₀ + β • f₀ := hdecomp.symm
          rw [hh_eq, sympForm_add_right, sympForm_add_right, sympForm_smul_right,
            sympForm_smul_right, hx.2 h'.1 h'.2, sympForm_skew e₀ x, hx.1.2.1,
            sympForm_skew f₀ x, hx.1.2.2]
          ring
        · intro hx
          refine ⟨⟨hx.1, ?_, ?_⟩, fun y hy => hx.2 y hy.1⟩
          · rw [sympForm_skew, hx.2 e₀ he₀K, neg_zero]
          · rw [sympForm_skew, hx.2 f₀ hf₀K, neg_zero]
      -- Strictly smaller cardinality: |K| = |K'| * p^2 > |K'|.
      have hcard_lt : Nat.card ↥K' < k := by
        have hcard_eq : Nat.card ↥K = Nat.card ↥K' * (p * p) := by
          have h1 := (Nat.card_congr eqv0).symm
          rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod] at h1
          exact h1
        have hposK' : 0 < Nat.card ↥K' := by
          rw [← card_subgroupFinset]; exact (subgroupFinset_nonempty K').card_pos
        have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
        have hpp : 2 ≤ p * p := by nlinarith
        rw [← hKk, hcard_eq]
        nlinarith
      obtain ⟨S'⟩ := ih (Nat.card ↥K') hcard_lt K' rfl
      -- Prepend e₀ and f₀ to S'.e and S'.f.
      let eNew : Fin (S'.d + 1) → W := Fin.cons e₀ S'.e
      let fNew : Fin (S'.d + 1) → W := Fin.cons f₀ S'.f
      have he_mem : ∀ i, eNew i ∈ K := fun i => Fin.cases he₀K (fun j => hK'_le (S'.e_mem j)) i
      have hf_mem : ∀ i, fNew i ∈ K := fun i => Fin.cases hf₀K (fun j => hK'_le (S'.f_mem j)) i
      have hsymp_ee : ∀ i j, sympForm (eNew i) (eNew j) = 0 := fun i j => by
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (sympForm_self e₀) (fun j' => (S'.e_mem j').2.1) j
        · refine Fin.cases ?_ (fun j' => S'.symp_ee i' j') j
          rw [sympForm_skew]; exact neg_eq_zero.mpr (S'.e_mem i').2.1
      have hsymp_ff : ∀ i j, sympForm (fNew i) (fNew j) = 0 := fun i j => by
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (sympForm_self f₀) (fun j' => (S'.f_mem j').2.2) j
        · refine Fin.cases ?_ (fun j' => S'.symp_ff i' j') j
          rw [sympForm_skew]; exact neg_eq_zero.mpr (S'.f_mem i').2.2
      have hsymp_ef : ∀ i j, sympForm (eNew i) (fNew j) = if i = j then 1 else 0 := fun i j => by
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp [eNew, fNew, hef₀]
          · simp only [eNew, fNew, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
            exact (S'.f_mem j').2.1
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [eNew, fNew, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
            rw [sympForm_skew]; exact neg_eq_zero.mpr (S'.e_mem i').2.2
          · simp only [eNew, fNew, Fin.cons_succ, Fin.succ_inj]
            exact S'.symp_ef i' j'
      -- Assemble equivalence R × (Fin (d+1) → ZMod p) × (Fin (d+1) → ZMod p) ≃ K.
      let eRad : ↥(sympRad K) ≃ ↥(sympRad K') :=
        { toFun := fun r => ⟨r.1, hrad_eq.symm ▸ r.2⟩
          invFun := fun r => ⟨r.1, hrad_eq ▸ r.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let eSplit : (Fin (S'.d + 1) → ZMod p) ≃ ZMod p × (Fin S'.d → ZMod p) :=
        { toFun := fun α => (α 0, fun i => α i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun α => by funext i; refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨a, g⟩ => by ext <;> simp }
      let eqvStep :
          ↥(sympRad K) × (Fin (S'.d + 1) → ZMod p) × (Fin (S'.d + 1) → ZMod p) ≃
            (↥(sympRad K') × (Fin S'.d → ZMod p) × (Fin S'.d → ZMod p)) × ZMod p × ZMod p :=
        { toFun := fun t => ((eRad t.1, (eSplit t.2.1).2, (eSplit t.2.2).2),
            (eSplit t.2.1).1, (eSplit t.2.2).1)
          invFun := fun q => (eRad.symm q.1.1,
            eSplit.symm (q.2.1, q.1.2.1), eSplit.symm (q.2.2, q.1.2.2))
          left_inv := fun ⟨r, α, β⟩ => by
            apply Prod.ext
            · exact eRad.symm_apply_apply r
            · exact Prod.ext (eSplit.symm_apply_apply α) (eSplit.symm_apply_apply β)
          right_inv := fun ⟨⟨r, α, β⟩, a, b⟩ => by
            have h1 := eSplit.apply_symm_apply (a, α)
            have h2 := eSplit.apply_symm_apply (b, β)
            have h1a : (eSplit (eSplit.symm (a, α))).1 = a := congrArg Prod.fst h1
            have h1b : (eSplit (eSplit.symm (a, α))).2 = α := congrArg Prod.snd h1
            have h2a : (eSplit (eSplit.symm (b, β))).1 = b := congrArg Prod.fst h2
            have h2b : (eSplit (eSplit.symm (b, β))).2 = β := congrArg Prod.snd h2
            exact Prod.ext
              (Prod.ext (eRad.apply_symm_apply r) (Prod.ext h1b h2b))
              (Prod.ext h1a h2a) }
      let eqvNew : ↥(sympRad K) × (Fin (S'.d + 1) → ZMod p) × (Fin (S'.d + 1) → ZMod p) ≃ ↥K :=
        eqvStep.trans ((Equiv.prodCongr S'.equiv (Equiv.refl (ZMod p × ZMod p))).trans eqv0)
      exact ⟨{
        d := S'.d + 1
        e := eNew
        f := fNew
        e_mem := he_mem
        f_mem := hf_mem
        symp_ee := hsymp_ee
        symp_ff := hsymp_ff
        symp_ef := hsymp_ef
        equiv := eqvNew
        equiv_apply := fun r α β => by
          change (S'.equiv (eRad r, fun i => α i.succ, fun i => β i.succ)).1 +
              α 0 • e₀ + β 0 • f₀ =
            r.1 + (∑ i : Fin (S'.d + 1), α i • eNew i) +
              (∑ i : Fin (S'.d + 1), β i • fNew i)
          rw [S'.equiv_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
          change (r.1 + ∑ i : Fin S'.d, α i.succ • S'.e i + ∑ i : Fin S'.d, β i.succ • S'.f i) +
              α 0 • e₀ + β 0 • f₀ =
            r.1 + (α 0 • e₀ + ∑ i : Fin S'.d, α i.succ • S'.e i) +
              (β 0 • f₀ + ∑ i : Fin S'.d, β i.succ • S'.f i)
          abel }⟩

/-! ### Inner Product and Weyl Operators on `V → ℂ` -/

/-- Hermitian inner product `⟨u, w⟩ = ∑_x conj(u(x)) w(x)` on `V → ℂ`. -/
def innerV {p n : ℕ} [NeZero p] (u w : (Fin n → ZMod p) → ℂ) : ℂ :=
  ∑ x : Fin n → ZMod p, star (u x) * w x

/-- Squared `L^2` norm `‖u‖_2^2 = ∑_x ‖u(x)‖^2` on `V → ℂ`. -/
noncomputable def normSqV {p n : ℕ} [NeZero p] (u : (Fin n → ZMod p) → ℂ) : ℝ :=
  ∑ x : Fin n → ZMod p, ‖u x‖ ^ 2

lemma normSqV_nonneg {p n : ℕ} [NeZero p] (u : (Fin n → ZMod p) → ℂ) : 0 ≤ normSqV u :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma innerV_self {p n : ℕ} [NeZero p] (u : (Fin n → ZMod p) → ℂ) :
    innerV u u = (normSqV u : ℂ) := by
  unfold innerV normSqV
  push_cast
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [mul_comm, complex_mul_star_self]
  push_cast
  rfl

lemma innerV_smul_left {p n : ℕ} [NeZero p] (c : ℂ) (u w : (Fin n → ZMod p) → ℂ) :
    innerV (c • u) w = star c * innerV u w := by
  unfold innerV
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma innerV_smul_right {p n : ℕ} [NeZero p] (c : ℂ) (u w : (Fin n → ZMod p) → ℂ) :
    innerV u (c • w) = c * innerV u w := by
  unfold innerV
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma innerV_sum_left {p n : ℕ} [NeZero p] {ι : Type*} (s : Finset ι)
    (u : ι → (Fin n → ZMod p) → ℂ) (w : (Fin n → ZMod p) → ℂ) :
    innerV (∑ i ∈ s, u i) w = ∑ i ∈ s, innerV (u i) w := by
  unfold innerV
  simp_rw [Finset.sum_apply, star_sum, Finset.sum_mul]
  exact Finset.sum_comm

lemma innerV_sum_right {p n : ℕ} [NeZero p] {ι : Type*} (s : Finset ι)
    (u : (Fin n → ZMod p) → ℂ) (w : ι → (Fin n → ZMod p) → ℂ) :
    innerV u (∑ i ∈ s, w i) = ∑ i ∈ s, innerV u (w i) := by
  unfold innerV
  simp_rw [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Cauchy-Schwarz inequality `‖⟨u, w⟩‖^2 ≤ ‖u‖_2^2 * ‖w‖_2^2`. -/
lemma norm_innerV_sq_le {p n : ℕ} [NeZero p] (u w : (Fin n → ZMod p) → ℂ) :
    ‖innerV u w‖ ^ 2 ≤ normSqV u * normSqV w := by
  have h1 : ‖innerV u w‖ ≤ ∑ x : Fin n → ZMod p, ‖u x‖ * ‖w x‖ := by
    unfold innerV
    calc ‖∑ x, star (u x) * w x‖
        ≤ ∑ x, ‖star (u x) * w x‖ := norm_sum_le _ _
      _ = ∑ x, ‖u x‖ * ‖w x‖ := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [norm_mul, norm_star]
  have hsq : ‖innerV u w‖ ^ 2 ≤ (∑ x : Fin n → ZMod p, ‖u x‖ * ‖w x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖u x‖) (fun x => ‖w x‖))

/-- Weyl operator `(W_{a, k} u)(x) = e_p(-k · x) u(x + a)` on `V → ℂ`. -/
noncomputable def weylOp {p n : ℕ} [NeZero p]
    (z : (Fin n → ZMod p) × (Fin n → ZMod p))
    (u : (Fin n → ZMod p) → ℂ) (x : Fin n → ZMod p) : ℂ :=
  charP p (-dotV z.2 x) * u (x + z.1)

lemma weylOp_zero {p n : ℕ} [NeZero p] (u : (Fin n → ZMod p) → ℂ) :
    weylOp (0 : (Fin n → ZMod p) × (Fin n → ZMod p)) u = u := by
  funext x
  unfold weylOp
  simp [dotV_zero_left, charP_zero]

lemma weylOp_add_vec {p n : ℕ} [NeZero p]
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) (u w : (Fin n → ZMod p) → ℂ) :
    weylOp z (u + w) = weylOp z u + weylOp z w := by
  funext x; unfold weylOp; simp [mul_add]

lemma weylOp_smul_vec {p n : ℕ} [NeZero p]
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) (c : ℂ) (u : (Fin n → ZMod p) → ℂ) :
    weylOp z (c • u) = c • weylOp z u := by
  funext x; unfold weylOp; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma weylOp_sum_vec {p n : ℕ} [NeZero p] {ι : Type*} (s : Finset ι)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) (u : ι → (Fin n → ZMod p) → ℂ) :
    weylOp z (∑ i ∈ s, u i) = ∑ i ∈ s, weylOp z (u i) := by
  funext x; unfold weylOp; simp [Finset.sum_apply, Finset.mul_sum]

lemma weylOp_comp {p n : ℕ} [NeZero p]
    (z z' : (Fin n → ZMod p) × (Fin n → ZMod p)) (u : (Fin n → ZMod p) → ℂ) :
    weylOp z (weylOp z' u) = charP p (-dotV z'.2 z.1) • weylOp (z + z') u := by
  funext x
  unfold weylOp
  simp only [Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  have hch : charP p (-dotV z.2 x) * charP p (-dotV z'.2 (x + z.1)) =
      charP p (-dotV z'.2 z.1) * charP p (-dotV (z.2 + z'.2) x) := by
    rw [← charP_add, ← charP_add, dotV_add_right, dotV_add_left]
    congr 1; ring
  have hx : x + z.1 + z'.1 = x + (z.1 + z'.1) := add_assoc x z.1 z'.1
  rw [hx]
  calc charP p (-dotV z.2 x) * (charP p (-dotV z'.2 (x + z.1)) * u (x + (z.1 + z'.1)))
      = (charP p (-dotV z.2 x) * charP p (-dotV z'.2 (x + z.1))) * u (x + (z.1 + z'.1)) := by ring
    _ = (charP p (-dotV z'.2 z.1) * charP p (-dotV (z.2 + z'.2) x)) * u (x + (z.1 + z'.1)) := by rw [hch]
    _ = _ := by ring

/-- Weyl commutation relation `W_z W_{z'} = e_p(-[z, z']) W_{z'} W_z`. -/
lemma weylOp_comm {p n : ℕ} [NeZero p]
    (z z' : (Fin n → ZMod p) × (Fin n → ZMod p)) (u : (Fin n → ZMod p) → ℂ) :
    weylOp z (weylOp z' u) = charP p (-sympForm z z') • weylOp z' (weylOp z u) := by
  rw [weylOp_comp, weylOp_comp, add_comm z' z, smul_smul]
  congr 1
  rw [← charP_add]
  congr 1
  unfold sympForm
  rw [dotV_comm z'.2 z.1, dotV_comm z.2 z'.1]
  ring

/-- Unitarity of Weyl operators: `⟨W_z u, W_z w⟩ = ⟨u, w⟩`. -/
lemma weylOp_innerV {p n : ℕ} [NeZero p]
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) (u w : (Fin n → ZMod p) → ℂ) :
    innerV (weylOp z u) (weylOp z w) = innerV u w := by
  unfold innerV weylOp
  refine Fintype.sum_equiv (Equiv.addRight z.1) _ _ (fun x => ?_)
  change star (charP p (-dotV z.2 x) * u (x + z.1)) * (charP p (-dotV z.2 x) * w (x + z.1)) =
    star (u (x + z.1)) * w (x + z.1)
  rw [star_mul']
  have h1 : star (charP p (-dotV z.2 x)) * charP p (-dotV z.2 x) = 1 := by
    rw [mul_comm, complex_mul_star_self, norm_charP]; norm_num
  calc star (charP p (-dotV z.2 x)) * star (u (x + z.1)) * (charP p (-dotV z.2 x) * w (x + z.1))
      = (star (charP p (-dotV z.2 x)) * charP p (-dotV z.2 x)) * (star (u (x + z.1)) * w (x + z.1)) := by ring
    _ = star (u (x + z.1)) * w (x + z.1) := by rw [h1, one_mul]

lemma normSqV_weylOp {p n : ℕ} [NeZero p]
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) (u : (Fin n → ZMod p) → ℂ) :
    normSqV (weylOp z u) = normSqV u := by
  apply Complex.ofReal_inj.mp
  rw [← innerV_self, ← innerV_self]
  exact weylOp_innerV z u u

/-- For `v = f / √N`, `⟨v, W_z v⟩ = widehat{Delta_{z.1} f}(z.2)` and `‖⟨v, W_z v⟩‖^2 = w(z)`. -/
lemma innerV_weylOp_eq_fourierHat {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    let v : (Fin n → ZMod p) → ℂ := fun x =>
      ((Real.sqrt (Fintype.card (Fin n → ZMod p) : ℝ) : ℂ)⁻¹) * f x
    innerV v (weylOp z v) = fourierHat (deriv f z.1) z.2 := by
  intro v
  set Nr : ℝ := (Fintype.card (Fin n → ZMod p) : ℝ)
  have hNr : 0 < Nr := card_vec_pos_real p n
  have hsq : ((Real.sqrt Nr : ℂ)⁻¹) * ((Real.sqrt Nr : ℂ)⁻¹) = (Nr : ℂ)⁻¹ := by
    have h1 : (Real.sqrt Nr : ℂ) * (Real.sqrt Nr : ℂ) = (Nr : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (le_of_lt hNr)
    rw [← mul_inv, h1]
  have hstar_s : star ((Real.sqrt Nr : ℂ)⁻¹) = (Real.sqrt Nr : ℂ)⁻¹ := by
    simp
  unfold innerV weylOp fourierHat deriv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  dsimp only [v]
  rw [star_mul', hstar_s]
  calc (Real.sqrt Nr : ℂ)⁻¹ * star (f x) * (charP p (-dotV z.2 x) * ((Real.sqrt Nr : ℂ)⁻¹ * f (x + z.1)))
      = ((Real.sqrt Nr : ℂ)⁻¹ * (Real.sqrt Nr : ℂ)⁻¹) * (f (x + z.1) * star (f x) * charP p (-dotV z.2 x)) := by
        ring
    _ = (Nr : ℂ)⁻¹ * (f (x + z.1) * star (f x) * charP p (-dotV z.2 x)) := by rw [hsq]

lemma norm_innerV_weylOp_sq {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    let v : (Fin n → ZMod p) → ℂ := fun x =>
      ((Real.sqrt (Fintype.card (Fin n → ZMod p) : ℝ) : ℂ)⁻¹) * f x
    ‖innerV v (weylOp z v)‖ ^ 2 = u3Weight f z := by
  intro v
  rw [innerV_weylOp_eq_fourierHat f z]
  rfl

/-! ### Genuine Unitary Representation and Joint Eigenspaces of Any Isotropic Basis -/

/-- Phase factor making `(genPhase p z • W_z)^p = id` for all primes `p` (including `p = 2`). -/
noncomputable def genPhase (p : ℕ) {n : ℕ} (z : (Fin n → ZMod p) × (Fin n → ZMod p)) : ℂ :=
  if p = 2 ∧ dotV z.1 z.2 ≠ 0 then Complex.I else 1

lemma norm_genPhase (p : ℕ) {n : ℕ} (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    ‖genPhase p z‖ = 1 := by
  unfold genPhase
  split_ifs <;> simp

/-- Phase-adjusted Weyl generator `U_z = genPhase p z • W_z`. -/
noncomputable def genOp (p : ℕ) [NeZero p] {n : ℕ}
    (z : (Fin n → ZMod p) × (Fin n → ZMod p))
    (u : (Fin n → ZMod p) → ℂ) : (Fin n → ZMod p) → ℂ :=
  genPhase p z • weylOp z u

lemma genOp_smul_vec (p : ℕ) [NeZero p] {n : ℕ}
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) (c : ℂ) (u : (Fin n → ZMod p) → ℂ) :
    genOp p z (c • u) = c • genOp p z u := by
  unfold genOp; rw [weylOp_smul_vec, smul_comm]

lemma genOp_add_vec (p : ℕ) [NeZero p] {n : ℕ}
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) (u w : (Fin n → ZMod p) → ℂ) :
    genOp p z (u + w) = genOp p z u + genOp p z w := by
  unfold genOp; rw [weylOp_add_vec, smul_add]

lemma genOp_innerV (p : ℕ) [NeZero p] {n : ℕ}
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) (u w : (Fin n → ZMod p) → ℂ) :
    innerV (genOp p z u) (genOp p z w) = innerV u w := by
  unfold genOp
  rw [innerV_smul_left, innerV_smul_right, ← mul_assoc, mul_comm (star _) _,
    complex_mul_star_self, norm_genPhase]
  norm_num
  exact weylOp_innerV z u w

lemma weylOp_iterate {p n : ℕ} [NeZero p]
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) (k : ℕ) (u : (Fin n → ZMod p) → ℂ) :
    (weylOp z)^[k] u =
      charP p (-((k.choose 2 : ℕ) : ZMod p) * dotV z.2 z.1) • weylOp (k • z) u := by
  induction k with
  | zero =>
    simp [weylOp_zero, charP_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, weylOp_smul_vec, weylOp_comp, smul_smul]
    have hsmul : z + k • z = (k + 1) • z := by rw [add_nsmul, one_nsmul, add_comm]
    rw [hsmul]
    congr 1
    rw [← charP_add]
    congr 1
    have hch2 : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hkz2 : (k • z).2 = (k : ZMod p) • z.2 := by
      funext i; simp [nsmul_eq_mul]
    rw [hkz2, dotV_smul_left, hch2]
    push_cast
    ring

lemma genOp_iterate {p n : ℕ} [NeZero p]
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) (k : ℕ) (u : (Fin n → ZMod p) → ℂ) :
    (genOp p z)^[k] u =
      ((genPhase p z) ^ k * charP p (-((k.choose 2 : ℕ) : ZMod p) * dotV z.2 z.1)) •
        weylOp (k • z) u := by
  induction k with
  | zero => simp [weylOp_zero, charP_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold genOp
    rw [weylOp_smul_vec, smul_smul, weylOp_comp, smul_smul]
    have hsmul : z + k • z = (k + 1) • z := by rw [add_nsmul, one_nsmul, add_comm]
    rw [hsmul]
    congr 1
    have hch2 : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hkz2 : (k • z).2 = (k : ZMod p) • z.2 := by
      funext i; simp [nsmul_eq_mul]
    rw [hkz2, dotV_smul_left, hch2, pow_succ]
    have hch : charP p (-((k.choose 2 : ℕ) : ZMod p) * dotV z.2 z.1) *
        charP p (-((k : ZMod p) * dotV z.2 z.1)) =
        charP p (-(((k.choose 2 + k : ℕ) : ZMod p)) * dotV z.2 z.1) := by
      rw [← charP_add]; congr 1; push_cast; ring
    calc genPhase p z * ((genPhase p z) ^ k * charP p (-((k.choose 2 : ℕ) : ZMod p) * dotV z.2 z.1)) *
          charP p (-((k : ZMod p) * dotV z.2 z.1))
        = (genPhase p z) ^ k * genPhase p z *
          (charP p (-((k.choose 2 : ℕ) : ZMod p) * dotV z.2 z.1) *
            charP p (-((k : ZMod p) * dotV z.2 z.1))) := by ring
      _ = _ := by rw [hch]

/-- Period-`p` property: `(genOp p z)^[p] u = u` for every prime `p`. -/
lemma genOp_iterate_prime {p n : ℕ} [Fact (Nat.Prime p)]
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) (u : (Fin n → ZMod p) → ℂ) :
    (genOp p z)^[p] u = u := by
  have hp : Nat.Prime p := Fact.out
  rw [genOp_iterate]
  have hpz : p • z = 0 := by
    apply Prod.ext
    · exact isTorsion_pi (isTorsion_zmod p) z.1
    · exact isTorsion_pi (isTorsion_zmod p) z.2
  rw [hpz, weylOp_zero]
  suffices h1 : (genPhase p z) ^ p * charP p (-((p.choose 2 : ℕ) : ZMod p) * dotV z.2 z.1) = 1 by
    rw [h1, one_smul]
  by_cases hp2 : p = 2
  · subst hp2
    have hch2 : Nat.choose 2 2 = 1 := by decide
    rw [hch2]
    unfold genPhase
    by_cases hdot : dotV z.1 z.2 = 0
    · have hdot' : dotV z.2 z.1 = 0 := by rw [dotV_comm]; exact hdot
      simp [hdot, hdot', charP_zero]
    · have hdot1 : dotV z.1 z.2 = 1 := by
        generalize h : dotV z.1 z.2 = x at hdot ⊢
        fin_cases x
        · exact absurd rfl hdot
        · rfl
      have hdot1' : dotV z.2 z.1 = 1 := by rw [dotV_comm]; exact hdot1
      have hneg1 : -(1 : ZMod 2) = 1 := rfl
      have hite : (if 2 = 2 ∧ dotV z.1 z.2 ≠ 0 then Complex.I else 1) = Complex.I := by
        simp [hdot]
      rw [hite, Nat.cast_one, hneg1, one_mul, hdot1', Complex.I_sq, charP_two_one]
      norm_num
  · have hphase : genPhase p z = 1 := by unfold genPhase; simp [hp2]
    rw [hphase, one_pow, one_mul]
    have hodd : Odd p := hp.odd_of_ne_two hp2
    rcases hodd with ⟨m, rfl⟩
    have hdvd : (2 * m + 1) ∣ (2 * m + 1).choose 2 := by
      have h2 : (2 * m + 1).choose 2 = (2 * m + 1) * m := by
        rw [Nat.choose_two_right]
        have hsub : 2 * m + 1 - 1 = 2 * m := by omega
        rw [hsub, show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
      exact ⟨m, h2⟩
    have hzero : (((2 * m + 1).choose 2 : ℕ) : ZMod (2 * m + 1)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [hzero, neg_zero, zero_mul, charP_zero]

lemma genOp_iterate_mod {p n : ℕ} [Fact (Nat.Prime p)]
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) (k : ℕ) (u : (Fin n → ZMod p) → ℂ) :
    (genOp p z)^[k] u = (genOp p z)^[k % p] u := by
  have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
  conv_lhs => rw [hdiv, Function.iterate_add_apply]
  suffices hmul : ∀ q : ℕ, (genOp p z)^[p * q] ((genOp p z)^[k % p] u) = (genOp p z)^[k % p] u from
    hmul (k / p)
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, genOp_iterate_prime]

/-- Genuine unitary representation of an isotropic basis `v : Fin m → V × V`. -/
noncomputable def isoRep {p n : ℕ} [NeZero p] :
    {m : ℕ} → (Fin m → (Fin n → ZMod p) × (Fin n → ZMod p)) →
      (Fin m → ZMod p) → ((Fin n → ZMod p) → ℂ) → ((Fin n → ZMod p) → ℂ)
  | 0, _, _, u => u
  | _ + 1, v, c, u =>
      (genOp p (v 0))^[((c 0).val)] (isoRep (fun i => v i.succ) (fun i => c i.succ) u)

lemma isoRep_zero {p n m : ℕ} [NeZero p]
    (v : Fin m → (Fin n → ZMod p) × (Fin n → ZMod p)) (u : (Fin n → ZMod p) → ℂ) :
    isoRep v 0 u = u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [isoRep, Pi.zero_apply, ZMod.val_zero, Function.iterate_zero, id_eq]
    exact ih (fun i => v i.succ)

lemma isoRep_smul_vec {p n m : ℕ} [NeZero p]
    (v : Fin m → (Fin n → ZMod p) × (Fin n → ZMod p))
    (c : Fin m → ZMod p) (α : ℂ) (u : (Fin n → ZMod p) → ℂ) :
    isoRep v c (α • u) = α • isoRep v c u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [isoRep]
    rw [ih (fun i => v i.succ) (fun i => c i.succ)]
    generalize (c 0).val = k
    induction k with
    | zero => rfl
    | succ k ihk => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk, genOp_smul_vec]

lemma isoRep_add_vec {p n m : ℕ} [NeZero p]
    (v : Fin m → (Fin n → ZMod p) × (Fin n → ZMod p))
    (c : Fin m → ZMod p) (u w : (Fin n → ZMod p) → ℂ) :
    isoRep v c (u + w) = isoRep v c u + isoRep v c w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [isoRep]
    rw [ih (fun i => v i.succ) (fun i => c i.succ)]
    generalize (c 0).val = k
    induction k with
    | zero => rfl
    | succ k ihk =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ihk, genOp_add_vec]

lemma isoRep_sum_vec {p n m : ℕ} [NeZero p] {ι : Type*} (s : Finset ι)
    (v : Fin m → (Fin n → ZMod p) × (Fin n → ZMod p))
    (c : Fin m → ZMod p) (u : ι → (Fin n → ZMod p) → ℂ) :
    isoRep v c (∑ i ∈ s, u i) = ∑ i ∈ s, isoRep v c (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : isoRep v c (0 : (Fin n → ZMod p) → ℂ) = 0 := by
      have := isoRep_smul_vec v c 0 (0 : (Fin n → ZMod p) → ℂ)
      simpa using this
    simpa using h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, isoRep_add_vec, ih]

lemma isoRep_innerV {p n m : ℕ} [NeZero p]
    (v : Fin m → (Fin n → ZMod p) × (Fin n → ZMod p))
    (c : Fin m → ZMod p) (u w : (Fin n → ZMod p) → ℂ) :
    innerV (isoRep v c u) (isoRep v c w) = innerV u w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [isoRep]
    have hiter : ∀ (k : ℕ) (a b : (Fin n → ZMod p) → ℂ),
        innerV ((genOp p (v 0))^[k] a) ((genOp p (v 0))^[k] b) = innerV a b := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k ihk =>
        intro a b
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', genOp_innerV, ihk]
    rw [hiter, ih (fun i => v i.succ) (fun i => c i.succ)]

/-- Every `isoRep v c` differs from `weylOp (∑ i, c i • v i)` by a unit-modulus scalar. -/
lemma isoRep_exists_phase {p n m : ℕ} [NeZero p]
    (v : Fin m → (Fin n → ZMod p) × (Fin n → ZMod p)) (c : Fin m → ZMod p) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ u, isoRep v c u = θ • weylOp (∑ i : Fin m, c i • v i) u := by
  induction m with
  | zero =>
    refine ⟨1, norm_one, fun u => ?_⟩
    simp [isoRep, weylOp_zero]
  | succ m ih =>
    obtain ⟨θ₂, hθ₂, hrep₂⟩ := ih (fun i => v i.succ) (fun i => c i.succ)
    set z₀ := (c 0).val • v 0
    set zTail := ∑ i : Fin m, c i.succ • v i.succ
    set θ₁ := (genPhase p (v 0)) ^ ((c 0).val) *
      charP p (-((((c 0).val).choose 2 : ℕ) : ZMod p) * dotV (v 0).2 (v 0).1)
    set θ := θ₁ * θ₂ * charP p (-dotV zTail.2 z₀.1)
    have hθ₁ : ‖θ₁‖ = 1 := by
      simp [θ₁, norm_pow, norm_genPhase, norm_charP]
    refine ⟨θ, by simp [θ, hθ₁, hθ₂, norm_charP], fun u => ?_⟩
    simp only [isoRep]
    rw [hrep₂ u, genOp_iterate, weylOp_smul_vec, weylOp_comp, smul_smul, smul_smul]
    have hsum : z₀ + zTail = ∑ i : Fin (m + 1), c i • v i := by
      rw [Fin.sum_univ_succ]
      have hz0 : (c 0).val • v 0 = c 0 • v 0 := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
      dsimp only [z₀, zTail]
      rw [hz0]
    rw [hsum]

lemma isoRep_comm_weylOp {p n m : ℕ} [NeZero p]
    (v : Fin m → (Fin n → ZMod p) × (Fin n → ZMod p)) (c : Fin m → ZMod p)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) (u : (Fin n → ZMod p) → ℂ) :
    isoRep v c (weylOp z u) =
      charP p (-sympForm (∑ i : Fin m, c i • v i) z) • weylOp z (isoRep v c u) := by
  obtain ⟨θ, _, hθ⟩ := isoRep_exists_phase v c
  rw [hθ (weylOp z u), hθ u, weylOp_smul_vec, weylOp_comm, smul_smul, smul_smul, mul_comm]

lemma isoRep_comm_genOp {p n m : ℕ} [NeZero p]
    (v : Fin m → (Fin n → ZMod p) × (Fin n → ZMod p)) (c : Fin m → ZMod p)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) (hz : ∀ i, sympForm (v i) z = 0)
    (u : (Fin n → ZMod p) → ℂ) :
    isoRep v c (genOp p z u) = genOp p z (isoRep v c u) := by
  unfold genOp
  rw [isoRep_smul_vec, isoRep_comm_weylOp]
  have h0 : sympForm (∑ i : Fin m, c i • v i) z = 0 := by
    rw [sympForm_sum_left]
    exact Finset.sum_eq_zero (fun i _ => by rw [sympForm_smul_left, hz i, mul_zero])
  rw [h0, neg_zero, charP_zero, one_smul]

/-- Group representation property `isoRep v (c₁ + c₂) = isoRep v c₁ ∘ isoRep v c₂` for any
    isotropic family `v`. -/
lemma isoRep_add {p n m : ℕ} [Fact (Nat.Prime p)]
    (v : Fin m → (Fin n → ZMod p) × (Fin n → ZMod p))
    (hiso : ∀ i j, sympForm (v i) (v j) = 0)
    (c₁ c₂ : Fin m → ZMod p) (u : (Fin n → ZMod p) → ℂ) :
    isoRep v (c₁ + c₂) u = isoRep v c₁ (isoRep v c₂ u) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [isoRep, Pi.add_apply]
    have hcomm_iter : ∀ (k : ℕ) (w : (Fin n → ZMod p) → ℂ),
        isoRep (fun i => v i.succ) (fun i => c₁ i.succ) ((genOp p (v 0))^[k] w) =
          (genOp p (v 0))^[k] (isoRep (fun i => v i.succ) (fun i => c₁ i.succ) w) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro w
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          isoRep_comm_genOp _ _ (v 0) (fun i => hiso i.succ 0), ihk]
    rw [hcomm_iter, ← Function.iterate_add_apply,
      ← ih (fun i => v i.succ) (fun i j => hiso i.succ j.succ)
        (fun i => c₁ i.succ) (fun i => c₂ i.succ)]
    have hval : (c₁ 0 + c₂ 0).val = ((c₁ 0).val + (c₂ 0).val) % p := ZMod.val_add (c₁ 0) (c₂ 0)
    rw [hval, ← genOp_iterate_mod]
    rfl

/-- Explicit orthogonal projection onto the joint eigenspace of character `χ : Fin m → ZMod p`
    for an isotropic basis `v : Fin m → V × V`. -/
noncomputable def isoProj {p n m : ℕ} [NeZero p]
    (v : Fin m → (Fin n → ZMod p) × (Fin n → ZMod p))
    (χ : Fin m → ZMod p) (u : (Fin n → ZMod p) → ℂ) : (Fin n → ZMod p) → ℂ :=
  ((Fintype.card (Fin m → ZMod p) : ℂ))⁻¹ •
    ∑ c : Fin m → ZMod p, charP p (-dotV χ c) • isoRep v c u

lemma sum_isoProj {p n m : ℕ} [NeZero p]
    (v : Fin m → (Fin n → ZMod p) × (Fin n → ZMod p)) (u : (Fin n → ZMod p) → ℂ) :
    ∑ χ : Fin m → ZMod p, isoProj v χ u = u := by
  set M : ℂ := (Fintype.card (Fin m → ZMod p) : ℂ)
  have hM : M ≠ 0 := card_vec_ne_zero_complex p m
  funext x
  unfold isoProj
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ c : Fin m → ZMod p,
      ∑ χ : Fin m → ZMod p, charP p (-dotV χ c) * isoRep v c u x =
        if c = 0 then M * u x else 0 := by
    intro c
    rw [← Finset.sum_mul]
    have hch : ∀ χ : Fin m → ZMod p, charP p (-dotV χ c) = charP p (dotV (-c) χ) := fun χ => by
      rw [dotV_neg_left, dotV_comm]
    simp_rw [hch, sum_charP_dotV]
    by_cases hc : c = 0
    · subst hc; simp [M, isoRep_zero]
    · have hne : -c ≠ 0 := neg_ne_zero.mpr hc
      simp [hc, hne]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ 0]
  simp only [Finset.mem_univ, ↓reduceIte]
  change M⁻¹ * (M * u x) = u x
  field_simp [hM]

lemma isoRep_isoProj {p n m : ℕ} [Fact (Nat.Prime p)]
    (v : Fin m → (Fin n → ZMod p) × (Fin n → ZMod p))
    (hiso : ∀ i j, sympForm (v i) (v j) = 0)
    (c χ : Fin m → ZMod p) (u : (Fin n → ZMod p) → ℂ) :
    isoRep v c (isoProj v χ u) = charP p (dotV χ c) • isoProj v χ u := by
  unfold isoProj
  rw [isoRep_smul_vec, isoRep_sum_vec, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft c) _ _ (fun c' => ?_)
  change isoRep v c (charP p (-dotV χ c') • isoRep v c' u) =
    charP p (dotV χ c) • (charP p (-dotV χ (c + c')) • isoRep v (c + c') u)
  rw [isoRep_smul_vec, ← isoRep_add v hiso c c' u, smul_smul, ← charP_add]
  congr 2
  rw [dotV_add_right]
  ring

lemma innerV_isoProj_eq_zero {p n m : ℕ} [Fact (Nat.Prime p)]
    (v : Fin m → (Fin n → ZMod p) × (Fin n → ZMod p))
    (hiso : ∀ i j, sympForm (v i) (v j) = 0)
    {χ χ' : Fin m → ZMod p} (hne : χ ≠ χ') (u w : (Fin n → ZMod p) → ℂ) :
    innerV (isoProj v χ u) (isoProj v χ' w) = 0 := by
  have hex : ∃ c : Fin m → ZMod p, dotV (χ' - χ) c ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (sub_eq_zero.mp (eq_zero_of_forall_dotV_eq_zero hall)).symm
  rcases hex with ⟨c, hc⟩
  have hunit : innerV (isoProj v χ u) (isoProj v χ' w) =
      charP p (dotV (χ' - χ) c) * innerV (isoProj v χ u) (isoProj v χ' w) := by
    calc innerV (isoProj v χ u) (isoProj v χ' w)
        = innerV (isoRep v c (isoProj v χ u)) (isoRep v c (isoProj v χ' w)) :=
            (isoRep_innerV v c _ _).symm
      _ = innerV (charP p (dotV χ c) • isoProj v χ u) (charP p (dotV χ' c) • isoProj v χ' w) := by
            rw [isoRep_isoProj v hiso, isoRep_isoProj v hiso]
      _ = star (charP p (dotV χ c)) * (charP p (dotV χ' c) * innerV (isoProj v χ u) (isoProj v χ' w)) := by
            rw [innerV_smul_left, innerV_smul_right]
      _ = charP p (dotV (χ' - χ) c) * innerV (isoProj v χ u) (isoProj v χ' w) := by
            rw [← mul_assoc, star_charP, ← charP_add, dotV_sub_left]
            congr 2; ring
  have hmul : (1 - charP p (dotV (χ' - χ) c)) * innerV (isoProj v χ u) (isoProj v χ' w) = 0 := by
    linear_combination hunit
  have h1ne : 1 - charP p (dotV (χ' - χ) c) ≠ 0 := by
    intro h0
    exact hc ((charP_eq_one_iff p _).mp (sub_eq_zero.mp h0).symm)
  exact (mul_eq_zero.mp hmul).resolve_left h1ne

lemma sum_normSqV_isoProj {p n m : ℕ} [Fact (Nat.Prime p)]
    (v : Fin m → (Fin n → ZMod p) × (Fin n → ZMod p))
    (hiso : ∀ i j, sympForm (v i) (v j) = 0) (u : (Fin n → ZMod p) → ℂ) :
    ∑ χ : Fin m → ZMod p, normSqV (isoProj v χ u) = normSqV u := by
  apply Complex.ofReal_inj.mp
  push_cast
  simp_rw [← innerV_self]
  conv_rhs => rw [← sum_isoProj v u, innerV_sum_left]
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  rw [innerV_sum_right]
  symm
  rw [Finset.sum_eq_single χ]
  · intro χ' _ hne
    exact innerV_isoProj_eq_zero v hiso hne.symm u u
  · intro h; exact absurd (Finset.mem_univ χ) h

/-- Master Weyl-Parseval identity for any isotropic basis `v : Fin m → V × V` and any shift `z`
    with pairing `β i = [v_i, z]`:
    `∑_c ‖⟨u, W_{∑ c_i v_i + z} u⟩‖^2 = p^m ∑_χ ‖⟨u_{χ - β}, W_z u_χ⟩‖^2`. -/
theorem sum_norm_innerV_weylOp_isoBasis {p n m : ℕ} [Fact (Nat.Prime p)]
    (v : Fin m → (Fin n → ZMod p) × (Fin n → ZMod p))
    (hiso : ∀ i j, sympForm (v i) (v j) = 0)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p))
    (β : Fin m → ZMod p) (hβ : ∀ i, sympForm (v i) z = β i)
    (u : (Fin n → ZMod p) → ℂ) :
    ∑ c : Fin m → ZMod p, ‖innerV u (weylOp ((∑ i : Fin m, c i • v i) + z) u)‖ ^ 2 =
      (p ^ m : ℝ) * ∑ χ : Fin m → ZMod p,
        ‖innerV (isoProj v (χ - β) u) (weylOp z (isoProj v χ u))‖ ^ 2 := by
  -- Step 1: W_z shifts the χ-eigenspace into the (χ - β)-eigenspace, so it is orthogonal
  -- to isoProj v χ' u for all χ' ≠ χ - β.
  have horth : ∀ (χ χ' : Fin m → ZMod p), χ' ≠ χ - β →
      innerV (isoProj v χ' u) (weylOp z (isoProj v χ u)) = 0 := by
    intro χ χ' hne
    have hex : ∃ c : Fin m → ZMod p, dotV ((χ - β) - χ') c ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (sub_eq_zero.mp (eq_zero_of_forall_dotV_eq_zero hall)).symm
    rcases hex with ⟨c, hc⟩
    have hsymp_c : sympForm (∑ i : Fin m, c i • v i) z = dotV β c := by
      rw [sympForm_sum_left]
      unfold dotV
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sympForm_smul_left, hβ i, mul_comm]
    have heig : isoRep v c (weylOp z (isoProj v χ u)) =
        charP p (dotV (χ - β) c) • weylOp z (isoProj v χ u) := by
      rw [isoRep_comm_weylOp, hsymp_c, isoRep_isoProj v hiso, weylOp_smul_vec, smul_smul,
        ← charP_add, dotV_sub_left]
      congr 2; ring
    have hunit : innerV (isoProj v χ' u) (weylOp z (isoProj v χ u)) =
        charP p (dotV ((χ - β) - χ') c) * innerV (isoProj v χ' u) (weylOp z (isoProj v χ u)) := by
      calc innerV (isoProj v χ' u) (weylOp z (isoProj v χ u))
          = innerV (isoRep v c (isoProj v χ' u)) (isoRep v c (weylOp z (isoProj v χ u))) :=
              (isoRep_innerV v c _ _).symm
        _ = innerV (charP p (dotV χ' c) • isoProj v χ' u)
              (charP p (dotV (χ - β) c) • weylOp z (isoProj v χ u)) := by
              rw [isoRep_isoProj v hiso, heig]
        _ = star (charP p (dotV χ' c)) *
              (charP p (dotV (χ - β) c) * innerV (isoProj v χ' u) (weylOp z (isoProj v χ u))) := by
              rw [innerV_smul_left, innerV_smul_right]
        _ = charP p (dotV ((χ - β) - χ') c) * innerV (isoProj v χ' u) (weylOp z (isoProj v χ u)) := by
              rw [← mul_assoc, star_charP, ← charP_add, dotV_sub_left, dotV_sub_left, dotV_sub_left]
              congr 2; ring
    have hmul : (1 - charP p (dotV ((χ - β) - χ') c)) *
        innerV (isoProj v χ' u) (weylOp z (isoProj v χ u)) = 0 := by linear_combination hunit
    have h1ne : 1 - charP p (dotV ((χ - β) - χ') c) ≠ 0 := by
      intro h0
      exact hc ((charP_eq_one_iff p _).mp (sub_eq_zero.mp h0).symm)
    exact (mul_eq_zero.mp hmul).resolve_left h1ne
  -- Step 2: Express ‖⟨u, W_{∑ c_i v_i + z} u⟩‖^2 = ‖∑_χ e_p((χ - β)·c) ⟨u_{χ-β}, W_z u_χ⟩‖^2.
  have hnorm_c : ∀ c : Fin m → ZMod p,
      ‖innerV u (weylOp ((∑ i : Fin m, c i • v i) + z) u)‖ ^ 2 =
        ‖∑ χ : Fin m → ZMod p, charP p (dotV (χ - β) c) *
            innerV (isoProj v (χ - β) u) (weylOp z (isoProj v χ u))‖ ^ 2 := by
    intro c
    obtain ⟨θ, hθnorm, hθ⟩ := isoRep_exists_phase v c
    have hrep_eq : isoRep v c (weylOp z u) =
        (θ * charP p (-dotV z.2 (∑ i : Fin m, c i • v i).1)) •
          weylOp ((∑ i : Fin m, c i • v i) + z) u := by
      rw [hθ (weylOp z u), weylOp_comp, smul_smul]
    have hnorm_eq : ‖innerV u (isoRep v c (weylOp z u))‖ =
        ‖innerV u (weylOp ((∑ i : Fin m, c i • v i) + z) u)‖ := by
      rw [hrep_eq, innerV_smul_right, norm_mul, norm_mul, hθnorm, norm_charP, one_mul, one_mul]
    rw [← hnorm_eq]
    congr 2
    have hsymp_c : sympForm (∑ i : Fin m, c i • v i) z = dotV β c := by
      rw [sympForm_sum_left]
      unfold dotV
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sympForm_smul_left, hβ i, mul_comm]
    conv_lhs =>
      rw [← sum_isoProj v u, weylOp_sum_vec, isoRep_sum_vec, innerV_sum_left]
    have hterm_chi : ∀ χ : Fin m → ZMod p,
        isoRep v c (weylOp z (isoProj v χ u)) =
          charP p (dotV (χ - β) c) • weylOp z (isoProj v χ u) := fun χ => by
      rw [isoRep_comm_weylOp, hsymp_c, isoRep_isoProj v hiso, weylOp_smul_vec, smul_smul,
        ← charP_add, dotV_sub_left]
      congr 2; ring
    simp_rw [hterm_chi, innerV_sum_right, innerV_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [Finset.sum_eq_single (χ - β)]
    · intro χ' _ hne
      rw [horth χ χ' hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 3: Sum over c : Fin m → ZMod p using character orthogonality.
  simp_rw [hnorm_c]
  set α : (Fin m → ZMod p) → ℂ := fun χ =>
    innerV (isoProj v (χ - β) u) (weylOp z (isoProj v χ u))
  apply Complex.ofReal_inj.mp
  push_cast
  have hnorm_sq : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 = w * star w := fun w => by
    have := (complex_mul_star_self w).symm; push_cast at this; exact this
  simp_rw [hnorm_sq]
  have hexp : ∀ c : Fin m → ZMod p,
      (∑ χ, charP p (dotV (χ - β) c) * α χ) * star (∑ χ', charP p (dotV (χ' - β) c) * α χ') =
        ∑ χ, ∑ χ', α χ * star (α χ') * charP p (dotV (χ - χ') c) := by
    intro c
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun χ _ => Finset.sum_congr rfl (fun χ' _ => ?_))
    rw [star_mul', star_charP]
    have hch : charP p (dotV (χ - β) c) * charP p (-dotV (χ' - β) c) =
        charP p (dotV (χ - χ') c) := by
      rw [← charP_add, dotV_sub_left, dotV_sub_left, dotV_sub_left]; congr 1; ring
    calc charP p (dotV (χ - β) c) * α χ * (charP p (-dotV (χ' - β) c) * star (α χ'))
        = α χ * star (α χ') * (charP p (dotV (χ - β) c) * charP p (-dotV (χ' - β) c)) := by ring
      _ = α χ * star (α χ') * charP p (dotV (χ - χ') c) := by rw [hch]
  rw [Finset.sum_congr rfl (fun c _ => hexp c)]
  rw [Finset.sum_comm]
  have hcard_m : (Fintype.card (Fin m → ZMod p) : ℂ) = (p : ℂ) ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  rw [Finset.sum_comm]
  have hinner : ∀ χ' : Fin m → ZMod p,
      ∑ c : Fin m → ZMod p, α χ * star (α χ') * charP p (dotV (χ - χ') c) =
        if χ' = χ then (p : ℂ) ^ m * (α χ * star (α χ)) else 0 := by
    intro χ'
    rw [← Finset.mul_sum, sum_charP_dotV, hcard_m]
    by_cases hEq : χ' = χ
    · subst hEq; simp; ring
    · have hne : χ - χ' ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
      simp [hEq, hne]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ χ]
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

/-- Existence of an explicit finite `ZMod p`-basis for any subgroup of a finite `ZMod p`-module. -/
lemma exists_basis_addSubgroup {p : ℕ} [Fact (Nat.Prime p)] {M : Type*} [AddCommGroup M]
    [Fintype M] [Module (ZMod p) M] (R : AddSubgroup M) :
    ∃ (m : ℕ) (v : Fin m → M) (eqv : (Fin m → ZMod p) ≃ ↥R),
      (∀ i, v i ∈ R) ∧
      (∀ c : Fin m → ZMod p, (eqv c).1 = ∑ i : Fin m, c i • v i) ∧
      Nat.card ↥R = p ^ m := by
  let Rsub : Submodule (ZMod p) M := addSubgroupToSubmodule (p := p) R
  let bR := Module.finBasis (ZMod p) Rsub
  let mR := Module.finrank (ZMod p) Rsub
  let vR : Fin mR → M := fun i => (bR i).1
  let eqvR : (Fin mR → ZMod p) ≃ ↥R :=
    { toFun := fun c => ⟨(bR.equivFun.symm c).1, (bR.equivFun.symm c).2⟩
      invFun := fun r => bR.equivFun ⟨r.1, r.2⟩
      left_inv := fun c => bR.equivFun.apply_symm_apply c
      right_inv := fun r => Subtype.ext (congrArg Subtype.val (bR.equivFun.symm_apply_apply ⟨r.1, r.2⟩)) }
  refine ⟨mR, vR, eqvR, fun i => (bR i).2, fun c => ?_, ?_⟩
  · change (bR.equivFun.symm c).1 = _
    have h1 : bR.equivFun.symm c = ∑ i : Fin mR, c i • bR i := bR.equivFun_symm_apply c
    rw [h1]
    simp [vR]
  · rw [← Nat.card_congr eqvR, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Isotropic reduction inequality (eq. 7.3):
    for any subgroup `H ≤ V × V` with radical `R = H ∩ H^⊥` and `s = √(|H|/|R|)`,
    `∑_{z ∈ H} w(z) ≤ s * ∑_{r ∈ R} w(r)`, and consequently
    `(∑_{z ∈ H} w(z))^2 ≤ |H| * ∑_{r ∈ R} w(r)`. -/
theorem sum_u3Weight_le_mul_rad {p n : ℕ} [Fact (Nat.Prime p)]
    (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p))) :
    let R := sympRad H
    (∑ z ∈ subgroupFinset H, u3Weight f z) ^ 2 ≤
      (Nat.card ↥H : ℝ) * ∑ r ∈ subgroupFinset R, u3Weight f r := by
  intro R
  have : Fintype ↥R := Fintype.ofFinite _
  let W := (Fin n → ZMod p) × (Fin n → ZMod p)
  obtain ⟨S⟩ := nonempty_sympDecomp H
  obtain ⟨mR, vR, eqvR, hvR_mem, heqvR_val, hcardR_nat⟩ := exists_basis_addSubgroup (p := p) R
  have hvR_iso : ∀ i j, sympForm (vR i) (vR j) = 0 := fun i j =>
    sympRad_isotropic H (hvR_mem i) (hvR_mem j)
  have hcardR : (Nat.card ↥R : ℝ) = (p ^ mR : ℝ) := by exact_mod_cast hcardR_nat
  -- Vector v = f / √N with ‖⟨v, W_z v⟩‖^2 = w(z).
  let v : (Fin n → ZMod p) → ℂ := fun x =>
    ((Real.sqrt (Fintype.card (Fin n → ZMod p) : ℝ) : ℂ)⁻¹) * f x
  -- Step 1: For any z ∈ H, ∑_{r ∈ R} w(r + z) = |R| ∑_{χ_R} ‖⟨v_{χ_R}, W_z v_{χ_R}⟩‖^2.
  have hR_sum : ∀ z : W, z ∈ H →
      ∑ r ∈ subgroupFinset R, u3Weight f (r + z) =
        (p ^ mR : ℝ) * ∑ χ : Fin mR → ZMod p,
          ‖innerV (isoProj vR χ v) (weylOp z (isoProj vR χ v))‖ ^ 2 := by
    intro z hzH
    have hbij : ∑ r ∈ subgroupFinset R, u3Weight f (r + z) =
        ∑ c : Fin mR → ZMod p, ‖innerV v (weylOp ((∑ i : Fin mR, c i • vR i) + z) v)‖ ^ 2 := by
      symm
      refine Finset.sum_bij (fun c _ => (eqvR c).1) ?_ ?_ ?_ ?_
      · intro c _; exact (mem_subgroupFinset R _).mpr (eqvR c).2
      · intro c₁ _ c₂ _ heq; exact eqvR.injective (Subtype.ext heq)
      · intro r hr
        exact ⟨eqvR.symm ⟨r, (mem_subgroupFinset R r).mp hr⟩, Finset.mem_univ _,
          congrArg Subtype.val (eqvR.apply_symm_apply ⟨r, (mem_subgroupFinset R r).mp hr⟩)⟩
      · intro c _
        rw [heqvR_val c, norm_innerV_weylOp_sq f]
    rw [hbij]
    have hmaster := sum_norm_innerV_weylOp_isoBasis vR hvR_iso z 0
      (fun i => (hvR_mem i).2 z hzH) v
    simpa only [sub_zero] using hmaster
  -- Step 2: For any u : V → ℂ, ∑_{α, β} ‖⟨u, W_{e(α) + f(β)} u⟩‖^2 ≤ p^d * (normSqV u)^2.
  have hEF_bound : ∀ u : (Fin n → ZMod p) → ℂ,
      ∑ β : Fin S.d → ZMod p, ∑ α : Fin S.d → ZMod p,
          ‖innerV u (weylOp ((∑ i : Fin S.d, α i • S.e i) + (∑ i : Fin S.d, β i • S.f i)) u)‖ ^ 2 ≤
        (p ^ S.d : ℝ) * (normSqV u) ^ 2 := by
    intro u
    have hinner : ∀ β : Fin S.d → ZMod p,
        ∑ α : Fin S.d → ZMod p,
            ‖innerV u (weylOp ((∑ i : Fin S.d, α i • S.e i) + (∑ i : Fin S.d, β i • S.f i)) u)‖ ^ 2 ≤
          (p ^ S.d : ℝ) * ∑ χ : Fin S.d → ZMod p,
            normSqV (isoProj S.e (χ - β) u) * normSqV (isoProj S.e χ u) := by
      intro β
      have hpair : ∀ i : Fin S.d, sympForm (S.e i) (∑ j : Fin S.d, β j • S.f j) = β i := by
        intro i
        rw [sympForm_sum_right]
        rw [Finset.sum_eq_single i]
        · rw [sympForm_smul_right, S.symp_ef i i]; simp
        · intro j _ hji; rw [sympForm_smul_right, S.symp_ef i j]; simp [hji.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [sum_norm_innerV_weylOp_isoBasis S.e S.symp_ee _ β hpair u]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => ?_)) (by positivity)
      calc ‖innerV (isoProj S.e (χ - β) u) (weylOp _ (isoProj S.e χ u))‖ ^ 2
          ≤ normSqV (isoProj S.e (χ - β) u) * normSqV (weylOp _ (isoProj S.e χ u)) :=
            norm_innerV_sq_le _ _
        _ = normSqV (isoProj S.e (χ - β) u) * normSqV (isoProj S.e χ u) := by rw [normSqV_weylOp]
    calc ∑ β : Fin S.d → ZMod p, ∑ α : Fin S.d → ZMod p,
            ‖innerV u (weylOp ((∑ i : Fin S.d, α i • S.e i) + (∑ i : Fin S.d, β i • S.f i)) u)‖ ^ 2
        ≤ ∑ β : Fin S.d → ZMod p, (p ^ S.d : ℝ) * ∑ χ : Fin S.d → ZMod p,
            normSqV (isoProj S.e (χ - β) u) * normSqV (isoProj S.e χ u) :=
          Finset.sum_le_sum (fun β _ => hinner β)
      _ = (p ^ S.d : ℝ) * ∑ χ : Fin S.d → ZMod p,
            (∑ β : Fin S.d → ZMod p, normSqV (isoProj S.e (χ - β) u)) *
              normSqV (isoProj S.e χ u) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl (fun χ _ => (Finset.sum_mul _ _ _).symm)
      _ = (p ^ S.d : ℝ) * (normSqV u) ^ 2 := by
          congr 1
          have hshift : ∀ χ : Fin S.d → ZMod p,
              ∑ β : Fin S.d → ZMod p, normSqV (isoProj S.e (χ - β) u) = normSqV u := fun χ => by
            calc ∑ β : Fin S.d → ZMod p, normSqV (isoProj S.e (χ - β) u)
                = ∑ χ' : Fin S.d → ZMod p, normSqV (isoProj S.e χ' u) :=
                  Fintype.sum_equiv (Equiv.subLeft χ) _ _ (fun _ => rfl)
              _ = normSqV u := sum_normSqV_isoProj S.e S.symp_ee u
          simp_rw [hshift, ← Finset.mul_sum, sum_normSqV_isoProj S.e S.symp_ee u, sq]
  -- Step 3: Sum over H = R ⊕ E ⊕ F_0 to get ∑_H w ≤ p^d * ∑_R w.
  have hH_split : ∑ z ∈ subgroupFinset H, u3Weight f z =
      ∑ β : Fin S.d → ZMod p, ∑ α : Fin S.d → ZMod p, ∑ r ∈ subgroupFinset R,
        u3Weight f (r + ((∑ i : Fin S.d, α i • S.e i) + (∑ i : Fin S.d, β i • S.f i))) := by
    have hbij1 : ∑ z ∈ subgroupFinset H, u3Weight f z =
        ∑ t : ↥R × (Fin S.d → ZMod p) × (Fin S.d → ZMod p),
          u3Weight f (t.1.1 + ((∑ i : Fin S.d, t.2.1 i • S.e i) + (∑ i : Fin S.d, t.2.2 i • S.f i))) := by
      symm
      refine Finset.sum_bij (fun t _ => (S.equiv t).1) ?_ ?_ ?_ ?_
      · intro t _; exact (mem_subgroupFinset H _).mpr (S.equiv t).2
      · intro t₁ _ t₂ _ heq; exact S.equiv.injective (Subtype.ext heq)
      · intro z hz
        exact ⟨S.equiv.symm ⟨z, (mem_subgroupFinset H z).mp hz⟩, Finset.mem_univ _,
          congrArg Subtype.val (S.equiv.apply_symm_apply ⟨z, (mem_subgroupFinset H z).mp hz⟩)⟩
      · intro ⟨r, α, β⟩ _
        rw [S.equiv_apply r α β, add_assoc]
    rw [hbij1, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun β _ => Finset.sum_congr rfl (fun α _ => ?_))
    refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
    · intro r _; exact (mem_subgroupFinset R r.1).mpr r.2
    · intro r₁ _ r₂ _ heq; exact Subtype.ext heq
    · intro r hr; exact ⟨⟨r, (mem_subgroupFinset R r).mp hr⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hR_zero : ∑ r ∈ subgroupFinset R, u3Weight f r =
      (p ^ mR : ℝ) * ∑ χ : Fin mR → ZMod p, (normSqV (isoProj vR χ v)) ^ 2 := by
    have h0 := hR_sum 0 H.zero_mem
    simp only [add_zero, weylOp_zero] at h0
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [innerV_self, Complex.norm_of_nonneg (normSqV_nonneg _)]
  have hmain : ∑ z ∈ subgroupFinset H, u3Weight f z ≤
      (p ^ S.d : ℝ) * ∑ r ∈ subgroupFinset R, u3Weight f r := by
    rw [hH_split, hR_zero]
    have hmem_ef : ∀ (α β : Fin S.d → ZMod p),
        (∑ i : Fin S.d, α i • S.e i) + (∑ i : Fin S.d, β i • S.f i) ∈ H := fun α β =>
      H.add_mem (sum_smul_mem_addSubgroup H Finset.univ α S.e (fun i _ => S.e_mem i))
        (sum_smul_mem_addSubgroup H Finset.univ β S.f (fun i _ => S.f_mem i))
    have hrew : ∑ β : Fin S.d → ZMod p, ∑ α : Fin S.d → ZMod p, ∑ r ∈ subgroupFinset R,
          u3Weight f (r + ((∑ i : Fin S.d, α i • S.e i) + (∑ i : Fin S.d, β i • S.f i))) =
        (p ^ mR : ℝ) * ∑ χ : Fin mR → ZMod p, ∑ β : Fin S.d → ZMod p, ∑ α : Fin S.d → ZMod p,
          ‖innerV (isoProj vR χ v)
            (weylOp ((∑ i : Fin S.d, α i • S.e i) + (∑ i : Fin S.d, β i • S.f i))
              (isoProj vR χ v))‖ ^ 2 := by
      have h1 : ∀ (β α : Fin S.d → ZMod p), ∑ r ∈ subgroupFinset R,
            u3Weight f (r + ((∑ i : Fin S.d, α i • S.e i) + (∑ i : Fin S.d, β i • S.f i))) =
          (p ^ mR : ℝ) * ∑ χ : Fin mR → ZMod p,
            ‖innerV (isoProj vR χ v)
              (weylOp ((∑ i : Fin S.d, α i • S.e i) + (∑ i : Fin S.d, β i • S.f i))
                (isoProj vR χ v))‖ ^ 2 := fun β α => hR_sum _ (hmem_ef α β)
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      have h2 : ∀ (β : Fin S.d → ZMod p), ∑ α : Fin S.d → ZMod p, ∑ χ : Fin mR → ZMod p,
            ‖innerV (isoProj vR χ v)
              (weylOp ((∑ i : Fin S.d, α i • S.e i) + (∑ i : Fin S.d, β i • S.f i))
                (isoProj vR χ v))‖ ^ 2 =
          ∑ χ : Fin mR → ZMod p, ∑ α : Fin S.d → ZMod p,
            ‖innerV (isoProj vR χ v)
              (weylOp ((∑ i : Fin S.d, α i • S.e i) + (∑ i : Fin S.d, β i • S.f i))
                (isoProj vR χ v))‖ ^ 2 := fun _ => Finset.sum_comm
      simp_rw [h2]
      exact Finset.sum_comm
    rw [hrew]
    calc (p ^ mR : ℝ) * ∑ χ : Fin mR → ZMod p, ∑ β : Fin S.d → ZMod p, ∑ α : Fin S.d → ZMod p,
            ‖innerV (isoProj vR χ v)
              (weylOp ((∑ i : Fin S.d, α i • S.e i) + (∑ i : Fin S.d, β i • S.f i))
                (isoProj vR χ v))‖ ^ 2
        ≤ (p ^ mR : ℝ) * ∑ χ : Fin mR → ZMod p, (p ^ S.d : ℝ) * (normSqV (isoProj vR χ v)) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun χ _ => hEF_bound (isoProj vR χ v))) (by positivity)
      _ = (p ^ S.d : ℝ) * ((p ^ mR : ℝ) * ∑ χ : Fin mR → ZMod p, (normSqV (isoProj vR χ v)) ^ 2) := by
          rw [← Finset.mul_sum]; ring
  -- Step 4: Combine ∑_H w ≤ p^d * ∑_R w with ∑_R w ≤ |R| and |H| = |R| * (p^d)^2.
  have hR_le_card : ∑ r ∈ subgroupFinset R, u3Weight f r ≤ (Nat.card ↥R : ℝ) := by
    calc ∑ r ∈ subgroupFinset R, u3Weight f r
        ≤ ∑ _r ∈ subgroupFinset R, (1 : ℝ) :=
          Finset.sum_le_sum (fun r _ => u3Weight_le_one f hf r)
      _ = (Nat.card ↥R : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_subgroupFinset]
  have hsumH_nn : 0 ≤ ∑ z ∈ subgroupFinset H, u3Weight f z :=
    Finset.sum_nonneg (fun z _ => u3Weight_nonneg f z)
  have hsumR_nn : 0 ≤ ∑ r ∈ subgroupFinset R, u3Weight f r :=
    Finset.sum_nonneg (fun r _ => u3Weight_nonneg f r)
  have hcardH : (Nat.card ↥H : ℝ) = (Nat.card ↥R : ℝ) * ((p ^ S.d : ℝ) ^ 2) := by
    exact_mod_cast S.card_eq
  calc (∑ z ∈ subgroupFinset H, u3Weight f z) ^ 2
      ≤ ((p ^ S.d : ℝ) * ∑ r ∈ subgroupFinset R, u3Weight f r) ^ 2 :=
        pow_le_pow_left₀ hsumH_nn hmain 2
    _ = ((p ^ S.d : ℝ) ^ 2 * ∑ r ∈ subgroupFinset R, u3Weight f r) *
          (∑ r ∈ subgroupFinset R, u3Weight f r) := by ring
    _ ≤ ((p ^ S.d : ℝ) ^ 2 * ∑ r ∈ subgroupFinset R, u3Weight f r) * (Nat.card ↥R : ℝ) :=
        mul_le_mul_of_nonneg_left hR_le_card (by positivity)
    _ = (Nat.card ↥H : ℝ) * ∑ r ∈ subgroupFinset R, u3Weight f r := by rw [hcardH]; ring

/-- Subgroup-mass form of isotropic reduction (eq. 7.3):
    `P(R) ≥ N * P(H)^2 / |H|`. -/
theorem subgroupMass_sympRad_ge {p n : ℕ} [Fact (Nat.Prime p)]
    (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f)
    (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p))) :
    (Fintype.card (Fin n → ZMod p) : ℝ) * (subgroupMass (u3SubLaw f hf hpos) H) ^ 2 /
        (Nat.card ↥H : ℝ) ≤
      subgroupMass (u3SubLaw f hf hpos) (sympRad H) := by
  set N : ℝ := (Fintype.card (Fin n → ZMod p) : ℝ)
  have hNpos : 0 < N := card_vec_pos_real p n
  have hHpos : (0 : ℝ) < (Nat.card ↥H : ℝ) := by
    rw [← card_subgroupFinset]; exact Nat.cast_pos.mpr (subgroupFinset_nonempty H).card_pos
  have hPH : subgroupMass (u3SubLaw f hf hpos) H =
      (∑ z ∈ subgroupFinset H, u3Weight f z) / N := by
    rw [subgroupMass_eq_sum]; unfold u3SubLaw; simp only; rw [← Finset.sum_div]
  have hPR : subgroupMass (u3SubLaw f hf hpos) (sympRad H) =
      (∑ r ∈ subgroupFinset (sympRad H), u3Weight f r) / N := by
    rw [subgroupMass_eq_sum]; unfold u3SubLaw; simp only; rw [← Finset.sum_div]
  rw [hPH, hPR, div_le_div_iff₀ hHpos hNpos]
  have hsq := sum_u3Weight_le_mul_rad f hf H
  have hlhs : N * ((∑ z ∈ subgroupFinset H, u3Weight f z) / N) ^ 2 * N =
      (∑ z ∈ subgroupFinset H, u3Weight f z) ^ 2 := by
    field_simp [ne_of_gt hNpos]
  rw [hlhs]
  linarith

/-- Combining weighted-triangle extraction and isotropic reduction: under any cyclic cap
    `IsCyclicCap p c₁ c₂` (`0 ≤ c₁ + 2 c₂`), there exists an isotropic subgroup `R ≤ V × V`
    with `P(R) ≥ (u3Norm8 f)^(2 + c₁ + 2 c₂)`. -/
theorem exists_isotropic_subgroup_of_cyclicCap {p n : ℕ} [Fact (Nat.Prime p)]
    {c₁ c₂ : ℝ} (hc : 0 ≤ c₁ + 2 * c₂) (hcap : IsCyclicCap p c₁ c₂)
    (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f) :
    ∃ R : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)),
      (∀ x ∈ R, ∀ y ∈ R, sympForm x y = 0) ∧
      (u3Norm8 f) ^ (2 + c₁ + 2 * c₂) ≤ subgroupMass (u3SubLaw f hf hpos) R := by
  obtain ⟨H, hH⟩ := u3_subgroup_of_cyclicCap hc hcap f hf hpos
  refine ⟨sympRad H, fun x hx y hy => sympRad_isotropic H hx hy, ?_⟩
  set N : ℝ := (Fintype.card (Fin n → ZMod p) : ℝ)
  have hNpos : 0 < N := card_vec_pos_real p n
  have hHpos : (0 : ℝ) < (Nat.card ↥H : ℝ) := by
    rw [← card_subgroupFinset]; exact Nat.cast_pos.mpr (subgroupFinset_nonempty H).card_pos
  have hPH_pos : 0 < subgroupMass (u3SubLaw f hf hpos) H := by
    rw [← u3SubLaw_maxCosetMass f hf hpos H]
    exact maxCosetMass_pos _ H
  have hlog_lhs : Real.logb 2 (N * (subgroupMass (u3SubLaw f hf hpos) H) ^ 2 / (Nat.card ↥H : ℝ)) =
      -(Real.logb 2 ((Nat.card ↥H : ℝ) / N) -
        2 * Real.logb 2 (subgroupMass (u3SubLaw f hf hpos) H)) := by
    rw [logb_two_div (ne_of_gt (mul_pos hNpos (sq_pos_of_pos hPH_pos))) (ne_of_gt hHpos),
      logb_two_mul (ne_of_gt hNpos) (ne_of_gt (sq_pos_of_pos hPH_pos)),
      logb_two_pow, logb_two_div (ne_of_gt hHpos) (ne_of_gt hNpos)]
    push_cast
    ring
  have hlog_rhs : Real.logb 2 ((u3Norm8 f) ^ (2 + c₁ + 2 * c₂)) =
      (2 + c₁ + 2 * c₂) * Real.logb 2 (u3Norm8 f) :=
    Real.logb_rpow_eq_mul_logb_of_pos hpos
  have hlog_le : Real.logb 2 ((u3Norm8 f) ^ (2 + c₁ + 2 * c₂)) ≤
      Real.logb 2 (N * (subgroupMass (u3SubLaw f hf hpos) H) ^ 2 / (Nat.card ↥H : ℝ)) := by
    rw [hlog_lhs, hlog_rhs]
    linarith
  have hge_H : (u3Norm8 f) ^ (2 + c₁ + 2 * c₂) ≤
      N * (subgroupMass (u3SubLaw f hf hpos) H) ^ 2 / (Nat.card ↥H : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hratio_pos : 0 < N * (subgroupMass (u3SubLaw f hf hpos) H) ^ 2 / (Nat.card ↥H : ℝ) :=
      div_pos (mul_pos hNpos (sq_pos_of_pos hPH_pos)) hHpos
    have hlog_lt : Real.logb 2 (N * (subgroupMass (u3SubLaw f hf hpos) H) ^ 2 / (Nat.card ↥H : ℝ)) <
        Real.logb 2 ((u3Norm8 f) ^ (2 + c₁ + 2 * c₂)) := by
      rw [logb_two_eq, logb_two_eq]
      exact div_lt_div_of_pos_right (Real.log_lt_log hratio_pos hlt) log2_pos
    linarith
  exact hge_H.trans (subgroupMass_sympRad_ge f hf hpos H)

end IsotropicReduction

/-! ## Section 4: Symmetric Extension and Classical / Fourth-Root Quadratic Phase Extraction -/

section QuadPhaseExtraction

/-- A classical quadratic phase on `Fin n → ZMod p`: `ψ(x) = e_p(q(x))` for a quadratic
    polynomial `q(x) = c_0 + ∑_i l_i x_i + ∑_{i ≤ j} q_{ij} x_i x_j`. -/
def IsClassicalQuadPhase (p n : ℕ) (ψ : (Fin n → ZMod p) → ℂ) : Prop :=
  ∃ (c₀ : ZMod p) (l : Fin n → ZMod p) (q : Fin n → Fin n → ZMod p),
    ∀ x : Fin n → ZMod p,
      ψ x = charP p (c₀ + ∑ i : Fin n, l i * x i +
        ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then q i j * x i * x j else 0)

/-- A fourth-root (non-classical) quadratic phase on `Fin n → ZMod 2`:
    `ψ(x) = i^{∑_j d_j x_j} * (-1)^{c_0 + ∑_i l_i x_i + ∑_{i < j} q_{ij} x_i x_j}`. -/
def IsFourthRootQuadPhase (n : ℕ) (ψ : (Fin n → ZMod 2) → ℂ) : Prop :=
  ∃ (c₀ : ZMod 2) (d l : Fin n → ZMod 2) (q : Fin n → Fin n → ZMod 2),
    ∀ x : Fin n → ZMod 2,
      ψ x = Complex.I ^ (∑ i : Fin n, (d i).val * (x i).val) *
        charP 2 (c₀ + ∑ i : Fin n, l i * x i +
          ∑ i : Fin n, ∑ j : Fin n, if i < j then q i j * x i * x j else 0)

/-- Orthogonality cardinality identity `|D| * |D^⊥| = |V|` for any subgroup `D ≤ Fin n → ZMod p`. -/
lemma card_mul_card_dotOrth {p n : ℕ} [Fact (Nat.Prime p)]
    (D : AddSubgroup (Fin n → ZMod p)) :
    Nat.card ↥D * Nat.card ↥(dotOrth D) = Fintype.card (Fin n → ZMod p) := by
  let Dsub : Submodule (ZMod p) (Fin n → ZMod p) := addSubgroupToSubmodule (p := p) D
  let bD := Module.finBasis (ZMod p) Dsub
  set m := Module.finrank (ZMod p) Dsub
  let v : Fin m → (Fin n → ZMod p) := fun i => (bD i).1
  have hv_mem : ∀ i, v i ∈ D := fun i => (bD i).2
  have hcardD : Nat.card ↥D = p ^ m := by
    let eqv : (Fin m → ZMod p) ≃ ↥D :=
      { toFun := fun c => ⟨(bD.equivFun.symm c).1, (bD.equivFun.symm c).2⟩
        invFun := fun a => bD.equivFun ⟨a.1, a.2⟩
        left_inv := fun c => bD.equivFun.apply_symm_apply c
        right_inv := fun a => Subtype.ext (congrArg Subtype.val (bD.equivFun.symm_apply_apply ⟨a.1, a.2⟩)) }
    rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  let T : (Fin n → ZMod p) →+ (Fin m → ZMod p) :=
    { toFun := fun k i => dotV (v i) k
      map_zero' := by funext i; exact dotV_zero_right (v i)
      map_add' := fun k₁ k₂ => by funext i; exact dotV_add_right (v i) k₁ k₂ }
  have hker : T.ker = dotOrth D := by
    ext k
    simp only [AddMonoidHom.mem_ker, mem_dotOrth]
    constructor
    · intro hk a ha
      have ha_eq : a = ∑ i : Fin m, (bD.equivFun ⟨a, ha⟩) i • v i := by
        have h1 : (⟨a, ha⟩ : Dsub) = ∑ i : Fin m, (bD.equivFun ⟨a, ha⟩) i • bD i := by
          rw [← bD.equivFun_symm_apply, bD.equivFun.symm_apply_apply]
        have h2 := congrArg Subtype.val h1
        rw [Submodule.coe_sum] at h2
        exact h2.trans (Finset.sum_congr rfl (fun i _ => rfl))
      rw [ha_eq]
      unfold dotV
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hki : dotV (v i) k = 0 := congrFun hk i
      have hrew : ∑ j : Fin n, (bD.equivFun ⟨a, ha⟩ i * v i j) * k j =
          bD.equivFun ⟨a, ha⟩ i * dotV (v i) k := by
        unfold dotV; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hrew, hki, mul_zero]
    · intro hk
      funext i
      exact hk (v i) (hv_mem i)
  have hsurj : Function.Surjective T := by
    intro y
    obtain ⟨C, hDC⟩ := Submodule.exists_isCompl Dsub
    let pD : (Fin n → ZMod p) →ₗ[ZMod p] Dsub := Submodule.projectionOnto Dsub C hDC
    let dotY : (Fin m → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun c => dotV y c
        map_add' := fun c₁ c₂ => dotV_add_right y c₁ c₂
        map_smul' := fun r c => by simp [dotV_smul_right] }
    let φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := dotY.comp (bD.equivFun.toLinearMap.comp pD)
    obtain ⟨k, hk⟩ := exists_dotV_repr φ
    refine ⟨k, ?_⟩
    funext i
    change dotV (v i) k = y i
    rw [dotV_comm, hk (v i)]
    change dotV y (bD.equivFun (pD (v i))) = y i
    have hpv : pD (v i) = bD i := Submodule.projectionOnto_apply_left hDC (bD i)
    have hsingle : bD.equivFun (bD i) = Pi.single i (1 : ZMod p) := by
      funext j
      rw [bD.equivFun_self, Pi.single_apply]
      simp [eq_comm]
    rw [hpv, hsingle]
    exact dotV_single_right y i
  have hquot : Nat.card ((Fin n → ZMod p) ⧸ T.ker) = Nat.card ↥D := by
    have heqv := QuotientAddGroup.quotientKerEquivOfSurjective T hsurj
    rw [Nat.card_congr heqv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, hcardD]
  have hlag := AddSubgroup.index_mul_card T.ker
  rw [AddSubgroup.index_eq_card, hquot, hker, Nat.card_eq_fintype_card (α := Fin n → ZMod p)] at hlag
  exact hlag

/-- From an isotropic subgroup `R ≤ V × V` with positive mass `γ = P(R)`, construct a symmetric
    matrix `M : Fin n → Fin n → ZMod p` and shift `ω : Fin n → ZMod p` such that
    `γ^2 ≤ N^{-1} ∑_a w(a, M a + ω)`. -/
theorem exists_symmetric_graph_of_isotropic {p n : ℕ} [Fact (Nat.Prime p)]
    (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < u3Norm8 f)
    (R : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)))
    (hiso : ∀ x ∈ R, ∀ y ∈ R, sympForm x y = 0) :
    ∃ (M : Fin n → Fin n → ZMod p) (ω : Fin n → ZMod p),
      (∀ i j, M i j = M j i) ∧
      (subgroupMass (u3SubLaw f hf hpos) R) ^ 2 ≤
        (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ *
          ∑ a : Fin n → ZMod p, u3Weight f (a, (fun i => ∑ j : Fin n, M i j * a j) + ω) := by
  classical
  let V := Fin n → ZMod p
  set N : ℝ := (Fintype.card V : ℝ)
  have hNpos : 0 < N := card_vec_pos_real p n
  set γ : ℝ := subgroupMass (u3SubLaw f hf hpos) R
  have hγ_eq : γ = (∑ z ∈ subgroupFinset R, u3Weight f z) / N := by
    dsimp only [γ, N]; rw [subgroupMass_eq_sum]; unfold u3SubLaw; simp only; rw [← Finset.sum_div]
  have hγ_nn : 0 ≤ γ := by
    rw [hγ_eq]
    exact div_nonneg (Finset.sum_nonneg (fun z _ => u3Weight_nonneg f z)) (le_of_lt hNpos)
  -- First projection D and vertical fiber B.
  let D : AddSubgroup V := R.map (AddMonoidHom.fst V V)
  let B : AddSubgroup V :=
    { carrier := {k : V | (0, k) ∈ R}
      zero_mem' := R.zero_mem
      add_mem' := fun {k₁ k₂} h₁ h₂ => by simpa using R.add_mem h₁ h₂
      neg_mem' := fun {k} hk => by simpa using R.neg_mem hk }
  have hB_le : B ≤ dotOrth D := by
    intro k hk a ha
    rcases AddSubgroup.mem_map.mp ha with ⟨⟨a', l⟩, halR, hfst⟩
    dsimp only [AddMonoidHom.coe_fst] at hfst
    subst hfst
    have h0 := hiso (a', l) halR (0, k) hk
    unfold sympForm at h0
    rw [dotV_zero_right, sub_zero] at h0
    exact h0
  -- Cardinality bounds: |B| * |D| ≤ N and N * γ ≤ |D|.
  have hBD_le : Nat.card ↥B * Nat.card ↥D ≤ Fintype.card V := by
    have hB_le_card : Nat.card ↥B ≤ Nat.card ↥(dotOrth D) := by
      rw [← card_subgroupFinset, ← card_subgroupFinset]
      exact Finset.card_le_card (fun k hk =>
        (mem_subgroupFinset _ k).mpr (hB_le ((mem_subgroupFinset B k).mp hk)))
    calc Nat.card ↥B * Nat.card ↥D
        ≤ Nat.card ↥(dotOrth D) * Nat.card ↥D := Nat.mul_le_mul_right _ hB_le_card
      _ = Nat.card ↥D * Nat.card ↥(dotOrth D) := Nat.mul_comm _ _
      _ = Fintype.card V := card_mul_card_dotOrth D
  have hNγ_le_D : N * γ ≤ (Nat.card ↥D : ℝ) := by
    have hNγ : N * γ = ∑ z ∈ subgroupFinset R, u3Weight f z := by
      rw [hγ_eq]; field_simp [ne_of_gt hNpos]
    rw [hNγ, ← card_subgroupFinset]
    have hsub : subgroupFinset R ⊆ (subgroupFinset D) ×ˢ (Finset.univ : Finset V) := by
      intro ⟨a, k⟩ hz
      have hR : (a, k) ∈ R := (mem_subgroupFinset R _).mp hz
      rw [Finset.mem_product]
      exact ⟨(mem_subgroupFinset D a).mpr (AddSubgroup.mem_map.mpr ⟨(a, k), hR, rfl⟩), Finset.mem_univ k⟩
    calc ∑ z ∈ subgroupFinset R, u3Weight f z
        ≤ ∑ z ∈ (subgroupFinset D) ×ˢ (Finset.univ : Finset V), u3Weight f z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => u3Weight_nonneg f z)
      _ = ∑ a ∈ subgroupFinset D, ∑ k : V, u3Weight f (a, k) := Finset.sum_product _ _ _
      _ ≤ ∑ _a ∈ subgroupFinset D, (1 : ℝ) :=
          Finset.sum_le_sum (fun a _ => sum_u3Weight_slice_le_one f hf a)
      _ = ((subgroupFinset D).card : ℝ) := by simp
  have hBγ_le : (Nat.card ↥B : ℝ) * γ ≤ 1 := by
    have hB_nn : (0 : ℝ) ≤ (Nat.card ↥B : ℝ) := Nat.cast_nonneg _
    have h1 : (Nat.card ↥B : ℝ) * (N * γ) ≤ (Nat.card ↥B : ℝ) * (Nat.card ↥D : ℝ) :=
      mul_le_mul_of_nonneg_left hNγ_le_D hB_nn
    have h2 : (Nat.card ↥B : ℝ) * (Nat.card ↥D : ℝ) ≤ N := by
      dsimp only [N]; exact_mod_cast hBD_le
    nlinarith
  -- Construct linear symmetric lift M₀ : Dsub →ₗ[ZMod p] V and extend symmetrically to V.
  let Dsub : Submodule (ZMod p) V := addSubgroupToSubmodule (p := p) D
  let bD := Module.finBasis (ZMod p) Dsub
  set mD := Module.finrank (ZMod p) Dsub
  have hchoose : ∀ i : Fin mD, ∃ k : V, ((bD i).1, k) ∈ R := by
    intro i
    rcases AddSubgroup.mem_map.mp (bD i).2 with ⟨⟨a, k⟩, hR, hfst⟩
    dsimp only [AddMonoidHom.coe_fst] at hfst
    exact ⟨k, hfst ▸ hR⟩
  choose kD hkD using hchoose
  let M₀ : Dsub →ₗ[ZMod p] V := bD.constr (ZMod p) kD
  have hM₀_mem : ∀ a : Dsub, (a.1, M₀ a) ∈ R := by
    intro a
    have ha_eq : a = ∑ i : Fin mD, (bD.repr a i) • bD i := (bD.sum_repr a).symm
    have hpair : (a.1, M₀ a) = ∑ i : Fin mD, (bD.repr a i) • ((bD i).1, kD i) := by
      apply Prod.ext
      · conv_lhs => rw [ha_eq]
        rw [Submodule.coe_sum, Prod.fst_sum]
        rfl
      · conv_lhs => rw [ha_eq]
        rw [map_sum]
        simp only [map_smul, M₀, Module.Basis.constr_basis, Prod.snd_sum]
        rfl
    rw [hpair]
    exact sum_smul_mem_addSubgroup R Finset.univ (fun i => bD.repr a i) (fun i => ((bD i).1, kD i))
      (fun i _ => hkD i)
  have hM₀_symm : ∀ a b : Dsub, dotV a.1 (M₀ b) = dotV b.1 (M₀ a) := by
    intro a b
    have h0 := hiso (a.1, M₀ a) (hM₀_mem a) (b.1, M₀ b) (hM₀_mem b)
    unfold sympForm at h0
    rw [dotV_comm (M₀ a) b.1] at h0
    exact sub_eq_zero.mp h0
  obtain ⟨C, hDC⟩ := Submodule.exists_isCompl Dsub
  let pD : V →ₗ[ZMod p] Dsub := Submodule.projectionOnto Dsub C hDC
  let pC : V →ₗ[ZMod p] C := Submodule.projectionOnto C Dsub hDC.symm
  have hpDC_sum : ∀ x : V, (pD x).1 + (pC x).1 = x := by
    intro x
    have hx : x ∈ Dsub ⊔ C := by rw [hDC.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨d, hd, c, hc, rfl⟩
    rw [map_add, map_add,
      Submodule.projectionOnto_apply_left hDC ⟨d, hd⟩,
      Submodule.projectionOnto_apply_right hDC ⟨c, hc⟩,
      Submodule.projectionOnto_apply_right hDC.symm ⟨d, hd⟩,
      Submodule.projectionOnto_apply_left hDC.symm ⟨c, hc⟩]
    simp
  let Φ : V → V → ZMod p := fun x y =>
    dotV (pD x).1 (M₀ (pD y)) + dotV (pC x).1 (M₀ (pD y)) + dotV (pC y).1 (M₀ (pD x))
  have hΦ_symm : ∀ x y : V, Φ x y = Φ y x := fun x y => by
    dsimp only [Φ]
    rw [hM₀_symm (pD x) (pD y)]
    ring
  have hΦ_add_right : ∀ x y₁ y₂ : V, Φ x (y₁ + y₂) = Φ x y₁ + Φ x y₂ := fun x y₁ y₂ => by
    dsimp only [Φ]
    simp only [map_add, Submodule.coe_add]
    rw [dotV_add_right, dotV_add_right, dotV_add_left]
    ring
  have hΦ_smul_right : ∀ (r : ZMod p) (x y : V), Φ x (r • y) = r * Φ x y := fun r x y => by
    dsimp only [Φ]
    simp only [map_smul, SetLike.val_smul]
    rw [dotV_smul_right, dotV_smul_right, dotV_smul_left]
    ring
  have hΦ_sum_right : ∀ (x : V) (s : Finset (Fin n)) (g : Fin n → V),
      Φ x (∑ j ∈ s, g j) = ∑ j ∈ s, Φ x (g j) := by
    intro x s g
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Φ, map_zero, ZeroMemClass.coe_zero, dotV_zero_right,
        dotV_zero_left, add_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hΦ_add_right, ih]
  let M : Fin n → Fin n → ZMod p := fun i j => Φ (Pi.single i 1) (Pi.single j 1)
  have hM_symm : ∀ i j : Fin n, M i j = M j i := fun i j => hΦ_symm _ _
  let Mlin : V → V := fun a i => ∑ j : Fin n, M i j * a j
  have hMlin_eq_Φ : ∀ (a : V) (i : Fin n), Mlin a i = Φ (Pi.single i 1) a := by
    intro a i
    have ha : a = ∑ j : Fin n, a j • Pi.single j (1 : ZMod p) := by
      funext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [ha]
    rw [hΦ_sum_right]
    dsimp only [Mlin, M]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hΦ_smul_right, mul_comm]
  have hMlin_D : ∀ a : Dsub, Mlin a.1 = M₀ a := by
    intro a
    funext i
    rw [hMlin_eq_Φ a.1 i]
    dsimp only [Φ]
    have hpDa : pD a.1 = a := Submodule.projectionOnto_apply_left hDC a
    have hpCa : pC a.1 = 0 := Submodule.projectionOnto_apply_right hDC.symm a
    rw [hpDa, hpCa, ZeroMemClass.coe_zero, dotV_zero_left, add_zero, ← dotV_add_left,
      hpDC_sum (Pi.single i 1), dotV_single_left]
  -- Cover R bijectively by graphs {(a, Mlin a + ω) | a ∈ D, ω ∈ B}.
  have hR_sum : N * γ = ∑ ω ∈ subgroupFinset B, ∑ a ∈ subgroupFinset D, u3Weight f (a, Mlin a + ω) := by
    have hNγ : N * γ = ∑ z ∈ subgroupFinset R, u3Weight f z := by
      rw [hγ_eq]; field_simp [ne_of_gt hNpos]
    rw [hNγ, ← Finset.sum_product']
    refine Finset.sum_bij (fun z _ => (z.2 - Mlin z.1, z.1)) ?_ ?_ ?_ ?_
    · intro ⟨a, k⟩ hz
      have hR : (a, k) ∈ R := (mem_subgroupFinset R _).mp hz
      have haD : a ∈ D := AddSubgroup.mem_map.mpr ⟨(a, k), hR, rfl⟩
      have hMaR : (a, Mlin a) ∈ R := by
        have h := hM₀_mem ⟨a, haD⟩
        rwa [← hMlin_D ⟨a, haD⟩] at h
      have hsubR : (0, k - Mlin a) ∈ R := by
        have := R.sub_mem hR hMaR
        simpa using this
      exact Finset.mk_mem_product ((mem_subgroupFinset B _).mpr hsubR) ((mem_subgroupFinset D _).mpr haD)
    · intro ⟨a₁, k₁⟩ _ ⟨a₂, k₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hk, rfl⟩
      exact Prod.ext rfl (sub_left_inj.mp hk)
    · intro ⟨ω, a⟩ hmem
      rw [Finset.mem_product] at hmem
      have hωR : (0, ω) ∈ R := (mem_subgroupFinset B ω).mp hmem.1
      have haD : a ∈ D := (mem_subgroupFinset D a).mp hmem.2
      have hMaR : (a, Mlin a) ∈ R := by
        have h := hM₀_mem ⟨a, haD⟩
        rwa [← hMlin_D ⟨a, haD⟩] at h
      refine ⟨(a, Mlin a + ω), (mem_subgroupFinset R _).mpr (by simpa using R.add_mem hMaR hωR), ?_⟩
      simp
    · intro ⟨a, k⟩ _
      dsimp only
      rw [add_sub_cancel]
  -- Pigeonhole over ω ∈ B.
  obtain ⟨ω, hωB, hωmax⟩ := Finset.exists_max_image (subgroupFinset B)
    (fun ω => ∑ a : V, u3Weight f (a, Mlin a + ω)) (subgroupFinset_nonempty B)
  refine ⟨M, ω, hM_symm, ?_⟩
  have hsum_le : N * γ ≤ (Nat.card ↥B : ℝ) * ∑ a : V, u3Weight f (a, Mlin a + ω) := by
    rw [hR_sum, ← card_subgroupFinset]
    calc ∑ ω' ∈ subgroupFinset B, ∑ a ∈ subgroupFinset D, u3Weight f (a, Mlin a + ω')
        ≤ ∑ ω' ∈ subgroupFinset B, ∑ a : V, u3Weight f (a, Mlin a + ω') :=
          Finset.sum_le_sum (fun ω' _ =>
            Finset.sum_le_univ_sum_of_nonneg (fun a => u3Weight_nonneg f _))
      _ ≤ ∑ _ω' ∈ subgroupFinset B, ∑ a : V, u3Weight f (a, Mlin a + ω) :=
          Finset.sum_le_sum (fun ω' hω' => hωmax ω' hω')
      _ = ((subgroupFinset B).card : ℝ) * ∑ a : V, u3Weight f (a, Mlin a + ω) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hBpos : (0 : ℝ) < (Nat.card ↥B : ℝ) := by
    rw [← card_subgroupFinset]; exact Nat.cast_pos.mpr (subgroupFinset_nonempty B).card_pos
  have havg_ge : γ / (Nat.card ↥B : ℝ) ≤ N⁻¹ * ∑ a : V, u3Weight f (a, Mlin a + ω) := by
    rw [div_le_iff₀ hBpos]
    have hmul : N⁻¹ * (∑ a : V, u3Weight f (a, Mlin a + ω)) * (Nat.card ↥B : ℝ) =
        ((Nat.card ↥B : ℝ) * ∑ a : V, u3Weight f (a, Mlin a + ω)) / N := by ring
    rw [hmul, le_div_iff₀ hNpos]
    linarith
  have hγsq_le : γ ^ 2 ≤ γ / (Nat.card ↥B : ℝ) := by
    rw [le_div_iff₀ hBpos]
    calc γ ^ 2 * (Nat.card ↥B : ℝ) = γ * ((Nat.card ↥B : ℝ) * γ) := by ring
      _ ≤ γ * 1 := mul_le_mul_of_nonneg_left hBγ_le hγ_nn
      _ = γ := mul_one γ
  exact hγsq_le.trans havg_ge

/-- Fourier identity for derivative averages:
    `N^{-1} ∑_a |widehat{Delta_a g}(ω)|^2 = ∑_λ |widehat{g}(λ)|^2 |widehat{g}(λ - ω)|^2`. -/
lemma avg_deriv_fourierHat_sq {p n : ℕ} [NeZero p]
    (g : (Fin n → ZMod p) → ℂ) (ω : Fin n → ZMod p) :
    (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ *
        ∑ a : Fin n → ZMod p, ‖fourierHat (deriv g a) ω‖ ^ 2 =
      ∑ lam : Fin n → ZMod p, ‖fourierHat g lam‖ ^ 2 * ‖fourierHat g (lam - ω)‖ ^ 2 := by
  set N : ℂ := (Fintype.card (Fin n → ZMod p) : ℂ)
  have hN : N ≠ 0 := card_vec_ne_zero_complex p n
  -- Step 1: Express fourierHat (deriv g a) ω in terms of fourierHat g.
  have hhat_deriv : ∀ a : Fin n → ZMod p,
      fourierHat (deriv g a) ω =
        ∑ lam : Fin n → ZMod p,
          fourierHat g lam * star (fourierHat g (lam - ω)) * charP p (dotV lam a) := by
    intro a
    unfold fourierHat deriv
    have hexp : ∀ x : Fin n → ZMod p,
        g (x + a) * star (g x) * charP p (-dotV ω x) =
          ∑ lam : Fin n → ZMod p, ∑ mu : Fin n → ZMod p,
            fourierHat g lam * star (fourierHat g mu) * charP p (dotV lam a) *
              charP p (dotV (lam - mu - ω) x) := by
      intro x
      conv_lhs =>
        rw [← fourier_inversion g (x + a), ← fourier_inversion g x]
      rw [star_sum, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun lam _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun mu _ => ?_)
      rw [star_mul', star_charP]
      have hch : charP p (dotV lam (x + a)) * charP p (-dotV mu x) * charP p (-dotV ω x) =
          charP p (dotV lam a) * charP p (dotV (lam - mu - ω) x) := by
        rw [← charP_add, ← charP_add, ← charP_add]
        congr 1
        rw [dotV_add_right, dotV_sub_left, dotV_sub_left]
        ring
      calc fourierHat g lam * charP p (dotV lam (x + a)) *
            (star (fourierHat g mu) * charP p (-dotV mu x)) * charP p (-dotV ω x)
          = fourierHat g lam * star (fourierHat g mu) *
            (charP p (dotV lam (x + a)) * charP p (-dotV mu x) * charP p (-dotV ω x)) := by ring
        _ = fourierHat g lam * star (fourierHat g mu) *
            (charP p (dotV lam a) * charP p (dotV (lam - mu - ω) x)) := by rw [hch]
        _ = _ := by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    change N⁻¹ * ∑ lam, ∑ x, ∑ mu,
        fourierHat g lam * star (fourierHat g mu) * charP p (dotV lam a) *
          charP p (dotV (lam - mu - ω) x) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun lam _ => ?_)
    rw [Finset.sum_comm]
    have hinner : ∀ mu : Fin n → ZMod p,
        ∑ x : Fin n → ZMod p,
          fourierHat g lam * star (fourierHat g mu) * charP p (dotV lam a) *
            charP p (dotV (lam - mu - ω) x) =
          if mu = lam - ω then
            N * (fourierHat g lam * star (fourierHat g mu) * charP p (dotV lam a))
          else 0 := by
      intro mu
      rw [← Finset.mul_sum, sum_charP_dotV]
      by_cases hmu : mu = lam - ω
      · subst hmu
        simp [N]; ring
      · have hne : lam - mu - ω ≠ 0 := by
          intro h0
          apply hmu
          have h1 : lam - ω - mu = 0 := by
            have : lam - ω - mu = lam - mu - ω := by abel
            rw [this, h0]
          exact (sub_eq_zero.mp h1).symm
        simp [hmu, hne]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ (lam - ω)]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact inv_mul_cancel_left₀ hN _
  -- Step 2: Average |·|^2 over a via character orthogonality.
  apply Complex.ofReal_inj.mp
  push_cast
  have hnorm_sq : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 = w * star w := fun w => by
    have := (complex_mul_star_self w).symm; push_cast at this; exact this
  set c : (Fin n → ZMod p) → ℂ := fun lam => fourierHat g lam * star (fourierHat g (lam - ω))
  have hlhs : ∑ a : Fin n → ZMod p, (‖fourierHat (deriv g a) ω‖ : ℂ) ^ 2 =
      N * ∑ lam : Fin n → ZMod p, c lam * star (c lam) := by
    have hterm : ∀ a : Fin n → ZMod p,
        (‖fourierHat (deriv g a) ω‖ : ℂ) ^ 2 =
          ∑ lam, ∑ lam', c lam * star (c lam') * charP p (dotV (lam - lam') a) := by
      intro a
      rw [hnorm_sq, hhat_deriv a, star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun lam _ => Finset.sum_congr rfl (fun lam' _ => ?_))
      rw [star_mul', star_charP]
      have hch : charP p (dotV lam a) * charP p (-dotV lam' a) =
          charP p (dotV (lam - lam') a) := by
        rw [← charP_add, dotV_sub_left]; congr 1; ring
      calc c lam * charP p (dotV lam a) * (star (c lam') * charP p (-dotV lam' a))
          = c lam * star (c lam') * (charP p (dotV lam a) * charP p (-dotV lam' a)) := by ring
        _ = c lam * star (c lam') * charP p (dotV (lam - lam') a) := by rw [hch]
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun lam _ => ?_)
    rw [Finset.sum_comm]
    have hinner : ∀ lam' : Fin n → ZMod p,
        ∑ a : Fin n → ZMod p, c lam * star (c lam') * charP p (dotV (lam - lam') a) =
          if lam' = lam then N * (c lam * star (c lam)) else 0 := by
      intro lam'
      rw [← Finset.mul_sum, sum_charP_dotV]
      by_cases hEq : lam' = lam
      · subst hEq; simp [N]; ring
      · have hne : lam - lam' ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
        simp [hEq, hne]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ lam]
    simp only [Finset.mem_univ, ↓reduceIte]
  change N⁻¹ * ∑ a, (‖fourierHat (deriv g a) ω‖ : ℂ) ^ 2 = _
  rw [hlhs, inv_mul_cancel_left₀ hN]
  refine Finset.sum_congr rfl (fun lam _ => ?_)
  dsimp only [c]
  rw [star_mul', star_star, hnorm_sq, hnorm_sq]
  ring

/-- Extracting a large Fourier coefficient `‖widehat{g}(λ)‖ ≥ γ` from a derivative average
    `N^{-1} ∑_a |widehat{Delta_a g}(ω)|^2 ≥ γ^2`. -/
lemma exists_fourierHat_ge_of_deriv_avg {p n : ℕ} [NeZero p]
    (g : (Fin n → ZMod p) → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (ω : Fin n → ZMod p) (γ : ℝ) (_hγ0 : 0 ≤ γ)
    (havg : γ ^ 2 ≤ (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ *
        ∑ a : Fin n → ZMod p, ‖fourierHat (deriv g a) ω‖ ^ 2) :
    ∃ lam : Fin n → ZMod p, γ ≤ ‖fourierHat g lam‖ := by
  have huniv : (Finset.univ : Finset (Fin n → ZMod p)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨lam₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun lam => ‖fourierHat g lam‖ ^ 2) huniv
  refine ⟨lam₀, ?_⟩
  have hparseval : ∑ lam : Fin n → ZMod p, ‖fourierHat g (lam - ω)‖ ^ 2 ≤ 1 := by
    have hshift : ∑ lam : Fin n → ZMod p, ‖fourierHat g (lam - ω)‖ ^ 2 =
        ∑ mu : Fin n → ZMod p, ‖fourierHat g mu‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.subRight ω) _ _ (fun _ => rfl)
    rw [hshift, parseval g]
    have hNpos := card_vec_pos_real p n
    have hsum_le : ∑ x : Fin n → ZMod p, ‖g x‖ ^ 2 ≤ (Fintype.card (Fin n → ZMod p) : ℝ) := by
      calc ∑ x : Fin n → ZMod p, ‖g x‖ ^ 2
          ≤ ∑ _x : Fin n → ZMod p, (1 : ℝ) :=
            Finset.sum_le_sum (fun x _ => by nlinarith [hg x, norm_nonneg (g x)])
        _ = (Fintype.card (Fin n → ZMod p) : ℝ) := by simp
    calc (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ * ∑ x, ‖g x‖ ^ 2
        ≤ (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ * (Fintype.card (Fin n → ZMod p) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hNpos))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hNpos)
  have hsq : γ ^ 2 ≤ ‖fourierHat g lam₀‖ ^ 2 := by
    rw [avg_deriv_fourierHat_sq g ω] at havg
    calc γ ^ 2 ≤ ∑ lam, ‖fourierHat g lam‖ ^ 2 * ‖fourierHat g (lam - ω)‖ ^ 2 := havg
      _ ≤ ∑ lam, ‖fourierHat g lam₀‖ ^ 2 * ‖fourierHat g (lam - ω)‖ ^ 2 :=
          Finset.sum_le_sum (fun lam _ =>
            mul_le_mul_of_nonneg_right (hmax lam (Finset.mem_univ lam)) (sq_nonneg _))
      _ = ‖fourierHat g lam₀‖ ^ 2 * ∑ lam, ‖fourierHat g (lam - ω)‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ‖fourierHat g lam₀‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hparseval (sq_nonneg _)
      _ = ‖fourierHat g lam₀‖ ^ 2 := mul_one _
  nlinarith [norm_nonneg (fourierHat g lam₀)]

/-- Binary phase-splitting identity:
    `i^s = (-1)^{C(s, 2)} * ((1 + i)/2 + ((1 - i)/2) * (-1)^s)` for every `s : ℕ`. -/
lemma complex_I_pow_decomp (s : ℕ) :
    Complex.I ^ s =
      (-1 : ℂ) ^ (s.choose 2) *
        (((1 + Complex.I) / 2) + ((1 - Complex.I) / 2) * (-1 : ℂ) ^ s) := by
  have hmod : ∀ r : ℕ, r < 4 →
      Complex.I ^ r =
        (-1 : ℂ) ^ (r.choose 2) *
          (((1 + Complex.I) / 2) + ((1 - Complex.I) / 2) * (-1 : ℂ) ^ r) := by
    intro r hr
    interval_cases r
    · norm_num; ring
    · norm_num; ring
    · norm_num [Complex.I_sq]; ring
    · have hI3 : Complex.I ^ 3 = -Complex.I := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Complex.I_sq]; ring
      have hch3 : Nat.choose 3 2 = 3 := by decide
      rw [hI3, hch3]; ring
  have hstep : ∀ k : ℕ,
      Complex.I ^ (k + 4) = Complex.I ^ k ∧
      (-1 : ℂ) ^ ((k + 4).choose 2) = (-1 : ℂ) ^ (k.choose 2) ∧
      (-1 : ℂ) ^ (k + 4) = (-1 : ℂ) ^ k := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_add, show Complex.I ^ 4 = 1 by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; norm_num, mul_one]
    · have hch : (k + 4).choose 2 = k.choose 2 + 2 * (2 * k + 3) := by
        rw [Nat.choose_two_right, Nat.choose_two_right]
        have hk : k + 4 - 1 = k + 3 := by omega
        rw [hk]
        cases k with
        | zero => decide
        | succ m =>
          have hm : m + 1 - 1 = m := by omega
          rw [hm]
          have h1 : (m + 1 + 4) * (m + 1 + 3) = (m + 1) * m + 4 * (2 * (m + 1) + 3) := by ring
          rw [h1, Nat.add_div_of_dvd_left (by omega : 2 ∣ 4 * (2 * (m + 1) + 3))]
          have h2 : 4 * (2 * (m + 1) + 3) / 2 = 2 * (2 * (m + 1) + 3) := by omega
          rw [h2]
      rw [hch, pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, mul_one]
    · rw [pow_add, show (-1 : ℂ) ^ 4 = 1 by norm_num, mul_one]
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hs : s < 4
    · exact hmod s hs
    · have hsub : s = (s - 4) + 4 := by omega
      rw [hsub]
      rcases hstep (s - 4) with ⟨h1, h2, h3⟩
      rw [h1, h2, h3]
      exact ih (s - 4) (by omega)

/-- For a `{0, 1}`-valued vector `b : Fin n → ℕ`,
    `C(∑_i b_i, 2) = ∑_{i < j} b_i b_j`. -/
lemma sum_bits_choose_two {n : ℕ} (b : Fin n → ℕ) (hb : ∀ i, b i = 0 ∨ b i = 1) :
    (∑ i : Fin n, b i).choose 2 =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then b i * b j else 0 := by
  have h2 : 2 * ((∑ i : Fin n, b i).choose 2) =
      2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then b i * b j else 0) := by
    have hch : 2 * ((∑ i : Fin n, b i).choose 2) + (∑ i : Fin n, b i) = (∑ i : Fin n, b i) ^ 2 := by
      set S := ∑ i : Fin n, b i
      cases S with
      | zero => simp
      | succ m =>
        rw [Nat.choose_two_right]
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]
        have heven : 2 ∣ (m + 1) * m := by
          rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨(k + k + 1) * k, by ring⟩
          · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
        rw [Nat.mul_div_cancel' heven]
        ring
    have hsq : (∑ i : Fin n, b i) ^ 2 =
        (∑ i : Fin n, b i) +
          2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then b i * b j else 0) := by
      rw [sq, Finset.sum_mul_sum]
      have hsplit : ∀ i j : Fin n,
          b i * b j =
            (if i = j then b i else 0) +
            (if i < j then b i * b j else 0) +
            (if j < i then b i * b j else 0) := by
        intro i j
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
        · simp only [lt_irrefl, ↓reduceIte, add_zero]
          rcases hb i with hb0 | hb1
          · rw [hb0]
          · rw [hb1]
        · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
      rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hsplit i j))]
      simp_rw [Finset.sum_add_distrib]
      have hdiag : ∑ i : Fin n, ∑ j : Fin n, (if i = j then b i else 0) = ∑ i : Fin n, b i := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_ite_eq Finset.univ i]
        simp
      have hgt_eq : ∑ i : Fin n, ∑ j : Fin n, (if j < i then b i * b j else 0) =
          ∑ i : Fin n, ∑ j : Fin n, (if i < j then b i * b j else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        split_ifs <;> ring
      rw [hdiag, hgt_eq]
      ring
    omega
  omega

/-- Splitting a binary fourth-root quadratic phase into two classical quadratic phases loses at
    most a factor of `1 / √2` in correlation. -/
theorem classical_of_fourthRoot {n : ℕ} (f ψ : (Fin n → ZMod 2) → ℂ)
    (hψ : IsFourthRootQuadPhase n ψ) :
    ∃ ψ_cl : (Fin n → ZMod 2) → ℂ,
      IsClassicalQuadPhase 2 n ψ_cl ∧
      (Real.sqrt 2)⁻¹ * ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
          ∑ x : Fin n → ZMod 2, f x * star (ψ x)‖ ≤
        ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
          ∑ x : Fin n → ZMod 2, f x * star (ψ_cl x)‖ := by
  rcases hψ with ⟨c₀, d, l, q, hψ_eq⟩
  let q_cl : Fin n → Fin n → ZMod 2 := fun i j =>
    if i < j then q i j + d i * d j else 0
  let ψ₁ : (Fin n → ZMod 2) → ℂ := fun x =>
    charP 2 (c₀ + ∑ i : Fin n, l i * x i +
      ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then q_cl i j * x i * x j else 0)
  let ψ₂ : (Fin n → ZMod 2) → ℂ := fun x =>
    charP 2 (c₀ + ∑ i : Fin n, (l i + d i) * x i +
      ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then q_cl i j * x i * x j else 0)
  have hcl₁ : IsClassicalQuadPhase 2 n ψ₁ := ⟨c₀, l, q_cl, fun _ => rfl⟩
  have hcl₂ : IsClassicalQuadPhase 2 n ψ₂ := ⟨c₀, fun i => l i + d i, q_cl, fun _ => rfl⟩
  -- Pointwise decomposition ψ(x) = ((1 + I) / 2) * ψ₁(x) + ((1 - I) / 2) * ψ₂(x).
  have hdecomp : ∀ x : Fin n → ZMod 2,
      ψ x = ((1 + Complex.I) / 2) * ψ₁ x + ((1 - Complex.I) / 2) * ψ₂ x := by
    intro x
    rw [hψ_eq x]
    let b : Fin n → ℕ := fun i => (d i).val * (x i).val
    have hb : ∀ i, b i = 0 ∨ b i = 1 := by
      intro i
      have h1 : (d i).val = 0 ∨ (d i).val = 1 := by have := ZMod.val_lt (d i); omega
      have h2 : (x i).val = 0 ∨ (x i).val = 1 := by have := ZMod.val_lt (x i); omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [b, h1, h2]
    have hch2 : (-1 : ℂ) ^ ((∑ i : Fin n, b i).choose 2) =
        charP 2 (∑ i : Fin n, ∑ j : Fin n, if i < j then d i * d j * x i * x j else 0) := by
      rw [sum_bits_choose_two b hb, ← charP_two_natCast]
      congr 1
      push_cast
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      split_ifs
      · dsimp only [b]; push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      · simp
    have hlin : (-1 : ℂ) ^ (∑ i : Fin n, b i) = charP 2 (∑ i : Fin n, d i * x i) := by
      rw [← charP_two_natCast]
      congr 1
      push_cast
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [b]; push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hq_cl_sum : ∀ x : Fin n → ZMod 2,
        (∑ i : Fin n, ∑ j : Fin n, if i ≤ j then q_cl i j * x i * x j else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if i < j then q i j * x i * x j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if i < j then d i * d j * x i * x j else 0) := by
      intro y
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [q_cl]
      by_cases hlt : i < j
      · simp only [hlt, le_of_lt hlt, ↓reduceIte]; ring
      · simp only [hlt, ↓reduceIte, zero_mul, add_zero, ite_self]
    rw [complex_I_pow_decomp (∑ i : Fin n, b i), hch2, hlin]
    have h1 : charP 2 (∑ i : Fin n, ∑ j : Fin n, if i < j then d i * d j * x i * x j else 0) *
        charP 2 (c₀ + ∑ i : Fin n, l i * x i +
          ∑ i : Fin n, ∑ j : Fin n, if i < j then q i j * x i * x j else 0) = ψ₁ x := by
      dsimp only [ψ₁]
      rw [← charP_add, hq_cl_sum x]
      congr 1; ring
    have h2 : charP 2 (∑ i : Fin n, d i * x i) * ψ₁ x = ψ₂ x := by
      dsimp only [ψ₁, ψ₂]
      rw [← charP_add]
      congr 1
      have hlsum : (∑ i : Fin n, d i * x i) + (∑ i : Fin n, l i * x i) =
          ∑ i : Fin n, (l i + d i) * x i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [← hlsum]; ring
    calc charP 2 (∑ i, ∑ j, if i < j then d i * d j * x i * x j else 0) *
            ((1 + Complex.I) / 2 + (1 - Complex.I) / 2 * charP 2 (∑ i, d i * x i)) *
            charP 2 (c₀ + ∑ i, l i * x i + ∑ i, ∑ j, if i < j then q i j * x i * x j else 0)
        = ((1 + Complex.I) / 2) *
            (charP 2 (∑ i, ∑ j, if i < j then d i * d j * x i * x j else 0) *
              charP 2 (c₀ + ∑ i, l i * x i + ∑ i, ∑ j, if i < j then q i j * x i * x j else 0)) +
          ((1 - Complex.I) / 2) * charP 2 (∑ i, d i * x i) *
            (charP 2 (∑ i, ∑ j, if i < j then d i * d j * x i * x j else 0) *
              charP 2 (c₀ + ∑ i, l i * x i + ∑ i, ∑ j, if i < j then q i j * x i * x j else 0)) := by
            ring
      _ = ((1 + Complex.I) / 2) * ψ₁ x + ((1 - Complex.I) / 2) * ψ₂ x := by
            rw [h1, mul_assoc, h2]
  -- Bound correlation by triangle inequality with ‖(1 ± I) / 2‖ = 1 / √2.
  set N : ℂ := (Fintype.card (Fin n → ZMod 2) : ℂ)
  set c_tot := N⁻¹ * ∑ x : Fin n → ZMod 2, f x * star (ψ x)
  set c₁ := N⁻¹ * ∑ x : Fin n → ZMod 2, f x * star (ψ₁ x)
  set c₂ := N⁻¹ * ∑ x : Fin n → ZMod 2, f x * star (ψ₂ x)
  have hc_eq : c_tot = star ((1 + Complex.I) / 2) * c₁ + star ((1 - Complex.I) / 2) * c₂ := by
    dsimp only [c_tot, c₁, c₂]
    have hsum : ∑ x : Fin n → ZMod 2, f x * star (ψ x) =
        star ((1 + Complex.I) / 2) * (∑ x, f x * star (ψ₁ x)) +
        star ((1 - Complex.I) / 2) * (∑ x, f x * star (ψ₂ x)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [hdecomp x, star_add, star_mul', star_mul']
      ring
    rw [hsum]; ring
  have hnorm_p : ‖star ((1 + Complex.I) / 2)‖ = (Real.sqrt 2)⁻¹ := by
    rw [norm_star, norm_div, Complex.norm_ofNat]
    have h1I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
    rw [h1I]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [ne_of_gt hs2]
    linarith
  have hnorm_m : ‖star ((1 - Complex.I) / 2)‖ = (Real.sqrt 2)⁻¹ := by
    rw [norm_star, norm_div, Complex.norm_ofNat]
    have h1I : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
    rw [h1I]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [ne_of_gt hs2]
    linarith
  have htri : ‖c_tot‖ ≤ (Real.sqrt 2)⁻¹ * (‖c₁‖ + ‖c₂‖) := by
    rw [hc_eq]
    calc ‖star ((1 + Complex.I) / 2) * c₁ + star ((1 - Complex.I) / 2) * c₂‖
        ≤ ‖star ((1 + Complex.I) / 2) * c₁‖ + ‖star ((1 - Complex.I) / 2) * c₂‖ := norm_add_le _ _
      _ = (Real.sqrt 2)⁻¹ * ‖c₁‖ + (Real.sqrt 2)⁻¹ * ‖c₂‖ := by
          rw [norm_mul (star ((1 + Complex.I) / 2)) c₁, norm_mul (star ((1 - Complex.I) / 2)) c₂,
            hnorm_p, hnorm_m]
      _ = (Real.sqrt 2)⁻¹ * (‖c₁‖ + ‖c₂‖) := by ring
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rcases le_total ‖c₁‖ ‖c₂‖ with hle | hle
  · refine ⟨ψ₂, hcl₂, ?_⟩
    have h1 : ‖c_tot‖ ≤ (Real.sqrt 2)⁻¹ * (2 * ‖c₂‖) := by
      have := mul_le_mul_of_nonneg_left (show ‖c₁‖ + ‖c₂‖ ≤ 2 * ‖c₂‖ by linarith)
        (inv_nonneg.mpr (le_of_lt hs2_pos))
      exact htri.trans this
    have h2 : (Real.sqrt 2)⁻¹ * ‖c_tot‖ ≤ (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (2 * ‖c₂‖)) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hs2_pos))
    have hsimp : (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (2 * ‖c₂‖)) = ‖c₂‖ := by
      rw [← mul_assoc, ← mul_inv, hs2_sq]; field_simp
    linarith
  · refine ⟨ψ₁, hcl₁, ?_⟩
    have h1 : ‖c_tot‖ ≤ (Real.sqrt 2)⁻¹ * (2 * ‖c₁‖) := by
      have := mul_le_mul_of_nonneg_left (show ‖c₁‖ + ‖c₂‖ ≤ 2 * ‖c₁‖ by linarith)
        (inv_nonneg.mpr (le_of_lt hs2_pos))
      exact htri.trans this
    have h2 : (Real.sqrt 2)⁻¹ * ‖c_tot‖ ≤ (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (2 * ‖c₁‖)) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hs2_pos))
    have hsimp : (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (2 * ‖c₁‖)) = ‖c₁‖ := by
      rw [← mul_assoc, ← mul_inv, hs2_sq]; field_simp
    linarith

/-- Phase extraction from a symmetric matrix `M` and shift `ω` at odd prime `p ≠ 2`. -/
lemma phase_of_symmetric_graph_odd {p n : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (M : Fin n → Fin n → ZMod p) (hM : ∀ i j, M i j = M j i)
    (ω : Fin n → ZMod p) (γ : ℝ) (hγ0 : 0 ≤ γ)
    (havg : γ ^ 2 ≤ (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ *
        ∑ a : Fin n → ZMod p, u3Weight f (a, (fun i => ∑ j : Fin n, M i j * a j) + ω)) :
    ∃ ψ : (Fin n → ZMod p) → ℂ,
      IsClassicalQuadPhase p n ψ ∧
      γ ≤ ‖(Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ *
          ∑ x : Fin n → ZMod p, f x * star (ψ x)‖ := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hple : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hpge : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    exact hp2 (by omega)
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
  let Mlin : (Fin n → ZMod p) → (Fin n → ZMod p) := fun a i => ∑ j : Fin n, M i j * a j
  have hMlin_add : ∀ x y, Mlin (x + y) = Mlin x + Mlin y := fun x y => by
    funext i; dsimp only [Mlin]; simp [mul_add, Finset.sum_add_distrib]
  have hMlin_symm : ∀ x y, dotV x (Mlin y) = dotV y (Mlin x) := fun x y => by
    unfold dotV Mlin
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [hM j i]; ring))
  let φ : (Fin n → ZMod p) → ℂ := fun x => charP p (inv2 * dotV x (Mlin x))
  let g : (Fin n → ZMod p) → ℂ := fun x => f x * star (φ x)
  have hg_le : ∀ x, ‖g x‖ ≤ 1 := fun x => by
    dsimp only [g, φ]; rw [norm_mul, norm_star, norm_charP, mul_one]; exact hf x
  have hderiv_φ : ∀ a x : Fin n → ZMod p,
      deriv φ a x = charP p (inv2 * dotV a (Mlin a)) * charP p (dotV (Mlin a) x) := by
    intro a x
    unfold deriv
    dsimp only [φ]
    rw [star_charP, ← charP_add, ← charP_add]
    congr 1
    rw [hMlin_add, dotV_add_left, dotV_add_right, dotV_add_right, hMlin_symm a x, dotV_comm (Mlin a) x]
    have h2term : inv2 * (dotV x (Mlin a) + dotV x (Mlin a)) = dotV x (Mlin a) := by
      calc inv2 * (dotV x (Mlin a) + dotV x (Mlin a))
          = ((2 : ZMod p) * inv2) * dotV x (Mlin a) := by ring
        _ = 1 * dotV x (Mlin a) := by rw [h2inv]
        _ = dotV x (Mlin a) := one_mul _
    calc inv2 * (dotV x (Mlin x) + dotV x (Mlin a) + (dotV x (Mlin a) + dotV a (Mlin a))) +
          -(inv2 * dotV x (Mlin x))
        = inv2 * dotV a (Mlin a) + inv2 * (dotV x (Mlin a) + dotV x (Mlin a)) := by ring
      _ = inv2 * dotV a (Mlin a) + dotV x (Mlin a) := by rw [h2term]
  have hhat_eq : ∀ a : Fin n → ZMod p,
      ‖fourierHat (deriv g a) ω‖ ^ 2 = u3Weight f (a, Mlin a + ω) := by
    intro a
    have hhat : fourierHat (deriv g a) ω =
        star (charP p (inv2 * dotV a (Mlin a))) * fourierHat (deriv f a) (Mlin a + ω) := by
      unfold fourierHat deriv
      rw [← mul_assoc, mul_comm (star _) _, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp only [g]
      have hd : (f (x + a) * star (φ (x + a))) * star (f x * star (φ x)) =
          (f (x + a) * star (f x)) * star (deriv φ a x) := by
        unfold deriv; rw [star_mul', star_mul', star_star]; ring
      rw [hd, hderiv_φ a x, star_mul', star_charP p (dotV (Mlin a) x), dotV_add_left]
      have hch : charP p (-dotV (Mlin a) x) * charP p (-dotV ω x) =
          charP p (-(dotV (Mlin a) x + dotV ω x)) := by
        rw [← charP_add]; congr 1; ring
      calc f (x + a) * star (f x) * (star (charP p (inv2 * dotV a (Mlin a))) * charP p (-dotV (Mlin a) x)) *
            charP p (-dotV ω x)
          = star (charP p (inv2 * dotV a (Mlin a))) *
            (f (x + a) * star (f x) * (charP p (-dotV (Mlin a) x) * charP p (-dotV ω x))) := by ring
        _ = _ := by rw [hch]
    unfold u3Weight
    dsimp only
    rw [hhat, norm_mul, norm_star, norm_charP, one_mul]
  change γ ^ 2 ≤ (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ *
      ∑ a : Fin n → ZMod p, u3Weight f (a, Mlin a + ω) at havg
  simp_rw [← hhat_eq] at havg
  obtain ⟨lam, hlam⟩ := exists_fourierHat_ge_of_deriv_avg g hg_le ω γ hγ0 havg
  let ψ : (Fin n → ZMod p) → ℂ := fun x => φ x * charP p (dotV lam x)
  have hcorr : fourierHat g lam =
      (Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ * ∑ x : Fin n → ZMod p, f x * star (ψ x) := by
    unfold fourierHat
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    dsimp only [g, ψ]
    rw [star_mul' (φ x) (charP p (dotV lam x)), star_charP p (dotV lam x)]; ring
  refine ⟨ψ, ?_, by rwa [← hcorr]⟩
  -- Show ψ is a classical quadratic phase.
  let q : Fin n → Fin n → ZMod p := fun i j => if i = j then inv2 * M i i else M i j
  refine ⟨0, lam, q, fun x => ?_⟩
  dsimp only [ψ, φ]
  rw [← charP_add, zero_add]
  congr 1
  rw [add_comm]
  congr 1
  unfold dotV Mlin
  simp_rw [Finset.mul_sum]
  have hsplit : ∀ i j : Fin n,
      inv2 * (x i * (M i j * x j)) =
        (if i = j then inv2 * M i i * x i * x j else 0) +
        (if i < j then inv2 * M i j * x i * x j else 0) +
        (if j < i then inv2 * M i j * x i * x j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp only [ne_of_lt hlt, hlt, not_lt.mpr (le_of_lt hlt), ↓reduceIte]; ring
    · simp only [lt_irrefl, ↓reduceIte]; ring
    · simp only [ne_of_gt hgt, hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hgt_eq : ∑ i : Fin n, ∑ j : Fin n, (if j < i then inv2 * M i j * x i * x j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (if i < j then inv2 * M i j * x i * x j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    split_ifs
    · rw [hM j i]; ring
    · rfl
  rw [hgt_eq, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  dsimp only [q]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp only [ne_of_lt hlt, hlt, le_of_lt hlt, ↓reduceIte, zero_add]
    calc inv2 * M i j * x i * x j + inv2 * M i j * x i * x j
        = ((2 : ZMod p) * inv2) * (M i j * x i * x j) := by ring
      _ = 1 * (M i j * x i * x j) := by rw [h2inv]
      _ = M i j * x i * x j := one_mul _
  · simp only [lt_irrefl, le_refl, ↓reduceIte, add_zero]
  · simp only [ne_of_gt hgt, not_lt.mpr (le_of_lt hgt), not_le.mpr hgt, ↓reduceIte, add_zero]

/-- Phase extraction from a symmetric matrix `M` and shift `ω` at `p = 2` (yields a fourth-root
    quadratic phase with correlation `≥ γ`). -/
lemma phase_of_symmetric_graph_two {n : ℕ}
    (f : (Fin n → ZMod 2) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (M : Fin n → Fin n → ZMod 2) (hM : ∀ i j, M i j = M j i)
    (ω : Fin n → ZMod 2) (γ : ℝ) (hγ0 : 0 ≤ γ)
    (havg : γ ^ 2 ≤ (Fintype.card (Fin n → ZMod 2) : ℝ)⁻¹ *
        ∑ a : Fin n → ZMod 2, u3Weight f (a, (fun i => ∑ j : Fin n, M i j * a j) + ω)) :
    ∃ ψ : (Fin n → ZMod 2) → ℂ,
      IsFourthRootQuadPhase n ψ ∧
      γ ≤ ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
          ∑ x : Fin n → ZMod 2, f x * star (ψ x)‖ := by
  let Mlin : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun a i => ∑ j : Fin n, M i j * a j
  let q_off : (Fin n → ZMod 2) → ZMod 2 := fun x =>
    ∑ i : Fin n, ∑ j : Fin n, if i < j then M i j * x i * x j else 0
  let φ : (Fin n → ZMod 2) → ℂ := fun x =>
    Complex.I ^ (∑ i : Fin n, (M i i).val * (x i).val) * charP 2 (q_off x)
  have hnorm_φ : ∀ x, ‖φ x‖ = 1 := fun x => by
    dsimp only [φ]; rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_charP]
  let g : (Fin n → ZMod 2) → ℂ := fun x => f x * star (φ x)
  have hg_le : ∀ x, ‖g x‖ ≤ 1 := fun x => by
    dsimp only [g]; rw [norm_mul, norm_star, hnorm_φ x, mul_one]; exact hf x
  -- Compute deriv φ a x = c_a * charP 2 (dotV (Mlin a) x).
  have hbit : ∀ m u h : ZMod 2,
      Complex.I ^ (m.val * (u + h).val) * star (Complex.I ^ (m.val * u.val)) =
        Complex.I ^ (m.val * h.val) * charP 2 (m * h * u) := by
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
      have hlt : x.val < 2 := ZMod.val_lt x
      have hv : x.val = 0 ∨ x.val = 1 := by omega
      rcases hv with h0 | h1
      · left; exact (ZMod.val_eq_zero x).mp h0
      · right; rw [← ZMod.natCast_zmod_val x, h1]; norm_num
    have h0v : (0 : ZMod 2).val = 0 := rfl
    have h1v : (1 : ZMod 2).val = 1 := rfl
    have h11v : ((1 : ZMod 2) + 1).val = 0 := rfl
    intro m u h
    rcases hz2 m with rfl | rfl <;> rcases hz2 u with rfl | rfl <;> rcases hz2 h with rfl | rfl <;>
      simp [h0v, h1v, h11v, charP_zero, charP_two_one]
  have hderiv_φ : ∀ a x : Fin n → ZMod 2,
      deriv φ a x =
        (Complex.I ^ (∑ i : Fin n, (M i i).val * (a i).val) * charP 2 (q_off a)) *
          charP 2 (dotV (Mlin a) x) := by
    intro a x
    unfold deriv
    dsimp only [φ]
    rw [star_mul', star_charP]
    have hdiag : Complex.I ^ (∑ i : Fin n, (M i i).val * (x i + a i).val) *
          star (Complex.I ^ (∑ i : Fin n, (M i i).val * (x i).val)) =
        Complex.I ^ (∑ i : Fin n, (M i i).val * (a i).val) *
          charP 2 (∑ i : Fin n, M i i * a i * x i) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_pow_eq_pow_sum, star_prod, ← Finset.prod_mul_distrib,
        charP_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => hbit (M i i) (x i) (a i))
    have hoff : charP 2 (q_off (x + a)) * charP 2 (-q_off x) =
        charP 2 (q_off a) * charP 2 (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then M i j * a j * x i else 0) := by
      rw [← charP_add, ← charP_add]
      congr 1
      have hsub : q_off (x + a) + -q_off x =
          q_off a +
          (∑ i : Fin n, ∑ j : Fin n, if i < j then M i j * a i * x j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if i < j then M i j * a j * x i else 0) := by
        dsimp only [q_off]
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs
        · simp only [Pi.add_apply]; ring
        · simp
      rw [hsub, add_assoc]
      congr 1
      have hswap : (∑ i : Fin n, ∑ j : Fin n, if i < j then M i j * a i * x j else 0) =
          ∑ i : Fin n, ∑ j : Fin n, if j < i then M i j * a j * x i else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        split_ifs
        · rw [hM j i]
        · rfl
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
      · simp
      · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
    have hdot_split : (∑ i : Fin n, M i i * a i * x i) +
        (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then M i j * a j * x i else 0) =
        dotV (Mlin a) x := by
      unfold dotV Mlin
      simp_rw [Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hdiag_i : M i i * a i * x i = ∑ j : Fin n, if i = j then M i j * a j * x i else 0 := by
        rw [Finset.sum_ite_eq Finset.univ i]; simp
      rw [hdiag_i, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hij : i = j <;> simp [hij]
    calc Complex.I ^ (∑ i, (M i i).val * (x i + a i).val) * charP 2 (q_off (x + a)) *
          (star (Complex.I ^ (∑ i, (M i i).val * (x i).val)) * charP 2 (-q_off x))
        = (Complex.I ^ (∑ i, (M i i).val * (x i + a i).val) *
            star (Complex.I ^ (∑ i, (M i i).val * (x i).val))) *
          (charP 2 (q_off (x + a)) * charP 2 (-q_off x)) := by ring
      _ = (Complex.I ^ (∑ i, (M i i).val * (a i).val) * charP 2 (∑ i, M i i * a i * x i)) *
          (charP 2 (q_off a) * charP 2 (∑ i, ∑ j, if i ≠ j then M i j * a j * x i else 0)) := by
          rw [hdiag, hoff]
      _ = (Complex.I ^ (∑ i, (M i i).val * (a i).val) * charP 2 (q_off a)) *
          (charP 2 (∑ i, M i i * a i * x i) *
            charP 2 (∑ i, ∑ j, if i ≠ j then M i j * a j * x i else 0)) := by ring
      _ = _ := by rw [← charP_add, hdot_split]
  have hhat_eq : ∀ a : Fin n → ZMod 2,
      ‖fourierHat (deriv g a) ω‖ ^ 2 = u3Weight f (a, Mlin a + ω) := by
    intro a
    set ca : ℂ := Complex.I ^ (∑ i : Fin n, (M i i).val * (a i).val) * charP 2 (q_off a)
    have hca : ‖ca‖ = 1 := by
      dsimp only [ca]; rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_charP]
    have hhat : fourierHat (deriv g a) ω = star ca * fourierHat (deriv f a) (Mlin a + ω) := by
      unfold fourierHat deriv
      rw [← mul_assoc, mul_comm (star ca) _, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp only [g]
      have hd : (f (x + a) * star (φ (x + a))) * star (f x * star (φ x)) =
          (f (x + a) * star (f x)) * star (deriv φ a x) := by
        unfold deriv
        rw [star_mul' (f x) (star (φ x)), star_star, star_mul' (φ (x + a)) (star (φ x)), star_star]
        ring
      rw [hd, hderiv_φ a x, star_mul' ca (charP 2 (dotV (Mlin a) x)), star_charP, dotV_add_left]
      have hch : charP 2 (-dotV (Mlin a) x) * charP 2 (-dotV ω x) =
          charP 2 (-(dotV (Mlin a) x + dotV ω x)) := by
        rw [← charP_add]; congr 1; ring
      calc f (x + a) * star (f x) * (star ca * charP 2 (-dotV (Mlin a) x)) * charP 2 (-dotV ω x)
          = star ca * (f (x + a) * star (f x) * (charP 2 (-dotV (Mlin a) x) * charP 2 (-dotV ω x))) := by
            ring
        _ = _ := by rw [hch]
    unfold u3Weight
    dsimp only
    rw [hhat, norm_mul, norm_star, hca, one_mul]
  change γ ^ 2 ≤ (Fintype.card (Fin n → ZMod 2) : ℝ)⁻¹ *
      ∑ a : Fin n → ZMod 2, u3Weight f (a, Mlin a + ω) at havg
  simp_rw [← hhat_eq] at havg
  obtain ⟨lam, hlam⟩ := exists_fourierHat_ge_of_deriv_avg g hg_le ω γ hγ0 havg
  let ψ : (Fin n → ZMod 2) → ℂ := fun x => φ x * charP 2 (dotV lam x)
  have hcorr : fourierHat g lam =
      (Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ * ∑ x : Fin n → ZMod 2, f x * star (ψ x) := by
    unfold fourierHat
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    dsimp only [g, ψ]
    rw [star_mul' (φ x) (charP 2 (dotV lam x)), star_charP]; ring
  refine ⟨ψ, ?_, by rwa [← hcorr]⟩
  refine ⟨0, fun i => M i i, lam, M, fun x => ?_⟩
  dsimp only [ψ, φ, q_off]
  rw [mul_assoc, ← charP_add, zero_add]
  congr 2
  unfold dotV
  rw [add_comm]

/-- Theorem 3 (eq. 1.5), general prime `p` and difference cap `IsDiffCap p b`:
    for `|f| ≤ 1` and `u3Norm8 f ≥ η^8` (`η ∈ (0, 1]`), there exists a classical quadratic
    phase `ψ` with correlation `≥ 2^{-1_{p=2}/2} η^{16 + 24 b}`. -/
theorem u3_inverse_of_diffCap {p n : ℕ} [Fact (Nat.Prime p)]
    {b : ℝ} (hb : IsDiffCap p b)
    (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (hη0 : 0 < η) (_hη1 : η ≤ 1) (hu3 : η ^ 8 ≤ u3Norm8 f) :
    ∃ ψ : (Fin n → ZMod p) → ℂ,
      IsClassicalQuadPhase p n ψ ∧
      (if p = 2 then (Real.sqrt 2)⁻¹ else 1) * η ^ (16 + 24 * b) ≤
        ‖(Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ *
          ∑ x : Fin n → ZMod p, f x * star (ψ x)‖ := by
  have hp2_ge : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hb0 : 0 ≤ b := isDiffCap_nonneg hp2_ge hb
  have hpos : 0 < u3Norm8 f := lt_of_lt_of_le (pow_pos hη0 8) hu3
  have hcyc : IsCyclicCap p b b := hb.to_cyclicCap hp2_ge
  obtain ⟨R, hiso, hR⟩ := exists_isotropic_subgroup_of_cyclicCap (by linarith) hcyc f hf hpos
  have hη_pow : η ^ (16 + 24 * b) ≤ (u3Norm8 f) ^ (2 + b + 2 * b) := by
    have h1 : (η ^ 8) ^ (2 + b + 2 * b) ≤ (u3Norm8 f) ^ (2 + b + 2 * b) :=
      Real.rpow_le_rpow (le_of_lt (pow_pos hη0 8)) hu3 (by linarith)
    have h2 : (η ^ 8) ^ (2 + b + 2 * b) = η ^ (16 + 24 * b) := by
      rw [← Real.rpow_natCast η 8, ← Real.rpow_mul (le_of_lt hη0)]
      congr 1; push_cast; ring
    linarith
  have hγ_ge : η ^ (16 + 24 * b) ≤ subgroupMass (u3SubLaw f hf hpos) R := hη_pow.trans hR
  have hγ_nn : 0 ≤ subgroupMass (u3SubLaw f hf hpos) R :=
    (Real.rpow_nonneg (le_of_lt hη0) _).trans hγ_ge
  obtain ⟨M, ω, hM, havg⟩ := exists_symmetric_graph_of_isotropic f hf hpos R hiso
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨ψ4, hψ4, hcorr4⟩ := phase_of_symmetric_graph_two f hf M hM ω _ hγ_nn havg
    obtain ⟨ψ, hψ, hcorr⟩ := classical_of_fourthRoot f ψ4 hψ4
    refine ⟨ψ, hψ, ?_⟩
    simp only [↓reduceIte]
    have hle1 : (Real.sqrt 2)⁻¹ * η ^ (16 + 24 * b) ≤
        (Real.sqrt 2)⁻¹ * ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
          ∑ x : Fin n → ZMod 2, f x * star (ψ4 x)‖ :=
      mul_le_mul_of_nonneg_left (hγ_ge.trans hcorr4) (inv_nonneg.mpr (Real.sqrt_nonneg 2))
    exact hle1.trans hcorr
  · obtain ⟨ψ, hψ, hcorr⟩ := phase_of_symmetric_graph_odd hp2 f hf M hM ω _ hγ_nn havg
    refine ⟨ψ, hψ, ?_⟩
    simp only [hp2, ↓reduceIte, one_mul]
    exact hγ_ge.trans hcorr

/-- Sharpened binary `U^3` inverse theorem for fourth-root quadratic phases under
    `IsCyclicCap 2 (23 / 5) (23 / 5)`: correlation `≥ η^{632 / 5}`. -/
theorem u3_inverse_binary_fourthRoot {n : ℕ}
    (hcap : IsCyclicCap 2 (23 / 5) (23 / 5))
    (f : (Fin n → ZMod 2) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (hη0 : 0 < η) (_hη1 : η ≤ 1) (hu3 : η ^ 8 ≤ u3Norm8 f) :
    ∃ ψ : (Fin n → ZMod 2) → ℂ,
      IsFourthRootQuadPhase n ψ ∧
      η ^ ((632 : ℝ) / 5) ≤
        ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
          ∑ x : Fin n → ZMod 2, f x * star (ψ x)‖ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < u3Norm8 f := lt_of_lt_of_le (pow_pos hη0 8) hu3
  obtain ⟨R, hiso, hR⟩ := exists_isotropic_subgroup_of_cyclicCap (p := 2) (c₁ := 23 / 5)
    (c₂ := 23 / 5) (by norm_num) hcap f hf hpos
  have hη_pow : η ^ ((632 : ℝ) / 5) ≤ (u3Norm8 f) ^ ((2 : ℝ) + 23 / 5 + 2 * (23 / 5)) := by
    have h1 : (η ^ 8) ^ ((2 : ℝ) + 23 / 5 + 2 * (23 / 5)) ≤
        (u3Norm8 f) ^ ((2 : ℝ) + 23 / 5 + 2 * (23 / 5)) :=
      Real.rpow_le_rpow (le_of_lt (pow_pos hη0 8)) hu3 (by norm_num)
    have h2 : (η ^ 8) ^ ((2 : ℝ) + 23 / 5 + 2 * (23 / 5)) = η ^ ((632 : ℝ) / 5) := by
      rw [← Real.rpow_natCast η 8, ← Real.rpow_mul (le_of_lt hη0)]
      congr 1; norm_num
    linarith
  have hγ_ge : η ^ ((632 : ℝ) / 5) ≤ subgroupMass (u3SubLaw f hf hpos) R := hη_pow.trans hR
  have hγ_nn : 0 ≤ subgroupMass (u3SubLaw f hf hpos) R :=
    (Real.rpow_nonneg (le_of_lt hη0) _).trans hγ_ge
  obtain ⟨M, ω, hM, havg⟩ := exists_symmetric_graph_of_isotropic f hf hpos R hiso
  obtain ⟨ψ4, hψ4, hcorr4⟩ := phase_of_symmetric_graph_two f hf M hM ω _ hγ_nn havg
  exact ⟨ψ4, hψ4, hγ_ge.trans hcorr4⟩

/-- Sharpened binary `U^3` inverse theorem for classical quadratic phases under
    `IsCyclicCap 2 (23 / 5) (23 / 5)`: correlation `≥ 2^{-1/2} η^{632 / 5}`. -/
theorem u3_inverse_binary_classical {n : ℕ}
    (hcap : IsCyclicCap 2 (23 / 5) (23 / 5))
    (f : (Fin n → ZMod 2) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hu3 : η ^ 8 ≤ u3Norm8 f) :
    ∃ ψ : (Fin n → ZMod 2) → ℂ,
      IsClassicalQuadPhase 2 n ψ ∧
      (Real.sqrt 2)⁻¹ * η ^ ((632 : ℝ) / 5) ≤
        ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
          ∑ x : Fin n → ZMod 2, f x * star (ψ x)‖ := by
  obtain ⟨ψ4, hψ4, hcorr4⟩ := u3_inverse_binary_fourthRoot hcap f hf hη0 hη1 hu3
  obtain ⟨ψ, hψ, hcorr⟩ := classical_of_fourthRoot f ψ4 hψ4
  refine ⟨ψ, hψ, ?_⟩
  exact (mul_le_mul_of_nonneg_left hcorr4 (inv_nonneg.mpr (Real.sqrt_nonneg 2))).trans hcorr

/-- Sharpened binary `U^3` inverse theorem for classical phases when `η ≤ 1 / 2`:
    correlation `≥ η^{1269 / 10}`. -/
theorem u3_inverse_binary_classical_small {n : ℕ}
    (hcap : IsCyclicCap 2 (23 / 5) (23 / 5))
    (f : (Fin n → ZMod 2) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (hu3 : η ^ 8 ≤ u3Norm8 f) :
    ∃ ψ : (Fin n → ZMod 2) → ℂ,
      IsClassicalQuadPhase 2 n ψ ∧
      η ^ ((1269 : ℝ) / 10) ≤
        ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
          ∑ x : Fin n → ZMod 2, f x * star (ψ x)‖ := by
  obtain ⟨ψ, hψ, hcorr⟩ := u3_inverse_binary_classical hcap f hf hη0 (by linarith) hu3
  refine ⟨ψ, hψ, ?_⟩
  have hsqrt_le : η ^ ((1 : ℝ) / 2) ≤ (Real.sqrt 2)⁻¹ := by
    have h1 : η ^ ((1 : ℝ) / 2) ≤ ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (le_of_lt hη0) hη_half (by norm_num)
    have h2 : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), one_div]
    linarith
  have hpow : η ^ ((1269 : ℝ) / 10) = η ^ ((1 : ℝ) / 2) * η ^ ((632 : ℝ) / 5) := by
    rw [← Real.rpow_add hη0]; congr 1; norm_num
  rw [hpow]
  exact (mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg (le_of_lt hη0) _)).trans hcorr

end QuadPhaseExtraction

/-! ## Section 5: Energy-to-Subgroup Bound (Theorem 3, Section 7 End) -/

section EnergyToSubgroup

/-- The set of additive quadruples `((x, y), (x', y')) ∈ A^4` with `x + y = x' + y'`. -/
def additiveEnergyQuad {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    Finset ((G × G) × (G × G)) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)

/-- Additive energy `E(A) = |{(x, y, x', y') ∈ A^4 : x + y = x' + y'}|`. -/
def additiveEnergy {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : ℕ :=
  (additiveEnergyQuad A).card

lemma additiveEnergyQuad_nonempty {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) : (additiveEnergyQuad A).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  exact ⟨((a, a), (a, a)), Finset.mem_filter.mpr
    ⟨Finset.mk_mem_product (Finset.mk_mem_product ha ha) (Finset.mk_mem_product ha ha), rfl⟩⟩

lemma additiveEnergy_eq_sum_sq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    additiveEnergy A = ∑ s : G, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card ^ 2 := by
  unfold additiveEnergy additiveEnergyQuad
  have hpart : ∑ s : G, (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) ×ˢ
        ((A ×ˢ A).filter (fun p => p.1 + p.2 = s))).card =
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨⟨x, y⟩, ⟨x', y'⟩⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_filter]
      constructor
      · rintro ⟨s, ⟨hxy, hs1⟩, ⟨hx'y', hs2⟩⟩
        exact ⟨⟨hxy, hx'y'⟩, hs1.trans hs2.symm⟩
      · rintro ⟨⟨hxy, hx'y'⟩, heq⟩
        exact ⟨x + y, ⟨hxy, rfl⟩, ⟨hx'y', heq.symm⟩⟩
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      simp only [Finset.mem_product, Finset.mem_filter] at hq₁ hq₂
      exact hne (hq₁.1.2.symm.trans hq₂.1.2)
  rw [← hpart]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.card_product, sq]

lemma additiveEnergy_le_cube {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    additiveEnergy A ≤ A.card ^ 3 := by
  unfold additiveEnergy additiveEnergyQuad
  have hinj : Set.InjOn (fun q : (G × G) × (G × G) => (q.1.1, q.1.2, q.2.1))
      ↑(((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)) := by
    rintro ⟨⟨x₁, y₁⟩, ⟨x'₁, y'₁⟩⟩ h1 ⟨⟨x₂, y₂⟩, ⟨x'₂, y'₂⟩⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    have hy' : y'₁ = y'₂ := add_left_cancel (h1.2.symm.trans h2.2)
    subst hy'
    rfl
  have hsub : (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).image
      (fun q => (q.1.1, q.1.2, q.2.1)) ⊆ A ×ˢ (A ×ˢ A) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨q, hq, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    exact ⟨hq.1.1.1, hq.1.1.2, hq.1.2.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_product] at hcard
  have hcube : A.card * (A.card * A.card) = A.card ^ 3 := by ring
  omega

/-- General energy-to-subgroup bound from any cyclic cap `IsCyclicCap m a c` with
    `0 ≤ γ` satisfying `1 ≤ 3 * γ`, `1 + c ≤ γ`, and `a + c ≤ γ`. -/
theorem energy_to_subgroup_of_cyclicCap {m : ℕ} {a c γ : ℝ}
    (hcap : IsCyclicCap m a c) (hγ1 : 1 ≤ 3 * γ) (hγ2 : 1 + c ≤ γ) (hγ3 : a + c ≤ γ)
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (ht : IsTorsion m G)
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hE : (A.card : ℝ) ^ 3 / K ≤ (additiveEnergy A : ℝ)) :
    ∃ (V : AddSubgroup G) (x : G),
      0 < (A.filter (fun g => g - x ∈ subgroupFinset V)).card ∧
      (A.card : ℝ) * (Nat.card ↥V : ℝ) /
          ((A.filter (fun g => g - x ∈ subgroupFinset V)).card : ℝ) ^ 2 ≤ K ^ γ := by
  classical
  have hE_ne := additiveEnergyQuad_nonempty hA
  set E_set := additiveEnergyQuad A
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hEpos : (0 : ℝ) < (additiveEnergy A : ℝ) := Nat.cast_pos.mpr hE_ne.card_pos
  -- Uniform law Ω on additive quadruples ((X, Y), (X', Y')) with X + Y = X' + Y'.
  let Ω : FinLaw ((G × G) × (G × G)) := FinLaw.uniform E_set hE_ne
  let Xv : (G × G) × (G × G) → G := fun q => q.1.1
  let Yv : (G × G) × (G × G) → G := fun q => q.1.2
  let Sv : (G × G) × (G × G) → G := fun q => q.1.1 + q.1.2
  let P : FinLaw G := Ω.map Xv
  -- Symmetry swapping X and Y leaves Ω invariant.
  let eSwap : ((G × G) × (G × G)) ≃ ((G × G) × (G × G)) :=
    { toFun := fun q => ((q.1.2, q.1.1), q.2)
      invFun := fun q => ((q.1.2, q.1.1), q.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hΩ_swap : Ω.map eSwap = Ω := by
    ext q
    rw [FinLaw.map_p_of_equiv]
    change (FinLaw.uniform E_set hE_ne).p (eSwap.symm q) = (FinLaw.uniform E_set hE_ne).p q
    rw [FinLaw.uniform_p, FinLaw.uniform_p]
    have hiff : eSwap.symm q ∈ E_set ↔ q ∈ E_set := by
      rcases q with ⟨⟨x, y⟩, ⟨x', y'⟩⟩
      simp only [eSwap, E_set, additiveEnergyQuad, Finset.mem_filter, Finset.mem_product,
        Equiv.coe_fn_symm_mk]
      constructor
      · rintro ⟨⟨⟨hy, hx⟩, h2⟩, hsum⟩; exact ⟨⟨⟨hx, hy⟩, h2⟩, by rw [add_comm]; exact hsum⟩
      · rintro ⟨⟨⟨hx, hy⟩, h2⟩, hsum⟩; exact ⟨⟨⟨hy, hx⟩, h2⟩, by rw [add_comm]; exact hsum⟩
    by_cases hq : q ∈ E_set
    · simp [hq, hiff.mpr hq]
    · simp [hq, mt hiff.mp hq]
  have hY_eq_P : Ω.map Yv = P := by
    have hcomp : Ω.map Yv = (Ω.map eSwap).map Xv := by rw [FinLaw.map_comp]; rfl
    rw [hcomp, hΩ_swap]
  have hYS_eq_XS : Ω.map (fun q => (Yv q, Sv q)) = Ω.map (fun q => (Xv q, Sv q)) := by
    have hcomp : Ω.map (fun q => (Yv q, Sv q)) = (Ω.map eSwap).map (fun q => (Xv q, Sv q)) := by
      rw [FinLaw.map_comp]; congr 1; funext ⟨⟨x, y⟩, ⟨x', y'⟩⟩
      exact Prod.ext rfl (add_comm x y)
    rw [hcomp, hΩ_swap]
  -- Support of P lies in A.
  have hP_supp : ∀ g : G, g ∉ A → P.p g = 0 := by
    intro g hg
    unfold P
    rw [FinLaw.map_p]
    refine Finset.sum_eq_zero (fun q hq => ?_)
    have hqx : q.1.1 = g := (Finset.mem_filter.mp hq).2
    change (FinLaw.uniform E_set hE_ne).p q = 0
    rw [FinLaw.uniform_p]
    split_ifs with hmem
    · exfalso
      simp only [E_set, additiveEnergyQuad, Finset.mem_filter, Finset.mem_product] at hmem
      exact hg (hqx ▸ hmem.1.1.1)
    · rfl
  -- Entropy decomposition: log_2 E(A) = 3 H(P) - I(X : Y) - I(X : S).
  set J_XS : FinLaw (G × G) := Ω.map (fun q => (Xv q, Sv q))
  set J_XY : FinLaw (G × G) := Ω.map (fun q => (Xv q, Yv q))
  set h := shannonH P
  set j := mutInfo J_XY
  set e := mutInfo J_XS
  set z := Real.logb 2 (A.card : ℝ) - h
  have hH_XY_eq_XS : shannonH J_XY = shannonH J_XS :=
    shannonH_map_eq_of_bij Ω (fun q => (Xv q, Yv q)) (fun q => (Xv q, Sv q))
      (fun p => (p.1, p.1 + p.2)) (fun p => (p.1, p.2 - p.1))
      (fun _ => rfl) (fun q => Prod.ext rfl (by dsimp only [Xv, Yv, Sv]; abel))
  -- Identify Ω (via (s, x, x')) with J_XS.swap.condCouple to get H(Ω) = H(S) + 2 H(X | S).
  have hH_Ω : shannonH Ω = shannonH J_XS.snd + 2 * condH J_XS := by
    let r : G → ℕ := fun s => ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card
    have hJS_p : ∀ s : G, J_XS.snd.p s = ((r s : ℝ) ^ 2) / (additiveEnergy A : ℝ) := by
      intro s
      have hsnd : J_XS.snd = Ω.map Sv := by unfold J_XS FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hsnd, FinLaw.map_p]
      have hterm : ∀ q : (G × G) × (G × G), Ω.p q =
          if q ∈ E_set then (additiveEnergy A : ℝ)⁻¹ else 0 :=
        fun q => FinLaw.uniform_p E_set hE_ne q
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : Finset.univ.filter (fun q : (G × G) × (G × G) => Sv q = s ∧ q ∈ E_set) =
          ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) ×ˢ
            ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) := by
        ext ⟨⟨x, y⟩, ⟨x', y'⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Sv,
          E_set, additiveEnergyQuad]
        constructor
        · rintro ⟨hs, ⟨⟨h1, h2⟩, heq⟩⟩; exact ⟨⟨h1, hs⟩, ⟨h2, heq.symm.trans hs⟩⟩
        · rintro ⟨⟨h1, hs1⟩, ⟨h2, hs2⟩⟩; exact ⟨hs1, ⟨⟨h1, h2⟩, hs1.trans hs2.symm⟩⟩
      rw [hfilt, Finset.card_product]
      push_cast
      ring
    have hJXS_p : ∀ x s : G, J_XS.p (x, s) =
        if x ∈ A ∧ s - x ∈ A then (r s : ℝ) / (additiveEnergy A : ℝ) else 0 := by
      intro x s
      unfold J_XS
      rw [FinLaw.map_p]
      have hterm : ∀ q : (G × G) × (G × G), Ω.p q =
          if q ∈ E_set then (additiveEnergy A : ℝ)⁻¹ else 0 :=
        fun q => FinLaw.uniform_p E_set hE_ne q
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hmem : x ∈ A ∧ s - x ∈ A
      · have hfilt : Finset.univ.filter (fun q : (G × G) × (G × G) => (Xv q, Sv q) = (x, s) ∧ q ∈ E_set) =
            ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).image (fun p => ((x, s - x), p)) := by
          ext ⟨⟨x₁, y₁⟩, p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image,
            Xv, Sv, E_set, additiveEnergyQuad, Finset.mem_product]
          constructor
          · rintro ⟨⟨rfl, hs⟩, ⟨⟨_, hp⟩, heq⟩⟩
            have hy1 : y₁ = s - x₁ := eq_sub_of_add_eq' hs
            subst hy1
            exact ⟨p, ⟨hp, heq.symm.trans hs⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩
          · rintro ⟨p', ⟨hp', hs'⟩, ⟨rfl, rfl⟩, rfl⟩
            exact ⟨⟨rfl, add_sub_cancel x s⟩, ⟨⟨hmem, hp'⟩, (add_sub_cancel x s).trans hs'.symm⟩⟩
        rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        simp only [hmem, and_self, ↓reduceIte]
        change (r s : ℝ) * (additiveEnergy A : ℝ)⁻¹ = (r s : ℝ) / (additiveEnergy A : ℝ)
        ring
      · have hfilt : Finset.univ.filter (fun q : (G × G) × (G × G) => (Xv q, Sv q) = (x, s) ∧ q ∈ E_set) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro ⟨⟨x₁, y₁⟩, p⟩ _ ⟨hpair, hqE⟩
          simp only [Prod.mk.injEq, Xv, Sv] at hpair
          simp only [E_set, additiveEnergyQuad, Finset.mem_filter, Finset.mem_product] at hqE
          rcases hpair with ⟨rfl, hs⟩
          have hy1 : y₁ = s - x₁ := eq_sub_of_add_eq' hs
          exact hmem ⟨hqE.1.1.1, hy1 ▸ hqE.1.1.2⟩
        rw [hfilt, Finset.card_empty]
        simp [hmem]
    -- Map Ω to (S, X, X') and identify with J_XS.swap.condCouple.
    let fProj : (G × G) × (G × G) → G × G × G := fun q => (Sv q, Xv q, q.2.1)
    have hfProj_inj : Set.InjOn fProj ↑E_set := by
      rintro ⟨⟨x₁, y₁⟩, ⟨x'₁, y'₁⟩⟩ h1 ⟨⟨x₂, y₂⟩, ⟨x'₂, y'₂⟩⟩ h2 heq
      simp only [Finset.mem_coe, E_set, additiveEnergyQuad, Finset.mem_filter] at h1 h2
      simp only [fProj, Sv, Xv, Prod.mk.injEq] at heq
      rcases heq with ⟨hs, rfl, rfl⟩
      have hy : y₁ = y₂ := add_left_cancel hs
      have hy' : y'₁ = y'₂ := add_left_cancel ((h1.2.symm.trans hs).trans h2.2)
      subst hy; subst hy'; rfl
    let Ω' : FinLaw (G × G × G) := Ω.map fProj
    have hΩ'_p : ∀ s x x' : G, Ω'.p (s, x, x') =
        if x ∈ A ∧ s - x ∈ A ∧ x' ∈ A ∧ s - x' ∈ A then (additiveEnergy A : ℝ)⁻¹ else 0 := by
      intro s x x'
      unfold Ω'
      rw [FinLaw.map_p]
      have hterm : ∀ q : (G × G) × (G × G), Ω.p q =
          if q ∈ E_set then (additiveEnergy A : ℝ)⁻¹ else 0 :=
        fun q => FinLaw.uniform_p E_set hE_ne q
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.filter_filter]
      by_cases hmem : x ∈ A ∧ s - x ∈ A ∧ x' ∈ A ∧ s - x' ∈ A
      · have hfilt : Finset.univ.filter (fun q : (G × G) × (G × G) => fProj q = (s, x, x') ∧ q ∈ E_set) =
            {((x, s - x), (x', s - x'))} := by
          ext ⟨⟨a, b⟩, ⟨a', b'⟩⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            fProj, Sv, Xv, Prod.mk.injEq, E_set, additiveEnergyQuad, Finset.mem_product]
          constructor
          · rintro ⟨⟨hs, rfl, rfl⟩, ⟨_, heq⟩⟩
            exact ⟨⟨rfl, eq_sub_of_add_eq' hs⟩, ⟨rfl, eq_sub_of_add_eq' (heq.symm.trans hs)⟩⟩
          · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
            exact ⟨⟨add_sub_cancel a s, rfl, rfl⟩,
              ⟨⟨⟨hmem.1, hmem.2.1⟩, ⟨hmem.2.2.1, hmem.2.2.2⟩⟩,
                (add_sub_cancel a s).trans (add_sub_cancel a' s).symm⟩⟩
        rw [hfilt, Finset.sum_singleton]
        simp [hmem]
      · have hfilt : Finset.univ.filter (fun q : (G × G) × (G × G) => fProj q = (s, x, x') ∧ q ∈ E_set) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ _ ⟨hf, hqE⟩
          simp only [fProj, Sv, Xv, Prod.mk.injEq] at hf
          simp only [E_set, additiveEnergyQuad, Finset.mem_filter, Finset.mem_product] at hqE
          rcases hf with ⟨hs, rfl, rfl⟩
          have hb : b = s - a := eq_sub_of_add_eq' hs
          have hb' : b' = s - a' := eq_sub_of_add_eq' (hqE.2.symm.trans hs)
          exact hmem ⟨hqE.1.1.1, hb ▸ hqE.1.1.2, hqE.1.2.1, hb' ▸ hqE.1.2.2⟩
        rw [hfilt, Finset.sum_empty]
        simp [hmem]
    have hΩ'_unif : Ω' = FinLaw.uniform (E_set.image fProj) (hE_ne.image fProj) := by
      ext ⟨s, x, x'⟩
      rw [hΩ'_p s x x', FinLaw.uniform_p, Finset.card_image_of_injOn hfProj_inj]
      have hiff : (s, x, x') ∈ E_set.image fProj ↔ x ∈ A ∧ s - x ∈ A ∧ x' ∈ A ∧ s - x' ∈ A := by
        rw [Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨a, b⟩, ⟨a', b'⟩⟩, hqE, hEq⟩
          simp only [fProj, Sv, Xv, Prod.mk.injEq] at hEq
          simp only [E_set, additiveEnergyQuad, Finset.mem_filter, Finset.mem_product] at hqE
          rcases hEq with ⟨rfl, rfl, rfl⟩
          have hb : a + b - a = b := add_sub_cancel_left a b
          have hb' : a + b - a' = b' := by rw [hqE.2]; exact add_sub_cancel_left a' b'
          rw [hb, hb']
          exact ⟨hqE.1.1.1, hqE.1.1.2, hqE.1.2.1, hqE.1.2.2⟩
        · intro hmem
          refine ⟨((x, s - x), (x', s - x')), ?_, ?_⟩
          · simp only [E_set, additiveEnergyQuad, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨⟨hmem.1, hmem.2.1⟩, ⟨hmem.2.2.1, hmem.2.2.2⟩⟩,
              (add_sub_cancel x s).trans (add_sub_cancel x' s).symm⟩
          · simp [fProj, Sv, Xv]
      by_cases hmem : x ∈ A ∧ s - x ∈ A ∧ x' ∈ A ∧ s - x' ∈ A
      · simp [hmem, hiff.mpr hmem]; rfl
      · simp [hmem, mt hiff.mp hmem]
    have hH_Ω' : shannonH Ω' = shannonH Ω := by
      rw [hΩ'_unif, shannonH_uniform, Finset.card_image_of_injOn hfProj_inj]
      exact (shannonH_uniform E_set hE_ne).symm
    have hΩ'_eq_couple : Ω' = J_XS.swap.condCouple := by
      ext ⟨s, x, x'⟩
      rw [hΩ'_p s x x', FinLaw.condCouple_p]
      have hsf : J_XS.swap.fst.p s = J_XS.snd.p s := by rw [FinLaw.swap_fst]
      rw [hsf, hJS_p s]
      by_cases hrs : r s = 0
      · have hnot : ¬(x ∈ A ∧ s - x ∈ A ∧ x' ∈ A ∧ s - x' ∈ A) := by
          intro hmem
          have hmem_f : (x, s - x) ∈ (A ×ˢ A).filter (fun p => p.1 + p.2 = s) :=
            Finset.mem_filter.mpr ⟨Finset.mk_mem_product hmem.1 hmem.2.1, add_sub_cancel x s⟩
          have hpos_r : 0 < r s := Finset.card_pos.mpr ⟨_, hmem_f⟩
          omega
        simp [hnot, hrs]
      · have hrpos : (0 : ℝ) < (r s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrs)
        have hJs_pos : 0 < J_XS.swap.fst.p s := by
          rw [hsf, hJS_p s]; exact div_pos (sq_pos_of_pos hrpos) hEpos
        have hcond_p : ∀ u : G, (J_XS.swap.condFst s).p u =
            if u ∈ A ∧ s - u ∈ A then (r s : ℝ)⁻¹ else 0 := by
          intro u
          rw [J_XS.swap.condFst_p_of_pos hJs_pos, FinLaw.swap_p, hsf, hJS_p s, hJXS_p u s]
          split_ifs
          · field_simp [ne_of_gt hrpos, ne_of_gt hEpos]
          · simp
        rw [hcond_p x, hcond_p x']
        by_cases h1 : x ∈ A ∧ s - x ∈ A
        · by_cases h2 : x' ∈ A ∧ s - x' ∈ A
          · simp only [h1.1, h1.2, h2.1, h2.2, and_self, ↓reduceIte]
            field_simp [ne_of_gt hrpos, ne_of_gt hEpos]
          · simp [h2]
        · have hnot : ¬(x ∈ A ∧ s - x ∈ A ∧ x' ∈ A ∧ s - x' ∈ A) := fun h => h1 ⟨h.1, h.2.1⟩
          simp [hnot, h1]
    -- Compute shannonH J_XS.swap.condCouple = shannonH J_XS.snd + 2 * condH J_XS.
    rw [← hH_Ω', hΩ'_eq_couple]
    let M : FinLaw ((G × G) × G) := J_XS.swap.condCouple.map (fun t => ((t.2.1, t.2.2), t.1))
    have hMbij : shannonH J_XS.swap.condCouple = shannonH M := by
      symm
      exact shannonH_map_eq_self_of_bij J_XS.swap.condCouple _
        (fun q => (q.2, q.1.1, q.1.2)) (fun _ => rfl)
    have hMsnd : M.snd = J_XS.snd := by
      have h1 : M.snd = J_XS.swap.condCouple.map Prod.fst := by
        unfold M FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [h1]
      have h12 := FinLaw.condCouple_map_12 J_XS.swap
      change J_XS.swap.condCouple.map (Prod.fst ∘ fun t => (t.1, t.2.1)) = _
      rw [← FinLaw.map_comp, h12]; exact FinLaw.swap_fst J_XS
    have hMcond : ∀ s : G, 0 < J_XS.snd.p s → M.condSnd s = (J_XS.condSnd s).prod (J_XS.condSnd s) := by
      intro s hs
      have hpos' : 0 < M.snd.p s := by rwa [hMsnd]
      ext ⟨x₁, x₂⟩
      rw [M.condSnd_p_of_pos hpos', hMsnd]
      have hMp : M.p ((x₁, x₂), s) = J_XS.swap.condCouple.p (s, x₁, x₂) :=
        FinLaw.map_p_of_equiv J_XS.swap.condCouple
          { toFun := fun t : G × G × G => ((t.2.1, t.2.2), t.1)
            invFun := fun q : (G × G) × G => (q.2, q.1.1, q.1.2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } ((x₁, x₂), s)
      rw [hMp, FinLaw.condCouple_p]
      have hsf : J_XS.swap.fst.p s = J_XS.snd.p s := by rw [FinLaw.swap_fst]
      have hsc : J_XS.swap.condFst s = J_XS.condSnd s := by
        ext u
        have hpos'' : 0 < J_XS.swap.fst.p s := by rwa [hsf]
        rw [J_XS.swap.condFst_p_of_pos hpos'', J_XS.condSnd_p_of_pos hs, hsf, FinLaw.swap_p]
      rw [hsf, hsc, mul_assoc]
      change (J_XS.snd.p s * ((J_XS.condSnd s).p x₁ * (J_XS.condSnd s).p x₂)) / J_XS.snd.p s = _
      exact mul_div_cancel_left₀ _ (ne_of_gt hs)
    rw [hMbij, chain_rule M, hMsnd]
    congr 1
    unfold condH
    rw [hMsnd, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rcases eq_or_lt_of_le (J_XS.snd.nonneg s) with h0 | hspos
    · simp [← h0]
    · rw [hMcond s hspos, shannonH_prod]; ring
  -- Deduce log_2 E(A) = 3 h - j - e and 3 z + j + e ≤ log_2 K.
  have hlogE_eq : Real.logb 2 (additiveEnergy A : ℝ) = 3 * h - j - e := by
    have hH_unif : shannonH Ω = Real.logb 2 (additiveEnergy A : ℝ) := shannonH_uniform E_set hE_ne
    have hJXY_fst : J_XY.fst = P := by unfold J_XY FinLaw.fst; rw [FinLaw.map_comp]; rfl
    have hJXY_snd : J_XY.snd = P := by
      unfold J_XY FinLaw.snd; rw [FinLaw.map_comp]; exact hY_eq_P
    have hJXS_fst : J_XS.fst = P := by unfold J_XS FinLaw.fst; rw [FinLaw.map_comp]; rfl
    have hj_def : j = 2 * h - shannonH J_XY := by
      unfold j mutInfo; rw [hJXY_fst, hJXY_snd]; ring
    have he_def : e = h + shannonH J_XS.snd - shannonH J_XS := by
      unfold e mutInfo; rw [hJXS_fst]
    have hchain := chain_rule J_XS
    linarith
  have h3zje : 3 * z + j + e ≤ Real.logb 2 K := by
    have hlog := logb_two_le_logb_two (div_pos (pow_pos hApos 3) hK) hE
    rw [logb_two_div (ne_of_gt (pow_pos hApos 3)) (ne_of_gt hK), logb_two_pow] at hlog
    push_cast at hlog
    linarith
  -- KL divergence against uniform law U_A gives z ≥ 0 and F(P) ≤ z.
  let UA : FinLaw G := FinLaw.uniform A hA
  have hkl_PUA : klDiv P.p UA.p = z := by
    have hsumP : ∑ g ∈ A, P.p g = 1 := by
      rw [← P.sum_eq_one]
      exact Finset.sum_subset (Finset.subset_univ A) (fun g _ hg => hP_supp g hg)
    have h1 : klDiv P.p UA.p = ∑ g ∈ A, P.p g * Real.logb 2 (P.p g / UA.p g) := by
      unfold klDiv
      symm
      refine Finset.sum_subset (Finset.subset_univ A) (fun g _ hg => by rw [hP_supp g hg, zero_mul])
    have h2 : shannonH P = ∑ g ∈ A, eta (P.p g) := by
      unfold shannonH
      symm
      refine Finset.sum_subset (Finset.subset_univ A) (fun g _ hg => by rw [hP_supp g hg, eta_zero])
    rw [h1]
    have hterm : ∀ g ∈ A, P.p g * Real.logb 2 (P.p g / UA.p g) =
        P.p g * Real.logb 2 (A.card : ℝ) - eta (P.p g) := by
      intro g hg
      rcases eq_or_lt_of_le (P.nonneg g) with h0 | hgpos
      · rw [← h0]; simp [eta]
      · have hUg : UA.p g = (A.card : ℝ)⁻¹ := by
          change (FinLaw.uniform A hA).p g = _
          rw [FinLaw.uniform_p]; simp [hg]
        rw [hUg, div_inv_eq_mul, logb_two_mul (ne_of_gt hgpos) (ne_of_gt hApos)]
        unfold eta; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumP, one_mul, ← h2]
  have hdom : ∀ g : G, UA.toSubLaw.p g = 0 → P.p g = 0 := by
    intro g hg
    by_contra hPne
    have hgA : g ∈ A := by by_contra hnot; exact hPne (hP_supp g hnot)
    change (FinLaw.uniform A hA).p g = 0 at hg
    rw [FinLaw.uniform_p] at hg
    simp only [hgA, ↓reduceIte] at hg
    exact ne_of_gt (inv_pos.mpr hApos) hg
  have hz_nn : 0 ≤ z := by rw [← hkl_PUA]; exact klDiv_nonneg P UA hdom
  have hj_nn : 0 ≤ j := mutInfo_nonneg J_XY
  have he_nn : 0 ≤ e := mutInfo_nonneg J_XS
  -- Apply klPenalty UA (log_2 |A|) and cyclic cap to (X, -S, Y).
  let F := klPenalty UA.toSubLaw (Real.logb 2 (A.card : ℝ))
  have hFP : F.val P ≤ z := by
    rw [klPenalty_val]
    have hinf : klInf UA.toSubLaw P ≤ z := by
      rw [← hkl_PUA]; exact klInf_le_unsmoothed UA.toSubLaw P hdom
    linarith
  have hFcond : F.condVal J_XY ≤ z + j := by
    have hadm := (abs_le.mp (F.admissible_any J_XY)).2
    have hfst : J_XY.fst = P := by unfold J_XY FinLaw.fst; rw [FinLaw.map_comp]; rfl
    rw [hfst] at hadm
    linarith
  have hcyc := hcap.apply ht Ω Xv (fun q => -Sv q) Yv
    (fun q => by dsimp only [Xv, Yv, Sv]; abel) F
  have hI_negS_left : mutInfo (Ω.map (fun q => (Xv q, -Sv q))) = e := by
    have hmap : Ω.map (fun q => (Xv q, -Sv q)) = J_XS.map (Equiv.prodCongr (Equiv.refl G) (Equiv.neg G)) := by
      unfold J_XS; rw [FinLaw.map_comp]; rfl
    rw [hmap]
    unfold e mutInfo
    set eNeg := Equiv.prodCongr (Equiv.refl G) (Equiv.neg G)
    have hf : (J_XS.map eNeg).fst = J_XS.fst := by
      change (J_XS.map eNeg).map Prod.fst = J_XS.map Prod.fst
      rw [FinLaw.map_comp]; rfl
    have hs : (J_XS.map eNeg).snd = J_XS.snd.neg := by
      change (J_XS.map eNeg).map Prod.snd = (J_XS.map Prod.snd).map (fun x => -x)
      rw [FinLaw.map_comp J_XS, FinLaw.map_comp J_XS]; rfl
    rw [hf, hs, shannonH_neg, shannonH_map_equiv]
  have hI_negS_right : mutInfo (Ω.map (fun q => (-Sv q, Yv q))) = e := by
    set eProd := (Equiv.prodCongr (Equiv.refl G) (Equiv.neg G)).trans (Equiv.prodComm G G)
    have hmap : Ω.map (fun q => (-Sv q, Yv q)) = (Ω.map (fun q => (Yv q, Sv q))).map eProd := by
      rw [FinLaw.map_comp]; rfl
    rw [hmap, hYS_eq_XS]
    unfold e mutInfo
    have hf : (J_XS.map eProd).fst = J_XS.snd.neg := by
      change (J_XS.map eProd).map Prod.fst = (J_XS.map Prod.snd).map (fun x => -x)
      rw [FinLaw.map_comp J_XS, FinLaw.map_comp J_XS]; rfl
    have hs : (J_XS.map eProd).snd = J_XS.fst := by
      change (J_XS.map eProd).map Prod.snd = J_XS.map Prod.fst
      rw [FinLaw.map_comp]; rfl
    rw [hf, hs, shannonH_neg, shannonH_map_equiv]
    ring
  rw [hI_negS_left, hI_negS_right] at hcyc
  have hm0_le : penMinSubgroup F ≤ γ * Real.logb 2 K := by
    have h1 : penMinSubgroup F ≤ z + (1 + c) * j + (a + c) * e := by
      change penMinSubgroup F - F.condVal J_XY ≤ a * e + c * (j + e) at hcyc
      linarith
    have h2 : z + (1 + c) * j + (a + c) * e ≤ γ * (3 * z + j + e) := by
      nlinarith
    have hγ0 : 0 ≤ γ := by linarith
    have h3 : γ * (3 * z + j + e) ≤ γ * Real.logb 2 K :=
      mul_le_mul_of_nonneg_left h3zje hγ0
    linarith
  -- Extract minimizing subgroup V and maximizing coset x.
  obtain ⟨V, hV⟩ := exists_penMinSubgroup F
  obtain ⟨x, hx⟩ := exists_maxCosetMass UA.toSubLaw V
  set M_set : Finset G := A.filter (fun g => g - x ∈ subgroupFinset V)
  have hcoset_eq : maxCosetMass UA.toSubLaw V = (M_set.card : ℝ) / (A.card : ℝ) := by
    rw [← hx]
    unfold cosetMass FinLaw.toSubLaw
    have hrew : ∑ h ∈ subgroupFinset V, UA.p (x + h) =
        ∑ g ∈ M_set, (1 / (A.card : ℝ)) := by
      have h1 : ∑ h ∈ subgroupFinset V, UA.p (x + h) =
          ∑ h ∈ (subgroupFinset V).filter (fun h => x + h ∈ A), (1 / (A.card : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        simpa [one_div] using FinLaw.uniform_p A hA (x + h)
      rw [h1]
      refine Finset.sum_bij (fun h _ => x + h) ?_ ?_ ?_ ?_
      · intro h hh
        rw [Finset.mem_filter] at hh ⊢
        refine ⟨hh.2, ?_⟩
        simpa [add_sub_cancel_left] using hh.1
      · intro h₁ _ h₂ _ heq; exact add_left_cancel heq
      · intro g hg
        rw [Finset.mem_filter] at hg
        refine ⟨g - x, ?_, by abel⟩
        rw [Finset.mem_filter]
        exact ⟨hg.2, by simpa using hg.1⟩
      · intro _ _; rfl
    rw [hrew, Finset.sum_const, nsmul_eq_mul]; ring
  have hMpos_real : (0 : ℝ) < (M_set.card : ℝ) := by
    have hmp := maxCosetMass_pos UA.toSubLaw V
    rw [hcoset_eq] at hmp
    exact (div_pos_iff_of_pos_right hApos).mp hmp
  have hMpos : 0 < M_set.card := Nat.cast_pos.mp hMpos_real
  refine ⟨V, x, hMpos, ?_⟩
  have hVpos : (0 : ℝ) < (Nat.card ↥V : ℝ) := by
    rw [← card_subgroupFinset]; exact Nat.cast_pos.mpr (subgroupFinset_nonempty V).card_pos
  have hlog_lhs : Real.logb 2 ((A.card : ℝ) * (Nat.card ↥V : ℝ) / (M_set.card : ℝ) ^ 2) =
      F.val (FinLaw.uniformSubgroup V) := by
    rw [klPenalty_uniformSubgroup, hcoset_eq,
      logb_two_div (ne_of_gt (mul_pos hApos hVpos)) (ne_of_gt (sq_pos_of_pos hMpos_real)),
      logb_two_mul (ne_of_gt hApos) (ne_of_gt hVpos),
      logb_two_pow, logb_two_div (ne_of_gt hMpos_real) (ne_of_gt hApos)]
    push_cast
    ring
  have hlog_rhs : Real.logb 2 (K ^ γ) = γ * Real.logb 2 K :=
    Real.logb_rpow_eq_mul_logb_of_pos hK
  have hlog_le : Real.logb 2 ((A.card : ℝ) * (Nat.card ↥V : ℝ) / (M_set.card : ℝ) ^ 2) ≤
      Real.logb 2 (K ^ γ) := by
    rw [hlog_lhs, hV, hlog_rhs]; exact hm0_le
  by_contra hgt
  push Not at hgt
  have hlt : Real.logb 2 (K ^ γ) <
      Real.logb 2 ((A.card : ℝ) * (Nat.card ↥V : ℝ) / (M_set.card : ℝ) ^ 2) := by
    rw [logb_two_eq, logb_two_eq]
    exact div_lt_div_of_pos_right (Real.log_lt_log (Real.rpow_pos_of_pos hK γ) hgt) log2_pos
  linarith

/-- Theorem 3 energy-to-subgroup bound for any difference cap `IsDiffCap m b` with `1 ≤ b`:
    if `E(A) ≥ |A|^3 / K`, then there exist `V ≤ G` and `x ∈ G` with `m_* = |A ∩ (x + V)| > 0`
    and `|A| * |V| / m_*^2 ≤ K^{2 b}`. -/
theorem energy_to_subgroup_of_diffCap {m : ℕ} {b : ℝ} (hb : IsDiffCap m b) (hb1 : 1 ≤ b)
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (ht : IsTorsion m G)
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hE : (A.card : ℝ) ^ 3 / K ≤ (additiveEnergy A : ℝ)) :
    ∃ (V : AddSubgroup G) (x : G),
      0 < (A.filter (fun g => g - x ∈ subgroupFinset V)).card ∧
      (A.card : ℝ) * (Nat.card ↥V : ℝ) /
          ((A.filter (fun g => g - x ∈ subgroupFinset V)).card : ℝ) ^ 2 ≤
        K ^ (2 * b) := by
  by_cases hm2 : 2 ≤ m
  · exact energy_to_subgroup_of_cyclicCap (hb.to_cyclicCap hm2)
      (by linarith) (by linarith) (by linarith) ht A hA hK hE
  · interval_cases m
    · -- m = 0: IsTorsion 0 H holds for every group H, so pass to modulus m' = 2 * |G| ≥ 2.
      let m' : ℕ := 2 * Fintype.card G
      have hm' : 2 ≤ m' := by
        have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨hA.choose⟩
        omega
      have hb' : IsDiffCap m' b := fun H _ _ _ F X => hb H (fun x => zero_nsmul x) F X
      have ht' : IsTorsion m' G := fun x => by
        dsimp only [m']
        rw [mul_nsmul, card_nsmul_eq_zero]
      exact energy_to_subgroup_of_cyclicCap (hb'.to_cyclicCap hm')
        (by linarith) (by linarith) (by linarith) ht' A hA hK hE
    · -- m = 1: G is trivial (`∀ g : G, g = 0`), so A = {0}, V = ⊥, m_* = 1, and K ≥ 1.
      have hG0 : ∀ g : G, g = 0 := fun g => by simpa using ht g
      have hA_eq : A = {0} := by
        ext g
        simp only [Finset.mem_singleton]
        constructor
        · intro _; exact hG0 g
        · rintro rfl; obtain ⟨a, ha⟩ := hA; rwa [hG0 a] at ha
      have h0mem : (0 : G) ∈ subgroupFinset (⊥ : AddSubgroup G) :=
        (mem_subgroupFinset ⊥ 0).mpr (⊥ : AddSubgroup G).zero_mem
      have hfilt : ({0} : Finset G).filter (fun g => g - 0 ∈ subgroupFinset (⊥ : AddSubgroup G)) = {0} := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_singleton, sub_zero, and_iff_left_iff_imp]
        rintro rfl
        exact h0mem
      refine ⟨⊥, 0, ?_, ?_⟩
      · rw [hA_eq, hfilt]; simp
      · have hK1 : 1 ≤ K := by
          have hle : (additiveEnergy A : ℝ) ≤ (A.card : ℝ) ^ 3 := by
            exact_mod_cast additiveEnergy_le_cube A
          have hApos : (0 : ℝ) < (A.card : ℝ) ^ 3 := by
            have : 0 < A.card := hA.card_pos; positivity
          have h1 : (A.card : ℝ) ^ 3 / K ≤ (A.card : ℝ) ^ 3 := hE.trans hle
          have h2 : (A.card : ℝ) ^ 3 ≤ (A.card : ℝ) ^ 3 * K := (div_le_iff₀ hK).mp h1
          nlinarith
        have hpow : (1 : ℝ) ≤ K ^ (2 * b) := Real.one_le_rpow hK1 (by linarith)
        have hcardV : Nat.card ↥(⊥ : AddSubgroup G) = 1 := by simp
        rw [hA_eq, hfilt, hcardV]
        simpa using hpow

/-- Theorem 3 sharpened binary energy-to-subgroup bound under `IsCyclicCap 2 3 6`:
    if `E(A) ≥ |A|^3 / K` in a `2`-torsion group, then `|A| * |V| / m_*^2 ≤ K^9`. -/
theorem energy_to_subgroup_binary (hcap : IsCyclicCap 2 3 6)
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (ht : IsTorsion 2 G)
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hE : (A.card : ℝ) ^ 3 / K ≤ (additiveEnergy A : ℝ)) :
    ∃ (V : AddSubgroup G) (x : G),
      0 < (A.filter (fun g => g - x ∈ subgroupFinset V)).card ∧
      (A.card : ℝ) * (Nat.card ↥V : ℝ) /
          ((A.filter (fun g => g - x ∈ subgroupFinset V)).card : ℝ) ^ 2 ≤
        K ^ (9 : ℝ) :=
  energy_to_subgroup_of_cyclicCap (γ := 9) hcap (by norm_num) (by norm_num) (by norm_num)
    ht A hA hK hE

end EnergyToSubgroup

end PFRShear
