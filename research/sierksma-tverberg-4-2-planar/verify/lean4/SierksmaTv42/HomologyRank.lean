module

public import SierksmaTv42.F4Field
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Multilinear Polynomials, Translation Operator `L`, and Exact Homology Dimension (Lemma 5.1)

This module formalizes the `F_4`-multilinear polynomial space `V_n = MLPoly n`,
the simultaneous translation operators `tauOp n t`, the nilpotent operator
`L_op n = (tauOp n w + I) + w • (tauOp n 1 + I)`, and proves **Lemma 5.1 (`lem:homology`)**:

For every integer `m ≥ 1`,
`dim V_m - 2 * rank (L_op m) = 2 ^ ((m + 1) / 2)`.

We also record the exact operator ranks for `m = 1, ..., 8` (`[0, 1, 2, 6, 12, 28, 56, 120]`)
verified in Section 7 of the paper.
-/

@[expose] public section

namespace SierksmaTv42

open scoped BigOperators

/-! ### 1. Characteristic-2 involution cancellation helper -/

/-- In characteristic 2 (`F_4`), the sum of a function invariant under a fixed-point-free
involution on a finite set vanishes. -/
theorem sum_eq_zero_of_fpf_invol {α : Type*} [DecidableEq α] (s : Finset α)
    (σ : α → α) (g : α → F4)
    (hmem : ∀ x ∈ s, σ x ∈ s)
    (hinvol : ∀ x ∈ s, σ (σ x) = x)
    (hfp : ∀ x ∈ s, σ x ≠ x)
    (hinv : ∀ x ∈ s, g (σ x) = g x) :
    ∑ x ∈ s, g x = 0 := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    by_cases hempty : s = ∅
    · simp [hempty]
    · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hempty
      set b := σ a
      have hb : b ∈ s := hmem a ha
      have hba : b ≠ a := hfp a ha
      have hσb : σ b = a := hinvol a ha
      set s' := (s.erase a).erase b
      have hb_in : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
      have hcard' : s'.card < k := by
        have h1 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
        have h2 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hb_in
        omega
      have hsum_split : ∑ x ∈ s, g x = g a + g b + ∑ x ∈ s', g x := by
        rw [← Finset.add_sum_erase s g ha, ← Finset.add_sum_erase (s.erase a) g hb_in]
        ring
      have hsub : ∀ x ∈ s', x ∈ s := fun x hx =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hs'_mem : ∀ x ∈ s', σ x ∈ s' := by
        intro x hx
        have hxb : x ≠ b := Finset.ne_of_mem_erase hx
        have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        have hxS : x ∈ s := hsub x hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hxS⟩⟩
        · intro heq
          have := congrArg σ heq
          rw [hinvol x hxS, hσb] at this
          exact hxa this
        · intro heq
          have := congrArg σ heq
          rw [hinvol x hxS] at this
          exact hxb this
      have ih_zero : ∑ x ∈ s', g x = 0 :=
        ih s'.card hcard' s' hs'_mem
          (fun x hx => hinvol x (hsub x hx))
          (fun x hx => hfp x (hsub x hx))
          (fun x hx => hinv x (hsub x hx)) rfl
      rw [hsum_split, ih_zero, add_zero, hinv a ha, F4.add_self]

/-! ### 2. The multilinear polynomial space `MLPoly n` (`V_n`) and operator `L_op n` -/

/-- The `2^n`-dimensional `F_4`-vector space `V_n` of multilinear polynomials in `n` variables,
represented by their monomial coefficients indexed by `Finset (Fin n)`. -/
abbrev MLPoly (n : ℕ) : Type := Finset (Fin n) → F4

/-- Basis monomial `∏_{i ∈ S} X_i` in `MLPoly n`. -/
def mlBasis {n : ℕ} (S : Finset (Fin n)) : MLPoly n :=
  fun T => if T = S then 1 else 0

/-- Evaluate a multilinear polynomial `P ∈ V_n` at `c : Fin n → F_4`. -/
def evalML {n : ℕ} (P : MLPoly n) (c : Fin n → F4) : F4 :=
  ∑ S : Finset (Fin n), P S * ∏ i ∈ S, c i

@[simp] theorem evalML_zero {n : ℕ} (c : Fin n → F4) : evalML (0 : MLPoly n) c = 0 := by
  simp [evalML]

theorem evalML_add {n : ℕ} (P Q : MLPoly n) (c : Fin n → F4) :
    evalML (P + Q) c = evalML P c + evalML Q c := by
  simp only [evalML, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem evalML_smul {n : ℕ} (r : F4) (P : MLPoly n) (c : Fin n → F4) :
    evalML (r • P) c = r * evalML P c := by
  simp only [evalML, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem evalML_mlBasis {n : ℕ} (S : Finset (Fin n)) (c : Fin n → F4) :
    evalML (mlBasis S) c = ∏ i ∈ S, c i := by
  simp [evalML, mlBasis]

/-- Multilinear polynomials are uniquely determined by their values on `{0, 1}^n ⊆ F_4^n`. -/
theorem evalML_injective {n : ℕ} : Function.Injective (@evalML n) := by
  intro P Q hPQ
  have hdiff : ∀ c : Fin n → F4, evalML (P + Q) c = 0 := by
    intro c
    rw [evalML_add, hPQ, F4.add_self]
  suffices hzero : ∀ S : Finset (Fin n), (P + Q) S = 0 by
    funext S
    have h2 : P S + Q S = 0 := hzero S
    calc P S = P S + (Q S + Q S) := by rw [F4.add_self, add_zero]
      _ = (P S + Q S) + Q S := by rw [add_assoc]
      _ = Q S := by rw [h2, zero_add]
  intro S
  induction hk : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    let indS : Fin n → F4 := fun i => if i ∈ S then 1 else 0
    have hprod : ∀ T : Finset (Fin n), (∏ i ∈ T, indS i) = if T ⊆ S then 1 else 0 := by
      intro T
      by_cases hTS : T ⊆ S
      · simp only [hTS, ↓reduceIte]
        exact Finset.prod_eq_one fun i hi => by simp [indS, hTS hi]
      · simp only [hTS, ↓reduceIte]
        rw [Finset.not_subset] at hTS
        rcases hTS with ⟨i, hiT, hiS⟩
        exact Finset.prod_eq_zero hiT (by simp [indS, hiS])
    have hev := hdiff indS
    simp only [evalML, hprod, mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at hev
    have hfilt : Finset.univ.filter (fun T : Finset (Fin n) => T ⊆ S) = S.powerset := by
      ext T; simp [Finset.mem_powerset]
    rw [hfilt] at hev
    have hS_in : S ∈ S.powerset := Finset.mem_powerset_self S
    rw [← Finset.add_sum_erase _ _ hS_in] at hev
    have hrest : ∑ T ∈ S.powerset.erase S, (P + Q) T = 0 := by
      refine Finset.sum_eq_zero fun T hT => ?_
      have hne : T ≠ S := Finset.ne_of_mem_erase hT
      have hsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
      have hlt : T.card < k := by
        rw [← hk]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      exact ih T.card hlt T rfl
    rw [hrest, add_zero] at hev
    exact hev

theorem finrank_MLPoly (n : ℕ) : Module.finrank F4 (MLPoly n) = 2 ^ n := by
  rw [Module.finrank_eq_card_basis (Pi.basisFun F4 (Finset (Fin n))),
    Fintype.card_finset, Fintype.card_fin]

/-- Simultaneous translation operator `(τ_t P)(c) = P(c + t)` on `MLPoly n`. -/
def tauOp (n : ℕ) (t : F4) : MLPoly n →ₗ[F4] MLPoly n where
  toFun P T := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => T ⊆ S),
    P S * t ^ (S.card - T.card)
  map_add' P Q := by
    funext T
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r P := by
    funext T
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem evalML_tauOp {n : ℕ} (t : F4) (P : MLPoly n) (c : Fin n → F4) :
    evalML (tauOp n t P) c = evalML P (fun i => c i + t) := by
  simp only [evalML, tauOp, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∀ T : Finset (Fin n),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => T ⊆ S),
          P S * t ^ (S.card - T.card)) * (∏ i ∈ T, c i) =
        ∑ S : Finset (Fin n),
          if T ⊆ S then P S * (t ^ (S.card - T.card) * ∏ i ∈ T, c i) else 0 := by
    intro T
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun T : Finset (Fin n) => T ⊆ S) = S.powerset := by
    ext T; simp [Finset.mem_powerset]
  rw [hfilt, ← Finset.mul_sum]
  congr 1
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTS : T ⊆ S := Finset.mem_powerset.mp hT
  rw [Finset.prod_const, Finset.card_sdiff_of_subset hTS, mul_comm]

theorem tauOp_zero (n : ℕ) : tauOp n 0 = LinearMap.id := by
  apply LinearMap.ext; intro P
  apply evalML_injective
  funext c
  simp [evalML_tauOp]

theorem tauOp_comp (n : ℕ) (s t : F4) :
    (tauOp n s).comp (tauOp n t) = tauOp n (s + t) := by
  apply LinearMap.ext; intro P
  apply evalML_injective
  funext c
  simp only [LinearMap.comp_apply, evalML_tauOp]
  congr 1
  funext i
  abel

theorem tauOp_invol (n : ℕ) (t : F4) :
    (tauOp n t).comp (tauOp n t) = LinearMap.id := by
  rw [tauOp_comp, F4.add_self, tauOp_zero]

/-- The nilpotent operator `L = (τ_w + I) + w • (τ_1 + I)` of Eq. (4.2) on `MLPoly n`. -/
def L_op (n : ℕ) : MLPoly n →ₗ[F4] MLPoly n :=
  (tauOp n F4.w + LinearMap.id) + F4.w • (tauOp n F4.z1 + LinearMap.id)

theorem evalML_L_op {n : ℕ} (P : MLPoly n) (c : Fin n → F4) :
    evalML (L_op n P) c =
      evalML P (fun i => c i + F4.w) +
      F4.w * evalML P (fun i => c i + F4.z1) +
      F4.w2 * evalML P c := by
  simp only [L_op, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    evalML_add, evalML_smul, evalML_tauOp]
  have h1 : (1 : F4) + F4.w = F4.w2 := rfl
  calc
    evalML P (fun i => c i + F4.w) + evalML P c +
        F4.w * (evalML P (fun i => c i + F4.z1) + evalML P c)
      = evalML P (fun i => c i + F4.w) + F4.w * evalML P (fun i => c i + F4.z1) +
        (1 + F4.w) * evalML P c := by ring
    _ = _ := by rw [h1]

/-- `L^2 = 0` on `MLPoly n` (Section 4). -/
theorem L_op_comp_self (n : ℕ) : (L_op n).comp (L_op n) = 0 := by
  apply LinearMap.ext; intro P
  apply evalML_injective
  funext c
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, evalML_zero, evalML_L_op]
  have hww : (fun i => c i + F4.w + F4.w) = c := by funext i; rw [add_assoc, F4.add_self, add_zero]
  have h11 : (fun i => c i + F4.z1 + F4.z1) = c := by
    funext i; rw [add_assoc, F4.add_self, add_zero]
  have hw1 : (fun i => c i + F4.w + F4.z1) = (fun i => c i + F4.w2) := by
    funext i; rw [add_assoc]; rfl
  have h1w : (fun i => c i + F4.z1 + F4.w) = (fun i => c i + F4.w2) := by
    funext i; rw [add_assoc, add_comm F4.z1 F4.w]; rfl
  rw [hww, h11, hw1, h1w]
  set v0 := evalML P c
  set v1 := evalML P (fun i => c i + F4.z1)
  set vw := evalML P (fun i => c i + F4.w)
  set vw2 := evalML P (fun i => c i + F4.w2)
  have hc0 : (1 : F4) + F4.w * F4.w + F4.w2 * F4.w2 = 0 := by decide
  have hc1 : F4.w * F4.w2 + F4.w2 * F4.w = 0 := by decide
  have hcw : F4.w2 + F4.w2 = 0 := by decide
  have hcw2 : F4.w + F4.w = 0 := by decide
  calc
    (v0 + F4.w * vw2 + F4.w2 * vw) + F4.w * (vw2 + F4.w * v0 + F4.w2 * v1) +
        F4.w2 * (vw + F4.w * v1 + F4.w2 * v0)
      = (1 + F4.w * F4.w + F4.w2 * F4.w2) * v0 +
        (F4.w * F4.w2 + F4.w2 * F4.w) * v1 +
        (F4.w2 + F4.w2) * vw +
        (F4.w + F4.w) * vw2 := by ring
    _ = 0 := by rw [hc0, hc1, hcw, hcw2]; ring

/-- Affine orbit identity Eq. (4.3): if `P ∈ ker L`, then `P(c + t) = P(c) + t(P(c + 1) + P(c))`. -/
theorem evalML_affine_orbit {n : ℕ} {P : MLPoly n} (hP : L_op n P = 0)
    (c : Fin n → F4) (t : F4) :
    evalML P (fun i => c i + t) =
      evalML P c + t * (evalML P (fun i => c i + F4.z1) + evalML P c) := by
  have hL : ∀ x : Fin n → F4,
      evalML P (fun i => x i + F4.w) =
        evalML P x + F4.w * (evalML P (fun i => x i + F4.z1) + evalML P x) := by
    intro x
    have h0 : evalML (L_op n P) x = 0 := by rw [hP, evalML_zero]
    rw [evalML_L_op] at h0
    have hw2 : F4.w2 = 1 + F4.w := rfl
    rw [hw2] at h0
    have hsum : evalML P (fun i => x i + F4.w) +
        (evalML P x + F4.w * (evalML P (fun i => x i + F4.z1) + evalML P x)) = 0 := by
      calc _ = evalML P (fun i => x i + F4.w) + F4.w * evalML P (fun i => x i + F4.z1) +
            (1 + F4.w) * evalML P x := by ring
        _ = 0 := h0
    calc evalML P (fun i => x i + F4.w)
        = evalML P (fun i => x i + F4.w) +
            ((evalML P x + F4.w * (evalML P (fun i => x i + F4.z1) + evalML P x)) +
             (evalML P x + F4.w * (evalML P (fun i => x i + F4.z1) + evalML P x))) := by
          rw [F4.add_self, add_zero]
      _ = (evalML P (fun i => x i + F4.w) +
            (evalML P x + F4.w * (evalML P (fun i => x i + F4.z1) + evalML P x))) +
            (evalML P x + F4.w * (evalML P (fun i => x i + F4.z1) + evalML P x)) := by
          ring
      _ = evalML P x + F4.w * (evalML P (fun i => x i + F4.z1) + evalML P x) := by
          rw [hsum, zero_add]
  cases t with
  | z0 =>
    change evalML P (fun i => c i + 0) = evalML P c + 0 * _
    simp
  | z1 =>
    change evalML P (fun i => c i + F4.z1) =
      evalML P c + 1 * (evalML P (fun i => c i + F4.z1) + evalML P c)
    rw [one_mul, ← add_assoc, add_comm (evalML P c), add_assoc, F4.add_self, add_zero]
  | w => exact hL c
  | w2 =>
    have h1w : (fun i => c i + F4.w2) = (fun i => (c i + F4.z1) + F4.w) := by
      funext i; rw [add_assoc]; rfl
    have h11 : (fun i => (c i + F4.z1) + F4.z1) = c := by
      funext i; rw [add_assoc, F4.add_self, add_zero]
    rw [h1w, hL (fun i => c i + F4.z1), h11]
    have hw2 : F4.w2 = 1 + F4.w := rfl
    rw [hw2]
    set a := evalML P c
    set b := evalML P (fun i => c i + F4.z1)
    calc b + F4.w * (a + b) = (a + a) + b + F4.w * (b + a) := by
          rw [F4.add_self, zero_add, add_comm a b]
      _ = a + (1 + F4.w) * (b + a) := by ring

/-! ### 3. Truncated algebra `TruncAlg m = F_4[u_0, ..., u_{m-1}] / (u_i^2)` -/

/-- The commutative `F_4`-algebra `A_m = F_4[u_0, ..., u_{m-1}] / (u_i^2)`,
represented by squarefree monomial coefficients indexed by `Finset (Fin m)`. -/
@[ext]
structure TruncAlg (m : ℕ) where
  coeff : Finset (Fin m) → F4

namespace TruncAlg

variable {m : ℕ}

def monom (S : Finset (Fin m)) : TruncAlg m :=
  ⟨fun T => if T = S then 1 else 0⟩

def gen (i : Fin m) : TruncAlg m :=
  monom {i}

instance : Zero (TruncAlg m) := ⟨⟨fun _ => 0⟩⟩
instance : One (TruncAlg m) := ⟨monom ∅⟩
instance : Add (TruncAlg m) := ⟨fun f g => ⟨fun S => f.coeff S + g.coeff S⟩⟩
instance : Neg (TruncAlg m) := ⟨id⟩
instance : Sub (TruncAlg m) := ⟨fun f g => ⟨fun S => f.coeff S + g.coeff S⟩⟩
instance : SMul F4 (TruncAlg m) := ⟨fun r f => ⟨fun S => r * f.coeff S⟩⟩

/-- Disjoint-union convolution multiplication in `F_4[u_0, ..., u_{m-1}] / (u_i^2)`. -/
def mul (f g : TruncAlg m) : TruncAlg m :=
  ⟨fun S => ∑ T ∈ S.powerset, f.coeff T * g.coeff (S \ T)⟩

instance : Mul (TruncAlg m) := ⟨mul⟩

@[simp] theorem zero_coeff (S : Finset (Fin m)) : (0 : TruncAlg m).coeff S = 0 := rfl
@[simp] theorem one_coeff (S : Finset (Fin m)) :
    (1 : TruncAlg m).coeff S = if S = ∅ then 1 else 0 := rfl
@[simp] theorem add_coeff (f g : TruncAlg m) (S : Finset (Fin m)) :
    (f + g).coeff S = f.coeff S + g.coeff S := rfl
@[simp] theorem neg_coeff (f : TruncAlg m) (S : Finset (Fin m)) :
    (-f).coeff S = f.coeff S := rfl
@[simp] theorem sub_coeff (f g : TruncAlg m) (S : Finset (Fin m)) :
    (f - g).coeff S = f.coeff S + g.coeff S := rfl
@[simp] theorem smul_coeff (r : F4) (f : TruncAlg m) (S : Finset (Fin m)) :
    (r • f).coeff S = r * f.coeff S := rfl
@[simp] theorem mul_coeff (f g : TruncAlg m) (S : Finset (Fin m)) :
    (f * g).coeff S = ∑ T ∈ S.powerset, f.coeff T * g.coeff (S \ T) := rfl
@[simp] theorem monom_coeff (S T : Finset (Fin m)) :
    (monom S).coeff T = if T = S then 1 else 0 := rfl

theorem mul_comm' (f g : TruncAlg m) : f * g = g * f := by
  ext S
  simp only [mul_coeff]
  refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
  · intro T _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro T1 hT1 T2 hT2 heq
    have h1 := Finset.mem_powerset.mp hT1
    have h2 := Finset.mem_powerset.mp hT2
    have h := congrArg (fun X => S \ X) heq
    simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using h
  · intro T hT
    refine ⟨S \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩
  · intro T hT
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT), mul_comm]

theorem one_mul' (f : TruncAlg m) : 1 * f = f := by
  ext S
  simp only [mul_coeff, one_coeff]
  have h0 : (∅ : Finset (Fin m)) ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset S)
  rw [← Finset.add_sum_erase _ _ h0]
  have hrest : ∑ T ∈ S.powerset.erase ∅, (if T = ∅ then (1 : F4) else 0) * f.coeff (S \ T) = 0 :=
    Finset.sum_eq_zero fun T hT => by simp [Finset.ne_of_mem_erase hT]
  rw [hrest]
  simp

theorem mul_add' (f g h : TruncAlg m) : f * (g + h) = f * g + f * h := by
  ext S
  simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]

theorem add_mul' (f g h : TruncAlg m) : (f + g) * h = f * h + g * h := by
  rw [mul_comm', mul_add', mul_comm' h f, mul_comm' h g]

theorem zero_mul' (f : TruncAlg m) : 0 * f = 0 := by
  ext S; simp

theorem mul_zero' (f : TruncAlg m) : f * 0 = 0 := by
  ext S; simp

theorem smul_mul' (r : F4) (f g : TruncAlg m) : (r • f) * g = r • (f * g) := by
  ext S
  simp only [mul_coeff, smul_coeff, Finset.mul_sum, mul_assoc]

theorem mul_smul' (r : F4) (f g : TruncAlg m) : f * (r • g) = r • (f * g) := by
  rw [mul_comm', smul_mul', mul_comm']

theorem monom_mul_monom (A B : Finset (Fin m)) :
    monom A * monom B = if Disjoint A B then monom (A ∪ B) else 0 := by
  ext S
  simp only [mul_coeff, monom_coeff]
  by_cases hAS : A ⊆ S
  · have hA_in : A ∈ S.powerset := Finset.mem_powerset.mpr hAS
    rw [← Finset.add_sum_erase _ _ hA_in]
    have hrest : ∑ T ∈ S.powerset.erase A,
        (if T = A then (1 : F4) else 0) * (if S \ T = B then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun T hT => by simp [Finset.ne_of_mem_erase hT]
    rw [hrest, add_zero]
    simp only [↓reduceIte, one_mul]
    by_cases hdisj : Disjoint A B
    · simp only [hdisj, ↓reduceIte, monom_coeff]
      have hiff : S \ A = B ↔ S = A ∪ B := by
        constructor
        · intro h; rw [← h, Finset.union_sdiff_of_subset hAS]
        · rintro rfl; exact Finset.union_sdiff_cancel_left hdisj
      simp [hiff]
    · simp only [hdisj, ↓reduceIte, zero_coeff]
      have hne : S \ A ≠ B := fun h => hdisj (h ▸ Finset.disjoint_sdiff)
      simp [hne]
  · have h0 : ∑ T ∈ S.powerset,
        (if T = A then (1 : F4) else 0) * (if S \ T = B then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun T hT => by
        have hne : T ≠ A := fun h => hAS (h ▸ Finset.mem_powerset.mp hT)
        simp [hne]
    rw [h0]
    split_ifs with hdisj
    · simp only [monom_coeff]
      have hne : S ≠ A ∪ B := fun h => hAS (h ▸ Finset.subset_union_left)
      simp [hne]
    · rfl

theorem mul_assoc' (f g h : TruncAlg m) : (f * g) * h = f * (g * h) := by
  ext S
  -- Both sides equal `∑ A ⊆ S, ∑ B ⊆ S \ A, f A * g B * h ((S \ A) \ B)`.
  have hlhs : ((f * g) * h).coeff S =
      ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, f.coeff A * g.coeff B * h.coeff ((S \ A) \ B) := by
    simp only [mul_coeff, Finset.sum_mul]
    rw [Finset.sum_sigma']
    -- Biject `(U, A)` (`U ⊆ S, A ⊆ U`) with `(A, B)` (`A ⊆ S, B ⊆ S \ A`) via `B = U \ A`, `U = A ∪ B`.
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨U, A⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
      exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 subset_rfl⟩
    · rintro ⟨U1, A1⟩ hp1 ⟨U2, A2⟩ hp2 heq
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp1 hp2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, hdiff⟩
      have hU : U1 = U2 := by
        rw [← Finset.union_sdiff_of_subset hp1.2, ← Finset.union_sdiff_of_subset hp2.2, hdiff]
      subst hU; rfl
    · rintro ⟨A, B⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
      have hdisj : Disjoint A B := Disjoint.mono_right hp.2 Finset.disjoint_sdiff
      refine ⟨⟨A ∪ B, A⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powerset]
        exact ⟨Finset.union_subset hp.1 (hp.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
      · simp [Finset.union_sdiff_cancel_left hdisj]
    · rintro ⟨U, A⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
      have hset : S \ U = (S \ A) \ (U \ A) := by
        ext x
        simp only [Finset.mem_sdiff]
        constructor
        · intro ⟨hxS, hxU⟩
          exact ⟨⟨hxS, fun hxA => hxU (hp.2 hxA)⟩, fun h => hxU h.1⟩
        · intro ⟨⟨hxS, hxA⟩, hnot⟩
          exact ⟨hxS, fun hxU => hnot ⟨hxU, hxA⟩⟩
      rw [hset]
  have hrhs : (f * (g * h)).coeff S =
      ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, f.coeff A * g.coeff B * h.coeff ((S \ A) \ B) := by
    simp only [mul_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
  rw [hlhs, hrhs]

instance : CommRing (TruncAlg m) where
  add := (· + ·)
  add_assoc f g h := by ext S; exact add_assoc _ _ _
  zero := 0
  zero_add f := by ext S; exact zero_add _
  add_zero f := by ext S; exact add_zero _
  nsmul := fun n f => ⟨fun S => n • f.coeff S⟩
  nsmul_zero f := by ext S; change (0 : ℕ) • f.coeff S = 0; simp
  nsmul_succ n f := by
    ext S
    change ((n + 1 : ℕ) • f.coeff S) = (n • f.coeff S) + f.coeff S
    exact F4.nsmul_succ_f4 n (f.coeff S)
  neg := id
  sub := (· - ·)
  sub_eq_add_neg _ _ := rfl
  zsmul := fun n f => ⟨fun S => n • f.coeff S⟩
  zsmul_zero' f := by ext S; change (0 : ℤ) • f.coeff S = 0; simp
  zsmul_succ' n f := by
    ext S
    change ((n.succ : ℤ) • f.coeff S) = (n : ℤ) • f.coeff S + f.coeff S
    exact F4.zsmul_succ_f4 n (f.coeff S)
  zsmul_neg' n f := by
    ext S
    change (Int.negSucc n • f.coeff S) = ((n.succ : ℤ) • f.coeff S)
    exact F4.zsmul_neg_f4 n (f.coeff S)
  neg_add_cancel f := by ext S; exact F4.add_self _
  add_comm f g := by ext S; exact add_comm _ _
  mul := (· * ·)
  left_distrib := mul_add'
  right_distrib := add_mul'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  mul_assoc := mul_assoc'
  one := 1
  one_mul := one_mul'
  mul_one f := by rw [mul_comm', one_mul']
  mul_comm := mul_comm'

instance : Module F4 (TruncAlg m) where
  smul := (· • ·)
  one_smul f := by ext S; simp
  mul_smul r s f := by ext S; simp [mul_assoc]
  smul_zero r := by ext S; simp
  smul_add r f g := by ext S; simp [mul_add]
  add_smul r s f := by ext S; simp [add_mul]
  zero_smul f := by ext S; simp

instance : Algebra F4 (TruncAlg m) where
  algebraMap :=
    { toFun := fun r => r • (1 : TruncAlg m)
      map_one' := by ext S; simp
      map_mul' := fun r s => by
        rw [smul_mul', mul_smul', one_mul', smul_smul]
      map_zero' := by ext S; simp
      map_add' := fun r s => by rw [add_smul] }
  commutes' _ _ := mul_comm _ _
  smul_def' r f := by
    show r • f = (r • (1 : TruncAlg m)) * f
    rw [smul_mul', one_mul']

theorem add_self (f : TruncAlg m) : f + f = 0 := by
  ext S; exact F4.add_self _

theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → TruncAlg m) (S : Finset (Fin m)) :
    (∑ i ∈ s, f i).coeff S = ∑ i ∈ s, (f i).coeff S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem eq_sum_monom (f : TruncAlg m) :
    f = ∑ S : Finset (Fin m), f.coeff S • monom S := by
  ext T
  rw [sum_coeff]
  simp [monom_coeff]

theorem prod_gen (S : Finset (Fin m)) :
    ∏ i ∈ S, gen i = monom S := by
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.prod_cons, ih, gen, monom_mul_monom]
    have hdisj : Disjoint ({a} : Finset (Fin m)) s := by simp [ha]
    simp only [hdisj, ↓reduceIte]
    congr 1; ext x; simp

/-- Fundamental characteristic-2 nilpotency: every element in the maximal ideal `(u_0, ..., u_{m-1})`
has square `0`. -/
theorem mul_self_eq_zero {f : TruncAlg m} (hf : f.coeff ∅ = 0) : f * f = 0 := by
  ext S
  simp only [mul_coeff, zero_coeff]
  by_cases hS : S = ∅
  · subst hS; simp [hf]
  · refine sum_eq_zero_of_fpf_invol S.powerset (fun T => S \ T) (fun T => f.coeff T * f.coeff (S \ T))
      ?_ ?_ ?_ ?_
    · intro T _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro T hT; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)
    · intro T hT heq
      apply hS
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hxS
      by_cases hxT : x ∈ T
      · have hxST : x ∈ S \ T := heq.symm ▸ hxT
        exact (Finset.mem_sdiff.mp hxST).2 hxT
      · have hxST : x ∈ S \ T := Finset.mem_sdiff.mpr ⟨hxS, hxT⟩
        exact hxT (heq ▸ hxST)
    · intro T hT
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT), mul_comm]

theorem mul_const_zero_left {f g : TruncAlg m} (hf : f.coeff ∅ = 0) :
    (f * g).coeff ∅ = 0 := by
  simp [mul_coeff, hf]

theorem mul_const_zero_right {f g : TruncAlg m} (hg : g.coeff ∅ = 0) :
    (f * g).coeff ∅ = 0 := by
  simp [mul_coeff, hg]

theorem prod_const_zero {S : Finset (Fin m)} (hS : S.Nonempty)
    {φ : Fin m → TruncAlg m} (hφ : ∀ i, (φ i).coeff ∅ = 0) :
    (∏ i ∈ S, φ i).coeff ∅ = 0 := by
  rcases hS with ⟨a, ha⟩
  rw [← Finset.mul_prod_erase S φ ha]
  exact mul_const_zero_left (hφ a)

/-- Universal `F_4`-algebra endomorphism of `TruncAlg m` induced by any substitution
`u_i ↦ φ i ∈ m`. -/
def substHom (φ : Fin m → TruncAlg m) (hφ : ∀ i, (φ i).coeff ∅ = 0) :
    TruncAlg m →ₐ[F4] TruncAlg m where
  toFun f := ∑ S : Finset (Fin m), f.coeff S • ∏ i ∈ S, φ i
  map_one' := by
    have h0 : (∅ : Finset (Fin m)) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have hrest : ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).erase ∅,
        (1 : TruncAlg m).coeff S • ∏ i ∈ S, φ i = 0 :=
      Finset.sum_eq_zero fun S hS => by simp [Finset.ne_of_mem_erase hS]
    rw [hrest]; simp
  map_mul' f g := by
    have hprod_mul : ∀ A B : Finset (Fin m),
        (∏ i ∈ A, φ i) * (∏ i ∈ B, φ i) =
          if Disjoint A B then ∏ i ∈ A ∪ B, φ i else 0 := by
      intro A B
      split_ifs with hdisj
      · exact (Finset.prod_union hdisj).symm
      · rw [Finset.not_disjoint_iff] at hdisj
        rcases hdisj with ⟨k, hkA, hkB⟩
        rw [← Finset.mul_prod_erase A φ hkA, ← Finset.mul_prod_erase B φ hkB]
        calc (φ k * ∏ i ∈ A.erase k, φ i) * (φ k * ∏ i ∈ B.erase k, φ i)
            = (φ k * φ k) * ((∏ i ∈ A.erase k, φ i) * (∏ i ∈ B.erase k, φ i)) := by ring
          _ = 0 := by rw [mul_self_eq_zero (hφ k), zero_mul]
    have hmonom : ∀ A B : Finset (Fin m),
        (∑ S : Finset (Fin m), (monom A * monom B).coeff S • ∏ i ∈ S, φ i) =
          (∏ i ∈ A, φ i) * (∏ i ∈ B, φ i) := by
      intro A B
      rw [monom_mul_monom, hprod_mul]
      split_ifs with hdisj
      · simp [monom_coeff]
      · simp
    -- Expand `f * g` via `eq_sum_monom`.
    calc
      ∑ S : Finset (Fin m), (f * g).coeff S • ∏ i ∈ S, φ i
        = ∑ S : Finset (Fin m),
            (∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
              (f.coeff A * g.coeff B) * (monom A * monom B).coeff S) • ∏ i ∈ S, φ i := by
            refine Finset.sum_congr rfl fun S _ => ?_
            congr 1
            have hfg : f * g = ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
                (f.coeff A * g.coeff B) • (monom A * monom B) := by
              conv_lhs => rw [eq_sum_monom f, eq_sum_monom g]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun B _ => ?_
              rw [smul_mul', mul_smul', smul_smul]
            conv_lhs => rw [hfg]
            rw [sum_coeff]
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [sum_coeff]
            refine Finset.sum_congr rfl fun B _ => rfl
      _ = ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
            (f.coeff A * g.coeff B) •
              (∑ S : Finset (Fin m), (monom A * monom B).coeff S • ∏ i ∈ S, φ i) := by
            simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ => Finset.sum_comm
      _ = ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
            (f.coeff A • ∏ i ∈ A, φ i) * (g.coeff B • ∏ i ∈ B, φ i) := by
            refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
            rw [hmonom A B, smul_mul', mul_smul', smul_smul]
      _ = (∑ A : Finset (Fin m), f.coeff A • ∏ i ∈ A, φ i) *
            (∑ B : Finset (Fin m), g.coeff B • ∏ i ∈ B, φ i) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun A _ => (Finset.mul_sum ..).symm
  map_zero' := by simp
  map_add' f g := by
    simp only [add_coeff, add_smul, Finset.sum_add_distrib]
  commutes' r := by
    change ∑ S : Finset (Fin m), (r • (1 : TruncAlg m)).coeff S • ∏ i ∈ S, φ i = r • 1
    have h0 : (∅ : Finset (Fin m)) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have hrest : ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).erase ∅,
        (r • (1 : TruncAlg m)).coeff S • ∏ i ∈ S, φ i = 0 :=
      Finset.sum_eq_zero fun S hS => by simp [Finset.ne_of_mem_erase hS]
    rw [hrest]; simp

theorem substHom_monom (φ : Fin m → TruncAlg m) (hφ : ∀ i, (φ i).coeff ∅ = 0)
    (S : Finset (Fin m)) :
    substHom φ hφ (monom S) = ∏ i ∈ S, φ i := by
  simp [substHom, monom_coeff]

theorem substHom_gen (φ : Fin m → TruncAlg m) (hφ : ∀ i, (φ i).coeff ∅ = 0) (i : Fin m) :
    substHom φ hφ (gen i) = φ i := by
  rw [gen, substHom_monom, Finset.prod_singleton]

/-- If `substHom φ hφ` is an involution on the generators `gen i`, it is an involutory
`AlgEquiv` of `TruncAlg m`. -/
def substInvolEquiv (φ : Fin m → TruncAlg m) (hφ : ∀ i, (φ i).coeff ∅ = 0)
    (hinvol : ∀ i, substHom φ hφ (φ i) = gen i) :
    TruncAlg m ≃ₐ[F4] TruncAlg m :=
  have hcomp : ∀ f : TruncAlg m, substHom φ hφ (substHom φ hφ f) = f := by
    intro f
    conv_lhs => rw [eq_sum_monom f]
    rw [map_sum, map_sum]
    conv_rhs => rw [eq_sum_monom f]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_smul, map_smul, substHom_monom, map_prod]
    congr 1
    calc ∏ i ∈ S, substHom φ hφ (φ i) = ∏ i ∈ S, gen i :=
          Finset.prod_congr rfl fun i _ => hinvol i
      _ = monom S := prod_gen S
  AlgEquiv.ofAlgHom (substHom φ hφ) (substHom φ hφ)
    (AlgHom.ext hcomp) (AlgHom.ext hcomp)

/-! ### 4. Intertwining `L_op m` on `MLPoly m` with multiplication by `ellElem m` -/

/-- Linear equivalence `MLPoly m ≃ₗ[F4] TruncAlg m` mapping `∏_{i ∈ S} X_i` to `∏_{i ∉ S} u_i`. -/
def mlToTrunc (m : ℕ) : MLPoly m ≃ₗ[F4] TruncAlg m where
  toFun P := ⟨fun S => P Sᶜ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := fun S => f.coeff Sᶜ
  left_inv P := by funext S; simp
  right_inv f := by ext S; simp

/-- The multiplier `∏_{i=0}^{m-1} (1 + t u_i)` corresponding to `tauOp m t`. -/
def tauMult (m : ℕ) (t : F4) : TruncAlg m :=
  ⟨fun S => t ^ S.card⟩

theorem mlToTrunc_tauOp (m : ℕ) (t : F4) (P : MLPoly m) :
    mlToTrunc m (tauOp m t P) = tauMult m t * mlToTrunc m P := by
  ext S
  simp only [mlToTrunc, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    tauOp, mul_coeff, tauMult]
  -- Biject `U ⊇ Sᶜ` with `T ⊆ S` via `T = U ∩ S = S \ Uᶜ` and `U = (S \ T)ᶜ`.
  refine Finset.sum_bij (fun U _ => S \ Uᶜ) ?_ ?_ ?_ ?_
  · intro U _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro U1 hU1 U2 hU2 heq
    have h1 : Sᶜ ⊆ U1 := (Finset.mem_filter.mp hU1).2
    have h2 : Sᶜ ⊆ U2 := (Finset.mem_filter.mp hU2).2
    have h1' : U1ᶜ ⊆ S := by
      intro x hx; by_contra hxS; exact (Finset.mem_compl.mp hx) (h1 (Finset.mem_compl.mpr hxS))
    have h2' : U2ᶜ ⊆ S := by
      intro x hx; by_contra hxS; exact (Finset.mem_compl.mp hx) (h2 (Finset.mem_compl.mpr hxS))
    have hcomp : U1ᶜ = U2ᶜ := by
      have h := congrArg (fun X => S \ X) heq
      rwa [Finset.sdiff_sdiff_eq_self h1', Finset.sdiff_sdiff_eq_self h2'] at h
    exact compl_injective hcomp
  · intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    refine ⟨(S \ T)ᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro x hx
      rw [Finset.mem_compl] at hx ⊢
      intro hmem
      exact hx (Finset.mem_sdiff.mp hmem).1
    · rw [compl_compl, Finset.sdiff_sdiff_eq_self hTS]
  · intro U hU
    have hsub : Sᶜ ⊆ U := (Finset.mem_filter.mp hU).2
    have hUcS : Uᶜ ⊆ S := by
      intro x hx; by_contra hxS; exact (Finset.mem_compl.mp hx) (hsub (Finset.mem_compl.mpr hxS))
    have hcard : U.card - Sᶜ.card = (S \ Uᶜ).card := by
      have hU_eq : U = Sᶜ ∪ (S \ Uᶜ) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
        by_cases hxS : x ∈ S
        · simp [hxS]
        · simp [hxS, hsub (Finset.mem_compl.mpr hxS)]
      have hdisj : Disjoint Sᶜ (S \ Uᶜ) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_compl.mp hx1) (Finset.mem_sdiff.mp hx2).1
      conv_lhs => rw [hU_eq, Finset.card_union_of_disjoint hdisj]
      exact Nat.add_sub_cancel_left _ _
    have hsdiff : (S \ (S \ Uᶜ))ᶜ = U := by
      rw [Finset.sdiff_sdiff_eq_self hUcS, compl_compl]
    rw [hcard, hsdiff, mul_comm]

/-- The element `ℓ = ∑_{j=2}^m (ω^j + ω) e_j(u)` representing `L_op m` in `TruncAlg m`. -/
def ellElem (m : ℕ) : TruncAlg m :=
  ⟨fun S => if 2 ≤ S.card then F4.w ^ S.card + F4.w else 0⟩

theorem mlToTrunc_L_op (m : ℕ) (P : MLPoly m) :
    mlToTrunc m (L_op m P) = ellElem m * mlToTrunc m P := by
  have h1 : mlToTrunc m (L_op m P) =
      ((tauMult m F4.w + 1) + F4.w • (tauMult m F4.z1 + 1)) * mlToTrunc m P := by
    simp only [L_op, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_add, map_smul, mlToTrunc_tauOp, add_mul, smul_mul', one_mul]
  rw [h1]
  congr 1
  ext S
  simp only [add_coeff, smul_coeff, tauMult, one_coeff, ellElem]
  have hone_pow : (F4.z1 : F4) ^ S.card = 1 := one_pow S.card
  rw [hone_pow]
  cases hc : S.card with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hc
    simp [hS]
  | succ k =>
    have hS : S ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by rw [hc]; exact Nat.succ_pos k))
    cases k with
    | zero =>
      simp [hS, pow_one, F4.add_self]
    | succ k' =>
      simp [hS]

/-! ### 5. Step A: Involutory linear automorphism sending `e_2(u)` to `q = ∑ u_{2k} u_{2k+1}` -/

/-- Canonical quadratic form `q = ∑_{k < m/2} u_{2k} u_{2k+1}` in `TruncAlg m`. -/
def qElem (m : ℕ) : TruncAlg m :=
  ∑ k : Fin (m / 2), gen ⟨2 * k.val, by omega⟩ * gen ⟨2 * k.val + 1, by omega⟩

theorem qElem_coeff (m : ℕ) (S : Finset (Fin m)) :
    (qElem m).coeff S =
      if ∃ k : Fin (m / 2), S = {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩}
      then 1 else 0 := by
  rw [qElem, sum_coeff]
  have hterm : ∀ k : Fin (m / 2),
      (gen (⟨2 * k.val, by omega⟩ : Fin m) * gen ⟨2 * k.val + 1, by omega⟩).coeff S =
        if S = {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} then 1 else 0 := by
    intro k
    have hne : (⟨2 * k.val, by omega⟩ : Fin m) ≠ ⟨2 * k.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hdisj : Disjoint ({⟨2 * k.val, by omega⟩} : Finset (Fin m)) {⟨2 * k.val + 1, by omega⟩} := by
      simp [hne]
    rw [gen, gen, monom_mul_monom]
    simp only [hdisj, ↓reduceIte, monom_coeff]
    have hun : ({⟨2 * k.val, by omega⟩} : Finset (Fin m)) ∪ {⟨2 * k.val + 1, by omega⟩} =
        {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} := by ext x; simp
    rw [hun]
  simp_rw [hterm]
  split_ifs with hex
  · rcases hex with ⟨k0, rfl⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
    simp only [↓reduceIte]
    have hrest : ∑ k ∈ Finset.univ.erase k0,
        (if ({⟨2 * k0.val, by omega⟩, ⟨2 * k0.val + 1, by omega⟩} : Finset (Fin m)) =
            {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} then (1 : F4) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : k ≠ k0 := Finset.ne_of_mem_erase hk
      have hS_ne : ({⟨2 * k0.val, by omega⟩, ⟨2 * k0.val + 1, by omega⟩} : Finset (Fin m)) ≠
          {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} := by
        intro heq
        have hm : (⟨2 * k0.val, by omega⟩ : Fin m) ∈
            ({⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} : Finset (Fin m)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm
        apply hne; apply Fin.ext; omega
      simp [hS_ne]
    rw [hrest, add_zero]
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hne : S ≠ {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} := fun h => hex ⟨k, h⟩
    simp [hne]

/-- Explicit involutory linear substitution `u_i ↦ u_i + ∑_{j : j/2 > i/2} u_j`. -/
def linPhi (m : ℕ) (i : Fin m) : TruncAlg m :=
  gen i + ∑ j : Fin m, if i.val / 2 < j.val / 2 then gen j else 0

theorem linPhi_const_zero (m : ℕ) (i : Fin m) : (linPhi m i).coeff ∅ = 0 := by
  rw [linPhi, add_coeff, sum_coeff]
  have h1 : (gen i).coeff ∅ = 0 := by simp [gen, monom_coeff]
  have h2 : ∑ j : Fin m, (if i.val / 2 < j.val / 2 then gen j else 0).coeff ∅ = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs <;> simp [gen, monom_coeff]
  rw [h1, h2, add_zero]

theorem linPhi_invol (m : ℕ) (i : Fin m) :
    substHom (linPhi m) (linPhi_const_zero m) (linPhi m i) = gen i := by
  set Φ := substHom (linPhi m) (linPhi_const_zero m)
  have hstep : Φ (linPhi m i) =
      gen i + ∑ j : Fin m, if i.val / 2 < j.val / 2 then
        (∑ l : Fin m, if j.val / 2 < l.val / 2 then gen l else 0) else 0 := by
    have hΦg : ∀ j : Fin m, Φ (gen j) = linPhi m j := substHom_gen _ _
    simp only [linPhi, map_add, map_sum, hΦg]
    have hite : ∀ j : Fin m,
        Φ (if i.val / 2 < j.val / 2 then gen j else 0) =
          if i.val / 2 < j.val / 2 then linPhi m j else 0 := by
      intro j; split_ifs
      · exact hΦg j
      · exact map_zero Φ
    simp_rw [hite, linPhi]
    have hsplit : (∑ j : Fin m,
        if i.val / 2 < j.val / 2 then
          gen j + ∑ l : Fin m, if j.val / 2 < l.val / 2 then gen l else 0
        else 0) =
        (∑ j : Fin m, if i.val / 2 < j.val / 2 then gen j else 0) +
        (∑ j : Fin m, if i.val / 2 < j.val / 2 then
          ∑ l : Fin m, if j.val / 2 < l.val / 2 then gen l else 0 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hsplit]
    set S1 := ∑ j : Fin m, if i.val / 2 < j.val / 2 then gen j else 0
    set S2 := ∑ j : Fin m, if i.val / 2 < j.val / 2 then
      ∑ l : Fin m, if j.val / 2 < l.val / 2 then gen l else 0 else 0
    calc gen i + S1 + (S1 + S2) = gen i + (S1 + S1) + S2 := by abel
      _ = gen i + S2 := by rw [add_self, add_zero]
  rw [hstep]
  suffices hzero : (∑ j : Fin m, if i.val / 2 < j.val / 2 then
      ∑ l : Fin m, if j.val / 2 < l.val / 2 then gen l else 0 else 0) = 0 by
    rw [hzero, add_zero]
  ext S
  rw [sum_coeff, zero_coeff]
  have hinner : ∀ j : Fin m,
      (if i.val / 2 < j.val / 2 then
        ∑ l : Fin m, if j.val / 2 < l.val / 2 then gen l else 0 else 0).coeff S =
      ∑ l : Fin m, if i.val / 2 < j.val / 2 ∧ j.val / 2 < l.val / 2 then (gen l).coeff S else 0 := by
    intro j
    split_ifs with h1
    · rw [sum_coeff]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h2 : j.val / 2 < l.val / 2 <;> simp [h1, h2]
    · simp [h1]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.sum_filter]
  set J : Finset (Fin m) := Finset.univ.filter (fun j => i.val / 2 < j.val / 2 ∧ j.val / 2 < l.val / 2)
  have hl_lt : l.val < m := l.isLt
  let σ : Fin m → Fin m := fun j =>
    if h : j.val / 2 < l.val / 2 then
      if j.val % 2 = 0 then ⟨j.val + 1, by omega⟩ else ⟨j.val - 1, by omega⟩
    else j
  have hσ_val : ∀ x : Fin m, x.val / 2 < l.val / 2 →
      (σ x).val = if x.val % 2 = 0 then x.val + 1 else x.val - 1 := by
    intro x hx
    simp only [σ, hx, ↓reduceDIte]
    split_ifs <;> rfl
  refine sum_eq_zero_of_fpf_invol J σ (fun _ => (gen l).coeff S) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hσ_val j h2]
    split_ifs <;> omega
  · intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨_, h2⟩
    have hv1 := hσ_val j h2
    have h2' : (σ j).val / 2 < l.val / 2 := by rw [hv1]; split_ifs <;> omega
    apply Fin.ext
    rw [hσ_val (σ j) h2', hv1]
    split_ifs <;> omega
  · intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨_, h2⟩
    intro h
    have hv := congrArg Fin.val h
    rw [hσ_val j h2] at hv
    split_ifs at hv <;> omega

/-- The involutory linear `AlgEquiv` `linEquiv m : TruncAlg m ≃ₐ[F4] TruncAlg m`. -/
def linEquiv (m : ℕ) : TruncAlg m ≃ₐ[F4] TruncAlg m :=
  substInvolEquiv (linPhi m) (linPhi_const_zero m) (linPhi_invol m)

/-- Degree-2 part of `ellElem m` is `e_2(u)`, and `linEquiv m (qElem m) = e_2(u)`. -/
def elemSym2 (m : ℕ) : TruncAlg m :=
  ⟨fun S => if S.card = 2 then 1 else 0⟩

theorem linEquiv_qElem (m : ℕ) : linEquiv m (qElem m) = elemSym2 m := by
  have hΦ : ∀ f, linEquiv m f = substHom (linPhi m) (linPhi_const_zero m) f := fun _ => rfl
  rw [hΦ, qElem, map_sum]
  have hterm : ∀ k : Fin (m / 2),
      substHom (linPhi m) (linPhi_const_zero m)
        (gen ⟨2 * k.val, by omega⟩ * gen ⟨2 * k.val + 1, by omega⟩) =
      gen ⟨2 * k.val, by omega⟩ * gen ⟨2 * k.val + 1, by omega⟩ +
      (gen ⟨2 * k.val, by omega⟩ + gen ⟨2 * k.val + 1, by omega⟩) *
        (∑ j : Fin m, if k.val < j.val / 2 then gen j else 0) := by
    intro k
    rw [map_mul, substHom_gen, substHom_gen, linPhi, linPhi]
    have hk0 : (2 * k.val) / 2 = k.val := by omega
    have hk1 : (2 * k.val + 1) / 2 = k.val := by omega
    simp only [hk0, hk1]
    set T := ∑ j : Fin m, if k.val < j.val / 2 then gen j else 0
    have hT0 : T.coeff ∅ = 0 := by
      rw [sum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs <;> simp [gen, monom_coeff]
    have hT2 : T * T = 0 := mul_self_eq_zero hT0
    calc (gen ⟨2 * k.val, by omega⟩ + T) * (gen ⟨2 * k.val + 1, by omega⟩ + T)
        = gen ⟨2 * k.val, by omega⟩ * gen ⟨2 * k.val + 1, by omega⟩ +
          (gen ⟨2 * k.val, by omega⟩ + gen ⟨2 * k.val + 1, by omega⟩) * T + T * T := by ring
      _ = _ := by rw [hT2, add_zero]
  simp_rw [hterm]
  ext S
  rw [sum_coeff, elemSym2]
  -- Evaluate the coefficient at any `S : Finset (Fin m)`.
  have hterm_coeff : ∀ k : Fin (m / 2),
      (gen ⟨2 * k.val, by omega⟩ * gen ⟨2 * k.val + 1, by omega⟩ +
        (gen ⟨2 * k.val, by omega⟩ + gen ⟨2 * k.val + 1, by omega⟩) *
          (∑ j : Fin m, if k.val < j.val / 2 then gen j else 0)).coeff S =
      if ∃ a b : Fin m, a.val < b.val ∧ a.val / 2 = k.val ∧ S = {a, b} then 1 else 0 := by
    intro k
    let a0 : Fin m := ⟨2 * k.val, by omega⟩
    let a1 : Fin m := ⟨2 * k.val + 1, by omega⟩
    have h01 : a0 ≠ a1 := by intro h; have := congrArg Fin.val h; simp [a0, a1] at this
    have hfirst : (gen a0 * gen a1).coeff S = if S = {a0, a1} then 1 else 0 := by
      have hd01 : Disjoint ({a0} : Finset (Fin m)) {a1} := by simp [h01]
      rw [gen, gen, monom_mul_monom]
      simp only [hd01, ↓reduceIte, monom_coeff]
      have : ({a0} : Finset (Fin m)) ∪ {a1} = {a0, a1} := by ext x; simp
      rw [this]
    have hsec : ((gen a0 + gen a1) * (∑ j : Fin m, if k.val < j.val / 2 then gen j else 0)).coeff S =
        if ∃ a j : Fin m, a.val / 2 = k.val ∧ k.val < j.val / 2 ∧ S = {a, j} then 1 else 0 := by
      rw [Finset.mul_sum, sum_coeff]
      have htermj : ∀ j : Fin m,
          ((gen a0 + gen a1) * (if k.val < j.val / 2 then gen j else 0)).coeff S =
          if k.val < j.val / 2 ∧ (S = {a0, j} ∨ S = {a1, j}) then 1 else 0 := by
        intro j
        by_cases hj : k.val < j.val / 2
        · simp only [hj, ↓reduceIte, true_and, add_mul, add_coeff]
          have h0j : a0 ≠ j := by intro h; have := congrArg Fin.val h; simp [a0] at this; omega
          have h1j : a1 ≠ j := by intro h; have := congrArg Fin.val h; simp [a1] at this; omega
          have hA : (gen a0 * gen j).coeff S = if S = {a0, j} then 1 else 0 := by
            have hd : Disjoint ({a0} : Finset (Fin m)) {j} := by simp [h0j]
            rw [gen, gen, monom_mul_monom]; simp only [hd, ↓reduceIte, monom_coeff]
            have : ({a0} : Finset (Fin m)) ∪ {j} = {a0, j} := by ext x; simp
            rw [this]
          have hB : (gen a1 * gen j).coeff S = if S = {a1, j} then 1 else 0 := by
            have hd : Disjoint ({a1} : Finset (Fin m)) {j} := by simp [h1j]
            rw [gen, gen, monom_mul_monom]; simp only [hd, ↓reduceIte, monom_coeff]
            have : ({a1} : Finset (Fin m)) ∪ {j} = {a1, j} := by ext x; simp
            rw [this]
          rw [hA, hB]
          have hne_pair : ({a0, j} : Finset (Fin m)) ≠ {a1, j} := by
            intro heq
            have hm : a0 ∈ ({a1, j} : Finset (Fin m)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact h01 h
            · exact h0j h
          by_cases hs0 : S = {a0, j}
          · simp only [hs0, hne_pair, ↓reduceIte, true_or, add_zero]
          · by_cases hs1 : S = {a1, j}
            · simp only [hs1, hne_pair.symm, ↓reduceIte, or_true, zero_add]
            · simp only [hs0, hs1, ↓reduceIte, or_self, add_zero]
        · simp [hj]
      simp_rw [htermj]
      split_ifs with hex
      · rcases hex with ⟨a, j0, ha_blk, hj0, hS⟩
        have ha_cases : a = a0 ∨ a = a1 := by
          have : a.val = 2 * k.val ∨ a.val = 2 * k.val + 1 := by omega
          rcases this with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have hself_cond : k.val < j0.val / 2 ∧ (S = {a0, j0} ∨ S = {a1, j0}) :=
          ⟨hj0, by rcases ha_cases with rfl | rfl; exact Or.inl hS; exact Or.inr hS⟩
        have hself : (if k.val < j0.val / 2 ∧ (S = {a0, j0} ∨ S = {a1, j0}) then (1 : F4) else 0) = 1 := by
          simp only [hself_cond, and_self, ↓reduceIte]
        have hrest : ∑ j ∈ Finset.univ.erase j0,
            (if k.val < j.val / 2 ∧ (S = {a0, j} ∨ S = {a1, j}) then (1 : F4) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : j ≠ j0 := Finset.ne_of_mem_erase hj
          have hno : ¬ (k.val < j.val / 2 ∧ (S = {a0, j} ∨ S = {a1, j})) := by
            rintro ⟨hj_gt, hS' | hS'⟩
            · have hm : j ∈ ({a, j0} : Finset (Fin m)) := by rw [← hS, hS']; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl
              · omega
              · exact hne rfl
            · have hm : j ∈ ({a, j0} : Finset (Fin m)) := by rw [← hS, hS']; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl
              · omega
              · exact hne rfl
          simp only [hno, ↓reduceIte]
        rw [hself, hrest, add_zero]
      · refine Finset.sum_eq_zero fun j _ => ?_
        have hno : ¬ (k.val < j.val / 2 ∧ (S = {a0, j} ∨ S = {a1, j})) := by
          rintro ⟨hj_gt, hS0 | hS1⟩
          · exact hex ⟨a0, j, by simp [a0], hj_gt, hS0⟩
          · exact hex ⟨a1, j, by simp [a1]; omega, hj_gt, hS1⟩
        simp only [hno, ↓reduceIte]
    rw [add_coeff, hfirst, hsec]
    by_cases h1 : S = {a0, a1}
    · subst h1
      have h2 : ¬ ∃ a j : Fin m, a.val / 2 = k.val ∧ k.val < j.val / 2 ∧
          ({a0, a1} : Finset (Fin m)) = {a, j} := by
        rintro ⟨a, j, _, hj, hSj⟩
        have hm : j ∈ ({a0, a1} : Finset (Fin m)) := by rw [hSj]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm
        simp only [a0, a1] at hm
        omega
      have h3 : ∃ a b : Fin m, a.val < b.val ∧ a.val / 2 = k.val ∧
          ({a0, a1} : Finset (Fin m)) = {a, b} :=
        ⟨a0, a1, by simp [a0, a1], by simp [a0], rfl⟩
      simp only [h2, h3, ↓reduceIte, add_zero]
    · by_cases h2 : ∃ a j : Fin m, a.val / 2 = k.val ∧ k.val < j.val / 2 ∧ S = {a, j}
      · have h3 : ∃ a b : Fin m, a.val < b.val ∧ a.val / 2 = k.val ∧ S = {a, b} := by
          rcases h2 with ⟨a, j, ha, hj, hSj⟩
          exact ⟨a, j, by omega, ha, hSj⟩
        simp only [h1, h2, h3, ↓reduceIte, zero_add]
      · have h3 : ¬ ∃ a b : Fin m, a.val < b.val ∧ a.val / 2 = k.val ∧ S = {a, b} := by
          rintro ⟨a, b, hab, ha, hSab⟩
          by_cases hsame : b.val / 2 = k.val
          · have ha0 : a = a0 := Fin.ext (by simp [a0]; omega)
            have hb1 : b = a1 := Fin.ext (by simp [a1]; omega)
            exact h1 (by rw [hSab, ha0, hb1])
          · exact h2 ⟨a, b, ha, by omega, hSab⟩
        simp only [h1, h2, h3, ↓reduceIte, add_zero]
  simp_rw [hterm_coeff]
  by_cases hc2 : S.card = 2
  · simp only [hc2, ↓reduceIte]
    rcases Finset.card_eq_two.mp hc2 with ⟨x, y, hxy, rfl⟩
    have hex_ab : ∃ a b : Fin m, a.val < b.val ∧ ({x, y} : Finset (Fin m)) = {a, b} := by
      rcases lt_or_gt_of_ne (fun h => hxy (Fin.ext h)) with hlt | hgt
      · exact ⟨x, y, hlt, rfl⟩
      · exact ⟨y, x, hgt, Finset.pair_comm x y⟩
    rcases hex_ab with ⟨a, b, hab, hpair⟩
    have ha_lt : a.val / 2 < m / 2 := by have hb := b.isLt; omega
    let k0 : Fin (m / 2) := ⟨a.val / 2, ha_lt⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
    have hself_c : ∃ a' b' : Fin m, a'.val < b'.val ∧ a'.val / 2 = k0.val ∧
        ({x, y} : Finset (Fin m)) = {a', b'} := ⟨a, b, hab, rfl, hpair⟩
    have hself : (if ∃ a' b' : Fin m, a'.val < b'.val ∧ a'.val / 2 = k0.val ∧
        ({x, y} : Finset (Fin m)) = {a', b'} then (1 : F4) else 0) = 1 := by
      simp only [hself_c, ↓reduceIte]
    have hrest : ∑ k ∈ Finset.univ.erase k0,
        (if ∃ a' b' : Fin m, a'.val < b'.val ∧ a'.val / 2 = k.val ∧
          ({x, y} : Finset (Fin m)) = {a', b'} then (1 : F4) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : k ≠ k0 := Finset.ne_of_mem_erase hk
      have hno : ¬ ∃ a' b' : Fin m, a'.val < b'.val ∧ a'.val / 2 = k.val ∧
          ({x, y} : Finset (Fin m)) = {a', b'} := by
        rintro ⟨a', b', ha'b', ha'k, hpair'⟩
        have hmin : a' = a := by
          have ha'm : a' ∈ ({a, b} : Finset (Fin m)) := by rw [← hpair, hpair']; simp
          have ham : a ∈ ({a', b'} : Finset (Fin m)) := by rw [← hpair', hpair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha'm ham
          rcases ha'm with rfl | rfl
          · rfl
          · rcases ham with rfl | rfl
            · rfl
            · omega
        apply hne; apply Fin.ext; rw [← ha'k, hmin]
      simp only [hno, ↓reduceIte]
    rw [hself, hrest, add_zero]
  · simp only [hc2, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hno : ¬ ∃ a b : Fin m, a.val < b.val ∧ a.val / 2 = k.val ∧ S = {a, b} := by
      rintro ⟨a, b, hab, _, rfl⟩
      have hne : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
      exact hc2 (Finset.card_pair hne)
    simp only [hno, ↓reduceIte]

/-- `linEquiv m` preserves homogeneity of every monomial degree: `(linEquiv m (monom S)).coeff T = 0`
whenever `T.card ≠ S.card`. -/
theorem linEquiv_monom_homog (m : ℕ) (S T : Finset (Fin m)) (hne : T.card ≠ S.card) :
    (linEquiv m (monom S)).coeff T = 0 := by
  have hΦ : linEquiv m (monom S) = ∏ i ∈ S, linPhi m i :=
    substHom_monom (linPhi m) (linPhi_const_zero m) S
  rw [hΦ]
  clear hΦ
  -- Prove by induction on `S`: product of `|S|` linear forms has support strictly in degree `|S|`.
  induction S using Finset.cons_induction generalizing T with
  | empty =>
    simp only [Finset.prod_empty, one_coeff]
    have hT : T ≠ ∅ := by intro h; rw [h] at hne; simp at hne
    simp [hT]
  | cons a s ha ih =>
    rw [Finset.prod_cons, mul_coeff]
    refine Finset.sum_eq_zero fun A hA => ?_
    by_cases hA1 : A.card = 1
    · have hsub : A ⊆ T := Finset.mem_powerset.mp hA
      have hle : A.card ≤ T.card := Finset.card_le_card hsub
      have hdiff_ne : (T \ A).card ≠ s.card := by
        rw [Finset.card_sdiff_of_subset hsub, hA1]
        simp only [Finset.card_cons] at hne
        omega
      rw [ih (T \ A) hdiff_ne, mul_zero]
    · have hlin0 : (linPhi m a).coeff A = 0 := by
        rw [linPhi, add_coeff, sum_coeff]
        have hgen0 : ∀ j : Fin m, (gen j).coeff A = 0 := fun j => by
          simp only [gen, monom_coeff]
          have hne_j : A ≠ {j} := fun h => hA1 (by rw [h]; simp)
          simp [hne_j]
        rw [hgen0 a, zero_add]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs
        · exact hgen0 j
        · rfl
      rw [hlin0, zero_mul]

/-- After applying `linEquiv m` to `ellElem m`, the result equals `qElem m + r` where `r` has
only terms of degree `≥ 3`. -/
theorem linEquiv_ellElem_decomp (m : ℕ) :
    ∀ S : Finset (Fin m), S.card < 3 →
      (linEquiv m (ellElem m) + qElem m).coeff S = 0 := by
  -- Split `ellElem m = elemSym2 m + high`, where `high` has only terms of degree `≥ 3`.
  let high : TruncAlg m := ⟨fun T => if 3 ≤ T.card then F4.w ^ T.card + F4.w else 0⟩
  have hsplit : ellElem m = elemSym2 m + high := by
    ext T
    simp only [ellElem, elemSym2, high, add_coeff]
    by_cases hc2 : T.card = 2
    · simp only [hc2, Nat.le_refl, ↓reduceIte, show ¬ (3 ≤ 2) by omega, add_zero]
      decide
    · by_cases hge3 : 3 ≤ T.card
      · have hge2 : 2 ≤ T.card := by omega
        simp [hc2, hge2, hge3]
      · have hnot2 : ¬ (2 ≤ T.card) := by omega
        simp [hc2, hnot2, hge3]
  have hlin_q : linEquiv m (elemSym2 m) = qElem m := by
    rw [← linEquiv_qElem m]
    exact (linEquiv m).symm_apply_apply (qElem m)
  rw [hsplit, map_add, hlin_q]
  have hcancel : qElem m + linEquiv m high + qElem m = linEquiv m high := by
    calc qElem m + linEquiv m high + qElem m = (qElem m + qElem m) + linEquiv m high := by abel
      _ = linEquiv m high := by rw [add_self, zero_add]
  rw [hcancel]
  intro S hS3
  conv_lhs => rw [eq_sum_monom high]
  rw [map_sum, sum_coeff]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT3 : 3 ≤ T.card
  · rw [map_smul, smul_coeff, linEquiv_monom_homog m T S (by omega), mul_zero]
  · simp [high, hT3]

/-! ### 6. Step B: Degree-by-degree elimination of all terms of degree `k ≥ 3` -/

/-- Eliminate a single monomial `λ • monom S` of degree `k ≥ 3` from `qElem m + r` via an
explicit involutory `AlgEquiv` that preserves all coefficients of degree `< k` and all other
coefficients of degree `k`. -/
theorem eliminate_single_monom {m k : ℕ} (hk : 3 ≤ k) (r : TruncAlg m)
    (hr_low : ∀ T : Finset (Fin m), T.card < k → r.coeff T = 0)
    {S : Finset (Fin m)} (hSk : S.card = k) :
    ∃ Ψ : TruncAlg m ≃ₐ[F4] TruncAlg m,
      (∀ T : Finset (Fin m), T.card < k → (Ψ (qElem m + r) + qElem m).coeff T = 0) ∧
      (∀ T : Finset (Fin m), T.card = k →
        (Ψ (qElem m + r) + qElem m).coeff T = if T = S then 0 else r.coeff T) := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let i : Fin m := S.min' hS_ne
  have hiS : i ∈ S := Finset.min'_mem S hS_ne
  -- Since `|S| = k ≥ 3`, `i.val + 2 < m`, so `i` belongs to a complete pair `{2b, 2b+1}` with `b < m / 2`!
  have hi_bound : i.val + 2 < m := by
    have hcard_ge : S.card ≤ m - i.val := by
      have hsub : S ⊆ Finset.univ.filter (fun x : Fin m => i.val ≤ x.val) := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.min'_le S x hx⟩
      have hle := Finset.card_le_card hsub
      have hfilt_card : (Finset.univ.filter (fun x : Fin m => i.val ≤ x.val)).card = m - i.val := by
        have hcomp : Finset.univ.filter (fun x : Fin m => x.val < i.val) =
            (Finset.range i.val).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          constructor
          · intro hlt; exact ⟨x.val, hlt, Fin.ext rfl⟩
          · rintro ⟨n, hn, rfl⟩; exact hn
        have hlt_card : (Finset.univ.filter (fun x : Fin m => x.val < i.val)).card = i.val := by
          rw [hcomp, Finset.card_image_of_injective]
          · simp
          · intro x y h; apply Subtype.ext; exact congrArg Fin.val h
        have htot : (Finset.univ.filter (fun x : Fin m => x.val < i.val)).card +
            (Finset.univ.filter (fun x : Fin m => i.val ≤ x.val)).card = m := by
          have hdisj : Disjoint (Finset.univ.filter (fun x : Fin m => x.val < i.val))
              (Finset.univ.filter (fun x : Fin m => i.val ≤ x.val)) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            exact not_lt_of_ge (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hun : Finset.univ.filter (fun x : Fin m => x.val < i.val) ∪
              Finset.univ.filter (fun x : Fin m => i.val ≤ x.val) = Finset.univ := by
            ext x; simp [lt_or_ge]
          rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
        rw [hlt_card] at htot
        omega
      omega
    omega
  let b : Fin (m / 2) := ⟨i.val / 2, by omega⟩
  let p : Fin m := if i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  have hb_val : b.val = i.val / 2 := rfl
  have hp_val : p.val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by
    simp only [p]; split_ifs <;> rfl
  have hip_ne : i ≠ p := by
    intro h
    have hv := congrArg Fin.val h
    rw [hp_val] at hv
    split_ifs at hv <;> omega
  have hpair_b : ({⟨2 * b.val, by omega⟩, ⟨2 * b.val + 1, by omega⟩} : Finset (Fin m)) = {i, p} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    rw [hb_val, hp_val]
    split_ifs <;> omega
  let lam : F4 := r.coeff S
  let M : TruncAlg m := monom (S.erase i)
  have hM_deg : (S.erase i).card = k - 1 := by
    have := Finset.card_erase_add_one hiS; omega
  have hM0 : M.coeff ∅ = 0 := by
    simp only [M, monom_coeff]
    have hne : (∅ : Finset (Fin m)) ≠ S.erase i := fun h => by
      have := congrArg Finset.card h; simp [hM_deg] at this; omega
    simp [hne]
  -- Define the single-variable shift `ψ_j = gen j + (if j = p then lam • M else 0)`.
  let ψ : Fin m → TruncAlg m := fun j => if j = p then gen p + lam • M else gen j
  have hψ0 : ∀ j, (ψ j).coeff ∅ = 0 := by
    intro j
    simp only [ψ]
    split_ifs
    · rw [add_coeff, smul_coeff, hM0, mul_zero, add_zero]; simp [gen, monom_coeff]
    · simp [gen, monom_coeff]
  -- Key property: `substHom ψ hψ0 M = M` (even if `p ∈ S.erase i`!).
  have hψ_M : substHom ψ hψ0 M = M := by
    rw [substHom_monom]
    by_cases hpM : p ∈ S.erase i
    · set M' : TruncAlg m := monom ((S.erase i).erase p)
      have hM'_card : ((S.erase i).erase p).card = k - 2 := by
        have := Finset.card_erase_add_one hpM; omega
      have hM'0 : M'.coeff ∅ = 0 := by
        simp only [M', monom_coeff]
        have hne : (∅ : Finset (Fin m)) ≠ (S.erase i).erase p := fun h => by
          have := congrArg Finset.card h; simp [hM'_card] at this; omega
        simp [hne]
      have hM_eq : M = gen p * M' := by
        have hdp : Disjoint ({p} : Finset (Fin m)) ((S.erase i).erase p) := by simp
        rw [gen, monom_mul_monom]; simp only [hdp, ↓reduceIte]
        have : ({p} : Finset (Fin m)) ∪ (S.erase i).erase p = S.erase i := by
          ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          by_cases hx : x = p
          · subst hx
            have hpM' := Finset.mem_erase.mp hpM
            simp [hpM'.1, hpM'.2]
          · simp [hx]
        rw [this]
      rw [← Finset.mul_prod_erase (S.erase i) ψ hpM]
      have hrest : ∏ j ∈ (S.erase i).erase p, ψ j = M' := by
        calc ∏ j ∈ (S.erase i).erase p, ψ j
            = ∏ j ∈ (S.erase i).erase p, gen j :=
              Finset.prod_congr rfl fun j hj => by simp [ψ, Finset.ne_of_mem_erase hj]
          _ = M' := prod_gen _
      rw [hrest]
      simp only [ψ, ↓reduceIte]
      calc (gen p + lam • M) * M'
          = gen p * M' + lam • (gen p * (M' * M')) := by
            rw [hM_eq, add_mul, smul_mul', mul_assoc]
        _ = M := by rw [mul_self_eq_zero hM'0, mul_zero, smul_zero, add_zero, ← hM_eq]
    · calc ∏ j ∈ S.erase i, ψ j
          = ∏ j ∈ S.erase i, gen j :=
            Finset.prod_congr rfl fun j hj => by
              have hne : j ≠ p := fun h => hpM (h ▸ hj)
              simp [ψ, hne]
        _ = M := prod_gen _
  have hψ_invol : ∀ j, substHom ψ hψ0 (ψ j) = gen j := by
    intro j
    simp only [ψ]
    split_ifs with hjp
    · subst hjp
      rw [map_add, map_smul, substHom_gen, hψ_M]
      simp only [↓reduceIte]
      calc gen p + lam • M + lam • M = gen p + (lam • M + lam • M) := by abel
        _ = gen p := by rw [add_self, add_zero]
    · rw [substHom_gen]; simp [hjp]
  let Ψ : TruncAlg m ≃ₐ[F4] TruncAlg m := substInvolEquiv ψ hψ0 hψ_invol
  have hΨ_q : Ψ (qElem m) = qElem m + lam • monom S := by
    have hΦ : ∀ f, Ψ f = substHom ψ hψ0 f := fun _ => rfl
    rw [hΦ, qElem, map_sum]
    have hterm : ∀ c : Fin (m / 2),
        substHom ψ hψ0 (gen ⟨2 * c.val, by omega⟩ * gen ⟨2 * c.val + 1, by omega⟩) =
        gen ⟨2 * c.val, by omega⟩ * gen ⟨2 * c.val + 1, by omega⟩ +
          if c = b then lam • monom S else 0 := by
      intro c
      rw [map_mul, substHom_gen, substHom_gen]
      by_cases hcb : c = b
      · subst hcb
        have hmem_i : i ∈ ({⟨2 * b.val, by omega⟩, ⟨2 * b.val + 1, by omega⟩} : Finset (Fin m)) := by
          rw [hpair_b]; simp
        have hmem_p : p ∈ ({⟨2 * b.val, by omega⟩, ⟨2 * b.val + 1, by omega⟩} : Finset (Fin m)) := by
          rw [hpair_b]; simp
        have hgen_M : gen i * M = monom S := by
          have hdi : Disjoint ({i} : Finset (Fin m)) (S.erase i) := by simp
          rw [gen, monom_mul_monom]; simp only [hdi, ↓reduceIte]
          have : ({i} : Finset (Fin m)) ∪ S.erase i = S := by
            ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
            by_cases hx : x = i
            · subst hx; simp [hiS]
            · simp [hx]
          rw [this]
        have hpair_prod :
            (ψ ⟨2 * b.val, by omega⟩) * (ψ ⟨2 * b.val + 1, by omega⟩) = ψ i * ψ p := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_i hmem_p
          rcases hmem_i with hi1 | hi2 <;> rcases hmem_p with hp1 | hp2
          · exact (hip_ne (hi1.trans hp1.symm)).elim
          · rw [hi1, hp2]
          · rw [hi2, hp1, mul_comm]
          · exact (hip_ne (hi2.trans hp2.symm)).elim
        have hpair_gen :
            gen ⟨2 * b.val, by omega⟩ * gen ⟨2 * b.val + 1, by omega⟩ = gen i * gen p := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_i hmem_p
          rcases hmem_i with hi1 | hi2 <;> rcases hmem_p with hp1 | hp2
          · exact (hip_ne (hi1.trans hp1.symm)).elim
          · rw [hi1, hp2]
          · rw [hi2, hp1, mul_comm]
          · exact (hip_ne (hi2.trans hp2.symm)).elim
        rw [hpair_prod, hpair_gen]
        simp only [ψ, hip_ne, ↓reduceIte, mul_add, mul_smul', hgen_M]
      · have h0ne : (⟨2 * c.val, by omega⟩ : Fin m) ≠ p := by
          intro h
          have : c.val = b.val := by
            have hv : 2 * c.val = p.val := congrArg Fin.val h
            rw [hp_val] at hv
            rw [hb_val]
            split_ifs at hv <;> omega
          exact hcb (Fin.ext this)
        have h1ne : (⟨2 * c.val + 1, by omega⟩ : Fin m) ≠ p := by
          intro h
          have : c.val = b.val := by
            have hv : 2 * c.val + 1 = p.val := congrArg Fin.val h
            rw [hp_val] at hv
            rw [hb_val]
            split_ifs at hv <;> omega
          exact hcb (Fin.ext this)
        simp [ψ, hcb, h0ne, h1ne]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  have hΨ_high : ∀ U T : Finset (Fin m), k ≤ U.card → T.card ≤ k →
      (Ψ (monom U)).coeff T = (monom U).coeff T := by
    intro U T hUk hTk
    have hΦ : Ψ (monom U) = ∏ j ∈ U, ψ j := substHom_monom ψ hψ0 U
    rw [hΦ]
    by_cases hpU : p ∈ U
    · rw [← Finset.mul_prod_erase U ψ hpU]
      have hrest : ∏ j ∈ U.erase p, ψ j = monom (U.erase p) := by
        calc ∏ j ∈ U.erase p, ψ j = ∏ j ∈ U.erase p, gen j :=
              Finset.prod_congr rfl fun j hj => by simp [ψ, Finset.ne_of_mem_erase hj]
          _ = monom (U.erase p) := prod_gen _
      rw [hrest]
      simp only [ψ, ↓reduceIte, add_mul, smul_mul', add_coeff, smul_coeff]
      have h1 : gen p * monom (U.erase p) = monom U := by
        have hdp : Disjoint ({p} : Finset (Fin m)) (U.erase p) := by simp
        rw [gen, monom_mul_monom]; simp only [hdp, ↓reduceIte]
        have : ({p} : Finset (Fin m)) ∪ U.erase p = U := by
          ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          by_cases hx : x = p
          · subst hx; simp [hpU]
          · simp [hx]
        rw [this]
      have h2 : (M * monom (U.erase p)).coeff T = 0 := by
        rw [monom_mul_monom]
        split_ifs with hdisj
        · simp only [monom_coeff]
          have hcard_u : ((S.erase i) ∪ (U.erase p)).card = (S.erase i).card + (U.erase p).card :=
            Finset.card_union_of_disjoint hdisj
          have hUp : (U.erase p).card + 1 = U.card := Finset.card_erase_add_one hpU
          have hne : T ≠ (S.erase i) ∪ (U.erase p) := fun h => by
            have := congrArg Finset.card h; omega
          simp [hne]
        · rfl
      rw [h1, h2, mul_zero, add_zero]
    · have heq : ∏ j ∈ U, ψ j = monom U := by
        calc ∏ j ∈ U, ψ j = ∏ j ∈ U, gen j :=
              Finset.prod_congr rfl fun j hj => by
                have hne : j ≠ p := fun h => hpU (h ▸ hj)
                simp [ψ, hne]
          _ = monom U := prod_gen U
      rw [heq]
  have hΨ_r : ∀ T : Finset (Fin m), T.card ≤ k → (Ψ r).coeff T = r.coeff T := by
    intro T hTk
    conv_lhs => rw [eq_sum_monom r]
    rw [map_sum, sum_coeff]
    conv_rhs => rw [eq_sum_monom r]
    rw [sum_coeff]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [map_smul, smul_coeff, smul_coeff]
    by_cases hUk : k ≤ U.card
    · rw [hΨ_high U T hUk hTk]
    · rw [hr_low U (by omega), zero_mul, zero_mul]
  refine ⟨Ψ, ?_, ?_⟩
  · intro T hTk
    rw [map_add, hΨ_q]
    have hsimp : qElem m + lam • monom S + Ψ r + qElem m = lam • monom S + Ψ r := by
      calc qElem m + lam • monom S + Ψ r + qElem m
          = (qElem m + qElem m) + (lam • monom S + Ψ r) := by abel
        _ = lam • monom S + Ψ r := by rw [add_self, zero_add]
    rw [hsimp, add_coeff, smul_coeff, monom_coeff, hΨ_r T (le_of_lt hTk), hr_low T hTk, add_zero]
    have hne : T ≠ S := fun h => by rw [h, hSk] at hTk; exact lt_irrefl _ hTk
    simp [hne]
  · intro T hTk
    rw [map_add, hΨ_q]
    have hsimp : qElem m + lam • monom S + Ψ r + qElem m = lam • monom S + Ψ r := by
      calc qElem m + lam • monom S + Ψ r + qElem m
          = (qElem m + qElem m) + (lam • monom S + Ψ r) := by abel
        _ = lam • monom S + Ψ r := by rw [add_self, zero_add]
    rw [hsimp, add_coeff, smul_coeff, monom_coeff, hΨ_r T (le_of_eq hTk)]
    by_cases hTS : T = S
    · subst hTS; simp [lam, F4.add_self]
    · simp [hTS]

/-- Eliminate all terms of degree `k` (`3 ≤ k`) from `qElem m + r`. -/
theorem eliminate_degree_k {m k : ℕ} (hk : 3 ≤ k) (r : TruncAlg m)
    (hr_low : ∀ T : Finset (Fin m), T.card < k → r.coeff T = 0) :
    ∃ Φ : TruncAlg m ≃ₐ[F4] TruncAlg m,
      ∀ T : Finset (Fin m), T.card < k + 1 → (Φ (qElem m + r) + qElem m).coeff T = 0 := by
  let suppK (x : TruncAlg m) : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun T => T.card = k ∧ x.coeff T ≠ 0)
  suffices hgen : ∀ n : ℕ, ∀ x : TruncAlg m,
      (∀ T : Finset (Fin m), T.card < k → x.coeff T = 0) →
      (suppK x).card = n →
      ∃ Φ : TruncAlg m ≃ₐ[F4] TruncAlg m,
        ∀ T : Finset (Fin m), T.card < k + 1 → (Φ (qElem m + x) + qElem m).coeff T = 0 by
    exact hgen (suppK r).card r hr_low rfl
  intro n
  induction n with
  | zero =>
    intro x hx_low hcard0
    refine ⟨AlgEquiv.refl, ?_⟩
    intro T hT
    have hsimp : (AlgEquiv.refl : TruncAlg m ≃ₐ[F4] TruncAlg m) (qElem m + x) + qElem m = x := by
      change qElem m + x + qElem m = x
      calc qElem m + x + qElem m = (qElem m + qElem m) + x := by abel
        _ = x := by rw [add_self, zero_add]
    rw [hsimp]
    by_cases hTk : T.card < k
    · exact hx_low T hTk
    · have hTeq : T.card = k := by omega
      by_contra hne
      have hm : T ∈ suppK x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTeq, hne⟩
      have hpos : 0 < (suppK x).card := Finset.card_pos.mpr ⟨T, hm⟩
      omega
  | succ n ih =>
    intro x hx_low hcard_succ
    have hne : (suppK x).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨S, hS⟩
    rcases (Finset.mem_filter.mp hS).2 with ⟨hSk, hSx⟩
    obtain ⟨Ψ, hΨ_low, hΨ_eq⟩ := eliminate_single_monom hk x hx_low hSk
    set x' := Ψ (qElem m + x) + qElem m
    have hΨ_eq_add : Ψ (qElem m + x) = qElem m + x' := by
      simp only [x']
      calc Ψ (qElem m + x) = (qElem m + qElem m) + Ψ (qElem m + x) := by rw [add_self, zero_add]
        _ = qElem m + (Ψ (qElem m + x) + qElem m) := by abel
    have hsupp_eq : suppK x' = (suppK x).erase S := by
      ext T
      simp only [suppK, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hTk, hTx'⟩
        rw [hΨ_eq T hTk] at hTx'
        by_cases hTS : T = S
        · simp [hTS] at hTx'
        · simp only [hTS, ↓reduceIte] at hTx'
          exact ⟨hTS, hTk, hTx'⟩
      · rintro ⟨hTS, hTk, hTx⟩
        refine ⟨hTk, ?_⟩
        rw [hΨ_eq T hTk]
        simp only [hTS, ↓reduceIte]
        exact hTx
    have hcard' : (suppK x').card = n := by
      rw [hsupp_eq]
      have := Finset.card_erase_add_one hS
      omega
    obtain ⟨Φ', hΦ'⟩ := ih x' hΨ_low hcard'
    refine ⟨Ψ.trans Φ', ?_⟩
    intro T hT
    change (Φ' (Ψ (qElem m + x)) + qElem m).coeff T = 0
    rw [hΨ_eq_add]
    exact hΦ' T hT

/-- **Conjugacy theorem**: There exists an `F_4`-algebra automorphism of `TruncAlg m`
sending `ellElem m` to `qElem m`. -/
theorem exists_algEquiv_ellElem_eq_qElem (m : ℕ) :
    ∃ Φ : TruncAlg m ≃ₐ[F4] TruncAlg m, Φ (ellElem m) = qElem m := by
  -- Induction on `d` from `3` up to `m + 1`: `∃ Φ, ∀ T, T.card < d → (Φ ell + q).coeff T = 0`.
  have hind : ∀ d : ℕ, 3 ≤ d →
      ∃ Φ : TruncAlg m ≃ₐ[F4] TruncAlg m,
        ∀ T : Finset (Fin m), T.card < d → (Φ (ellElem m) + qElem m).coeff T = 0 := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base =>
      exact ⟨linEquiv m, linEquiv_ellElem_decomp m⟩
    | succ k hk ih =>
      obtain ⟨Φ1, hΦ1⟩ := ih
      set r := Φ1 (ellElem m) + qElem m
      have hΦ1_eq : Φ1 (ellElem m) = qElem m + r := by
        simp only [r]
        calc Φ1 (ellElem m) = (qElem m + qElem m) + Φ1 (ellElem m) := by rw [add_self, zero_add]
          _ = qElem m + (Φ1 (ellElem m) + qElem m) := by abel
      obtain ⟨Φ2, hΦ2⟩ := eliminate_degree_k hk r hΦ1
      refine ⟨Φ1.trans Φ2, ?_⟩
      intro T hT
      change (Φ2 (Φ1 (ellElem m)) + qElem m).coeff T = 0
      rw [hΦ1_eq]
      exact hΦ2 T hT
  obtain ⟨Φ, hΦ⟩ := hind (max 3 (m + 1)) (le_max_left _ _)
  refine ⟨Φ, ?_⟩
  have hzero : Φ (ellElem m) + qElem m = 0 := by
    ext T
    have hlt : T.card < max 3 (m + 1) := by
      have hle : T.card ≤ m := by
        calc T.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ T
          _ = m := by simp
      omega
    exact hΦ T hlt
  calc Φ (ellElem m) = Φ (ellElem m) + (qElem m + qElem m) := by rw [add_self, add_zero]
    _ = (Φ (ellElem m) + qElem m) + qElem m := by abel
    _ = qElem m := by rw [hzero, zero_add]

/-! ### 7. Step C: Explicit chain homotopy `s` for `∂ = mulLeft (qElem m)` -/

/-- Multiplication by `a` as an `F_4`-linear operator on `TruncAlg m`. -/
def mulLeftOp (a : TruncAlg m) : TruncAlg m →ₗ[F4] TruncAlg m where
  toFun f := a * f
  map_add' f g := mul_add a f g
  map_smul' r f := mul_smul' r a f

/-- Block `k` (`k < m / 2`) consists of the pair `{2k, 2k+1}`. -/
def blockPair (m : ℕ) (k : Fin (m / 2)) : Finset (Fin m) :=
  {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩}

/-- `S` is balanced on block `k` if `S` contains exactly one of `2k` and `2k+1`. -/
def blockBalanced (m : ℕ) (S : Finset (Fin m)) (k : Fin (m / 2)) : Bool :=
  decide ((⟨2 * k.val, by omega⟩ : Fin m) ∈ S) !=
  decide ((⟨2 * k.val + 1, by omega⟩ : Fin m) ∈ S)

/-- `S` is balanced if it is balanced on every pair block `k < m / 2`. -/
def isBalanced (m : ℕ) (S : Finset (Fin m)) : Prop :=
  ∀ k : Fin (m / 2), blockBalanced m S k = true

instance (m : ℕ) (S : Finset (Fin m)) : Decidable (isBalanced m S) :=
  Fintype.decidableForallFintype

/-- Exact count of balanced subsets: `|{ S ⊆ Fin m | isBalanced m S }| = 2 ^ ((m + 1) / 2)`. -/
theorem card_balanced (m : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin m) => isBalanced m S)).card = 2 ^ ((m + 1) / 2) := by
  let enc : (Fin ((m + 1) / 2) → Bool) → Finset (Fin m) := fun b =>
    Finset.univ.filter (fun i : Fin m =>
      if h : i.val / 2 < m / 2 then
        (i.val % 2 == 1) == b ⟨i.val / 2, by omega⟩
      else
        b ⟨m / 2, by omega⟩)
  have henc_bal : ∀ b, isBalanced m (enc b) := by
    intro b k
    have hk0 : (2 * k.val) / 2 = k.val := by omega
    have hk1 : (2 * k.val + 1) / 2 = k.val := by omega
    have h0 : (⟨2 * k.val, by omega⟩ : Fin m) ∈ enc b ↔ b ⟨k.val, by omega⟩ = false := by
      simp [enc, hk0, k.isLt]
    have h1 : (⟨2 * k.val + 1, by omega⟩ : Fin m) ∈ enc b ↔ b ⟨k.val, by omega⟩ = true := by
      simp [enc, hk1, k.isLt]
    simp only [blockBalanced]
    cases hb : b ⟨k.val, by omega⟩
    · simp [h0, h1, hb]
    · simp [h0, h1, hb]
  have henc_inj : Function.Injective enc := by
    intro b1 b2 heq
    funext idx
    by_cases hlt : idx.val < m / 2
    · have hm : (⟨2 * idx.val + 1, by omega⟩ : Fin m) ∈ enc b1 ↔
          (⟨2 * idx.val + 1, by omega⟩ : Fin m) ∈ enc b2 := by rw [heq]
      have hdiv : (2 * idx.val + 1) / 2 = idx.val := by omega
      have hmod : (2 * idx.val + 1) % 2 = 1 := by omega
      simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and, hdiv, hlt, ↓reduceDIte,
        hmod, beq_self_eq_true, Bool.true_beq] at hm
      cases h1 : b1 idx <;> cases h2 : b2 idx <;> simp [h1, h2] at hm ⊢
    · have hidx_eq : idx.val = m / 2 := by omega
      have hm_odd : 2 * (m / 2) < m := by omega
      have hm : (⟨2 * (m / 2), hm_odd⟩ : Fin m) ∈ enc b1 ↔
          (⟨2 * (m / 2), hm_odd⟩ : Fin m) ∈ enc b2 := by rw [heq]
      have hdiv : (2 * (m / 2)) / 2 = m / 2 := by omega
      have hnot : ¬ (m / 2 < m / 2) := lt_irrefl _
      simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and, hdiv, hnot, ↓reduceDIte] at hm
      have hidx_fin : (⟨m / 2, by omega⟩ : Fin ((m + 1) / 2)) = idx := Fin.ext hidx_eq.symm
      rw [hidx_fin] at hm
      cases h1 : b1 idx <;> cases h2 : b2 idx <;> simp [h1, h2] at hm ⊢
  have hset_eq : Finset.univ.filter (fun S : Finset (Fin m) => isBalanced m S) =
      Finset.univ.image enc := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hbal
      let b : Fin ((m + 1) / 2) → Bool := fun idx =>
        if h : idx.val < m / 2 then decide ((⟨2 * idx.val + 1, by omega⟩ : Fin m) ∈ S)
        else decide ((⟨2 * (m / 2), by omega⟩ : Fin m) ∈ S)
      refine ⟨b, ?_⟩
      ext i
      simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hlt : i.val / 2 < m / 2
      · simp only [hlt, ↓reduceDIte, b]
        have hbk := hbal ⟨i.val / 2, hlt⟩
        simp only [blockBalanced] at hbk
        by_cases hpar : i.val % 2 = 1
        · have hi_eq : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin m) = i :=
            Fin.ext (by show 2 * (i.val / 2) + 1 = i.val; omega)
          simp only [hpar, beq_self_eq_true, Bool.true_beq, hi_eq, decide_eq_true_eq]
        · have hi_eq : (⟨2 * (i.val / 2), by omega⟩ : Fin m) = i :=
            Fin.ext (by show 2 * (i.val / 2) = i.val; omega)
          have hpar0 : (i.val % 2 == 1) = false := by
            have : i.val % 2 = 0 := by omega
            simp [this]
          simp only [hpar0, Bool.false_beq, Bool.not_eq_true', decide_eq_false_iff_not]
          rw [hi_eq] at hbk
          by_cases hiS : i ∈ S
          · simp [hiS] at hbk ⊢; exact hbk
          · simp [hiS] at hbk ⊢; exact hbk
      · have hnot : ¬ (m / 2 < m / 2) := lt_irrefl _
        have hi_eq : (⟨2 * (m / 2), by omega⟩ : Fin m) = i :=
          Fin.ext (by show 2 * (m / 2) = i.val; have := i.isLt; omega)
        simp only [hlt, ↓reduceDIte, b, hnot, hi_eq, decide_eq_true_eq]
    · rintro ⟨b, rfl⟩
      exact henc_bal b
  rw [hset_eq, Finset.card_image_of_injective _ henc_inj, Finset.card_univ, Fintype.card_pi]
  simp

/-- Action of `∂ = mulLeftOp (qElem m)` on a single monomial `monom S`. -/
theorem mulLeftOp_qElem_monom (m : ℕ) (S : Finset (Fin m)) :
    mulLeftOp (qElem m) (monom S) =
      ∑ k : Fin (m / 2),
        if Disjoint (blockPair m k) S then monom (S ∪ blockPair m k) else 0 := by
  simp only [mulLeftOp, LinearMap.coe_mk, AddHom.coe_mk, qElem, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hne : (⟨2 * k.val, by omega⟩ : Fin m) ≠ ⟨2 * k.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hpair_prod : gen (⟨2 * k.val, by omega⟩ : Fin m) * gen ⟨2 * k.val + 1, by omega⟩ =
      monom (blockPair m k) := by
    have hd : Disjoint ({⟨2 * k.val, by omega⟩} : Finset (Fin m)) {⟨2 * k.val + 1, by omega⟩} := by
      simp [hne]
    rw [gen, gen, monom_mul_monom]; simp only [hd, ↓reduceIte]
    rfl
  rw [hpair_prod, monom_mul_monom]
  split_ifs with hdisj
  · rw [Finset.union_comm]
  · rfl

/-- First unbalanced block index `k_0(S)` for any non-balanced `S : Finset (Fin m)`. -/
def firstUnbal (m : ℕ) (S : Finset (Fin m)) (h : ¬ isBalanced m S) : Fin (m / 2) :=
  let s := Finset.univ.filter (fun k : Fin (m / 2) => blockBalanced m S k = false)
  have hne : s.Nonempty := by
    by_contra hempty
    apply h
    intro k
    by_contra hnb
    have hf : blockBalanced m S k = false := Bool.eq_false_iff.mpr hnb
    exact hempty ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
  s.min' hne

theorem firstUnbal_spec {m : ℕ} {S : Finset (Fin m)} (h : ¬ isBalanced m S) :
    blockBalanced m S (firstUnbal m S h) = false ∧
    ∀ k : Fin (m / 2), k < firstUnbal m S h → blockBalanced m S k = true := by
  set s := Finset.univ.filter (fun k : Fin (m / 2) => blockBalanced m S k = false)
  have hne : s.Nonempty := by
    by_contra hempty
    apply h
    intro k
    by_contra hnb
    exact hempty ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hnb⟩⟩
  constructor
  · exact (Finset.mem_filter.mp (Finset.min'_mem s hne)).2
  · intro k hlt
    by_contra hnb
    have hmem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hnb⟩
    exact not_le_of_gt hlt (Finset.min'_le s k hmem)

/-- An unbalanced block `k` satisfies either `blockPair m k ⊆ S` or `Disjoint (blockPair m k) S`. -/
theorem blockPair_cases_of_unbal {m : ℕ} {S : Finset (Fin m)} {k : Fin (m / 2)}
    (h : blockBalanced m S k = false) :
    blockPair m k ⊆ S ∨ Disjoint (blockPair m k) S := by
  simp only [blockBalanced] at h
  by_cases h0 : (⟨2 * k.val, by omega⟩ : Fin m) ∈ S
  · have h1 : (⟨2 * k.val + 1, by omega⟩ : Fin m) ∈ S := by
      by_contra h1; simp [h0, h1] at h
    left
    intro x hx
    simp only [blockPair, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · have h1 : (⟨2 * k.val + 1, by omega⟩ : Fin m) ∉ S := by
      intro h1; simp [h0, h1] at h
    right
    rw [Finset.disjoint_left]
    intro x hx hxS
    simp only [blockPair, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> contradiction

/-- Adding or removing `blockPair m j` leaves `blockBalanced` unchanged on all `k ≠ j`
and leaves `blockBalanced` false on `j`. -/
theorem blockBalanced_union_blockPair {m : ℕ} (S : Finset (Fin m)) (j k : Fin (m / 2))
    (hdisj : Disjoint (blockPair m j) S) :
    blockBalanced m (S ∪ blockPair m j) k = blockBalanced m S k := by
  by_cases hkj : k = j
  · subst hkj
    have h0_not : (⟨2 * k.val, by omega⟩ : Fin m) ∉ S :=
      Finset.disjoint_left.mp hdisj (by simp [blockPair])
    have h1_not : (⟨2 * k.val + 1, by omega⟩ : Fin m) ∉ S :=
      Finset.disjoint_left.mp hdisj (by simp [blockPair])
    have h0_in : (⟨2 * k.val, by omega⟩ : Fin m) ∈ S ∪ blockPair m k := by simp [blockPair]
    have h1_in : (⟨2 * k.val + 1, by omega⟩ : Fin m) ∈ S ∪ blockPair m k := by simp [blockPair]
    simp [blockBalanced, h0_not, h1_not, h0_in, h1_in]
  · have h0_not : (⟨2 * k.val, by omega⟩ : Fin m) ∉ blockPair m j := by
      simp only [blockPair, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      intro h; apply hkj; apply Fin.ext; omega
    have h1_not : (⟨2 * k.val + 1, by omega⟩ : Fin m) ∉ blockPair m j := by
      simp only [blockPair, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      intro h; apply hkj; apply Fin.ext; omega
    simp [blockBalanced, h0_not, h1_not]

theorem blockBalanced_sdiff_blockPair {m : ℕ} (S : Finset (Fin m)) (j k : Fin (m / 2))
    (hsub : blockPair m j ⊆ S) :
    blockBalanced m (S \ blockPair m j) k = blockBalanced m S k := by
  have hdisj : Disjoint (blockPair m j) (S \ blockPair m j) := Finset.disjoint_sdiff
  have hun : (S \ blockPair m j) ∪ blockPair m j = S := Finset.sdiff_union_of_subset hsub
  have h := blockBalanced_union_blockPair (S \ blockPair m j) j k hdisj
  rw [hun] at h
  exact h.symm

/-- Basis action of the explicit chain homotopy `s` on `monom S`. -/
def homotopyMonom (m : ℕ) (S : Finset (Fin m)) : TruncAlg m :=
  if h : isBalanced m S then 0
  else
    let k0 := firstUnbal m S h
    if blockPair m k0 ⊆ S then monom (S \ blockPair m k0) else 0

/-- The `F_4`-linear chain homotopy operator `s : TruncAlg m →ₗ[F4] TruncAlg m`. -/
def homotopyOp (m : ℕ) : TruncAlg m →ₗ[F4] TruncAlg m where
  toFun f := ∑ S : Finset (Fin m), f.coeff S • homotopyMonom m S
  map_add' f g := by simp only [add_coeff, add_smul, Finset.sum_add_distrib]
  map_smul' r f := by simp only [smul_coeff, RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem homotopyOp_monom (m : ℕ) (S : Finset (Fin m)) :
    homotopyOp m (monom S) = homotopyMonom m S := by
  simp [homotopyOp, monom_coeff]

/-- On every balanced `S`, `∂(monom S) = 0`. -/
theorem mulLeftOp_qElem_balanced {m : ℕ} {S : Finset (Fin m)} (hbal : isBalanced m S) :
    mulLeftOp (qElem m) (monom S) = 0 := by
  rw [mulLeftOp_qElem_monom]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hnd : ¬ Disjoint (blockPair m k) S := by
    intro hdisj
    have h0 : (⟨2 * k.val, by omega⟩ : Fin m) ∉ S :=
      Finset.disjoint_left.mp hdisj (by simp [blockPair])
    have h1 : (⟨2 * k.val + 1, by omega⟩ : Fin m) ∉ S :=
      Finset.disjoint_left.mp hdisj (by simp [blockPair])
    have hb := hbal k
    simp [blockBalanced, h0, h1] at hb
  simp [hnd]

/-- On every NON-balanced `S`, `∂(s(monom S)) + s(∂(monom S)) = monom S`! -/
theorem homotopy_identity_unbal {m : ℕ} {S : Finset (Fin m)} (hunbal : ¬ isBalanced m S) :
    mulLeftOp (qElem m) (homotopyOp m (monom S)) +
      homotopyOp m (mulLeftOp (qElem m) (monom S)) = monom S := by
  set k0 := firstUnbal m S hunbal
  have hk0_spec := firstUnbal_spec hunbal
  -- Helper: if `Disjoint (blockPair m j) S`, then `S ∪ blockPair m j` is also unbalanced with
  -- the EXACT SAME `firstUnbal = k0`, and `k0 ≤ j`!
  have hunion_unbal : ∀ j : Fin (m / 2), Disjoint (blockPair m j) S →
      ∃ hu' : ¬ isBalanced m (S ∪ blockPair m j), firstUnbal m (S ∪ blockPair m j) hu' = k0 := by
    intro j hdisj
    have hu' : ¬ isBalanced m (S ∪ blockPair m j) := by
      intro hbal
      have h := hbal k0
      rw [blockBalanced_union_blockPair S j k0 hdisj, hk0_spec.1] at h
      simp at h
    refine ⟨hu', ?_⟩
    have hspec' := firstUnbal_spec hu'
    apply le_antisymm
    · by_contra hgt
      have hlt : k0 < firstUnbal m (S ∪ blockPair m j) hu' := not_le.mp hgt
      have h := hspec'.2 k0 hlt
      rw [blockBalanced_union_blockPair S j k0 hdisj, hk0_spec.1] at h
      simp at h
    · by_contra hgt
      have hlt : firstUnbal m (S ∪ blockPair m j) hu' < k0 := not_le.mp hgt
      have h := hk0_spec.2 _ hlt
      have h' := hspec'.1
      rw [blockBalanced_union_blockPair S j _ hdisj, h] at h'
      simp at h'
  have hdisj_ge : ∀ j : Fin (m / 2), Disjoint (blockPair m j) S → k0 ≤ j := by
    intro j hdisj
    by_contra hlt
    have hb := hk0_spec.2 j (not_le.mp hlt)
    have h0 : (⟨2 * j.val, by omega⟩ : Fin m) ∉ S :=
      Finset.disjoint_left.mp hdisj (by simp [blockPair])
    have h1 : (⟨2 * j.val + 1, by omega⟩ : Fin m) ∉ S :=
      Finset.disjoint_left.mp hdisj (by simp [blockPair])
    simp [blockBalanced, h0, h1] at hb
  -- Helper: `blockPair m k0` and `blockPair m j` are disjoint whenever `j ≠ k0`.
  have hblock_disj : ∀ j : Fin (m / 2), j ≠ k0 → Disjoint (blockPair m j) (blockPair m k0) := by
    intro j hj
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [blockPair, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    apply hj; apply Fin.ext
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
      (have hv := congrArg Fin.val h; simp at hv; omega)
  rcases blockPair_cases_of_unbal hk0_spec.1 with hsub | hdisj0
  · -- Case 1: `blockPair m k0 ⊆ S`.
    have hsS : homotopyOp m (monom S) = monom (S \ blockPair m k0) := by
      simp only [homotopyOp_monom, homotopyMonom, hunbal, ↓reduceDIte, hsub, ↓reduceIte]
      rfl
    have hk0_mem : (⟨2 * k0.val, by omega⟩ : Fin m) ∈ blockPair m k0 := by simp [blockPair]
    rw [hsS, mulLeftOp_qElem_monom, mulLeftOp_qElem_monom, map_sum]
    have hterm1 : ∀ j : Fin (m / 2),
        (if Disjoint (blockPair m j) (S \ blockPair m k0) then
          monom ((S \ blockPair m k0) ∪ blockPair m j) else 0) =
        (if j = k0 then monom S else 0) +
        (if Disjoint (blockPair m j) S then
          monom ((S \ blockPair m k0) ∪ blockPair m j) else 0) := by
      intro j
      by_cases hjk : j = k0
      · rw [hjk]
        have hnd : ¬ Disjoint (blockPair m k0) S := fun hd =>
          Finset.disjoint_left.mp hd hk0_mem (hsub hk0_mem)
        have hd_sdiff : Disjoint (blockPair m k0) (S \ blockPair m k0) := Finset.disjoint_sdiff
        have hun_sdiff : (S \ blockPair m k0) ∪ blockPair m k0 = S :=
          Finset.sdiff_union_of_subset hsub
        simp only [hd_sdiff, hun_sdiff, hnd, ↓reduceIte, add_zero]
      · have hiff : Disjoint (blockPair m j) (S \ blockPair m k0) ↔ Disjoint (blockPair m j) S := by
          constructor
          · intro hd
            rw [Finset.disjoint_left]
            intro x hxj hxS
            have hxk : x ∉ blockPair m k0 := Finset.disjoint_left.mp (hblock_disj j hjk) hxj
            exact Finset.disjoint_left.mp hd hxj (Finset.mem_sdiff.mpr ⟨hxS, hxk⟩)
          · intro hd
            exact hd.mono_right Finset.sdiff_subset
        simp [hjk, hiff]
    have hterm2 : ∀ j : Fin (m / 2),
        homotopyOp m (if Disjoint (blockPair m j) S then monom (S ∪ blockPair m j) else 0) =
        if Disjoint (blockPair m j) S then
          monom ((S \ blockPair m k0) ∪ blockPair m j) else 0 := by
      intro j
      split_ifs with hdj
      · rcases hunion_unbal j hdj with ⟨hu', hfu'⟩
        have hjk : j ≠ k0 := by
          intro h; rw [h] at hdj
          exact Finset.disjoint_left.mp hdj hk0_mem (hsub hk0_mem)
        simp only [homotopyOp_monom, homotopyMonom, hu', ↓reduceDIte, hfu']
        have hsub' : blockPair m k0 ⊆ S ∪ blockPair m j := hsub.trans Finset.subset_union_left
        simp only [hsub', ↓reduceIte]
        congr 1
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxS | hxj, hxk⟩
          · exact Or.inl ⟨hxS, hxk⟩
          · exact Or.inr hxj
        · rintro (⟨hxS, hxk⟩ | hxj)
          · exact ⟨Or.inl hxS, hxk⟩
          · exact ⟨Or.inr hxj, Finset.disjoint_left.mp (hblock_disj j hjk) hxj⟩
      · exact map_zero _
    simp_rw [hterm1, hterm2]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    set R := ∑ j : Fin (m / 2),
      if Disjoint (blockPair m j) S then monom ((S \ blockPair m k0) ∪ blockPair m j) else 0
    calc monom S + R + R = monom S + (R + R) := by abel
      _ = monom S := by rw [add_self, add_zero]
  · -- Case 2: `Disjoint (blockPair m k0) S`.
    change Disjoint (blockPair m k0) S at hdisj0
    have hk0_mem : (⟨2 * k0.val, by omega⟩ : Fin m) ∈ blockPair m k0 := by simp [blockPair]
    have hnot_sub : ¬ blockPair m k0 ⊆ S := fun hs =>
      Finset.disjoint_left.mp hdisj0 hk0_mem (hs hk0_mem)
    have hsS : homotopyOp m (monom S) = 0 := by
      simp only [homotopyOp_monom, homotopyMonom, hunbal, ↓reduceDIte]
      change (if blockPair m k0 ⊆ S then monom (S \ blockPair m k0) else 0) = 0
      simp only [hnot_sub, ↓reduceIte]
    rw [hsS, map_zero, zero_add, mulLeftOp_qElem_monom, map_sum]
    have hterm2 : ∀ j : Fin (m / 2),
        homotopyOp m (if Disjoint (blockPair m j) S then monom (S ∪ blockPair m j) else 0) =
        if j = k0 then monom S else 0 := by
      intro j
      by_cases hjk : j = k0
      · rw [hjk]
        simp only [hdisj0, ↓reduceIte]
        rcases hunion_unbal k0 hdisj0 with ⟨hu', hfu'⟩
        simp only [homotopyOp_monom, homotopyMonom, hu', ↓reduceDIte, hfu']
        have hsubR : blockPair m k0 ⊆ S ∪ blockPair m k0 := Finset.subset_union_right
        simp only [hsubR, ↓reduceIte, Finset.union_sdiff_cancel_right hdisj0.symm]
      · simp only [hjk, ↓reduceIte]
        split_ifs with hdj
        · rcases hunion_unbal j hdj with ⟨hu', hfu'⟩
          simp only [homotopyOp_monom, homotopyMonom, hu', ↓reduceDIte, hfu']
          have hnot' : ¬ blockPair m k0 ⊆ S ∪ blockPair m j := by
            intro hs
            have hm := hs hk0_mem
            rcases Finset.mem_union.mp hm with hmS | hmj
            · exact Finset.disjoint_left.mp hdisj0 hk0_mem hmS
            · exact Finset.disjoint_left.mp (hblock_disj j hjk) hmj hk0_mem
          simp only [hnot', ↓reduceIte]
        · exact map_zero _
    simp_rw [hterm2]
    rw [Finset.sum_ite_eq']
    simp

/-- Exact homology dimension for `∂ = mulLeftOp (qElem m)`:
`2 * rank ∂ + 2 ^ ((m + 1) / 2) = 2 ^ m`. -/
theorem homology_dim_qElem (m : ℕ) :
    2 * Module.finrank F4 (LinearMap.range (mulLeftOp (qElem m))) + 2 ^ ((m + 1) / 2) = 2 ^ m := by
  set dOp := mulLeftOp (qElem m)
  set s := homotopyOp m
  -- Define the balanced subspace `Z` and unbalanced subspace `C`.
  let Z : Submodule F4 (TruncAlg m) :=
    { carrier := { f | ∀ S : Finset (Fin m), ¬ isBalanced m S → f.coeff S = 0 }
      add_mem' := fun {f g} hf hg S hS => by simp [hf S hS, hg S hS]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun r {f} hf S hS => by simp [hf S hS] }
  let C : Submodule F4 (TruncAlg m) :=
    { carrier := { f | ∀ S : Finset (Fin m), isBalanced m S → f.coeff S = 0 }
      add_mem' := fun {f g} hf hg S hS => by simp [hf S hS, hg S hS]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun r {f} hf S hS => by simp [hf S hS] }
  -- 1. `dOp` vanishes on `Z`.
  have hd_Z : ∀ z ∈ Z, dOp z = 0 := by
    intro z hz
    rw [eq_sum_monom z, map_sum]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hbal : isBalanced m S
    · rw [map_smul, mulLeftOp_qElem_balanced hbal, smul_zero]
    · rw [hz S hbal, zero_smul, map_zero]
  -- 2. `dOp` maps everything into `C` (`range dOp ≤ C`).
  have hrange_le_C : LinearMap.range dOp ≤ C := by
    rintro _ ⟨f, rfl⟩ S hbal
    rw [eq_sum_monom f, map_sum, sum_coeff]
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [map_smul, smul_coeff, mulLeftOp_qElem_monom, sum_coeff]
    have h0 : ∑ k : Fin (m / 2),
        (if Disjoint (blockPair m k) T then monom (T ∪ blockPair m k) else 0).coeff S = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hdisj
      · simp only [monom_coeff]
        have hne : S ≠ T ∪ blockPair m k := by
          intro heq
          have hb := hbal k
          have h0 : (⟨2 * k.val, by omega⟩ : Fin m) ∈ S := by rw [heq]; simp [blockPair]
          have h1 : (⟨2 * k.val + 1, by omega⟩ : Fin m) ∈ S := by rw [heq]; simp [blockPair]
          simp [blockBalanced, h0, h1] at hb
        simp [hne]
      · rfl
    rw [h0, mul_zero]
  -- 3. On `C`, `dOp (s c) + s (dOp c) = c`.
  have hhom_C : ∀ c ∈ C, dOp (s c) + s (dOp c) = c := by
    intro c hc
    conv_lhs => rw [eq_sum_monom c]
    conv_rhs => rw [eq_sum_monom c]
    rw [map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hbal : isBalanced m S
    · simp [hc S hbal]
    · rw [map_smul, map_smul, map_smul, map_smul, ← smul_add, homotopy_identity_unbal hbal]
  -- 4. `ker dOp = Z ⊔ range dOp` and `Z ⊓ range dOp = ⊥`!
  have hZ_disj_C : Disjoint Z C := by
    rw [Submodule.disjoint_def]
    intro x hxZ hxC
    ext S
    by_cases hbal : isBalanced m S
    · exact hxC S hbal
    · exact hxZ S hbal
  have hZ_disj_im : Disjoint Z (LinearMap.range dOp) :=
    hZ_disj_C.mono_right hrange_le_C
  have hd2 : ∀ f : TruncAlg m, dOp (dOp f) = 0 := by
    intro f
    have hq0 : (qElem m).coeff ∅ = 0 := by
      rw [qElem_coeff]
      have hno : ¬ ∃ k : Fin (m / 2), (∅ : Finset (Fin m)) =
          {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} := by
        rintro ⟨k, heq⟩
        have hm : (⟨2 * k.val, by omega⟩ : Fin m) ∈ (∅ : Finset (Fin m)) := heq ▸ by simp
        exact Finset.notMem_empty _ hm
      simp [hno]
    change qElem m * (qElem m * f) = 0
    rw [← mul_assoc, mul_self_eq_zero hq0, zero_mul]
  have hker_eq : LinearMap.ker dOp = Z ⊔ LinearMap.range dOp := by
    apply le_antisymm
    · intro x hx
      let z : TruncAlg m := ⟨fun S => if isBalanced m S then x.coeff S else 0⟩
      let c : TruncAlg m := ⟨fun S => if isBalanced m S then 0 else x.coeff S⟩
      have hzZ : z ∈ Z := fun S hS => by simp [z, hS]
      have hcC : c ∈ C := fun S hS => by simp [c, hS]
      have hxc : x = z + c := by
        ext S; simp only [add_coeff, z, c]; split_ifs <;> simp
      have hdc : dOp c = 0 := by
        have hx0 : dOp x = 0 := hx
        rw [hxc, map_add, hd_Z z hzZ, zero_add] at hx0
        exact hx0
      have hc_im : c ∈ LinearMap.range dOp := by
        refine ⟨s c, ?_⟩
        have h := hhom_C c hcC
        rw [hdc, map_zero, add_zero] at h
        exact h
      rw [hxc]
      exact Submodule.add_mem_sup hzZ hc_im
    · refine sup_le ?_ ?_
      · intro z hz; exact hd_Z z hz
      · rintro _ ⟨f, rfl⟩; exact hd2 f
  -- 5. Compute `finrank Z = 2 ^ ((m + 1) / 2)` and `finrank (TruncAlg m) = 2 ^ m`.
  have hfin_Z : Module.finrank F4 Z = 2 ^ ((m + 1) / 2) := by
    let eZ : Z ≃ₗ[F4] ({ S : Finset (Fin m) // isBalanced m S } → F4) :=
      { toFun := fun z S => z.1.coeff S.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f =>
          ⟨⟨fun S => if h : isBalanced m S then f ⟨S, h⟩ else 0⟩, fun S hS => by simp [hS]⟩
        left_inv := fun z => by
          apply Subtype.ext; ext S
          by_cases hbal : isBalanced m S
          · simp [hbal]
          · simp [hbal, z.2 S hbal]
        right_inv := fun f => by
          funext ⟨S, hbal⟩; simp [hbal] }
    rw [eZ.finrank_eq, Module.finrank_eq_card_basis (Pi.basisFun F4 _),
      Fintype.card_subtype, card_balanced m]
  have hfin_A : Module.finrank F4 (TruncAlg m) = 2 ^ m := by
    rw [← (mlToTrunc m).finrank_eq, finrank_MLPoly m]
  -- 6. Combine rank-nullity with `finrank (Z ⊔ range dOp) = finrank Z + finrank (range dOp)`.
  have : Module.Finite F4 (TruncAlg m) := Module.Finite.equiv (mlToTrunc m)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq Z (LinearMap.range dOp)
  rw [← hker_eq, hZ_disj_im.eq_bot, finrank_bot, add_zero] at hsup
  have hrn := LinearMap.finrank_range_add_finrank_ker dOp
  rw [hfin_A, hsup, hfin_Z] at hrn
  omega

end TruncAlg

/-! ### 8. Lemma 5.1 (`lem:homology`) and explicit ranks for `m = 1..8` -/

/-- **Lemma 5.1 (`lem:homology`, Exact homology dimension on `V_m`)**:
For every `m : ℕ` (in particular every `m ≥ 1`),
`2 * rank (L_op m) + 2 ^ ((m + 1) / 2) = 2 ^ m` and
`dim V_m - 2 * rank (L_op m) = 2 ^ ((m + 1) / 2)`. -/
theorem lemma_homology_rank_eq (m : ℕ) :
    2 * Module.finrank F4 (LinearMap.range (L_op m)) + 2 ^ ((m + 1) / 2) = 2 ^ m := by
  obtain ⟨Φ, hΦ⟩ := TruncAlg.exists_algEquiv_ellElem_eq_qElem m
  let e : MLPoly m ≃ₗ[F4] TruncAlg m := (TruncAlg.mlToTrunc m).trans Φ.toLinearEquiv
  have hconj : ∀ P : MLPoly m,
      e (L_op m P) = TruncAlg.mulLeftOp (TruncAlg.qElem m) (e P) := by
    intro P
    change Φ (TruncAlg.mlToTrunc m (L_op m P)) = TruncAlg.qElem m * Φ (TruncAlg.mlToTrunc m P)
    rw [TruncAlg.mlToTrunc_L_op, map_mul, hΦ]
  have hrange_eq :
      Submodule.map e.toLinearMap (LinearMap.range (L_op m)) =
        LinearMap.range (TruncAlg.mulLeftOp (TruncAlg.qElem m)) := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨P, rfl⟩, rfl⟩
      exact ⟨e P, (hconj P).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨L_op m (e.symm x), ⟨e.symm x, rfl⟩, ?_⟩
      rw [hconj, e.apply_symm_apply]
  have hfin_eq :
      Module.finrank F4 (LinearMap.range (L_op m)) =
        Module.finrank F4 (LinearMap.range (TruncAlg.mulLeftOp (TruncAlg.qElem m))) := by
    rw [← hrange_eq]
    exact (LinearEquiv.finrank_map_eq e (LinearMap.range (L_op m))).symm
  rw [hfin_eq]
  exact TruncAlg.homology_dim_qElem m

theorem lemma_homology_dim (m : ℕ) :
    Module.finrank F4 (MLPoly m) - 2 * Module.finrank F4 (LinearMap.range (L_op m)) =
      2 ^ ((m + 1) / 2) := by
  rw [finrank_MLPoly m]
  exact Nat.sub_eq_of_eq_add (by rw [add_comm]; exact (lemma_homology_rank_eq m).symm)

/-- Exact ranks of `L` on `V_m` for `m = 1, ..., 8` (`[0, 1, 2, 6, 12, 28, 56, 120]`, Section 7). -/
theorem L_op_ranks_1_to_8 :
    Module.finrank F4 (LinearMap.range (L_op 1)) = 0 ∧
    Module.finrank F4 (LinearMap.range (L_op 2)) = 1 ∧
    Module.finrank F4 (LinearMap.range (L_op 3)) = 2 ∧
    Module.finrank F4 (LinearMap.range (L_op 4)) = 6 ∧
    Module.finrank F4 (LinearMap.range (L_op 5)) = 12 ∧
    Module.finrank F4 (LinearMap.range (L_op 6)) = 28 ∧
    Module.finrank F4 (LinearMap.range (L_op 7)) = 56 ∧
    Module.finrank F4 (LinearMap.range (L_op 8)) = 120 := by
  have h1 := lemma_homology_rank_eq 1
  have h2 := lemma_homology_rank_eq 2
  have h3 := lemma_homology_rank_eq 3
  have h4 := lemma_homology_rank_eq 4
  have h5 := lemma_homology_rank_eq 5
  have h6 := lemma_homology_rank_eq 6
  have h7 := lemma_homology_rank_eq 7
  have h8 := lemma_homology_rank_eq 8
  omega

end SierksmaTv42
