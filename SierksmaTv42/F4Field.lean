module

public import SierksmaTv42.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.GroupTheory.Perm.Fin

/-!
# The Field `F_4`, the Translation Space `E`, and the Lifting Bijection

This module implements the foundational algebraic objects of Section 4 of the paper:

1. The 4-element finite field `F4 = F_2[w] / (w^2 + w + 1)` of characteristic `2`,
   with all field axioms and zero-sum identities proved directly in the kernel.
2. The `3m`-dimensional real vector space `E m` of `m x 4` real matrices whose
   columns (indexed by `F4`) sum to zero, its explicit coordinate equivalence with
   `Fin (3 * m) -> ℝ`, and the column-translation automorphisms `rho m t`.
3. The lifting map `liftConfig` from labelled point configurations
   `a : Fin (3 * (d + 1) + 1) -> (Fin d -> ℝ)` into `E (d + 1)`, and the exact
   `6`-to-`1` correspondence between qualifying rooted words `c : Fin (3 * (d + 1)) -> F4`
   and unordered `4`-part Tverberg partitions of `a`.
-/

@[expose] public section

namespace SierksmaTv42

open scoped BigOperators

/-! ### 1. Explicit construction of the finite field `F_4` -/

/-- The four elements of `F_4 = F_2[w] / (w^2 + w + 1)`: `0, 1, w, w^2`. -/
inductive F4 : Type
  | z0
  | z1
  | w
  | w2
  deriving DecidableEq, Repr

namespace F4

def add : F4 → F4 → F4
  | z0, x => x
  | x, z0 => x
  | z1, z1 => z0
  | z1, w => w2
  | z1, w2 => w
  | w, z1 => w2
  | w, w => z0
  | w, w2 => z1
  | w2, z1 => w
  | w2, w => z1
  | w2, w2 => z0

def mul : F4 → F4 → F4
  | z0, _ => z0
  | _, z0 => z0
  | z1, x => x
  | x, z1 => x
  | w, w => w2
  | w, w2 => z1
  | w2, w => z1
  | w2, w2 => w

def inv : F4 → F4
  | z0 => z0
  | z1 => z1
  | w => w2
  | w2 => w

def allList : List F4 := [z0, z1, w, w2]

instance : Fintype F4 where
  elems := ⟨↑allList, by decide⟩
  complete := fun x => by cases x <;> decide

theorem card_eq : Fintype.card F4 = 4 := by decide

instance : Zero F4 := ⟨z0⟩
instance : One F4 := ⟨z1⟩
instance : Add F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩
instance : Neg F4 := ⟨id⟩
instance : Sub F4 := ⟨add⟩
instance : Inv F4 := ⟨inv⟩
instance : Div F4 := ⟨fun a b => mul a (inv b)⟩

instance : SMul ℕ F4 := ⟨fun n x => if n % 2 = 0 then z0 else x⟩
instance : SMul ℤ F4 := ⟨fun n x => if n % 2 = 0 then z0 else x⟩

def powNat : ℕ → F4 → F4
  | 0, _ => z1
  | n + 1, x => mul x (powNat n x)

instance : Pow F4 ℕ := ⟨fun x n => powNat n x⟩

theorem add_assoc_f4 : ∀ a b c : F4, add (add a b) c = add a (add b c) := by decide
theorem add_comm_f4 : ∀ a b : F4, add a b = add b a := by decide
theorem zero_add_f4 : ∀ a : F4, add z0 a = a := by decide
theorem add_zero_f4 : ∀ a : F4, add a z0 = a := by decide
theorem neg_add_cancel_f4 : ∀ a : F4, add a a = z0 := by decide
theorem mul_assoc_f4 : ∀ a b c : F4, mul (mul a b) c = mul a (mul b c) := by decide
theorem mul_comm_f4 : ∀ a b : F4, mul a b = mul b a := by decide
theorem one_mul_f4 : ∀ a : F4, mul z1 a = a := by decide
theorem mul_one_f4 : ∀ a : F4, mul a z1 = a := by decide
theorem zero_mul_f4 : ∀ a : F4, mul z0 a = z0 := by decide
theorem mul_zero_f4 : ∀ a : F4, mul a z0 = z0 := by decide
theorem left_distrib_f4 : ∀ a b c : F4, mul a (add b c) = add (mul a b) (mul a c) := by decide
theorem right_distrib_f4 : ∀ a b c : F4, mul (add a b) c = add (mul a c) (mul b c) := by decide
theorem mul_inv_cancel_f4 : ∀ a : F4, a ≠ z0 → mul a (inv a) = z1 := by decide
theorem inv_zero_f4 : inv z0 = z0 := rfl

theorem nsmul_succ_f4 (n : ℕ) (x : F4) :
    (if (n + 1) % 2 = 0 then z0 else x) = add (if n % 2 = 0 then z0 else x) x := by
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h | h
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1, zero_add_f4]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1, neg_add_cancel_f4]

theorem zsmul_succ_f4 (n : ℕ) (x : F4) :
    (if ((n.succ : ℤ) % 2) = 0 then z0 else x) =
      add (if ((n : ℤ) % 2) = 0 then z0 else x) x := by
  have hmod : (n : ℤ) % 2 = 0 ∨ (n : ℤ) % 2 = 1 := by omega
  rcases hmod with h | h
  · have h1 : (((n : ℤ) + 1) % 2) ≠ 0 := by omega
    rw [Nat.cast_succ]
    simp [h, h1, zero_add_f4]
  · have h1 : (((n : ℤ) + 1) % 2) = 0 := by omega
    rw [Nat.cast_succ]
    simp [h, h1, neg_add_cancel_f4]

theorem zsmul_neg_f4 (n : ℕ) (x : F4) :
    (if (Int.negSucc n % 2) = 0 then z0 else x) =
      (if ((n.succ : ℤ) % 2) = 0 then z0 else x) := by
  have h : (Int.negSucc n % 2 = 0) ↔ ((n.succ : ℤ) % 2 = 0) := by omega
  simp [h]

instance : Field F4 where
  add := add
  add_assoc := add_assoc_f4
  zero := z0
  zero_add := zero_add_f4
  add_zero := add_zero_f4
  nsmul := fun n x => if n % 2 = 0 then z0 else x
  nsmul_zero := fun _ => rfl
  nsmul_succ := nsmul_succ_f4
  neg := id
  sub := add
  sub_eq_add_neg := fun _ _ => rfl
  zsmul := fun n x => if n % 2 = 0 then z0 else x
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := zsmul_succ_f4
  zsmul_neg' := zsmul_neg_f4
  neg_add_cancel := neg_add_cancel_f4
  add_comm := add_comm_f4
  mul := mul
  left_distrib := left_distrib_f4
  right_distrib := right_distrib_f4
  zero_mul := zero_mul_f4
  mul_zero := mul_zero_f4
  mul_assoc := mul_assoc_f4
  one := z1
  one_mul := one_mul_f4
  mul_one := mul_one_f4
  npow := fun n x => powNat n x
  npow_zero := fun _ => rfl
  npow_succ := fun n x => by
    show powNat (n + 1) x = mul (powNat n x) x
    simp [powNat, mul_comm_f4]
  natCast := fun n => if n % 2 = 0 then z0 else z1
  natCast_zero := rfl
  natCast_succ := fun n => by
    change (if (n + 1) % 2 = 0 then z0 else z1) = add (if n % 2 = 0 then z0 else z1) z1
    exact nsmul_succ_f4 n z1
  intCast := fun n => if n % 2 = 0 then z0 else z1
  intCast_ofNat := fun n => by
    change (if ((n : ℤ) % 2) = 0 then z0 else z1) = (if n % 2 = 0 then z0 else z1)
    have h : ((n : ℤ) % 2 = 0) ↔ (n % 2 = 0) := by omega
    simp [h]
  intCast_negSucc := fun n => by
    change (if (Int.negSucc n % 2) = 0 then z0 else z1) = (if (n + 1) % 2 = 0 then z0 else z1)
    have h : (Int.negSucc n % 2 = 0) ↔ ((n + 1) % 2 = 0) := by omega
    simp [h]
  mul_comm := mul_comm_f4
  exists_pair_ne := ⟨z0, z1, by decide⟩
  inv := inv
  div := fun a b => mul a (inv b)
  div_eq_mul_inv := fun _ _ => rfl
  mul_inv_cancel := mul_inv_cancel_f4
  inv_zero := inv_zero_f4
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance : CharP F4 2 where
  cast_eq_zero_iff n := by
    change (if n % 2 = 0 then z0 else z1) = z0 ↔ 2 ∣ n
    constructor
    · intro h
      by_cases hm : n % 2 = 0
      · exact Nat.dvd_of_mod_eq_zero hm
      · simp [hm] at h
    · intro hd
      have hm : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
      simp [hm]

@[simp] theorem add_self (x : F4) : x + x = 0 := by cases x <;> rfl
@[simp] theorem neg_eq (x : F4) : -x = x := rfl
@[simp] theorem sub_eq_add (x y : F4) : x - y = x + y := rfl
@[simp] theorem two_eq_zero : (2 : F4) = 0 := rfl

theorem w_sq : w * w = w2 := rfl
theorem w_cube : w * w * w = 1 := rfl
theorem w_poly : w * w + w + 1 = 0 := rfl
theorem w_add_one : w + 1 = w2 := rfl
theorem one_add_w : 1 + w = w2 := rfl
theorem w2_add_w : w2 + w = 1 := rfl
theorem w2_add_one : w2 + 1 = w := rfl

theorem sum_univ_eq (f : F4 → F4) :
    ∑ x : F4, f x = f z0 + f z1 + f w + f w2 := by
  change (allList.map f).sum = f z0 + f z1 + f w + f w2
  simp [allList, add_assoc]

theorem sum_univ_real (f : F4 → ℝ) :
    ∑ x : F4, f x = f z0 + f z1 + f w + f w2 := by
  change (allList.map f).sum = f z0 + f z1 + f w + f w2
  simp [allList, add_assoc]

theorem sum_one : (∑ _x : F4, (1 : F4)) = 0 := by
  rw [sum_univ_eq]; decide

theorem sum_id : (∑ x : F4, x) = 0 := by
  rw [sum_univ_eq]; decide

theorem sum_sq : (∑ x : F4, x * x) = 0 := by
  rw [sum_univ_eq]; decide

theorem sum_quad (a b c : F4) :
    (∑ x : F4, (a * (x * x) + b * x + c)) = 0 := by
  rw [sum_univ_eq]
  cases a <;> cases b <;> cases c <;> decide

theorem sum_nonzero_id : (z1 : F4) + w + w2 = 0 := by decide

theorem add_right_bijective (t : F4) : Function.Bijective (fun x : F4 => x + t) := by
  refine ⟨fun x y h => ?_, fun y => ⟨y + t, by dsimp only; rw [add_assoc, add_self, add_zero]⟩⟩
  have h2 := congrArg (· + t) h
  simpa [add_assoc] using h2

/-- Equivalence between `Fin 3` and the three nonzero elements `{1, w, w^2}` of `F_4`. -/
def nonzeroEquiv : Fin 3 ≃ { x : F4 // x ≠ 0 } where
  toFun
    | ⟨0, _⟩ => ⟨z1, by decide⟩
    | ⟨1, _⟩ => ⟨w, by decide⟩
    | ⟨2, _⟩ => ⟨w2, by decide⟩
  invFun
    | ⟨z1, _⟩ => ⟨0, by decide⟩
    | ⟨w, _⟩ => ⟨1, by decide⟩
    | ⟨w2, _⟩ => ⟨2, by decide⟩
    | ⟨z0, h⟩ => (h rfl).elim
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | z0 => exact (hx rfl).elim
    | z1 => rfl
    | w => rfl
    | w2 => rfl

/-- The finite set `{1, w, w^2}` of nonzero elements of `F_4`. -/
def nonzeroFinset : Finset F4 := {z1, w, w2}

theorem mem_nonzeroFinset_iff {x : F4} : x ∈ nonzeroFinset ↔ x ≠ 0 := by
  cases x <;> decide

theorem card_nonzeroFinset : nonzeroFinset.card = 3 := by decide

end F4

/-! ### 2. The real vector space `E m` and column translations `rho m t` -/

/-- The ambient `4m`-dimensional space of `m x 4` real matrices with columns indexed by `F_4`. -/
abbrev EMat (m : ℕ) : Type := Fin m → F4 → ℝ

/-- The `3m`-dimensional subspace `E` of `m x 4` real matrices whose four columns sum to zero. -/
def ESub (m : ℕ) : Submodule ℝ (EMat m) where
  carrier := { M | ∀ i : Fin m, ∑ c : F4, M i c = 0 }
  add_mem' {M N} hM hN i := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, hM i, hN i, add_zero]
  zero_mem' i := by simp
  smul_mem' r {M} hM i := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hM i, mul_zero]

/-- The real vector space `E` of Section 4 (dimension `3m`). -/
abbrev E (m : ℕ) : Type := ESub m

/-- Extract the three nonzero columns of a matrix in `E m`, giving `E m ≃ₗ[ℝ] (Fin m → Fin 3 → ℝ)`. -/
def eToGrid (m : ℕ) : E m ≃ₗ[ℝ] (Fin m → Fin 3 → ℝ) where
  toFun v i k := v.1 i (F4.nonzeroEquiv k).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g :=
    ⟨fun i c =>
      match c with
      | F4.z0 => -(g i 0 + g i 1 + g i 2)
      | F4.z1 => g i 0
      | F4.w => g i 1
      | F4.w2 => g i 2,
     fun i => by
       rw [F4.sum_univ_real]
       ring⟩
  left_inv v := by
    apply Subtype.ext
    funext i c
    have hsum : v.1 i F4.z0 + v.1 i F4.z1 + v.1 i F4.w + v.1 i F4.w2 = 0 := by
      have h := v.2 i
      rwa [F4.sum_univ_real] at h
    cases c
    · change -(v.1 i F4.z1 + v.1 i F4.w + v.1 i F4.w2) = v.1 i F4.z0
      linarith
    · rfl
    · rfl
    · rfl
  right_inv g := by
    funext i k
    fin_cases k <;> rfl

/-- Coordinate flattening `Fin m × Fin 3 ≃ Fin (3 * m)`. -/
def tripleCoordEquiv (m : ℕ) : Fin m × Fin 3 ≃ Fin (3 * m) :=
  (Equiv.prodComm (Fin m) (Fin 3)).trans finProdFinEquiv

/-- Explicit linear equivalence `E m ≃ₗ[ℝ] (Fin (3 * m) → ℝ)`. -/
def eCoordEquiv (m : ℕ) : E m ≃ₗ[ℝ] (Fin (3 * m) → ℝ) :=
  (eToGrid m).trans
    { toFun := fun g idx => g ((tripleCoordEquiv m).symm idx).1 ((tripleCoordEquiv m).symm idx).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f i k => f (tripleCoordEquiv m (i, k))
      left_inv := fun g => by
        funext i k
        simp
      right_inv := fun f => by
        funext idx
        simp }

theorem continuous_eCoordEquiv (m : ℕ) : Continuous (eCoordEquiv m) := by
  refine continuous_pi fun idx => ?_
  exact ((continuous_apply (F4.nonzeroEquiv ((tripleCoordEquiv m).symm idx).2).1).comp
    ((continuous_apply ((tripleCoordEquiv m).symm idx).1).comp continuous_subtypeVal))

theorem continuous_eCoordEquiv_symm (m : ℕ) : Continuous (eCoordEquiv m).symm := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun c => ?_) _
  cases c
  · show Continuous fun f : Fin (3 * m) → ℝ =>
      -(f (tripleCoordEquiv m (i, 0)) + f (tripleCoordEquiv m (i, 1)) +
        f (tripleCoordEquiv m (i, 2)))
    exact (((continuous_apply (tripleCoordEquiv m (i, 0))).add
      (continuous_apply (tripleCoordEquiv m (i, 1)))).add
      (continuous_apply (tripleCoordEquiv m (i, 2)))).neg
  · exact continuous_apply (tripleCoordEquiv m (i, 0))
  · exact continuous_apply (tripleCoordEquiv m (i, 1))
  · exact continuous_apply (tripleCoordEquiv m (i, 2))

/-- Homeomorphism between `E m` and `Fin (3 * m) → ℝ`. -/
def eCoordHomeomorph (m : ℕ) : E m ≃ₜ (Fin (3 * m) → ℝ) where
  toEquiv := (eCoordEquiv m).toEquiv
  continuous_toFun := continuous_eCoordEquiv m
  continuous_invFun := continuous_eCoordEquiv_symm m

theorem finrank_E (m : ℕ) : Module.finrank ℝ (E m) = 3 * m := by
  rw [(eCoordEquiv m).finrank_eq, Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin (3 * m))),
    Fintype.card_fin]

/-- Column-translation linear equivalence `ρ_t : E m ≃ₗ[ℝ] E m` for `t ∈ F_4`. -/
def rho (m : ℕ) (t : F4) : E m ≃ₗ[ℝ] E m where
  toFun v :=
    ⟨fun i c => v.1 i (c + t), fun i => by
      have hbij := F4.add_right_bijective t
      rw [Fintype.sum_bijective (fun c => c + t) hbij _ _ (fun _ => rfl)]
      exact v.2 i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨fun i c => v.1 i (c + t), fun i => by
      have hbij := F4.add_right_bijective t
      rw [Fintype.sum_bijective (fun c => c + t) hbij _ _ (fun _ => rfl)]
      exact v.2 i⟩
  left_inv v := by
    apply Subtype.ext
    funext i c
    show v.1 i (c + t + t) = v.1 i c
    rw [add_assoc, F4.add_self, add_zero]
  right_inv v := by
    apply Subtype.ext
    funext i c
    show v.1 i (c + t + t) = v.1 i c
    rw [add_assoc, F4.add_self, add_zero]

@[simp] theorem rho_apply (m : ℕ) (t : F4) (v : E m) (i : Fin m) (c : F4) :
    (rho m t v).1 i c = v.1 i (c + t) := rfl

@[simp] theorem rho_zero (m : ℕ) (v : E m) : rho m 0 v = v := by
  apply Subtype.ext; funext i c; simp

theorem rho_add (m : ℕ) (s t : F4) (v : E m) : rho m s (rho m t v) = rho m (s + t) v := by
  apply Subtype.ext; funext i c
  simp only [rho_apply]
  rw [show c + s + t = c + (s + t) by abel]

theorem rho_invol (m : ℕ) (t : F4) (v : E m) : rho m t (rho m t v) = v := by
  rw [rho_add, F4.add_self, rho_zero]

theorem continuous_rho (m : ℕ) (t : F4) : Continuous (rho m t) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun c => ?_) _
  exact (continuous_apply (c + t)).comp ((continuous_apply i).comp continuous_subtypeVal)

/-! ### 3. Lifting point configurations into `E (d + 1)` and rooted words -/

/-- Homogeneous lift `(1, x) ∈ ℝ^{d + 1}` of a point `x ∈ ℝ^d`. -/
def homPt {d : ℕ} (x : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons (1 : ℝ) x

/-- Standard zero-sum column vector `v_0 = e_0 - (1/4) 1` on `F_4`. -/
noncomputable def vZero (c : F4) : ℝ :=
  if c = 0 then (3 : ℝ) / 4 else -(1 : ℝ) / 4

theorem sum_vZero : ∑ c : F4, vZero c = 0 := by
  rw [F4.sum_univ_real]
  have hz0 : (F4.z0 = 0) := rfl
  have hz1 : (F4.z1 ≠ 0) := by decide
  have hw : (F4.w ≠ 0) := by decide
  have hw2 : (F4.w2 ≠ 0) := by decide
  simp only [vZero, hz0, hz1, hw, hw2, ↓reduceIte]
  norm_num

theorem vZero_add (c t : F4) :
    vZero (c + t) = if c = t then (3 : ℝ) / 4 else -(1 : ℝ) / 4 := by
  have hiff : c + t = 0 ↔ c = t := by
    cases c <;> cases t <;> decide
  simp only [vZero, hiff]

/-- Lift a single point `x ∈ ℝ^d` to `u_{x, 0} = (1, x) ⊗ v_0 ∈ E (d + 1)`. -/
noncomputable def liftPoint {d : ℕ} (x : Fin d → ℝ) : E (d + 1) :=
  ⟨fun i c => homPt x i * vZero c, fun i => by
    rw [← Finset.mul_sum, sum_vZero, mul_zero]⟩

/-- Lift a configuration of `3(d + 1) + 1` points in `ℝ^d` to an array in `E (d + 1)`. -/
noncomputable def liftConfig {d : ℕ} (a : Fin (3 * (d + 1) + 1) → (Fin d → ℝ)) :
    Fin (3 * (d + 1) + 1) → E (d + 1) :=
  fun j => liftPoint (a j)

/-- Extend a rooted word `c : Fin n → F_4` to `Fin (n + 1) → F_4` with root label `c_0 = 0`. -/
def rootExt {n : ℕ} (c : Fin n → F4) : Fin (n + 1) → F4 :=
  Fin.cons (0 : F4) c

@[simp] theorem rootExt_zero {n : ℕ} (c : Fin n → F4) : rootExt c 0 = 0 := rfl
@[simp] theorem rootExt_succ {n : ℕ} (c : Fin n → F4) (j : Fin n) :
    rootExt c j.succ = c j := rfl

/-- Rooted word `c` qualifies for array `u : Fin (3m + 1) → E m` iff `0 ∈ conv { ρ_{c_j} u_j }`. -/
def Qualifies {m : ℕ} (u : Fin (3 * m + 1) → E m) (c : Fin (3 * m) → F4) : Prop :=
  (0 : E m) ∈ convexHull ℝ (Set.range (fun j : Fin (3 * m + 1) => rho m (rootExt c j) (u j)))

/-- The `F_4`-valued indicator `h_u(c) ∈ {0, 1} ⊂ F_4` of Section 4. -/
noncomputable def hInd {m : ℕ} (u : Fin (3 * m + 1) → E m) (c : Fin (3 * m) → F4) : F4 := by
  classical
  exact if Qualifies u c then 1 else 0

/-- The finite set of all qualifying rooted words for array `u`. -/
noncomputable def qualifyingWords {m : ℕ} (u : Fin (3 * m + 1) → E m) :
    Finset (Fin (3 * m) → F4) := by
  classical
  exact Finset.univ.filter (fun c => Qualifies u c)

theorem mem_qualifyingWords_iff {m : ℕ} {u : Fin (3 * m + 1) → E m} {c : Fin (3 * m) → F4} :
    c ∈ qualifyingWords u ↔ Qualifies u c := by
  classical
  simp [qualifyingWords]

/-! ### 4. Equivalence between qualifying rooted words and Tverberg 4-partitions -/

/-- Color fiber `{ j | rootExt c j = x }` of a rooted word `c`. -/
def colorFiber {n : ℕ} (c : Fin n → F4) (x : F4) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun j => rootExt c j = x)

/-- Unordered partition induced by the four color fibers of a rooted word `c`. -/
def wordPartition {n : ℕ} (c : Fin n → F4) : Finset (Finset (Fin (n + 1))) :=
  Finset.univ.image (colorFiber c)

theorem mem_colorFiber_iff {n : ℕ} {c : Fin n → F4} {x : F4} {j : Fin (n + 1)} :
    j ∈ colorFiber c x ↔ rootExt c j = x := by
  simp [colorFiber]

theorem zero_mem_colorFiber_zero {n : ℕ} (c : Fin n → F4) :
    (0 : Fin (n + 1)) ∈ colorFiber c 0 := by
  simp [colorFiber]

theorem pairwiseDisjoint_colorFiber {n : ℕ} (c : Fin n → F4) :
    ∀ x y : F4, x ≠ y → Disjoint (colorFiber c x) (colorFiber c y) := by
  intro x y hxy
  rw [Finset.disjoint_left]
  intro j hjx hjy
  rw [mem_colorFiber_iff] at hjx hjy
  exact hxy (hjx.symm.trans hjy)

theorem biUnion_colorFiber {n : ℕ} (c : Fin n → F4) :
    (Finset.univ : Finset F4).biUnion (colorFiber c) = Finset.univ := by
  ext j
  simp [colorFiber]

theorem isPartitionInto_wordPartition_iff {n : ℕ} (c : Fin n → F4) :
    IsPartitionInto 4 (wordPartition c) ↔ ∀ x : F4, (colorFiber c x).Nonempty := by
  constructor
  · intro hP x
    exact hP.2.1 (colorFiber c x) (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  · intro hne
    have hinj : Function.Injective (colorFiber c) := by
      intro x y hxy
      by_contra hne_xy
      rcases hne x with ⟨j, hj⟩
      have hdisj := pairwiseDisjoint_colorFiber c x y hne_xy
      exact Finset.disjoint_left.mp hdisj hj (hxy ▸ hj)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [wordPartition, Finset.card_image_of_injective _ hinj, Finset.card_univ, F4.card_eq]
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨x, _, rfl⟩
      exact hne x
    · intro S hS T hT hST
      rcases Finset.mem_image.mp hS with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hT with ⟨y, _, rfl⟩
      have hxy : x ≠ y := fun h => hST (congrArg (colorFiber c) h)
      exact pairwiseDisjoint_colorFiber c x y hxy
    · ext j
      simp [wordPartition, colorFiber]

/-- Core equivalence of Section 4: `0 ∈ conv { ρ_{c_j} (liftConfig a j) }` holds if and only if
all four color fibers of `c` are nonempty and form a `4`-part Tverberg partition of `a`. -/
theorem qualifies_liftConfig_iff {d : ℕ} (a : Fin (3 * (d + 1) + 1) → (Fin d → ℝ))
    (c : Fin (3 * (d + 1)) → F4) :
    Qualifies (liftConfig a) c ↔
      (∀ x : F4, (colorFiber c x).Nonempty) ∧ IsTverbergPartition 4 a (wordPartition c) := by
  constructor
  · intro hq
    rw [Qualifies, mem_convexHull_range_iff_exists_weights] at hq
    rcases hq with ⟨w, hw_nonneg, hw_sum, hzero⟩
    -- Compute the column sums S(i, x) = ∑_{j ∈ colorFiber c x} w j * homPt (a j) i
    let S : Fin (d + 1) → F4 → ℝ := fun i x => ∑ j ∈ colorFiber c x, w j * homPt (a j) i
    have hS_total : ∀ i : Fin (d + 1), ∑ x : F4, S i x = ∑ j, w j * homPt (a j) i := by
      intro i
      rw [← Finset.sum_biUnion]
      · rw [biUnion_colorFiber c]
      · intro x _ y _ hxy
        exact pairwiseDisjoint_colorFiber c x y hxy
    have hS_eq : ∀ i : Fin (d + 1), ∀ x : F4, S i x = (1 / 4 : ℝ) * ∑ j, w j * homPt (a j) i := by
      intro i x
      have hcomp : (∑ j : Fin (3 * (d + 1) + 1),
          w j • rho (d + 1) (rootExt c j) (liftConfig a j)).1 i x = 0 := by
        rw [hzero]; rfl
      have hsum_val :
          (∑ j : Fin (3 * (d + 1) + 1),
            w j • rho (d + 1) (rootExt c j) (liftConfig a j)).1 i x =
          ∑ j : Fin (3 * (d + 1) + 1),
            w j * (homPt (a j) i * (if x = rootExt c j then (3 : ℝ) / 4 else -(1 : ℝ) / 4)) := by
        have hcoe : ∀ (s : Finset (Fin (3 * (d + 1) + 1))) (f : Fin (3 * (d + 1) + 1) → E (d + 1)),
            (∑ j ∈ s, f j).1 i x = ∑ j ∈ s, (f j).1 i x := by
          intro s f
          induction s using Finset.cons_induction with
          | empty => simp
          | cons b s hb _ => simp
        rw [hcoe]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, rho_apply, liftConfig, liftPoint,
          vZero_add]
      rw [hsum_val] at hcomp
      have hrewrite :
          ∀ j : Fin (3 * (d + 1) + 1),
            w j * (homPt (a j) i * (if x = rootExt c j then (3 : ℝ) / 4 else -(1 : ℝ) / 4)) =
            (if rootExt c j = x then w j * homPt (a j) i else 0) -
              (1 / 4 : ℝ) * (w j * homPt (a j) i) := by
        intro j
        by_cases hj : rootExt c j = x
        · simp [hj]; ring
        · have hj' : x ≠ rootExt c j := Ne.symm hj
          simp [hj, hj']; ring
      simp_rw [hrewrite] at hcomp
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hcomp
      have hfilt : (∑ j : Fin (3 * (d + 1) + 1),
          if rootExt c j = x then w j * homPt (a j) i else 0) = S i x := by
        rw [← Finset.sum_filter]; rfl
      rw [hfilt] at hcomp
      linarith
    have hS0 : ∀ x : F4, S 0 x = 1 / 4 := by
      intro x
      rw [hS_eq 0 x]
      have h1 : ∀ j, w j * homPt (a j) 0 = w j := fun j => by simp [homPt]
      simp_rw [h1, hw_sum]
      ring
    have hne : ∀ x : F4, (colorFiber c x).Nonempty := by
      intro x
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : S 0 x = 0 := by simp [S, hempty]
      linarith [hS0 x]
    refine ⟨hne, (isPartitionInto_wordPartition_iff c).mpr hne, ?_⟩
    -- Common Tverberg point q_k = ∑_j w_j * (a j k)
    refine ⟨fun k => ∑ j, w j * a j k, ?_⟩
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨x, _, rfl⟩
    rw [mem_convexHull_image_iff_exists_weights]
    refine ⟨fun j => 4 * w j, fun j _ => by linarith [hw_nonneg j], ?_, ?_⟩
    · calc
        ∑ j ∈ colorFiber c x, 4 * w j
          = 4 * ∑ j ∈ colorFiber c x, w j * homPt (a j) 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by simp [homPt]
        _ = 4 * S 0 x := rfl
        _ = 1 := by rw [hS0 x]; ring
    · funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc
        ∑ j ∈ colorFiber c x, 4 * w j * a j k
          = 4 * ∑ j ∈ colorFiber c x, w j * homPt (a j) k.succ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by simp [homPt]; ring
        _ = 4 * S k.succ x := rfl
        _ = 4 * ((1 / 4 : ℝ) * ∑ j, w j * homPt (a j) k.succ) := by rw [hS_eq k.succ x]
        _ = ∑ j, w j * a j k := by
              have h1 : ∀ j, homPt (a j) k.succ = a j k := fun j => rfl
              simp_rw [h1]
              ring
  · rintro ⟨hne, _, q, hq⟩
    have hex : ∀ x : F4, ∃ wx : Fin (3 * (d + 1) + 1) → ℝ,
        (∀ j ∈ colorFiber c x, 0 ≤ wx j) ∧
        (∑ j ∈ colorFiber c x, wx j = 1) ∧
        (∑ j ∈ colorFiber c x, wx j • a j = q) := by
      intro x
      have hqx := hq (colorFiber c x) (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      exact (mem_convexHull_image_iff_exists_weights _ _ _).mp hqx
    choose wx hwx_nonneg hwx_sum hwx_center using hex
    rw [Qualifies, mem_convexHull_range_iff_exists_weights]
    refine ⟨fun j => (1 / 4 : ℝ) * wx (rootExt c j) j, ?_, ?_, ?_⟩
    · intro j
      have hj : j ∈ colorFiber c (rootExt c j) := by simp [colorFiber]
      linarith [hwx_nonneg (rootExt c j) j hj]
    · have hpart : ∑ j : Fin (3 * (d + 1) + 1), (1 / 4 : ℝ) * wx (rootExt c j) j =
          ∑ x : F4, ∑ j ∈ colorFiber c x, (1 / 4 : ℝ) * wx (rootExt c j) j := by
        rw [← Finset.sum_biUnion]
        · rw [biUnion_colorFiber c]
        · intro x _ y _ hxy
          exact pairwiseDisjoint_colorFiber c x y hxy
      rw [hpart]
      have hinner : ∀ x : F4,
          ∑ j ∈ colorFiber c x, (1 / 4 : ℝ) * wx (rootExt c j) j = (1 / 4 : ℝ) := by
        intro x
        calc
          ∑ j ∈ colorFiber c x, (1 / 4 : ℝ) * wx (rootExt c j) j
            = (1 / 4 : ℝ) * ∑ j ∈ colorFiber c x, wx x j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j hj => by
                  rw [mem_colorFiber_iff.mp hj]
          _ = 1 / 4 := by rw [hwx_sum x, mul_one]
      simp_rw [hinner]
      rw [F4.sum_univ_real]
      norm_num
    · apply Subtype.ext
      funext i x
      have hcoe : ∀ (s : Finset (Fin (3 * (d + 1) + 1))) (f : Fin (3 * (d + 1) + 1) → E (d + 1)),
          (∑ j ∈ s, f j).1 i x = ∑ j ∈ s, (f j).1 i x := by
        intro s f
        induction s using Finset.cons_induction with
        | empty => simp
        | cons b s hb _ => simp
      rw [hcoe]
      have hpart : ∑ j : Fin (3 * (d + 1) + 1),
            (((1 / 4 : ℝ) * wx (rootExt c j) j) •
              rho (d + 1) (rootExt c j) (liftConfig a j)).1 i x =
          ∑ y : F4, ∑ j ∈ colorFiber c y,
            (((1 / 4 : ℝ) * wx (rootExt c j) j) •
              rho (d + 1) (rootExt c j) (liftConfig a j)).1 i x := by
        rw [← Finset.sum_biUnion]
        · rw [biUnion_colorFiber c]
        · intro y1 _ y2 _ hne12
          exact pairwiseDisjoint_colorFiber c y1 y2 hne12
      rw [hpart]
      have hhom_sum : ∀ y : F4,
          ∑ j ∈ colorFiber c y, wx y j * homPt (a j) i = homPt q i := by
        intro y
        refine Fin.cases ?_ ?_ i
        · simp only [homPt, Fin.cons_zero, mul_one]
          exact hwx_sum y
        · intro k
          simp only [homPt, Fin.cons_succ]
          have hk := congrFun (hwx_center y) k
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
      have hinner : ∀ y : F4,
          ∑ j ∈ colorFiber c y,
            (((1 / 4 : ℝ) * wx (rootExt c j) j) •
              rho (d + 1) (rootExt c j) (liftConfig a j)).1 i x =
          (1 / 4 : ℝ) * vZero (x + y) * homPt q i := by
        intro y
        calc
          ∑ j ∈ colorFiber c y,
              (((1 / 4 : ℝ) * wx (rootExt c j) j) •
                rho (d + 1) (rootExt c j) (liftConfig a j)).1 i x
            = ∑ j ∈ colorFiber c y,
                (1 / 4 : ℝ) * vZero (x + y) * (wx y j * homPt (a j) i) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjy : rootExt c j = y := mem_colorFiber_iff.mp hj
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, rho_apply, liftConfig,
                liftPoint, hjy]
              ring
          _ = (1 / 4 : ℝ) * vZero (x + y) * ∑ j ∈ colorFiber c y, wx y j * homPt (a j) i := by
              rw [← Finset.mul_sum]
          _ = (1 / 4 : ℝ) * vZero (x + y) * homPt q i := by rw [hhom_sum y]
      simp_rw [hinner]
      have hfac : (∑ y : F4, (1 / 4 : ℝ) * vZero (x + y) * homPt q i) =
          (1 / 4 : ℝ) * homPt q i * ∑ y : F4, vZero (y + x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by rw [add_comm x y]; ring
      rw [hfac]
      have hzero_sum : ∑ y : F4, vZero (y + x) = 0 := by
        have hbij := F4.add_right_bijective x
        rw [Fintype.sum_bijective (fun y => y + x) hbij _ _ (fun _ => rfl)]
        exact sum_vZero
      rw [hzero_sum, mul_zero]
      rfl

/-- Every unordered `4`-part partition of `Fin (n + 1)` corresponds to exactly `6` rooted words. -/
theorem card_wordPartition_fiber {n : ℕ} {P : Finset (Finset (Fin (n + 1)))}
    (hP : IsPartitionInto 4 P) :
    (Finset.univ.filter (fun c : Fin n → F4 => wordPartition c = P)).card = 6 := by
  classical
  -- Identify the unique part P0 ∈ P containing 0.
  have h0_mem : (0 : Fin (n + 1)) ∈ P.biUnion id := by rw [hP.2.2.2]; exact Finset.mem_univ 0
  rcases Finset.mem_biUnion.mp h0_mem with ⟨P0, hP0_mem, h0_in_P0⟩
  have hP0_unique : ∀ S ∈ P, (0 : Fin (n + 1)) ∈ S → S = P0 := by
    intro S hS h0S
    by_contra hne
    exact Finset.disjoint_left.mp (hP.2.2.1 hS hP0_mem hne) h0S h0_in_P0
  -- The remaining 3 parts have cardinality 3, hence admit a bijection `e0 : Fin 3 ≃ P.erase P0`.
  have hcard_erase : (P.erase P0).card = 3 := by
    rw [Finset.card_erase_of_mem hP0_mem, hP.1]
  have hcard_sub : Fintype.card { S : Finset (Fin (n + 1)) // S ∈ P.erase P0 } = 3 := by
    rw [Fintype.card_coe, hcard_erase]
  let e0 : { x : F4 // x ≠ 0 } ≃ { S : Finset (Fin (n + 1)) // S ∈ P.erase P0 } :=
    F4.nonzeroEquiv.symm.trans (Fintype.equivFinOfCardEq hcard_sub).symm
  -- Biject permutations `σ : Equiv.Perm { x : F4 // x ≠ 0 }` with rooted words mapping to `P`.
  let mkWord : Equiv.Perm { x : F4 // x ≠ 0 } → (Fin n → F4) := fun σ j =>
    if h0 : j.succ ∈ P0 then 0
    else
      let hmem : j.succ ∈ P.biUnion id := by rw [hP.2.2.2]; exact Finset.mem_univ _
      let S := (Finset.mem_biUnion.mp hmem).choose
      let hSP : S ∈ P := (Finset.mem_biUnion.mp hmem).choose_spec.1
      let hjS : j.succ ∈ S := (Finset.mem_biUnion.mp hmem).choose_spec.2
      have hSne : S ≠ P0 := fun h => h0 (h ▸ hjS)
      (σ.symm (e0.symm ⟨S, Finset.mem_erase.mpr ⟨hSne, hSP⟩⟩)).1
  have hmkWord_fiber : ∀ (σ : Equiv.Perm { x : F4 // x ≠ 0 }) (x : F4),
      colorFiber (mkWord σ) x =
        if hx : x = 0 then P0 else (e0 (σ ⟨x, hx⟩)).1 := by
    intro σ x
    ext j
    simp only [mem_colorFiber_iff]
    refine Fin.cases ?_ ?_ j
    · simp only [rootExt_zero]
      split_ifs with hx
      · subst hx; simpa using h0_in_P0
      · refine ⟨fun h => (hx h.symm).elim, fun h0_in => ?_⟩
        have hmem_erase := (e0 (σ ⟨x, hx⟩)).2
        have hne := (Finset.mem_erase.mp hmem_erase).1
        have hSP := (Finset.mem_erase.mp hmem_erase).2
        exact (hne (hP0_unique _ hSP h0_in)).elim
    · intro k
      simp only [rootExt_succ]
      by_cases hk0 : k.succ ∈ P0
      · have hval : mkWord σ k = 0 := by simp [mkWord, hk0]
        rw [hval]
        split_ifs with hx
        · subst hx; simp [hk0]
        · refine ⟨fun h => (hx h.symm).elim, fun hkS => ?_⟩
          have hmem_erase := (e0 (σ ⟨x, hx⟩)).2
          have hne := (Finset.mem_erase.mp hmem_erase).1
          have hSP := (Finset.mem_erase.mp hmem_erase).2
          exact (Finset.disjoint_left.mp (hP.2.2.1 hSP hP0_mem hne) hkS hk0).elim
      · have hmem : k.succ ∈ P.biUnion id := by rw [hP.2.2.2]; exact Finset.mem_univ _
        let S := (Finset.mem_biUnion.mp hmem).choose
        have hSP : S ∈ P := (Finset.mem_biUnion.mp hmem).choose_spec.1
        have hkS : k.succ ∈ S := (Finset.mem_biUnion.mp hmem).choose_spec.2
        have hSne : S ≠ P0 := fun h => hk0 (h ▸ hkS)
        have hval : mkWord σ k = (σ.symm (e0.symm ⟨S, Finset.mem_erase.mpr ⟨hSne, hSP⟩⟩)).1 := by
          simp [mkWord, hk0, S]
        rw [hval]
        split_ifs with hx
        · subst hx
          have hne0 := (σ.symm (e0.symm ⟨S, Finset.mem_erase.mpr ⟨hSne, hSP⟩⟩)).2
          simp [hne0, hk0]
        · constructor
          · intro heq
            have hsub : σ.symm (e0.symm ⟨S, Finset.mem_erase.mpr ⟨hSne, hSP⟩⟩) = ⟨x, hx⟩ :=
              Subtype.ext heq
            have hS_eq : (⟨S, Finset.mem_erase.mpr ⟨hSne, hSP⟩⟩ :
                { T : Finset (Fin (n + 1)) // T ∈ P.erase P0 }) = e0 (σ ⟨x, hx⟩) := by
              rw [← hsub, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            have hS_eq' : S = (e0 (σ ⟨x, hx⟩)).1 := congrArg Subtype.val hS_eq
            rwa [← hS_eq']
          · intro hkT
            have hTP : (e0 (σ ⟨x, hx⟩)).1 ∈ P := (Finset.mem_erase.mp (e0 (σ ⟨x, hx⟩)).2).2
            have hST : S = (e0 (σ ⟨x, hx⟩)).1 := by
              by_contra hneST
              exact Finset.disjoint_left.mp (hP.2.2.1 hSP hTP hneST) hkS hkT
            have hsub : (⟨S, Finset.mem_erase.mpr ⟨hSne, hSP⟩⟩ :
                { T : Finset (Fin (n + 1)) // T ∈ P.erase P0 }) = e0 (σ ⟨x, hx⟩) :=
              Subtype.ext hST
            rw [hsub, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hmkWord_mem : ∀ σ, wordPartition (mkWord σ) = P := by
    intro σ
    ext S
    rw [wordPartition, Finset.mem_image]
    constructor
    · rintro ⟨x, _, rfl⟩
      rw [hmkWord_fiber σ x]
      split_ifs with hx
      · exact hP0_mem
      · exact (Finset.mem_erase.mp (e0 (σ ⟨x, hx⟩)).2).2
    · intro hSP
      by_cases hS0 : S = P0
      · subst hS0
        refine ⟨0, Finset.mem_univ _, ?_⟩
        rw [hmkWord_fiber σ 0]; simp
      · let y : { x : F4 // x ≠ 0 } := σ.symm (e0.symm ⟨S, Finset.mem_erase.mpr ⟨hS0, hSP⟩⟩)
        refine ⟨y.1, Finset.mem_univ _, ?_⟩
        rw [hmkWord_fiber σ y.1]
        have hy : y.1 ≠ 0 := y.2
        simp only [hy, ↓reduceDIte]
        change (e0 (σ y)).1 = S
        simp [y]
  have hmkWord_inj : Function.Injective mkWord := by
    intro σ1 σ2 heq
    ext ⟨x, hx⟩
    have hfib : colorFiber (mkWord σ1) x = colorFiber (mkWord σ2) x := by rw [heq]
    rw [hmkWord_fiber σ1 x, hmkWord_fiber σ2 x] at hfib
    simp only [hx, ↓reduceDIte] at hfib
    have hsub : e0 (σ1 ⟨x, hx⟩) = e0 (σ2 ⟨x, hx⟩) := Subtype.ext hfib
    exact congrArg Subtype.val (e0.injective hsub)
  have hmkWord_surj : ∀ c ∈ Finset.univ.filter (fun c : Fin n → F4 => wordPartition c = P),
      ∃ σ, mkWord σ = c := by
    intro c hc
    have hcP : wordPartition c = P := (Finset.mem_filter.mp hc).2
    have hne : ∀ x : F4, (colorFiber c x).Nonempty :=
      (isPartitionInto_wordPartition_iff c).mp (hcP ▸ hP)
    have hcf0 : colorFiber c 0 = P0 := by
      have hmem : colorFiber c 0 ∈ P := hcP ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      exact hP0_unique _ hmem (zero_mem_colorFiber_zero c)
    have hcf_erase : ∀ x : { x : F4 // x ≠ 0 }, colorFiber c x.1 ∈ P.erase P0 := by
      intro x
      refine Finset.mem_erase.mpr ⟨?_, hcP ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x.1)⟩
      intro heq
      have hdisj := pairwiseDisjoint_colorFiber c x.1 0 x.2
      rw [heq, hcf0] at hdisj
      rcases hne 0 with ⟨j, hj⟩
      rw [hcf0] at hj
      exact Finset.disjoint_left.mp hdisj hj hj
    let f : { x : F4 // x ≠ 0 } → { x : F4 // x ≠ 0 } :=
      fun x => e0.symm ⟨colorFiber c x.1, hcf_erase x⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hsub : (⟨colorFiber c x.1, hcf_erase x⟩ :
          { T : Finset (Fin (n + 1)) // T ∈ P.erase P0 }) =
          ⟨colorFiber c y.1, hcf_erase y⟩ := e0.symm.injective hxy
      have hfib : colorFiber c x.1 = colorFiber c y.1 := congrArg Subtype.val hsub
      apply Subtype.ext
      by_contra hne_xy
      rcases hne x.1 with ⟨j, hj⟩
      exact Finset.disjoint_left.mp (pairwiseDisjoint_colorFiber c x.1 y.1 hne_xy) hj (hfib ▸ hj)
    let σ : Equiv.Perm { x : F4 // x ≠ 0 } := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, ?_⟩
    funext k
    have hk_in : k.succ ∈ colorFiber c (c k) := by simp [colorFiber]
    by_cases hck : c k = 0
    · have hk_eq : colorFiber (mkWord σ) 0 = colorFiber c 0 := by
        rw [hmkWord_fiber σ 0]; simp [hcf0]
      have hk_in' : k.succ ∈ colorFiber (mkWord σ) 0 := by
        rw [hk_eq, ← hck]; exact hk_in
      have hmk := mem_colorFiber_iff.mp hk_in'
      simpa [hck] using hmk
    · have hfib_eq : colorFiber (mkWord σ) (c k) = colorFiber c (c k) := by
        rw [hmkWord_fiber σ (c k)]
        simp only [hck, ↓reduceDIte]
        change (e0 (f ⟨c k, hck⟩)).1 = colorFiber c (c k)
        simp [f]
      have hk_in' : k.succ ∈ colorFiber (mkWord σ) (c k) := hfib_eq.symm ▸ hk_in
      exact mem_colorFiber_iff.mp hk_in'
  -- Transfer cardinality from `Equiv.Perm { x : F4 // x ≠ 0 }` (which has card 3! = 6).
  have hset_eq : Finset.univ.filter (fun c : Fin n → F4 => wordPartition c = P) =
      Finset.univ.image mkWord := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hc
      rcases hmkWord_surj c (by simp [hc]) with ⟨σ, rfl⟩
      exact ⟨σ, rfl⟩
    · rintro ⟨σ, rfl⟩
      exact hmkWord_mem σ
  rw [hset_eq, Finset.card_image_of_injective _ hmkWord_inj, Finset.card_univ]
  have hcard_nz : Fintype.card { x : F4 // x ≠ 0 } = 3 := by
    rw [← Fintype.card_congr F4.nonzeroEquiv, Fintype.card_fin]
  rw [Fintype.card_perm, hcard_nz]
  decide

/-- Exact `6`-to-`1` count identity of Section 4:
`|{ c ∈ F_4^{3(d+1)} : h_{u_a}(c) = 1 }| = 6 * tverbergCount 4 a`. -/
theorem card_qualifyingWords_liftConfig {d : ℕ}
    (a : Fin (3 * (d + 1) + 1) → (Fin d → ℝ)) :
    (qualifyingWords (liftConfig a)).card = 6 * tverbergCount 4 a := by
  classical
  have hmaps : ∀ c ∈ qualifyingWords (liftConfig a), wordPartition c ∈ tverbergPartitions 4 a := by
    intro c hc
    rw [mem_tverbergPartitions_iff]
    exact ((qualifies_liftConfig_iff a c).mp (mem_qualifyingWords_iff.mp hc)).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ P ∈ tverbergPartitions 4 a,
      ((qualifyingWords (liftConfig a)).filter (fun c => wordPartition c = P)).card = 6 := by
    intro P hP
    have hPTv : IsTverbergPartition 4 a P := mem_tverbergPartitions_iff.mp hP
    have hfilt_eq :
        (qualifyingWords (liftConfig a)).filter (fun c => wordPartition c = P) =
        Finset.univ.filter (fun c => wordPartition c = P) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_qualifyingWords_iff,
        and_iff_right_iff_imp]
      intro hcP
      rw [qualifies_liftConfig_iff]
      refine ⟨(isPartitionInto_wordPartition_iff c).mp (hcP ▸ hPTv.1), hcP ▸ hPTv⟩
    rw [hfilt_eq]
    exact card_wordPartition_fiber hPTv.1
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

end SierksmaTv42
