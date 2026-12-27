module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MoretoPicky.Defs

/-!
# Construction of the Solvable Family `G_m`, Sylow 2-Subgroups, Pickiness, and Normalizer

This module constructs for every `m : ℕ`:
- `Q8 := QuaternionGroup 2` with explicit symplectic action on `ZMod 3 × ZMod 3`,
- the extraspecial Heisenberg group `Heisenberg m` (`E_m`) of order `3^(2m+1)`,
- the single-factor group `FactorT m := Heisenberg m ⋊[heisAct m] Q8` of order `8 * 3^(2m+1)`
  and its Sylow normalizer `FactorB := Multiplicative (ZMod 3) × Q8` of order `24`,
- the cyclic 3-wreath product `Wreath3 J := (ZMod 3 → J) ⋊[rotAct J] C3`,
- `GroupG m := Wreath3 (FactorT m)` of order `3 * (8 * 3^(2m+1))^3` and
  `GroupH := Wreath3 FactorB` of order `41472`.

We prove:
1. `Group.IsSolvable (GroupG m)` and `groupG_non_isomorphic` (pairwise non-isomorphic).
2. `sylowP m : Sylow 2 (GroupG m)` with underlying subgroup `Q8^3` of order `512` and odd index
   `3^(6m+4)`, and `sylowP_not_normal` for `0 < m`.
3. `witnessSubG_isPicky`: each of `(z, z, i)`, `(z, z, j)`, `(z, z, k)` is a picky 2-element
   lying in `sylowP m` alone among all Sylow 2-subgroups of `GroupG m`.
4. `normalizerPEquiv m : sylowNormalizer (sylowP m) ≃* GroupH` matching the lifted witness sets
   `witnessSubG m Y` and `witnessSubH Y` identically.
-/

@[expose] public section

namespace MoretoPicky

/-! ### 1. The Quaternion Group `Q8` and Its Symplectic Action on `𝔽_3^2` -/

/-- The quaternion group `Q_8` of order 8. -/
abbrev Q8 := QuaternionGroup 2

/-- The unique central involution `z = -1` in `Q_8`. -/
def qz : Q8 := QuaternionGroup.a 2

/-- Generator `i` of `Q_8`. -/
def qi : Q8 := QuaternionGroup.a 1

/-- Generator `j` of `Q_8`. -/
def qj : Q8 := QuaternionGroup.xa 0

/-- Element `k = i * j` of `Q_8`. -/
def qk : Q8 := QuaternionGroup.xa 3

theorem card_Q8 : Fintype.card Q8 = 8 := by decide

theorem qi_mul_qj : qi * qj = qk := by decide
theorem qj_mul_qi : qj * qi = qz * qk := by decide
theorem qi_sq : qi * qi = qz := by decide
theorem qj_sq : qj * qj = qz := by decide
theorem qk_sq : qk * qk = qz := by decide
theorem qz_sq : qz * qz = 1 := by decide
theorem qz_ne_one : qz ≠ 1 := by decide
theorem qi_ne_one : qi ≠ 1 := by decide
theorem qj_ne_one : qj ≠ 1 := by decide
theorem qk_ne_one : qk ≠ 1 := by decide

/-- Abelianization map `Q_8 → C_2 × C_2` with central kernel `{1, z}`. -/
def q8AbHom : Q8 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun
    | QuaternionGroup.a r => Multiplicative.ofAdd (⟨r.val % 2, Nat.mod_lt _ (by decide)⟩, 0)
    | QuaternionGroup.xa r => Multiplicative.ofAdd (⟨r.val % 2, Nat.mod_lt _ (by decide)⟩, 1)
  map_one' := by decide
  map_mul' := by decide

instance : Group.IsSolvable Q8 := by
  have hker_comm : ∀ x y : q8AbHom.ker, x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    apply Subtype.ext
    revert x y hx hy
    decide
  have : Group.IsSolvable q8AbHom.ker := Group.isSolvable_of_comm hker_comm
  exact Group.isSolvable_of_ker_le_range q8AbHom.ker.subtype q8AbHom (by simp)

/-- Matrix of `i ∈ Q_8` in `SL_2(𝔽_3)`. -/
def matI : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, -1; 1, 0]

/-- Matrix of `j ∈ Q_8` in `SL_2(𝔽_3)`. -/
def matJ : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 1, -1]

/-- The faithful representation `Q_8 → SL_2(𝔽_3)`. -/
def q8Mat : Q8 → Matrix (Fin 2) (Fin 2) (ZMod 3)
  | QuaternionGroup.a r => matI ^ r.val
  | QuaternionGroup.xa r => matJ * matI ^ r.val

theorem q8Mat_one : q8Mat 1 = 1 := by decide

theorem q8Mat_mul (u v : Q8) : q8Mat (u * v) = q8Mat u * q8Mat v := by
  revert u v; decide

theorem q8Mat_det (u : Q8) : (q8Mat u).det = 1 := by
  revert u; decide

/-- Action of `Q_8` on `𝔽_3^2 = ZMod 3 × ZMod 3`. -/
def q8Act1 (u : Q8) (v : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (q8Mat u 0 0 * v.1 + q8Mat u 0 1 * v.2,
   q8Mat u 1 0 * v.1 + q8Mat u 1 1 * v.2)

theorem q8Act1_one (v : ZMod 3 × ZMod 3) : q8Act1 1 v = v := by
  revert v; decide

theorem q8Act1_mul (u₁ u₂ : Q8) (v : ZMod 3 × ZMod 3) :
    q8Act1 (u₁ * u₂) v = q8Act1 u₁ (q8Act1 u₂ v) := by
  revert u₁ u₂ v; decide

theorem q8Act1_add (u : Q8) (v w : ZMod 3 × ZMod 3) :
    q8Act1 u (v + w) = q8Act1 u v + q8Act1 u w := by
  simp only [q8Act1, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  ext <;> ring

theorem q8Act1_zero (u : Q8) : q8Act1 u 0 = 0 := by
  simp [q8Act1]

theorem q8Act1_neg (u : Q8) (v : ZMod 3 × ZMod 3) : q8Act1 u (-v) = -q8Act1 u v := by
  simp only [q8Act1, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk]
  ext <;> ring

/-- Every nonidentity element of `Q_8` acts fixed-point-freely on `𝔽_3^2 \ {0}`. -/
theorem q8Act1_fixed_eq_zero {u : Q8} (hu : u ≠ 1) {v : ZMod 3 × ZMod 3}
    (hv : q8Act1 u v = v) : v = 0 := by
  revert u hu v hv; decide

/-- Standard alternating symplectic form on `𝔽_3^2`. -/
def omega1 (v w : ZMod 3 × ZMod 3) : ZMod 3 :=
  v.1 * w.2 - v.2 * w.1

theorem omega1_self (v : ZMod 3 × ZMod 3) : omega1 v v = 0 := by
  simp [omega1]; ring

theorem omega1_add_left (v₁ v₂ w : ZMod 3 × ZMod 3) :
    omega1 (v₁ + v₂) w = omega1 v₁ w + omega1 v₂ w := by
  simp [omega1]; ring

theorem omega1_add_right (v w₁ w₂ : ZMod 3 × ZMod 3) :
    omega1 v (w₁ + w₂) = omega1 v w₁ + omega1 v w₂ := by
  simp [omega1]; ring

theorem omega1_zero_left (w : ZMod 3 × ZMod 3) : omega1 0 w = 0 := by
  simp [omega1]

theorem omega1_zero_right (v : ZMod 3 × ZMod 3) : omega1 v 0 = 0 := by
  simp [omega1]

theorem omega1_neg_left (v w : ZMod 3 × ZMod 3) : omega1 (-v) w = -omega1 v w := by
  simp [omega1]; ring

theorem omega1_neg_right (v w : ZMod 3 × ZMod 3) : omega1 v (-w) = -omega1 v w := by
  simp [omega1]; ring

theorem omega1_q8Act1 (u : Q8) (v w : ZMod 3 × ZMod 3) :
    omega1 (q8Act1 u v) (q8Act1 u w) = omega1 v w := by
  have hdet : q8Mat u 0 0 * q8Mat u 1 1 - q8Mat u 0 1 * q8Mat u 1 0 = 1 := by
    have := q8Mat_det u
    simpa [Matrix.det_fin_two] using this
  simp only [omega1, q8Act1]
  have hid : (q8Mat u 0 0 * v.1 + q8Mat u 0 1 * v.2) * (q8Mat u 1 0 * w.1 + q8Mat u 1 1 * w.2) -
      (q8Mat u 1 0 * v.1 + q8Mat u 1 1 * v.2) * (q8Mat u 0 0 * w.1 + q8Mat u 0 1 * w.2) =
      (q8Mat u 0 0 * q8Mat u 1 1 - q8Mat u 0 1 * q8Mat u 1 0) * (v.1 * w.2 - v.2 * w.1) := by
    ring
  rw [hid, hdet, one_mul]

/-! ### 2. The Extraspecial Heisenberg Group `E_m` -/

/-- Alternating form on `V_m = (𝔽_3^2)^m`, given by the sum of `omega1` over coordinates. -/
def omega (m : ℕ) (v w : Fin m → (ZMod 3 × ZMod 3)) : ZMod 3 :=
  ∑ r : Fin m, omega1 (v r) (w r)

theorem omega_self (m : ℕ) (v : Fin m → (ZMod 3 × ZMod 3)) : omega m v v = 0 := by
  simp [omega, omega1_self]

theorem omega_add_left (m : ℕ) (v₁ v₂ w : Fin m → (ZMod 3 × ZMod 3)) :
    omega m (v₁ + v₂) w = omega m v₁ w + omega m v₂ w := by
  simp [omega, omega1_add_left, Finset.sum_add_distrib]

theorem omega_add_right (m : ℕ) (v w₁ w₂ : Fin m → (ZMod 3 × ZMod 3)) :
    omega m v (w₁ + w₂) = omega m v w₁ + omega m v w₂ := by
  simp [omega, omega1_add_right, Finset.sum_add_distrib]

theorem omega_zero_left (m : ℕ) (w : Fin m → (ZMod 3 × ZMod 3)) : omega m 0 w = 0 := by
  simp [omega, omega1_zero_left]

theorem omega_zero_right (m : ℕ) (v : Fin m → (ZMod 3 × ZMod 3)) : omega m v 0 = 0 := by
  simp [omega, omega1_zero_right]

theorem omega_neg_left (m : ℕ) (v w : Fin m → (ZMod 3 × ZMod 3)) :
    omega m (-v) w = -omega m v w := by
  simp [omega, omega1_neg_left]

theorem omega_neg_right (m : ℕ) (v w : Fin m → (ZMod 3 × ZMod 3)) :
    omega m v (-w) = -omega m v w := by
  simp [omega, omega1_neg_right]

/-- The Heisenberg group `E_m` of order `3^(2m+1)` on `(𝔽_3^2)^m × 𝔽_3`. -/
@[ext]
structure Heisenberg (m : ℕ) where
  v : Fin m → (ZMod 3 × ZMod 3)
  t : ZMod 3
  deriving DecidableEq

namespace Heisenberg

instance (m : ℕ) : Fintype (Heisenberg m) :=
  Fintype.ofEquiv ((Fin m → (ZMod 3 × ZMod 3)) × ZMod 3)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun e => (e.v, e.t)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem card (m : ℕ) : Fintype.card (Heisenberg m) = 3 ^ (2 * m + 1) := by
  let e : Heisenberg m ≃ (Fin m → (ZMod 3 × ZMod 3)) × ZMod 3 :=
    { toFun := fun x => (x.v, x.t)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, ZMod.card]
  change (3 * 3) ^ m * 3 = 3 ^ (2 * m + 1)
  have h9 : (3 * 3 : ℕ) = 3 ^ 2 := by norm_num
  rw [h9, ← pow_mul, pow_succ]

instance (m : ℕ) : One (Heisenberg m) := ⟨⟨0, 0⟩⟩

instance (m : ℕ) : Mul (Heisenberg m) :=
  ⟨fun x y => ⟨x.v + y.v, x.t + y.t + 2 * omega m x.v y.v⟩⟩

instance (m : ℕ) : Inv (Heisenberg m) :=
  ⟨fun x => ⟨-x.v, -x.t⟩⟩

@[simp] theorem one_v (m : ℕ) : (1 : Heisenberg m).v = 0 := rfl
@[simp] theorem one_t (m : ℕ) : (1 : Heisenberg m).t = 0 := rfl
@[simp] theorem mul_v {m : ℕ} (x y : Heisenberg m) : (x * y).v = x.v + y.v := rfl
@[simp] theorem mul_t {m : ℕ} (x y : Heisenberg m) :
    (x * y).t = x.t + y.t + 2 * omega m x.v y.v := rfl
@[simp] theorem inv_v {m : ℕ} (x : Heisenberg m) : x⁻¹.v = -x.v := rfl
@[simp] theorem inv_t {m : ℕ} (x : Heisenberg m) : x⁻¹.t = -x.t := rfl

instance (m : ℕ) : Group (Heisenberg m) where
  mul_assoc x y z := by
    apply Heisenberg.ext
    · exact add_assoc x.v y.v z.v
    · simp only [mul_v, mul_t, omega_add_left, omega_add_right]
      ring
  one_mul x := by
    apply Heisenberg.ext
    · exact zero_add x.v
    · simp [omega_zero_left]
  mul_one x := by
    apply Heisenberg.ext
    · exact add_zero x.v
    · simp [omega_zero_right]
  inv_mul_cancel x := by
    apply Heisenberg.ext
    · exact neg_add_cancel x.v
    · simp [omega_neg_left, omega_self]

/-- Quotient homomorphism `E_m → V_m` with abelian kernel `Z_m = {(0, t)}`. -/
def projV (m : ℕ) : Heisenberg m →* Multiplicative (Fin m → (ZMod 3 × ZMod 3)) where
  toFun x := Multiplicative.ofAdd x.v
  map_one' := rfl
  map_mul' _ _ := rfl

instance (m : ℕ) : Group.IsSolvable (Heisenberg m) := by
  have hker_comm : ∀ x y : (projV m).ker, x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hxv : x.v = 0 := by simpa [projV] using hx
    have hyv : y.v = 0 := by simpa [projV] using hy
    apply Subtype.ext
    apply Heisenberg.ext
    · simp [hxv, hyv]
    · simp [hxv, hyv, omega_zero_left, add_comm]
  have : Group.IsSolvable (projV m).ker := Group.isSolvable_of_comm hker_comm
  exact Group.isSolvable_of_ker_le_range (projV m).ker.subtype (projV m) (by simp)

end Heisenberg

/-- Diagonal symplectic action of `Q_8` on `E_m`, fixing the central coordinate `t`. -/
def heisAct (m : ℕ) : Q8 →* MulAut (Heisenberg m) where
  toFun u :=
    { toFun := fun x => ⟨fun r => q8Act1 u (x.v r), x.t⟩
      invFun := fun x => ⟨fun r => q8Act1 u⁻¹ (x.v r), x.t⟩
      left_inv := fun x => by
        apply Heisenberg.ext
        · funext r; simp [← q8Act1_mul, q8Act1_one]
        · rfl
      right_inv := fun x => by
        apply Heisenberg.ext
        · funext r; simp [← q8Act1_mul, q8Act1_one]
        · rfl
      map_mul' := fun x y => by
        apply Heisenberg.ext
        · funext r; simp [q8Act1_add]
        · simp only [Heisenberg.mul_t, omega, omega1_q8Act1] }
  map_one' := by
    ext x : 1
    apply Heisenberg.ext
    · funext r; exact q8Act1_one (x.v r)
    · rfl
  map_mul' u₁ u₂ := by
    ext x : 1
    apply Heisenberg.ext
    · funext r; exact q8Act1_mul u₁ u₂ (x.v r)
    · rfl

@[simp]
theorem heisAct_v (m : ℕ) (u : Q8) (x : Heisenberg m) (r : Fin m) :
    (heisAct m u x).v r = q8Act1 u (x.v r) := rfl

@[simp]
theorem heisAct_t (m : ℕ) (u : Q8) (x : Heisenberg m) :
    (heisAct m u x).t = x.t := rfl

theorem heisAct_fixed_iff (m : ℕ) {u : Q8} (hu : u ≠ 1) (x : Heisenberg m) :
    heisAct m u x = x ↔ x.v = 0 := by
  constructor
  · intro h
    funext r
    have hr : q8Act1 u (x.v r) = x.v r := congrArg (fun e : Heisenberg m => e.v r) h
    exact q8Act1_fixed_eq_zero hu hr
  · intro hv
    apply Heisenberg.ext
    · funext r; simp [hv, q8Act1_zero]
    · rfl

theorem heisAct_central (m : ℕ) (u : Q8) (t : ZMod 3) :
    heisAct m u ⟨0, t⟩ = ⟨0, t⟩ := by
  apply Heisenberg.ext
  · funext r; simp [q8Act1_zero]
  · rfl

/-! ### 3. Single-Factor Groups `T_m = E_m ⋊ Q_8` and `B = C_3 × Q_8` -/

/-- The single factor `T_m = E_m ⋊ Q_8` of order `8 * 3^(2m+1)`. -/
abbrev FactorT (m : ℕ) := SemidirectProduct (Heisenberg m) Q8 (heisAct m)

/-- The cyclic group `C_3` of order 3, realized as `Multiplicative (ZMod 3)`. -/
abbrev C3 := Multiplicative (ZMod 3)

/-- The single-factor Sylow normalizer `B = C_3 × Q_8` of order 24 (isomorphic to `Z_m × Q_8`). -/
abbrev FactorB := C3 × Q8

instance (m : ℕ) : Fintype (FactorT m) :=
  Fintype.ofEquiv (Heisenberg m × Q8)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.left, g.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem card_factorT (m : ℕ) : Fintype.card (FactorT m) = 8 * 3 ^ (2 * m + 1) := by
  let e : FactorT m ≃ Heisenberg m × Q8 :=
    { toFun := fun g => (g.left, g.right)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Heisenberg.card, card_Q8, mul_comm]

theorem card_C3 : Fintype.card C3 = 3 := by
  change Fintype.card (Multiplicative (ZMod 3)) = 3
  rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]

theorem card_factorB : Fintype.card FactorB = 24 := by
  rw [Fintype.card_prod, card_C3, card_Q8]

instance (m : ℕ) : Group.IsSolvable (FactorT m) := by
  have hker : (SemidirectProduct.rightHom (N := Heisenberg m) (G := Q8) (φ := heisAct m)).ker ≤
      (SemidirectProduct.inl (N := Heisenberg m) (G := Q8) (φ := heisAct m)).range := by
    intro g hg
    have hgr : g.right = 1 := hg
    refine ⟨g.left, ?_⟩
    exact SemidirectProduct.ext rfl hgr.symm
  exact Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom hker

/-- Canonical embedding `B = C_3 × Q_8 ↪ T_m = E_m ⋊ Q_8` sending `(t, u) ↦ ⟨(0, t), u⟩`. -/
def factorBEmbed (m : ℕ) : FactorB →* FactorT m where
  toFun p := ⟨⟨0, Multiplicative.toAdd p.1⟩, p.2⟩
  map_one' := rfl
  map_mul' p₁ p₂ := by
    apply SemidirectProduct.ext
    · apply Heisenberg.ext
      · funext r; simp [q8Act1_zero]
      · simp [omega_zero_left]
    · rfl

theorem factorBEmbed_injective (m : ℕ) : Function.Injective (factorBEmbed m) := by
  intro p₁ p₂ h
  have ht : Multiplicative.toAdd p₁.1 = Multiplicative.toAdd p₂.1 :=
    congrArg (fun g : FactorT m => g.left.t) h
  have hu : p₁.2 = p₂.2 := congrArg SemidirectProduct.right h
  exact Prod.ext (Multiplicative.toAdd.injective ht) hu

/-- Conjugation by an embedded `B`-element in `T_m` acts purely through its `Q_8`-component. -/
theorem factorBEmbed_conj (m : ℕ) (p : FactorB) (y : FactorT m) :
    factorBEmbed m p * y * (factorBEmbed m p)⁻¹ =
      ⟨heisAct m p.2 y.left, p.2 * y.right * p.2⁻¹⟩ := by
  have hinv : (factorBEmbed m p)⁻¹ = factorBEmbed m p⁻¹ := (map_inv (factorBEmbed m) p).symm
  rw [hinv]
  apply SemidirectProduct.ext
  · apply Heisenberg.ext
    · funext r; simp [factorBEmbed, q8Act1_zero]
    · simp only [SemidirectProduct.mul_left, factorBEmbed, MonoidHom.coe_mk, OneHom.coe_mk,
        Prod.fst_inv, Prod.snd_inv, toAdd_inv, heisAct_central, Heisenberg.mul_t,
        Heisenberg.mul_v, heisAct_t, omega_zero_left, omega_zero_right]
      ring
  · simp [factorBEmbed]

/-! ### 4. Cyclic 3-Wreath Product `Wreath3 J`, `G_m`, and `H` -/

/-- Cyclic rotation action of `C_3` on `ZMod 3 → J`. -/
def rotAct (J : Type*) [Group J] : C3 →* MulAut (ZMod 3 → J) where
  toFun c :=
    { toFun := fun f r => f (r + Multiplicative.toAdd c)
      invFun := fun f r => f (r - Multiplicative.toAdd c)
      left_inv := fun f => by funext r; simp
      right_inv := fun f => by funext r; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext f r; simp
  map_mul' c₁ c₂ := by ext f r; simp [add_assoc]

/-- The cyclic 3-wreath product `J^3 ⋊ C_3`. -/
abbrev Wreath3 (J : Type*) [Group J] := SemidirectProduct (ZMod 3 → J) C3 (rotAct J)

instance (J : Type*) [Group J] [Fintype J] : Fintype (Wreath3 J) :=
  Fintype.ofEquiv ((ZMod 3 → J) × C3)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.left, g.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem card_wreath3 (J : Type*) [Group J] [Fintype J] :
    Fintype.card (Wreath3 J) = 3 * (Fintype.card J) ^ 3 := by
  let e : Wreath3 J ≃ (ZMod 3 → J) × C3 :=
    { toFun := fun g => (g.left, g.right)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, ZMod.card, card_C3, mul_comm]

instance isSolvable_wreath3 (J : Type*) [Group J] [Group.IsSolvable J] :
    Group.IsSolvable (Wreath3 J) := by
  have : Group.IsSolvable (ZMod 3 → J) := by
    let e : (ZMod 3 → J) ≃* J × J × J :=
      { toFun := fun f => (f 0, f 1, f 2)
        invFun := fun t r =>
          if r = 0 then t.1 else if r = 1 then t.2.1 else t.2.2
        left_inv := fun f => by
          funext r; fin_cases r <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl
        map_mul' := fun _ _ => rfl }
    exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  have hker : (SemidirectProduct.rightHom (N := ZMod 3 → J) (G := C3) (φ := rotAct J)).ker ≤
      (SemidirectProduct.inl (N := ZMod 3 → J) (G := C3) (φ := rotAct J)).range := by
    intro g hg
    have hgr : g.right = 1 := hg
    refine ⟨g.left, ?_⟩
    exact SemidirectProduct.ext rfl hgr.symm
  exact Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom hker

/-- Explicit conjugation formula in `Wreath3 J` for a base element (`y.right = 1`). -/
theorem wreath3_conj_base {J : Type*} [Group J] (g y : Wreath3 J) (hy1 : y.right = 1) :
    g * y * g⁻¹ =
      ⟨fun r => g.left r * y.left (r + Multiplicative.toAdd g.right) * (g.left r)⁻¹, 1⟩ := by
  apply SemidirectProduct.ext
  · funext r
    simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, hy1, rotAct, mul_assoc]
  · simp [hy1]

/-- Functorial group homomorphism `Wreath3 J₁ →* Wreath3 J₂`. -/
def wreath3Map {J₁ J₂ : Type*} [Group J₁] [Group J₂] (φ : J₁ →* J₂) :
    Wreath3 J₁ →* Wreath3 J₂ where
  toFun g := ⟨fun r => φ (g.left r), g.right⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext r; exact map_one φ
    · rfl
  map_mul' g₁ g₂ := by
    apply SemidirectProduct.ext
    · funext r; exact map_mul φ _ _
    · rfl

theorem wreath3Map_injective {J₁ J₂ : Type*} [Group J₁] [Group J₂] {φ : J₁ →* J₂}
    (hφ : Function.Injective φ) : Function.Injective (wreath3Map φ) := by
  intro g₁ g₂ h
  apply SemidirectProduct.ext
  · funext r
    exact hφ (congrArg (fun g : Wreath3 J₂ => g.left r) h)
  · exact congrArg (fun g : Wreath3 J₂ => g.right) h

/-- The counterexample group `G_m = T_m^3 ⋊ C_3 = (E_m ⋊ Q_8)^3 ⋊ C_3`. -/
abbrev GroupG (m : ℕ) := Wreath3 (FactorT m)

/-- The abstract Sylow normalizer `H = B^3 ⋊ C_3 = (C_3 × Q_8)^3 ⋊ C_3`. -/
abbrev GroupH := Wreath3 FactorB

theorem card_groupG (m : ℕ) : Fintype.card (GroupG m) = 3 * (8 * 3 ^ (2 * m + 1)) ^ 3 := by
  rw [card_wreath3, card_factorT]

theorem card_groupH : Fintype.card GroupH = 41472 := by
  rw [card_wreath3, card_factorB]
  norm_num

theorem card_groupG_injective : Function.Injective (fun m : ℕ => Fintype.card (GroupG m)) := by
  intro m₁ m₂ h
  simp only [card_groupG] at h
  have h1 : (8 * 3 ^ (2 * m₁ + 1)) ^ 3 = (8 * 3 ^ (2 * m₂ + 1)) ^ 3 := by omega
  have h2 : 8 * 3 ^ (2 * m₁ + 1) = 8 * 3 ^ (2 * m₂ + 1) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (Nat.pow_lt_pow_left hlt (by decide)) h1
    · exact ne_of_gt (Nat.pow_lt_pow_left hgt (by decide)) h1
  have h3 : 3 ^ (2 * m₁ + 1) = 3 ^ (2 * m₂ + 1) := by omega
  have h4 : 2 * m₁ + 1 = 2 * m₂ + 1 := Nat.pow_right_injective (by decide : 1 < 3) h3
  omega

/-- Distinct values of `m` yield pairwise non-isomorphic solvable groups `G_m`. -/
theorem groupG_non_isomorphic {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    IsEmpty (GroupG m₁ ≃* GroupG m₂) := by
  refine ⟨fun e => hne (card_groupG_injective ?_)⟩
  exact Fintype.card_congr e.toEquiv

/-! ### 5. The Sylow 2-Subgroup `P = Q_8^3`, Pickiness of `X`, and Exact Normalizer `H` -/

/-- The subgroup `P_m = Q_8^3 ≤ G_m` (elements with `C_3`-part `1` and `E_m`-part `1`). -/
def sylowPSub (m : ℕ) : Subgroup (GroupG m) where
  carrier := {g | g.right = 1 ∧ ∀ r : ZMod 3, (g.left r).left = 1}
  one_mem' := ⟨rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨hr1, hl1⟩ ⟨hr2, hl2⟩
    refine ⟨by simp [hr1, hr2], fun r => ?_⟩
    simp only [SemidirectProduct.mul_left, Pi.mul_apply, hr1, map_one, MulAut.one_apply,
      hl1 r, hl2 r, map_one, mul_one]
  inv_mem' := by
    rintro g ⟨hr, hl⟩
    refine ⟨by simp [hr], fun r => ?_⟩
    simp only [SemidirectProduct.inv_left, hr, inv_one, map_one, MulAut.one_apply, Pi.inv_apply,
      hl r, inv_one, map_one]

/-- Explicit group isomorphism `Q_8^3 ≃* P_m`. -/
def q8CubeEquivSylowP (m : ℕ) : (ZMod 3 → Q8) ≃* sylowPSub m where
  toFun u := ⟨⟨fun r => SemidirectProduct.inr (u r), 1⟩, ⟨rfl, fun _ => rfl⟩⟩
  invFun g := fun r => (g.1.left r).right
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨f, c⟩, ⟨hc, hf⟩⟩
    apply Subtype.ext
    apply SemidirectProduct.ext
    · funext r
      exact SemidirectProduct.ext (hf r).symm rfl
    · exact hc.symm
  map_mul' u₁ u₂ := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · funext r
      apply SemidirectProduct.ext
      · simp
      · simp
    · simp

theorem card_sylowPSub (m : ℕ) : Nat.card (sylowPSub m) = 2 ^ 9 := by
  rw [Nat.card_congr (q8CubeEquivSylowP m).toEquiv.symm, Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card, card_Q8]
  norm_num

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- `P_m = Q_8^3` as a Sylow 2-subgroup of `G_m`. -/
noncomputable def sylowP (m : ℕ) : Sylow 2 (GroupG m) :=
  Sylow.ofCard (sylowPSub m) (by
    rw [card_sylowPSub, Nat.card_eq_fintype_card, card_groupG]
    have hpow : 3 * (8 * 3 ^ (2 * m + 1)) ^ 3 = 2 ^ 9 * 3 ^ (6 * m + 4) := by
      have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [mul_pow, h8, ← pow_mul, ← pow_mul]
      ring
    rw [hpow, Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow Nat.prime_three]
    simp)

@[simp]
theorem coe_sylowP (m : ℕ) : (sylowP m : Subgroup (GroupG m)) = sylowPSub m :=
  Sylow.coe_ofCard _ _

/-- Every Sylow 2-subgroup of `G_m` is conjugate to `P_m` by a pure base `E_m^3` element. -/
theorem sylow_eq_heis_smul (m : ℕ) (Q : Sylow 2 (GroupG m)) :
    ∃ e : ZMod 3 → Heisenberg m,
      (⟨fun r => SemidirectProduct.inl (e r), 1⟩ : GroupG m) • sylowP m = Q := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GroupG m) (sylowP m) Q
  let a : GroupG m := ⟨fun r => SemidirectProduct.inl (g.left r).left, 1⟩
  let u : GroupG m := ⟨fun r => SemidirectProduct.inr (g.left r).right, 1⟩
  let s : GroupG m := ⟨1, g.right⟩
  have hg : g = a * (u * s) := by
    apply SemidirectProduct.ext
    · funext r
      apply SemidirectProduct.ext
      · simp [a, u, s]
      · simp [a, u, s]
    · simp [a, u, s]
  have hs_norm : s • sylowP m = sylowP m := by
    rw [Sylow.smul_eq_iff_mem_normalizer]
    change s ∈ Subgroup.normalizer (sylowP m : Subgroup (GroupG m))
    rw [coe_sylowP, Subgroup.mem_normalizer_iff]
    intro x
    change (x ∈ sylowPSub m ↔ s * x * s⁻¹ ∈ sylowPSub m)
    simp only [sylowPSub, Subgroup.mem_mk]
    constructor
    · rintro ⟨hxr, hxl⟩
      rw [wreath3_conj_base s x hxr]
      refine ⟨rfl, fun r => ?_⟩
      simpa [s] using hxl (r + Multiplicative.toAdd g.right)
    · rintro ⟨hxr, hxl⟩
      have hx1 : x.right = 1 := by simpa [s] using hxr
      rw [wreath3_conj_base s x hx1] at hxl
      refine ⟨hx1, fun r => ?_⟩
      have h' := hxl (r - Multiplicative.toAdd g.right)
      simpa [s] using h'
  have hu_norm : u • sylowP m = sylowP m := by
    rw [Sylow.smul_eq_iff_mem_normalizer]
    exact Subgroup.le_normalizer (by
      rw [coe_sylowP]
      exact ⟨rfl, fun _ => rfl⟩)
  refine ⟨fun r => (g.left r).left, ?_⟩
  change a • sylowP m = g • sylowP m
  rw [hg, mul_smul, mul_smul, hs_norm, hu_norm]

/-- Every element `(u_0, u_1, u_2) ∈ P_m` with all three `Q_8`-coordinates nonidentity is
a picky 2-element of `G_m`. -/
theorem isPicky_of_all_ne_one (m : ℕ) (u : ZMod 3 → Q8) (hu : ∀ r, u r ≠ 1) :
    IsPicky 2 (sylowP m) ⟨fun r => SemidirectProduct.inr (u r), 1⟩ := by
  let x : GroupG m := ⟨fun r => SemidirectProduct.inr (u r), 1⟩
  refine ⟨by
    change x ∈ (sylowP m : Subgroup (GroupG m))
    rw [coe_sylowP]
    exact ⟨rfl, fun _ => rfl⟩, ?_⟩
  intro Q hxQ
  obtain ⟨e, rfl⟩ := sylow_eq_heis_smul m Q
  let a : GroupG m := ⟨fun r => SemidirectProduct.inl (e r), 1⟩
  have hconj : a⁻¹ * x * a ∈ sylowPSub m := by
    change x ∈ ((a • sylowP m : Sylow 2 (GroupG m)) : Subgroup (GroupG m)) at hxQ
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, coe_sylowP] at hxQ
    simpa [MulAut.conj_apply] using hxQ
  have hev : ∀ r : ZMod 3, (e r).v = 0 := by
    intro r
    have hr : ((a⁻¹ * x * a).left r).left = 1 := hconj.2 r
    have hcalc : ((a⁻¹ * x * a).left r).left = (e r)⁻¹ * heisAct m (u r) (e r) := by
      simp [a, x]
    rw [hcalc] at hr
    have hfix : heisAct m (u r) (e r) = e r := (inv_mul_eq_one.mp hr).symm
    exact (heisAct_fixed_iff m (hu r) (e r)).mp hfix
  -- Hence `a` lies in `N_{G_m}(P_m)` (in fact centralizes `P_m`), so `a • P_m = P_m`.
  change a • sylowP m = sylowP m
  rw [Sylow.smul_eq_iff_mem_normalizer]
  change a ∈ Subgroup.normalizer (sylowP m : Subgroup (GroupG m))
  rw [coe_sylowP, Subgroup.mem_normalizer_iff]
  intro y
  have ha_comm : ∀ y : GroupG m, y.right = 1 → a * y * a⁻¹ = y := by
    intro y hy1
    apply SemidirectProduct.ext
    · funext r
      have he_eq : e r = ⟨0, (e r).t⟩ := Heisenberg.ext (hev r) rfl
      have hfactor : SemidirectProduct.inl (e r) =
          factorBEmbed m (Multiplicative.ofAdd (e r).t, 1) := by
        apply SemidirectProduct.ext
        · exact he_eq
        · rfl
      have hcalc : (a * y * a⁻¹).left r =
          SemidirectProduct.inl (e r) * y.left r * (SemidirectProduct.inl (e r))⁻¹ := by
        simp [a, hy1]
      rw [hcalc, hfactor, factorBEmbed_conj]
      simp
    · simp [a, hy1]
  constructor
  · intro hy
    rw [ha_comm y hy.1]
    exact hy
  · intro hay
    have hy1 : y.right = 1 := by
      have : a.right * y.right * a.right⁻¹ = 1 := hay.1
      simpa [a] using this
    rwa [ha_comm y hy1] at hay

/-- For `m > 0`, `P_m` is NOT normal in `G_m`. -/
theorem sylowP_not_normal (m : ℕ) (hm : 0 < m) :
    ¬ (sylowP m : Subgroup (GroupG m)).Normal := by
  intro hnorm
  let v0 : Fin m → (ZMod 3 × ZMod 3) := fun _ => (1, 0)
  let e0 : Heisenberg m := ⟨v0, 0⟩
  let g : GroupG m := ⟨fun r => if r = 0 then SemidirectProduct.inl e0 else 1, 1⟩
  let x : GroupG m := ⟨fun _ => SemidirectProduct.inr qz, 1⟩
  have hxP : x ∈ (sylowP m : Subgroup (GroupG m)) := by
    rw [coe_sylowP]
    exact ⟨rfl, fun _ => rfl⟩
  have hconj : g * x * g⁻¹ ∈ sylowPSub m := by
    have := hnorm.conj_mem x hxP g
    rwa [coe_sylowP] at this
  have h0 : ((g * x * g⁻¹).left 0).left = 1 := hconj.2 0
  have hcalc : ((g * x * g⁻¹).left 0).left = e0 * heisAct m qz e0⁻¹ := by
    simp [g, x]
  rw [hcalc] at h0
  have hv0 : (e0 * heisAct m qz e0⁻¹).v ⟨0, hm⟩ = 0 :=
    congrArg (fun e : Heisenberg m => e.v ⟨0, hm⟩) h0
  have hne : (e0 * heisAct m qz e0⁻¹).v ⟨0, hm⟩ ≠ 0 := by
    simp only [Heisenberg.mul_v, Pi.add_apply, heisAct_v, Heisenberg.inv_v, Pi.neg_apply, e0, v0]
    decide
  exact hne hv0

/-- Embedding `H = B^3 ⋊ C_3 ↪ G_m = T_m^3 ⋊ C_3`. -/
def groupHEmbed (m : ℕ) : GroupH →* GroupG m :=
  wreath3Map (factorBEmbed m)

theorem groupHEmbed_injective (m : ℕ) : Function.Injective (groupHEmbed m) :=
  wreath3Map_injective (factorBEmbed_injective m)

/-- The image of `H` in `G_m` is EXACTLY `N_{G_m}(P_m)`. -/
theorem range_groupHEmbed_eq_normalizer (m : ℕ) :
    (groupHEmbed m).range = sylowNormalizer (sylowP m) := by
  ext g
  constructor
  · rintro ⟨h, rfl⟩
    change groupHEmbed m h ∈ Subgroup.normalizer (sylowP m : Subgroup (GroupG m))
    rw [coe_sylowP, Subgroup.mem_normalizer_iff]
    intro y
    have hconj_left : ∀ (y : GroupG m) (hy1 : y.right = 1) (r : ZMod 3),
        ((groupHEmbed m h * y * (groupHEmbed m h)⁻¹).left r).left =
          heisAct m (h.left r).2 (y.left (r + Multiplicative.toAdd h.right)).left := by
      intro y hy1 r
      rw [wreath3_conj_base (groupHEmbed m h) y hy1]
      change (factorBEmbed m (h.left r) * y.left (r + Multiplicative.toAdd h.right) *
        (factorBEmbed m (h.left r))⁻¹).left = _
      rw [factorBEmbed_conj]
    constructor
    · intro hy
      refine ⟨by simp [groupHEmbed, wreath3Map, hy.1], fun r => ?_⟩
      rw [hconj_left y hy.1 r, hy.2 (r + Multiplicative.toAdd h.right), map_one]
    · intro hhy
      have hy1 : y.right = 1 := by
        have : h.right * y.right * h.right⁻¹ = 1 := by simpa [groupHEmbed, wreath3Map] using hhy.1
        simpa using this
      refine ⟨hy1, fun r => ?_⟩
      have hr := hhy.2 (r - Multiplicative.toAdd h.right)
      rw [hconj_left y hy1 (r - Multiplicative.toAdd h.right), sub_add_cancel] at hr
      exact (heisAct m (h.left (r - Multiplicative.toAdd h.right)).2).injective (by simpa using hr)
  · intro hg
    change g ∈ Subgroup.normalizer (sylowP m : Subgroup (GroupG m)) at hg
    rw [coe_sylowP, Subgroup.mem_normalizer_iff] at hg
    let x : GroupG m := ⟨fun _ => SemidirectProduct.inr qz, 1⟩
    have hxP : x ∈ sylowPSub m := ⟨rfl, fun _ => rfl⟩
    have hgx : g * x * g⁻¹ ∈ sylowPSub m := (hg x).mp hxP
    have hqz_comm : ∀ u : Q8, u * qz * u⁻¹ = qz := by decide
    have hv0 : ∀ r : ZMod 3, (g.left r).left.v = 0 := by
      intro r
      have hr : ((g * x * g⁻¹).left r).left = 1 := hgx.2 r
      rw [wreath3_conj_base g x rfl] at hr
      have hcalc : (g.left r * SemidirectProduct.inr qz * (g.left r)⁻¹).left =
          (g.left r).left * heisAct m qz (g.left r).left⁻¹ := by
        have hact : (g.left r).right * qz * (g.left r).right⁻¹ = qz := hqz_comm _
        simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
          SemidirectProduct.inv_left]
        change (g.left r).left * (heisAct m (g.left r).right) 1 *
            (heisAct m ((g.left r).right * qz)) ((heisAct m (g.left r).right⁻¹) (g.left r).left⁻¹) = _
        rw [map_one, mul_one, ← MulAut.mul_apply, ← map_mul, hact]
      change (g.left r * SemidirectProduct.inr qz * (g.left r)⁻¹).left = 1 at hr
      rw [hcalc] at hr
      have hfix : heisAct m qz (g.left r).left = (g.left r).left := by
        have h1 : heisAct m qz (g.left r).left⁻¹ = (g.left r).left⁻¹ :=
          mul_left_cancel (a := (g.left r).left) (by rw [hr, mul_inv_cancel])
        rw [map_inv] at h1
        exact inv_injective h1
      exact (heisAct_fixed_iff m qz_ne_one _).mp hfix
    refine ⟨⟨fun r => (Multiplicative.ofAdd (g.left r).left.t, (g.left r).right), g.right⟩, ?_⟩
    apply SemidirectProduct.ext
    · funext r
      apply SemidirectProduct.ext
      · exact Heisenberg.ext (hv0 r).symm rfl
      · rfl
    · rfl

/-- Exact group isomorphism `N_{G_m}(P_m) ≃* H = (C_3 × Q_8)^3 ⋊ C_3`. -/
noncomputable def normalizerPEquiv (m : ℕ) :
    sylowNormalizer (sylowP m) ≃* GroupH :=
  (MulEquiv.subgroupCongr (range_groupHEmbed_eq_normalizer m).symm).trans
    (MulEquiv.ofBijective (groupHEmbed m).rangeRestrict
      ⟨fun _ _ h => groupHEmbed_injective m (congrArg Subtype.val h),
        (groupHEmbed m).rangeRestrict_surjective⟩).symm

/-! ### 6. The Three Picky Witness Elements and Subsets `Y ⊆ X` -/

/-- The three `Q_8` witness third-coordinates `(i, j, k)`. -/
def witnessCoord : Fin 3 → Q8
  | 0 => qi
  | 1 => qj
  | 2 => qk

theorem witnessCoord_ne_one (a : Fin 3) : witnessCoord a ≠ 1 := by
  fin_cases a <;> decide

theorem witnessCoord_injective : Function.Injective witnessCoord := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- Witness element `(z, z, u)` in `G_m`. -/
def witnessG (m : ℕ) (u : Q8) : GroupG m :=
  ⟨fun r => SemidirectProduct.inr (if r = 2 then u else qz), 1⟩

/-- Witness element `(z, z, u)` in `H`. -/
def witnessH (u : Q8) : GroupH :=
  ⟨fun r => (1, if r = 2 then u else qz), 1⟩

theorem groupHEmbed_witnessH (m : ℕ) (u : Q8) :
    groupHEmbed m (witnessH u) = witnessG m u := by
  apply SemidirectProduct.ext
  · funext r
    apply SemidirectProduct.ext
    · rfl
    · rfl
  · rfl

/-- Subset `Y ⊆ X = {(z,z,i), (z,z,j), (z,z,k)}` in `G_m`, indexed by `Y : Finset (Fin 3)`. -/
def witnessSubG (m : ℕ) (Y : Finset (Fin 3)) : Set (GroupG m) :=
  {g | ∃ a ∈ Y, g = witnessG m (witnessCoord a)}

/-- Subset `Y ⊆ X` in `H`, indexed by `Y : Finset (Fin 3)`. -/
def witnessSubH (Y : Finset (Fin 3)) : Set GroupH :=
  {h | ∃ a ∈ Y, h = witnessH (witnessCoord a)}

/-- The full 3-element picky set `X = {(z,z,i), (z,z,j), (z,z,k)} ⊆ G_m`. -/
abbrev witnessSetG (m : ℕ) : Set (GroupG m) := witnessSubG m Finset.univ

/-- Every element of `X_m` (and hence of every `Y ⊆ X_m`) is a picky 2-element in `P_m`. -/
theorem witnessSubG_isPicky (m : ℕ) (Y : Finset (Fin 3)) :
    ∀ x ∈ witnessSubG m Y, IsPicky 2 (sylowP m) x := by
  rintro x ⟨a, _, rfl⟩
  apply isPicky_of_all_ne_one
  intro r
  by_cases hr : r = 2
  · simp [hr, witnessCoord_ne_one]
  · simp [hr, qz_ne_one]

/-- The three witness elements in `X_m` are pairwise distinct (`|X_m| = 3`). -/
theorem card_witnessSetG (m : ℕ) : Nat.card (witnessSetG m) = 3 := by
  let e : Fin 3 ≃ witnessSetG m :=
    { toFun := fun a => ⟨witnessG m (witnessCoord a), a, Finset.mem_univ a, rfl⟩
      invFun := fun x => x.2.choose
      left_inv := fun a => by
        have hex : witnessG m (witnessCoord a) ∈ witnessSetG m := ⟨a, Finset.mem_univ a, rfl⟩
        have h := hex.choose_spec.2
        have h2 : witnessCoord a = witnessCoord hex.choose := by
          have := congrArg (fun g : GroupG m => (g.left 2).right) h
          simpa [witnessG] using this
        exact (witnessCoord_injective h2).symm
      right_inv := fun x => by
        apply Subtype.ext
        exact x.2.choose_spec.2.symm }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Under `normalizerPEquiv m`, the lifted witness subset `liftToNormalizer (sylowP m) (witnessSubG m Y)`
in `N_{G_m}(P_m)` maps identically onto `witnessSubH Y` in `H`. -/
theorem groupHEmbed_normalizerPEquiv (m : ℕ) (x : sylowNormalizer (sylowP m)) :
    groupHEmbed m (normalizerPEquiv m x) = x.1 := by
  let f := MulEquiv.ofBijective (groupHEmbed m).rangeRestrict
    ⟨fun a b h => groupHEmbed_injective m (congrArg Subtype.val h),
      (groupHEmbed m).rangeRestrict_surjective⟩
  change ((groupHEmbed m).rangeRestrict (f.symm
    (MulEquiv.subgroupCongr (range_groupHEmbed_eq_normalizer m).symm x))).1 = x.1
  have h1 : (groupHEmbed m).rangeRestrict (f.symm
      (MulEquiv.subgroupCongr (range_groupHEmbed_eq_normalizer m).symm x)) =
      MulEquiv.subgroupCongr (range_groupHEmbed_eq_normalizer m).symm x :=
    f.apply_symm_apply _
  rw [h1]
  rfl

theorem image_normalizerPEquiv_witnessSubG (m : ℕ) (Y : Finset (Fin 3)) :
    (normalizerPEquiv m) '' (liftToNormalizer (sylowP m) (witnessSubG m Y)) = witnessSubH Y := by
  ext h
  constructor
  · rintro ⟨⟨g, hgN⟩, ⟨a, haY, rfl⟩, rfl⟩
    refine ⟨a, haY, ?_⟩
    apply groupHEmbed_injective m
    rw [groupHEmbed_normalizerPEquiv, groupHEmbed_witnessH]
  · rintro ⟨a, haY, rfl⟩
    have hgN : witnessG m (witnessCoord a) ∈ sylowNormalizer (sylowP m) := by
      rw [← range_groupHEmbed_eq_normalizer m]
      exact ⟨witnessH (witnessCoord a), groupHEmbed_witnessH m _⟩
    refine ⟨⟨witnessG m (witnessCoord a), hgN⟩, ⟨a, haY, rfl⟩, ?_⟩
    apply groupHEmbed_injective m
    rw [groupHEmbed_normalizerPEquiv, groupHEmbed_witnessH]

end MoretoPicky
