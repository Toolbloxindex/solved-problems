-- sprint: S138
-- model: gpt-6.2-sol
-- Adapted from the gpt-6.2-sol factory attempt of December 2, 2026.
import OMAStatements.S_mo_200917

open OMA.S_mo_200917
open scoped BigOperators

namespace OMA.Mo200917

open Matrix

abbrev G := CompactSp 2
abbrev W := Fin 2 → ℤ

def firstWeight : W := epsilon 0
def exteriorWeight : W := epsilon 0 + epsilon 1

lemma firstWeight_apply_zero : firstWeight 0 = 1 := by
  simp [firstWeight, epsilon]

lemma firstWeight_apply_one : firstWeight 1 = 0 := by
  norm_num [firstWeight, epsilon]

lemma exteriorWeight_apply_zero : exteriorWeight 0 = 1 := by
  norm_num [exteriorWeight, epsilon]

lemma exteriorWeight_apply_one : exteriorWeight 1 = 1 := by
  norm_num [exteriorWeight, epsilon]

lemma exteriorWeight_not_on_ray : ¬ ∃ k : ℕ, exteriorWeight = k • firstWeight := by
  rintro ⟨k, hk⟩
  have h := congrFun hk (1 : Fin 2)
  change exteriorWeight 1 = k • firstWeight 1 at h
  simp [exteriorWeight_apply_one, firstWeight_apply_one] at h

def Below (w high : W) : Prop :=
  ∃ coeff : Fin 2 → ℕ, high - w = ∑ i : Fin 2, coeff i • simpleRoot i

lemma simpleRoot_zero_zero : simpleRoot (0 : Fin 2) 0 = 1 := by
  norm_num [simpleRoot, epsilon]

lemma simpleRoot_zero_one : simpleRoot (0 : Fin 2) 1 = -1 := by
  norm_num [simpleRoot, epsilon]

lemma simpleRoot_one_zero : simpleRoot (1 : Fin 2) 0 = 0 := by
  norm_num [simpleRoot, epsilon]

lemma simpleRoot_one_one : simpleRoot (1 : Fin 2) 1 = 2 := by
  norm_num [simpleRoot, epsilon]

lemma below_iff (w high : W) :
    Below w high ↔
      0 ≤ high 0 - w 0 ∧
      ∃ b : ℤ, 0 ≤ b ∧ high 0 + high 1 - (w 0 + w 1) = 2 * b := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc (0 : Fin 2)
    have h1 := congrFun hc (1 : Fin 2)
    simp [Fin.sum_univ_two, simpleRoot_zero_zero, simpleRoot_one_zero,
      simpleRoot_zero_one, simpleRoot_one_one, nsmul_eq_mul, Matrix.sum_apply, Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at h0 h1
    exact ⟨by omega, c 1, by omega, by omega⟩
  · rintro ⟨h, b, hb, he⟩
    let c : Fin 2 → ℕ := ![(high 0 - w 0).toNat, b.toNat]
    refine ⟨c, ?_⟩
    funext j
    fin_cases j
    · simpa [Fin.sum_univ_two, simpleRoot_zero_zero, simpleRoot_one_zero,
        c, Matrix.sum_apply, Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Int.toNat_of_nonneg h]
    · simp [Fin.sum_univ_two, simpleRoot_zero_one, simpleRoot_one_one,
        c, Matrix.sum_apply, Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Int.toNat_of_nonneg h, Int.toNat_of_nonneg hb]
      omega

def rowFour {A : Type} (a b c d : A) (i : Fin 4) : A :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def rowFive {A : Type} (a b c d e : A) (i : Fin 5) : A :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

@[simp] lemma rowFour_zero {A : Type} (a b c d : A) : rowFour a b c d 0 = a := rfl
@[simp] lemma rowFour_one {A : Type} (a b c d : A) : rowFour a b c d 1 = b := rfl
@[simp] lemma rowFour_two {A : Type} (a b c d : A) : rowFour a b c d 2 = c := rfl
@[simp] lemma rowFour_three {A : Type} (a b c d : A) : rowFour a b c d 3 = d := rfl
@[simp] lemma rowFive_zero {A : Type} (a b c d e : A) : rowFive a b c d e 0 = a := rfl
@[simp] lemma rowFive_one {A : Type} (a b c d e : A) : rowFive a b c d e 1 = b := rfl
@[simp] lemma rowFive_two {A : Type} (a b c d e : A) : rowFive a b c d e 2 = c := rfl
@[simp] lemma rowFive_three {A : Type} (a b c d e : A) : rowFive a b c d e 3 = d := rfl
@[simp] lemma rowFive_four {A : Type} (a b c d e : A) : rowFive a b c d e 4 = e := rfl

noncomputable abbrev spTopology : TopologicalSpace G :=
  TopologicalSpace.induced (matrixOf (n := 2)) inferInstance

def Spherical (K : Subgroup G) (w : W) : Prop :=
  ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)),
    (∀ v, @Continuous G _ spTopology inferInstance (fun g => ρ g v)) ∧
    IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule ∧
    HasFixedVector K ρ ∧ IsHighestWeight ρ w



abbrev JIdx := Fin 2 ⊕ Fin 2
abbrev Vec := JIdx → ℂ
abbrev Mat := Matrix JIdx JIdx ℂ

@[simp] lemma left_ne_right (i j : Fin 2) : (Sum.inl i : JIdx) ≠ Sum.inr j := by
  intro h; cases h

@[simp] lemma right_ne_left (i j : Fin 2) : (Sum.inr i : JIdx) ≠ Sum.inl j :=
  (left_ne_right j i).symm

noncomputable abbrev jMat := Matrix.J (Fin 2) ℂ

def quat (v : Vec) : Vec :=
  Sum.elim (fun i => -star (v (.inr i))) (fun i => star (v (.inl i)))

lemma quat_eq (v : Vec) : quat v = jMat.mulVec (star v) := by
  ext i
  cases i <;> simp [quat, Matrix.J, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromBlocks, Matrix.one_apply]

@[simp] lemma quat_quat (v : Vec) : quat (quat v) = -v := by
  ext i
  cases i <;> simp [quat]

lemma quat_smul (c : ℂ) (v : Vec) : quat (c • v) = star c • quat v := by
  ext i
  cases i <;> simp [quat, mul_comm, mul_neg]

lemma sympl_comm (g : G) : matrixOf g * jMat = jMat * (star (matrixOf g)).transpose := by
  have hs : matrixOf g * jMat * (matrixOf g).transpose = jMat := g.val.property.1
  have hu : star (matrixOf g) * matrixOf g = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp g.val.property.2
  have h := congrArg Matrix.transpose hu
  rw [Matrix.transpose_mul, Matrix.transpose_one] at h
  calc
    matrixOf g * jMat = (matrixOf g * jMat) * 
        ((matrixOf g).transpose * (star (matrixOf g)).transpose) := by rw [h, mul_one]
    _ = jMat * (star (matrixOf g)).transpose := by rw [← mul_assoc, hs]

lemma quat_mulVec (g : G) (v : Vec) :
    quat ((matrixOf g).mulVec v) = (matrixOf g).mulVec (quat v) := by
  have hconj : star ((matrixOf g).mulVec v) =
      (star (matrixOf g)).transpose.mulVec (star v) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.star_eq_conjTranspose, map_mul, mul_comm]
  rw [quat_eq, quat_eq v, hconj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sympl_comm]

lemma mkG_symplectic (A : Mat) (hU : A ∈ Matrix.unitaryGroup JIdx ℂ)
    (hJ : A * jMat = jMat * (star A).transpose) : A ∈ Matrix.symplecticGroup (Fin 2) ℂ := by
  have h := congrArg Matrix.transpose (Matrix.mem_unitaryGroup_iff.mp hU)
  rw [Matrix.transpose_mul, Matrix.transpose_one] at h
  change A * jMat * A.transpose = jMat
  rw [hJ, mul_assoc, h, mul_one]

def mkG (A : Mat) (hU : A ∈ Matrix.unitaryGroup JIdx ℂ)
    (hJ : A * jMat = jMat * (star A).transpose) : G where
  val := ⟨A, mkG_symplectic A hU hJ, hU⟩
  inv := ⟨star A, mkG_symplectic (star A)
    (Matrix.mem_unitaryGroup_iff.mpr (by simpa using Matrix.mem_unitaryGroup_iff'.mp hU))
    (by
      have ht : (star A).transpose * A.transpose = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.transpose_one]
      calc
        star A * jMat = star A * (jMat * (star A).transpose) * A.transpose := by
          rw [mul_assoc, mul_assoc, ht, mul_one]
        _ = jMat * A.transpose := by
          rw [← hJ, ← mul_assoc (star A), Matrix.mem_unitaryGroup_iff'.mp hU, one_mul]
        _ = jMat * (star (star A)).transpose := by simp),
    Matrix.mem_unitaryGroup_iff.mpr (by simpa using Matrix.mem_unitaryGroup_iff'.mp hU)⟩
  val_inv := Subtype.ext (Matrix.mem_unitaryGroup_iff.mp hU)
  inv_val := Subtype.ext (Matrix.mem_unitaryGroup_iff'.mp hU)

@[simp] lemma matrix_mkG (A : Mat) (hU hJ) : matrixOf (mkG A hU hJ) = A := rfl

@[simp] lemma matrix_mul (g h : G) : matrixOf (g * h) = matrixOf g * matrixOf h := rfl
@[simp] lemma matrix_one : matrixOf (1 : G) = 1 := rfl

lemma matrix_inj : Function.Injective (matrixOf (n := 2)) := fun _ _ h =>
  Units.ext (Subtype.ext h)

lemma matrix_inv (g : G) : matrixOf g⁻¹ = star (matrixOf g) := by
  have h : matrixOf g * star (matrixOf g) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp g.val.property.2
  calc
    matrixOf g⁻¹ = matrixOf g⁻¹ * (matrixOf g * star (matrixOf g)) := by rw [h, mul_one]
    _ = star (matrixOf g) := by
      rw [← mul_assoc, ← matrix_mul, inv_mul_cancel, matrix_one, one_mul]


lemma circle_star (z : Circle) : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := by
  rw [Circle.coe_inv]
  have h : (z : ℂ) * star (z : ℂ) = 1 := by
    change (z : ℂ) * (starRingEnd ℂ) z = 1
    rw [Complex.mul_conj, ← Complex.sq_norm, Circle.norm_coe]
    norm_num
  apply mul_left_cancel₀ (Circle.coe_ne_zero z)
  rwa [mul_inv_cancel₀ (Circle.coe_ne_zero z)]

lemma star_diagonal (a : JIdx → ℂ) :
    star (Matrix.diagonal a) = Matrix.diagonal (star a) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  · simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne,
      h, Ne.symm h]

lemma diag_transpose (a : JIdx → ℂ) :
    (Matrix.diagonal a).transpose = Matrix.diagonal a := by
  ext i j
  by_cases h : i = j
  · subst j
    rfl
  · simp [Matrix.transpose_apply, Matrix.diagonal_apply_ne, h, Ne.symm h]

lemma torus_unitary (t : Fin 2 → Circle) :
    torusDiagonal t ∈ Matrix.unitaryGroup JIdx ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [torusDiagonal, star_diagonal,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    have H (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
      rw [circle_star, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    cases i with
    | inl i => exact H (t i)
    | inr i => exact H ((t i)⁻¹)
  · simp [Matrix.one_apply, Matrix.diagonal_apply_ne _ h, h]

lemma torus_quat (t : Fin 2 → Circle) :
    torusDiagonal t * jMat = jMat * (star (torusDiagonal t)).transpose := by
  rw [torusDiagonal, star_diagonal,
    diag_transpose]
  ext i j
  cases i <;> cases j <;> simp [Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.J, Matrix.fromBlocks, circle_star, Matrix.one_apply]
  all_goals split <;> simp_all [mul_comm]

noncomputable def torusEmbed : (Fin 2 → Circle) →* G where
  toFun t := mkG (torusDiagonal t) (torus_unitary t) (torus_quat t)
  map_one' := matrix_inj (by
    simp [torusDiagonal])
  map_mul' t s := matrix_inj (by
    simp [torusDiagonal, Matrix.diagonal_mul_diagonal, mul_comm])

@[simp] lemma matrix_torusEmbed (t : Fin 2 → Circle) :
    matrixOf (torusEmbed t) = torusDiagonal t := rfl

lemma continuous_torusEmbed : @Continuous (Fin 2 → Circle) G inferInstance spTopology torusEmbed := by
  apply continuous_induced_rng.2
  change Continuous torusDiagonal
  apply continuous_pi fun i => continuous_pi fun j => ?_
  by_cases h : i = j
  · subst j
    simp only [torusDiagonal, Matrix.diagonal_apply_eq]
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  · simpa only [torusDiagonal, Matrix.diagonal_apply_ne _ h] using
      (continuous_const : Continuous (fun _ : Fin 2 → Circle => (0 : ℂ)))


def coord : JIdx → Fin 4
  | .inl i => ⟨i.val, by omega⟩
  | .inr i => ⟨i.val + 2, by omega⟩

def fromFour (a : Fin 4 → Fin 4 → ℂ) : Mat :=
  Matrix.of fun i j => a (coord i) (coord j)

def swapA : Mat := fromFour (rowFour ((rowFour 0 1 0 0)) ((rowFour 1 0 0 0)) ((rowFour 0 0 0 1)) ((rowFour 0 0 1 0)))
def flipA : Mat := fromFour (rowFour ((rowFour 0 0 (-1) 0)) ((rowFour 0 1 0 0)) ((rowFour 1 0 0 0)) ((rowFour 0 0 0 1)))
def flipB : Mat := fromFour (rowFour ((rowFour 1 0 0 0)) ((rowFour 0 0 0 (-1))) ((rowFour 0 0 1 0)) ((rowFour 0 1 0 0)))

lemma swapA_u : swapA ∈ Matrix.unitaryGroup JIdx ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swapA, fromFour, coord, rowFour, rowFive, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]

lemma swapA_j : swapA * jMat = jMat * (star swapA).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swapA, fromFour, coord, rowFour, rowFive, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.J, Matrix.fromBlocks, Fintype.sum_sum_type,
      Fin.sum_univ_two, Matrix.one_apply]

lemma flipA_u : flipA ∈ Matrix.unitaryGroup JIdx ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flipA, fromFour, coord, rowFour, rowFive, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]

lemma flipA_j : flipA * jMat = jMat * (star flipA).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flipA, fromFour, coord, rowFour, rowFive, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.J, Matrix.fromBlocks, Fintype.sum_sum_type,
      Fin.sum_univ_two, Matrix.one_apply]

lemma flipB_u : flipB ∈ Matrix.unitaryGroup JIdx ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flipB, fromFour, coord, rowFour, rowFive, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]

lemma flipB_j : flipB * jMat = jMat * (star flipB).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flipB, fromFour, coord, rowFour, rowFive, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.J, Matrix.fromBlocks, Fintype.sum_sum_type,
      Fin.sum_univ_two, Matrix.one_apply]

abbrev swapG := mkG swapA swapA_u swapA_j
abbrev flipG := mkG flipA flipA_u flipA_j
abbrev flipH := mkG flipB flipB_u flipB_j

def swapT (t : Fin 2 → Circle) : Fin 2 → Circle := ![t 1, t 0]
noncomputable def flipT (t : Fin 2 → Circle) : Fin 2 → Circle := ![(t 0)⁻¹, t 1]

lemma swap_commute (t : Fin 2 → Circle) :
    torusEmbed t * swapG = swapG * torusEmbed (swapT t) := by
  apply matrix_inj
  simp only [matrix_mul, matrix_torusEmbed, matrix_mkG, torusDiagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.diagonal_mul, Matrix.mul_diagonal, swapA, fromFour, coord, rowFour, rowFive, swapT]

lemma flip_commute (t : Fin 2 → Circle) :
    torusEmbed t * flipG = flipG * torusEmbed (flipT t) := by
  apply matrix_inj
  simp only [matrix_mul, matrix_torusEmbed, matrix_mkG, torusDiagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.diagonal_mul, Matrix.mul_diagonal, flipA, fromFour, coord, rowFour, rowFive, flipT,
      mul_comm]

lemma translate_weight {d : ℕ} (r : Representation ℂ G (Fin d → ℂ))
    {w w' : W} (hw : IsTorusWeight r w) (g : G) (f : (Fin 2 → Circle) → (Fin 2 → Circle))
    (commute : ∀ t, torusEmbed t * g = g * torusEmbed (f t))
    (chars : ∀ t, (∏ i : Fin 2, (f t i : ℂ) ^ w i) = ∏ i : Fin 2, (t i : ℂ) ^ w' i) :
    IsTorusWeight r w' := by
  obtain ⟨v, hv, h⟩ := hw
  refine ⟨r g v, ?_, ?_⟩
  · intro hn
    apply hv
    have H := congrArg (r g⁻¹) hn
    simpa [← Module.End.mul_apply, ← map_mul] using H
  · intro t u hu
    have he : u = torusEmbed t := matrix_inj (hu.trans (matrix_torusEmbed t).symm)
    subst u
    rw [← Module.End.mul_apply, ← map_mul, commute t, map_mul, Module.End.mul_apply,
      h (f t) _ (matrix_torusEmbed (f t)), map_smul, chars]

lemma swap_weight {d : ℕ} (r : Representation ℂ G (Fin d → ℂ))
    {w : W} (hw : IsTorusWeight r w) : IsTorusWeight r (![w 1, w 0] : W) := by
  apply translate_weight r hw swapG swapT swap_commute
  intro t
  simp [Fin.prod_univ_two, swapT, mul_comm]

lemma flip_weight {d : ℕ} (r : Representation ℂ G (Fin d → ℂ))
    {w : W} (hw : IsTorusWeight r w) : IsTorusWeight r (![-w 0, w 1] : W) := by
  apply translate_weight r hw flipG flipT flip_commute
  intro t
  simp [Fin.prod_univ_two, flipT, Circle.coe_inv, _root_.zpow_neg, _root_.inv_zpow]

lemma weight_coords {d : ℕ} {r : Representation ℂ G (Fin d → ℂ)}
    (high : IsHighestWeight r firstWeight) {w : W} (hw : IsTorusWeight r w) :
    (w 0 = 0 ∧ (w 1 = 1 ∨ w 1 = -1)) ∨
    (w 1 = 0 ∧ (w 0 = 1 ∨ w 0 = -1)) := by
  have B (u : W) (hu : IsTorusWeight r u) := (below_iff u firstWeight).1 (high.2 u hu)
  obtain ⟨h0, b, hb, he⟩ := B w hw
  have hn0 := (B _ (flip_weight r hw)).1
  have h1 := (B _ (swap_weight r hw)).1
  have hn1 := (B _ (flip_weight r (swap_weight r hw))).1
  simp [firstWeight_apply_zero, firstWeight_apply_one] at h0 hn0 h1 hn1 he
  omega


section CommonEigenvector

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Type} [CommMonoid A]

lemma common_eigenvector (r : Representation ℂ A V) (U : Submodule ℂ V)
    (hu : U ≠ ⊥) (stable : ∀ a v, v ∈ U → r a v ∈ U) :
    ∃ (v : V) (c : A → ℂ), v ∈ U ∧ v ≠ 0 ∧ ∀ a, r a v = c a • v := by
  classical
  let P (n : ℕ) := ∃ S : Submodule ℂ V, S ≤ U ∧ S ≠ ⊥ ∧
    (∀ a v, v ∈ S → r a v ∈ S) ∧ Module.finrank ℂ S = n
  have hex : ∃ n, P n := ⟨_, U, le_rfl, hu, stable, rfl⟩
  obtain ⟨S, hSU, hS, hstable, hdim⟩ := Nat.find_spec hex
  haveI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
  have allscalar (a : A) : ∃ c : ℂ, ∀ v ∈ S, r a v = c • v := by
    let f : Module.End ℂ S := (r a).restrict (hstable a)
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
    let T : Submodule ℂ V := (f.eigenspace c).map S.subtype
    have hTS : T ≤ S := by
      rintro _ ⟨v, _, rfl⟩
      exact v.property
    have hT : T ≠ ⊥ := by
      obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
      obtain ⟨hv, hn⟩ := Module.End.hasEigenvector_iff.mp hv
      intro H
      have hh : (v : V) ∈ T := ⟨v, hv, rfl⟩
      rw [H, Submodule.mem_bot] at hh
      exact hn (Subtype.ext hh)
    have hTstable (b : A) (v : V) (hv : v ∈ T) : r b v ∈ T := by
      obtain ⟨w, hw, rfl⟩ := hv
      refine ⟨⟨r b w, hstable b w w.property⟩, ?_, rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      have h := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw)
      change r a w = c • (w : V) at h
      apply Subtype.ext
      change r a (r b w) = c • r b w
      calc
        r a (r b w) = r (a * b) w := by rw [map_mul, Module.End.mul_apply]
        _ = r b (r a w) := by rw [mul_comm a b, map_mul, Module.End.mul_apply]
        _ = c • r b w := by rw [h, map_smul]
    have hEq : T = S := by
      by_contra hne
      have hl := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hTS hne)
      have hm := Nat.find_min' hex ⟨T, hTS.trans hSU, hT, hTstable, rfl⟩
      omega
    refine ⟨c, ?_⟩
    intro v hv
    have hvt : v ∈ T := by rwa [hEq]
    obtain ⟨w, hw, rfl⟩ := hvt
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw)
  obtain ⟨v, hv, hn⟩ := (Submodule.ne_bot_iff S).mp hS
  choose c hc using allscalar
  exact ⟨v, c, hSU hv, hn, fun a => hc a v hv⟩

end CommonEigenvector


open MeasureTheory

noncomputable abbrev period : ℝ := 2 * Real.pi

instance : Fact (0 < period) := ⟨by unfold period; positivity⟩

noncomputable def addCircleToCircle : Multiplicative (AddCircle period) →* Circle where
  toFun x := AddCircle.toCircle x.toAdd
  map_mul' x y := AddCircle.toCircle_add x.toAdd y.toAdd
  map_one' := by
    change AddCircle.toCircle (0 : AddCircle period) = 1
    apply mul_left_cancel (a := AddCircle.toCircle (0 : AddCircle period))
    rw [← AddCircle.toCircle_add, add_zero, mul_one]

lemma addCircle_surj : Function.Surjective (AddCircle.toCircle (T := period)) := by
  intro z
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  refine ⟨(x : AddCircle period), ?_⟩
  rw [AddCircle.toCircle_apply_mk]
  have h : 2 * Real.pi / period = 1 := div_self (Fact.out : 0 < period).ne'
  rw [h, one_mul]

lemma fourier_power (n : ℤ) (x : AddCircle period) :
    fourier n x = ((AddCircle.toCircle x : Circle) : ℂ) ^ n := by
  change ((AddCircle.toCircle (n • x) : Circle) : ℂ) = _
  rw [← Circle.coe_zpow]
  exact congrArg (fun z : Circle => (z : ℂ)) (map_zpow addCircleToCircle (Multiplicative.ofAdd x) n)

lemma fourier_nonzero_coeff (f : C(AddCircle period, ℂ)) (hf : f ≠ 0) :
    ∃ n : ℤ, fourierCoeff f n ≠ 0 := by
  by_contra! h
  let μ := AddCircle.haarAddCircle (T := period)
  have he := tsum_sq_fourierCoeff (ContinuousMap.toLp 2 μ ℂ f)
  have hzcoef (i : ℤ) :
      fourierCoeff (fun x => (ContinuousMap.toLp 2 μ ℂ f : Lp ℂ 2 μ) x) i = 0 :=
    (fourierCoeff_toLp f i).trans (h i)
  simp only [hzcoef, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), tsum_zero] at he
  have H := he.symm
  have ev := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f
  have eqi : (∫ x, ‖(ContinuousMap.toLp 2 μ ℂ f : Lp ℂ 2 μ) x‖ ^ 2 ∂μ) =
      ∫ x, ‖f x‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [ev] with x hx
    rw [hx]
  change (∫ x, ‖(ContinuousMap.toLp 2 μ ℂ f : Lp ℂ 2 μ) x‖ ^ 2 ∂μ) = 0 at H
  rw [eqi] at H
  have hc : Continuous (fun x => ‖f x‖ ^ 2) := f.continuous.norm.pow 2
  have hInt : Integrable (fun x => ‖f x‖ ^ 2) μ := by
    first
    | exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    | exact (⟨_, hc⟩ : C(AddCircle period, ℝ)).integrable
    | exact?
  have hz : (fun x => ‖f x‖ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hInt).1 H
  have hzz := (Continuous.ae_eq_iff_eq μ hc continuous_const).1 hz
  apply hf
  ext x
  have hv := congrFun hzz x
  change ‖f x‖ ^ 2 = (0 : ℝ) at hv
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f x)])

lemma circle_character (c : Circle → ℂ) (hc : Continuous c) (h1 : c 1 = 1)
    (hm : ∀ a b, c (a * b) = c a * c b) :
    ∃ n : ℤ, ∀ z, c z = (z : ℂ) ^ n := by
  let f : C(AddCircle period, ℂ) := ⟨c ∘ AddCircle.toCircle, hc.comp AddCircle.continuous_toCircle⟩
  have f0 : f 0 = 1 := by
    change c (addCircleToCircle 1) = 1
    rwa [map_one]
  have hf : f ≠ 0 := by
    intro h
    rw [h] at f0
    exact zero_ne_one f0
  obtain ⟨n, hn⟩ := fourier_nonzero_coeff f hf
  refine ⟨n, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := addCircle_surj z
  have htrans := integral_add_left_eq_self (μ := AddCircle.haarAddCircle (T := period))
    (fun t => fourier (-n) t * f t) x
  have hmul (a b : AddCircle period) : f (a + b) = f a * f b := by
    exact (congrArg c (AddCircle.toCircle_add a b)).trans (hm _ _)
  simp only [fourier_power, AddCircle.toCircle_add, Circle.coe_mul, mul_zpow, hmul] at htrans
  have hh (t : AddCircle period) :
      ((x.toCircle : ℂ) ^ (-n) * (t.toCircle : ℂ) ^ (-n)) * (f x * f t) =
        ((x.toCircle : ℂ) ^ (-n) * f x) * ((t.toCircle : ℂ) ^ (-n) * f t) := by ring
  simp_rw [hh, integral_const_mul] at htrans
  have hcoef : (∫ t, (t.toCircle : ℂ) ^ (-n) * f t ∂AddCircle.haarAddCircle) = fourierCoeff f n := by
    simp only [fourierCoeff, fourier_power, smul_eq_mul]
  rw [hcoef] at htrans
  have H : (x.toCircle : ℂ) ^ (-n) * f x = 1 := by
    apply mul_right_cancel₀ hn
    simpa using htrans
  rw [_root_.zpow_neg] at H
  have hpow : (x.toCircle : ℂ) ^ n ≠ 0 := zpow_ne_zero _ (Circle.coe_ne_zero _)
  change f x = _
  simpa using (inv_mul_eq_iff_eq_mul₀ hpow).mp H

lemma torus_weight_in (d : ℕ) (r : Representation ℂ G (Fin d → ℂ))
    (hcont : ∀ v, @Continuous G _ spTopology inferInstance (fun g => r g v))
    (U : Submodule ℂ (Fin d → ℂ)) (hu : U ≠ ⊥)
    (stable : ∀ t v, v ∈ U → r (torusEmbed t) v ∈ U) :
    ∃ (w : W) (v : Fin d → ℂ), v ∈ U ∧ v ≠ 0 ∧
      ∀ t, r (torusEmbed t) v = (∏ i : Fin 2, (t i : ℂ) ^ w i) • v := by
  obtain ⟨v, c, hvU, hv, hc⟩ := common_eigenvector (r.comp torusEmbed) U hu stable
  have hc' (t : Fin 2 → Circle) : r (torusEmbed t) v = c t • v := hc t
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have he (t : Fin 2 → Circle) : (r (torusEmbed t) v) j = c t * v j :=
    congrFun (hc' t) j
  have cont : Continuous c := by
    letI : TopologicalSpace G := spTopology
    have H (t : Fin 2 → Circle) : c t = (r (torusEmbed t) v) j / v j :=
      (eq_div_iff hj).2 (he t).symm
    rw [funext H]
    exact ((continuous_apply j).comp ((hcont v).comp continuous_torusEmbed)).div_const _
  have cm (t s : Fin 2 → Circle) : c (t * s) = c t * c s := by
    apply mul_right_cancel₀ hj
    calc
      c (t * s) * v j = (r (torusEmbed (t * s)) v) j := (he (t * s)).symm
      _ = (r (torusEmbed t) (r (torusEmbed s) v)) j := by
        rw [map_mul, map_mul, Module.End.mul_apply]
      _ = (c t * c s) * v j := by
        rw [hc' s, map_smul, hc' t, smul_smul, mul_comm (c s) (c t)] <;> rfl
  have co : c 1 = 1 := by
    apply mul_right_cancel₀ hj
    rw [← he 1, map_one, map_one, Module.End.one_apply, one_mul]
  let L (z : Circle) : Fin 2 → Circle := ![z, 1]
  let R (z : Circle) : Fin 2 → Circle := ![1, z]
  have hL : Continuous L := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [L] <;> fun_prop
  have hR : Continuous R := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [R] <;> fun_prop
  obtain ⟨a, ha⟩ := circle_character (c ∘ L) (cont.comp hL)
    (by
      change c (L 1) = 1
      have h : L 1 = 1 := by ext i; fin_cases i <;> rfl
      rwa [h])
    (by
      intro x y
      have h : L (x * y) = L x * L y := by ext i; fin_cases i <;> simp [L]
      simpa only [Function.comp_apply, h] using cm (L x) (L y))
  obtain ⟨b, hb⟩ := circle_character (c ∘ R) (cont.comp hR)
    (by
      change c (R 1) = 1
      have h : R 1 = 1 := by ext i; fin_cases i <;> rfl
      rwa [h])
    (by
      intro x y
      have h : R (x * y) = R x * R y := by ext i; fin_cases i <;> simp [R]
      simpa only [Function.comp_apply, h] using cm (R x) (R y))
  refine ⟨![a,b], v, hvU, hv, ?_⟩
  intro t
  have ht : L (t 0) * R (t 1) = t := by ext i; fin_cases i <;> simp [L, R]
  rw [hc']
  congr 1
  calc
    c t = c (L (t 0) * R (t 1)) := congrArg c ht.symm
    _ = c (L (t 0)) * c (R (t 1)) := cm _ _
    _ = _ := by
      rw [show c (L (t 0)) = (t 0 : ℂ) ^ a from ha _,
        show c (R (t 1)) = (t 1 : ℂ) ^ b from hb _]
      simp [Fin.prod_univ_two]


def pairing (v w : Vec) : ℂ := star v ⬝ᵥ w

lemma pairing_smul_left (c : ℂ) (v w : Vec) :
    pairing (c • v) w = star c * pairing v w := by
  simp [pairing, dotProduct, Finset.mul_sum, mul_assoc]
  ring

lemma pairing_smul_right (c : ℂ) (v w : Vec) :
    pairing v (c • w) = c * pairing v w := by
  simp [pairing, dotProduct, Finset.mul_sum, mul_left_comm]
  ring

lemma pairing_add_right (v w z : Vec) : pairing v (w + z) = pairing v w + pairing v z :=
  dotProduct_add _ _ _

lemma pairing_sub_right (v w z : Vec) : pairing v (w - z) = pairing v w - pairing v z := by
  simp [pairing, dotProduct, mul_sub, Finset.sum_sub_distrib]

lemma pairing_conj (v w : Vec) : star (pairing v w) = pairing w v := by
  simp [pairing, dotProduct, mul_comm]

lemma pairing_sub_left (v w z : Vec) : pairing (v - w) z = pairing v z - pairing w z := by
  rw [← pairing_conj z (v - w), pairing_sub_right, star_sub, pairing_conj, pairing_conj]

lemma pairing_quat (v w : Vec) : pairing (quat v) (quat w) = pairing w v := by
  simp [pairing, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, quat]
  ring

lemma pairing_pair (v : Vec) : pairing v (quat v) = 0 := by
  simp [pairing, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, quat]
  ring

lemma pairing_pair' (v : Vec) : pairing (quat v) v = 0 := by
  rw [← pairing_conj, pairing_pair, star_zero]

lemma pairing_re (v : Vec) : (pairing v v).re = ∑ i, Complex.normSq (v i) := by
  simp [pairing, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, mul_comm, Complex.mul_conj]

lemma pairing_nonzero {v : Vec} (hv : v ≠ 0) : pairing v v ≠ 0 := by
  intro h
  have H := congrArg Complex.re h
  rw [pairing_re, Complex.zero_re] at H
  apply hv
  funext i
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (v j))).1 H i (by simp))

lemma star_mulVec (A : Mat) (v : Vec) :
    star (A.mulVec v) = (star A).transpose.mulVec (star v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.star_eq_conjTranspose, mul_comm]

lemma pairing_mulVec (g : G) (v w : Vec) :
    pairing ((matrixOf g).mulVec v) ((matrixOf g).mulVec w) = pairing v w := by
  simp only [pairing, star_mulVec]
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul]
  have hu : star (matrixOf g) * matrixOf g = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp g.val.property.2
  rw [hu, Matrix.vecMul_one]

lemma quat_ne_zero {v : Vec} (hv : v ≠ 0) : quat v ≠ 0 := by
  intro h
  have H := congrArg quat h
  have H0 : quat 0 = 0 := by ext i; cases i <;> simp [quat]
  rw [quat_quat, H0, neg_eq_zero] at H
  exact hv H

lemma quat_add (v w : Vec) : quat (v + w) = quat v + quat w := by
  ext i
  cases i <;> simp [quat, add_comm]

lemma quat_sub (v w : Vec) : quat (v - w) = quat v - quat w := by
  ext i
  cases i <;> simp [quat] <;> ring

noncomputable def pairLin (v : Vec) : Vec →ₗ[ℂ] ℂ where
  toFun := pairing v
  map_add' := pairing_add_right v
  map_smul' c w := pairing_smul_right c v w

lemma pair_indep {v : Vec} (hv : v ≠ 0) : LinearIndependent ℂ (![v, quat v] : Fin 2 → Vec) := by
  rw [linearIndependent_fin2]
  refine ⟨quat_ne_zero hv, ?_⟩
  intro a ha
  have H := congrArg (pairing v) ha
  change pairing v (a • quat v) = pairing v v at H
  rw [pairing_smul_right, pairing_pair, mul_zero] at H
  exact pairing_nonzero hv H.symm

lemma pair_cross {v w : Vec} (h : pairing v w = 0) (h' : pairing (quat v) w = 0) :
    pairing v (quat w) = 0 ∧ pairing (quat v) (quat w) = 0 := by
  have H : pairing w (quat v) = 0 := by rw [← pairing_conj, h', star_zero]
  have hh := pairing_quat (quat v) w
  rw [quat_quat, ← neg_one_smul ℂ, pairing_smul_left, star_neg, star_one, neg_one_mul,
    H, neg_eq_zero] at hh
  exact ⟨hh, by rw [pairing_quat, ← pairing_conj, h, star_zero]⟩


noncomputable def stdRep : Representation ℂ G Vec where
  toFun g := Matrix.toLin' (matrixOf g)
  map_one' := by rw [matrix_one, Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [matrix_mul, Matrix.toLin'_mul]; rfl

lemma std_apply (g : G) (v : Vec) : stdRep g v = (matrixOf g).mulVec v := rfl

noncomputable def complementMap (v : Vec) : Vec →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi ![pairLin v, pairLin (quat v)]

lemma complement_mem (v w : Vec) : w ∈ (complementMap v).ker ↔
    pairing v w = 0 ∧ pairing (quat v) w = 0 := by
  simp [LinearMap.mem_ker, complementMap, funext_iff, Fin.forall_fin_two, pairLin]

lemma complement_nontrivial (v : Vec) : Nontrivial (complementMap v).ker := by
  have h := LinearMap.finrank_range_add_finrank_ker (complementMap v)
  have h' := Submodule.finrank_le (complementMap v).range
  have Vdim : Module.finrank ℂ Vec = 4 := by simp
  have Wdim : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
  rw [Vdim] at h
  rw [Wdim] at h'
  exact Module.nontrivial_of_finrank_pos (R := ℂ) (M := ↥(complementMap v).ker) (by omega)

lemma unit_eigenvalue (g : G) {v : Vec} {a : ℂ} (hv : v ≠ 0)
    (he : stdRep g v = a • v) : ‖a‖ = 1 := by
  have h := pairing_mulVec g v v
  rw [← std_apply, he, pairing_smul_left, pairing_smul_right, ← mul_assoc] at h
  have ha : star a * a = 1 := by
    apply mul_right_cancel₀ (pairing_nonzero hv)
    simpa using h
  rw [mul_comm, show star a = starRingEnd ℂ a from rfl, Complex.mul_conj] at ha
  have hreal := congrArg Complex.re ha
  simp only [Complex.ofReal_re, Complex.one_re] at hreal
  rw [← Complex.sq_norm] at hreal
  nlinarith [norm_nonneg a]

lemma exists_unit_eigenvector (g : G) (U : Submodule ℂ Vec) [Nontrivial U]
    (hs : ∀ v ∈ U, stdRep g v ∈ U) :
    ∃ (v : Vec) (a : Circle), v ∈ U ∧ v ≠ 0 ∧ stdRep g v = (a : ℂ) • v := by
  let f : Module.End ℂ U := (stdRep g).restrict hs
  obtain ⟨a, ha⟩ := f.exists_eigenvalue
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  obtain ⟨hve, hnv⟩ := Module.End.hasEigenvector_iff.mp hv
  have hv : (v : Vec) ≠ 0 := fun h => hnv (Subtype.ext h)
  have he : stdRep g v = a • (v : Vec) :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hve)
  refine ⟨v, ⟨a, ?_⟩, v.property, hv, he⟩
  change a ∈ Metric.sphere (0 : ℂ) 1
  simpa [Metric.mem_sphere, dist_zero_right] using unit_eigenvalue g hv he

lemma normalize_pair {v : Vec} (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ pairing (c • v) (c • v) = 1 := by
  have hn := pairing_nonzero hv
  have hr := pairing_re v
  have hz : (pairing v v).im = 0 := by
    have H := congrArg Complex.im (pairing_conj v v)
    simp at H
    linarith
  have hp : 0 < (pairing v v).re := by
    have hnon : 0 ≤ (pairing v v).re := by
      rw [hr]
      exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    by_contra! h
    apply hn
    exact Complex.ext (le_antisymm h hnon) hz
  let k := Real.sqrt (pairing v v).re
  have hk : k ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  refine ⟨(k : ℂ)⁻¹, inv_ne_zero (by exact_mod_cast hk), ?_⟩
  rw [pairing_smul_left, pairing_smul_right]
  have H : pairing v v = ((pairing v v).re : ℂ) := Complex.ext (by simp) (by simpa using hz)
  rw [H]
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsq : (k : ℂ) * (k : ℂ) = ((pairing v v).re : ℂ) := by
    exact_mod_cast (show k * k = (pairing v v).re by nlinarith [Real.sq_sqrt hp.le])
  rw [← hsq]
  have hc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  field_simp

def frameMat (v w : Vec) : Mat :=
  Matrix.of fun i j =>
    Sum.elim (fun k => (![v, w] : Fin 2 → Vec) k i)
      (fun k => (![quat v, quat w] : Fin 2 → Vec) k i) j

lemma frame_unitary (v w : Vec) (hv : pairing v v = 1) (hw : pairing w w = 1)
    (h1 : pairing v w = 0) (h2 : pairing (quat v) w = 0) :
    frameMat v w ∈ Matrix.unitaryGroup JIdx ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.2
  obtain ⟨h3, h4⟩ := pair_cross h1 h2
  have symmetry (x y : Vec) (h : pairing x y = 0) : pairing y x = 0 := by
    rw [← pairing_conj, h, star_zero]
  have entry (i j : JIdx) : (star (frameMat v w) * frameMat v w) i j =
      pairing (fun k => frameMat v w k i) (fun k => frameMat v w k j) := by
    simp [pairing, dotProduct, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply]
  ext i j
  rw [entry]
  fin_cases i <;> fin_cases j <;> norm_num [frameMat, Matrix.one_apply, hv, hw, h1, h2,
    h3, h4, symmetry _ _ h1, symmetry _ _ h2, symmetry _ _ h3, symmetry _ _ h4,
    pairing_quat, pairing_pair, pairing_pair']

lemma frame_symplectic (v w : Vec) :
    frameMat v w * jMat = jMat * (star (frameMat v w)).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frameMat, Matrix.J, Matrix.fromBlocks, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply, quat]

def frameG (v w : Vec) (hv : pairing v v = 1) (hw : pairing w w = 1)
    (h1 : pairing v w = 0) (h2 : pairing (quat v) w = 0) :=
  mkG (frameMat v w) (frame_unitary v w hv hw h1 h2) (frame_symplectic v w)

lemma eigenframe (g : G) {v : Vec} {a : Circle} (hv : pairing v v = 1)
    (ha : stdRep g v = (a : ℂ) • v) :
    ∃ (w : Vec) (b : Circle) (u : G), matrixOf u = frameMat v w ∧
      g * u = u * torusEmbed (![a,b] : Fin 2 → Circle) := by
  let U := (complementMap v).ker
  haveI : Nontrivial U := complement_nontrivial v
  have haq : stdRep g (quat v) = ((a⁻¹ : Circle) : ℂ) • quat v := by
    rw [std_apply, ← quat_mulVec, ← std_apply, ha, quat_smul, circle_star]
  have hstable : ∀ x ∈ U, stdRep g x ∈ U := by
    intro x hx
    have H (z : Vec) (k : Circle) (hz : stdRep g z = (k : ℂ) • z) (hp : pairing z x = 0) :
        pairing z (stdRep g x) = 0 := by
      have hh := pairing_mulVec g z x
      rw [← std_apply, ← std_apply, hz, pairing_smul_left, hp] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by simp [Circle.coe_ne_zero])
    obtain ⟨h1, h2⟩ := (complement_mem v x).1 hx
    exact (complement_mem v _).2 ⟨H v a ha h1, H (quat v) a⁻¹ haq h2⟩
  obtain ⟨w, b, hwU, hw, hb⟩ := exists_unit_eigenvector g U hstable
  obtain ⟨c, hc, hcw⟩ := normalize_pair hw
  let z := c • w
  have hz : z ∈ U := U.smul_mem c hwU
  obtain ⟨h1, h2⟩ := (complement_mem v z).1 hz
  have hzb : stdRep g z = (b : ℂ) • z := by
    simp [z, hb, smul_comm c (b : ℂ)]
  have hbq : stdRep g (quat z) = ((b⁻¹ : Circle) : ℂ) • quat z := by
    rw [std_apply, ← quat_mulVec, ← std_apply, hzb, quat_smul, circle_star]
  refine ⟨z, b, frameG v z hv hcw h1 h2, rfl, matrix_inj ?_⟩
  simp only [matrix_mul, matrix_torusEmbed, frameG, matrix_mkG, torusDiagonal]
  ext i j
  rw [Matrix.mul_diagonal]
  change stdRep g (fun k => frameMat v z k j) i = _
  fin_cases j
  · simpa [frameMat, mul_comm] using congrFun ha i
  · simpa [frameMat, mul_comm] using congrFun hzb i
  · simpa [frameMat, mul_comm] using congrFun haq i
  · simpa [frameMat, mul_comm] using congrFun hbq i

lemma torus_conjugate (g : G) : ∃ (u : G) (t : Fin 2 → Circle), g * u = u * torusEmbed t := by
  haveI : Nontrivial (⊤ : Submodule ℂ Vec) :=
    Submodule.nontrivial_iff_ne_bot.mpr top_ne_bot
  obtain ⟨v, a, _, hv, ha⟩ := exists_unit_eigenvector g (⊤ : Submodule ℂ Vec)
    (by simp)
  obtain ⟨c, hc, hcv⟩ := normalize_pair hv
  have h : stdRep g (c • v) = (a : ℂ) • (c • v) := by simp [ha, smul_comm c (a : ℂ)]
  obtain ⟨w, b, u, _, hu⟩ := eigenframe g hcv h
  exact ⟨u, ![a,b], hu⟩


lemma fixed_eigenvalue {d : ℕ} (r : Representation ℂ G (Fin d → ℂ))
    (hcont : ∀ v, @Continuous G _ spTopology inferInstance (fun g => r g v))
    (high : IsHighestWeight r firstWeight) (g : G) (v : Fin d → ℂ)
    (hv : v ≠ 0) (hfix : r g v = v) :
    ∃ x : Vec, x ≠ 0 ∧ stdRep g x = x := by
  obtain ⟨u, t, hu⟩ := torus_conjugate g
  let D := torusEmbed t
  let U := Module.End.eigenspace (r D) 1
  have ho : r u⁻¹ v ≠ 0 := by
    intro h
    have H := congrArg (r u) h
    exact hv (by simpa [← Module.End.mul_apply, ← map_mul] using H)
  have hconj : D * u⁻¹ = u⁻¹ * g := by
    calc
      D * u⁻¹ = u⁻¹ * (u * D) * u⁻¹ := by simp
      _ = u⁻¹ * g := by rw [← hu]; group
  have mymem : r u⁻¹ v ∈ U := by
    change r u⁻¹ v ∈ Module.End.eigenspace (r D) 1
    rw [Module.End.mem_eigenspace_iff, one_smul, ← Module.End.mul_apply, ← map_mul,
      hconj, map_mul, Module.End.mul_apply, hfix]
  have hU : U ≠ ⊥ := (Submodule.ne_bot_iff U).2 ⟨_, mymem, ho⟩
  have stab (s : Fin 2 → Circle) (y : Fin d → ℂ) (hy : y ∈ U) :
      r (torusEmbed s) y ∈ U := by
    change y ∈ Module.End.eigenspace (r D) 1 at hy
    change _ ∈ Module.End.eigenspace (r D) 1
    rw [Module.End.mem_eigenspace_iff, one_smul] at hy ⊢
    rw [← Module.End.mul_apply, ← map_mul, show D * torusEmbed s = torusEmbed s * D by
      simp only [D, ← map_mul, mul_comm t s], map_mul, Module.End.mul_apply, hy]
  obtain ⟨w, y, hyU, hy, hwt⟩ := torus_weight_in d r hcont U hU stab
  have HW : IsTorusWeight r w := by
    refine ⟨y, hy, fun s a h => ?_⟩
    rw [matrix_inj (h.trans (matrix_torusEmbed s).symm)]
    exact hwt s
  change y ∈ Module.End.eigenspace (r D) 1 at hyU
  rw [Module.End.mem_eigenspace_iff, one_smul] at hyU
  have hc : (∏ i : Fin 2, (t i : ℂ) ^ w i) = 1 := by
    exact (smul_left_injective ℂ hy) ((hwt t).symm.trans (hyU.trans (one_smul ℂ y).symm))
  have hj : ∃ j : Fin 2, t j = 1 := by
    simp only [Fin.prod_univ_two] at hc
    rcases weight_coords high HW with ⟨h0, h1 | h1⟩ | ⟨h1, h0 | h0⟩
    · exact ⟨1, Subtype.ext (by simpa [h0, h1] using hc)⟩
    · exact ⟨1, Subtype.ext (by simpa [h0, h1] using hc)⟩
    · exact ⟨0, Subtype.ext (by simpa [h0, h1] using hc)⟩
    · exact ⟨0, Subtype.ext (by simpa [h0, h1] using hc)⟩
  obtain ⟨j, hj⟩ := hj
  let e : Vec := Pi.single (.inl j) 1
  have he : e ≠ 0 := by
    intro hh
    have h := congrFun hh (Sum.inl j)
    simpa [e] using h
  have ft : stdRep D e = e := by
    ext i
    rw [std_apply, show matrixOf D = torusDiagonal t from matrix_torusEmbed t,
      torusDiagonal, Matrix.mulVec_diagonal]
    by_cases h : i = Sum.inl j
    · subst i
      simp [e, hj]
    · simp [e, Pi.single_eq_of_ne h]
  refine ⟨stdRep u e, ?_, ?_⟩
  · intro hn
    have H := congrArg (stdRep u⁻¹) hn
    exact he (by simpa [← Module.End.mul_apply, ← map_mul] using H)
  · rw [← Module.End.mul_apply, ← map_mul, hu, map_mul, Module.End.mul_apply, ft]


noncomputable abbrev diff (g : G) : Module.End ℂ Vec := stdRep g - LinearMap.id

lemma diff_eq (g : G) (v : Vec) : diff g v = stdRep g v - v := rfl

lemma dim_four : Module.finrank ℂ Vec = 4 := by simp

lemma plane_dim {v : Vec} (hv : v ≠ 0) : Module.finrank ℂ (Submodule.span ℂ
    (Set.range (![v, quat v] : Fin 2 → Vec))) = 2 := by
  simpa using finrank_span_eq_card (pair_indep hv)

lemma plane_le {v : Vec} {U : Submodule ℂ Vec} (h : v ∈ U) (hq : quat v ∈ U) :
    Submodule.span ℂ (Set.range (![v, quat v] : Fin 2 → Vec)) ≤ U := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact h
  · exact hq

lemma dim_ge_two {U : Submodule ℂ Vec} {v : Vec} (hv : v ≠ 0)
    (h : v ∈ U) (hq : quat v ∈ U) : 2 ≤ Module.finrank ℂ U := by
  rw [← plane_dim hv]
  exact Submodule.finrank_mono (plane_le h hq)

lemma quat_diff (g : G) (v : Vec) : quat (diff g v) = diff g (quat v) := by
  simp only [diff_eq, quat_sub, std_apply, quat_mulVec]

lemma ker_quat (g : G) {v : Vec} (h : v ∈ (diff g).ker) : quat v ∈ (diff g).ker := by
  rw [LinearMap.mem_ker, ← quat_diff, LinearMap.mem_ker.mp h]
  ext i
  cases i <;> simp [quat]

lemma range_quat (g : G) {v : Vec} (h : v ∈ (diff g).range) : quat v ∈ (diff g).range := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨quat w, (quat_diff g w).symm⟩

lemma kernel_dim_le (g : G) (hg : g ≠ 1) : Module.finrank ℂ (diff g).ker ≤ 2 := by
  have hh : (diff g).range ≠ ⊥ := by
    intro he
    have hz := LinearMap.range_eq_bot.mp he
    have hmat : stdRep g = Matrix.toLin' (1 : Mat) := by
      simpa using sub_eq_zero.mp hz
    exact hg (matrix_inj (by simpa only [matrix_one] using Matrix.toLin'.injective hmat))
  obtain ⟨v, h, hv⟩ := (Submodule.ne_bot_iff _).1 hh
  have hl := dim_ge_two hv h (range_quat g h)
  have he := LinearMap.finrank_range_add_finrank_ker (diff g)
  rw [dim_four] at he
  omega

lemma range_dim_le (g : G) {v : Vec} (hv : v ≠ 0) (h : stdRep g v = v) :
    Module.finrank ℂ (diff g).range ≤ 2 := by
  have hh : v ∈ (diff g).ker := LinearMap.mem_ker.mpr (sub_eq_zero.mpr h)
  have hl := dim_ge_two hv hh (ker_quat g hh)
  have he := LinearMap.finrank_range_add_finrank_ker (diff g)
  rw [dim_four] at he
  omega

lemma equals_plane {U : Submodule ℂ Vec} (hs : Module.finrank ℂ U ≤ 2)
    {v : Vec} (hv : v ≠ 0) (h : v ∈ U) (hq : quat v ∈ U) :
    Submodule.span ℂ (Set.range (![v, quat v] : Fin 2 → Vec)) = U :=
  Submodule.eq_of_le_of_finrank_le (plane_le h hq) (by rwa [plane_dim hv])

lemma fixed_iff_orth_range (g : G) (v : Vec) :
    stdRep g v = v ↔ ∀ z ∈ (diff g).range, pairing v z = 0 := by
  have H (z : Vec) : pairing v (diff g z) = pairing (diff g⁻¹ v) z := by
    rw [diff_eq, pairing_sub_right, diff_eq, pairing_sub_left]
    have h := pairing_mulVec g (stdRep g⁻¹ v) z
    simp only [← std_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply] at h
    rw [h]
  have hi : stdRep g v = v ↔ stdRep g⁻¹ v = v := by
    constructor <;> intro hx
    · have h := congrArg (stdRep g⁻¹) hx
      simpa [← Module.End.mul_apply, ← map_mul] using h.symm
    · have h := congrArg (stdRep g) hx
      simpa [← Module.End.mul_apply, ← map_mul] using h.symm
  rw [hi]
  constructor
  · intro hx z hz
    obtain ⟨w, rfl⟩ := hz
    rw [H, diff_eq, hx, sub_self]
    simp [pairing]
  · intro h
    have hz := h _ (LinearMap.mem_range_self (diff g) (diff g⁻¹ v))
    rw [H] at hz
    have hn : diff g⁻¹ v = 0 := by by_contra hn; exact pairing_nonzero hn hz
    exact sub_eq_zero.mp hn

lemma common_std_fixed (K : Subgroup G)
    (elementwise : ∀ g ∈ K, ∃ v : Vec, v ≠ 0 ∧ stdRep g v = v) :
    ∃ v : Vec, v ≠ 0 ∧ ∀ g ∈ K, stdRep g v = v := by
  classical
  by_cases hK : ∃ g ∈ K, g ≠ 1
  · obtain ⟨g, hg, hg1⟩ := hK
    obtain ⟨v, hv, hvg⟩ := elementwise g hg
    refine ⟨v, hv, ?_⟩
    intro h hh
    obtain ⟨x, hx, hfix⟩ := elementwise (g * h) (K.mul_mem hg hh)
    have hsame : diff h x = diff g⁻¹ x := by
      have H := congrArg (stdRep g⁻¹) hfix
      simp only [← Module.End.mul_apply, ← map_mul, ← mul_assoc, inv_mul_cancel,
        one_mul] at H
      exact congrArg (fun z : Vec => z - x) H
    by_cases hz : diff h x = 0
    · have hxh : stdRep h x = x := sub_eq_zero.mp hz
      have hxg : stdRep g x = x := by
        simpa [map_mul, Module.End.mul_apply, hxh] using hfix
      have hxg' : x ∈ (diff g).ker := LinearMap.mem_ker.mpr (sub_eq_zero.mpr hxg)
      have hxh' : x ∈ (diff h).ker := LinearMap.mem_ker.mpr hz
      have hl := equals_plane (kernel_dim_le g hg1) hx hxg' (ker_quat g hxg')
      have hle : (diff g).ker ≤ (diff h).ker :=
        hl ▸ plane_le hxh' (ker_quat h hxh')
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp
        (hle (LinearMap.mem_ker.mpr (sub_eq_zero.mpr hvg))))
    · have hrh : diff h x ∈ (diff h).range := ⟨x, rfl⟩
      have hrg : diff h x ∈ (diff g⁻¹).range := ⟨x, hsame.symm⟩
      obtain ⟨y, hy, hyh⟩ := elementwise h hh
      obtain ⟨w, hw, hwg⟩ := elementwise g⁻¹ (K.inv_mem hg)
      have eqh := equals_plane (range_dim_le h hy hyh) hz hrh (range_quat h hrh)
      have eqg := equals_plane (range_dim_le g⁻¹ hw hwg) hz hrg (range_quat g⁻¹ hrg)
      have invfix : stdRep g⁻¹ v = v := by
        have h := congrArg (stdRep g⁻¹) hvg
        simpa [← Module.End.mul_apply, ← map_mul] using h.symm
      apply (fixed_iff_orth_range h v).2
      rw [← eqh, eqg]
      exact (fixed_iff_orth_range g⁻¹ v).1 invfix
  · push_neg at hK
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have hh := congrFun h (Sum.inl (0 : Fin 2))
      simpa using hh
    · intro g hg
      rw [hK g hg, map_one, Module.End.one_apply]


abbrev ExtVec := Fin 5 → ℂ

noncomputable def extRead : Mat →ₗ[ℂ] ExtVec where
  toFun X := (rowFive (X (.inl 0) (.inl 1)) (X (.inl 0) (.inr 1)) (X (.inl 1) (.inr 0)) (X (.inr 0) (.inr 1)) (X (.inl 1) (.inr 1) - X (.inl 0) (.inr 0)))
  map_add' X Y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c X := by ext i; fin_cases i <;> simp <;> ring

def extMatrix (v : ExtVec) : Mat :=
  fromFour (rowFour ((rowFour 0 (v 0) 0 (v 1))) ((rowFour (-v 0) 0 (v 2) (v 4))) ((rowFour 0 (-v 2) 0 (v 3))) ((rowFour (-v 1) (-v 4) (-v 3) 0)))

noncomputable def extLift : ExtVec →ₗ[ℂ] Mat where
  toFun := extMatrix
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [extMatrix, fromFour, coord, rowFour, rowFive] <;> ring
  map_smul' c v := by ext i j; fin_cases i <;> fin_cases j <;> simp [extMatrix, fromFour, coord, rowFour, rowFive]

lemma extLift_apply (v : ExtVec) : extLift v = extMatrix v := rfl

lemma extRead_lift (v : ExtVec) : extRead (extLift v) = v := by
  ext i
  fin_cases i <;> simp [extRead, extLift, extMatrix, fromFour, coord, rowFour, rowFive]

lemma extRead_j : extRead jMat = 0 := by
  ext i
  fin_cases i <;> norm_num [extRead, rowFive, Matrix.J, Matrix.fromBlocks]

lemma extLift_skew (v : ExtVec) : (extLift v).transpose = -extLift v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [extLift, extMatrix, fromFour, coord, rowFour, rowFive]

lemma extRecover (X : Mat) (hX : X.transpose = -X) :
    extLift (extRead X) = X + X (.inl 0) (.inr 0) • jMat := by
  have skew (i j : JIdx) : X j i = -X i j := congrFun (congrFun hX i) j
  have diag (i : JIdx) : X i i = 0 := by
    have h := skew i i
    linear_combination h / 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extLift, extRead, extMatrix, fromFour, coord, rowFour, rowFive, Matrix.J, Matrix.fromBlocks,
      diag] <;> (try rw [skew]) <;>
      (try rw [skew (.inr 1) (.inl 1)]) <;> ring

noncomputable def extAct (g : G) : Mat →ₗ[ℂ] Mat where
  toFun X := matrixOf g * X * (matrixOf g).transpose
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma extAct_apply (g : G) (X : Mat) :
    extAct g X = matrixOf g * X * (matrixOf g).transpose := rfl

lemma extAct_one (X : Mat) : extAct 1 X = X := by simp [extAct_apply]

lemma extAct_mul (g h : G) (X : Mat) : extAct (g * h) X = extAct g (extAct h X) := by
  simp [extAct_apply, Matrix.transpose_mul, mul_assoc]

lemma extAct_j (g : G) : extAct g jMat = jMat := g.val.property.1

lemma extAct_skew (g : G) (X : Mat) (hX : X.transpose = -X) :
    (extAct g X).transpose = -extAct g X := by
  simp [extAct_apply, Matrix.transpose_mul, hX, mul_assoc]

noncomputable def extRep : Representation ℂ G ExtVec where
  toFun g := extRead.comp ((extAct g).comp extLift)
  map_one' := by
    apply LinearMap.ext
    intro v
    change extRead (extAct 1 (extLift v)) = v
    rw [extAct_one, extRead_lift]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    change extRead (extAct (g * h) (extLift v)) =
      extRead (extAct g (extLift (extRead (extAct h (extLift v)))))
    rw [extAct_mul, extRecover _ (extAct_skew _ _ (extLift_skew _)),
      map_add, map_smul, extAct_j, map_add, map_smul, extRead_j, smul_zero, add_zero]

lemma extRep_apply (g : G) (v : ExtVec) :
    extRep g v = extRead (extAct g (extLift v)) := rfl

lemma continuous_extRep (v : ExtVec) :
    @Continuous G _ spTopology inferInstance (fun g => extRep g v) := by
  have hg : @Continuous G _ spTopology inferInstance (matrixOf (n := 2)) :=
    continuous_induced_dom
  letI : TopologicalSpace G := spTopology
  have h (i j : JIdx) : Continuous (fun g : G => matrixOf g i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hg)
  apply continuous_pi
  intro i
  have hh (a b : JIdx) : Continuous (fun g => extAct g (extLift v) a b) := by
    simp only [extAct_apply, Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  fin_cases i <;> simp [extRep_apply, extRead, rowFive] <;> fun_prop

def extWeight : Fin 5 → W :=
  (rowFive (![1, 1]) (![1, -1]) (![-1, 1]) (![-1, -1]) (![0, 0]))

noncomputable def torusChar (w : W) (t : Fin 2 → Circle) : ℂ := ∏ j : Fin 2, (t j : ℂ) ^ w j

lemma extRep_torus (t : Fin 2 → Circle) (v : ExtVec) (i : Fin 5) :
    extRep (torusEmbed t) v i = torusChar (extWeight i) t * v i := by
  fin_cases i <;>
    simp [extRep_apply, extAct_apply, extRead, extLift, extMatrix, fromFour, coord, rowFour, rowFive,
      torusDiagonal, diag_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Fin.prod_univ_two, torusChar, extWeight, rowFive, Circle.coe_inv, Circle.coe_ne_zero] <;>
    field_simp [Circle.coe_ne_zero] <;> ring

lemma extWeight_zero : extWeight 0 = exteriorWeight := by
  ext i
  fin_cases i <;> norm_num [extWeight, rowFive, exteriorWeight, epsilon]


abbrev extBasis (i : Fin 5) : ExtVec := Pi.single i 1

lemma coordinate_mem {U : Submodule ℂ ExtVec} {A : Module.End ℂ ExtVec} {c : Fin 5 → ℂ}
    (stable : ∀ v ∈ U, A v ∈ U) (diag : ∀ v i, A v i = c i * v i)
    (inj : Function.Injective c) {v : ExtVec} (hv : v ∈ U) {i : Fin 5} (hi : v i ≠ 0) :
    extBasis i ∈ U := by
  classical
  have build (s : Finset (Fin 5)) :
      ∃ w ∈ U, ∀ j, w j = (∏ k ∈ s, (c j - c k)) * v j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v, hv, by simp⟩
    | @insert k s hk hs =>
      obtain ⟨w, hw, hwm⟩ := hs
      refine ⟨A w - c k • w, U.sub_mem (stable w hw) (U.smul_mem _ hw), ?_⟩
      intro j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, diag, Finset.prod_insert hk, hwm]
      ring
  obtain ⟨w, hw, hwm⟩ := build (Finset.univ.erase i)
  have he : w = w i • extBasis i := by
    ext j
    by_cases h : j = i
    · subst j
      simp
    · have hz : extBasis i j = 0 := Pi.single_eq_of_ne h _
      rw [Pi.smul_apply, hz, smul_zero, hwm,
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩) (sub_self _), zero_mul]
  have hw0 : w i ≠ 0 := by
    rw [hwm]
    apply mul_ne_zero _ hi
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun hh => (Finset.mem_erase.mp hj).1 (inj hh).symm)
  have H := U.smul_mem (w i)⁻¹ hw
  have Hscaled : (w i)⁻¹ • (w i • extBasis i) ∈ U :=
    congrArg (fun x : ExtVec => (w i)⁻¹ • x) he ▸ H
  simpa only [smul_smul, inv_mul_cancel₀ hw0, one_smul] using Hscaled

@[simp] lemma conj_three : (starRingEnd ℂ) (3 : ℂ) = 3 := map_natCast _ 3
@[simp] lemma conj_four : (starRingEnd ℂ) (4 : ℂ) = 4 := map_natCast _ 4
@[simp] lemma conj_five : (starRingEnd ℂ) (5 : ℂ) = 5 := map_natCast _ 5

def circleI : Circle := ⟨Complex.I, by
  change Complex.I ∈ Metric.sphere (0 : ℂ) 1
  simp [Metric.mem_sphere, dist_zero_right]⟩

noncomputable def circleR : Circle := ⟨3 / 5 + 4 / 5 * Complex.I, by
  change (3 / 5 + 4 / 5 * Complex.I : ℂ) ∈ Metric.sphere (0 : ℂ) 1
  rw [Metric.mem_sphere, dist_zero_right]
  have h : ‖(3 / 5 + 4 / 5 * Complex.I : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
      Complex.normSq_apply]
  nlinarith [norm_nonneg (3 / 5 + 4 / 5 * Complex.I : ℂ)]⟩

lemma circleI_val : (circleI : ℂ) = Complex.I := rfl
lemma circleR_val : (circleR : ℂ) = 3 / 5 + 4 / 5 * Complex.I := rfl
lemma circleI_inv : ((circleI⁻¹ : Circle) : ℂ) = -Complex.I := by
  rw [← circle_star, circleI_val]
  simp
lemma circleR_inv : ((circleR⁻¹ : Circle) : ℂ) = 3 / 5 - 4 / 5 * Complex.I := by
  rw [← circle_star, circleR_val]
  simp [sub_eq_add_neg]

noncomputable def specialT : Fin 2 → Circle := ![circleI, circleR]

set_option maxHeartbeats 600000 in
lemma distinct_extChar : Function.Injective (fun i => torusChar (extWeight i) specialT) := by
  let c (i : Fin 5) := torusChar (extWeight i) specialT
  have computed (i : Fin 5) :
      (c i).re + (c i).im = rowFive (-1/5 : ℝ) (7/5) (1/5) (-7/5) 1 i := by
    fin_cases i <;>
      norm_num [c, torusChar, extWeight, rowFive, Fin.prod_univ_two, specialT,
        circleI_val, circleR_val, ← Circle.coe_inv, circleI_inv, circleR_inv,
        Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  intro i j h
  change c i = c j at h
  have hv := congrArg (fun z : ℂ => z.re + z.im) h
  change (c i).re + (c i).im = (c j).re + (c j).im at hv
  rw [computed, computed] at hv
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [rowFive] at hv

noncomputable def rotateA : Mat := fromFour
  (rowFour ((rowFour (3/5) (-(4/5)) 0 0)) ((rowFour (4/5) (3/5) 0 0)) ((rowFour 0 0 (3/5) (-(4/5)))) ((rowFour 0 0 (4/5) (3/5))))

lemma rotateA_u : rotateA ∈ Matrix.unitaryGroup JIdx ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotateA, fromFour, coord, rowFour, rowFive, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]

lemma rotateA_j : rotateA * jMat = jMat * (star rotateA).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotateA, fromFour, coord, rowFour, rowFive, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.J, Matrix.fromBlocks, Fintype.sum_sum_type,
      Fin.sum_univ_two, Matrix.one_apply]

noncomputable def rotateG : G := mkG rotateA rotateA_u rotateA_j

set_option maxRecDepth 2000 in
lemma extMixes :
    extRep flipG (extBasis 0) 2 ≠ 0 ∧ extRep flipG (extBasis 2) 0 ≠ 0 ∧
    extRep flipH (extBasis 0) 1 ≠ 0 ∧ extRep flipH (extBasis 1) 0 ≠ 0 ∧
    extRep flipG (extBasis 1) 3 ≠ 0 ∧
    extRep flipG (extBasis 3) 1 ≠ 0 ∧
    extRep rotateG (extBasis 1) 4 ≠ 0 ∧ extRep rotateG (extBasis 4) 1 ≠ 0 := by
  have h21 : (2 : Fin 5) ≠ 1 := by decide
  have h41 : (4 : Fin 5) ≠ 1 := by decide
  have h24 : (2 : Fin 5) ≠ 4 := by decide
  have h14 : (1 : Fin 5) ≠ 4 := by decide
  norm_num [extRep_apply, extAct_apply, extRead, extLift, extMatrix, fromFour, coord, rowFour, rowFive,
    Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
    flipA, flipB, rotateG, rotateA, Pi.single_apply, h21, h41, h24, h14]

lemma extInvariant (U : Submodule ℂ ExtVec)
    (stable : ∀ g v, v ∈ U → extRep g v ∈ U) : U = ⊥ ∨ U = ⊤ := by
  classical
  by_cases hu : U = ⊥
  · exact Or.inl hu
  right
  have oneCoord {v : ExtVec} (hv : v ∈ U) {i : Fin 5} (hi : v i ≠ 0) :
      extBasis i ∈ U :=
    coordinate_mem (stable (torusEmbed specialT)) (extRep_torus specialT)
      distinct_extChar hv hi
  have moved (g : G) {i j : Fin 5} (h : extRep g (extBasis i) j ≠ 0)
      (hi : extBasis i ∈ U) : extBasis j ∈ U :=
    oneCoord (stable g _ hi) h
  obtain ⟨a, b, c, d, e, f, g, h⟩ := extMixes
  obtain ⟨v, hv, hnv⟩ := (Submodule.ne_bot_iff U).mp hu
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hnv (funext h)
  have ii := oneCoord hv hi
  have zero : extBasis 0 ∈ U := by
    fin_cases i
    · exact ii
    · exact moved flipH d ii
    · exact moved flipG b ii
    · exact moved flipH d (moved flipG f ii)
    · exact moved flipH d (moved rotateG h ii)
  have one := moved flipH c zero
  have all (j : Fin 5) : extBasis j ∈ U := by
    fin_cases j
    · exact zero
    · exact one
    · exact moved flipG a zero
    · exact moved flipG e one
    · exact moved rotateG g one
  rw [eq_top_iff]
  intro z _
  have hz : z = ∑ i : Fin 5, z i • extBasis i := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq']
  rw [hz]
  exact U.sum_mem fun i _ => U.smul_mem _ (all i)


lemma circle_power_injective {a b : ℤ}
    (h : ∀ t : Circle, (t : ℂ) ^ a = (t : ℂ) ^ b) : a = b := by
  by_contra hab
  have hn : (a - b : ℤ) ≠ 0 := sub_ne_zero.mpr hab
  let s : ℝ := Real.pi / ((a - b : ℤ) : ℝ)
  let t := Circle.exp s
  have ht : t ^ a = t ^ b := Subtype.ext (by simpa only [Circle.coe_zpow] using h t)
  have he : t ^ (a - b) = 1 := by rw [_root_.zpow_sub, ht, mul_inv_cancel]
  have hs : ((a - b : ℤ) : ℝ) * s = Real.pi := by
    have hc : ((a - b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hn
    dsimp [s]
    field_simp
  have hh : Circle.exp Real.pi = 1 := by
    simpa only [t, ← Circle.exp_intCast_mul, hs] using he
  have hn1 := congrArg (fun z : Circle => (z : ℂ)) hh
  norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at hn1

lemma torusChar_injective : Function.Injective (fun w : W => torusChar w) := by
  intro w w' h
  ext i
  apply circle_power_injective
  intro z
  fin_cases i
  · simpa [torusChar, Fin.prod_univ_two] using congrFun h (![z, 1] : Fin 2 → Circle)
  · simpa [torusChar, Fin.prod_univ_two] using congrFun h (![1, z] : Fin 2 → Circle)

lemma extHighest : IsHighestWeight extRep exteriorWeight := by
  refine ⟨?_, ?_⟩
  · refine ⟨extBasis 0, ?_, ?_⟩
    · intro h
      simpa using congrFun h (0 : Fin 5)
    · intro t g hg
      rw [matrix_inj (hg.trans (matrix_torusEmbed t).symm)]
      ext i
      rw [extRep_torus]
      by_cases h : i = 0
      · subst i; simp [extWeight_zero, torusChar]
      · simp [Pi.single_eq_of_ne h]
  · intro w hw
    obtain ⟨v, hv, h⟩ := hw
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hh
      exact hv (funext hh)
    have hchar : torusChar w = torusChar (extWeight i) := by
      funext t
      apply mul_right_cancel₀ hi
      have hh := congrFun (h t (torusEmbed t) (matrix_torusEmbed t)) i
      exact hh.symm.trans (extRep_torus t v i)
    have he := torusChar_injective hchar
    change Below w exteriorWeight
    rw [he, below_iff]
    fin_cases i
    · exact ⟨by norm_num [extWeight, rowFive, exteriorWeight_apply_zero], 0, by norm_num, by norm_num [extWeight, rowFive, exteriorWeight_apply_zero, exteriorWeight_apply_one]⟩
    · exact ⟨by norm_num [extWeight, rowFive, exteriorWeight_apply_zero], 1, by norm_num, by norm_num [extWeight, rowFive, exteriorWeight_apply_zero, exteriorWeight_apply_one]⟩
    · exact ⟨by norm_num [extWeight, rowFive, exteriorWeight_apply_zero], 1, by norm_num, by norm_num [extWeight, rowFive, exteriorWeight_apply_zero, exteriorWeight_apply_one]⟩
    · exact ⟨by norm_num [extWeight, rowFive, exteriorWeight_apply_zero], 2, by norm_num, by norm_num [extWeight, rowFive, exteriorWeight_apply_zero, exteriorWeight_apply_one]⟩
    · exact ⟨by norm_num [extWeight, rowFive, exteriorWeight_apply_zero], 1, by norm_num, by norm_num [extWeight, rowFive, exteriorWeight_apply_zero, exteriorWeight_apply_one]⟩

lemma ext_asModule_smul (c : ℂ) (g : G) (v : ExtVec) :
    MonoidAlgebra.single g c • extRep.asModuleEquiv.symm v =
      extRep.asModuleEquiv.symm (c • extRep g v) := by
  have h := Representation.single_smul extRep c g (extRep.asModuleEquiv.symm v)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

lemma extSimple : IsSimpleModule (MonoidAlgebra ℂ G) extRep.asModule := by
  haveI : Nontrivial extRep.asModule := extRep.asModuleEquiv.symm.injective.nontrivial
  refine (isSimpleModule_iff _ _).mpr ⟨?_⟩
  intro S
  let U : Submodule ℂ ExtVec :=
    { carrier := {v | extRep.asModuleEquiv.symm v ∈ S}
      zero_mem' := by simp
      add_mem' := by intro x y hx hy; exact S.add_mem hx hy
      smul_mem' := by
        intro c x hx
        change extRep.asModuleEquiv.symm x ∈ S at hx
        change extRep.asModuleEquiv.symm (c • x) ∈ S
        have h := S.smul_mem (MonoidAlgebra.single (1 : G) c) hx
        rw [ext_asModule_smul, map_one, Module.End.one_apply] at h
        exact h }
  have stab (g : G) (v : ExtVec) (hv : v ∈ U) : extRep g v ∈ U := by
    change extRep.asModuleEquiv.symm v ∈ S at hv
    change extRep.asModuleEquiv.symm (extRep g v) ∈ S
    have h := S.smul_mem (MonoidAlgebra.single g (1 : ℂ)) hv
    rw [ext_asModule_smul, one_smul] at h
    exact h
  rcases extInvariant U stab with h | h
  · left
    apply le_antisymm _ bot_le
    intro x hx
    have hh : extRep.asModuleEquiv x ∈ U := by
      change extRep.asModuleEquiv.symm (extRep.asModuleEquiv x) ∈ S
      simpa using hx
    rw [h, Submodule.mem_bot] at hh
    rw [Submodule.mem_bot]
    exact extRep.asModuleEquiv.injective (by simpa using hh)
  · right
    apply le_antisymm le_top
    intro x _
    have hh : extRep.asModuleEquiv x ∈ U := by simp [h]
    change extRep.asModuleEquiv.symm (extRep.asModuleEquiv x) ∈ S at hh
    simpa using hh

def wedge (v w : Vec) : Mat := Matrix.vecMulVec v w - Matrix.vecMulVec w v

lemma wedge_skew (v w : Vec) : (wedge v w).transpose = -wedge v w := by
  ext i j
  simp [wedge, Matrix.vecMulVec_apply]
  ring

lemma act_wedge (g : G) (v w : Vec) :
    extAct g (wedge v w) = wedge (stdRep g v) (stdRep g w) := by
  simp [extAct_apply, wedge, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_transpose, std_apply]

lemma action_read (g : G) (X : Mat) (hX : X.transpose = -X) :
    extRep g (extRead X) = extRead (extAct g X) := by
  rw [extRep_apply, extRecover X hX, map_add, map_smul, extAct_j, map_add, map_smul,
    extRead_j, smul_zero, add_zero]

lemma extFixed (K : Subgroup G) {v : Vec} (hv : v ≠ 0)
    (hf : ∀ g ∈ K, stdRep g v = v) : HasFixedVector K extRep := by
  obtain ⟨c, hc, hcv⟩ := normalize_pair hv
  let z := c • v
  have hfix (g : G) (hg : g ∈ K) : stdRep g z = z := by simp [z, hf g hg]
  have hfixq (g : G) (hg : g ∈ K) : stdRep g (quat z) = quat z := by
    rw [std_apply, ← quat_mulVec, ← std_apply, hfix g hg]
  let e : Vec := Pi.single (.inl 0) 1
  let f : Vec := Pi.single (.inr 0) 1
  have basis : extRead (wedge e f) ≠ 0 := by
    intro h
    have H := congrFun h (4 : Fin 5)
    change ((0 : ℂ) * 0 - 0 * 0) - (1 * 1 - 0 * 0) = 0 at H
    norm_num at H
  have ei : stdRep (1 : G) z = ((1 : Circle) : ℂ) • z := by simp
  obtain ⟨w, b, u, hu, _⟩ := eigenframe (1 : G) (v := z) hcv ei
  have he : stdRep u e = z := by
    ext i
    simp [std_apply, hu, frameMat, e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hf' : stdRep u f = quat z := by
    ext i
    simp [std_apply, hu, frameMat, f, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  refine ⟨extRead (wedge z (quat z)), ?_, ?_⟩
  · intro h
    have H : extRep u (extRead (wedge e f)) = 0 := by
      rw [action_read _ _ (wedge_skew _ _), act_wedge, he, hf', h]
    apply basis
    have hh := congrArg (extRep u⁻¹) H
    simpa [← Module.End.mul_apply, ← map_mul] using hh
  · intro g hg
    rw [action_read _ _ (wedge_skew _ _), act_wedge, hfix g hg, hfixq g hg]

theorem obstruction (K : Subgroup G) :
    Spherical K firstWeight → Spherical K exteriorWeight := by
  rintro ⟨d, ρ, hcont, _, ⟨v, hv, hfix⟩, hweight⟩
  have elementwise (g : G) (hg : g ∈ K) : ∃ x : Vec, x ≠ 0 ∧ stdRep g x = x :=
    fixed_eigenvalue ρ hcont hweight g v hv (hfix g hg)
  obtain ⟨x, hx, hxf⟩ := common_std_fixed K elementwise
  exact ⟨5, extRep, continuous_extRep, extSimple, extFixed K hx hxf, extHighest⟩


end OMA.Mo200917

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200917.main) := by
  intro h
  obtain ⟨K, _, hK⟩ := h 2 (by decide)
  have hfirst : OMA.Mo200917.Spherical K OMA.Mo200917.firstWeight :=
    (hK OMA.Mo200917.firstWeight).2 ⟨1, by simp [OMA.Mo200917.firstWeight]⟩
  exact OMA.Mo200917.exteriorWeight_not_on_ray
    ((hK OMA.Mo200917.exteriorWeight).1 (OMA.Mo200917.obstruction K hfirst))
