module

public import LetellierNam.Partitions
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Rat.Defs

/-!
# Highest-Weight Vectors in `Sym^r(⋀^2 E)` (`RESULT-1.md`, line 51)

This module formalizes the polynomial-ring highest-weight construction in
`Sym(⋀^2 E) ≅ ℚ[X_{a,b} : 0 ≤ a < b < d]` (`RESULT-1.md`, line 51):

* `SymWedge2 d := MvPolynomial (PairIdx d) ℚ` and antisymmetric generators `wedgeVar a b`.
* The canonical `ℚ`-algebra homomorphism `phiExt : SymWedge2 d →ₐ[ℚ] ExteriorAlgebra ℚ (Fin d → ℚ)`
  multiplying exterior pairs inside the even center of `⋀ E`.
* For each even column height `2k ≤ d`, the unnormalized antisymmetrization
  `vEven d k hk ∈ SymWedge2 d`, with:
  - `phiExt_vEven`: `Φ(v_k) = (2k)! · (e_0 ∧ ⋯ ∧ e_{2k-1}) ≠ 0`,
  - `vEven_ne_zero`: `v_k ≠ 0`,
  - `vEven_isHomogeneous`: `v_k` is homogeneous of degree `k`,
  - `matAction_vEven_of_upperTriangular`: for every upper triangular matrix `g`,
    `g · v_k = (∏_{i < 2k} g_{i,i}) • v_k`.
* For any partition `τ ⊢ n` and `d ≥ n`, the column product `vBeta τ d hd` of degree
  `r = τ.evenPairCount` (empty product `1` when `r = 0`), with:
  - `vBeta_ne_zero` (using that `SymWedge2 d` is an integral domain),
  - `vBeta_isHomogeneous`,
  - `vBeta_borel_weight`, `vBeta_diagonal_weight` (weight `β = evenRound τ`),
    and `vBeta_upperUnitriangular_inv` (invariance under the upper unitriangular group).
-/

@[expose] public section

namespace LetellierNam

open scoped BigOperators

/-! ### Polynomial model of `Sym(⋀^2 E)` -/

/-- Ordered pairs `(a, b)` with `a < b` in `Fin d`, indexing a basis of `⋀^2 E`. -/
abbrev PairIdx (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

/-- The symmetric algebra `Sym(⋀^2 E)` modeled as the polynomial ring `ℚ[X_{a,b} : a < b]`. -/
abbrev SymWedge2 (d : ℕ) := MvPolynomial (PairIdx d) ℚ

/-- Antisymmetric generator `e_a ∧ e_b` in `Sym(⋀^2 E)`. -/
noncomputable def wedgeVar {d : ℕ} (a b : Fin d) : SymWedge2 d :=
  if h : a < b then MvPolynomial.X ⟨(a, b), h⟩
  else if h' : b < a then - MvPolynomial.X ⟨(b, a), h'⟩
  else 0

@[simp] lemma wedgeVar_self {d : ℕ} (a : Fin d) : wedgeVar a a = 0 := by
  simp [wedgeVar]

lemma wedgeVar_swap {d : ℕ} (a b : Fin d) : wedgeVar b a = - wedgeVar a b := by
  unfold wedgeVar
  rcases lt_trichotomy a b with h | rfl | h
  · have hnot : ¬ b < a := not_lt.mpr (le_of_lt h)
    simp [h, hnot]
  · simp
  · have hnot : ¬ a < b := not_lt.mpr (le_of_lt h)
    simp [h, hnot]

lemma wedgeVar_isHomogeneous {d : ℕ} (a b : Fin d) :
    (wedgeVar a b).IsHomogeneous 1 := by
  unfold wedgeVar
  split_ifs
  · exact MvPolynomial.isHomogeneous_X ℚ _
  · exact (MvPolynomial.isHomogeneous_X ℚ _).neg
  · exact MvPolynomial.isHomogeneous_zero (PairIdx d) ℚ 1

/-! ### Canonical algebra map `Φ : Sym(⋀^2 E) → ⋀ E` -/

private lemma ext_ι_mul_swap {d : ℕ} (u v : Fin d → ℚ) :
    ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v =
      -(ExteriorAlgebra.ι ℚ v * ExteriorAlgebra.ι ℚ u) := by
  have h0 : ExteriorAlgebra.ι ℚ (u + v) * ExteriorAlgebra.ι ℚ (u + v) = 0 :=
    ExteriorAlgebra.ι_sq_zero (u + v)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_left h0

lemma ext_ι_mul_mem_center {d : ℕ} (u v : Fin d → ℚ) :
    ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v ∈
      Subalgebra.center ℚ (ExteriorAlgebra ℚ (Fin d → ℚ)) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using ExteriorAlgebra.induction with
  | algebraMap r =>
    exact Algebra.commutes r _
  | ι w =>
    calc ExteriorAlgebra.ι ℚ w * (ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v)
        = (ExteriorAlgebra.ι ℚ w * ExteriorAlgebra.ι ℚ u) * ExteriorAlgebra.ι ℚ v := by
            rw [mul_assoc]
      _ = (-(ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ w)) * ExteriorAlgebra.ι ℚ v := by
            rw [ext_ι_mul_swap w u]
      _ = -(ExteriorAlgebra.ι ℚ u * (ExteriorAlgebra.ι ℚ w * ExteriorAlgebra.ι ℚ v)) := by
            rw [neg_mul, mul_assoc]
      _ = -(ExteriorAlgebra.ι ℚ u * (-(ExteriorAlgebra.ι ℚ v * ExteriorAlgebra.ι ℚ w))) := by
            rw [ext_ι_mul_swap w v]
      _ = (ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v) * ExteriorAlgebra.ι ℚ w := by
            rw [mul_neg, neg_neg, mul_assoc]
  | mul a b ha hb =>
    calc a * b * (ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v)
        = a * (b * (ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v)) := by rw [mul_assoc]
      _ = a * ((ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v) * b) := by rw [hb]
      _ = (a * (ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v)) * b := by rw [← mul_assoc]
      _ = ((ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v) * a) * b := by rw [ha]
      _ = (ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v) * (a * b) := by rw [mul_assoc]
  | add a b ha hb =>
    rw [add_mul, mul_add, ha, hb]

/-- Standard basis vector `e_a` in `Fin d → ℚ`. -/
def stdBasisVec {d : ℕ} (a : Fin d) : Fin d → ℚ := Pi.single a 1

/-- Algebra homomorphism `Sym(⋀^2 E) → Z(⋀ E)` into the center of `⋀ E`. -/
noncomputable def phiCenter (d : ℕ) :
    SymWedge2 d →ₐ[ℚ] Subalgebra.center ℚ (ExteriorAlgebra ℚ (Fin d → ℚ)) :=
  MvPolynomial.aeval fun p : PairIdx d =>
    ⟨ExteriorAlgebra.ι ℚ (stdBasisVec p.1.1) * ExteriorAlgebra.ι ℚ (stdBasisVec p.1.2),
      ext_ι_mul_mem_center _ _⟩

/-- The canonical algebra map `Φ : Sym(⋀^2 E) → ⋀ E` multiplying exterior pairs (`RESULT-1.md`, line 51). -/
noncomputable def phiExt (d : ℕ) :
    SymWedge2 d →ₐ[ℚ] ExteriorAlgebra ℚ (Fin d → ℚ) :=
  (Subalgebra.val _).comp (phiCenter d)

lemma phiExt_wedgeVar {d : ℕ} (a b : Fin d) :
    phiExt d (wedgeVar a b) =
      ExteriorAlgebra.ι ℚ (stdBasisVec a) * ExteriorAlgebra.ι ℚ (stdBasisVec b) := by
  unfold wedgeVar
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, phiExt, phiCenter]
  · simp
  · have hnot : ¬ a < b := not_lt.mpr (le_of_lt h)
    simp only [hnot, ↓reduceDIte, h, map_neg, phiExt, phiCenter, AlgHom.comp_apply,
      MvPolynomial.aeval_X, Subalgebra.coe_val]
    exact (ext_ι_mul_swap (stdBasisVec a) (stdBasisVec b)).symm

private lemma prod_pairs_eq_ιMulti {d : ℕ} :
    ∀ (k : ℕ) (f : Fin (2 * k) → Fin d),
      phiExt d (∏ m : Fin k,
          wedgeVar (f ⟨2 * m.1, by omega⟩) (f ⟨2 * m.1 + 1, by omega⟩)) =
        ExteriorAlgebra.ιMulti ℚ (2 * k) (fun i => stdBasisVec (f i))
  | 0, f => by
    simp [ExteriorAlgebra.ιMulti_zero_apply]
  | k + 1, f => by
    rw [Fin.prod_univ_castSucc, map_mul]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hprev := prod_pairs_eq_ιMulti k (fun i : Fin (2 * k) => f ⟨i.1, by omega⟩)
    simp only at hprev
    rw [hprev, phiExt_wedgeVar]
    have hsplit : ExteriorAlgebra.ιMulti ℚ (2 * (k + 1)) (fun i => stdBasisVec (f i)) =
        ExteriorAlgebra.ιMulti ℚ (2 * k) (fun i : Fin (2 * k) => stdBasisVec (f ⟨i.1, by omega⟩)) *
          (ExteriorAlgebra.ι ℚ (stdBasisVec (f ⟨2 * k, by omega⟩)) *
            ExteriorAlgebra.ι ℚ (stdBasisVec (f ⟨2 * k + 1, by omega⟩))) := by
      simp only [ExteriorAlgebra.ιMulti_apply]
      have hlen : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hlist :
          List.ofFn (fun i : Fin (2 * (k + 1)) => ExteriorAlgebra.ι ℚ (stdBasisVec (f i))) =
            List.ofFn (fun i : Fin (2 * k) => ExteriorAlgebra.ι ℚ (stdBasisVec (f ⟨i.1, by omega⟩))) ++
              [ExteriorAlgebra.ι ℚ (stdBasisVec (f ⟨2 * k, by omega⟩)),
               ExteriorAlgebra.ι ℚ (stdBasisVec (f ⟨2 * k + 1, by omega⟩))] := by
        refine List.ext_getElem ?_ ?_
        · simp
        · intro idx h1 h2
          simp only [List.getElem_ofFn, List.length_ofFn] at h1 ⊢
          by_cases hlt : idx < 2 * k
          · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_ofFn]
            have hcases : idx - 2 * k = 0 ∨ idx - 2 * k = 1 := by omega
            rcases hcases with h0 | h1'
            · simp only [h0, List.getElem_cons_zero]
              congr 3; exact Fin.ext (show idx = 2 * k by omega)
            · simp only [h1', List.getElem_cons_succ, List.getElem_cons_zero]
              congr 3; exact Fin.ext (show idx = 2 * k + 1 by omega)
      rw [hlist, List.prod_append, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
    rw [hsplit]

/-! ### Even-column highest-weight vector `v_k` -/

/-- Unnormalized antisymmetrization `v_k ∈ Sym^k(⋀^2 E)` for an even column of height `2k`
(`RESULT-1.md`, line 51). -/
noncomputable def vEven (d k : ℕ) (hk : 2 * k ≤ d) : SymWedge2 d :=
  ∑ σ : Equiv.Perm (Fin (2 * k)),
    ((Equiv.Perm.sign σ : ℤ) : ℚ) •
      ∏ m : Fin k,
        wedgeVar ⟨(σ ⟨2 * m.1, by omega⟩).1, by omega⟩
                 ⟨(σ ⟨2 * m.1 + 1, by omega⟩).1, by omega⟩

@[simp] lemma vEven_zero (d : ℕ) : vEven d 0 (Nat.zero_le d) = 1 := by
  unfold vEven
  have h1 : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
    ext σ; simp [Subsingleton.elim σ 1]
  rw [h1, Finset.sum_singleton]
  simp

lemma vEven_isHomogeneous (d k : ℕ) (hk : 2 * k ≤ d) :
    (vEven d k hk).IsHomogeneous k := by
  unfold vEven
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [MvPolynomial.smul_eq_C_mul]
  have hprod := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin k))
    (fun m : Fin k => wedgeVar (⟨(σ ⟨2 * m.1, by omega⟩).1, by omega⟩ : Fin d)
      (⟨(σ ⟨2 * m.1 + 1, by omega⟩).1, by omega⟩ : Fin d))
    (fun _ => 1)
    (fun m _ => wedgeVar_isHomogeneous _ _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hprod
  simpa using (MvPolynomial.isHomogeneous_C (PairIdx d) ((Equiv.Perm.sign σ : ℤ) : ℚ)).mul hprod

/-- Image of `v_k` under `Φ : Sym(⋀^2 E) → ⋀ E` is `(2k)! · (e_0 ∧ ⋯ ∧ e_{2k-1})`
(`RESULT-1.md`, line 51). -/
theorem phiExt_vEven (d k : ℕ) (hk : 2 * k ≤ d) :
    phiExt d (vEven d k hk) =
      ((2 * k).factorial : ℚ) •
        ExteriorAlgebra.ιMulti ℚ (2 * k)
          (fun i : Fin (2 * k) => stdBasisVec (⟨i.1, by omega⟩ : Fin d)) := by
  unfold vEven
  rw [map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin (2 * k)),
      phiExt d (((Equiv.Perm.sign σ : ℤ) : ℚ) •
        ∏ m : Fin k,
          wedgeVar (⟨(σ ⟨2 * m.1, by omega⟩).1, by omega⟩ : Fin d)
                   (⟨(σ ⟨2 * m.1 + 1, by omega⟩).1, by omega⟩ : Fin d)) =
        ExteriorAlgebra.ιMulti ℚ (2 * k)
          (fun i : Fin (2 * k) => stdBasisVec (⟨i.1, by omega⟩ : Fin d)) := by
    intro σ
    rw [map_smul, prod_pairs_eq_ιMulti k (fun i => (⟨(σ i).1, by omega⟩ : Fin d))]
    have hperm := (ExteriorAlgebra.ιMulti ℚ (2 * k)).map_perm
      (fun i : Fin (2 * k) => stdBasisVec (⟨i.1, by omega⟩ : Fin d)) σ
    change ((Equiv.Perm.sign σ : ℤ) : ℚ) •
        ExteriorAlgebra.ιMulti ℚ (2 * k)
          ((fun i : Fin (2 * k) => stdBasisVec (⟨i.1, by omega⟩ : Fin d)) ∘ σ) = _
    rw [hperm]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, hsq, one_smul]
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ]

private lemma ιMulti_stdBasis_ne_zero (d m : ℕ) (hm : m ≤ d) :
    ExteriorAlgebra.ιMulti ℚ m (fun i : Fin m => stdBasisVec (⟨i.1, by omega⟩ : Fin d)) ≠ 0 := by
  let proj : (Fin d → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    { toFun := fun v j => v ⟨j.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let detAlt : (Fin d → ℚ) [⋀^Fin m]→ₗ[ℚ] ℚ :=
    (Matrix.detRowAlternating (R := ℚ) (n := Fin m)).compLinearMap proj
  let F : ∀ i : ℕ, (Fin d → ℚ) [⋀^Fin i]→ₗ[ℚ] ℚ :=
    fun i => if h : i = m then h ▸ detAlt else 0
  intro hzero
  have h1 := congrArg (ExteriorAlgebra.liftAlternating (R := ℚ) F) hzero
  rw [map_zero, ExteriorAlgebra.liftAlternating_apply_ιMulti] at h1
  simp only [F, ↓reduceDIte, detAlt, AlternatingMap.compLinearMap_apply] at h1
  change (Matrix.of fun i : Fin m => proj (stdBasisVec (⟨i.1, by omega⟩ : Fin d))).det = 0 at h1
  have hmat : (Matrix.of fun i : Fin m => proj (stdBasisVec (⟨i.1, by omega⟩ : Fin d))) =
      (1 : Matrix (Fin m) (Fin m) ℚ) := by
    ext i j
    simp only [Matrix.of_apply, proj, LinearMap.coe_mk, AddHom.coe_mk, stdBasisVec,
      Matrix.one_apply, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨j.1, by omega⟩ : Fin d) ≠ ⟨i.1, by omega⟩ := fun h =>
        hij (Fin.ext (congrArg Fin.val h).symm)
      simp [hij, hne]
  rw [hmat, Matrix.det_one] at h1
  exact one_ne_zero h1

theorem phiExt_vEven_ne_zero (d k : ℕ) (hk : 2 * k ≤ d) :
    phiExt d (vEven d k hk) ≠ 0 := by
  rw [phiExt_vEven]
  intro h
  have hfac : ((2 * k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hzero := (smul_eq_zero.mp h).resolve_left hfac
  exact ιMulti_stdBasis_ne_zero d (2 * k) hk hzero

theorem vEven_ne_zero (d k : ℕ) (hk : 2 * k ≤ d) : vEven d k hk ≠ 0 := by
  intro h
  have h0 := congrArg (phiExt d) h
  rw [map_zero] at h0
  exact phiExt_vEven_ne_zero d k hk h0

/-! ### Matrix action of `M_d(ℚ)` on `Sym(⋀^2 E)` and Borel highest weight -/

/-- Natural algebra endomorphism of `Sym(⋀^2 E)` induced by `g ∈ M_d(ℚ)` via
`e_a ∧ e_b ↦ (g e_a) ∧ (g e_b)`. -/
noncomputable def matAction {d : ℕ} (g : Matrix (Fin d) (Fin d) ℚ) :
    SymWedge2 d →ₐ[ℚ] SymWedge2 d :=
  MvPolynomial.aeval fun p : PairIdx d =>
    ∑ i : Fin d, ∑ j : Fin d, (g i p.1.1 * g j p.1.2) • wedgeVar i j

lemma matAction_wedgeVar {d : ℕ} (g : Matrix (Fin d) (Fin d) ℚ) (a b : Fin d) :
    matAction g (wedgeVar a b) =
      ∑ i : Fin d, ∑ j : Fin d, (g i a * g j b) • wedgeVar i j := by
  conv_lhs => unfold wedgeVar
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [h, ↓reduceDIte, matAction, MvPolynomial.aeval_X]
  · simp only [lt_self_iff_false, ↓reduceDIte, map_zero]
    have hneg :
        (∑ i : Fin d, ∑ j : Fin d, (g i a * g j a) • wedgeVar i j) =
          -(∑ i : Fin d, ∑ j : Fin d, (g i a * g j a) • wedgeVar i j) := by
      nth_rw 1 [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [wedgeVar_swap i j, smul_neg, neg_neg, mul_comm (g i a) (g j a)]
    have h2 : (2 : ℚ) • (∑ i : Fin d, ∑ j : Fin d, (g i a * g j a) • wedgeVar i j) = 0 := by
      rw [two_smul]
      nth_rw 2 [hneg]
      exact add_neg_cancel _
    exact ((smul_eq_zero.mp h2).resolve_left (by norm_num)).symm
  · have hnot : ¬ a < b := not_lt.mpr (le_of_lt h)
    simp only [hnot, ↓reduceDIte, h, map_neg, matAction, MvPolynomial.aeval_X]
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wedgeVar_swap i j, smul_neg, neg_neg, mul_comm (g j b) (g i a)]

/-- Predicate for upper triangular matrices in `M_d(ℚ)`. -/
def IsUpperTriangular {d : ℕ} (g : Matrix (Fin d) (Fin d) ℚ) : Prop :=
  ∀ i j : Fin d, j < i → g i j = 0

/-- Predicate for upper unitriangular matrices in `M_d(ℚ)` (`U_d`). -/
def IsUpperUnitriangular {d : ℕ} (g : Matrix (Fin d) (Fin d) ℚ) : Prop :=
  IsUpperTriangular g ∧ ∀ i : Fin d, g i i = 1

/-- Equiv splitting `Fin (2 * k) → α` into pairs `Fin k → α × α`. -/
private def finTwoMulEquiv {k : ℕ} (α : Type*) :
    (Fin k → α × α) ≃ (Fin (2 * k) → α) where
  toFun F i :=
    if i.1 % 2 = 0 then (F ⟨i.1 / 2, by omega⟩).1 else (F ⟨i.1 / 2, by omega⟩).2
  invFun f m := (f ⟨2 * m.1, by omega⟩, f ⟨2 * m.1 + 1, by omega⟩)
  left_inv F := by
    ext m
    · simp only [Nat.mul_mod_right, ↓reduceIte]
      have hdiv : 2 * m.1 / 2 = m.1 := by omega
      simp [hdiv]
    · simp only [show (2 * m.1 + 1) % 2 ≠ 0 by omega, ↓reduceIte]
      have hdiv : (2 * m.1 + 1) / 2 = m.1 := by omega
      simp [hdiv]
  right_inv f := by
    ext i
    dsimp only
    split_ifs with h
    · congr 1; apply Fin.ext; dsimp; omega
    · congr 1; apply Fin.ext; dsimp; omega

private lemma prod_smul_algebra {ι R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    (s : Finset ι) (c : ι → R) (f : ι → A) :
    ∏ i ∈ s, c i • f i = (∏ i ∈ s, c i) • ∏ i ∈ s, f i := by
  simp_rw [Algebra.smul_def]
  rw [Finset.prod_mul_distrib, map_prod]

private lemma prod_pairs_eq_fin {k : ℕ} {M : Type*} [CommMonoid M] (u : Fin (2 * k) → M) :
    (∏ m : Fin k, u ⟨2 * m.1, by omega⟩ * u ⟨2 * m.1 + 1, by omega⟩) =
      ∏ t : Fin (2 * k), u t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hih := ih (fun t : Fin (2 * k) => u ⟨t.1, by omega⟩)
    simp only at hih
    rw [hih]
    have hsplit : (∏ t : Fin (2 * (k + 1)), u t) =
        (∏ t : Fin (2 * k), u ⟨t.1, by omega⟩) *
          (u ⟨2 * k, by omega⟩ * u ⟨2 * k + 1, by omega⟩) := by
      have h1 : (Finset.univ : Finset (Fin (2 * (k + 1)))) =
          (Finset.univ.image (fun t : Fin (2 * k) => (⟨t.1, by omega⟩ : Fin (2 * (k + 1))))) ∪
            {⟨2 * k, by omega⟩, ⟨2 * k + 1, by omega⟩} := by
        ext t
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton, true_iff]
        by_cases hlt : t.1 < 2 * k
        · left; exact ⟨⟨t.1, hlt⟩, trivial, Fin.ext rfl⟩
        · right
          have hcases : t.1 = 2 * k ∨ t.1 = 2 * k + 1 := by omega
          rcases hcases with h | h
          · left; exact Fin.ext h
          · right; exact Fin.ext h
      have hdisj : Disjoint
          (Finset.univ.image (fun t : Fin (2 * k) => (⟨t.1, by omega⟩ : Fin (2 * (k + 1)))))
          ({⟨2 * k, by omega⟩, ⟨2 * k + 1, by omega⟩} : Finset (Fin (2 * (k + 1)))) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hx with ⟨t, rfl⟩
        rcases hy with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
      have hne : (⟨2 * k, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * k + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [h1, Finset.prod_union hdisj,
        Finset.prod_image (g := fun t : Fin (2 * k) => (⟨t.1, by omega⟩ : Fin (2 * (k + 1))))
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h)),
        Finset.prod_pair hne]
    rw [hsplit]

/-- Borel highest-weight action on `v_k`: every upper triangular matrix `g` scales `v_k` by
`∏_{i < 2k} g_{i, i}`. -/
theorem matAction_vEven_of_upperTriangular {d k : ℕ} (hk : 2 * k ≤ d)
    {g : Matrix (Fin d) (Fin d) ℚ} (hg : IsUpperTriangular g) :
    matAction g (vEven d k hk) =
      (∏ i : Fin (2 * k), g ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) • vEven d k hk := by
  let emb : Fin (2 * k) → Fin d := fun i => ⟨i.1, by omega⟩
  have hsum_restrict : ∀ f : Fin d → SymWedge2 d,
      (∀ i : Fin d, 2 * k ≤ i.1 → f i = 0) →
        ∑ i : Fin d, f i = ∑ i : Fin (2 * k), f (emb i) := by
    intro f hf
    have hfilt : ∑ i : Fin d, f i = ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < 2 * k), f i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hf i hnot
    rw [hfilt]
    symm
    refine Finset.sum_nbij emb ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _; simp [emb]
    · intro x _ y _ h; exact Fin.ext (by simpa [emb] using congrArg Fin.val h)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hwedge : ∀ a b : Fin (2 * k),
      matAction g (wedgeVar (emb a) (emb b)) =
        ∑ p : Fin (2 * k) × Fin (2 * k),
          (g (emb p.1) (emb a) * g (emb p.2) (emb b)) • wedgeVar (emb p.1) (emb p.2) := by
    intro a b
    rw [matAction_wedgeVar]
    have h1 := hsum_restrict (fun i => ∑ j : Fin d, (g i (emb a) * g j (emb b)) • wedgeVar i j)
      (fun i hi => by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hlt : emb a < i := show a.1 < i.1 by omega
        rw [hg i (emb a) hlt, zero_mul, zero_smul])
    rw [h1]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hsum_restrict (fun j => (g (emb i) (emb a) * g j (emb b)) • wedgeVar (emb i) j)
      (fun j hj => by
        have hlt : emb b < j := show b.1 < j.1 by omega
        rw [hg j (emb b) hlt, mul_zero, zero_smul])
  -- Expand `matAction g (vEven d k hk)` as a sum over `f : Fin (2*k) → Fin (2*k)`.
  unfold vEven
  rw [map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin (2 * k)),
      matAction g (((Equiv.Perm.sign σ : ℤ) : ℚ) •
        ∏ m : Fin k, wedgeVar (emb (σ ⟨2 * m.1, by omega⟩)) (emb (σ ⟨2 * m.1 + 1, by omega⟩))) =
        ∑ f : Fin (2 * k) → Fin (2 * k),
          (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ t : Fin (2 * k), g (emb (f t)) (emb (σ t))) •
            ∏ m : Fin k, wedgeVar (emb (f ⟨2 * m.1, by omega⟩)) (emb (f ⟨2 * m.1 + 1, by omega⟩)) := by
    intro σ
    rw [map_smul, map_prod]
    simp_rw [hwedge]
    rw [Fintype.prod_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (finTwoMulEquiv (Fin (2 * k))) _ _ fun F => ?_
    rw [prod_smul_algebra, smul_smul]
    congr 1
    · congr 1
      have hF : ∀ m : Fin k,
          (finTwoMulEquiv (Fin (2 * k)) F ⟨2 * m.1, by omega⟩ = (F m).1) ∧
          (finTwoMulEquiv (Fin (2 * k)) F ⟨2 * m.1 + 1, by omega⟩ = (F m).2) := fun m => by
        constructor
        · simp [finTwoMulEquiv, show 2 * m.1 / 2 = m.1 by omega]
        · simp [finTwoMulEquiv, show (2 * m.1 + 1) / 2 = m.1 by omega]
      rw [← prod_pairs_eq_fin (fun t => g (emb (finTwoMulEquiv (Fin (2 * k)) F t)) (emb (σ t)))]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [(hF m).1, (hF m).2]
    · refine Finset.prod_congr rfl fun m _ => ?_
      have h1 : finTwoMulEquiv (Fin (2 * k)) F ⟨2 * m.1, by omega⟩ = (F m).1 := by
        simp [finTwoMulEquiv, show 2 * m.1 / 2 = m.1 by omega]
      have h2 : finTwoMulEquiv (Fin (2 * k)) F ⟨2 * m.1 + 1, by omega⟩ = (F m).2 := by
        simp [finTwoMulEquiv, show (2 * m.1 + 1) / 2 = m.1 by omega]
      rw [h1, h2]
  rw [Finset.sum_congr rfl fun σ _ => hterm σ]
  rw [Finset.sum_comm]
  -- Evaluate the inner sum over `σ` as `det (fun t u => g (emb (f t)) (emb u))`.
  let M₀ : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ := fun t u => g (emb t) (emb u)
  have hM₀_ut : M₀.BlockTriangular id := by
    intro i j hij
    exact hg (emb i) (emb j) (show j.1 < i.1 from hij)
  have hdet_M₀ : M₀.det = ∏ i : Fin (2 * k), g (emb i) (emb i) :=
    Matrix.det_of_isUpperTriangular hM₀_ut
  have hcoeff : ∀ f : Fin (2 * k) → Fin (2 * k),
      ∑ σ : Equiv.Perm (Fin (2 * k)),
        ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ t : Fin (2 * k), g (emb (f t)) (emb (σ t)) =
        (Matrix.of fun t u => g (emb (f t)) (emb u)).det := by
    intro f
    let Mf : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ := fun t u => g (emb (f t)) (emb u)
    change _ = Mf.det
    rw [← Matrix.det_transpose Mf, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  have hinner : ∀ f : Fin (2 * k) → Fin (2 * k),
      (∑ σ : Equiv.Perm (Fin (2 * k)),
        (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ t : Fin (2 * k), g (emb (f t)) (emb (σ t))) •
          ∏ m : Fin k, wedgeVar (emb (f ⟨2 * m.1, by omega⟩)) (emb (f ⟨2 * m.1 + 1, by omega⟩))) =
        ((Matrix.of fun t u => g (emb (f t)) (emb u)).det) •
          ∏ m : Fin k, wedgeVar (emb (f ⟨2 * m.1, by omega⟩)) (emb (f ⟨2 * m.1 + 1, by omega⟩)) := by
    intro f
    rw [← Finset.sum_smul, hcoeff f]
  simp_rw [hinner]
  -- Non-injective `f` have zero determinant; injective `f` are permutations `e ∈ S_{2k}`.
  have hfilter : ∑ f : Fin (2 * k) → Fin (2 * k),
      (Matrix.of fun t u => g (emb (f t)) (emb u)).det •
        ∏ m : Fin k, wedgeVar (emb (f ⟨2 * m.1, by omega⟩)) (emb (f ⟨2 * m.1 + 1, by omega⟩)) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * k) → Fin (2 * k) => Function.Injective f),
        (Matrix.of fun t u => g (emb (f t)) (emb u)).det •
          ∏ m : Fin k, wedgeVar (emb (f ⟨2 * m.1, by omega⟩)) (emb (f ⟨2 * m.1 + 1, by omega⟩)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hdup : ∃ t₁ t₂ : Fin (2 * k), t₁ ≠ t₂ ∧ f t₁ = f t₂ := by
      by_contra hall
      push Not at hall
      exact hnot fun a b hab => by_contra fun hne => hne (by exact absurd hab (hall a b hne))
    rcases hdup with ⟨t₁, t₂, hne, hfeq⟩
    have hdet0 : (Matrix.of fun t u => g (emb (f t)) (emb u)).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext u; simp [hfeq])
    rw [hdet0, zero_smul]
  rw [hfilter, Finset.smul_sum]
  symm
  refine Finset.sum_nbij (fun e : Equiv.Perm (Fin (2 * k)) => (e : Fin (2 * k) → Fin (2 * k)))
    ?_ ?_ ?_ ?_
  · intro e _; simp [e.injective]
  · intro e₁ _ e₂ _ h; exact Equiv.coe_fn_injective h
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), Finset.mem_univ _, rfl⟩
  · intro e _
    have hsub : (Matrix.of fun t u => g (emb (e t)) (emb u)) = M₀.submatrix e id := rfl
    rw [hsub, Matrix.det_permute, hdet_M₀, smul_smul]
    congr 1
    exact mul_comm _ _

/-! ### Partition highest-weight vector `v_β ∈ Sym^r(⋀^2 E)` -/

/-- The column product `v_β = ∏_j v_{⌊τ'_j / 2⌋} ∈ Sym^r(⋀^2 E)` for `τ ⊢ n` and `d ≥ n`
(`RESULT-1.md`, line 51). Uses empty product `1` when `r = 0`. -/
noncomputable def vBeta {n : ℕ} (τ : Part n) (d : ℕ) (hd : n ≤ d) : SymWedge2 d :=
  ∏ j ∈ Finset.range n,
    vEven d (τ.colLen j / 2) (by
      have hcol : τ.colLen j ≤ n := by
        have := Part.colLen_le_card τ.diag j
        rwa [τ.card_eq] at this
      omega)

/-- `v_β ≠ 0` because `Sym(⋀^2 E)` is a polynomial ring (integral domain) and each factor is
nonzero (`RESULT-1.md`, line 51). -/
theorem vBeta_ne_zero {n : ℕ} (τ : Part n) (d : ℕ) (hd : n ≤ d) :
    vBeta τ d hd ≠ 0 := by
  unfold vBeta
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact vEven_ne_zero d (τ.colLen j / 2) _

/-- `v_β` is homogeneous of degree `r = τ.evenPairCount`. -/
theorem vBeta_isHomogeneous {n : ℕ} (τ : Part n) (d : ℕ) (hd : n ≤ d) :
    (vBeta τ d hd).IsHomogeneous τ.evenPairCount := by
  unfold vBeta Part.evenPairCount
  exact MvPolynomial.IsHomogeneous.prod (Finset.range n) _ _ fun j _ =>
    vEven_isHomogeneous d (τ.colLen j / 2) _

private lemma count_cols_gt_eq_rowLen_evenRound {n : ℕ} (τ : Part n) (i : ℕ) :
    ((Finset.range n).filter (fun j => i < 2 * (τ.colLen j / 2))).card =
      (Part.evenRound τ).rowLen i := by
  change _ = (Part.evenRound τ).diag.rowLen i
  rw [(Part.evenRound τ).diag.rowLen_eq_card]
  refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rw [YoungDiagram.mem_row_iff]
    exact ⟨(Part.mem_evenRound_iff τ i j).mpr hj.2, rfl⟩
  · intro j₁ _ j₂ _ h; exact congrArg Prod.snd h
  · intro c hc
    rw [YoungDiagram.mem_row_iff] at hc
    rcases c with ⟨i', j⟩
    dsimp only at hc
    rcases hc with ⟨hmem, hi'⟩
    subst hi'
    have hlt : i' < 2 * (τ.colLen j / 2) := (Part.mem_evenRound_iff τ i' j).mp hmem
    have hjn : j < n := by
      by_contra hge
      have h0 : τ.colLen j = 0 := Part.colLen_eq_zero_of_ge τ.diag (by rw [τ.card_eq]; omega)
      omega
    exact ⟨j, by simp [hjn, hlt], rfl⟩

/-- Borel highest-weight theorem (`RESULT-1.md`, line 51): every upper triangular matrix `g`
acts on `v_β` by the character `∏_i g_{i, i}^{β_i}` of weight `β = evenRound τ`. -/
theorem vBeta_borel_weight {n : ℕ} (τ : Part n) (d : ℕ) (hd : n ≤ d)
    {g : Matrix (Fin d) (Fin d) ℚ} (hg : IsUpperTriangular g) :
    matAction g (vBeta τ d hd) =
      (∏ i : Fin d, (g i i) ^ ((Part.evenRound τ).rowLen i.1)) • vBeta τ d hd := by
  unfold vBeta
  rw [map_prod]
  have hfact : ∀ j ∈ Finset.range n,
      matAction g (vEven d (τ.colLen j / 2) (by
        have hcol : τ.colLen j ≤ n := by
          have := Part.colLen_le_card τ.diag j
          rwa [τ.card_eq] at this
        omega)) =
        (∏ i : Fin d, if i.1 < 2 * (τ.colLen j / 2) then g i i else 1) •
          vEven d (τ.colLen j / 2) (by
            have hcol : τ.colLen j ≤ n := by
              have := Part.colLen_le_card τ.diag j
              rwa [τ.card_eq] at this
            omega) := by
    intro j _
    rw [matAction_vEven_of_upperTriangular _ hg]
    congr 1
    rw [← Finset.prod_filter]
    refine Finset.prod_nbij (fun i : Fin (2 * (τ.colLen j / 2)) => (⟨i.1, by
      have hcol : τ.colLen j ≤ n := by
        have := Part.colLen_le_card τ.diag j
        rwa [τ.card_eq] at this
      omega⟩ : Fin d)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _; simp
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [Finset.prod_congr rfl hfact, prod_smul_algebra]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter, Finset.prod_const, count_cols_gt_eq_rowLen_evenRound]

/-- Diagonal torus weight of `v_β` is exact partition weight `β = evenRound τ`. -/
theorem vBeta_diagonal_weight {n : ℕ} (τ : Part n) (d : ℕ) (hd : n ≤ d) (t : Fin d → ℚ) :
    matAction (Matrix.diagonal t) (vBeta τ d hd) =
      (∏ i : Fin d, (t i) ^ ((Part.evenRound τ).rowLen i.1)) • vBeta τ d hd := by
  have hut : IsUpperTriangular (Matrix.diagonal t) := fun i j hij =>
    Matrix.diagonal_apply_ne t (ne_of_gt hij)
  simpa [Matrix.diagonal_apply_eq] using vBeta_borel_weight τ d hd hut

/-- `v_β` is invariant under the entire upper unitriangular group `U_d` (`RESULT-1.md`, line 51). -/
theorem vBeta_upperUnitriangular_inv {n : ℕ} (τ : Part n) (d : ℕ) (hd : n ≤ d)
    {u : Matrix (Fin d) (Fin d) ℚ} (hu : IsUpperUnitriangular u) :
    matAction u (vBeta τ d hd) = vBeta τ d hd := by
  rw [vBeta_borel_weight τ d hd hu.1]
  have h1 : (∏ i : Fin d, (u i i) ^ ((Part.evenRound τ).rowLen i.1)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [hu.2 i, one_pow]
  rw [h1, one_smul]

end LetellierNam
