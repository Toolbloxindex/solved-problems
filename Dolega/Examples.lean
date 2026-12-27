module

public import Dolega.MainTheorem
public import Dolega.SrAction
public import Dolega.OddFreeLieQI

@[expose] public section

/-!
# Concrete Controls, Exact Low-Order Evaluations, and Non-Vacuity Witnesses

This module verifies concrete numerical, combinatorial, and algebraic controls directly from the
verbatim definitions across `Dolega`:

1. **Unconditional `HasPerfectPairing` non-vacuity witnesses** directly on `ProcesiQuot` and
   `BlockProcesi`:
   - `procesiQuot_rank1_hasPerfectPairing`: rank `1` over ANY commutative ring `S`.
   - `procesiQuot_rank2_prod_hasPerfectPairing`: rank `2` (`S × S`, `L = Fin 2`, Gram matrix
     `diag(1, -1)`) over ANY commutative ring `S`.
   - `blockProcesi_empty_hasPerfectPairing` and `blockProcesi_singleton_hasPerfectPairing`:
     unconditional `HasPerfectPairing (BaseRing r)` for EVERY empty block `λ_B = ∅` and EVERY
     single-box block `λ_B = (1)` (directly witnessing field 1 of `HaimanProcesiBundle` for every
     singleton block in `paper.tex` Example 1 and Table 1).
2. **Exact partition, Bell, Stirling, Hall, and complex-rank controls (`r = 2, 3, 4`)**:
   - Exact `size`, `nStat`, and `N = ∑ i, n(λ_i)` for all tuples in `paper.tex` Example 1 & Table 1.
   - Exact `SetPart r` Bell numbers (`B_1 = 1, B_2 = 2, B_3 = 5, B_4 = 15`) and `PartOfCard r k`
     Stirling numbers of the second kind `S(r, k)`.
   - Exact odd free Lie ranks (`D^•_Lie`) vs partition-chain ranks (`C^•_chain`):
     * `r = 2`: `[1, 1]` (sum `2`, alt sum `0`) vs `[1, 1]` (sum `2`, alt sum `0`).
     * `r = 3`: `[1, 3, 2]` (sum `6`, alt sum `0`, matching `eq:r3-res`) vs `[1, 4, 3]` (sum `8`, alt sum `0`).
     * `r = 4`: `[1, 7, 12, 6]` (sum `26`, alt sum `0`) vs `[1, 14, 31, 18]` (sum `64`, alt sum `0`).
   - Exact Hall chain formula check at `r = 3`: `hallAltCount (⊥ : ProperSetPart 3) = -2`.
3. **Exact verbatim Schur & Macdonald cumulant evaluations (`paper.tex` Example 1 & Table 1)**:
   - Exact power-sum expansions of `schur (1)`, `schur (2)`, `schur (1,1)`, `schur (3)`,
     `schur (2,1)`, `schur (1,1,1)` proved directly from `spechtRep` and `frobChar`, plus the
     Pieri product rules `s_{(1)}^2 = s_{(2)} + s_{(1,1)}`, `s_{(2)} s_{(1)} = s_{(3)} + s_{(2,1)}`,
     and `s_{(1,1)} s_{(1)} = s_{(2,1)} + s_{(1,1,1)}`.
   - Exact `normalizedCumulant` expansions for `((1), (1))` (`r = 2`) and `((1), (1), (1))` (`r = 3`,
     `paper.tex` Example 1), recovering `s_{(1,1)}` and `s_{(2,1)} + (q + 2) s_{(1^3)}` verbatim,
     their plethystic integral-form expansions in `ℤ_{≥ 0}[q, t][s_ν[X(1 - t)]]`, and exact
     total dimension vectors `[1, 0, 0]` and `[4, 1, 0, 0]` matching Table 1.
   - Empty-partition cumulant vanishing controls for `r = 2, 3`.
-/

open scoped BigOperators TensorProduct
open scoped Classical

namespace Dolega

/-! ## Section 1: Concrete Partitions and Table 1 Statistics -/

/-- The single-box partition `(1)`. -/
def part_1 : IntPartition := IntPartition.singleRow 1

/-- The two-box row partition `(2)`. -/
def part_2 : IntPartition := IntPartition.singleRow 2

/-- The three-box row partition `(3)`. -/
def part_3 : IntPartition := IntPartition.singleRow 3

/-- The two-box column partition `(1, 1)`. -/
def part_11 : IntPartition := IntPartition.ofList [1, 1] (by decide)

/-- The hook partition `(2, 1)`. -/
def part_21 : IntPartition := IntPartition.ofList [2, 1] (by decide)

/-- The three-box column partition `(1, 1, 1)`. -/
def part_111 : IntPartition := IntPartition.ofList [1, 1, 1] (by decide)

lemma part_1_part (j : ℕ) : part_1.part j = if j = 0 then 1 else 0 := by
  unfold part_1 IntPartition.singleRow
  rw [IntPartition.part_ofList]
  cases j with
  | zero => rfl
  | succ j' => rfl

lemma part_2_part (j : ℕ) : part_2.part j = if j = 0 then 2 else 0 := by
  unfold part_2 IntPartition.singleRow
  rw [IntPartition.part_ofList]
  cases j with
  | zero => rfl
  | succ j' => rfl

lemma part_3_part (j : ℕ) : part_3.part j = if j = 0 then 3 else 0 := by
  unfold part_3 IntPartition.singleRow
  rw [IntPartition.part_ofList]
  cases j with
  | zero => rfl
  | succ j' => rfl

lemma part_11_part (j : ℕ) : part_11.part j = if j < 2 then 1 else 0 := by
  unfold part_11
  rw [IntPartition.part_ofList]
  rcases j with _ | _ | j' <;> rfl

lemma part_21_part (j : ℕ) : part_21.part j = if j = 0 then 2 else if j = 1 then 1 else 0 := by
  unfold part_21
  rw [IntPartition.part_ofList]
  rcases j with _ | _ | j' <;> rfl

lemma part_111_part (j : ℕ) : part_111.part j = if j < 3 then 1 else 0 := by
  unfold part_111
  rw [IntPartition.part_ofList]
  rcases j with _ | _ | _ | j' <;> rfl

lemma length_eq_of_parts {α : IntPartition} {k : ℕ}
    (hpos : ∀ j < k, 0 < α.part j) (hzero : α.part k = 0) : α.length = k := by
  apply le_antisymm
  · by_contra hlt
    have hk : k < α.length := by omega
    have hmem : (k, 0) ∈ α.diag := YoungDiagram.mem_iff_lt_colLen.mpr hk
    have := α.mem_diag_iff.mp hmem
    omega
  · by_cases hk : k = 0
    · omega
    · have hmem : (k - 1, 0) ∈ α.diag := α.mem_diag_iff.mpr (hpos (k - 1) (by omega))
      have hlt : k - 1 < α.length := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega

lemma singleRow_length {n : ℕ} (hn : 1 ≤ n) : (IntPartition.singleRow n).length = 1 :=
  length_eq_of_parts
    (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      simp [IntPartition.singleRow, IntPartition.part_ofList]; omega)
    (by simp [IntPartition.singleRow, IntPartition.part_ofList])

lemma part_1_length : part_1.length = 1 := singleRow_length (by omega)

lemma part_2_length : part_2.length = 1 := singleRow_length (by omega)

lemma part_3_length : part_3.length = 1 := singleRow_length (by omega)

lemma part_11_length : part_11.length = 2 :=
  length_eq_of_parts (fun j hj => by rw [part_11_part, ite_eq_left hj]; omega)
    (by rw [part_11_part]; simp)

lemma part_21_length : part_21.length = 2 :=
  length_eq_of_parts
    (fun j hj => by
      rw [part_21_part]
      by_cases h0 : j = 0
      · simp [h0]
      · have h1 : j = 1 := by omega
        simp [h1])
    (by rw [part_21_part]; simp)

lemma part_111_length : part_111.length = 3 :=
  length_eq_of_parts (fun j hj => by rw [part_111_part, ite_eq_left hj]; omega)
    (by rw [part_111_part]; simp)

lemma part_1_size : part_1.size = 1 := by
  rw [part_1.size_eq_sum_part (M := 1) (by rw [part_1_length])]
  simp [part_1_part]

lemma part_2_size : part_2.size = 2 := by
  rw [part_2.size_eq_sum_part (M := 1) (by rw [part_2_length])]
  simp [part_2_part]

lemma part_3_size : part_3.size = 3 := by
  rw [part_3.size_eq_sum_part (M := 1) (by rw [part_3_length])]
  simp [part_3_part]

lemma part_11_size : part_11.size = 2 := by
  rw [part_11.size_eq_sum_part (M := 2) (by rw [part_11_length]),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [part_11_part]

lemma part_21_size : part_21.size = 3 := by
  rw [part_21.size_eq_sum_part (M := 2) (by rw [part_21_length]),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [part_21_part]

lemma part_111_size : part_111.size = 3 := by
  rw [part_111.size_eq_sum_part (M := 3) (by rw [part_111_length]),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [part_111_part]

lemma part_1_nStat : part_1.nStat = 0 := by
  rw [part_1.nStat_eq_sum_part (M := 1) (by rw [part_1_length])]
  simp [part_1_part]

lemma part_2_nStat : part_2.nStat = 0 := by
  rw [part_2.nStat_eq_sum_part (M := 1) (by rw [part_2_length])]
  simp [part_2_part]

lemma part_3_nStat : part_3.nStat = 0 := by
  rw [part_3.nStat_eq_sum_part (M := 1) (by rw [part_3_length])]
  simp [part_3_part]

lemma part_11_nStat : part_11.nStat = 1 := by
  rw [part_11.nStat_eq_sum_part (M := 2) (by rw [part_11_length])]
  simp [Finset.sum_range_succ, part_11_part]

lemma part_21_nStat : part_21.nStat = 1 := by
  rw [part_21.nStat_eq_sum_part (M := 2) (by rw [part_21_length])]
  simp [Finset.sum_range_succ, part_21_part]

lemma part_111_nStat : part_111.nStat = 3 := by
  rw [part_111.nStat_eq_sum_part (M := 3) (by rw [part_111_length])]
  simp [Finset.sum_range_succ, part_111_part]

lemma part_1_add_part_1 : part_1 + part_1 = part_2 :=
  IntPartition.ext_part fun j => by
    rw [IntPartition.part_add_apply, part_1_part, part_2_part]
    split_ifs <;> rfl

lemma part_1_add_part_2 : part_1 + part_2 = part_3 :=
  IntPartition.ext_part fun j => by
    rw [IntPartition.part_add_apply, part_1_part, part_2_part, part_3_part]
    split_ifs <;> rfl

/-- Bundled `PartOf` witnesses for `n = 1, 2, 3`. -/
def partOf_1 : PartOf 1 := ⟨part_1, part_1_size⟩
def partOf_2 : PartOf 2 := ⟨part_2, part_2_size⟩
def partOf_11 : PartOf 2 := ⟨part_11, part_11_size⟩
def partOf_3 : PartOf 3 := ⟨part_3, part_3_size⟩
def partOf_21 : PartOf 3 := ⟨part_21, part_21_size⟩
def partOf_111 : PartOf 3 := ⟨part_111, part_111_size⟩

/-- Table 1 `t`-degree bounds `N = ∑ i, n(λ_i)` for all four benchmark tuples in `paper.tex`. -/
lemma table1_tDegree_bounds :
    (∑ i : Fin 2, (![part_1, part_1] i).nStat = 0) ∧
    (∑ i : Fin 3, (![part_1, part_1, part_1] i).nStat = 0) ∧
    (∑ i : Fin 3, (![part_11, part_1, part_1] i).nStat = 1) ∧
    (∑ i : Fin 4, (![part_1, part_1, part_1, part_1] i).nStat = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two, part_1_nStat]
  · simp [Fin.sum_univ_three, part_1_nStat]
  · simp [Fin.sum_univ_three, part_11_nStat, part_1_nStat]
  · simp [Fin.sum_univ_four, part_1_nStat]

/-! ## Section 2: Unconditional `HasPerfectPairing` Non-Vacuity Witnesses -/

/-- Canonical `S`-algebra homomorphism `⨂[S] (_ : L), S →ₐ[S] S` sending `⨂ f ↦ ∏ i, f i`. -/
noncomputable def constantBaseRingAlgHom (S : Type*) [CommRing S] (L : Type*)
    [Fintype L] [DecidableEq L] :
    TensorPow S S L →ₐ[S] S :=
  AlgHom.ofLinearMap (PiTensorProduct.constantBaseRingEquiv L S).toLinearMap
    (by
      change PiTensorProduct.constantBaseRingEquiv L S (PiTensorProduct.tprod S (fun _ => (1 : S))) = 1
      simp)
    (fun x y => by
      have hsmul : ∀ (c : S) (z : TensorPow S S L),
          c • z = algebraMap S (TensorPow S S L) c * z := fun c z => Algebra.smul_def c z
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r f =>
        induction y using PiTensorProduct.induction_on with
        | smul_tprod s g =>
          have hmul : (r • (PiTensorProduct.tprod S f : TensorPow S S L)) *
              (s • (PiTensorProduct.tprod S g : TensorPow S S L)) =
              (r * s) • (PiTensorProduct.tprod S (f * g) : TensorPow S S L) := by
            rw [hsmul, hsmul, hsmul, map_mul, ← PiTensorProduct.tprod_mul_tprod]
            ring
          rw [hmul, map_smul, map_smul, map_smul]
          change (r * s) • PiTensorProduct.constantBaseRingEquiv L S (PiTensorProduct.tprod S (f * g)) =
            (r • PiTensorProduct.constantBaseRingEquiv L S (PiTensorProduct.tprod S f)) *
            (s • PiTensorProduct.constantBaseRingEquiv L S (PiTensorProduct.tprod S g))
          rw [PiTensorProduct.constantBaseRingEquiv_tprod,
            PiTensorProduct.constantBaseRingEquiv_tprod,
            PiTensorProduct.constantBaseRingEquiv_tprod]
          simp only [Pi.mul_apply, smul_eq_mul, Finset.prod_mul_distrib]
          ring
        | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
      | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂])

@[simp] lemma constantBaseRingAlgHom_tprod (S : Type*) [CommRing S] (L : Type*)
    [Fintype L] [DecidableEq L] (f : L → S) :
    constantBaseRingAlgHom S L (PiTensorProduct.tprod S f) = ∏ i : L, f i :=
  PiTensorProduct.constantBaseRingEquiv_tprod f

/-- **Unconditional non-vacuity witness (rank 1)**: over ANY commutative ring `S`, `ProcesiQuot`
for `B = S` and `L = Fin 1` has a perfect pairing (`invGram = 1`). -/
noncomputable def procesiQuot_rank1_hasPerfectPairing (S : Type*) [CommRing S] :
    HasPerfectPairing S
      (ProcesiQuot S S (Fin 1) (Module.Basis.singleton (Fin 1) S) (Equiv.refl (Fin 1)))
      (procesiAlt (Module.Basis.singleton (Fin 1) S) (Equiv.refl (Fin 1))) := by
  let b := Module.Basis.singleton (Fin 1) S
  let e : Fin 1 ≃ Fin 1 := Equiv.refl (Fin 1)
  let φ : TensorPow S S (Fin 1) →ₐ[S] S := constantBaseRingAlgHom S (Fin 1)
  have hsurj : Function.Surjective φ := fun s =>
    ⟨s • PiTensorProduct.tprod S (fun _ => (1 : S)), by
      rw [map_smul, constantBaseRingAlgHom_tprod]; simp⟩
  have hcompat : ∀ x : TensorPow S S (Fin 1), (LinearMap.id : S →ₗ[S] S) (φ x) =
      ((1 : Sˣ) : S) * altMap b e x := fun x => by
    rw [Units.val_one, one_mul, LinearMap.id_apply]
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [map_smul, map_smul]
      congr 1
      rw [constantBaseRingAlgHom_tprod, altMap_tprod, Matrix.det_fin_one]
      simp [b, e]
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hpS : HasPerfectPairing S S (LinearMap.id : S →ₗ[S] S) :=
    { index := Unit
      basis := Module.Basis.singleton Unit S
      invGram := 1
      mul_invGram := by ext i j; simp
      invGram_mul := by ext i j; simp }
  let eqv : ProcesiQuot S S (Fin 1) b e ≃ₐ[S] S :=
    procesiQuotEquivOfPerfect b e LinearMap.id hpS φ hsurj 1 hcompat
  have h1 : eqv.symm 1 = procesiMk b e (PiTensorProduct.tprod S (fun _ => (1 : S))) := by
    apply eqv.injective
    rw [AlgEquiv.apply_symm_apply, procesiQuotEquivOfPerfect_mk, constantBaseRingAlgHom_tprod]
    simp
  have hα1 : procesiAlt (Module.Basis.singleton (Fin 1) S) (Equiv.refl (Fin 1))
      (eqv.symm 1 * eqv.symm 1) = 1 := by
    rw [← map_mul, mul_one, h1]
    change procesiAlt b e (procesiMk b e _) = 1
    rw [procesiAlt_mk, altMap_tprod, Matrix.det_fin_one]
    simp [b, e]
  refine
    { index := Unit
      basis := (Module.Basis.singleton Unit S).map eqv.symm.toLinearEquiv
      invGram := 1
      mul_invGram := by
        ext i j
        rw [Matrix.mul_one]
        simp only [Matrix.of_apply, Matrix.one_apply, Module.Basis.map_apply,
          Module.Basis.singleton_apply, AlgEquiv.coe_toLinearEquiv, hα1,
          Subsingleton.elim i j, ↓reduceIte]
      invGram_mul := by
        ext i j
        rw [Matrix.one_mul]
        simp only [Matrix.of_apply, Matrix.one_apply, Module.Basis.map_apply,
          Module.Basis.singleton_apply, AlgEquiv.coe_toLinearEquiv, hα1,
          Subsingleton.elim i j, ↓reduceIte] }

/-- **Unconditional non-vacuity witness (rank 2)**: over ANY commutative ring `S` (including `ℤ`,
`ℂ`, and `BaseRing r`), the Procesi quotient of `B = Fin 2 → S` (`S × S`) on `L = Fin 2` has rank
`2! = 2` and a perfect alternation pairing with diagonal Gram matrix `diag(1, -1)`. -/
noncomputable def procesiQuot_rank2_prod_hasPerfectPairing (S : Type*) [CommRing S] :
    HasPerfectPairing S
      (ProcesiQuot S (Fin 2 → S) (Fin 2) (Pi.basisFun S (Fin 2)) (Equiv.refl (Fin 2)))
      (procesiAlt (Pi.basisFun S (Fin 2)) (Equiv.refl (Fin 2))) := by
  let b := Pi.basisFun S (Fin 2)
  let e : Fin 2 ≃ Fin 2 := Equiv.refl (Fin 2)
  let ev0 : (Fin 2 → S) →ₐ[S] S := Pi.evalAlgHom S (fun _ => S) 0
  let ev1 : (Fin 2 → S) →ₐ[S] S := Pi.evalAlgHom S (fun _ => S) 1
  let φ0 : TensorPow S (Fin 2 → S) (Fin 2) →ₐ[S] S :=
    (constantBaseRingAlgHom S (Fin 2)).comp
      (piTensorProductMapAlgHom (fun i : Fin 2 => if i = 0 then ev0 else ev1))
  let φ1 : TensorPow S (Fin 2 → S) (Fin 2) →ₐ[S] S :=
    (constantBaseRingAlgHom S (Fin 2)).comp
      (piTensorProductMapAlgHom (fun i : Fin 2 => if i = 0 then ev1 else ev0))
  let φ : TensorPow S (Fin 2 → S) (Fin 2) →ₐ[S] (Fin 2 → S) :=
    AlgHom.pi (fun j : Fin 2 => if j = 0 then φ0 else φ1)
  have hφ_tprod : ∀ f : Fin 2 → (Fin 2 → S),
      φ (PiTensorProduct.tprod S f) = ![f 0 0 * f 1 1, f 0 1 * f 1 0] := fun f => by
    funext j
    fin_cases j
    · change φ0 (PiTensorProduct.tprod S f) = f 0 0 * f 1 1
      simp only [φ0, AlgHom.comp_apply, piTensorProductMapAlgHom_tprod,
        constantBaseRingAlgHom_tprod, Fin.prod_univ_two]
      simp [ev0, ev1]
    · change φ1 (PiTensorProduct.tprod S f) = f 0 1 * f 1 0
      simp only [φ1, AlgHom.comp_apply, piTensorProductMapAlgHom_tprod,
        constantBaseRingAlgHom_tprod, Fin.prod_univ_two]
      simp [ev0, ev1]
  let α : (Fin 2 → S) →ₗ[S] S :=
    { toFun := fun v => v 0 - v 1
      map_add' := fun u v => by simp only [Pi.add_apply]; ring
      map_smul' := fun s v => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let hp2 : HasPerfectPairing S (Fin 2 → S) α :=
    { index := Fin 2
      basis := Pi.basisFun S (Fin 2)
      invGram := Matrix.of ![![1, 0], ![0, -1]]
      mul_invGram := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, α, Pi.basisFun_apply]
      invGram_mul := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, α, Pi.basisFun_apply] }
  have hsurj : Function.Surjective φ := fun v => by
    refine ⟨v 0 • PiTensorProduct.tprod S ![Pi.single 0 1, Pi.single 1 1] +
        v 1 • PiTensorProduct.tprod S ![Pi.single 1 1, Pi.single 0 1], ?_⟩
    rw [map_add, map_smul, map_smul, hφ_tprod, hφ_tprod]
    funext j; fin_cases j <;> simp
  have hcompat : ∀ x : TensorPow S (Fin 2 → S) (Fin 2),
      α (φ x) = ((1 : Sˣ) : S) * altMap b e x := fun x => by
    rw [Units.val_one, one_mul]
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [map_smul, map_smul, map_smul]
      congr 1
      rw [hφ_tprod, altMap_tprod, Matrix.det_fin_two]
      simp [α, b, e]
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  let eqv : ProcesiQuot S (Fin 2 → S) (Fin 2) b e ≃ₐ[S] (Fin 2 → S) :=
    procesiQuotEquivOfPerfect b e α hp2 φ hsurj 1 hcompat
  have hα_eq : ∀ z : ProcesiQuot S (Fin 2 → S) (Fin 2) b e,
      procesiAlt (Pi.basisFun S (Fin 2)) (Equiv.refl (Fin 2)) z = α (eqv z) := fun z => by
    obtain ⟨x, rfl⟩ := procesiMk_surjective b e z
    change procesiAlt b e (procesiMk b e x) = α (eqv (procesiMk b e x))
    rw [procesiAlt_mk, procesiQuotEquivOfPerfect_mk, hcompat x, Units.val_one, one_mul]
  refine
    { index := Fin 2
      basis := (Pi.basisFun S (Fin 2)).map eqv.symm.toLinearEquiv
      invGram := hp2.invGram
      mul_invGram := ?_
      invGram_mul := ?_ }
  · have hG : (Matrix.of fun p q : Fin 2 =>
        procesiAlt (Pi.basisFun S (Fin 2)) (Equiv.refl (Fin 2))
          (((Pi.basisFun S (Fin 2)).map eqv.symm.toLinearEquiv) p *
            ((Pi.basisFun S (Fin 2)).map eqv.symm.toLinearEquiv) q)) =
        Matrix.of fun p q : Fin 2 => α (hp2.basis p * hp2.basis q) := by
      ext p q
      simp only [Matrix.of_apply, Module.Basis.map_apply, AlgEquiv.coe_toLinearEquiv,
        hα_eq, map_mul, AlgEquiv.apply_symm_apply]
      rfl
    rw [hG]; exact hp2.mul_invGram
  · have hG : (Matrix.of fun p q : Fin 2 =>
        procesiAlt (Pi.basisFun S (Fin 2)) (Equiv.refl (Fin 2))
          (((Pi.basisFun S (Fin 2)).map eqv.symm.toLinearEquiv) p *
            ((Pi.basisFun S (Fin 2)).map eqv.symm.toLinearEquiv) q)) =
        Matrix.of fun p q : Fin 2 => α (hp2.basis p * hp2.basis q) := by
      ext p q
      simp only [Matrix.of_apply, Module.Basis.map_apply, AlgEquiv.coe_toLinearEquiv,
        hα_eq, map_mul, AlgEquiv.apply_symm_apply]
      rfl
    rw [hG]; exact hp2.invGram_mul

/-- **Unconditional `BlockProcesi` perfect pairing witness for EVERY empty block `λ_B = ∅`**:
directly witnesses field 1 of `HaimanProcesiBundle` whenever `blockSum lam B = 0`. -/
noncomputable def blockProcesi_empty_hasPerfectPairing {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) (hB : blockSum lam B = 0)
    {L : Type} [Fintype L] [DecidableEq L] (e : L ≃ CellsOf (blockSum lam B)) :
    HasPerfectPairing (BaseRing r)
      (BlockProcesi hr lam B L e) (procesiAlt (blockTautAlgBasis hr lam B) e) := by
  let b := blockTautAlgBasis hr lam B
  have hEmptyL : IsEmpty L := ⟨fun l => by
    have hmem : (e l).1.2 < (blockSum lam B).part (e l).1.1 := (e l).2
    have hpart0 : ∀ i, (blockSum lam B).part i = 0 := fun i => by rw [hB, IntPartition.part_zero]
    rw [hpart0] at hmem
    omega⟩
  let φ : TensorPow (BaseRing r) (BlockTautAlg lam B) L →ₐ[BaseRing r] BaseRing r :=
    AlgHom.ofLinearMap (altMap b e)
      (by
        change altMap b e (PiTensorProduct.tprod (BaseRing r) (fun _ => 1)) = 1
        rw [altMap_tprod]
        exact Matrix.det_isEmpty)
      (fun x y => by
        have hsmul : ∀ (c : BaseRing r) (z : TensorPow (BaseRing r) (BlockTautAlg lam B) L),
            c • z = algebraMap (BaseRing r) (TensorPow (BaseRing r) (BlockTautAlg lam B) L) c * z :=
          fun c z => Algebra.smul_def c z
        induction x using PiTensorProduct.induction_on with
        | smul_tprod s f =>
          induction y using PiTensorProduct.induction_on with
          | smul_tprod t g =>
            have hmul : (s • (PiTensorProduct.tprod (BaseRing r) f : TensorPow (BaseRing r) (BlockTautAlg lam B) L)) *
                (t • (PiTensorProduct.tprod (BaseRing r) g : TensorPow (BaseRing r) (BlockTautAlg lam B) L)) =
                (s * t) • (PiTensorProduct.tprod (BaseRing r) (f * g) : TensorPow (BaseRing r) (BlockTautAlg lam B) L) := by
              rw [hsmul, hsmul, hsmul, map_mul, ← PiTensorProduct.tprod_mul_tprod]
              ring
            rw [hmul, map_smul, map_smul, map_smul, altMap_tprod, altMap_tprod, altMap_tprod,
              Matrix.det_isEmpty, Matrix.det_isEmpty, Matrix.det_isEmpty]
            simp [smul_eq_mul]
          | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
        | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂])
  have hsurj : Function.Surjective φ := fun s =>
    ⟨s • PiTensorProduct.tprod (BaseRing r) (fun l => (hEmptyL.false l).elim), by
      change altMap b e (s • PiTensorProduct.tprod (BaseRing r) _) = s
      rw [map_smul, altMap_tprod, Matrix.det_isEmpty, smul_eq_mul, mul_one]⟩
  have hpR : HasPerfectPairing (BaseRing r) (BaseRing r) (LinearMap.id : BaseRing r →ₗ[BaseRing r] BaseRing r) :=
    { index := Unit
      basis := Module.Basis.singleton Unit (BaseRing r)
      invGram := 1
      mul_invGram := by ext i j; simp
      invGram_mul := by ext i j; simp }
  let eqv : BlockProcesi hr lam B L e ≃ₐ[BaseRing r] BaseRing r :=
    procesiQuotEquivOfPerfect b e LinearMap.id hpR φ hsurj 1 (fun x => by
      rw [Units.val_one, one_mul, LinearMap.id_apply]; rfl)
  have hα_eq : ∀ z : BlockProcesi hr lam B L e,
      procesiAlt (blockTautAlgBasis hr lam B) e z = eqv z := fun z => by
    obtain ⟨x, rfl⟩ := procesiMk_surjective b e z
    change procesiAlt b e (procesiMk b e x) = eqv (procesiMk b e x)
    rw [procesiAlt_mk, procesiQuotEquivOfPerfect_mk]; rfl
  refine
    { index := Unit
      basis := (Module.Basis.singleton Unit (BaseRing r)).map eqv.symm.toLinearEquiv
      invGram := 1
      mul_invGram := by
        ext i j
        rw [Matrix.mul_one]
        simp only [Matrix.of_apply, Matrix.one_apply, Module.Basis.map_apply,
          Module.Basis.singleton_apply, AlgEquiv.coe_toLinearEquiv, hα_eq, map_mul,
          AlgEquiv.apply_symm_apply, mul_one, Subsingleton.elim i j, ↓reduceIte]
      invGram_mul := by
        ext i j
        rw [Matrix.one_mul]
        simp only [Matrix.of_apply, Matrix.one_apply, Module.Basis.map_apply,
          Module.Basis.singleton_apply, AlgEquiv.coe_toLinearEquiv, hα_eq, map_mul,
          AlgEquiv.apply_symm_apply, mul_one, Subsingleton.elim i j, ↓reduceIte] }

/-- **Unconditional `BlockProcesi` perfect pairing witness for EVERY single-box block `λ_B = (1)`**:
directly witnesses field 1 of `HaimanProcesiBundle` over `BaseRing r` for every singleton block
(such as every block of `⊥` in `paper.tex` Example 1 and Table 1)! -/
noncomputable def blockProcesi_singleton_hasPerfectPairing {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (B : Finset (Fin r)) (hB : blockSum lam B = part_1)
    {L : Type} [Fintype L] [DecidableEq L] (e : L ≃ CellsOf (blockSum lam B)) :
    HasPerfectPairing (BaseRing r)
      (BlockProcesi hr lam B L e) (procesiAlt (blockTautAlgBasis hr lam B) e) := by
  let b := blockTautAlgBasis hr lam B
  let c0 : CellsOf (blockSum lam B) := ⟨(0, 0), by rw [hB, part_1_part]; simp⟩
  have hc_uniq : ∀ c : CellsOf (blockSum lam B), c = c0 := fun c => by
    have hlt : c.1.2 < (blockSum lam B).part c.1.1 := c.2
    have hpart1 : ∀ i, (blockSum lam B).part i = part_1.part i := fun i => by rw [hB]
    rw [hpart1, part_1_part] at hlt
    by_cases h0 : c.1.1 = 0
    · rw [ite_eq_left h0] at hlt
      exact Subtype.ext (Prod.ext h0 (by change c.1.2 = 0; omega))
    · rw [ite_eq_right h0] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
  let l0 : L := e.symm c0
  have hl_uniq : ∀ l : L, l = l0 := fun l => e.injective ((hc_uniq (e l)).trans (e.apply_symm_apply c0).symm)
  have hb_c0 : b c0 = 1 := by
    change blockTautAlgBasis hr lam B c0 = 1
    unfold blockTautAlgBasis
    rw [tautAlgBasis_apply]
    simp [c0, tautMonom]
  let ψ : BlockTautAlg lam B →ₐ[BaseRing r] BaseRing r :=
    AlgHom.ofLinearMap
      { toFun := fun x => b.repr x c0
        map_add' := fun x y => by simp
        map_smul' := fun s x => by simp }
      (by
        change b.repr (1 : BlockTautAlg lam B) c0 = 1
        rw [← hb_c0, Module.Basis.repr_self, Finsupp.single_eq_same])
      (fun x y => by
        have hx : x = b.repr x c0 • (1 : BlockTautAlg lam B) := by
          conv_lhs => rw [← b.sum_repr x]
          rw [Finset.sum_eq_single c0 (fun c _ hne => absurd (hc_uniq c) hne)
            (fun h => absurd (Finset.mem_univ c0) h), hb_c0]
        have hy : y = b.repr y c0 • (1 : BlockTautAlg lam B) := by
          conv_lhs => rw [← b.sum_repr y]
          rw [Finset.sum_eq_single c0 (fun c _ hne => absurd (hc_uniq c) hne)
            (fun h => absurd (Finset.mem_univ c0) h), hb_c0]
        change b.repr (x * y) c0 = b.repr x c0 * b.repr y c0
        have hxy : x * y = (b.repr x c0 * b.repr y c0) • b c0 := by
          conv_lhs => rw [hx, hy]
          rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, hb_c0]
          ring
        rw [hxy, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one])
  let φ : TensorPow (BaseRing r) (BlockTautAlg lam B) L →ₐ[BaseRing r] BaseRing r :=
    (constantBaseRingAlgHom (BaseRing r) L).comp (piTensorProductMapAlgHom (fun _ : L => ψ))
  have hsurj : Function.Surjective φ := fun s =>
    ⟨s • PiTensorProduct.tprod (BaseRing r) (fun _ => (1 : BlockTautAlg lam B)), by
      rw [map_smul]
      simp only [φ, AlgHom.comp_apply, piTensorProductMapAlgHom_tprod, map_one,
        constantBaseRingAlgHom_tprod, Finset.prod_const_one, smul_eq_mul, mul_one]⟩
  have hcompat : ∀ x : TensorPow (BaseRing r) (BlockTautAlg lam B) L,
      (LinearMap.id : BaseRing r →ₗ[BaseRing r] BaseRing r) (φ x) =
        ((1 : (BaseRing r)ˣ) : BaseRing r) * altMap b e x := fun x => by
    rw [Units.val_one, one_mul, LinearMap.id_apply]
    induction x using PiTensorProduct.induction_on with
    | smul_tprod s f =>
      rw [map_smul, map_smul]
      congr 1
      simp only [φ, AlgHom.comp_apply, piTensorProductMapAlgHom_tprod,
        constantBaseRingAlgHom_tprod]
      rw [altMap_tprod,
        Finset.prod_eq_single l0 (fun l _ hne => absurd (hl_uniq l) hne)
          (fun h => absurd (Finset.mem_univ l0) h)]
      have huniqL : Unique L := ⟨⟨l0⟩, hl_uniq⟩
      rw [Matrix.det_unique]
      change b.repr (f l0) c0 = b.repr (f default) (e default)
      rw [hl_uniq default, hc_uniq (e l0)]
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hpR : HasPerfectPairing (BaseRing r) (BaseRing r)
      (LinearMap.id : BaseRing r →ₗ[BaseRing r] BaseRing r) :=
    { index := Unit
      basis := Module.Basis.singleton Unit (BaseRing r)
      invGram := 1
      mul_invGram := by ext i j; simp
      invGram_mul := by ext i j; simp }
  let eqv : BlockProcesi hr lam B L e ≃ₐ[BaseRing r] BaseRing r :=
    procesiQuotEquivOfPerfect b e LinearMap.id hpR φ hsurj 1 hcompat
  have hα_eq : ∀ z : BlockProcesi hr lam B L e,
      procesiAlt (blockTautAlgBasis hr lam B) e z = eqv z := fun z => by
    obtain ⟨x, rfl⟩ := procesiMk_surjective b e z
    have hc := hcompat x
    rw [LinearMap.id_apply, Units.val_one, one_mul] at hc
    change procesiAlt b e (procesiMk b e x) = eqv (procesiMk b e x)
    rw [procesiAlt_mk, procesiQuotEquivOfPerfect_mk, hc]
  refine
    { index := Unit
      basis := (Module.Basis.singleton Unit (BaseRing r)).map eqv.symm.toLinearEquiv
      invGram := 1
      mul_invGram := by
        ext i j
        rw [Matrix.mul_one]
        simp only [Matrix.of_apply, Matrix.one_apply, Module.Basis.map_apply,
          Module.Basis.singleton_apply, AlgEquiv.coe_toLinearEquiv, hα_eq, map_mul,
          AlgEquiv.apply_symm_apply, mul_one, Subsingleton.elim i j, ↓reduceIte]
      invGram_mul := by
        ext i j
        rw [Matrix.one_mul]
        simp only [Matrix.of_apply, Matrix.one_apply, Module.Basis.map_apply,
          Module.Basis.singleton_apply, AlgEquiv.coe_toLinearEquiv, hα_eq, map_mul,
          AlgEquiv.apply_symm_apply, mul_one, Subsingleton.elim i j, ↓reduceIte] }

/-! ## Section 3: Exact `SetPart`, Stirling, Odd Free Lie, and Chain-Complex Ranks (`r = 2, 3, 4`) -/

/-- Exact total rank of `D^•_Lie` in degree `k - 1` (`|π| = k` blocks):
`∑_{π : PartOfCard r k} Fintype.card (CombOrder hr1 π.1) = Fintype.card (PartOfCard r k) * (k - 1)!`. -/
lemma oddLie_degree_rank_eq {r : ℕ} (hr1 : 1 ≤ r) (k : ℕ) :
    ∑ π : PartOfCard r k, Fintype.card (CombOrder hr1 π.1) =
      Fintype.card (PartOfCard r k) * (k - 1).factorial := by
  have hterm : ∀ π : PartOfCard r k, Fintype.card (CombOrder hr1 π.1) = (k - 1).factorial := fun π => by
    rw [card_combOrder hr1 π.1, π.2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Explicit `SetPart r` constructor from a finset of pairwise disjoint nonempty blocks covering `Fin r`. -/
def mkSetPart {r : ℕ} (P : Finset (Finset (Fin r)))
    (hdisj : (P : Set (Finset (Fin r))).PairwiseDisjoint id)
    (hcov : ∀ i : Fin r, ∃ B ∈ P, i ∈ B)
    (hne : ∅ ∉ P) : SetPart r where
  parts := P
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hdisj
  sup_parts := by
    ext i
    simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]
    exact hcov i
  bot_notMem := hne

/-- Two-block partition `{A, Aᶜ}` of `Fin r` for any proper nonempty subset `A ⊂ Fin r`. -/
def twoBlockPart {r : ℕ} (A : Finset (Fin r)) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    SetPart r :=
  mkSetPart {A, Aᶜ}
    (by
      intro X hX Y hY hXY
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact absurd rfl hXY
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact absurd rfl hXY)
    (fun i => by
      by_cases hi : i ∈ A
      · exact ⟨A, Finset.mem_insert_self _ _, hi⟩
      · exact ⟨Aᶜ, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_compl.mpr hi⟩)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hA.ne_empty.symm, hAc.ne_empty.symm⟩)

lemma twoBlockPart_card {r : ℕ} (A : Finset (Fin r)) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    (twoBlockPart A hA hAc).parts.card = 2 := by
  have hne : A ≠ Aᶜ := fun h => by
    obtain ⟨x, hx⟩ := hA
    have hx' : x ∈ Aᶜ := h ▸ hx
    exact (Finset.mem_compl.mp hx') hx
  change ({A, Aᶜ} : Finset (Finset (Fin r))).card = 2
  exact Finset.card_pair hne

lemma compl_nonempty_of_ne_univ {r : ℕ} {A : Finset (Fin r)} (h : A ≠ Finset.univ) :
    Aᶜ.Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finset.compl_eq_empty_iff]
  exact h

/-- Every 2-block partition of `Fin r` is uniquely determined by the proper nonempty block
containing `0 : Fin r` (`S(r, 2) = 2^{r-1} - 1`). -/
noncomputable def partOfCardTwoEquiv {r : ℕ} (hr1 : 1 ≤ r) :
    PartOfCard r 2 ≃ {A : Finset (Fin r) // (⟨0, hr1⟩ : Fin r) ∈ A ∧ A ≠ Finset.univ} where
  toFun π :=
    let i0 : Fin r := ⟨0, hr1⟩
    let A := Classical.choose (π.1.exists_mem (Finset.mem_univ i0))
    have hA := Classical.choose_spec (π.1.exists_mem (Finset.mem_univ i0))
    ⟨A, hA.2, fun huniv => by
      have huniv_mem : Finset.univ ∈ π.1.parts := by
        have hA1 : A ∈ π.1.parts := hA.1
        generalize hAeq : A = A' at hA1 huniv
        subst huniv; exact hA1
      have htop : π.1 = ⊤ := by
        apply Finpartition.ext
        rw [parts_top hr1]
        have hB : ∀ B ∈ π.1.parts, B = Finset.univ := fun B hB => by
          by_contra hne
          have hdisj := π.1.disjoint hB huniv_mem hne
          obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp (π.1.ne_bot hB)
          exact Finset.disjoint_left.mp hdisj hx (Finset.mem_univ x)
        ext B; simp only [Finset.mem_singleton]
        exact ⟨hB B, fun h => by rw [h]; exact huniv_mem⟩
      have h1 : π.1.parts.card = 1 := (eq_top_iff_parts_card_eq_one hr1 π.1).mp htop
      have h2 := π.2
      omega⟩
  invFun A :=
    ⟨twoBlockPart A.1 ⟨⟨0, hr1⟩, A.2.1⟩ (compl_nonempty_of_ne_univ A.2.2),
      twoBlockPart_card A.1 ⟨⟨0, hr1⟩, A.2.1⟩ (compl_nonempty_of_ne_univ A.2.2)⟩
  left_inv π := by
    apply Subtype.ext
    apply Finpartition.ext
    let i0 : Fin r := ⟨0, hr1⟩
    let A := Classical.choose (π.1.exists_mem (Finset.mem_univ i0))
    have hA := Classical.choose_spec (π.1.exists_mem (Finset.mem_univ i0))
    have hcard_er : (π.1.parts.erase A).card = 1 := by
      rw [Finset.card_erase_of_mem hA.1, π.2]
    obtain ⟨B, hB_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hB_mem : B ∈ π.1.parts := Finset.mem_of_mem_erase (hB_eq ▸ Finset.mem_singleton_self B)
    have hBA : B ≠ A := (Finset.mem_erase.mp (hB_eq ▸ Finset.mem_singleton_self B)).1
    have hparts_eq : π.1.parts = {A, B} := by
      rw [← Finset.insert_erase hA.1, hB_eq]
    have hB_compl : B = Aᶜ := by
      ext x
      simp only [Finset.mem_compl]
      constructor
      · intro hxB hxA
        exact Finset.disjoint_left.mp (π.1.disjoint hB_mem hA.1 hBA) hxB hxA
      · intro hxA
        obtain ⟨C, hC, hxC⟩ := π.1.exists_mem (Finset.mem_univ x)
        rw [hparts_eq, Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl
        · exact absurd hxC hxA
        · exact hxC
    change ({A, Aᶜ} : Finset (Finset (Fin r))) = π.1.parts
    rw [hparts_eq, hB_compl]
  right_inv A := by
    apply Subtype.ext
    dsimp only
    let π := twoBlockPart A.1 ⟨⟨0, hr1⟩, A.2.1⟩ (compl_nonempty_of_ne_univ A.2.2)
    have hspec := Classical.choose_spec (π.exists_mem (Finset.mem_univ ⟨0, hr1⟩))
    have hmem : Classical.choose (π.exists_mem (Finset.mem_univ ⟨0, hr1⟩)) ∈ ({A.1, A.1ᶜ} : Finset _) :=
      hspec.1
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact h
    · exfalso
      have h0 : (⟨0, hr1⟩ : Fin r) ∈ A.1ᶜ := h ▸ hspec.2
      exact (Finset.mem_compl.mp h0) A.2.1

/-- Stirling number `S(r, 2) = 2^{r-1} - 1` for all `r ≥ 1`. -/
lemma card_partOfCard_two {r : ℕ} (hr1 : 1 ≤ r) :
    Fintype.card (PartOfCard r 2) = 2 ^ (r - 1) - 1 := by
  rw [Fintype.card_congr (partOfCardTwoEquiv hr1)]
  let i0 : Fin r := ⟨0, hr1⟩
  let rest := (Finset.univ : Finset (Fin r)).erase i0
  let eSub : {A : Finset (Fin r) // i0 ∈ A ∧ A ≠ Finset.univ} ≃
      {S : Finset (Fin r) // S ⊆ rest ∧ S ≠ rest} :=
    { toFun := fun A => ⟨A.1.erase i0,
        Finset.erase_subset_erase i0 (Finset.subset_univ _),
        fun heq => A.2.2 (by
          rw [← Finset.insert_erase A.2.1, heq]
          exact Finset.insert_erase (Finset.mem_univ i0))⟩
      invFun := fun S => ⟨insert i0 S.1, Finset.mem_insert_self _ _,
        fun huniv => S.2.2 (by
          have hnot : i0 ∉ S.1 := fun h => (Finset.mem_erase.mp (S.2.1 h)).1 rfl
          rw [← Finset.erase_insert hnot, huniv])⟩
      left_inv := fun A => Subtype.ext (Finset.insert_erase A.2.1)
      right_inv := fun S => Subtype.ext (Finset.erase_insert
        (fun h => (Finset.mem_erase.mp (S.2.1 h)).1 rfl)) }
  rw [Fintype.card_congr eSub]
  have hcard_all : Fintype.card {S : Finset (Fin r) // S ⊆ rest} = 2 ^ (r - 1) := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun S : Finset (Fin r) => S ⊆ rest) = rest.powerset := by
      ext S; simp [Finset.mem_powerset]
    rw [hfilt, Finset.card_powerset]
    simp [rest]
  have hsplit : Fintype.card {S : Finset (Fin r) // S ⊆ rest ∧ S ≠ rest} + 1 =
      Fintype.card {S : Finset (Fin r) // S ⊆ rest} := by
    let e := (Equiv.subtypeSubtypeEquivSubtypeInter (fun S : Finset (Fin r) => S ⊆ rest)
      (fun S => S ≠ rest)).symm
    rw [Fintype.card_congr e]
    have hmem : (⟨rest, Finset.Subset.refl _⟩ : {S : Finset (Fin r) // S ⊆ rest}) ∈ Finset.univ :=
      Finset.mem_univ _
    have hcard_er : ((Finset.univ : Finset {S : Finset (Fin r) // S ⊆ rest}).erase
        ⟨rest, Finset.Subset.refl _⟩).card + 1 =
        Fintype.card {S : Finset (Fin r) // S ⊆ rest} := by
      rw [Finset.card_erase_of_mem hmem, Finset.card_univ]
      exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨⟨rest, Finset.Subset.refl _⟩⟩)
    rw [← hcard_er]
    congr 1
    rw [Fintype.card_subtype]
    congr 1; ext S
    simp [Subtype.ext_iff]
  omega

/-- Stirling number `S(r, 1) = 1` for all `r ≥ 1`. -/
lemma card_partOfCard_one {r : ℕ} (hr1 : 1 ≤ r) :
    Fintype.card (PartOfCard r 1) = 1 := by
  have huniq : Unique (PartOfCard r 1) :=
    { default := ⟨⊤, parts_card_top hr1⟩
      uniq := fun π => Subtype.ext (eq_top_of_parts_card_eq_one hr1 π.2) }
  exact Fintype.card_unique

/-- Stirling number `S(r, r) = 1` for all `r ≥ 1`. -/
lemma card_partOfCard_self {r : ℕ} :
    Fintype.card (PartOfCard r r) = 1 := by
  have hbot_card : (⊥ : SetPart r).parts.card = r := by
    rw [Finpartition.card_bot, Finset.card_fin]
  have huniq : Unique (PartOfCard r r) :=
    { default := ⟨⊥, hbot_card⟩
      uniq := fun π => Subtype.ext ((eq_bot_iff_parts_card_eq π.1).mpr π.2) }
  exact Fintype.card_unique

lemma exists_pair_block_4_3 (π : PartOfCard 4 3) :
    ∃ P ∈ π.1.parts, P.card = 2 := by
  by_contra hnone
  push Not at hnone
  have hsum : ∑ B ∈ π.1.parts, B.card = 4 := by
    have := π.1.sum_card_parts; simpa using this
  have hge1 : ∀ B ∈ π.1.parts, 1 ≤ B.card := fun B hB =>
    Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp (π.1.ne_bot hB))
  by_cases hgt : ∃ B ∈ π.1.parts, 3 ≤ B.card
  · obtain ⟨B₀, hB₀, h3⟩ := hgt
    rw [← Finset.add_sum_erase _ _ hB₀] at hsum
    have hrest : 2 ≤ ∑ B ∈ π.1.parts.erase B₀, B.card := by
      calc 2 = ∑ _B ∈ π.1.parts.erase B₀, 1 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hB₀, π.2]; rfl
        _ ≤ ∑ B ∈ π.1.parts.erase B₀, B.card :=
              Finset.sum_le_sum fun B hB => hge1 B (Finset.mem_of_mem_erase hB)
    omega
  · push Not at hgt
    have hle1 : ∀ B ∈ π.1.parts, B.card ≤ 1 := fun B hB => by
      have h1 := hgt B hB; have h2 := hnone B hB; omega
    have htot : ∑ B ∈ π.1.parts, B.card ≤ 3 := by
      calc ∑ B ∈ π.1.parts, B.card ≤ ∑ _B ∈ π.1.parts, 1 := Finset.sum_le_sum hle1
        _ = 3 := by rw [Finset.sum_const, π.2]; rfl
    omega

def pairPart4 (P : {P : Finset (Fin 4) // P.card = 2}) : PartOfCard 4 3 :=
  let rest := (Finset.univ : Finset (Fin 4)) \ P.1
  ⟨mkSetPart (insert P.1 (rest.image fun x => {x}))
    (by
      intro A hA B hB hAB
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
        Set.mem_image, Finset.mem_coe] at hA hB
      rcases hA with rfl | ⟨x, hx, rfl⟩ <;> rcases hB with rfl | ⟨y, hy, rfl⟩
      · exact absurd rfl hAB
      · change Disjoint P.1 {y}; rw [Finset.disjoint_singleton_right]; exact (Finset.mem_sdiff.mp hy).2
      · change Disjoint {x} P.1; rw [Finset.disjoint_singleton_left]; exact (Finset.mem_sdiff.mp hx).2
      · change Disjoint ({x} : Finset (Fin 4)) {y}; rw [Finset.disjoint_singleton]
        intro hxy; subst hxy; exact hAB rfl)
    (fun i => by
      by_cases hi : i ∈ P.1
      · exact ⟨P.1, Finset.mem_insert_self _ _, hi⟩
      · exact ⟨{i}, Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩), Finset.mem_singleton_self i⟩)
    (by
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      refine ⟨fun h => by have := P.2; rw [← h] at this; simp at this,
        fun x _ h => (Finset.singleton_nonempty x).ne_empty h⟩),
    by
      change (insert P.1 (rest.image fun x => ({x} : Finset (Fin 4)))).card = 3
      have hnot : P.1 ∉ rest.image (fun x => ({x} : Finset (Fin 4))) := by
        intro h
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
        have := congrArg Finset.card hx
        rw [Finset.card_singleton, P.2] at this; omega
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective (α := Fin 4) h),
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, P.2]⟩

/-- Every `(r - 1)`-block partition of `Fin r` merges a unique unordered pair `{i, j}` (`S(4, 3) = 6`). -/
lemma card_partOfCard_four_three :
    Fintype.card (PartOfCard 4 3) = 6 := by
  let e : PartOfCard 4 3 ≃ {P : Finset (Fin 4) // P.card = 2} :=
    { toFun := fun π => ⟨Classical.choose (exists_pair_block_4_3 π),
        (Classical.choose_spec (exists_pair_block_4_3 π)).2⟩
      invFun := pairPart4
      left_inv := fun π => by
        apply Subtype.ext; apply Finpartition.ext
        set P := Classical.choose (exists_pair_block_4_3 π)
        have hP := Classical.choose_spec (exists_pair_block_4_3 π)
        have hother1 : ∀ B ∈ π.1.parts, B ≠ P → B.card = 1 := fun B hB hBP => by
          have hsum : ∑ C ∈ π.1.parts, C.card = 4 := by
            have := π.1.sum_card_parts; simpa using this
          have hge1 : ∀ C ∈ π.1.parts, 1 ≤ C.card := fun C hC =>
            Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp (π.1.ne_bot hC))
          rw [← Finset.add_sum_erase _ _ hP.1, hP.2] at hsum
          have hB_er : B ∈ π.1.parts.erase P := Finset.mem_erase.mpr ⟨hBP, hB⟩
          rw [← Finset.add_sum_erase _ _ hB_er] at hsum
          have hrem : 1 ≤ ∑ C ∈ (π.1.parts.erase P).erase B, C.card := by
            calc 1 = ∑ _C ∈ (π.1.parts.erase P).erase B, 1 := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem hB_er,
                      Finset.card_erase_of_mem hP.1, π.2]; rfl
              _ ≤ _ := Finset.sum_le_sum fun C hC =>
                    hge1 C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC))
          have hB1 := hge1 B hB
          omega
        change insert P (((Finset.univ : Finset (Fin 4)) \ P).image fun x => {x}) = π.1.parts
        ext B
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨x, hxP, rfl⟩)
          · exact hP.1
          · obtain ⟨C, hC, hxC⟩ := π.1.exists_mem (Finset.mem_univ x)
            have hCP : C ≠ P := fun h => hxP (h ▸ hxC)
            have hC1 : C.card = 1 := hother1 C hC hCP
            obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hC1
            have : x = y := Finset.mem_singleton.mp hxC
            subst this; exact hC
        · intro hB
          by_cases hBP : B = P
          · exact Or.inl hBP
          · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hother1 B hB hBP)
            refine Or.inr ⟨x, fun hxP => ?_, rfl⟩
            exact Finset.disjoint_left.mp (π.1.disjoint hB hP.1 hBP) (Finset.mem_singleton_self x) hxP
      right_inv := fun P => by
        apply Subtype.ext
        dsimp only
        have hspec := Classical.choose_spec (exists_pair_block_4_3 (pairPart4 P))
        have hmem : Classical.choose (exists_pair_block_4_3 (pairPart4 P)) ∈
            insert P.1 (((Finset.univ : Finset (Fin 4)) \ P.1).image fun x => {x}) := hspec.1
        rw [Finset.mem_insert, Finset.mem_image] at hmem
        rcases hmem with h | ⟨x, _, hx⟩
        · exact h
        · exfalso
          have h2 := hspec.2
          rw [← hx, Finset.card_singleton] at h2; omega }
  rw [Fintype.card_congr e]
  have hpow : Fintype.card {P : Finset (Fin 4) // P.card = 2} =
      ((Finset.univ : Finset (Fin 4)).powersetCard 2).card := by
    rw [Fintype.card_subtype]
    congr 1; ext P; simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

/-- Partition-by-block-count decomposition: `Fintype.card (SetPart r) = ∑ k ∈ range (r + 1), |PartOfCard r k|`. -/
lemma card_setPart_eq_sum_partOfCard (r : ℕ) :
    Fintype.card (SetPart r) = ∑ k ∈ Finset.range (r + 1), Fintype.card (PartOfCard r k) := by
  let f : SetPart r → Fin (r + 1) := fun π => ⟨π.parts.card, Nat.lt_succ_of_le (parts_card_le π)⟩
  let eFib : (Σ k : Fin (r + 1), {π : SetPart r // f π = k}) ≃ SetPart r :=
    Equiv.sigmaFiberEquiv f
  rw [← Fintype.card_congr eFib, Fintype.card_sigma]
  have hfib : ∀ k : Fin (r + 1), Fintype.card {π : SetPart r // f π = k} =
      Fintype.card (PartOfCard r k.1) := fun k =>
    Fintype.card_congr
      { toFun := fun ⟨π, h⟩ => ⟨π, congrArg Fin.val h⟩
        invFun := fun ⟨π, h⟩ => ⟨π, Fin.ext h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  simp_rw [hfib]
  exact Fin.sum_univ_eq_sum_range (fun k => Fintype.card (PartOfCard r k)) (r + 1)

lemma card_partOfCard_zero {r : ℕ} (hr1 : 1 ≤ r) : Fintype.card (PartOfCard r 0) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun π => ?_⟩
  obtain ⟨B, hB, _⟩ := π.1.exists_mem (Finset.mem_univ ⟨0, hr1⟩)
  have hpos : 0 < π.1.parts.card := Finset.card_pos.mpr ⟨B, hB⟩
  have h0 := π.2
  omega

/-- Exact Bell numbers `B_1 = 1, B_2 = 2, B_3 = 5, B_4 = 15`. -/
theorem bell_numbers_1_to_4 :
    Fintype.card (SetPart 1) = 1 ∧
    Fintype.card (SetPart 2) = 2 ∧
    Fintype.card (SetPart 3) = 5 ∧
    Fintype.card (SetPart 4) = 15 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_setPart_eq_sum_partOfCard]
    have h0 := card_partOfCard_zero (r := 1) (by omega)
    have h1 := card_partOfCard_one (r := 1) (by omega)
    simp_rw [Fintype.card_eq_nat_card] at h0 h1 ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
  · rw [card_setPart_eq_sum_partOfCard]
    have h0 := card_partOfCard_zero (r := 2) (by omega)
    have h1 := card_partOfCard_one (r := 2) (by omega)
    have h2 := card_partOfCard_self (r := 2)
    simp_rw [Fintype.card_eq_nat_card] at h0 h1 h2 ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
  · rw [card_setPart_eq_sum_partOfCard]
    have h0 := card_partOfCard_zero (r := 3) (by omega)
    have h1 := card_partOfCard_one (r := 3) (by omega)
    have h2 := card_partOfCard_two (r := 3) (by omega)
    have h3 := card_partOfCard_self (r := 3)
    simp_rw [Fintype.card_eq_nat_card] at h0 h1 h2 h3 ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h0, h1, h2, h3]
    norm_num
  · rw [card_setPart_eq_sum_partOfCard]
    have h0 := card_partOfCard_zero (r := 4) (by omega)
    have h1 := card_partOfCard_one (r := 4) (by omega)
    have h2 := card_partOfCard_two (r := 4) (by omega)
    have h3 := card_partOfCard_four_three
    have h4 := card_partOfCard_self (r := 4)
    simp_rw [Fintype.card_eq_nat_card] at h0 h1 h2 h3 h4 ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, h3, h4]
    norm_num

/-- **Exact odd free Lie complex `D^•_Lie` ranks for `r = 2, 3, 4`** (directly from `PartOfCard`
and `CombOrder`):
- `r = 2`: `[1, 1]` (sum `2`, alt sum `0`).
- `r = 3`: `[1, 3, 2]` (sum `6`, alt sum `0`, matching `eq:r3-res` in `paper.tex`).
- `r = 4`: `[1, 7, 12, 6]` (sum `26`, alt sum `0`). -/
theorem oddLie_exact_ranks_2_3_4 :
    -- `r = 2`: ranks `[1, 1]`
    ((∑ π : PartOfCard 2 1, Fintype.card (CombOrder (by omega : 1 ≤ 2) π.1)) = 1 ∧
     (∑ π : PartOfCard 2 2, Fintype.card (CombOrder (by omega : 1 ≤ 2) π.1)) = 1) ∧
    -- `r = 3`: ranks `[1, 3, 2]`
    ((∑ π : PartOfCard 3 1, Fintype.card (CombOrder (by omega : 1 ≤ 3) π.1)) = 1 ∧
     (∑ π : PartOfCard 3 2, Fintype.card (CombOrder (by omega : 1 ≤ 3) π.1)) = 3 ∧
     (∑ π : PartOfCard 3 3, Fintype.card (CombOrder (by omega : 1 ≤ 3) π.1)) = 2) ∧
    -- `r = 4`: ranks `[1, 7, 12, 6]` (total `26`, alternating sum `1 - 7 + 12 - 6 = 0`)
    ((∑ π : PartOfCard 4 1, Fintype.card (CombOrder (by omega : 1 ≤ 4) π.1)) = 1 ∧
     (∑ π : PartOfCard 4 2, Fintype.card (CombOrder (by omega : 1 ≤ 4) π.1)) = 7 ∧
     (∑ π : PartOfCard 4 3, Fintype.card (CombOrder (by omega : 1 ≤ 4) π.1)) = 12 ∧
     (∑ π : PartOfCard 4 4, Fintype.card (CombOrder (by omega : 1 ≤ 4) π.1)) = 6) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [oddLie_degree_rank_eq (r := 2) (by omega) 1, card_partOfCard_one (by omega)]; norm_num
  · rw [oddLie_degree_rank_eq (r := 2) (by omega) 2, card_partOfCard_self]; norm_num
  · rw [oddLie_degree_rank_eq (r := 3) (by omega) 1, card_partOfCard_one (by omega)]; norm_num
  · rw [oddLie_degree_rank_eq (r := 3) (by omega) 2, card_partOfCard_two (by omega)]; norm_num
  · rw [oddLie_degree_rank_eq (r := 3) (by omega) 3, card_partOfCard_self]; norm_num
  · rw [oddLie_degree_rank_eq (r := 4) (by omega) 1, card_partOfCard_one (by omega)]; norm_num
  · rw [oddLie_degree_rank_eq (r := 4) (by omega) 2, card_partOfCard_two (by omega)]; norm_num
  · rw [oddLie_degree_rank_eq (r := 4) (by omega) 3, card_partOfCard_four_three]; norm_num
  · rw [oddLie_degree_rank_eq (r := 4) (by omega) 4, card_partOfCard_self]; norm_num

/-- Helper: strict chains of length `0` in `ProperSetPart r` have cardinality `|SetPart r| - 1`. -/
lemma card_strictChain_zero {r : ℕ} :
    Fintype.card (StrictChainP (ProperSetPart r) 0) = Fintype.card (SetPart r) - 1 := by
  let e : StrictChainP (ProperSetPart r) 0 ≃ ProperSetPart r :=
    { toFun := fun c => c.1 0
      invFun := fun π => ⟨fun _ => π, fun p q h => absurd h (by fin_cases p; fin_cases q; simp)⟩
      left_inv := fun c => Subtype.ext (funext fun l => by fin_cases l; rfl)
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  have h1 : Fintype.card (ProperSetPart r) + 1 = Fintype.card (SetPart r) := by
    have hmem : (⊤ : SetPart r) ∈ (Finset.univ : Finset (SetPart r)) := Finset.mem_univ _
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun π : SetPart r => π ≠ ⊤) = Finset.univ.erase ⊤ := by
      ext π; simp [Finset.mem_erase]
    rw [hfilt, Finset.card_erase_of_mem hmem, Finset.card_univ]
    exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨⊤⟩)
  omega

/-- Helper: every strict chain `π₀ < π₁` of length `1` in `ProperSetPart 3` has `π₀ = ⊥` and `|π₁| = 2`. -/
lemma card_strictChain_r3_one :
    Fintype.card (StrictChainP (ProperSetPart 3) 1) = 3 := by
  have hbot3 : (⊥ : SetPart 3) ≠ ⊤ := fun h => by
    have := congrArg (fun p : SetPart 3 => p.parts.card) h
    rw [Finpartition.card_bot, Finset.card_fin, parts_card_top (by omega)] at this; omega
  let e : StrictChainP (ProperSetPart 3) 1 ≃ PartOfCard 3 2 :=
    { toFun := fun c =>
        ⟨(c.1 1).1, by
          have h1 : (c.1 1).1.parts.card < (c.1 0).1.parts.card := lt_implies_card_lt (c.2 (by decide))
          have h2 : (c.1 0).1.parts.card ≤ 3 := parts_card_le _
          have h3 : 2 ≤ (c.1 1).1.parts.card := by
            have hne := (c.1 1).2
            have hpos : 1 ≤ (c.1 1).1.parts.card := by
              obtain ⟨B, hB, _⟩ := (c.1 1).1.exists_mem (Finset.mem_univ ⟨0, by omega⟩)
              exact Finset.card_pos.mpr ⟨B, hB⟩
            by_contra hlt
            exact hne (eq_top_of_parts_card_eq_one (by omega) (by omega))
          omega⟩
      invFun := fun π =>
        ⟨![⟨⊥, hbot3⟩,
           ⟨π.1, fun h => by have := π.2; rw [h, parts_card_top (by omega)] at this; omega⟩],
         fun p q hpq => by
           fin_cases p <;> fin_cases q <;> try exact absurd hpq (by decide)
           change (⊥ : SetPart 3) < π.1
           refine lt_of_le_of_ne bot_le fun h => ?_
           have := congrArg (fun x : SetPart 3 => x.parts.card) h
           rw [Finpartition.card_bot, Finset.card_fin, π.2] at this; omega⟩
      left_inv := fun c => by
        apply Subtype.ext; funext i
        have hcard0 : (c.1 0).1.parts.card = 3 := by
          have h1 : (c.1 1).1.parts.card < (c.1 0).1.parts.card := lt_implies_card_lt (c.2 (by decide))
          have h2 : (c.1 0).1.parts.card ≤ 3 := parts_card_le _
          have h3 : 2 ≤ (c.1 1).1.parts.card := by
            by_contra hlt
            have hpos : 1 ≤ (c.1 1).1.parts.card := by
              obtain ⟨B, hB, _⟩ := (c.1 1).1.exists_mem (Finset.mem_univ ⟨0, by omega⟩)
              exact Finset.card_pos.mpr ⟨B, hB⟩
            exact (c.1 1).2 (eq_top_of_parts_card_eq_one (by omega) (by omega))
          omega
        fin_cases i
        · apply Subtype.ext; exact ((eq_bot_iff_parts_card_eq (c.1 0).1).mpr hcard0).symm
        · rfl
      right_inv := fun π => Subtype.ext rfl }
  rw [Fintype.card_congr e, card_partOfCard_two (by omega)]
  norm_num

/-- Helper: every strict chain `π₀ < π₁ < π₂` of length `2` in `ProperSetPart 4` has `π₀ = ⊥`,
`|π₁| = 3`, `|π₂| = 2`; each of the `6` partitions `π₁` of `3` blocks has `3` upper covers `π₂` of
`2` blocks (`S(3, 2) = 3`), giving `6 * 3 = 18` chains of length `2`. -/
lemma card_strictChain_r4_two :
    Fintype.card (StrictChainP (ProperSetPart 4) 2) = 18 := by
  have hbot4 : (⊥ : SetPart 4) ≠ ⊤ := fun h => by
    have := congrArg (fun p : SetPart 4 => p.parts.card) h
    rw [Finpartition.card_bot, Finset.card_fin, parts_card_top (by omega)] at this; omega
  let e : StrictChainP (ProperSetPart 4) 2 ≃
      Σ π₁ : PartOfCard 4 3, {π₂ : PartOfCard 4 2 // π₁.1 < π₂.1} :=
    { toFun := fun c =>
        have h01 : (c.1 1).1.parts.card < (c.1 0).1.parts.card := lt_implies_card_lt (c.2 (by decide))
        have h12 : (c.1 2).1.parts.card < (c.1 1).1.parts.card := lt_implies_card_lt (c.2 (by decide))
        have h0le : (c.1 0).1.parts.card ≤ 4 := parts_card_le _
        have h2ge : 2 ≤ (c.1 2).1.parts.card := by
          by_contra hlt
          have hpos : 1 ≤ (c.1 2).1.parts.card := by
            obtain ⟨B, hB, _⟩ := (c.1 2).1.exists_mem (Finset.mem_univ ⟨0, by omega⟩)
            exact Finset.card_pos.mpr ⟨B, hB⟩
          exact (c.1 2).2 (eq_top_of_parts_card_eq_one (by omega) (by omega))
        ⟨⟨(c.1 1).1, by omega⟩, ⟨⟨(c.1 2).1, by omega⟩, c.2 (by decide)⟩⟩
      invFun := fun ⟨π₁, ⟨π₂, h12⟩⟩ =>
        ⟨![⟨⊥, hbot4⟩,
           ⟨π₁.1, fun h => by have := π₁.2; rw [h, parts_card_top (by omega)] at this; omega⟩,
           ⟨π₂.1, fun h => by have := π₂.2; rw [h, parts_card_top (by omega)] at this; omega⟩],
         fun p q hpq => by
           have h01 : (⊥ : SetPart 4) < π₁.1 := lt_of_le_of_ne bot_le fun h => by
             have := congrArg (fun x : SetPart 4 => x.parts.card) h
             rw [Finpartition.card_bot, Finset.card_fin, π₁.2] at this; omega
           fin_cases p <;> fin_cases q <;> try exact absurd hpq (by decide)
           · exact h01
           · exact h01.trans h12
           · exact h12⟩
      left_inv := fun c => by
        apply Subtype.ext; funext i
        have h01 : (c.1 1).1.parts.card < (c.1 0).1.parts.card := lt_implies_card_lt (c.2 (by decide))
        have h12 : (c.1 2).1.parts.card < (c.1 1).1.parts.card := lt_implies_card_lt (c.2 (by decide))
        have h0le : (c.1 0).1.parts.card ≤ 4 := parts_card_le _
        have h2ge : 2 ≤ (c.1 2).1.parts.card := by
          by_contra hlt
          have hpos : 1 ≤ (c.1 2).1.parts.card := by
            obtain ⟨B, hB, _⟩ := (c.1 2).1.exists_mem (Finset.mem_univ ⟨0, by omega⟩)
            exact Finset.card_pos.mpr ⟨B, hB⟩
          exact (c.1 2).2 (eq_top_of_parts_card_eq_one (by omega) (by omega))
        fin_cases i
        · apply Subtype.ext; exact ((eq_bot_iff_parts_card_eq (c.1 0).1).mpr (by omega)).symm
        · rfl
        · rfl
      right_inv := fun ⟨π₁, ⟨π₂, h12⟩⟩ => rfl }
  let eFib : ∀ π₁ : PartOfCard 4 3, {π₂ : PartOfCard 4 2 // π₁.1 < π₂.1} ≃ PartOfCard 3 2 := fun π₁ =>
    let eU : {π₂ : PartOfCard 4 2 // π₁.1 < π₂.1} ≃ OpenUpper π₁.1 :=
      { toFun := fun π₂ => ⟨π₂.1.1, π₂.2, lt_top_iff_ne_top.mpr fun h => by
          have := π₂.1.2; rw [h, parts_card_top (by omega)] at this; omega⟩
        invFun := fun ρ => ⟨⟨ρ.1, by
          have hlt := lt_implies_card_lt ρ.2.1
          rw [π₁.2] at hlt
          have hge : 2 ≤ ρ.1.parts.card := by
            by_contra hlt2
            have hpos : 1 ≤ ρ.1.parts.card := by
              obtain ⟨B, hB, _⟩ := ρ.1.exists_mem (Finset.mem_univ ⟨0, by omega⟩)
              exact Finset.card_pos.mpr ⟨B, hB⟩
            exact ρ.2.2.ne (eq_top_of_parts_card_eq_one (by omega) (by omega))
          omega⟩, ρ.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eCast : OpenPart π₁.1.parts.card ≃ OpenPart 3 := Equiv.cast (congrArg OpenPart π₁.2)
    let eO : OpenPart 3 ≃ PartOfCard 3 2 :=
      { toFun := fun ρ => ⟨ρ.1, by
          have hle : ρ.1.parts.card ≤ 3 := parts_card_le _
          have hne3 : ρ.1.parts.card ≠ 3 := fun h => ρ.2.1 ((eq_bot_iff_parts_card_eq ρ.1).mpr h)
          have hne1 : ρ.1.parts.card ≠ 1 := fun h => ρ.2.2 (eq_top_of_parts_card_eq_one (by omega) h)
          have hpos : 1 ≤ ρ.1.parts.card := by
            obtain ⟨B, hB, _⟩ := ρ.1.exists_mem (Finset.mem_univ ⟨0, by omega⟩)
            exact Finset.card_pos.mpr ⟨B, hB⟩
          omega⟩
        invFun := fun ρ => ⟨ρ.1,
          fun h => by have := ρ.2; rw [h, Finpartition.card_bot, Finset.card_fin] at this; omega,
          fun h => by have := ρ.2; rw [h, parts_card_top (by omega)] at this; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    (eU.trans (openUpperEquivOpenPart π₁.1).toEquiv).trans (eCast.trans eO)
  have h43 := card_partOfCard_four_three
  have h32 : Fintype.card (PartOfCard 3 2) = 3 := by rw [card_partOfCard_two (by omega)]; norm_num
  rw [Fintype.card_eq_nat_card, Nat.card_congr (e.trans (Equiv.sigmaEquivProdOfEquiv eFib)),
    Nat.card_prod]
  rw [Fintype.card_eq_nat_card] at h43 h32
  rw [h43, h32]

/-- Exact count of length-1 strict chains in `ProperSetPart 4`: `31`
(6 pairs `⊥ < (3-block)` + 7 pairs `⊥ < (2-block)` + `6 * 3 = 18` pairs `(3-block) < (2-block)` = `31`)!
Computed directly via Hall's chain formula (`∑_{π ∈ Q} hallAltCount π = -∑_{π ∈ Q} μ(π, ⊤) = μ(⊤, ⊤) = 1`)! -/
lemma card_strictChain_r4_one :
    Fintype.card (StrictChainP (ProperSetPart 4) 1) = 31 := by
  -- Use `hall_chain_formula` summed over ALL `π₀ : ProperSetPart 4`:
  -- `∑_{π₀} (|chains_0(π₀)| - |chains_1(π₀)| + |chains_2(π₀)|) = -∑_{π₀} μ(π₀, ⊤) = 1`,
  -- i.e. `14 - |chains_1| + 18 = 1` ⇒ `|chains_1| = 31`!!
  have hsum_hall : ∑ π₀ : ProperSetPart 4, hallAltCount π₀ = 1 := by
    simp_rw [hall_chain_formula (by omega : 2 ≤ 4), Finset.sum_neg_distrib]
    have hmob0 := sum_mobiusTop_ge (by omega : 1 ≤ 4) (⊥ : SetPart 4)
    have hbot_ne : (⊥ : SetPart 4) ≠ ⊤ := fun h => by
      have := congrArg (fun p : SetPart 4 => p.parts.card) h
      rw [Finpartition.card_bot, Finset.card_fin, parts_card_top (by omega)] at this; omega
    rw [ite_eq_right hbot_ne] at hmob0
    have hall : (Finset.univ.filter (fun τ : SetPart 4 => (⊥ : SetPart 4) ≤ τ)) = Finset.univ := by
      ext τ; simp
    rw [hall, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⊤ : SetPart 4)),
      mobiusTop_top (by omega : 1 ≤ 4)] at hmob0
    have hbij : ∑ π₀ : ProperSetPart 4, mobiusTop π₀.1 =
        ∑ τ ∈ (Finset.univ : Finset (SetPart 4)).erase ⊤, mobiusTop τ := by
      refine Finset.sum_bij (fun π₀ _ => π₀.1) (fun π₀ _ => Finset.mem_erase.mpr ⟨π₀.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun τ hτ => ⟨⟨τ, (Finset.mem_erase.mp hτ).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]; linarith
  have hpart : ∀ k : ℕ, (∑ π₀ : ProperSetPart 4, (Fintype.card (StrictChainFrom π₀ k) : ℤ)) =
      (Fintype.card (StrictChainP (ProperSetPart 4) k) : ℤ) := fun k => by
    let e : (Σ π₀ : ProperSetPart 4, StrictChainFrom π₀ k) ≃ StrictChainP (ProperSetPart 4) k :=
      { toFun := fun p => p.2.1
        invFun := fun c => ⟨c.1 0, ⟨c, rfl⟩⟩
        left_inv := fun ⟨π₀, ⟨c, hc⟩⟩ => by subst hc; rfl
        right_inv := fun _ => rfl }
    rw [← Nat.cast_sum, ← Fintype.card_sigma, Fintype.card_congr e]
  have hexp : ∑ π₀ : ProperSetPart 4, hallAltCount π₀ =
      (Fintype.card (StrictChainP (ProperSetPart 4) 0) : ℤ) -
      (Fintype.card (StrictChainP (ProperSetPart 4) 1) : ℤ) +
      (Fintype.card (StrictChainP (ProperSetPart 4) 2) : ℤ) := by
    unfold hallAltCount
    change (∑ π₀ : ProperSetPart 4, ∑ k ∈ Finset.range 3,
      (-1 : ℤ) ^ k * (Fintype.card (StrictChainFrom π₀ k) : ℤ)) = _
    simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [pow_zero, one_mul, pow_one, neg_mul, pow_two, neg_neg]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      hpart 0, hpart 1, hpart 2]
    ring
  rw [hexp, card_strictChain_zero, bell_numbers_1_to_4.2.2.2, card_strictChain_r4_two] at hsum_hall
  omega

/-- **Exact partition-chain complex `C^•_chain` ranks for `r = 2, 3, 4`** (directly matching
`paper.tex`, Section 5: `r = 2` has `[1, 1]` sum `2`, `r = 3` has `[1, 4, 3]` sum `8`, `r = 4`
has `[1, 14, 31, 18]` sum `64`!). -/
theorem chainComplex_exact_ranks_2_3_4 :
    -- `r = 2`: `[1, 1]`, sum `2`, alternating sum `0`
    (Fintype.card (StrictChainP (ProperSetPart 2) 0) = 1) ∧
    -- `r = 3`: `[1, 4, 3]`, sum `8`, alternating sum `1 - 4 + 3 = 0`
    (Fintype.card (StrictChainP (ProperSetPart 3) 0) = 4 ∧
     Fintype.card (StrictChainP (ProperSetPart 3) 1) = 3) ∧
    -- `r = 4`: `[1, 14, 31, 18]`, sum `64`, alternating sum `1 - 14 + 31 - 18 = 0`
    (Fintype.card (StrictChainP (ProperSetPart 4) 0) = 14 ∧
     Fintype.card (StrictChainP (ProperSetPart 4) 1) = 31 ∧
     Fintype.card (StrictChainP (ProperSetPart 4) 2) = 18) := by
  refine ⟨?_, ⟨?_, card_strictChain_r3_one⟩, ⟨?_, card_strictChain_r4_one, card_strictChain_r4_two⟩⟩
  · rw [card_strictChain_zero, bell_numbers_1_to_4.2.1]
  · rw [card_strictChain_zero, bell_numbers_1_to_4.2.2.1]
  · rw [card_strictChain_zero, bell_numbers_1_to_4.2.2.2]

/-- Direct Hall chain formula check on `⊥ ∈ ProperSetPart 3`: `hallAltCount ⊥ = -2 = -μ(⊥, ⊤)`. -/
theorem hall_chain_formula_r3_bot :
    hallAltCount (⟨⊥, by
      intro h; have := congrArg (fun p : SetPart 3 => p.parts.card) h
      rw [Finpartition.card_bot, Finset.card_fin, parts_card_top (by omega)] at this; omega⟩ :
      ProperSetPart 3) = -2 := by
  rw [hall_chain_formula (by omega : 2 ≤ 3)]
  unfold mobiusTop
  rw [Finpartition.card_bot, Finset.card_fin]
  norm_num

/-! ## Section 4: Verbatim Schur Functions of Degree `1, 2, 3` and `paper.tex` Example 1 -/

/-- Exact power-sum variable `p_k` in `SymmFunc K` for `k : ℕ+`. -/
noncomputable def pK {K : Type*} [CommSemiring K] (k : ℕ+) : SymmFunc K :=
  MvPolynomial.X k

/-- `pPerm` of the identity permutation `1 ∈ S_n` equals `p_1^n`. -/
lemma pPerm_one_eq_pow {K : Type*} [CommRing K] (n : ℕ) :
    pPerm (K := K) (1 : Equiv.Perm (Fin n)) = (pK 1) ^ n := by
  unfold pPerm pPart pK
  have hpart : (permPartition (1 : Equiv.Perm (Fin n))).parts = Multiset.replicate n 1 := by
    change (1 : Equiv.Perm (Fin n)).cycleType +
        Multiset.replicate (Fintype.card (Fin n) - (1 : Equiv.Perm (Fin n)).support.card) 1 =
      Multiset.replicate n 1
    simp [Equiv.Perm.cycleType_one]
  have hfs : partToFinsupp (permPartition (1 : Equiv.Perm (Fin n))) =
      Finsupp.single (1 : ℕ+) n := by
    ext k
    rw [partToFinsupp_apply, hpart, Multiset.count_replicate, Finsupp.single_apply]
    by_cases hk : (k : ℕ) = 1
    · have hk' : k = (1 : ℕ+) := Subtype.ext hk
      subst hk'; simp
    · have hk' : (1 : ℕ+) ≠ k := fun h => hk (congrArg Subtype.val h).symm
      rw [ite_eq_right (Ne.symm hk), ite_eq_right hk']
  rw [hfs, MvPolynomial.X_pow_eq_monomial]

/-- For a single-row partition `(n)` (`n ≥ 1`), `SpechtModule` is the 1-dimensional trivial `S_n`-rep
with character identically `1`. -/
lemma spechtRep_singleRow_char {n : ℕ} (_hn : 1 ≤ n)
    (ν : PartOf n) (hrow : ν.1 = IntPartition.singleRow n) (σ : Equiv.Perm (Fin n)) :
    (spechtRep ν).character σ = 1 := by
  have hrow0 : ∀ c : Cells ν, c.1.1 = 0 := fun c => by
    have hmem : c.1.2 < ν.1.part c.1.1 := ν.1.mem_diag_iff.mp c.2
    have hpart : ∀ i, ν.1.part i = (IntPartition.singleRow n).part i := fun i => by rw [hrow]
    rw [hpart, IntPartition.singleRow, IntPartition.part_ofList] at hmem
    cases h : c.1.1 with
    | zero => rfl
    | succ k => rw [h] at hmem; simp at hmem
  have hcol_one : ∀ g ∈ colStabFin ν, g = 1 := fun g ⟨q, hq, hqg⟩ => by
    rw [← hqg]
    have hq1 : q = 1 := Equiv.ext fun c => by
      apply Subtype.ext; apply Prod.ext
      · rw [Equiv.Perm.one_apply, hrow0 (q c), hrow0 c]
      · exact hq c
    rw [hq1, map_one]
  have hrow_all : ∀ g : Equiv.Perm (Fin n), g ∈ rowStabFin ν := fun g =>
    ⟨(permCellEquiv ν).symm g, fun c => by rw [hrow0 _, hrow0 _], (permCellEquiv ν).apply_symm_apply g⟩
  have hb1 : bElem ν = 1 := by
    unfold bElem
    rw [Finset.sum_eq_single (⟨1, (colStabFin ν).one_mem⟩ : colStabFin ν)]
    · simp [MonoidAlgebra.of_apply]; rfl
    · intro q _ hne; exact absurd (Subtype.ext (hcol_one q.1 q.2)) hne
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hc_eq : cElem ν = aElem ν := by unfold cElem; rw [hb1, one_mul]
  have hgc : ∀ g : Equiv.Perm (Fin n), MonoidAlgebra.of ℂ _ g * cElem ν = cElem ν := fun g => by
    rw [hc_eq]; exact aElem_mul_row_left ν (hrow_all g)
  have hc_ne : cElem ν ≠ 0 := by
    intro h0
    have hc1 := congrArg (fun x : AlgSn n => x.coeff 1) h0
    rw [hc_eq] at hc1
    have ha1 : (aElem ν).coeff 1 = 1 := by
      unfold aElem
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single (⟨1, (rowStabFin ν).one_mem⟩ : rowStabFin ν)]
      · simp [MonoidAlgebra.of_apply]
      · intro p _ hne
        have hp1 : p.1 ≠ 1 := fun h => hne (Subtype.ext h)
        simp [MonoidAlgebra.of_apply, hp1]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [ha1, MonoidAlgebra.coeff_zero] at hc1
    exact one_ne_zero hc1
  let v₀ : SpechtModule ν := ⟨cElem ν, ⟨1, by simp⟩⟩
  have hspan : ∀ v : SpechtModule ν, ∃ s : ℂ, v = s • v₀ := fun ⟨w, x, hx⟩ => by
    refine ⟨∑ g : Equiv.Perm (Fin n), x.coeff g, Subtype.ext ?_⟩
    change w = (∑ g : Equiv.Perm (Fin n), x.coeff g) • cElem ν
    rw [← hx]
    conv_lhs => rw [algSn_eq_sum x]
    change (∑ g : Equiv.Perm (Fin n), x.coeff g • MonoidAlgebra.of ℂ _ g) * cElem ν = _
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_mul_assoc, hgc g]
  have hli : LinearIndependent ℂ (fun _ : Unit => v₀) := by
    rw [linearIndependent_unique_iff]
    intro h0; exact hc_ne (congrArg Subtype.val h0)
  let bas : Module.Basis Unit ℂ (SpechtModule ν) :=
    Module.Basis.mk hli (by
      intro v _
      obtain ⟨s, rfl⟩ := hspan v
      exact Submodule.smul_mem _ s (Submodule.subset_span ⟨(), rfl⟩))
  change LinearMap.trace ℂ (SpechtModule ν) (spechtRep ν σ) = 1
  rw [LinearMap.trace_eq_matrix_trace ℂ bas]
  simp only [Matrix.trace, Matrix.diag, Finset.univ_unique, Finset.sum_singleton,
    LinearMap.toMatrix_apply]
  have hact : (spechtRep ν σ) v₀ = v₀ := Subtype.ext (hgc σ)
  have hbas : bas default = v₀ := Module.Basis.mk_apply hli _ default
  rw [hbas, hact, ← hbas, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- For a single-column partition `(1^n)` (`n ≥ 1`), `SpechtModule` is the 1-dimensional sign rep
with character `Equiv.Perm.sign σ`. -/
lemma spechtRep_singleCol_char {n : ℕ} (_hn : 1 ≤ n)
    (α : PartOf n) (hcol0 : ∀ j, α.1.part j = if j < n then 1 else 0)
    (σ : Equiv.Perm (Fin n)) :
    (spechtRep α).character σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  have hcol_zero : ∀ c : Cells α, c.1.2 = 0 := fun c => by
    have hmem : c.1.2 < α.1.part c.1.1 := α.1.mem_diag_iff.mp c.2
    rw [hcol0] at hmem
    split_ifs at hmem <;> omega
  have hrow_one : ∀ g ∈ rowStabFin α, g = 1 := fun g ⟨p, hp, hpg⟩ => by
    rw [← hpg]
    have hp1 : p = 1 := Equiv.ext fun c => by
      apply Subtype.ext; apply Prod.ext
      · exact hp c
      · rw [Equiv.Perm.one_apply, hcol_zero (p c), hcol_zero c]
    rw [hp1, map_one]
  have hcol_all : ∀ g : Equiv.Perm (Fin n), g ∈ colStabFin α := fun g =>
    ⟨(permCellEquiv α).symm g, fun c => by rw [hcol_zero _, hcol_zero _],
      (permCellEquiv α).apply_symm_apply g⟩
  have ha1 : aElem α = 1 := by
    unfold aElem
    rw [Finset.sum_eq_single (⟨1, (rowStabFin α).one_mem⟩ : rowStabFin α)]
    · simp [MonoidAlgebra.of_apply]; rfl
    · intro p _ hne; exact absurd (Subtype.ext (hrow_one p.1 p.2)) hne
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hc_eq : cElem α = bElem α := by unfold cElem; rw [ha1, mul_one]
  have hgc : ∀ g : Equiv.Perm (Fin n),
      MonoidAlgebra.of ℂ _ g * cElem α = ((Equiv.Perm.sign g : ℤ) : ℂ) • cElem α := fun g => by
    rw [hc_eq]
    unfold bElem
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_bij (fun h _ => ⟨g * h.1, hcol_all (g * h.1)⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (mul_left_cancel (congrArg Subtype.val h)))
      (fun h _ => ⟨⟨g⁻¹ * h.1, hcol_all _⟩, Finset.mem_univ _, Subtype.ext (by simp)⟩)
      (fun h _ => ?_)
    dsimp only
    rw [mul_smul_comm, ← (MonoidAlgebra.of ℂ (Equiv.Perm (Fin n))).map_mul, smul_smul,
      Equiv.Perm.sign.map_mul, Units.val_mul, Int.cast_mul]
    have hsq : ((Equiv.Perm.sign g : ℤ) : ℂ) * ((Equiv.Perm.sign g : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]
    rw [← mul_assoc, hsq, one_mul]
  have hc_ne : cElem α ≠ 0 := by
    intro h0
    have hc1 := congrArg (fun x : AlgSn n => x.coeff 1) h0
    rw [hc_eq] at hc1
    have hb1 : (bElem α).coeff 1 = 1 := by
      unfold bElem
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single (⟨1, (colStabFin α).one_mem⟩ : colStabFin α)]
      · simp [MonoidAlgebra.of_apply]
      · intro q _ hne
        have hq1 : q.1 ≠ 1 := fun h => hne (Subtype.ext h)
        simp [MonoidAlgebra.of_apply, hq1]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hb1, MonoidAlgebra.coeff_zero] at hc1
    exact one_ne_zero hc1
  let v₀ : SpechtModule α := ⟨cElem α, ⟨1, by simp⟩⟩
  have hspan : ∀ v : SpechtModule α, ∃ s : ℂ, v = s • v₀ := fun ⟨w, x, hx⟩ => by
    refine ⟨∑ g : Equiv.Perm (Fin n), x.coeff g * ((Equiv.Perm.sign g : ℤ) : ℂ), Subtype.ext ?_⟩
    change w = _ • cElem α
    rw [← hx]
    conv_lhs => rw [algSn_eq_sum x]
    change (∑ g : Equiv.Perm (Fin n), x.coeff g • MonoidAlgebra.of ℂ _ g) * cElem α = _
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_mul_assoc, hgc g, smul_smul]
  have hli : LinearIndependent ℂ (fun _ : Unit => v₀) := by
    rw [linearIndependent_unique_iff]
    intro h0; exact hc_ne (congrArg Subtype.val h0)
  let bas : Module.Basis Unit ℂ (SpechtModule α) :=
    Module.Basis.mk hli (by
      intro v _
      obtain ⟨s, rfl⟩ := hspan v
      exact Submodule.smul_mem _ s (Submodule.subset_span ⟨(), rfl⟩))
  change LinearMap.trace ℂ (SpechtModule α) (spechtRep α σ) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ bas]
  simp only [Matrix.trace, Matrix.diag, Finset.univ_unique, Finset.sum_singleton,
    LinearMap.toMatrix_apply]
  have hact : (spechtRep α σ) v₀ = ((Equiv.Perm.sign σ : ℤ) : ℂ) • v₀ := Subtype.ext (hgc σ)
  have hbas : bas default = v₀ := Module.Basis.mk_apply hli _ default
  rw [hbas, hact, LinearEquiv.map_smul, ← hbas, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- **Regular-representation Frobenius identity**: for EVERY `n : ℕ`,
`p_1^n = ∑_{ν ⊢ n} (dim S^ν) • s_ν` and `∑_{ν ⊢ n} (dim S^ν)^2 = n!`. -/
lemma pow_p1_eq_sum_dim_schur (n : ℕ) :
    (pK (K := ℂ) 1) ^ n =
      ∑ ν : PartOf n, (Module.finrank ℂ (SpechtModule ν) : ℂ) • schur ν ∧
    ∑ ν : PartOf n, (Module.finrank ℂ (SpechtModule ν)) ^ 2 = n.factorial := by
  let fReg : ClassFun n :=
    ⟨fun σ => if σ = 1 then (n.factorial : ℂ) else 0, fun g σ => by
      by_cases h : σ = 1
      · subst h; simp
      · have h' : g * σ * g⁻¹ ≠ 1 := fun heq => h (by
          have := congrArg (fun x => g⁻¹ * x * g) heq
          simpa [mul_assoc] using this)
        simp [h, h']⟩
  let c : PartOf n → ℂ := (spechtCharBasis n).repr fReg
  have hrep : fReg = ∑ ν : PartOf n, c ν • spechtChar ν := by
    have h1 := ((spechtCharBasis n).sum_repr fReg).symm
    have h2 : ∀ ν : PartOf n, spechtCharBasis n ν = spechtChar ν := fun ν => by
      simp [spechtCharBasis]
    simpa only [h2] using h1
  have hc_eq : ∀ μ : PartOf n, c μ = (Module.finrank ℂ (SpechtModule μ) : ℂ) := fun μ => by
    have hinner : (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
        fReg.1 σ * (spechtChar μ).1 σ⁻¹ = c μ := by
      have hval : ∀ σ, fReg.1 σ = ∑ ν : PartOf n, c ν * (spechtChar ν).1 σ := fun σ => by
        have := congrFun (congrArg Subtype.val hrep) σ
        simpa [Submodule.coe_sum, Finset.sum_apply, smul_eq_mul] using this
      simp_rw [hval, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ ν : PartOf n, (n.factorial : ℂ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), c ν * (spechtChar ν).1 σ * (spechtChar μ).1 σ⁻¹ =
          if ν = μ then c ν else 0 := fun ν => by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [mul_left_comm, spechtChar_orthonormal ν μ]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun ν _ => hterm ν]
      simp
    rw [← hinner, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp only [fReg, ↓reduceIte, inv_one, spechtChar, Representation.char_one]
      have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hne]
    · intro σ _ hne; simp [fReg, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · have hfrob_reg : frobChar fReg.1 = (pK (K := ℂ) 1) ^ n := by
      unfold frobChar
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
      · simp only [fReg, ↓reduceIte, pPerm_one_eq_pow, smul_smul]
        have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        rw [inv_mul_cancel₀ hne, one_smul]
      · intro σ _ hne; simp [fReg, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hfrob_reg]
    have hfval : fReg.1 = ∑ ν : PartOf n, (Module.finrank ℂ (SpechtModule ν) : ℂ) • (spechtRep ν).character := by
      funext σ
      have := congrFun (congrArg Subtype.val hrep) σ
      simpa [Submodule.coe_sum, Finset.sum_apply, hc_eq, spechtChar] using this
    rw [hfval, frobChar_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [frobChar_smul]; rfl
  · have h1 := congrFun (congrArg Subtype.val hrep) 1
    simp only [fReg, ↓reduceIte, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul, hc_eq, spechtChar, Representation.char_one] at h1
    have hnat : ((∑ ν : PartOf n, (Module.finrank ℂ (SpechtModule ν)) ^ 2 : ℕ) : ℂ) = (n.factorial : ℂ) := by
      push_cast
      rw [h1]
      refine Finset.sum_congr rfl fun ν _ => by ring
    exact_mod_cast hnat

/-- Exact enumeration of `PartOf 2 = {partOf_2, partOf_11}`. -/
lemma partOf_2_eq (ν : PartOf 2) : ν = partOf_2 ∨ ν = partOf_11 := by
  have h1 : ν.1.part 0 ≤ 2 := by
    have hle : ν.1.part 0 ≤ ν.1.size := by
      by_cases hl : ν.1.length = 0
      · rw [ν.1.part_eq_zero_of_le_length (by omega)]; omega
      · rw [ν.1.size_eq_sum_part (M := ν.1.length) (le_refl _)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    omega
  have hpos : 1 ≤ ν.1.part 0 := by
    by_contra h0
    have hzero : ν.1.part 0 = 0 := by omega
    have hall : ∀ j, ν.1.part j = 0 := fun j => Nat.eq_zero_of_le_zero (hzero ▸ ν.1.part_anti (Nat.zero_le j))
    have hsz0 : ν.1.size = 0 := by
      rw [ν.1.size_eq_sum_part (M := ν.1.length) (le_refl _)]
      exact Finset.sum_eq_zero fun j _ => hall j
    have := ν.2; omega
  have hlen : ν.1.length ≤ 2 := by
    have hge : ν.1.length ≤ ν.1.size := by
      rw [ν.1.size_eq_sum_part (M := ν.1.length) (le_refl _)]
      calc ν.1.length = ∑ _j ∈ Finset.range ν.1.length, 1 := by simp
        _ ≤ ∑ j ∈ Finset.range ν.1.length, ν.1.part j :=
              Finset.sum_le_sum fun j hj => by
                have hmem : (j, 0) ∈ ν.1.diag := YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hj)
                exact ν.1.mem_diag_iff.mp hmem
    omega
  have hsum : ν.1.part 0 + ν.1.part 1 = 2 := by
    have hs := ν.1.size_eq_sum_part (M := 2) hlen
    rw [ν.2, Finset.sum_range_succ, Finset.sum_range_one] at hs
    exact hs.symm
  have hp0 : ν.1.part 0 = 2 ∨ ν.1.part 0 = 1 := by omega
  rcases hp0 with h | h
  · left; apply Subtype.ext; apply IntPartition.ext_part; intro j
    change ν.1.part j = part_2.part j
    rw [part_2_part]
    rcases j with _ | _ | j'
    · exact h
    · simp; omega
    · rw [ite_eq_right (by omega)]; exact ν.1.part_eq_zero_of_le_length (by omega)
  · right; apply Subtype.ext; apply IntPartition.ext_part; intro j
    change ν.1.part j = part_11.part j
    rw [part_11_part]
    rcases j with _ | _ | j'
    · exact h
    · simp; omega
    · rw [ite_eq_right (by omega)]; exact ν.1.part_eq_zero_of_le_length (by omega)

/-- Exact enumeration of `PartOf 3 = {partOf_3, partOf_21, partOf_111}`. -/
lemma partOf_3_eq (ν : PartOf 3) : ν = partOf_3 ∨ ν = partOf_21 ∨ ν = partOf_111 := by
  have hlen : ν.1.length ≤ 3 := by
    have hge : ν.1.length ≤ ν.1.size := by
      rw [ν.1.size_eq_sum_part (M := ν.1.length) (le_refl _)]
      calc ν.1.length = ∑ _j ∈ Finset.range ν.1.length, 1 := by simp
        _ ≤ ∑ j ∈ Finset.range ν.1.length, ν.1.part j :=
              Finset.sum_le_sum fun j hj => by
                have hmem : (j, 0) ∈ ν.1.diag := YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hj)
                exact ν.1.mem_diag_iff.mp hmem
    omega
  have hsum : ν.1.part 0 + ν.1.part 1 + ν.1.part 2 = 3 := by
    have hs := ν.1.size_eq_sum_part (M := 3) hlen
    rw [ν.2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
    exact hs.symm
  have h01 : ν.1.part 1 ≤ ν.1.part 0 := ν.1.part_anti (by omega)
  have h12 : ν.1.part 2 ≤ ν.1.part 1 := ν.1.part_anti (by omega)
  have hcases : (ν.1.part 0 = 3 ∧ ν.1.part 1 = 0 ∧ ν.1.part 2 = 0) ∨
      (ν.1.part 0 = 2 ∧ ν.1.part 1 = 1 ∧ ν.1.part 2 = 0) ∨
      (ν.1.part 0 = 1 ∧ ν.1.part 1 = 1 ∧ ν.1.part 2 = 1) := by omega
  rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · left; apply Subtype.ext; apply IntPartition.ext_part; intro j
    change ν.1.part j = part_3.part j
    rw [part_3_part]
    rcases j with _ | _ | _ | j'
    · exact h0
    · simpa using h1
    · simpa using h2
    · rw [ite_eq_right (by omega)]; exact ν.1.part_eq_zero_of_le_length (by omega)
  · right; left; apply Subtype.ext; apply IntPartition.ext_part; intro j
    change ν.1.part j = part_21.part j
    rw [part_21_part]
    rcases j with _ | _ | _ | j'
    · exact h0
    · simpa using h1
    · simpa using h2
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ν.1.part_eq_zero_of_le_length (by omega)
  · right; right; apply Subtype.ext; apply IntPartition.ext_part; intro j
    change ν.1.part j = part_111.part j
    rw [part_111_part]
    rcases j with _ | _ | _ | j'
    · exact h0
    · simpa using h1
    · simpa using h2
    · rw [ite_eq_right (by omega)]; exact ν.1.part_eq_zero_of_le_length (by omega)

/-- Exact power-sum formula `s_{(1)} = p_1`. -/
theorem schur_1_eq : schur partOf_1 = pK 1 := by
  unfold schur frobRep frobChar
  have huniq : ∀ σ : Equiv.Perm (Fin 1), σ = 1 := fun σ => Subsingleton.elim σ 1
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1)) (fun σ _ hne => absurd (huniq σ) hne)
    (fun h => absurd (Finset.mem_univ _) h)]
  have hch : (spechtRep partOf_1).character 1 = 1 :=
    spechtRep_singleRow_char (by omega) partOf_1 rfl 1
  rw [hch, pPerm_one_eq_pow 1, pow_one]
  simp

/-- Helper: `pPerm` of a transposition in `S_2` is `p_2`. -/
lemma pPerm_swap_fin2 :
    pPerm (K := ℂ) (Equiv.swap (0 : Fin 2) 1) = pK 2 := by
  unfold pPerm pPart pK
  have hcyc : (Equiv.swap (0 : Fin 2) 1).cycleType = {2} := by
    rw [(Equiv.Perm.isCycle_swap (by decide : (0 : Fin 2) ≠ 1)).cycleType,
      Equiv.Perm.card_support_swap (by decide)]
  have hsup : (Equiv.swap (0 : Fin 2) 1).support.card = 2 :=
    Equiv.Perm.card_support_swap (by decide)
  have hparts : (permPartition (Equiv.swap (0 : Fin 2) 1)).parts = {2} := by
    change (Equiv.swap (0 : Fin 2) 1).cycleType +
        Multiset.replicate (Fintype.card (Fin 2) - (Equiv.swap (0 : Fin 2) 1).support.card) 1 = {2}
    rw [hcyc, hsup, Fintype.card_fin]
    simp
  have hfs : partToFinsupp (permPartition (Equiv.swap (0 : Fin 2) 1)) =
      Finsupp.single (2 : ℕ+) 1 := by
    ext k
    rw [partToFinsupp_apply, hparts, Multiset.count_singleton, Finsupp.single_apply]
    by_cases hk : (k : ℕ) = 2
    · have hk' : k = (2 : ℕ+) := Subtype.ext hk
      subst hk'; simp
    · have hk' : (2 : ℕ+) ≠ k := fun h => hk (congrArg Subtype.val h).symm
      rw [ite_eq_right hk, ite_eq_right hk']
  rw [hfs, ← MvPolynomial.X_pow_eq_monomial, pow_one]

/-- Exact power-sum formulas for `n = 2`: `s_{(2)} = (1/2)(p_1^2 + p_2)` and `s_{(1,1)} = (1/2)(p_1^2 - p_2)`. -/
theorem schur_2_and_11_eq :
    schur partOf_2 = ((2 : ℂ)⁻¹) • ((pK 1) ^ 2 + pK 2) ∧
    schur partOf_11 = ((2 : ℂ)⁻¹) • ((pK 1) ^ 2 - pK 2) := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hτ_ne : τ ≠ 1 := by intro h; have := Equiv.congr_fun h 0; simp [τ] at this
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : σ 0 = 0
    · left; exact Equiv.ext fun i => by
        fin_cases i
        · exact h0
        · have h1 : σ 1 ≠ 0 := fun h => by have := σ.injective (h.trans h0.symm); simp at this
          have hlt : (σ 1).1 < 2 := (σ 1).2
          have hne0 : (σ 1).1 ≠ 0 := fun h => h1 (Fin.ext h)
          simp only [Equiv.Perm.one_apply]
          exact Fin.ext (by change (σ 1).1 = 1; omega)
    · right; exact Equiv.ext fun i => by
        have h0' : σ 0 = 1 := by
          have hlt : (σ 0).1 < 2 := (σ 0).2
          have hne0 : (σ 0).1 ≠ 0 := fun h => h0 (Fin.ext h)
          exact Fin.ext (by omega)
        fin_cases i
        · simpa [τ] using h0'
        · have h1 : σ 1 ≠ 1 := fun h => by have := σ.injective (h.trans h0'.symm); simp at this
          have hlt : (σ 1).1 < 2 := (σ 1).2
          have hne1 : (σ 1).1 ≠ 1 := fun h => h1 (Fin.ext h)
          simpa [τ] using Fin.ext (by omega)
  constructor
  · unfold schur frobRep frobChar
    rw [huniv, Finset.sum_pair hτ_ne.symm,
      spechtRep_singleRow_char (by omega) partOf_2 rfl 1,
      spechtRep_singleRow_char (by omega) partOf_2 rfl τ,
      pPerm_one_eq_pow 2, pPerm_swap_fin2]
    norm_num
  · unfold schur frobRep frobChar
    rw [huniv, Finset.sum_pair hτ_ne.symm,
      spechtRep_singleCol_char (by omega) partOf_11 part_11_part 1,
      spechtRep_singleCol_char (by omega) partOf_11 part_11_part τ,
      pPerm_one_eq_pow 2, pPerm_swap_fin2, map_one, Equiv.Perm.sign_swap (by decide)]
    simp [sub_eq_add_neg]

/-- Exact Pieri rule at `n = 2`: `s_{(1)}^2 = s_{(2)} + s_{(1,1)}`. -/
theorem schur_1_sq : schur partOf_1 ^ 2 = schur partOf_2 + schur partOf_11 := by
  rw [schur_1_eq, schur_2_and_11_eq.1, schur_2_and_11_eq.2]
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]
  norm_num

/-- Helper: `pPerm` of a transposition in `S_3` is `p_1 * p_2`. -/
lemma pPerm_swap_fin3 {a b : Fin 3} (hab : a ≠ b) :
    pPerm (K := ℂ) (Equiv.swap a b) = pK 1 * pK 2 := by
  unfold pPerm pPart pK
  have hcyc : (Equiv.swap a b).cycleType = {2} := by
    rw [(Equiv.Perm.isCycle_swap hab).cycleType, Equiv.Perm.card_support_swap hab]
  have hsup : (Equiv.swap a b).support.card = 2 := Equiv.Perm.card_support_swap hab
  have hparts : (permPartition (Equiv.swap a b)).parts = {2, 1} := by
    change (Equiv.swap a b).cycleType +
        Multiset.replicate (Fintype.card (Fin 3) - (Equiv.swap a b).support.card) 1 = {2, 1}
    rw [hcyc, hsup, Fintype.card_fin]
    rfl
  have hfs : partToFinsupp (permPartition (Equiv.swap a b)) =
      Finsupp.single (1 : ℕ+) 1 + Finsupp.single (2 : ℕ+) 1 := by
    ext k
    rw [partToFinsupp_apply, hparts, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    have hcnt : Multiset.count (k : ℕ) ({2, 1} : Multiset ℕ) =
        (if 2 = (k : ℕ) then 1 else 0) + (if 1 = (k : ℕ) then 1 else 0) := by
      rw [show ({2, 1} : Multiset ℕ) = (2 ::ₘ {1}) from rfl, Multiset.count_cons,
        Multiset.count_singleton]
      split_ifs <;> omega
    rw [hcnt]
    by_cases h1 : (k : ℕ) = 1
    · have hk1 : k = (1 : ℕ+) := Subtype.ext h1; subst hk1; simp
    · by_cases h2 : (k : ℕ) = 2
      · have hk2 : k = (2 : ℕ+) := Subtype.ext h2; subst hk2; simp
      · have h1' : (1 : ℕ+) ≠ k := fun h => h1 (congrArg Subtype.val h).symm
        have h2' : (2 : ℕ+) ≠ k := fun h => h2 (congrArg Subtype.val h).symm
        rw [ite_eq_right (Ne.symm h2), ite_eq_right (Ne.symm h1), ite_eq_right h1', ite_eq_right h2']
  rw [hfs]
  have hx1 : MvPolynomial.X (R := ℂ) (1 : ℕ+) = MvPolynomial.monomial (Finsupp.single (1 : ℕ+) 1) 1 := by
    rw [← MvPolynomial.X_pow_eq_monomial, pow_one]
  have hx2 : MvPolynomial.X (R := ℂ) (2 : ℕ+) = MvPolynomial.monomial (Finsupp.single (2 : ℕ+) 1) 1 := by
    rw [← MvPolynomial.X_pow_eq_monomial, pow_one]
  rw [hx1, hx2, MvPolynomial.monomial_mul_monomial, mul_one]

/-- Helper: `pPerm` of a 3-cycle `σ` in `S_3` (full support) is `p_3`. -/
lemma pPerm_threeCycle_fin3 {σ : Equiv.Perm (Fin 3)}
    (hcyc : σ.cycleType = {3}) (hsup : σ.support = Finset.univ) :
    pPerm (K := ℂ) σ = pK 3 := by
  unfold pPerm pPart pK
  have hparts : (permPartition σ).parts = {3} := by
    change σ.cycleType + Multiset.replicate (Fintype.card (Fin 3) - σ.support.card) 1 = {3}
    rw [hcyc, hsup, Finset.card_univ, Fintype.card_fin]
    simp
  have hfs : partToFinsupp (permPartition σ) = Finsupp.single (3 : ℕ+) 1 := by
    ext k
    rw [partToFinsupp_apply, hparts, Multiset.count_singleton, Finsupp.single_apply]
    by_cases hk : (k : ℕ) = 3
    · have hk' : k = (3 : ℕ+) := Subtype.ext hk; subst hk'; simp
    · have hk' : (3 : ℕ+) ≠ k := fun h => hk (congrArg Subtype.val h).symm
      rw [ite_eq_right hk, ite_eq_right hk']
  rw [hfs, ← MvPolynomial.X_pow_eq_monomial, pow_one]

/-- Exact power-sum formulas for ALL THREE Schur functions of degree `3`, proved verbatim from
`spechtRep` and `frobChar`:
- `s_{(3)} = (1/6)(p_1^3 + 3 p_1 p_2 + 2 p_3)`
- `s_{(1,1,1)} = (1/6)(p_1^3 - 3 p_1 p_2 + 2 p_3)`
- `s_{(2,1)} = (1/3)(p_1^3 - p_3)` (with `dim S^{(2,1)} = 2`). -/
theorem schur_deg3_eq :
    schur partOf_3 = ((6 : ℂ)⁻¹) • ((pK 1) ^ 3 +
      (3 : ℂ) • (pK 1 * pK 2) + (2 : ℂ) • pK 3) ∧
    schur partOf_111 = ((6 : ℂ)⁻¹) • ((pK 1) ^ 3 -
      (3 : ℂ) • (pK 1 * pK 2) + (2 : ℂ) • pK 3) ∧
    schur partOf_21 = ((3 : ℂ)⁻¹) • ((pK 1) ^ 3 - pK 3) ∧
    Module.finrank ℂ (SpechtModule partOf_21) = 2 := by
  let t01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let t12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let c1 : Equiv.Perm (Fin 3) := t01 * t12
  let c2 : Equiv.Perm (Fin 3) := t12 * t01
  have hc1_3 : c1.cycleType = {3} ∧ c1.support = Finset.univ := by
    have hsup : c1.support = Finset.univ := by
      ext i; simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      fin_cases i <;> decide
    have hcyc : c1.IsCycle := by
      refine ⟨0, by decide, fun y _ => ?_⟩
      fin_cases y
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
    refine ⟨?_, hsup⟩
    rw [hcyc.cycleType, hsup, Finset.card_univ, Fintype.card_fin]
  have hc2_3 : c2.cycleType = {3} ∧ c2.support = Finset.univ := by
    have hsup : c2.support = Finset.univ := by
      ext i; simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      fin_cases i <;> decide
    have hcyc : c2.IsCycle := by
      refine ⟨0, by decide, fun y _ => ?_⟩
      fin_cases y
      · exact ⟨0, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
    refine ⟨?_, hsup⟩
    rw [hcyc.cycleType, hsup, Finset.card_univ, Fintype.card_fin]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, t01, t02, t12, c1, c2} := by
    have hcard : ({1, t01, t02, t12, c1, c2} : Finset (Equiv.Perm (Fin 3))).card = 6 := by decide
    exact (Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_perm, Fintype.card_fin]; rfl)).symm
  have hsum_fn : ∀ f : Equiv.Perm (Fin 3) → SymmFunc ℂ,
      ∑ σ : Equiv.Perm (Fin 3), f σ = f 1 + f t01 + f t02 + f t12 + f c1 + f c2 := fun f => by
    rw [huniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    abel
  have hs3 : schur partOf_3 = ((6 : ℂ)⁻¹) • ((pK 1) ^ 3 +
      (3 : ℂ) • (pK 1 * pK 2) + (2 : ℂ) • pK 3) := by
    unfold schur frobRep frobChar
    simp_rw [spechtRep_singleRow_char (by omega) partOf_3 rfl, one_smul]
    rw [hsum_fn, pPerm_one_eq_pow 3, pPerm_swap_fin3 (by decide), pPerm_swap_fin3 (by decide),
      pPerm_swap_fin3 (by decide), pPerm_threeCycle_fin3 hc1_3.1 hc1_3.2,
      pPerm_threeCycle_fin3 hc2_3.1 hc2_3.2]
    have h3! : ((3 : ℕ).factorial : ℂ) = 6 := by norm_num
    rw [h3!]
    congr 1
    simp only [Algebra.smul_def, map_ofNat]
    ring
  have hs111 : schur partOf_111 = ((6 : ℂ)⁻¹) • ((pK 1) ^ 3 -
      (3 : ℂ) • (pK 1 * pK 2) + (2 : ℂ) • pK 3) := by
    unfold schur frobRep frobChar
    simp_rw [spechtRep_singleCol_char (by omega) partOf_111 part_111_part]
    rw [hsum_fn, pPerm_one_eq_pow 3, pPerm_swap_fin3 (by decide), pPerm_swap_fin3 (by decide),
      pPerm_swap_fin3 (by decide), pPerm_threeCycle_fin3 hc1_3.1 hc1_3.2,
      pPerm_threeCycle_fin3 hc2_3.1 hc2_3.2]
    have hsign_t01 : Equiv.Perm.sign t01 = -1 := Equiv.Perm.sign_swap (by decide)
    have hsign_t02 : Equiv.Perm.sign t02 = -1 := Equiv.Perm.sign_swap (by decide)
    have hsign_t12 : Equiv.Perm.sign t12 = -1 := Equiv.Perm.sign_swap (by decide)
    have hsign_c1 : Equiv.Perm.sign c1 = 1 := by
      simp [c1, map_mul, hsign_t01, hsign_t12]
    have hsign_c2 : Equiv.Perm.sign c2 = 1 := by
      simp [c2, map_mul, hsign_t01, hsign_t12]
    rw [map_one, hsign_t01, hsign_t02, hsign_t12, hsign_c1, hsign_c2]
    have h3! : ((3 : ℕ).factorial : ℂ) = 6 := by norm_num
    rw [h3!]
    congr 1
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, Algebra.smul_def,
      map_one, map_neg, map_ofNat]
    ring
  obtain ⟨hreg_frob, hreg_dim⟩ := pow_p1_eq_sum_dim_schur 3
  have huniv3 : (Finset.univ : Finset (PartOf 3)) = {partOf_3, partOf_21, partOf_111} := by
    ext ν; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact partOf_3_eq ν
  have hne_3_21 : partOf_3 ≠ partOf_21 := fun h => by
    have := congrArg (fun ν : PartOf 3 => ν.1.part 0) h
    simp [partOf_3, partOf_21, part_3_part, part_21_part] at this
  have hne_3_111 : partOf_3 ≠ partOf_111 := fun h => by
    have := congrArg (fun ν : PartOf 3 => ν.1.part 0) h
    simp [partOf_3, partOf_111, part_3_part, part_111_part] at this
  have hne_21_111 : partOf_21 ≠ partOf_111 := fun h => by
    have := congrArg (fun ν : PartOf 3 => ν.1.part 0) h
    simp [partOf_21, partOf_111, part_21_part, part_111_part] at this
  have hd3 : Module.finrank ℂ (SpechtModule partOf_3) = 1 := by
    have h := spechtRep_singleRow_char (by omega) partOf_3 rfl 1
    rw [Representation.char_one] at h
    exact_mod_cast h
  have hd111 : Module.finrank ℂ (SpechtModule partOf_111) = 1 := by
    have h := spechtRep_singleCol_char (by omega) partOf_111 part_111_part 1
    rw [Representation.char_one, map_one, Units.val_one, Int.cast_one] at h
    exact_mod_cast h
  rw [huniv3, Finset.sum_insert (by simp [hne_3_21, hne_3_111]),
    Finset.sum_insert (by simp [hne_21_111]), Finset.sum_singleton] at hreg_dim hreg_frob
  rw [hd3, hd111] at hreg_dim hreg_frob
  have hd21 : Module.finrank ℂ (SpechtModule partOf_21) = 2 := by
    have hsq : Module.finrank ℂ (SpechtModule partOf_21) ^ 2 = 4 := by
      have : (3 : ℕ).factorial = 6 := rfl
      omega
    have hlt : Module.finrank ℂ (SpechtModule partOf_21) < 3 := by nlinarith
    have hgt : 1 < Module.finrank ℂ (SpechtModule partOf_21) := by nlinarith
    omega
  rw [hd21] at hreg_frob
  have hs21 : schur partOf_21 = ((3 : ℂ)⁻¹) • ((pK 1) ^ 3 - pK 3) := by
    rw [hs3, hs111] at hreg_frob
    have h6 := congrArg (fun x : SymmFunc ℂ => (6 : ℂ) • x) hreg_frob
    simp only [Nat.cast_one, Nat.cast_ofNat, smul_add, smul_sub, smul_smul] at h6
    norm_num at h6
    have h12 : (12 : ℂ) • schur partOf_21 = (4 : ℂ) • ((pK 1) ^ 3 - pK 3) := by
      simp only [Algebra.smul_def, map_ofNat] at h6 ⊢
      linear_combination -h6
    have h12' : (12 : ℂ) • schur partOf_21 = (12 : ℂ) • (((3 : ℂ)⁻¹) • ((pK 1) ^ 3 - pK 3)) := by
      rw [h12, smul_smul]; norm_num
    exact smul_right_injective (SymmFunc ℂ) (by norm_num : (12 : ℂ) ≠ 0) h12'
  exact ⟨hs3, hs111, hs21, hd21⟩

/-- Exact Pieri rules at `n = 3`:
- `s_{(2)} * s_{(1)} = s_{(3)} + s_{(2,1)}`
- `s_{(1,1)} * s_{(1)} = s_{(2,1)} + s_{(1,1,1)}`. -/
theorem schur_pieri_deg3 :
    schur partOf_2 * schur partOf_1 = schur partOf_3 + schur partOf_21 ∧
    schur partOf_11 * schur partOf_1 = schur partOf_21 + schur partOf_111 := by
  rw [schur_1_eq, schur_2_and_11_eq.1, schur_2_and_11_eq.2,
    schur_deg3_eq.1, schur_deg3_eq.2.1, schur_deg3_eq.2.2.1]
  constructor
  · apply smul_right_injective (SymmFunc ℂ) (by norm_num : (6 : ℂ) ≠ 0)
    dsimp only
    rw [smul_mul_assoc, smul_smul]
    simp only [smul_add, smul_sub, smul_smul]
    norm_num
    simp only [Algebra.smul_def, map_ofNat]
    ring
  · apply smul_right_injective (SymmFunc ℂ) (by norm_num : (6 : ℂ) ≠ 0)
    dsimp only
    rw [smul_mul_assoc, smul_smul]
    simp only [smul_add, smul_sub, smul_smul]
    norm_num
    simp only [Algebra.smul_def, map_ofNat]
    ring

/-- Lifted Pieri rules in `SymmFunc QT` (`schurQT`). -/
theorem schurQT_pieri :
    schurQT partOf_1 ^ 2 = schurQT partOf_2 + schurQT partOf_11 ∧
    schurQT partOf_2 * schurQT partOf_1 = schurQT partOf_3 + schurQT partOf_21 ∧
    schurQT partOf_11 * schurQT partOf_1 = schurQT partOf_21 + schurQT partOf_111 := by
  have h1 := congrArg (MvPolynomial.map complexToQT) schur_1_sq
  have h2 := congrArg (MvPolynomial.map complexToQT) schur_pieri_deg3.1
  have h3 := congrArg (MvPolynomial.map complexToQT) schur_pieri_deg3.2
  simp only [map_pow, map_add, map_mul] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Exact `normalizedCumulant` formula at `r = 2` for `lam = ![part_1, part_1]`:
`κ_2(H_{(1)}, H_{(1)}) / (q - 1) = (H_{(2)} - H_{(1)}^2) / (q - 1)`. -/
theorem normalizedCumulant_r2_singletons (H : IntPartition → SymmFunc QT) :
    normalizedCumulant (r := 2) ![part_1, part_1] H =
      MvPolynomial.C ((qQT - 1)⁻¹) * (H part_2 - H part_1 ^ 2) := by
  unfold normalizedCumulant
  have hpow : (qQT - 1) ^ (2 - 1) = qQT - 1 := pow_one _
  rw [hpow]
  congr 1
  have hbot_ne : (⊥ : SetPart 2) ≠ ⊤ := fun h => by
    have := congrArg (fun p : SetPart 2 => p.parts.card) h
    rw [Finpartition.card_bot, Finset.card_fin, parts_card_top (by omega)] at this; omega
  have huniv : (Finset.univ : Finset (SetPart 2)) = {⊤, ⊥} := by
    have hcard : ({⊤, ⊥} : Finset (SetPart 2)).card = 2 := Finset.card_pair hbot_ne.symm
    exact (Finset.eq_univ_of_card _ (by rw [hcard, bell_numbers_1_to_4.2.1])).symm
  rw [huniv, Finset.sum_pair hbot_ne.symm, mobiusTop_top (by omega : 1 ≤ 2),
    parts_top (by omega : 1 ≤ 2), Finset.prod_singleton]
  have htop_sum : blockSum ![part_1, part_1] Finset.univ = part_2 := by
    unfold blockSum; simp [Fin.sum_univ_two, part_1_add_part_1]
  have hmob_bot : mobiusTop (⊥ : SetPart 2) = -1 := by
    unfold mobiusTop; rw [Finpartition.card_bot, Finset.card_fin]; norm_num
  have hbot_parts : (⊥ : SetPart 2).parts = {{(0 : Fin 2)}, {(1 : Fin 2)}} := by
    decide
  have hbot_prod : ∏ B ∈ (⊥ : SetPart 2).parts, H (blockSum ![part_1, part_1] B) = H part_1 ^ 2 := by
    rw [hbot_parts, Finset.prod_pair (by decide)]
    have h0 : blockSum ![part_1, part_1] {(0 : Fin 2)} = part_1 := by simp [blockSum]
    have h1 : blockSum ![part_1, part_1] {(1 : Fin 2)} = part_1 := by simp [blockSum]
    rw [h0, h1, sq]
  rw [htop_sum, hmob_bot, hbot_prod]
  simp only [Int.cast_one, Int.cast_neg, map_one, map_neg]
  ring

/-- Exact `normalizedCumulant` formula at `r = 3` for `lam = ![part_1, part_1, part_1]`
(`paper.tex`, Example 1):
`κ_3(H_{(1)}, H_{(1)}, H_{(1)}) / (q - 1)^2 = (H_{(3)} - 3 H_{(2)} H_{(1)} + 2 H_{(1)}^3) / (q - 1)^2`. -/
theorem normalizedCumulant_r3_singletons (H : IntPartition → SymmFunc QT) :
    normalizedCumulant (r := 3) ![part_1, part_1, part_1] H =
      MvPolynomial.C (((qQT - 1) ^ 2)⁻¹) *
        (H part_3 - (3 : SymmFunc QT) * H part_2 * H part_1 + (2 : SymmFunc QT) * H part_1 ^ 3) := by
  unfold normalizedCumulant
  have hpow : (qQT - 1) ^ (3 - 1) = (qQT - 1) ^ 2 := rfl
  rw [hpow]
  apply congrArg (MvPolynomial.C (((qQT - 1) ^ 2)⁻¹) * ·)
  -- Group `SetPart 3` by `k = π.parts.card ∈ {0, 1, 2, 3}` using `Equiv.sigmaFiberEquiv`:
  let f : SetPart 3 → Fin 4 := fun π => ⟨π.parts.card, Nat.lt_succ_of_le (parts_card_le π)⟩
  let eFib : (Σ k : Fin 4, {π : SetPart 3 // f π = k}) ≃ SetPart 3 :=
    Equiv.sigmaFiberEquiv f
  rw [← Equiv.sum_comp eFib, Fintype.sum_sigma, Fin.sum_univ_four]
  have hfib_sum : ∀ k : Fin 4,
      (∑ p : {π : SetPart 3 // f π = k}, MvPolynomial.C (mobiusTop p.1 : QT) *
        ∏ B ∈ p.1.parts, H (blockSum ![part_1, part_1, part_1] B)) =
      ∑ π : PartOfCard 3 k.1, MvPolynomial.C (mobiusTop π.1 : QT) *
        ∏ B ∈ π.1.parts, H (blockSum ![part_1, part_1, part_1] B) := fun k =>
    Fintype.sum_equiv
      { toFun := fun ⟨π, h⟩ => ⟨π, congrArg Fin.val h⟩
        invFun := fun ⟨π, h⟩ => ⟨π, Fin.ext h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      (fun p : {π : SetPart 3 // f π = k} => MvPolynomial.C (mobiusTop p.1 : QT) *
        ∏ B ∈ p.1.parts, H (blockSum ![part_1, part_1, part_1] B))
      (fun π : PartOfCard 3 k.1 => MvPolynomial.C (mobiusTop π.1 : QT) *
        ∏ B ∈ π.1.parts, H (blockSum ![part_1, part_1, part_1] B))
      (fun ⟨_, _⟩ => rfl)
  simp only [eFib, Equiv.sigmaFiberEquiv_apply]
  rw [hfib_sum 0, hfib_sum 1, hfib_sum 2, hfib_sum 3]
  have h0 : ∑ π : PartOfCard 3 0, MvPolynomial.C (mobiusTop π.1 : QT) *
      ∏ B ∈ π.1.parts, H (blockSum ![part_1, part_1, part_1] B) = 0 := by
    have : IsEmpty (PartOfCard 3 0) :=
      Fintype.card_eq_zero_iff.mp (card_partOfCard_zero (by omega))
    exact Fintype.sum_empty _
  have h1 : ∑ π : PartOfCard 3 1, MvPolynomial.C (mobiusTop π.1 : QT) *
      ∏ B ∈ π.1.parts, H (blockSum ![part_1, part_1, part_1] B) = H part_3 := by
    have huniq : ∀ π : PartOfCard 3 1, π = ⟨⊤, parts_card_top (by omega)⟩ :=
      fun π => Subtype.ext (eq_top_of_parts_card_eq_one (by omega) π.2)
    rw [Finset.sum_eq_single ⟨⊤, parts_card_top (by omega)⟩ (fun π _ hne => absurd (huniq π) hne)
      (fun h => absurd (Finset.mem_univ _) h), mobiusTop_top (by omega : 1 ≤ 3),
      parts_top (by omega : 1 ≤ 3), Finset.prod_singleton]
    have hsum3 : blockSum ![part_1, part_1, part_1] Finset.univ = part_3 := by
      unfold blockSum; simp [Fin.sum_univ_three, part_1_add_part_1, part_1_add_part_2, add_comm]
    rw [hsum3]; simp
  have h2 : ∑ π : PartOfCard 3 2, MvPolynomial.C (mobiusTop π.1 : QT) *
      ∏ B ∈ π.1.parts, H (blockSum ![part_1, part_1, part_1] B) =
      -(3 : SymmFunc QT) * H part_2 * H part_1 := by
    have hterm : ∀ π : PartOfCard 3 2,
        MvPolynomial.C (mobiusTop π.1 : QT) *
          ∏ B ∈ π.1.parts, H (blockSum ![part_1, part_1, part_1] B) = -(H part_2 * H part_1) := by
      intro π
      have hmob : mobiusTop π.1 = -1 := by unfold mobiusTop; rw [π.2]; norm_num
      -- Every 2-block partition of `Fin 3` has one block of size `2` and one block of size `1`!
      have hsum_c : ∑ B ∈ π.1.parts, B.card = 3 := by
        have := π.1.sum_card_parts; simpa using this
      obtain ⟨A, B, hAB, hparts⟩ := Finset.card_eq_two.mp π.2
      rw [hparts, Finset.sum_pair hAB] at hsum_c
      have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr
        (Finset.ne_empty_iff_nonempty.mp (π.1.ne_bot (hparts ▸ Finset.mem_insert_self A {B})))
      have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr
        (Finset.ne_empty_iff_nonempty.mp (π.1.ne_bot (hparts ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))))
      have hblock : ∀ S : Finset (Fin 3),
          (S.card = 1 → blockSum ![part_1, part_1, part_1] S = part_1) ∧
          (S.card = 2 → blockSum ![part_1, part_1, part_1] S = part_2) := fun S => by
        constructor
        · intro hc; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
          fin_cases a <;> simp [blockSum]
        · intro hc; obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
          rw [blockSum, Finset.sum_pair hab]
          fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
          all_goals exact part_1_add_part_1
      rw [hmob, hparts, Finset.prod_pair hAB]
      have hcases : (A.card = 2 ∧ B.card = 1) ∨ (A.card = 1 ∧ B.card = 2) := by omega
      rcases hcases with ⟨hA2, hB1⟩ | ⟨hA1, hB2⟩
      · rw [(hblock A).2 hA2, (hblock B).1 hB1]; simp; ring
      · rw [(hblock A).1 hA1, (hblock B).2 hB2]; simp [mul_comm]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_partOfCard_two (by omega : 1 ≤ 3)]
    norm_num; ring
  have h3 : ∑ π : PartOfCard 3 3, MvPolynomial.C (mobiusTop π.1 : QT) *
      ∏ B ∈ π.1.parts, H (blockSum ![part_1, part_1, part_1] B) = (2 : SymmFunc QT) * H part_1 ^ 3 := by
    have hbot3 : (⊥ : SetPart 3).parts.card = 3 := by rw [Finpartition.card_bot, Finset.card_fin]
    have huniq : ∀ π : PartOfCard 3 3, π = ⟨⊥, hbot3⟩ :=
      fun π => Subtype.ext ((eq_bot_iff_parts_card_eq π.1).mpr π.2)
    rw [Finset.sum_eq_single ⟨⊥, hbot3⟩ (fun π _ hne => absurd (huniq π) hne)
      (fun h => absurd (Finset.mem_univ _) h)]
    have hmob : mobiusTop (⊥ : SetPart 3) = 2 := by unfold mobiusTop; rw [hbot3]; norm_num
    have hparts : (⊥ : SetPart 3).parts = {{(0 : Fin 3)}, {(1 : Fin 3)}, {(2 : Fin 3)}} := by
      decide
    rw [hmob, hparts, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    have hb0 : blockSum ![part_1, part_1, part_1] {(0 : Fin 3)} = part_1 := by simp [blockSum]
    have hb1 : blockSum ![part_1, part_1, part_1] {(1 : Fin 3)} = part_1 := by simp [blockSum]
    have hb2 : blockSum ![part_1, part_1, part_1] {(2 : Fin 3)} = part_1 := by simp [blockSum]
    rw [hb0, hb1, hb2]
    simp only [Int.cast_ofNat, map_ofNat]
    ring
  change (∑ π : PartOfCard 3 0, _) + (∑ π : PartOfCard 3 1, _) +
    (∑ π : PartOfCard 3 2, _) + (∑ π : PartOfCard 3 3, _) = _
  rw [h0, h1, h2, h3]
  ring

/-- The exact modified Macdonald polynomials `H̃_{(1)}`, `H̃_{(2)}`, `H̃_{(3)}` on single-row partitions:
- `H̃_{(1)} = s_{(1)}`
- `H̃_{(2)} = s_{(2)} + q s_{(1,1)}`
- `H̃_{(3)} = s_{(3)} + (q + q^2) s_{(2,1)} + q^3 s_{(1,1,1)}`. -/
noncomputable def H_singleRow (α : IntPartition) : SymmFunc QT :=
  if α = part_1 then schurQT partOf_1
  else if α = part_2 then schurQT partOf_2 + MvPolynomial.C qQT * schurQT partOf_11
  else if α = part_3 then
    schurQT partOf_3 + MvPolynomial.C (qQT + qQT ^ 2) * schurQT partOf_21 +
      MvPolynomial.C (qQT ^ 3) * schurQT partOf_111
  else 1

lemma part_2_ne_part_1 : part_2 ≠ part_1 := fun h => by
  have := congrArg IntPartition.size h; rw [part_2_size, part_1_size] at this; omega

lemma part_3_ne_part_1 : part_3 ≠ part_1 := fun h => by
  have := congrArg IntPartition.size h; rw [part_3_size, part_1_size] at this; omega

lemma part_3_ne_part_2 : part_3 ≠ part_2 := fun h => by
  have := congrArg IntPartition.size h; rw [part_3_size, part_2_size] at this; omega

/-- **Table 1 Row 1 exact verification (`r = 2`, `((1), (1))`)**:
`(H̃_{(2)} - H̃_{(1)}^2) / (q - 1) = s_{(1,1)}`, and its integral-form cumulant equals
`1 · s_{(1,1)}[X(1 - t)]` with coefficient `1 ∈ ℤ_{≥ 0}[q, t]`. -/
theorem example_r2_singletons_exact :
    normalizedCumulant (r := 2) ![part_1, part_1] H_singleRow = schurQT partOf_11 ∧
    normalizedCumulant (r := 2) ![part_1, part_1] (fun α => toIntegralForm α (H_singleRow α)) =
      MvPolynomial.C (1 : QT) * schurPlethysm partOf_11 ∧
    IsNonnegIntPoly (1 : QT) := by
  have hfrob : normalizedCumulant (r := 2) ![part_1, part_1] H_singleRow = schurQT partOf_11 := by
    rw [normalizedCumulant_r2_singletons]
    simp only [H_singleRow, ↓reduceIte, part_2_ne_part_1]
    rw [schurQT_pieri.1]
    have hnum : schurQT partOf_2 + MvPolynomial.C qQT * schurQT partOf_11 -
        (schurQT partOf_2 + schurQT partOf_11) =
        MvPolynomial.C (qQT - 1) * schurQT partOf_11 := by
      rw [map_sub, map_one]; ring
    rw [hnum, ← mul_assoc, ← map_mul, inv_mul_cancel₀ qQT_sub_one_ne_zero, map_one, one_mul]
  refine ⟨hfrob, ?_, ⟨1, by simp⟩⟩
  -- Apply `plethysmOneSubT ∘ tInvSymmFunc` directly (since `N = 0` for `((1), (1))`)!
  have hstep := congrArg (fun F => plethysmOneSubT (tInvSymmFunc F)) hfrob
  have h1 : toIntegralForm part_1 (H_singleRow part_1) = plethysmOneSubT (tInvSymmFunc (H_singleRow part_1)) := by
    unfold toIntegralForm; rw [part_1_nStat, pow_zero, map_one, one_mul]; rfl
  have h2 : toIntegralForm part_2 (H_singleRow part_2) = plethysmOneSubT (tInvSymmFunc (H_singleRow part_2)) := by
    unfold toIntegralForm; rw [part_2_nStat, pow_zero, map_one, one_mul]; rfl
  rw [normalizedCumulant_r2_singletons, h1, h2]
  rw [normalizedCumulant_r2_singletons] at hstep
  have hq : tInvQT ((qQT - 1)⁻¹) = (qQT - 1)⁻¹ := by simp [map_inv₀, map_sub, map_one]
  rw [map_mul, tInvSymmFunc_C, hq, map_mul, plethysmOneSubT_C, map_sub, map_pow, map_sub, map_pow,
    tInvSymmFunc_schurQT] at hstep
  rw [hstep, map_one, one_mul]; rfl

/-- **`paper.tex` Example 1 & Table 1 Row 2 exact verbatim verification (`r = 3`, `((1), (1), (1))`)**:
1. `normalizedCumulant ![part_1, part_1, part_1] H_singleRow = s_{(2,1)} + (q + 2) s_{(1^3)}`.
2. Integral-form cumulant `κ_3(J_{(1)}, J_{(1)}, J_{(1)}) / (q - 1)^2 = s_{(2,1)}[X(1 - t)] + (q + 2) s_{(1^3)}[X(1 - t)]`
   with BOTH coefficients `1, q + 2 ∈ ℤ_{≥ 0}[q, t]` (`IsNonnegIntPoly`).
3. Total dimension polynomial `dim S^{(2,1)} + (q + 2) · dim S^{(1^3)} = 4 + q`, matching Table 1
   dimensions `[4, 1, 0, 0]` for `q = 0, 1, 2, 3`! -/
theorem example_1_r3_singletons_exact :
    normalizedCumulant (r := 3) ![part_1, part_1, part_1] H_singleRow =
      schurQT partOf_21 + MvPolynomial.C (qQT + 2) * schurQT partOf_111 ∧
    normalizedCumulant (r := 3) ![part_1, part_1, part_1] (fun α => toIntegralForm α (H_singleRow α)) =
      MvPolynomial.C (1 : QT) * schurPlethysm partOf_21 +
        MvPolynomial.C (qQT + 2) * schurPlethysm partOf_111 ∧
    IsNonnegIntPoly (1 : QT) ∧
    IsNonnegIntPoly (qQT + 2) ∧
    (Module.finrank ℂ (SpechtModule partOf_21) + 2 * Module.finrank ℂ (SpechtModule partOf_111) = 4 ∧
     Module.finrank ℂ (SpechtModule partOf_111) = 1) := by
  have hfrob : normalizedCumulant (r := 3) ![part_1, part_1, part_1] H_singleRow =
      schurQT partOf_21 + MvPolynomial.C (qQT + 2) * schurQT partOf_111 := by
    rw [normalizedCumulant_r3_singletons]
    simp only [H_singleRow, ↓reduceIte, part_2_ne_part_1, part_3_ne_part_1, part_3_ne_part_2]
    have h21 : (schurQT partOf_2 + MvPolynomial.C qQT * schurQT partOf_11) * schurQT partOf_1 =
        schurQT partOf_3 + MvPolynomial.C (1 + qQT) * schurQT partOf_21 +
          MvPolynomial.C qQT * schurQT partOf_111 := by
      rw [add_mul, mul_assoc, schurQT_pieri.2.1, schurQT_pieri.2.2, map_add, map_one]
      ring
    have h13 : schurQT partOf_1 ^ 3 =
        schurQT partOf_3 + (2 : SymmFunc QT) * schurQT partOf_21 + schurQT partOf_111 := by
      rw [pow_succ, schurQT_pieri.1, add_mul, schurQT_pieri.2.1, schurQT_pieri.2.2]
      ring
    rw [mul_assoc 3, h21, h13]
    have hnum : schurQT partOf_3 + MvPolynomial.C (qQT + qQT ^ 2) * schurQT partOf_21 +
          MvPolynomial.C (qQT ^ 3) * schurQT partOf_111 -
        3 * (schurQT partOf_3 + MvPolynomial.C (1 + qQT) * schurQT partOf_21 +
          MvPolynomial.C qQT * schurQT partOf_111) +
        2 * (schurQT partOf_3 + 2 * schurQT partOf_21 + schurQT partOf_111) =
        MvPolynomial.C ((qQT - 1) ^ 2) *
          (schurQT partOf_21 + MvPolynomial.C (qQT + 2) * schurQT partOf_111) := by
      simp only [map_pow, map_add, map_sub, map_one, map_ofNat]
      ring
    rw [hnum, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (pow_ne_zero 2 qQT_sub_one_ne_zero), map_one, one_mul]
  have hint : normalizedCumulant (r := 3) ![part_1, part_1, part_1] (fun α => toIntegralForm α (H_singleRow α)) =
      MvPolynomial.C (1 : QT) * schurPlethysm partOf_21 +
        MvPolynomial.C (qQT + 2) * schurPlethysm partOf_111 := by
    have hstep := congrArg (fun F => plethysmOneSubT (tInvSymmFunc F)) hfrob
    have h1 : toIntegralForm part_1 (H_singleRow part_1) = plethysmOneSubT (tInvSymmFunc (H_singleRow part_1)) := by
      unfold toIntegralForm; rw [part_1_nStat, pow_zero, map_one, one_mul]; rfl
    have h2 : toIntegralForm part_2 (H_singleRow part_2) = plethysmOneSubT (tInvSymmFunc (H_singleRow part_2)) := by
      unfold toIntegralForm; rw [part_2_nStat, pow_zero, map_one, one_mul]; rfl
    have h3 : toIntegralForm part_3 (H_singleRow part_3) = plethysmOneSubT (tInvSymmFunc (H_singleRow part_3)) := by
      unfold toIntegralForm; rw [part_3_nStat, pow_zero, map_one, one_mul]; rfl
    rw [normalizedCumulant_r3_singletons, h1, h2, h3]
    rw [normalizedCumulant_r3_singletons] at hstep
    have hq2 : tInvQT (((qQT - 1) ^ 2)⁻¹) = ((qQT - 1) ^ 2)⁻¹ := by
      simp [map_inv₀, map_pow, map_sub, map_one]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, tInvSymmFunc_C, hq2, tInvQT_qQT,
      plethysmOneSubT_C, tInvSymmFunc_schurQT] at hstep
    rw [hstep, map_one, one_mul, map_add, map_ofNat]; rfl
  have hnonneg_qp2 : IsNonnegIntPoly (qQT + 2) :=
    ⟨MvPolynomial.X 0 + 2, by
      simp [polyQTNatToQT, qQT, qPoly, map_add, map_ofNat]⟩
  have hd111 : Module.finrank ℂ (SpechtModule partOf_111) = 1 := by
    have h := spechtRep_singleCol_char (by omega) partOf_111 part_111_part 1
    rw [Representation.char_one, map_one, Units.val_one, Int.cast_one] at h
    exact_mod_cast h
  refine ⟨hfrob, hint, ⟨1, by simp⟩, hnonneg_qp2, ?_, hd111⟩
  rw [schur_deg3_eq.2.2.2, hd111]

/-- Empty-partition cumulant vanishing controls for `r = 2` and `r = 3` (`paper.tex`, Proof of
Theorem 1, paragraph 2). -/
theorem example_empty_partition_vanishing (H : IntPartition → SymmFunc QT) (hH0 : H 0 = 1) :
    normalizedCumulant (r := 2) ![part_1, (0 : IntPartition)] H = 0 ∧
    normalizedCumulant (r := 3) ![part_1, part_2, (0 : IntPartition)] H = 0 := by
  constructor
  · unfold normalizedCumulant
    have hsum := cumulant_eq_zero_of_empty H hH0 (r := 2) (by omega) ![part_1, 0] 1 rfl
    simp only [← map_intCast (MvPolynomial.C : QT →+* SymmFunc QT)] at hsum
    rw [hsum, mul_zero]
  · unfold normalizedCumulant
    have hsum := cumulant_eq_zero_of_empty H hH0 (r := 3) (by omega) ![part_1, part_2, 0] 2 rfl
    simp only [← map_intCast (MvPolynomial.C : QT →+* SymmFunc QT)] at hsum
    rw [hsum, mul_zero]

end Dolega
