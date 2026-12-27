module

public import DrumondTerraCunha.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section

open scoped BigOperators Matrix ComplexOrder Topology
open Matrix

namespace DrumondTerraCunha

/-!
# Quantum Channels (CPTP Maps), Kraus Representation, and Superoperator Topology

Foundational channel theory on bipartite operator algebras `Op dA dB`:
- Complete positivity (`IsCompletelyPositive`), trace preservation (`IsTracePreserving`),
  and CPTP maps (`IsCPTP`).
- Unitary conjugations (`unitaryConj`) and local unitary channels (`IsLocalUnitaryChannel`).
- Superoperator matrix representation (`superOpMatrix` / `superOpOfMatrix`) and equivalence
  between pointwise and superoperator continuity.
- Choi's theorem (`IsCompletelyPositive.exists_kraus`, `IsCPTP.exists_kraus`): every CP/CPTP
  map admits a finite Kraus decomposition.
- Kraus purity and pair-sum proportionality lemmas (`kraus_purity_eq`,
  `kraus_pair_sum_proportional`) for Stinespring rigidity.
- Local invertibility near the identity (`exists_nhds_id_invertible`): an open neighborhood
  of `id` on which every CPTP map is invertible with `Φ⁻¹ (maxMixed) ∈ int(Sep)` and
  computational-basis overlap `> 3/4`.
- Closedness of the set of CP superoperators (`isCompletelyPositive_isClosed`) and of the
  set of local unitary superoperators (`localUnitarySuperOpSet_isClosed`).
-/

/-! ### 1. Superoperator Definitions and Matrix Representation -/

/-- Matrix representation space for linear superoperators on `Op dA dB`. -/
abbrev SuperOp (dA dB : ℕ) :=
  Matrix (Bip dA dB × Bip dA dB) (Bip dA dB × Bip dA dB) ℂ

/-- Action of `id_k ⊗ Φ` on block matrices indexed by `Fin k × Bip dA dB`. -/
def idTensor {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) (k : ℕ)
    (M : Matrix (Fin k × Bip dA dB) (Fin k × Bip dA dB) ℂ) :
    Matrix (Fin k × Bip dA dB) (Fin k × Bip dA dB) ℂ :=
  Matrix.of fun ⟨r₁, p₁⟩ ⟨r₂, p₂⟩ =>
    Φ (Matrix.of fun q₁ q₂ => M (r₁, q₁) (r₂, q₂)) p₁ p₂

/-- Complete positivity of a linear map `Φ : Op dA dB →ₗ[ℂ] Op dA dB`. -/
def IsCompletelyPositive {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin k × Bip dA dB) (Fin k × Bip dA dB) ℂ),
    M.PosSemidef → (idTensor Φ k M).PosSemidef

/-- Trace preservation of a linear map `Φ : Op dA dB →ₗ[ℂ] Op dA dB`. -/
def IsTracePreserving {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) : Prop :=
  ∀ X : Op dA dB, (Φ X).trace = X.trace

/-- Completely positive trace-preserving (CPTP) quantum channel. -/
def IsCPTP {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) : Prop :=
  IsCompletelyPositive Φ ∧ IsTracePreserving Φ

/-- Unitary conjugation channel `X ↦ U X Uᴴ`. -/
def unitaryConj {dA dB : ℕ} (U : Matrix.unitaryGroup (Bip dA dB) ℂ) :
    Op dA dB →ₗ[ℂ] Op dA dB where
  toFun X := U.1 * X * U.1ᴴ
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp

/-- Local unitary channel `X ↦ (U_A ⊗ U_B) X (U_A ⊗ U_B)ᴴ`. -/
def IsLocalUnitaryChannel {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) : Prop :=
  ∃ (UA : Matrix.unitaryGroup (Fin dA) ℂ) (UB : Matrix.unitaryGroup (Fin dB) ℂ),
    Φ = unitaryConj ⟨matKron UA.1 UB.1, matKron_mem_unitary UA UB⟩

/-- Matrix representation of a linear superoperator in the matrix-unit basis. -/
def superOpMatrix {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) : SuperOp dA dB :=
  Matrix.of fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ => Φ (Matrix.single q₁ q₂ 1) p₁ p₂

/-- Linear superoperator reconstructed from its matrix representation. -/
def superOpOfMatrix {dA dB : ℕ} (M : SuperOp dA dB) : Op dA dB →ₗ[ℂ] Op dA dB where
  toFun X := Matrix.of fun p₁ p₂ => ∑ q : Bip dA dB × Bip dA dB, M (p₁, p₂) q * X q.1 q.2
  map_add' X Y := Matrix.ext fun p₁ p₂ =>
    Eq.trans
      (Finset.sum_congr rfl fun q _ => mul_add (M (p₁, p₂) q) (X q.1 q.2) (Y q.1 q.2))
      Finset.sum_add_distrib
  map_smul' c X := Matrix.ext fun p₁ p₂ =>
    Eq.trans
      (Finset.sum_congr rfl fun q _ => mul_left_comm (M (p₁, p₂) q) c (X q.1 q.2))
      (Finset.mul_sum Finset.univ (fun q => M (p₁, p₂) q * X q.1 q.2) c).symm

lemma matrix_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    X = ∑ q : ι × ι, X q.1 q.2 • Matrix.single q.1 q.2 (1 : ℂ) := by
  ext p₁ p₂
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
  rw [Finset.sum_eq_single (p₁, p₂)]
  · simp
  · intro q _ hq
    have : ¬ (q.1 = p₁ ∧ q.2 = p₂) := by
      intro h
      exact hq (Prod.ext h.1 h.2)
    simp [Matrix.of_apply, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma superOpOfMatrix_superOpMatrix {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) :
    superOpOfMatrix (superOpMatrix Φ) = Φ := by
  ext X p₁ p₂
  change ∑ q : Bip dA dB × Bip dA dB, Φ (Matrix.single q.1 q.2 1) p₁ p₂ * X q.1 q.2 = Φ X p₁ p₂
  conv_rhs => rw [matrix_eq_sum_single X]
  rw [map_sum]
  simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun q _ => mul_comm _ _

lemma superOpMatrix_superOpOfMatrix {dA dB : ℕ} (M : SuperOp dA dB) :
    superOpMatrix (superOpOfMatrix M) = M := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  change ∑ r : Bip dA dB × Bip dA dB,
    M (p₁, p₂) r * Matrix.single q₁ q₂ (1 : ℂ) r.1 r.2 = M (p₁, p₂) (q₁, q₂)
  rw [Finset.sum_eq_single (q₁, q₂)]
  · simp [Matrix.single]
  · intro r _ hr
    have : ¬ (q₁ = r.1 ∧ q₂ = r.2) := by
      intro h
      exact hr (Prod.ext h.1.symm h.2.symm)
    simp [Matrix.single, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma superOpMatrix_injective {dA dB : ℕ} :
    Function.Injective (superOpMatrix (dA := dA) (dB := dB)) := by
  intro Φ Ψ h
  rw [← superOpOfMatrix_superOpMatrix Φ, ← superOpOfMatrix_superOpMatrix Ψ, h]

lemma superOpMatrix_id {dA dB : ℕ} :
    superOpMatrix (LinearMap.id : Op dA dB →ₗ[ℂ] Op dA dB) = 1 := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [superOpMatrix, Matrix.of_apply, LinearMap.id_apply, Matrix.single, Matrix.one_apply]
  by_cases h : (p₁, p₂) = (q₁, q₂)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simp
  · have h' : ¬ (q₁ = p₁ ∧ q₂ = p₂) := fun ⟨h1, h2⟩ => h (Prod.ext h1.symm h2.symm)
    simp [h, h']

lemma superOpMatrix_comp {dA dB : ℕ} (Φ Ψ : Op dA dB →ₗ[ℂ] Op dA dB) :
    superOpMatrix (Φ ∘ₗ Ψ) = superOpMatrix Φ * superOpMatrix Ψ := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [superOpMatrix, Matrix.of_apply, LinearMap.comp_apply, Matrix.mul_apply]
  have hΨ : Ψ (Matrix.single q₁ q₂ 1) =
      ∑ r : Bip dA dB × Bip dA dB,
        Ψ (Matrix.single q₁ q₂ 1) r.1 r.2 • Matrix.single r.1 r.2 (1 : ℂ) :=
    matrix_eq_sum_single _
  conv_lhs => rw [hΨ]
  rw [map_sum]
  simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

lemma superOpMatrix_add {dA dB : ℕ} (Φ Ψ : Op dA dB →ₗ[ℂ] Op dA dB) :
    superOpMatrix (Φ + Ψ) = superOpMatrix Φ + superOpMatrix Ψ := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp [superOpMatrix]

lemma superOpMatrix_smul {dA dB : ℕ} (c : ℂ) (Φ : Op dA dB →ₗ[ℂ] Op dA dB) :
    superOpMatrix (c • Φ) = c • superOpMatrix Φ := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp [superOpMatrix]

lemma superOpMatrix_zero {dA dB : ℕ} :
    superOpMatrix (0 : Op dA dB →ₗ[ℂ] Op dA dB) = 0 := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp [superOpMatrix]

lemma superOpOfMatrix_one {dA dB : ℕ} :
    superOpOfMatrix (1 : SuperOp dA dB) = LinearMap.id := by
  rw [← superOpMatrix_id, superOpOfMatrix_superOpMatrix]

lemma superOpOfMatrix_mul {dA dB : ℕ} (M N : SuperOp dA dB) :
    superOpOfMatrix (M * N) = superOpOfMatrix M ∘ₗ superOpOfMatrix N := by
  apply superOpMatrix_injective
  rw [superOpMatrix_comp, superOpMatrix_superOpOfMatrix,
    superOpMatrix_superOpOfMatrix, superOpMatrix_superOpOfMatrix]

lemma continuous_superOpOfMatrix_apply {dA dB : ℕ} (X : Op dA dB) :
    Continuous fun M : SuperOp dA dB => superOpOfMatrix M X := by
  refine continuous_pi fun p₁ => continuous_pi fun p₂ => ?_
  change Continuous fun M : SuperOp dA dB =>
    ∑ q : Bip dA dB × Bip dA dB, M (p₁, p₂) q * X q.1 q.2
  refine continuous_finsetSum _ fun q _ => ?_
  have hEntry : Continuous fun M : SuperOp dA dB => M (p₁, p₂) q :=
    (continuous_apply q).comp (continuous_apply (p₁, p₂))
  exact hEntry.mul continuous_const

lemma continuous_superOpMatrix_iff {dA dB : ℕ} {X : Type*} [TopologicalSpace X]
    (Λ : X → (Op dA dB →ₗ[ℂ] Op dA dB)) :
    (∀ A : Op dA dB, Continuous fun x => Λ x A) ↔
      Continuous fun x => superOpMatrix (Λ x) := by
  constructor
  · intro h
    refine continuous_pi fun p => continuous_pi fun q => ?_
    exact ((continuous_apply p.2).comp ((continuous_apply p.1).comp
      (h (Matrix.single q.1 q.2 1))))
  · intro h A
    have hEq : (fun x => Λ x A) = fun x => superOpOfMatrix (superOpMatrix (Λ x)) A := by
      funext x
      rw [superOpOfMatrix_superOpMatrix]
    rw [hEq]
    exact (continuous_superOpOfMatrix_apply A).comp h

/-! ### 2. Basic Properties of CP, TP, CPTP, and Unitary Channels -/

lemma idTensor_id {dA dB : ℕ} (k : ℕ)
    (M : Matrix (Fin k × Bip dA dB) (Fin k × Bip dA dB) ℂ) :
    idTensor (LinearMap.id : Op dA dB →ₗ[ℂ] Op dA dB) k M = M := by
  ext ⟨r₁, p₁⟩ ⟨r₂, p₂⟩
  rfl

lemma idTensor_comp {dA dB : ℕ} (Φ Ψ : Op dA dB →ₗ[ℂ] Op dA dB) (k : ℕ)
    (M : Matrix (Fin k × Bip dA dB) (Fin k × Bip dA dB) ℂ) :
    idTensor (Φ ∘ₗ Ψ) k M = idTensor Φ k (idTensor Ψ k M) := by
  ext ⟨r₁, p₁⟩ ⟨r₂, p₂⟩
  rfl

lemma idTensor_add {dA dB : ℕ} (Φ Ψ : Op dA dB →ₗ[ℂ] Op dA dB) (k : ℕ)
    (M : Matrix (Fin k × Bip dA dB) (Fin k × Bip dA dB) ℂ) :
    idTensor (Φ + Ψ) k M = idTensor Φ k M + idTensor Ψ k M := by
  ext ⟨r₁, p₁⟩ ⟨r₂, p₂⟩
  rfl

lemma idTensor_smul {dA dB : ℕ} (c : ℂ) (Φ : Op dA dB →ₗ[ℂ] Op dA dB) (k : ℕ)
    (M : Matrix (Fin k × Bip dA dB) (Fin k × Bip dA dB) ℂ) :
    idTensor (c • Φ) k M = c • idTensor Φ k M := by
  ext ⟨r₁, p₁⟩ ⟨r₂, p₂⟩
  rfl

lemma idTensor_sum {dA dB : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Op dA dB →ₗ[ℂ] Op dA dB)) (k : ℕ)
    (M : Matrix (Fin k × Bip dA dB) (Fin k × Bip dA dB) ℂ) :
    idTensor (∑ i ∈ s, f i) k M = ∑ i ∈ s, idTensor (f i) k M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext ⟨r₁, p₁⟩ ⟨r₂, p₂⟩
    simp [idTensor]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, idTensor_add, ih, Finset.sum_insert ha]

lemma IsCompletelyPositive.id {dA dB : ℕ} :
    IsCompletelyPositive (LinearMap.id : Op dA dB →ₗ[ℂ] Op dA dB) := by
  intro k M hM
  simpa [idTensor_id] using hM

lemma IsCompletelyPositive.comp {dA dB : ℕ} {Φ Ψ : Op dA dB →ₗ[ℂ] Op dA dB}
    (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Φ ∘ₗ Ψ) := by
  intro k M hM
  rw [idTensor_comp]
  exact hΦ k _ (hΨ k M hM)

lemma IsCompletelyPositive.add {dA dB : ℕ} {Φ Ψ : Op dA dB →ₗ[ℂ] Op dA dB}
    (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Φ + Ψ) := by
  intro k M hM
  rw [idTensor_add]
  exact (hΦ k M hM).add (hΨ k M hM)

lemma IsCompletelyPositive.smul_real {dA dB : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {Φ : Op dA dB →ₗ[ℂ] Op dA dB} (hΦ : IsCompletelyPositive Φ) :
    IsCompletelyPositive ((r : ℂ) • Φ) := by
  intro k M hM
  rw [idTensor_smul, ← real_smul_op]
  exact (hΦ k M hM).smul hr

lemma IsCompletelyPositive.sum {dA dB : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Op dA dB →ₗ[ℂ] Op dA dB)} (hf : ∀ i ∈ s, IsCompletelyPositive (f i)) :
    IsCompletelyPositive (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k M _
    have h0 : idTensor (0 : Op dA dB →ₗ[ℂ] Op dA dB) k M = 0 := by
      ext ⟨r₁, p₁⟩ ⟨r₂, p₂⟩
      simp [idTensor]
    simpa [h0] using (Matrix.PosSemidef.zero (n := Fin k × Bip dA dB) (R := ℂ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Conjugation by a single operator `K` as a linear superoperator. -/
def conjMap {dA dB : ℕ} (K : Op dA dB) : Op dA dB →ₗ[ℂ] Op dA dB where
  toFun X := K * X * Kᴴ
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp

lemma idTensor_conjMap {dA dB : ℕ} (K : Op dA dB) (k : ℕ)
    (M : Matrix (Fin k × Bip dA dB) (Fin k × Bip dA dB) ℂ) :
    idTensor (conjMap K) k M =
      (Matrix.of fun ⟨r₁, p₁⟩ ⟨r₂, p₂⟩ => if r₁ = r₂ then K p₁ p₂ else 0) * M *
      (Matrix.of fun ⟨r₁, p₁⟩ ⟨r₂, p₂⟩ => if r₁ = r₂ then K p₁ p₂ else 0)ᴴ := by
  set IK : Matrix (Fin k × Bip dA dB) (Fin k × Bip dA dB) ℂ :=
    Matrix.of fun ⟨r₁, p₁⟩ ⟨r₂, p₂⟩ => if r₁ = r₂ then K p₁ p₂ else 0
  ext ⟨r₁, p₁⟩ ⟨r₂, p₂⟩
  simp only [idTensor, conjMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, IK]
  calc
    ∑ q₂ : Bip dA dB, (∑ q₁ : Bip dA dB, K p₁ q₁ * M (r₁, q₁) (r₂, q₂)) * star (K p₂ q₂)
      = ∑ q₂ : Bip dA dB,
          (∑ q₁ : Bip dA dB,
            (if r₁ = r₁ then K p₁ q₁ else 0) * M (r₁, q₁) (r₂, q₂)) *
            star (if r₂ = r₂ then K p₂ q₂ else 0) := by simp
    _ = ∑ x₂ : Fin k × Bip dA dB,
          (∑ x₁ : Fin k × Bip dA dB,
            (if r₁ = x₁.1 then K p₁ x₁.2 else 0) * M x₁ x₂) *
            star (if r₂ = x₂.1 then K p₂ x₂.2 else 0) := by
          symm
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single r₂]
          · refine Finset.sum_congr rfl fun q₂ _ => ?_
            congr 1
            rw [Fintype.sum_prod_type]
            rw [Finset.sum_eq_single r₁]
            · intro r _ hr
              simp [Ne.symm hr]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r _ hr
            simp [Ne.symm hr]
          · intro h; exact absurd (Finset.mem_univ _) h

lemma IsCompletelyPositive.conjMap {dA dB : ℕ} (K : Op dA dB) :
    IsCompletelyPositive (conjMap K) := by
  intro k M hM
  rw [idTensor_conjMap]
  exact hM.mul_mul_conjTranspose_same _

lemma IsCompletelyPositive.of_kraus {dA dB m : ℕ} {Φ : Op dA dB →ₗ[ℂ] Op dA dB}
    (K : Fin m → Op dA dB) (hΦ : ∀ X, Φ X = ∑ r, K r * X * (K r)ᴴ) :
    IsCompletelyPositive Φ := by
  have hEq : Φ = ∑ r : Fin m, DrumondTerraCunha.conjMap (K r) := by
    ext X p q
    simp [hΦ X, DrumondTerraCunha.conjMap, Matrix.sum_apply]
  rw [hEq]
  exact IsCompletelyPositive.sum _ fun r _ => IsCompletelyPositive.conjMap (K r)

lemma IsCompletelyPositive.unitaryConj {dA dB : ℕ}
    (U : Matrix.unitaryGroup (Bip dA dB) ℂ) :
    IsCompletelyPositive (unitaryConj U) := by
  exact IsCompletelyPositive.conjMap U.1

lemma IsTracePreserving.id {dA dB : ℕ} :
    IsTracePreserving (LinearMap.id : Op dA dB →ₗ[ℂ] Op dA dB) :=
  fun _ => rfl

lemma IsTracePreserving.comp {dA dB : ℕ} {Φ Ψ : Op dA dB →ₗ[ℂ] Op dA dB}
    (hΦ : IsTracePreserving Φ) (hΨ : IsTracePreserving Ψ) :
    IsTracePreserving (Φ ∘ₗ Ψ) :=
  fun X => (hΦ (Ψ X)).trans (hΨ X)

lemma IsTracePreserving.unitaryConj {dA dB : ℕ}
    (U : Matrix.unitaryGroup (Bip dA dB) ℂ) :
    IsTracePreserving (unitaryConj U) := by
  intro X
  change (U.1 * X * U.1ᴴ).trace = X.trace
  rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  have hU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.2)
  rw [← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma IsTracePreserving.of_kraus {dA dB m : ℕ} {Φ : Op dA dB →ₗ[ℂ] Op dA dB}
    (K : Fin m → Op dA dB) (hΦ : ∀ X, Φ X = ∑ r, K r * X * (K r)ᴴ)
    (hsum : ∑ r, (K r)ᴴ * K r = 1) :
    IsTracePreserving Φ := by
  intro X
  rw [hΦ X, Matrix.trace_sum]
  calc
    ∑ r, (K r * X * (K r)ᴴ).trace
      = ∑ r, ((K r)ᴴ * K r * X).trace := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ r, (K r)ᴴ * K r) * X).trace := by
          rw [Finset.sum_mul, Matrix.trace_sum]
    _ = X.trace := by rw [hsum, Matrix.one_mul]

lemma IsCPTP.id {dA dB : ℕ} : IsCPTP (LinearMap.id : Op dA dB →ₗ[ℂ] Op dA dB) :=
  ⟨IsCompletelyPositive.id, IsTracePreserving.id⟩

lemma IsCPTP.comp {dA dB : ℕ} {Φ Ψ : Op dA dB →ₗ[ℂ] Op dA dB}
    (hΦ : IsCPTP Φ) (hΨ : IsCPTP Ψ) : IsCPTP (Φ ∘ₗ Ψ) :=
  ⟨hΦ.1.comp hΨ.1, hΦ.2.comp hΨ.2⟩

lemma IsCPTP.unitaryConj {dA dB : ℕ} (U : Matrix.unitaryGroup (Bip dA dB) ℂ) :
    IsCPTP (unitaryConj U) :=
  ⟨IsCompletelyPositive.unitaryConj U, IsTracePreserving.unitaryConj U⟩

lemma IsCPTP.of_localUnitary {dA dB : ℕ} {Φ : Op dA dB →ₗ[ℂ] Op dA dB}
    (hΦ : IsLocalUnitaryChannel Φ) : IsCPTP Φ := by
  rcases hΦ with ⟨UA, UB, rfl⟩
  exact IsCPTP.unitaryConj _

lemma IsCompletelyPositive.preserves_posSemidef {dA dB : ℕ}
    {Φ : Op dA dB →ₗ[ℂ] Op dA dB} (hΦ : IsCompletelyPositive Φ)
    {M : Op dA dB} (hM : M.PosSemidef) : (Φ M).PosSemidef := by
  let M1 : Matrix (Fin 1 × Bip dA dB) (Fin 1 × Bip dA dB) ℂ :=
    Matrix.of fun ⟨_, p⟩ ⟨_, q⟩ => M p q
  have hM1 : M1.PosSemidef := by
    refine psd_of_re_dotProduct_nonneg ?_ ?_
    · ext ⟨r₁, p⟩ ⟨r₂, q⟩
      simpa [M1, Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian.eq p) q
    · intro v
      let w : Bip dA dB → ℂ := fun p => v (0, p)
      have hEq : star v ⬝ᵥ M1 *ᵥ v = star w ⬝ᵥ M *ᵥ w := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, M1, Matrix.of_apply, w]
        rw [Fintype.sum_prod_type]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        rw [Fintype.sum_prod_type]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [hEq]
      exact psd_re_dotProduct_nonneg hM w
  have hΦM1 : (idTensor Φ 1 M1).PosSemidef := hΦ 1 M1 hM1
  have hEntry : ∀ p q, idTensor Φ 1 M1 (0, p) (0, q) = Φ M p q := by
    intro p q
    simp only [idTensor, Matrix.of_apply]
    have hEq : (Matrix.of fun q₁ q₂ => M1 (0, q₁) (0, q₂)) = M := by
      ext q₁ q₂; rfl
    rw [hEq]
  refine psd_of_re_dotProduct_nonneg ?_ ?_
  · ext p q
    have hH := congrFun (congrFun hΦM1.isHermitian.eq (0, p)) (0, q)
    simpa [Matrix.conjTranspose_apply, hEntry] using hH
  · intro w
    let v : Fin 1 × Bip dA dB → ℂ := fun ⟨_, p⟩ => w p
    have hEq : star w ⬝ᵥ (Φ M) *ᵥ w = star v ⬝ᵥ (idTensor Φ 1 M1) *ᵥ v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v]
      conv_rhs => rw [Fintype.sum_prod_type]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      conv_rhs => rw [Fintype.sum_prod_type]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      refine Finset.sum_congr rfl fun q _ => by rw [hEntry]
    rw [hEq]
    exact psd_re_dotProduct_nonneg hΦM1 v

private lemma posSemidef_finset_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) {f : α → Matrix ι ι ℂ} (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero (n := ι) (R := ℂ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma IsCompletelyPositive.preserves_isHermitian {dA dB : ℕ}
    {Φ : Op dA dB →ₗ[ℂ] Op dA dB} (hΦ : IsCompletelyPositive Φ)
    {H : Op dA dB} (hH : H.IsHermitian) : (Φ H).IsHermitian := by
  -- Express `H` as a difference of two positive semidefinite operators via spectral decomposition
  let lam := hH.eigenvalues
  let v := fun i => (hH.eigenvectorBasis i : Bip dA dB → ℂ)
  let Hpos : Op dA dB := ∑ i, ((max (lam i) 0 : ℝ) : ℂ) • projVec (v i)
  let Hneg : Op dA dB := ∑ i, ((max (-lam i) 0 : ℝ) : ℂ) • projVec (v i)
  have hHpos : Hpos.PosSemidef := by
    refine posSemidef_finset_sum Finset.univ fun i _ => ?_
    rw [← real_smul_op]
    exact (projVec_posSemidef (v i)).smul (le_max_right _ _)
  have hHneg : Hneg.PosSemidef := by
    refine posSemidef_finset_sum Finset.univ fun i _ => ?_
    rw [← real_smul_op]
    exact (projVec_posSemidef (v i)).smul (le_max_right _ _)
  have hDecomp : H = Hpos - Hneg := by
    have hSpec := hH.spectral_theorem
    ext p q
    have hEq := congrFun (congrFun hSpec p) q
    rw [hEq]
    simp only [Hpos, Hneg, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      projVec, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    rw [← Finset.sum_sub_distrib]
    have hLHS :
        ∑ k, (∑ j, (hH.eigenvectorUnitary : Op dA dB) p j *
          (if j = k then ((lam j : ℝ) : ℂ) else 0)) *
            star ((hH.eigenvectorUnitary : Op dA dB) q k) =
        ∑ k, ((lam k : ℝ) : ℂ) * (v k p * star (v k q)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, v, Matrix.IsHermitian.eigenvectorUnitary_apply]
        ring
      · intro j _ hjk
        simp [hjk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hLHS]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hreal : (lam k : ℝ) = max (lam k) 0 - max (-lam k) 0 := by
      rcases le_total 0 (lam k) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hc : ((lam k : ℝ) : ℂ) = ((max (lam k) 0 : ℝ) : ℂ) - ((max (-lam k) 0 : ℝ) : ℂ) := by
      exact_mod_cast hreal
    rw [hc]
    ring
  rw [hDecomp, map_sub]
  exact (hΦ.preserves_posSemidef hHpos).isHermitian.sub
    (hΦ.preserves_posSemidef hHneg).isHermitian

lemma IsCPTP.preserves_densityOp {dA dB : ℕ} {Φ : Op dA dB →ₗ[ℂ] Op dA dB}
    (hΦ : IsCPTP Φ) {ρ : Op dA dB} (hρ : IsDensityOp ρ) : IsDensityOp (Φ ρ) :=
  ⟨hΦ.1.preserves_posSemidef hρ.1, (hΦ.2 ρ).trans hρ.2⟩

lemma unitaryConj_one {dA dB : ℕ} :
    unitaryConj (1 : Matrix.unitaryGroup (Bip dA dB) ℂ) = LinearMap.id := by
  ext X p q
  simp [unitaryConj]

lemma unitaryConj_mul {dA dB : ℕ} (U V : Matrix.unitaryGroup (Bip dA dB) ℂ) :
    unitaryConj (U * V) = unitaryConj U ∘ₗ unitaryConj V := by
  ext X p q
  change ((U.1 * V.1) * X * (U.1 * V.1)ᴴ) p q = (U.1 * (V.1 * X * V.1ᴴ) * U.1ᴴ) p q
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma unitaryConj_inv_comp {dA dB : ℕ} (U : Matrix.unitaryGroup (Bip dA dB) ℂ) :
    unitaryConj U⁻¹ ∘ₗ unitaryConj U = LinearMap.id := by
  rw [← unitaryConj_mul, inv_mul_cancel, unitaryConj_one]

lemma unitaryConj_comp_inv {dA dB : ℕ} (U : Matrix.unitaryGroup (Bip dA dB) ℂ) :
    unitaryConj U ∘ₗ unitaryConj U⁻¹ = LinearMap.id := by
  rw [← unitaryConj_mul, mul_inv_cancel, unitaryConj_one]

lemma IsLocalUnitaryChannel.id {dA dB : ℕ} :
    IsLocalUnitaryChannel (LinearMap.id : Op dA dB →ₗ[ℂ] Op dA dB) := by
  refine ⟨1, 1, ?_⟩
  have h1 : (⟨matKron (1 : Matrix.unitaryGroup (Fin dA) ℂ).1
      (1 : Matrix.unitaryGroup (Fin dB) ℂ).1,
      matKron_mem_unitary 1 1⟩ : Matrix.unitaryGroup (Bip dA dB) ℂ) = 1 := by
    apply Subtype.ext
    exact matKron_one
  rw [h1, unitaryConj_one]

lemma IsLocalUnitaryChannel.comp {dA dB : ℕ} {Φ Ψ : Op dA dB →ₗ[ℂ] Op dA dB}
    (hΦ : IsLocalUnitaryChannel Φ) (hΨ : IsLocalUnitaryChannel Ψ) :
    IsLocalUnitaryChannel (Φ ∘ₗ Ψ) := by
  rcases hΦ with ⟨UA₁, UB₁, rfl⟩
  rcases hΨ with ⟨UA₂, UB₂, rfl⟩
  refine ⟨UA₁ * UA₂, UB₁ * UB₂, ?_⟩
  rw [← unitaryConj_mul]
  congr 1
  apply Subtype.ext
  exact matKron_mul UA₁.1 UA₂.1 UB₁.1 UB₂.1

lemma IsLocalUnitaryChannel.exists_inv {dA dB : ℕ} {Φ : Op dA dB →ₗ[ℂ] Op dA dB}
    (hΦ : IsLocalUnitaryChannel Φ) :
    ∃ Ψ : Op dA dB →ₗ[ℂ] Op dA dB,
      IsLocalUnitaryChannel Ψ ∧ Ψ ∘ₗ Φ = LinearMap.id ∧ Φ ∘ₗ Ψ = LinearMap.id := by
  rcases hΦ with ⟨UA, UB, rfl⟩
  let W : Matrix.unitaryGroup (Bip dA dB) ℂ := ⟨matKron UA.1 UB.1, matKron_mem_unitary UA UB⟩
  have hWinv : W⁻¹ = ⟨matKron (UA⁻¹).1 (UB⁻¹).1, matKron_mem_unitary UA⁻¹ UB⁻¹⟩ := by
    apply Subtype.ext
    change (matKron UA.1 UB.1)ᴴ = matKron UA.1ᴴ UB.1ᴴ
    exact matKron_conjTranspose UA.1 UB.1
  refine ⟨unitaryConj W⁻¹, ⟨UA⁻¹, UB⁻¹, by rw [hWinv]⟩,
    unitaryConj_inv_comp W, unitaryConj_comp_inv W⟩

lemma IsLocalUnitaryChannel.preserves_separableCone {dA dB : ℕ}
    {Φ : Op dA dB →ₗ[ℂ] Op dA dB} (hΦ : IsLocalUnitaryChannel Φ)
    {M : Op dA dB} (hM : IsSeparableCone M) : IsSeparableCone (Φ M) := by
  rcases hΦ with ⟨UA, UB, rfl⟩
  exact isSeparableCone_conj_local UA.1 UB.1 hM

lemma IsLocalUnitaryChannel.preserves_separable {dA dB : ℕ}
    {Φ : Op dA dB →ₗ[ℂ] Op dA dB} (hΦ : IsLocalUnitaryChannel Φ)
    {ρ : Op dA dB} (hρ : IsSeparable ρ) : IsSeparable (Φ ρ) :=
  ⟨(IsCPTP.of_localUnitary hΦ).preserves_densityOp hρ.1, hΦ.preserves_separableCone hρ.2⟩

lemma IsLocalUnitaryChannel.preserves_entangled {dA dB : ℕ}
    {Φ : Op dA dB →ₗ[ℂ] Op dA dB} (hΦ : IsLocalUnitaryChannel Φ)
    {ρ : Op dA dB} (hρ : IsEntangled ρ) : IsEntangled (Φ ρ) := by
  refine ⟨(IsCPTP.of_localUnitary hΦ).preserves_densityOp hρ.1, ?_⟩
  intro hSep
  rcases hΦ.exists_inv with ⟨Ψ, hΨ, hΨΦ, _⟩
  have hBack : IsSeparableCone (Ψ (Φ ρ)) := hΨ.preserves_separableCone hSep
  have hId : Ψ (Φ ρ) = ρ := congrFun (congrArg DFunLike.coe hΨΦ) ρ
  rw [hId] at hBack
  exact hρ.2 hBack

/-! ### 3. Choi's Theorem and Kraus Decomposition -/

/-- Every completely positive map admits a finite Kraus representation
`Φ(X) = ∑ r, K r * X * (K r)ᴴ`. -/
theorem IsCompletelyPositive.exists_kraus {dA dB : ℕ}
    {Φ : Op dA dB →ₗ[ℂ] Op dA dB} (hΦ : IsCompletelyPositive Φ) :
    ∃ (m : ℕ) (K : Fin m → Op dA dB), ∀ X : Op dA dB, Φ X = ∑ r, K r * X * (K r)ᴴ := by
  let D : ℕ := Fintype.card (Bip dA dB)
  let e : Fin D ≃ Bip dA dB := (Fintype.equivFin (Bip dA dB)).symm
  -- Unnormalized maximally entangled vector on `Fin D × Bip dA dB`
  let Ω : Fin D × Bip dA dB → ℂ := fun ⟨a, p⟩ => if e a = p then 1 else 0
  let C : Matrix (Fin D × Bip dA dB) (Fin D × Bip dA dB) ℂ := idTensor Φ D (projVec Ω)
  have hC : C.PosSemidef := hΦ D (projVec Ω) (projVec_posSemidef Ω)
  have hC_entry : ∀ (a b : Fin D) (p q : Bip dA dB),
      C (a, p) (b, q) = Φ (Matrix.single (e a) (e b) 1) p q := by
    intro a b p q
    simp only [C, idTensor, Matrix.of_apply]
    have hBlock : (Matrix.of fun q₁ q₂ => projVec Ω (a, q₁) (b, q₂)) =
        Matrix.single (e a) (e b) (1 : ℂ) := by
      ext q₁ q₂
      simp only [Matrix.of_apply, projVec, Ω, Matrix.single_apply]
      by_cases h1 : e a = q₁ <;> by_cases h2 : e b = q₂ <;> simp [h1, h2]
    rw [hBlock]
  have hSpec := psd_spectral_sum hC
  let lam := hC.1.eigenvalues
  let v := fun r => (⇑(hC.1.eigenvectorBasis r) : Fin D × Bip dA dB → ℂ)
  have hlam : ∀ r, 0 ≤ lam r := hC.eigenvalues_nonneg
  let ι := Fin D × Bip dA dB
  let eIdx : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let K : Fin (Fintype.card ι) → Op dA dB := fun r =>
    Matrix.of fun p q => ((Real.sqrt (lam (eIdx r)) : ℝ) : ℂ) * v (eIdx r) (e.symm q, p)
  refine ⟨Fintype.card ι, K, ?_⟩
  have hSingle : ∀ (a b : Fin D),
      Φ (Matrix.single (e a) (e b) 1) = ∑ r, K r * Matrix.single (e a) (e b) 1 * (K r)ᴴ := by
    intro a b
    ext p q
    rw [← hC_entry a b p q, hSpec]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, projVec, Matrix.of_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, K]
    rw [← eIdx.sum_comp]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hInner :
        ∑ x : Bip dA dB,
          (∑ y : Bip dA dB,
            ((Real.sqrt (lam (eIdx r)) : ℝ) : ℂ) * v (eIdx r) (e.symm y, p) *
              Matrix.single (e a) (e b) (1 : ℂ) y x) *
            star (((Real.sqrt (lam (eIdx r)) : ℝ) : ℂ) * v (eIdx r) (e.symm x, q)) =
        (((Real.sqrt (lam (eIdx r)) : ℝ) : ℂ) * ((Real.sqrt (lam (eIdx r)) : ℝ) : ℂ)) *
          (v (eIdx r) (a, p) * star (v (eIdx r) (b, q))) := by
      rw [Finset.sum_eq_single (e b)]
      · rw [Finset.sum_eq_single (e a)]
        · simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one,
            star_mul', Complex.star_def, Complex.conj_ofReal]
          rw [e.symm_apply_apply, e.symm_apply_apply]
          ring
        · intro y _ hy
          simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        have hzero : ∀ y, Matrix.single (e a) (e b) (1 : ℂ) y x = 0 := fun y => by
          simp [hx.symm]
        simp [hzero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hInner]
    have hsq : ((Real.sqrt (lam (eIdx r)) : ℝ) : ℂ) * ((Real.sqrt (lam (eIdx r)) : ℝ) : ℂ) =
        ((lam (eIdx r) : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hlam (eIdx r))
    rw [hsq]
  intro X
  conv_lhs => rw [matrix_eq_sum_single X]
  rw [map_sum]
  have hRhs :
      ∑ r, K r * X * (K r)ᴴ =
      ∑ q : Bip dA dB × Bip dA dB,
        X q.1 q.2 • ∑ r, K r * Matrix.single q.1 q.2 (1 : ℂ) * (K r)ᴴ := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [hRhs]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul]
  congr 1
  have h1 : Matrix.single q.1 q.2 (1 : ℂ) = Matrix.single (e (e.symm q.1)) (e (e.symm q.2)) 1 := by
    simp
  rw [h1]
  exact hSingle (e.symm q.1) (e.symm q.2)

/-- Every CPTP map admits a finite Kraus representation satisfying `∑ r, K_rᴴ K_r = 1`. -/
theorem IsCPTP.exists_kraus {dA dB : ℕ} {Φ : Op dA dB →ₗ[ℂ] Op dA dB} (hΦ : IsCPTP Φ) :
    ∃ (m : ℕ) (K : Fin m → Op dA dB),
      (∀ X : Op dA dB, Φ X = ∑ r, K r * X * (K r)ᴴ) ∧
      ∑ r, (K r)ᴴ * K r = 1 := by
  obtain ⟨m, K, hK⟩ := hΦ.1.exists_kraus
  refine ⟨m, K, hK, ?_⟩
  ext p q
  have hTr := hΦ.2 (Matrix.single q p 1)
  rw [hK] at hTr
  have hL : (∑ r, K r * Matrix.single q p (1 : ℂ) * (K r)ᴴ).trace =
      (∑ r, (K r)ᴴ * K r) p q := by
    rw [Matrix.trace_sum]
    calc
      ∑ r, (K r * Matrix.single q p (1 : ℂ) * (K r)ᴴ).trace
        = ∑ r, ((K r)ᴴ * K r * Matrix.single q p (1 : ℂ)).trace := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = ((∑ r, (K r)ᴴ * K r) * Matrix.single q p (1 : ℂ)).trace := by
            rw [Finset.sum_mul, Matrix.trace_sum]
      _ = (∑ r, (K r)ᴴ * K r) p q := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
            rw [Finset.sum_eq_single p]
            · rw [Finset.sum_eq_single q]
              · simp
              · intro x _ hx
                simp [hx.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro y _ hy
              have hzero : ∀ x, Matrix.single q p (1 : ℂ) x y = 0 := fun x => by
                simp [hy.symm]
              simp [hzero]
            · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (Matrix.single q p (1 : ℂ)).trace = (1 : Op dA dB) p q := by
    simp only [Matrix.trace, Matrix.diag, Matrix.single, Matrix.of_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [Finset.sum_eq_single p]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : ∀ x, (if q = x ∧ p = x then (1 : ℂ) else 0) = 0 := by
        intro x
        have : ¬ (q = x ∧ p = x) := fun ⟨h1, h2⟩ => hpq (h2.trans h1.symm)
        simp [this]
      simp [hpq, hzero]
  rw [← hL, hTr, hR]

/-! ### 4. Kraus Purity and Proportionality Lemmas -/

/-- If a sum of rank-one Kraus outputs equals a pure projector `|u⟩⟨u|`, then each
Kraus image `K r *ᵥ x` is a scalar multiple `e r • u` with `∑ r, ‖e r‖^2 = 1`. -/
lemma kraus_purity_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (K : Fin m → Matrix ι ι ℂ) {x u : ι → ℂ} (hu : IsUnitVec u)
    (hEq : ∑ r, projVec (K r *ᵥ x) = projVec u) :
    ∃ e : Fin m → ℂ, vecNormSq e = 1 ∧ ∀ r, K r *ᵥ x = e r • u := by
  let e : Fin m → ℂ := fun r => star u ⬝ᵥ (K r *ᵥ x)
  have hCol : ∀ r, K r *ᵥ x = e r • u := by
    intro r
    let w : ι → ℂ := K r *ᵥ x - e r • u
    have huw : star u ⬝ᵥ w = 0 := by
      simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, e]
      rw [star_dotProduct_self, hu]
      simp
    have hQuad : (star w ⬝ᵥ (∑ s, projVec (K s *ᵥ x)) *ᵥ w).re = 0 := by
      rw [hEq, projVec_mulVec, dotProduct_smul, smul_eq_mul]
      have hwu : star w ⬝ᵥ u = 0 := by
        have h1 : star (star u ⬝ᵥ w) = star w ⬝ᵥ u := by
          simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [← h1, huw, star_zero]
      rw [hwu, mul_zero, Complex.zero_re]
    have hTerm : ∀ s, 0 ≤ (star w ⬝ᵥ (projVec (K s *ᵥ x)) *ᵥ w).re :=
      fun s => psd_re_dotProduct_nonneg (projVec_posSemidef _) w
    have hSum : (star w ⬝ᵥ (∑ s, projVec (K s *ᵥ x)) *ᵥ w).re =
        ∑ s, (star w ⬝ᵥ (projVec (K s *ᵥ x)) *ᵥ w).re := by
      rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    rw [hSum] at hQuad
    have hZero_r : (star w ⬝ᵥ (projVec (K r *ᵥ x)) *ᵥ w).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun s _ => hTerm s).mp
        hQuad r (Finset.mem_univ r)
    have hDot_r : star w ⬝ᵥ (K r *ᵥ x) = 0 := by
      have hRe : (star w ⬝ᵥ (projVec (K r *ᵥ x)) *ᵥ w).re =
          Complex.normSq (star w ⬝ᵥ (K r *ᵥ x)) := by
        rw [projVec_mulVec, dotProduct_smul, smul_eq_mul]
        have hconj : star (K r *ᵥ x) ⬝ᵥ w = star (star w ⬝ᵥ (K r *ᵥ x)) := by
          simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hconj, mul_comm, Complex.star_def, Complex.mul_conj]
        simp
      rw [hRe] at hZero_r
      exact Complex.normSq_eq_zero.mp hZero_r
    have hNorm : vecNormSq w = 0 := by
      have hww : star w ⬝ᵥ w = 0 := by
        have hwu : star w ⬝ᵥ u = 0 := by
          have h1 : star (star u ⬝ᵥ w) = star w ⬝ᵥ u := by
            simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [← h1, huw, star_zero]
        change star w ⬝ᵥ (K r *ᵥ x - e r • u) = 0
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hDot_r, hwu, mul_zero, sub_zero]
      have hC : ((vecNormSq w : ℝ) : ℂ) = 0 := by
        rw [← star_dotProduct_self, hww]
      exact_mod_cast hC
    have hw0 : w = 0 := (vecNormSq_eq_zero_iff w).mp hNorm
    exact sub_eq_zero.mp hw0
  refine ⟨e, ?_, hCol⟩
  have hTr := congrArg Matrix.trace hEq
  rw [Matrix.trace_sum, projVec_trace, hu] at hTr
  have hLHS : ∑ r, (projVec (K r *ᵥ x)).trace = ((vecNormSq e : ℝ) : ℂ) := by
    calc
      ∑ r, (projVec (K r *ᵥ x)).trace
        = ∑ r, (projVec (e r • u)).trace := by
            refine Finset.sum_congr rfl fun r _ => by rw [hCol r]
      _ = ∑ r, ((Complex.normSq (e r) : ℝ) : ℂ) * (projVec u).trace := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [projVec_smul, Matrix.trace_smul, smul_eq_mul]
      _ = ((vecNormSq e : ℝ) : ℂ) := by
            rw [projVec_trace, hu]
            simp only [Complex.ofReal_one, mul_one, vecNormSq, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun r _ => by
              rw [Complex.normSq_eq_norm_sq]
  rw [hLHS] at hTr
  exact_mod_cast hTr

/-- If `e₁ r • u₁ + e₂ r • u₂ = e₁₂ r • u₁₂` for all `r`, with `u₁, u₂` linearly
independent and `e₁, e₂` unit vectors, then `e₂` is a unit-modulus scalar multiple of `e₁`. -/
lemma kraus_pair_sum_proportional {ι : Type*} [Fintype ι] {m : ℕ}
    {u₁ u₂ u₁₂ : ι → ℂ} {e₁ e₂ e₁₂ : Fin m → ℂ}
    (he₁ : vecNormSq e₁ = 1) (he₂ : vecNormSq e₂ = 1)
    (hLI : ∀ a b : ℂ, a • u₁ + b • u₂ = 0 → a = 0 ∧ b = 0)
    (hRel : ∀ r, e₁ r • u₁ + e₂ r • u₂ = e₁₂ r • u₁₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ r, e₂ r = c * e₁ r := by
  have he₁_ne : ∃ r₀, e₁ r₀ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : vecNormSq e₁ = 0 := (vecNormSq_eq_zero_iff e₁).mpr (funext h)
    linarith
  rcases he₁_ne with ⟨r₀, hr₀⟩
  have he₁₂_ne : e₁₂ r₀ ≠ 0 := by
    intro h0
    have hRel0 := hRel r₀
    rw [h0, zero_smul] at hRel0
    exact hr₀ (hLI (e₁ r₀) (e₂ r₀) hRel0).1
  have hu₁₂ : u₁₂ = (e₁ r₀ / e₁₂ r₀) • u₁ + (e₂ r₀ / e₁₂ r₀) • u₂ := by
    have hRel0 := hRel r₀
    have hInv := congrArg (fun v => (e₁₂ r₀)⁻¹ • v) hRel0
    simp only [smul_add, smul_smul, inv_mul_cancel₀ he₁₂_ne, one_smul] at hInv
    rw [← hInv]
    simp [div_eq_inv_mul]
  let c : ℂ := e₂ r₀ / e₁ r₀
  have hProp : ∀ r, e₂ r = c * e₁ r := by
    intro r
    have hRelr := hRel r
    rw [hu₁₂, smul_add, smul_smul, smul_smul] at hRelr
    have hZero :
        (e₁ r - e₁₂ r * (e₁ r₀ / e₁₂ r₀)) • u₁ +
        (e₂ r - e₁₂ r * (e₂ r₀ / e₁₂ r₀)) • u₂ = 0 := by
      simp only [sub_smul]
      have : (e₁ r • u₁ - (e₁₂ r * (e₁ r₀ / e₁₂ r₀)) • u₁) +
          (e₂ r • u₂ - (e₁₂ r * (e₂ r₀ / e₁₂ r₀)) • u₂) =
          (e₁ r • u₁ + e₂ r • u₂) -
          ((e₁₂ r * (e₁ r₀ / e₁₂ r₀)) • u₁ + (e₁₂ r * (e₂ r₀ / e₁₂ r₀)) • u₂) := by abel
      rw [this, hRelr, sub_self]
    obtain ⟨h1, h2⟩ := hLI _ _ hZero
    have h1' : e₁ r = e₁₂ r * (e₁ r₀ / e₁₂ r₀) := sub_eq_zero.mp h1
    have h2' : e₂ r = e₁₂ r * (e₂ r₀ / e₁₂ r₀) := sub_eq_zero.mp h2
    rw [h1', h2']
    dsimp [c]
    field_simp [hr₀, he₁₂_ne]
  have hc_norm : ‖c‖ = 1 := by
    have hsq : ‖c‖ ^ 2 = 1 := by
      have hNorm2 : vecNormSq e₂ = ‖c‖ ^ 2 * vecNormSq e₁ := by
        simp only [vecNormSq, hProp, norm_mul, mul_pow, ← Finset.mul_sum]
      rw [he₁, he₂, mul_one] at hNorm2
      exact hNorm2.symm
    nlinarith [norm_nonneg c]
  exact ⟨c, hc_norm, hProp⟩

/-! ### 5. Local Invertibility Near the Identity -/

/-- Open neighborhood of the identity superoperator on which every CPTP channel is
invertible, maps the maximally mixed state back into the interior of separable states,
and keeps every computational basis overlap strictly above `3/4`. -/
theorem exists_nhds_id_invertible {dA dB : ℕ} (hA : 1 ≤ dA) (hB : 1 ≤ dB) :
    ∃ U : Set (SuperOp dA dB),
      IsOpen U ∧ (1 : SuperOp dA dB) ∈ U ∧
      ∀ (Φ : Op dA dB →ₗ[ℂ] Op dA dB),
        IsCPTP Φ → superOpMatrix Φ ∈ U →
        let Φinv : Op dA dB →ₗ[ℂ] Op dA dB := superOpOfMatrix (superOpMatrix Φ)⁻¹
        Φ ∘ₗ Φinv = LinearMap.id ∧
        Φinv ∘ₗ Φ = LinearMap.id ∧
        (∀ H : Op dA dB, H.IsHermitian → (Φinv H).IsHermitian) ∧
        IsTracePreserving Φinv ∧
        IsInteriorSeparable (Φinv (maxMixed dA dB)) ∧
        ∀ p : Bip dA dB,
          (3 : ℝ) / 4 <
            (projVec (Pi.single (M := fun _ => ℂ) p (1 : ℂ)) *
              Φinv (projVec (Pi.single (M := fun _ => ℂ) p (1 : ℂ)))).trace.re := by
  -- 1. Invertibility neighborhood `{ M | M.det ≠ 0 }`
  have hDetOpen : IsOpen { M : SuperOp dA dB | M.det ≠ 0 } :=
    isOpen_ne.preimage continuous_id.matrix_det
  have hOneDet : (1 : SuperOp dA dB) ∈ { M : SuperOp dA dB | M.det ≠ 0 } := by
    simp
  -- 2. Continuity of matrix inversion at `1`
  have h1inv : (1 : SuperOp dA dB)⁻¹ = 1 := by
    rw [Matrix.inv_def, Matrix.det_one, Matrix.adjugate_one, Ring.inverse_one, one_smul]
  have hInvCont : ContinuousAt (Inv.inv : SuperOp dA dB → SuperOp dA dB) 1 := by
    refine continuousAt_matrix_inv (1 : SuperOp dA dB) ?_
    rw [Ring.inverse_eq_inv', Matrix.det_one]
    exact continuousAt_inv₀ one_ne_zero
  -- 3. Open set `W ⊆ Op dA dB` pulling back to `interior (sepConeSet dA dB)` on `HermOp`
  have hOpenInt : IsOpen (interior (sepConeSet dA dB)) := isOpen_interior
  rw [isOpen_induced_iff] at hOpenInt
  rcases hOpenInt with ⟨W, hWopen, hWpre⟩
  have hMaxMixedMem : maxMixed dA dB ∈ W := by
    have hInt : IsInteriorSeparable (maxMixed dA dB) := maxMixed_isInteriorSeparable hA hB
    have hCone : (⟨maxMixed dA dB, maxMixed_isHermitian dA dB⟩ : HermOp dA dB) ∈
        interior (sepConeSet dA dB) := by
      rcases hInt with ⟨hH, hTr, hMem⟩
      exact (mem_interior_sepStates_iff_mem_interior_sepCone ⟨⟨maxMixed dA dB, hH⟩, hTr⟩).mp hMem
    rw [← hWpre] at hCone
    exact hCone
  let fMax : SuperOp dA dB → Op dA dB := fun M => superOpOfMatrix M⁻¹ (maxMixed dA dB)
  have hfMaxCont : ContinuousAt fMax 1 :=
    (continuous_superOpOfMatrix_apply (maxMixed dA dB)).continuousAt.comp hInvCont
  have hfMax1 : fMax 1 = maxMixed dA dB := by
    simp [fMax, h1inv, superOpOfMatrix_one]
  have hNhdsMax : fMax ⁻¹' W ∈ 𝓝 (1 : SuperOp dA dB) :=
    hfMaxCont.preimage_mem_nhds (hWopen.mem_nhds (by simpa [hfMax1] using hMaxMixedMem))
  -- 4. Basis overlap `> 3/4` neighborhoods for each `p : Bip dA dB`
  let P : Bip dA dB → Op dA dB := fun p => projVec (Pi.single (M := fun _ => ℂ) p (1 : ℂ))
  let g : Bip dA dB → SuperOp dA dB → ℝ := fun p M =>
    (P p * superOpOfMatrix M⁻¹ (P p)).trace.re
  have hgNhds : ∀ p : Bip dA dB, { M : SuperOp dA dB | (3 : ℝ) / 4 < g p M } ∈ 𝓝 1 := by
    intro p
    have hCont_p : ContinuousAt (g p) 1 := by
      have hOuter : Continuous fun X : Op dA dB => (P p * X).trace.re := by
        have hTr : Continuous fun Y : Op dA dB => Y.trace :=
          continuous_finsetSum _ fun q _ => (continuous_apply q).comp (continuous_apply q)
        exact Complex.continuous_re.comp (hTr.comp (continuous_const.mul continuous_id))
      exact hOuter.continuousAt.comp
        ((continuous_superOpOfMatrix_apply (P p)).continuousAt.comp hInvCont)
    have hAt1 : (3 : ℝ) / 4 < g p 1 := by
      have hUnit : IsUnitVec (Pi.single (M := fun _ => ℂ) p (1 : ℂ)) := by
        simp only [IsUnitVec, vecNormSq]
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp; simp [Pi.single_eq_of_ne hqp]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hPsq : P p * P p = P p := projVec_sq_of_unit hUnit
      have hVal : g p 1 = 1 := by
        simp only [g, h1inv, superOpOfMatrix_one, LinearMap.id_apply, hPsq, P]
        rw [projVec_trace, hUnit]
        simp
      linarith
    exact hCont_p.preimage_mem_nhds (isOpen_Ioi.mem_nhds hAt1)
  have hAllNhds :
      { M : SuperOp dA dB | M.det ≠ 0 } ∩ (fMax ⁻¹' W) ∩
        (⋂ p : Bip dA dB, { M : SuperOp dA dB | (3 : ℝ) / 4 < g p M }) ∈ 𝓝 (1 : SuperOp dA dB) := by
    refine Filter.inter_mem (Filter.inter_mem (hDetOpen.mem_nhds hOneDet) hNhdsMax) ?_
    exact Filter.iInter_mem.mpr hgNhds
  rcases mem_nhds_iff.mp hAllNhds with ⟨U, hUsub, hUopen, h1U⟩
  refine ⟨U, hUopen, h1U, ?_⟩
  intro Φ hΦ hΦU
  rcases hUsub hΦU with ⟨⟨hDet, hMaxW⟩, hOverlap⟩
  have hDetUnit : IsUnit (superOpMatrix Φ).det := isUnit_iff_ne_zero.mpr hDet
  let Φinv : Op dA dB →ₗ[ℂ] Op dA dB := superOpOfMatrix (superOpMatrix Φ)⁻¹
  have hRinv : Φ ∘ₗ Φinv = LinearMap.id := by
    apply superOpMatrix_injective
    rw [superOpMatrix_comp, superOpMatrix_superOpOfMatrix,
      Matrix.mul_nonsing_inv _ hDetUnit, superOpMatrix_id]
  have hLinv : Φinv ∘ₗ Φ = LinearMap.id := by
    apply superOpMatrix_injective
    rw [superOpMatrix_comp, superOpMatrix_superOpOfMatrix,
      Matrix.nonsing_inv_mul _ hDetUnit, superOpMatrix_id]
  have hInvHerm : ∀ H : Op dA dB, H.IsHermitian → (Φinv H).IsHermitian := by
    intro H hH
    -- Check `Φ ((Φinv H)ᴴ) = H` using that `Φ` preserves Hermitian operators
    let X : Op dA dB := Φinv H
    have hΦX : Φ X = H := congrFun (congrArg DFunLike.coe hRinv) H
    -- Write `X = A + i B` with `A = (X + Xᴴ)/2`, `B = (X - Xᴴ)/(2i)` Hermitian
    let A : Op dA dB := ((2 : ℂ)⁻¹) • (X + Xᴴ)
    let B : Op dA dB := ((2 * Complex.I : ℂ)⁻¹) • (X - Xᴴ)
    have hAH : A.IsHermitian := by
      change Aᴴ = A
      simp only [A, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, star_inv₀, Complex.star_def, map_ofNat]
      rw [add_comm]
    have hBH : B.IsHermitian := by
      change Bᴴ = B
      simp only [B, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose, star_inv₀, star_mul', Complex.star_def,
        Complex.conj_I, map_ofNat]
      ext p q
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      have hmul : (2 * -Complex.I)⁻¹ = -((2 * Complex.I)⁻¹) := by
        rw [mul_neg, inv_neg]
      rw [hmul]
      ring
    have hXdecomp : X = A + Complex.I • B := by
      ext p q
      simp only [A, B, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      field_simp [Complex.I_ne_zero]
      ring
    have hXHdecomp : Xᴴ = A - Complex.I • B := by
      have h1 : (A + Complex.I • B)ᴴ = Aᴴ + (Complex.I • B)ᴴ :=
        Matrix.conjTranspose_add A (Complex.I • B)
      have h2 : (Complex.I • B)ᴴ = -(Complex.I • B) := by
        rw [Matrix.conjTranspose_smul, hBH.eq, Complex.star_def, Complex.conj_I, neg_smul]
      rw [hXdecomp, h1, hAH.eq, h2, ← sub_eq_add_neg]
    have hΦXH : Φ (Xᴴ) = (Φ X)ᴴ := by
      have hL : Φ (A - Complex.I • B) = Φ A - Complex.I • Φ B := by
        rw [map_sub Φ A (Complex.I • B), map_smul Φ Complex.I B]
      have hR1 : Φ (A + Complex.I • B) = Φ A + Complex.I • Φ B := by
        rw [map_add Φ A (Complex.I • B), map_smul Φ Complex.I B]
      have hR2 : (Φ A + Complex.I • Φ B)ᴴ = (Φ A)ᴴ + (Complex.I • Φ B)ᴴ :=
        Matrix.conjTranspose_add (Φ A) (Complex.I • Φ B)
      have hR3 : (Complex.I • Φ B)ᴴ = -(Complex.I • Φ B) := by
        rw [Matrix.conjTranspose_smul, (hΦ.1.preserves_isHermitian hBH).eq,
          Complex.star_def, Complex.conj_I, neg_smul]
      calc Φ (Xᴴ) = Φ (A - Complex.I • B) := by rw [hXHdecomp]
        _ = Φ A - Complex.I • Φ B := hL
        _ = (Φ A)ᴴ + (Complex.I • Φ B)ᴴ := by
              rw [(hΦ.1.preserves_isHermitian hAH).eq, hR3, sub_eq_add_neg]
        _ = (Φ A + Complex.I • Φ B)ᴴ := hR2.symm
        _ = (Φ (A + Complex.I • B))ᴴ := by rw [← hR1]
        _ = (Φ X)ᴴ := by rw [← hXdecomp]
    have hΦeq : Φ (Xᴴ) = Φ X := by rw [hΦXH, hΦX, hH.eq]
    have hInj := congrArg Φinv hΦeq
    have hL1 : Φinv (Φ (Xᴴ)) = Xᴴ := congrFun (congrArg DFunLike.coe hLinv) Xᴴ
    have hL2 : Φinv (Φ X) = X := congrFun (congrArg DFunLike.coe hLinv) X
    rw [hL1, hL2] at hInj
    exact hInj
  have hInvTr : IsTracePreserving Φinv := by
    intro X
    have h1 := hΦ.2 (Φinv X)
    have h2 : Φ (Φinv X) = X := congrFun (congrArg DFunLike.coe hRinv) X
    rw [h2] at h1
    exact h1.symm
  have hσInt : IsInteriorSeparable (Φinv (maxMixed dA dB)) := by
    have hσH : (Φinv (maxMixed dA dB)).IsHermitian :=
      hInvHerm _ (maxMixed_isHermitian dA dB)
    have hσTr : (Φinv (maxMixed dA dB)).trace = 1 :=
      (hInvTr _).trans (maxMixed_trace hA hB)
    refine ⟨hσH, hσTr, ?_⟩
    rw [mem_interior_sepStates_iff_mem_interior_sepCone]
    rw [← hWpre]
    exact hMaxW
  have hOv : ∀ p : Bip dA dB,
      (3 : ℝ) / 4 <
        (projVec (Pi.single (M := fun _ => ℂ) p (1 : ℂ)) *
          Φinv (projVec (Pi.single (M := fun _ => ℂ) p (1 : ℂ)))).trace.re := by
    intro p
    exact Set.mem_iInter.mp hOverlap p
  exact ⟨hRinv, hLinv, hInvHerm, hInvTr, hσInt, hOv⟩

/-! ### 6. Closedness of CP Superoperators and Local Unitary Superoperators -/

/-- The set of completely positive superoperators is closed in `SuperOp dA dB`. -/
theorem isCompletelyPositive_isClosed (dA dB : ℕ) :
    IsClosed { M : SuperOp dA dB | IsCompletelyPositive (superOpOfMatrix M) } := by
  have hEq :
      { M : SuperOp dA dB | IsCompletelyPositive (superOpOfMatrix M) } =
      ⋂ (k : ℕ) (A : { A : Matrix (Fin k × Bip dA dB) (Fin k × Bip dA dB) ℂ // A.PosSemidef }),
        ({ M : SuperOp dA dB | (idTensor (superOpOfMatrix M) k A.1).IsHermitian } ∩
          ⋂ (v : Fin k × Bip dA dB → ℂ),
            { M : SuperOp dA dB |
              0 ≤ (star v ⬝ᵥ (idTensor (superOpOfMatrix M) k A.1) *ᵥ v).re }) := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro hCP k ⟨A, hA⟩
      have hP := hCP k A hA
      exact ⟨hP.isHermitian, fun v => psd_re_dotProduct_nonneg hP v⟩
    · intro h k A hA
      rcases h k ⟨A, hA⟩ with ⟨hH, hQ⟩
      exact psd_of_re_dotProduct_nonneg hH hQ
  rw [hEq]
  refine isClosed_iInter fun k => isClosed_iInter fun ⟨A, _⟩ => ?_
  have hIdTensorCont : Continuous fun M : SuperOp dA dB => idTensor (superOpOfMatrix M) k A := by
    refine continuous_pi fun x₁ => continuous_pi fun x₂ => ?_
    change Continuous fun M : SuperOp dA dB =>
      superOpOfMatrix M (Matrix.of fun q₁ q₂ => A (x₁.1, q₁) (x₂.1, q₂)) x₁.2 x₂.2
    exact ((continuous_apply x₂.2).comp ((continuous_apply x₁.2).comp
      (continuous_superOpOfMatrix_apply _)))
  refine IsClosed.inter ?_ ?_
  · have hHermEq :
        { M : SuperOp dA dB | (idTensor (superOpOfMatrix M) k A).IsHermitian } =
        { M : SuperOp dA dB |
          (idTensor (superOpOfMatrix M) k A)ᴴ = idTensor (superOpOfMatrix M) k A } := rfl
    rw [hHermEq]
    have hAdjCont : Continuous fun M : SuperOp dA dB => (idTensor (superOpOfMatrix M) k A)ᴴ := by
      refine continuous_pi fun x₁ => continuous_pi fun x₂ => ?_
      change Continuous fun M : SuperOp dA dB => star (idTensor (superOpOfMatrix M) k A x₂ x₁)
      exact continuous_star.comp ((continuous_apply x₁).comp ((continuous_apply x₂).comp hIdTensorCont))
    exact isClosed_eq hAdjCont hIdTensorCont
  · refine isClosed_iInter fun v => ?_
    have hQuadCont : Continuous fun M : SuperOp dA dB =>
        (star v ⬝ᵥ (idTensor (superOpOfMatrix M) k A) *ᵥ v).re := by
      refine Complex.continuous_re.comp ?_
      refine continuous_finsetSum _ fun x₁ _ => continuous_const.mul ?_
      refine continuous_finsetSum _ fun x₂ _ => ?_
      exact (((continuous_apply x₂).comp ((continuous_apply x₁).comp hIdTensorCont)).mul
        continuous_const)
    exact isClosed_Ici.preimage hQuadCont

/-- The set of unitary matrices of size `n` is compact in `Matrix (Fin n) (Fin n) ℂ`. -/
lemma isCompact_unitaryGroup_val (n : ℕ) :
    IsCompact { U : Matrix (Fin n) (Fin n) ℂ | U ∈ Matrix.unitaryGroup (Fin n) ℂ } := by
  let box : Set (Matrix (Fin n) (Fin n) ℂ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
  have hBox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hClosed : IsClosed { U : Matrix (Fin n) (Fin n) ℂ | U ∈ Matrix.unitaryGroup (Fin n) ℂ } := by
    have hEq : { U : Matrix (Fin n) (Fin n) ℂ | U ∈ Matrix.unitaryGroup (Fin n) ℂ } =
        { U : Matrix (Fin n) (Fin n) ℂ | Uᴴ * U = 1 } := by
      ext U
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff' (A := U)
    rw [hEq]
    have hAdj : Continuous fun U : Matrix (Fin n) (Fin n) ℂ => Uᴴ := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    exact isClosed_eq (hAdj.mul continuous_id) continuous_const
  refine hBox.of_isClosed_subset hClosed ?_
  intro U hU
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  intro i _ j _
  rw [Metric.mem_closedBall, dist_zero_right]
  have hDiag : (Uᴴ * U) j j = 1 := by simp [hUU]
  have hSum : ∑ k : Fin n, ‖U k j‖ ^ 2 = 1 := by
    have hRe := congrArg Complex.re hDiag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.one_re, Complex.re_sum] at hRe
    have hTerm : ∀ k : Fin n, (star (U k j) * U k j).re = ‖U k j‖ ^ 2 := by
      intro k
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← hRe]
    exact Finset.sum_congr rfl fun k _ => (hTerm k).symm
  have hLe : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← hSum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U k j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i j)]

/-- The set of superoperator matrices corresponding to local unitary channels is closed. -/
theorem localUnitarySuperOpSet_isClosed (dA dB : ℕ) :
    IsClosed { M : SuperOp dA dB | IsLocalUnitaryChannel (superOpOfMatrix M) } := by
  let S_A := { U : Matrix (Fin dA) (Fin dA) ℂ | U ∈ Matrix.unitaryGroup (Fin dA) ℂ }
  let S_B := { U : Matrix (Fin dB) (Fin dB) ℂ | U ∈ Matrix.unitaryGroup (Fin dB) ℂ }
  let f : Matrix (Fin dA) (Fin dA) ℂ × Matrix (Fin dB) (Fin dB) ℂ → SuperOp dA dB :=
    fun ⟨UA, UB⟩ =>
      Matrix.of fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ =>
        ((matKron UA UB : Op dA dB) * Matrix.single q₁ q₂ (1 : ℂ) * (matKron UA UB)ᴴ) p₁ p₂
  have hfCont : Continuous f := by
    refine continuous_pi fun p => continuous_pi fun q => ?_
    have hKron : Continuous fun x : Matrix (Fin dA) (Fin dA) ℂ × Matrix (Fin dB) (Fin dB) ℂ =>
        matKron x.1 x.2 := by
      refine continuous_pi fun r₁ => continuous_pi fun r₂ => ?_
      exact (((continuous_apply r₂.1).comp ((continuous_apply r₁.1).comp continuous_fst)).mul
        ((continuous_apply r₂.2).comp ((continuous_apply r₁.2).comp continuous_snd)))
    have hKronAdj : Continuous fun x : Matrix (Fin dA) (Fin dA) ℂ × Matrix (Fin dB) (Fin dB) ℂ =>
        (matKron x.1 x.2)ᴴ := by
      refine continuous_pi fun r₁ => continuous_pi fun r₂ => ?_
      exact continuous_star.comp ((continuous_apply r₁).comp ((continuous_apply r₂).comp hKron))
    have hProd : Continuous fun x : Matrix (Fin dA) (Fin dA) ℂ × Matrix (Fin dB) (Fin dB) ℂ =>
        (matKron x.1 x.2 : Op dA dB) * Matrix.single q.1 q.2 (1 : ℂ) * (matKron x.1 x.2)ᴴ :=
      (hKron.mul continuous_const).mul hKronAdj
    exact ((continuous_apply p.2).comp ((continuous_apply p.1).comp hProd))
  have hImEq :
      f '' (S_A ×ˢ S_B) =
      { M : SuperOp dA dB | IsLocalUnitaryChannel (superOpOfMatrix M) } := by
    ext M
    constructor
    · rintro ⟨⟨UA, UB⟩, ⟨hUA, hUB⟩, rfl⟩
      refine ⟨⟨UA, hUA⟩, ⟨UB, hUB⟩, ?_⟩
      apply superOpMatrix_injective
      rw [superOpMatrix_superOpOfMatrix]
      ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
      rfl
    · rintro ⟨UA, UB, hEq⟩
      refine ⟨(UA.1, UB.1), ⟨UA.2, UB.2⟩, ?_⟩
      have hM : M = superOpMatrix (superOpOfMatrix M) := (superOpMatrix_superOpOfMatrix M).symm
      rw [hM, hEq]
      ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
      rfl
  rw [← hImEq]
  exact ((isCompact_unitaryGroup_val dA).prod (isCompact_unitaryGroup_val dB)).image hfCont |>.isClosed

end DrumondTerraCunha
