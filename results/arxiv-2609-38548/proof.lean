import OMAStatements.S_arxiv_2609_38548

open scoped TensorProduct

namespace OMA.HitchinKernel

open OMA.S_arxiv_2609_38548

variable {ι : Type*} {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

theorem exists_innerInverse {W : Type*} [AddCommGroup W] [Module ℂ W]
    (a : W →ₗ[ℂ] W) : ∃ b : W →ₗ[ℂ] W, ∀ v, a (b (a v)) = a v := by
  obtain ⟨s, hs⟩ := a.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr a.surjective_rangeRestrict)
  obtain ⟨r, hr⟩ := a.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr a.range.subtype_injective)
  refine ⟨s.comp r, fun v => ?_⟩
  have hr' : r (a v) = a.rangeRestrict v :=
    LinearMap.congr_fun hr (a.rangeRestrict v)
  have hs' : a (s (a.rangeRestrict v)) = a v :=
    congrArg Subtype.val (LinearMap.congr_fun hs (a.rangeRestrict v))
  simpa only [LinearMap.comp_apply, hr'] using hs'

theorem coordinate_tprod [DecidableEq ι] (A : ∀ i, V i →ₗ[ℂ] V i)
    (i : ι) (v : ∀ j, V j) :
    coordinate A i (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Function.update v i (A i (v i))) := by
  rw [coordinate, PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem coordinate_projection (A B : ∀ i, V i →ₗ[ℂ] V i) (i : ι) :
    coordinate (fun j => LinearMap.id - (B j).comp (A j)) i =
      LinearMap.id - (coordinate B i).comp (coordinate A i) := by
  classical
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  change coordinate (fun j => LinearMap.id - (B j).comp (A j)) i
      (PiTensorProduct.tprod ℂ v) =
    PiTensorProduct.tprod ℂ v - coordinate B i (coordinate A i (PiTensorProduct.tprod ℂ v))
  simp only [coordinate_tprod, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, Function.update_self]
  rw [MultilinearMap.map_update_sub]
  have hself : Function.update v i (v i) = v := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  have hoverwrite :
      Function.update (Function.update v i (A i (v i))) i (B i (A i (v i))) =
        Function.update v i (B i (A i (v i))) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  rw [hself, hoverwrite]

theorem map_fixed_of_coordinate_fixed [Fintype ι] (P : ∀ i, V i →ₗ[ℂ] V i)
    (z : ⨂[ℂ] j, V j) (hz : ∀ i, coordinate P i z = z) :
    PiTensorProduct.map P z = z := by
  classical
  let f (s : Finset ι) (i : ι) : V i →ₗ[ℂ] V i :=
    if i ∈ s then P i else LinearMap.id
  have hf (s : Finset ι) : PiTensorProduct.map (f s) z = z := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [f, Finset.notMem_empty, if_false, PiTensorProduct.map_id,
        LinearMap.id_apply]
    | @insert i s hi ih =>
      have heq : f (insert i s) = fun j =>
          (f s j).comp (Function.update (fun k => LinearMap.id) i (P i) j) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [f, hi]
        · simp [f, h]
      rw [heq, PiTensorProduct.map_comp, LinearMap.comp_apply, ← coordinate, hz i, ih]
  simpa only [f, Finset.mem_univ, if_true] using hf Finset.univ

theorem coordinate_comp_inclusion (A : ∀ i, V i →ₗ[ℂ] V i) (i : ι) :
    (coordinate A i).comp (PiTensorProduct.mapIncl (fun j => (A j).ker)) = 0 := by
  classical
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  change coordinate A i
      (PiTensorProduct.map (fun j => (A j).ker.subtype) (PiTensorProduct.tprod ℂ v)) = 0
  rw [PiTensorProduct.map_tprod, coordinate_tprod]
  have hv : A i ((A i).ker.subtype (v i)) = 0 := (v i).property
  rw [hv, MultilinearMap.map_update_zero]

end OMA.HitchinKernel

open OMA.S_arxiv_2609_38548 OMA.HitchinKernel

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38548.main := by
  intro ι _ V _ _ A
  classical
  apply le_antisymm
  · intro z hz
    have hz' (i : ι) : coordinate A i z = 0 :=
      congrFun (LinearMap.mem_ker.mp hz) i
    choose B hB using fun i => exists_innerInverse (A i)
    let P (i : ι) : V i →ₗ[ℂ] V i := LinearMap.id - (B i).comp (A i)
    have hP (i : ι) (v : V i) : P i v ∈ (A i).ker := by
      exact LinearMap.mem_ker.mpr (by simp [P, map_sub, hB])
    let Q (i : ι) : V i →ₗ[ℂ] (A i).ker := (P i).codRestrict (A i).ker (hP i)
    have hfixed (i : ι) : coordinate P i z = z := by
      rw [show coordinate P i = LinearMap.id - (coordinate B i).comp (coordinate A i) from
        coordinate_projection A B i]
      simp [hz' i]
    refine LinearMap.mem_range.mpr ⟨PiTensorProduct.map Q z, ?_⟩
    change (PiTensorProduct.map (fun i => (A i).ker.subtype) ∘ₗ PiTensorProduct.map Q) z = z
    rw [← PiTensorProduct.map_comp]
    exact map_fixed_of_coordinate_fixed P z hfixed
  · intro z hz
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hz
    apply LinearMap.mem_ker.mpr
    funext i
    exact LinearMap.congr_fun (coordinate_comp_inclusion A i) w
