import OMAStatements.S_mo_72124

open OMA.S_mo_72124

namespace OMA.Mo72124

def firstWalk : List Lattice :=
  [(1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (2, 3), (1, 3),
   (0, 3), (0, 2), (1, 2), (2, 2), (2, 1), (1, 1), (0, 1), (0, 0)]

def secondWalk : List Lattice :=
  [(1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (2, 3), (1, 3),
   (1, 2), (2, 2), (2, 1), (1, 1), (0, 1), (0, 2), (0, 3), (0, 4)]

theorem projectedHomotopy (n : ℕ) (f g : C(unitInterval, Plane))
    (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) :
    ((project n).comp f).HomotopicRel ((project n).comp g) {0, 1} := by
  refine ⟨{ toFun := fun p => project n ((1 - (p.1 : ℝ)) • f p.2 + (p.1 : ℝ) • g p.2)
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    simp
  · intro x
    simp
  · intro t x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · simp [← h₀, ← add_smul]
    · simp [← h₁, ← add_smul]

theorem firstHomotopy :
    (realize 4 firstWalk).HomotopicRel (ContinuousMap.const _ 0) {0, 1} := by
  have he : endpoint 0 firstWalk = 0 := rfl
  have hc : (project 4).comp (ContinuousMap.const unitInterval (0 : Plane)) =
      ContinuousMap.const unitInterval 0 := by
    ext x <;> simp [project]
  rw [← hc]
  apply projectedHomotopy
  · change trace 0 firstWalk 0 = (0 : Plane)
    simp only [Path.source]
    norm_num [point]
  · change trace 0 firstWalk 1 = (0 : Plane)
    simp only [Path.target, he]
    norm_num [point]

theorem secondHomotopy :
    (realize 4 secondWalk).HomotopicRel (meridian 4) {0, 1} := by
  have he : endpoint 0 secondWalk = (0, 4) := rfl
  apply projectedHomotopy
  · change trace 0 secondWalk 0 = (Path.segment (0 : Plane) (0, (4 : ℝ))) 0
    simp only [Path.source]
    norm_num [point]
  · change trace 0 secondWalk 1 = (Path.segment (0 : Plane) (0, (4 : ℝ))) 1
    simp only [Path.target, he]
    norm_num [point]

theorem meridianNontrivial :
    ¬ (meridian 4).HomotopicRel (ContinuousMap.const _ 0) {0, 1} := by
  rintro ⟨H⟩
  let q : C(ℝ, AddCircle (4 : ℝ)) := ⟨(↑), AddCircle.continuous_mk' _⟩
  let snd : C(Plane, ℝ) := ⟨Prod.snd, continuous_snd⟩
  let f : C(unitInterval, ℝ) :=
    snd.comp (Path.segment (0 : Plane) (0, (4 : ℝ))).toContinuousMap
  let g : C(unitInterval, ℝ) := ContinuousMap.const _ 0
  let π : C(Torus 4, AddCircle (4 : ℝ)) := ⟨Prod.snd, continuous_snd⟩
  have hc : IsCoveringMap q := AddCircle.isCoveringMap_coe (4 : ℝ)
  have he : ∃ t ∈ ({0, 1} : Set unitInterval), f t = g t := by
    refine ⟨0, by simp, ?_⟩
    change ((Path.segment (0 : Plane) (0, (4 : ℝ))) 0).2 = 0
    simp only [Path.source, Prod.snd_zero]
  have hproj : (q.comp f).HomotopicRel (q.comp g) {0, 1} := by
    have e₀ : π.comp (meridian 4) = q.comp f := by
      ext t
      rfl
    have e₁ : π.comp (ContinuousMap.const _ 0) = q.comp g := by
      ext t
      change (0 : AddCircle (4 : ℝ)) = ((0 : ℝ) : AddCircle (4 : ℝ))
      simp
    rw [← e₀, ← e₁]
    exact ⟨H.compContinuousMap π⟩
  obtain ⟨G⟩ := (hc.homotopicRel_iff_comp he).mpr hproj
  have hEnd : f 1 = g 1 :=
    (G.eq_fst 0 (x := 1) (by simp)).symm.trans (G.eq_snd 0 (by simp))
  change ((Path.segment (0 : Plane) (0, (4 : ℝ))) 1).2 = 0 at hEnd
  rw [Path.target] at hEnd
  norm_num at hEnd

end OMA.Mo72124

open OMA.Mo72124

theorem OMA.solution : type_of% @OMA.S_mo_72124.main := by
  exact ⟨4, by decide, firstWalk, secondWalk, by decide, by decide,
    firstHomotopy, secondHomotopy, meridianNontrivial⟩
