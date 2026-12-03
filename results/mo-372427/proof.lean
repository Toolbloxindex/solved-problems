import OMAStatements.S_mo_372427

-- Adapted from the counterexample and Lean certificate by @intellicoins1 in the problem brief.

namespace OMADisproof
open OMA.S_mo_372427

def pts : Fin 8 → Fin 4 → ℚ := ![![2,2,2,2], ![4,3,3,4], ![6,4,4,6], ![-4,-1,-1,-4], ![8,5,5,8], ![-6,-2,-2,-6], ![10,6,6,10], ![-8,-3,-3,-8]]
def cs : Fin 8 → ℚ := ![-6048, 3112725, -90316800, 6075, 503070750, -705600, -654368000, 4280738]
def G (S : Fin 4 → Finset (Fin 4)) : ℚ := ∑ j, cs j * ∏ i, (∑ k ∈ S i, pts j k)⁻¹

theorem treesKill : ∀ a b c d : Option (Fin 4), OMA.S_mo_372427.RootedTree ![a,b,c,d] →
    G (pathLabels ![a,b,c,d]) = 0 := by
  unfold OMA.S_mo_372427.RootedTree
  decide +kernel

theorem ptsNZ : ∀ j : Fin 8, ∀ I : Finset (Fin 4), I.Nonempty → ∑ i ∈ I, pts j i ≠ 0 := by
  decide +kernel

noncomputable def P (j : Fin 8) : Complement 4 :=
  ⟨fun k => ((pts j k : ℚ) : ℂ), by
    intro I hI
    have h : ∑ i ∈ I, ((pts j i : ℚ) : ℂ) = ((∑ i ∈ I, pts j i : ℚ) : ℂ) := by push_cast; rfl
    rw [h]
    exact_mod_cast ptsNZ j I hI⟩

theorem bridge (S : Fin 4 → Finset (Fin 4)) (x : Complement 4) :
    wedgeCoefficient S x = (Matrix.of fun i j => if j ∈ S i then (1:ℂ) else 0).det *
      ∏ i, (∑ k ∈ S i, x.val k)⁻¹ := by
  unfold wedgeCoefficient
  rw [mul_comm, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  split_ifs <;> simp

theorem sumL (S : Fin 4 → Finset (Fin 4)) :
    ∑ j, (cs j : ℂ) * wedgeCoefficient S (P j) =
      (Matrix.of fun i j => if j ∈ S i then (1:ℂ) else 0).det * ((G S : ℚ) : ℂ) := by
  simp only [bridge, G]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [P]
  ring

def W : Fin 4 → Finset (Fin 4) := ![{0}, {0,1}, {0,2}, {1,3}]

theorem GW : G W ≠ 0 := by decide +kernel

theorem detW : (Matrix.of fun i j => if j ∈ W i then (1:ℂ) else 0).det = 1 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, W, Fin.succAbove]

noncomputable def Lmap : (Complement 4 → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ j, (cs j : ℂ) * f (P j)
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

theorem Lmap_apply (f : Complement 4 → ℂ) : Lmap f = ∑ j, (cs j : ℂ) * f (P j) := rfl

theorem LW : Lmap (wedgeCoefficient W) = ((G W : ℚ) : ℂ) := by
  rw [Lmap_apply, sumL, detW, one_mul]

theorem treeKill' (p : Fin 4 → Option (Fin 4)) (hp : OMA.S_mo_372427.RootedTree p) :
    Lmap (wedgeCoefficient (pathLabels p)) = 0 := by
  have hp' : p = ![p 0, p 1, p 2, p 3] := by
    funext i; fin_cases i <;> rfl
  rw [hp'] at hp ⊢
  rw [Lmap_apply, sumL, treesKill _ _ _ _ hp]
  simp

end OMADisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372427.main) := by
  intro h
  have hW : OMA.S_mo_372427.wedgeCoefficient OMADisproof.W ∈ Submodule.span ℂ
      {f : OMA.S_mo_372427.Complement 4 → ℂ | ∃ supports : Fin 4 → Finset (Fin 4),
        (∀ i, (supports i).Nonempty) ∧ f = OMA.S_mo_372427.wedgeCoefficient supports} :=
    Submodule.subset_span ⟨OMADisproof.W, by decide, rfl⟩
  rw [h 4] at hW
  have hle : Submodule.span ℂ
      {f : OMA.S_mo_372427.Complement 4 → ℂ | ∃ parent : Fin 4 → Option (Fin 4),
        OMA.S_mo_372427.RootedTree parent ∧
          f = OMA.S_mo_372427.wedgeCoefficient (OMA.S_mo_372427.pathLabels parent)} ≤
      LinearMap.ker OMADisproof.Lmap := by
    rw [Submodule.span_le]
    rintro f ⟨p, hp, rfl⟩
    exact OMADisproof.treeKill' p hp
  have h0 := hle hW
  rw [LinearMap.mem_ker] at h0
  rw [OMADisproof.LW] at h0
  exact OMADisproof.GW (by exact_mod_cast h0)
