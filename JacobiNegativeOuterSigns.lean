module

public import JacobiNegativeInterlacing

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace JacobiNegativeGap

open Polynomial JacobiProjective

/-- At zero and the old simple roots, the outer operator agrees with the
cofactor sum whose weights are `leadingCoeff p * (1-r)`. -/
theorem outer_step_at_node {p : ℝ[X]} (hs : p.Splits) (hn : p.roots.Nodup)
    (hzero : (0 : ℝ) ∉ p.roots) (b : ℝ) {r : ℝ}
    (hr : r ∈ insert 0 p.roots.toFinset) :
    (ordinaryStep 1 b p).eval r =
      (cofactorSum (insert 0 p.roots.toFinset) (fun x => p.leadingCoeff * (1-x))).eval r := by
  classical
  let R := p.roots.toFinset
  let S := insert (0 : ℝ) R
  let c := p.leadingCoeff
  change r ∈ S at hr
  change (ordinaryStep 1 b p).eval r = (cofactorSum S (fun x => c*(1-x))).eval r
  have hR0 : (0 : ℝ) ∉ R := fun h => hzero (Multiset.mem_toFinset.mp h)
  have hp : p = C c * nodeProduct R := by
    rw [nodeProduct, Finset.prod, show R.val = p.roots from
      (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hn)]
    exact hs.eq_prod_roots
  rw [cofactorSum_at_node S _ hr]
  by_cases h : r = 0
  · subst r
    have hS0 : S.erase 0 = R := by simp [S, hR0]
    rw [hS0]
    have hvalue : p.eval 0 = c * ∏ x ∈ R, (0-x) := by
      rw [hp, eval_mul, eval_C, nodeProduct_eval]
    simpa [ordinaryStep] using hvalue
  · have hrR : r ∈ R := (Finset.mem_insert.mp hr).resolve_left h
    have hSr : S.erase r = insert 0 (R.erase r) := by
      ext x
      simp only [S, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxr, hx | hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨hxr,hx⟩
      · rintro (rfl | ⟨hxr,hx⟩)
        · exact ⟨fun h0 => h h0.symm, Or.inl rfl⟩
        · exact ⟨hxr, Or.inr hx⟩
    let P := C c*nodeProduct (R.erase r)
    have hfac : p = (X-C r)*P := by
      rw [hp]
      unfold nodeProduct
      rw [← Finset.mul_prod_erase _ _ hrR]
      dsimp [P, nodeProduct]
      ring
    have hroot : p.eval r = 0 := by simp [hfac]
    have hder : p.derivative.eval r = c * ∏ x ∈ R.erase r, (r-x) := by
      rw [hfac, derivative_mul]
      simp [P, nodeProduct_eval]
    have hRr0 : (0 : ℝ) ∉ R.erase r := fun hz => hR0 (Finset.mem_erase.mp hz).2
    rw [hSr, Finset.prod_insert hRr0]
    simp only [ordinaryStep, eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C,
      hroot, hder, mul_zero, add_zero, sub_zero]
    ring

/-- The outer-step signs alternate between adjacent nodes below one. -/
theorem outer_step_adjacent_signs {p : ℝ[X]} (hs : p.Splits) (hn : p.roots.Nodup)
    (hzero : (0 : ℝ) ∉ p.roots) (hc : 0 < p.leadingCoeff)
    (hbound : ∀ x ∈ p.roots, x < 1) (b : ℝ) {r t : ℝ}
    (hr : r ∈ insert 0 p.roots.toFinset) (ht : t ∈ insert 0 p.roots.toFinset) (hrt : r < t)
    (hgap : ∀ x ∈ insert 0 p.roots.toFinset, x ≤ r ∨ t ≤ x) :
    (ordinaryStep 1 b p).eval r * (ordinaryStep 1 b p).eval t < 0 := by
  rw [outer_step_at_node hs hn hzero b hr, outer_step_at_node hs hn hzero b ht]
  refine adjacent_cofactor_signs _ _ hr ht hrt ?_ hgap
  intro x hx
  have hx' : x < 1 := by
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]
      norm_num
    · exact hbound x (Multiset.mem_toFinset.mp h)
  exact mul_pos hc (sub_pos.mpr hx')

end JacobiNegativeGap
