module

public import JacobiNegativeInterlacing

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace JacobiNegativeGap

open Polynomial JacobiProjective JacobiDiagonalControls

/-- At a discriminant zero on the negative flank, rank two has exactly one
double negative factor and a different simple negative factor. -/
theorem literal_rank_two_endpoint_factorization (e : ℝ) (he : 0 < e) (he' : e ≤ 21/100)
    (hd : disc (-1-e) = 0) :
    ∃ r s c : ℝ, r < 0 ∧ s < 0 ∧ r ≠ s ∧ 0 < c ∧
      inverse 3 (projective (-1-e) 1) = C c*(X-C r)^2*(X-C s) := by
  let a := 2*(3+e)*(2+e)
  let b := 24-3*e^2
  let c := 4-10*e
  let d := e^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hsq : e^2 ≤ (21/100 : ℝ)^2 := pow_le_pow_left₀ he.le he' 2
  have ha' : a < 15 := by dsimp [a]; nlinarith
  have hb : 23 < b := by dsimp [b]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hc' : c ≤ 4 := by dsimp [c]; linarith
  have hsep : 3*a*c < b^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hc' ha.le
    have h₂ := mul_lt_mul_of_pos_right ha' (by norm_num : (0 : ℝ) < 4)
    have h₃ := pow_lt_pow_left₀ hb (by norm_num : (0 : ℝ) ≤ 23) (by decide : (2 : ℕ) ≠ 0)
    linarith
  have hdisc : cubicDisc a b c d = 0 := by
    have h : cubicDisc a b c d = disc (-1-e) := by dsimp [a,b,c,d,disc]; ring
    exact h.trans hd
  obtain ⟨r,s,t,h⟩ := (JacobiRankTwo.cubic_factors_iff ha.ne' b c d).2 hdisc.ge
  have hr (x : ℝ) (hx : a*x^3+b*x^2+c*x+d = 0) : x < 0 := by
    by_contra! hx'
    have hd' : 0 < d := pow_pos he 2
    have hb' : 0 ≤ b := by linarith
    have hh : 0 < a*x^3+b*x^2+c*x+d := by positivity
    linarith
  have hnr : r < 0 := hr r (by simpa using h r)
  have hns : s < 0 := hr s (by simpa using h s)
  have hnt : t < 0 := hr t (by simpa using h t)
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  have hbcoeff : b = -a*(r+s+t) := by linear_combination (h1+hm)/2-h0
  have hccoeff : c = a*(r*s+r*t+s*t) := by linear_combination (h1-hm)/2
  have hdcoeff : d = -a*r*s*t := by linear_combination h0
  have hrepeated : r = s ∨ r = t ∨ s = t := by
    have hprod : a^4*(r-s)^2*(r-t)^2*(s-t)^2 = 0 := calc
      _ = cubicDisc a (-a*(r+s+t)) (a*(r*s+r*t+s*t)) (-a*r*s*t) := by unfold cubicDisc; ring
      _ = _ := by rw [← hbcoeff, ← hccoeff, ← hdcoeff, hdisc]
    simpa [mul_eq_zero, ha.ne', sub_eq_zero, or_assoc] using hprod
  have hnottriple (hrs : r = s) (hrt : r = t) : False := by
    have hbad : b^2 = 3*a*c := by rw [hbcoeff, hccoeff, ← hrs, ← hrt]; ring
    linarith
  have hf2 (x : ℝ) : f2 (-1-e) x = a*x^3+b*x^2+c*x+d := by dsimp [f2,a,b,c,d]; ring
  have hform : ∃ α β : ℝ, α < 0 ∧ β < 0 ∧ α ≠ β ∧
      ∀ x : ℝ, f2 (-1-e) x = a*(x-α)^2*(x-β) := by
    rcases hrepeated with hrs | hrt | hst
    · refine ⟨r,t,hnr,hnt,hnottriple hrs,fun x => ?_⟩
      rw [hf2, h, ← hrs]
      ring
    · refine ⟨r,s,hnr,hns,fun hrs => hnottriple hrs hrt,fun x => ?_⟩
      rw [hf2, h, ← hrt]
      ring
    · refine ⟨s,r,hns,hnr,fun hsr => hnottriple hsr.symm (hsr.symm.trans hst),fun x => ?_⟩
      rw [hf2, h, ← hst]
      ring
  obtain ⟨α,β,hα,hβ,hab,hpoly⟩ := hform
  refine ⟨α,β,a,hα,hβ,hab,ha,?_⟩
  apply mul_left_cancel₀ (X_ne_zero : (X : ℝ[X]) ≠ 0)
  rw [show X * inverse 3 (projective (-1-e) 1) = sourceNumerator (-1-e) 1 from rfl,
    sourceNumerator_two]
  apply Polynomial.funext
  intro x
  rw [JacobiRankTwoSource.secondNumerator_eval, hpoly]
  simp

/-- The inner step at the literal rank-two endpoint leaves exactly three
simple negative roots and one simple root in `(0,1)`. -/
theorem literal_rank_two_endpoint_inner (e : ℝ) (he : 0 < e) (he' : e ≤ 21/100)
    (hd : disc (-1-e) = 0) :
    let q := ordinaryStep (-e) (7+e) (inverse 3 (projective (-1-e) 1))
    q.Splits ∧ q.roots.Nodup ∧ ∃ x y z w : ℝ,
      x < 0 ∧ y < 0 ∧ z < 0 ∧ w ∈ Set.Ioo (0 : ℝ) 1 ∧
      q.roots = ({x} : Multiset ℝ)+({y,z,w} : Finset ℝ).val := by
  obtain ⟨r,s,c,hr,hs,hrs,hc,hp⟩ := literal_rank_two_endpoint_factorization e he he' hd
  dsimp only
  rw [hp]
  obtain ⟨x,hx,y,hy,z,hz,hroots,hsplit,hsimple⟩ :=
    double_cubic_inner_roots e 7 c r s he (by norm_num) hc hr hs hrs
  exact ⟨hsplit,hsimple,r,x,y,z,hr,hx.trans (min_lt_iff.mpr (Or.inl hr)),
    hy.2.trans (max_lt hr hs),hz,hroots⟩

end JacobiNegativeGap
