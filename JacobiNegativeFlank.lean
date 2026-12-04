module

public import JacobiNegativeOdd
public import JacobiNegativeEndpoint

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace JacobiNegativeGap

open Polynomial JacobiProjective JacobiDiagonalControls

theorem literal_reduced_rank_two_splits (u : ℝ) (hd : 0 ≤ disc u) :
    (inverse 3 (projective u 1)).Splits := by
  have h : (sourceNumerator u 1).Splits := by
    rw [sourceNumerator_two, JacobiRankTwoSource.splits_iff_factors, JacobiRankTwo.factors_iff_disc]
    exact hd
  change (X * inverse 3 (projective u 1)).Splits at h
  exact splits_X_mul.mp h

/-- The strictly positive rank-two discriminant gives the simple negative input. -/
theorem literal_rank_two_simple (e : ℝ) (he : 0 < e) (he' : e ≤ 21/100) (hd : 0 < disc (-1-e)) :
    let p := inverse 3 (projective (-1-e) 1)
    p.Splits ∧ p.roots.Nodup ∧ ∀ r ∈ p.roots, r < 0 := by
  let u := -1-e
  let P : Cubic ℝ := ⟨2*(2-u)*(1-u), 21-6*u-3*u^2, 14+10*u, (1+u)^2⟩
  let p := inverse 3 (projective u 1)
  have hp : p = P.toPoly := by
    apply mul_left_cancel₀ (X_ne_zero : (X : ℝ[X]) ≠ 0)
    rw [show X*p = sourceNumerator u 1 from rfl, sourceNumerator_two]
    rfl
  have hsplit : p.Splits := literal_reduced_rank_two_splits u hd.le
  have hsplitP : (P.toPoly.map (RingHom.id ℝ)).Splits := by
    simpa only [Polynomial.map_id, ← hp] using hsplit
  have ha : 0 < P.a := by dsimp [P,u]; linarith [show 0 < 2*(3+e)*(2+e) by positivity]
  have hdisc : P.discr ≠ 0 := by change disc u ≠ 0; exact hd.ne'
  have hn := (Cubic.discr_ne_zero_iff_roots_nodup ha.ne' hsplitP).mp hdisc
  rw [Cubic.roots, Cubic.map_toPoly, Polynomial.map_id, ← hp] at hn
  have hsquare : e^2 ≤ (21/100 : ℝ)^2 := pow_le_pow_left₀ he.le he' 2
  have hb : 0 < P.b := by dsimp [P,u]; nlinarith
  have hc : 0 < P.c := by dsimp [P,u]; linarith
  have hconst : 0 < P.d := by dsimp [P,u]; nlinarith [sq_pos_of_ne_zero he.ne']
  refine ⟨hsplit, hn, fun r hr => ?_⟩
  have hzero := (mem_roots (leadingCoeff_ne_zero.mp (negative_source_degree_and_lead e he 1).2.ne')).mp hr
  by_contra! hr'
  have hpos : 0 < p.eval r := by
    rw [hp]
    simp only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    positivity
  exact hpos.ne' hzero

private theorem literal_rank_three_positive_state (e : ℝ) (he : 0 < e) (he' : e ≤ 21/100)
    (hd : 0 ≤ disc (-1-e)) :
    let p := inverse 5 (projective (-1-e) 2)
    p.Splits ∧ p.roots.Nodup ∧ (∀ r ∈ p.roots, r < 1 ∧ r ≠ 0) ∧ p.roots.countP (0 < ·) = 1 := by
  rcases lt_or_eq_of_le hd with hp | h0
  · obtain ⟨hS,hN,hB⟩ := literal_rank_two_simple e he he' hp
    exact literal_simple_all_negative_successor e he 1 hS hN hB
  · obtain ⟨hS,hN,x,y,z,w,hx,hy,hz,hw,hroots⟩ := literal_rank_two_endpoint_inner e he he' h0.symm
    let q := ordinaryStep (-e) (7+e) (inverse 3 (projective (-1-e) 1))
    change q.roots = _ at hroots
    have hB : ∀ r ∈ q.roots, r < 1 ∧ r ≠ 0 := by
      intro r hr
      rw [hroots, Multiset.mem_add, Finset.mem_val] at hr
      simp only [Multiset.mem_singleton, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨hx.trans (by norm_num), hx.ne⟩
      · exact ⟨hy.trans (by norm_num), hy.ne⟩
      · exact ⟨hz.trans (by norm_num), hz.ne⟩
      · exact ⟨hw.2, hw.1.ne'⟩
    have hC : q.roots.countP (0 < ·) = 1 := by
      rw [Multiset.countP_eq_card_filter, hroots, Multiset.filter_add, ← Finset.filter_val]
      simp [Multiset.filter_singleton, Finset.filter_insert, not_lt_of_ge hx.le,
        not_lt_of_ge hy.le, not_lt_of_ge hz.le, hw.1]
    have hM : (3*((1+1 : ℕ) : ℝ)+1) = 7 := by norm_num
    have h := literal_outer_finishes e he 1 1
    dsimp only at h
    rw [hM] at h
    exact h hS hN hB hC

/-- Starting at rank three, all negative-flank source roots are simple.
Their positive count is one in odd rank and zero in even rank. -/
theorem literal_negative_flank_parity (e : ℝ) (he : 0 < e) (he' : e ≤ 21/100)
    (hd : 0 ≤ disc (-1-e)) (m : ℕ) (hm : 2 ≤ m) :
    let p := inverse (2*m+1) (projective (-1-e) m)
    p.Splits ∧ p.roots.Nodup ∧ (∀ r ∈ p.roots, r < 1 ∧ r ≠ 0) ∧
      p.roots.countP (0 < ·) = if Odd (m+1) then 1 else 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    simpa only [ite_eq_left (by decide : Odd (2+1 : ℕ))] using literal_rank_three_positive_state e he he' hd
  | succ m hm ih =>
    dsimp only at ih ⊢
    obtain ⟨hS,hN,hB,hC⟩ := ih
    by_cases h : Odd (m+1)
    · rw [ite_eq_left h] at hC
      have hnext : ¬ Odd (m+1+1) := fun hh => (Nat.odd_add_one.mp hh) h
      obtain ⟨hSr,hNr,hBr⟩ := literal_simple_odd_successor e he he' m (by omega) h hS hN hB hC
      refine ⟨hSr,hNr,fun r hr => ⟨(hBr r hr).trans (by norm_num), (hBr r hr).ne⟩,?_⟩
      rw [ite_eq_right hnext]
      exact Multiset.countP_eq_zero.mpr fun r hr => not_lt_of_ge (hBr r hr).le
    · rw [ite_eq_right h] at hC
      have hnext : Odd (m+1+1) := Nat.odd_add_one.mpr h
      have hneg (r : ℝ) (hr : r ∈ (inverse (2*m+1) (projective (-1-e) m)).roots) : r < 0 :=
        lt_of_le_of_ne (le_of_not_gt (Multiset.countP_eq_zero.mp hC r hr)) (hB r hr).2
      rw [ite_eq_left hnext]
      exact literal_simple_all_negative_successor e he m hS hN hneg

theorem literal_negative_flank_splits (e : ℝ) (he : 0 < e) (he' : e ≤ 21/100)
    (hd : 0 ≤ disc (-1-e)) (m : ℕ) : (sourceNumerator (-1-e) m).Splits := by
  rw [sourceNumerator, splits_X_mul]
  by_cases hm : 2 ≤ m
  · exact (literal_negative_flank_parity e he he' hd m hm).1
  · have hin : m=0 ∨ m=1 := by omega
    rcases hin with rfl | rfl
    · exact Splits.of_natDegree_le_one (negative_source_degree_and_lead e he 0).1.le
    · exact literal_reduced_rank_two_splits (-1-e) hd

/-- For a parameter below −1, rank two decides splitting at every source rank. -/
theorem literal_negative_flank_iff_rank_two {u : ℝ} (hu : u < -1) :
    (∀ m : ℕ, (sourceNumerator u m).Splits) ↔ 0 ≤ disc u := by
  constructor
  · intro h
    have h₂ := h 1
    rwa [sourceNumerator_two, JacobiRankTwoSource.splits_iff_factors,
      JacobiRankTwo.factors_iff_disc] at h₂
  · intro hd m
    let e := -1-u
    have he : 0 < e := by dsimp [e]; linarith
    obtain ⟨l,hl,r,hr,hdl,hdr,h⟩ := JacobiRankTwo.disc_interval
    have he' : e ≤ 21/100 := by dsimp [e]; linarith [hl.1, ((h u).mp hd).1]
    have hparam : -1-e = u := by dsimp [e]; ring
    rw [← hparam]
    exact literal_negative_flank_splits e he he' (hparam.symm ▸ hd) m

end JacobiNegativeGap
