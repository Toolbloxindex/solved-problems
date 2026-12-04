module

public import JacobiNegativeSourceCoeffs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.ComputeDegree

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace JacobiNegativeGap

open Polynomial JacobiProjective JacobiDiagonalControls

/-- The first-order operator in the original generating-series coordinate. -/
noncomputable def ordinaryStep (a b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  X*(1-X)*p.derivative + (C a+C b*X)*p

private theorem root_between {p : ℝ[X]} {l r : ℝ} (hlr : l < r)
    (hl : p.eval l < 0) (hr : 0 < p.eval r) :
    ∃ x ∈ Set.Ioo l r, p.eval x = 0 := by
  obtain ⟨x, ⟨hxl, hxr⟩, hx⟩ := intermediate_value_Icc hlr.le
    p.differentiable.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p.eval l) (p.eval r) from ⟨hl.le, hr.le⟩)
  change p.eval x = 0 at hx
  have hneL : l ≠ x := by intro h; rw [h, hx] at hl; exact (lt_irrefl _) hl
  have hneR : x ≠ r := by intro h; rw [← h, hx] at hr; exact (lt_irrefl _) hr
  exact ⟨x, ⟨lt_of_le_of_ne hxl hneL, lt_of_le_of_ne hxr hneR⟩, hx⟩

private theorem root_between' {p : ℝ[X]} {l r : ℝ} (hlr : l < r)
    (hl : 0 < p.eval l) (hr : p.eval r < 0) :
    ∃ x ∈ Set.Ioo l r, p.eval x = 0 := by
  obtain ⟨x, hx, h⟩ := root_between (p := -p) hlr (by simpa) (by simpa)
  exact ⟨x, hx, by simpa using h⟩

/-- At full degree, distinct witnessed roots exhaust the root multiset. -/
theorem roots_eq_of_witnesses {p : ℝ[X]} (hp : p ≠ 0) (s : Finset ℝ)
    (hz : ∀ x ∈ s, p.eval x = 0) (hd : p.natDegree ≤ s.card) :
    p.roots = s.val ∧ p.Splits := by
  classical
  have hsub : s.val ≤ p.roots := Finset.val_le_iff_val_subset.mpr
    (fun x hx => (mem_roots hp).mpr (hz x (Finset.mem_val.mp hx)))
  have hle : p.roots.card ≤ s.val.card := (card_roots' p).trans hd
  have heq := (Multiset.eq_of_le_of_card_le hsub hle).symm
  refine ⟨heq, splits_iff_card_roots.mpr (le_antisymm (card_roots' p) ?_)⟩
  rw [heq]
  exact hd

/-- When the largest negative root is simple, the source test point gives one
root on each side of it in the final negative gap. -/
theorem literal_odd_final_gap {ι : Type*} (I : Finset ι) (s : ι → ℝ)
    (m : ℕ) (e a L : ℝ) (hm : 3 ≤ m+1) (ho : Odd (m+1))
    (he : 0 < e) (he' : e ≤ 21/100) (hL : 0 ≤ L) (hs : ∀ i ∈ I, 0 ≤ s i)
    (hf : inverse (2*m+1) (projective (-1-e) m) =
      C a * (1-C L*X) * ∏ i ∈ I, (1+C (s i)*X))
    (i : ι) (hi : i ∈ I) (hsi : 0 < s i) (hmax : ∀ j ∈ I, j ≠ i → s j < s i) :
    let p := inverse (2*m+1) (projective (-1-e) m)
    let g := diagonal (-1-e) (m+1) 2 / e^(m+1)
    let M : ℝ := 3*((m+1 : ℕ) : ℝ)+1
    let t := 3*e/g
    let q := ordinaryStep (-e) (M+e) p
    ∃ x ∈ Set.Ioo (-(1/s i)) (-t), ∃ y ∈ Set.Ioo (-t) 0, q.eval x = 0 ∧ q.eval y = 0 := by
  classical
  let p := inverse (2*m+1) (projective (-1-e) m)
  let g := diagonal (-1-e) (m+1) 2 / e^(m+1)
  let M : ℝ := 3*((m+1 : ℕ) : ℝ)+1
  let t := 3*e/g
  let r := -(1/s i)
  let q := ordinaryStep (-e) (M+e) p
  have hf' : p = C a * (1-C L*X) * ∏ j ∈ I, (1+C (s j)*X) := hf
  obtain ⟨ha, hg, -, -, -⟩ := literal_odd_factored_bounds I s m e a L hm ho he he' hs hf
  obtain ⟨hpos, hq⟩ := literal_odd_inner_sign I s m e a L hm ho he he' hs hf
  change q.eval (-t) < 0 at hq
  have ht : 0 < t := by dsimp [t]; positivity
  have hr : r < 0 := neg_lt_zero.mpr (one_div_pos.mpr hsi)
  have hrtest : r < -t := neg_lt_neg ((lt_div_iff₀ hsi).2 (hpos i hi))
  let P : ℝ[X] := C a * (1-C L*X) * ∏ j ∈ I.erase i, (1+C (s j)*X)
  let F : ℝ[X] := 1+C (s i)*X
  have hpF : p = F*P := by
    rw [hf', ← Finset.mul_prod_erase _ _ hi]
    dsimp [F, P]
    ring
  have hFr : F.eval r = 0 := by
    simp only [F, r, eval_add, eval_one, eval_mul, eval_C, eval_X]
    field_simp [hsi.ne']
    norm_num
  have hpR : p.eval r = 0 := by simp [hpF, hFr]
  have hP : P.eval r < 0 := by
    simp only [P, eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_prod]
    refine mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha ?_) (Finset.prod_pos ?_)
    · have := mul_nonpos_of_nonneg_of_nonpos hL hr.le
      linarith
    · intro j hj
      have hj' := Finset.mem_erase.mp hj
      have hrat : s j / s i < 1 := (div_lt_iff₀ hsi).2 (by simpa using hmax j hj'.2 hj'.1)
      simp only [eval_add, eval_one, eval_mul, eval_C, eval_X]
      have hid : s j*r = -(s j/s i) := by dsimp [r]; ring
      linarith
  have hder : p.derivative.eval r = s i * P.eval r := by
    rw [hpF, derivative_mul]
    have hFder : F.derivative.eval r = s i := by simp [F]
    simp [hFr, hFder]
  have hqr : 0 < q.eval r := by
    simp only [q, ordinaryStep, eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C,
      hpR, mul_zero, add_zero, hder]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hr (by linarith)) (mul_neg_of_pos_of_neg hsi hP)
  have hq0 : 0 < q.eval 0 := by
    have hp0 : p.eval 0 = a := by simp [hf', eval_prod]
    simp only [q, ordinaryStep, eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C,
      sub_zero, mul_zero, zero_mul, add_zero, zero_add, hp0]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr he) ha
  obtain ⟨x, hx, hx0⟩ := root_between' hrtest hqr hq
  obtain ⟨y, hy, hy0⟩ := root_between (neg_lt_zero.mpr ht) hq hq0
  exact ⟨x, hx, y, hy, hx0, hy0⟩

/-- Dividing out one copy of the double factor after the inner step. -/
private noncomputable def doubleRootQuotient (e b c r s : ℝ) : ℝ[X] :=
  C c * (X*(1-X)*(C 2*(X-C s)+(X-C r)) + (C (-e)+C b*X)*(X-C r)*(X-C s))

private theorem doubleRootQuotient_eval (e b c r s x : ℝ) :
    (doubleRootQuotient e b c r s).eval x =
      c*(x*(1-x)*(2*(x-s)+(x-r)) + (-e+b*x)*(x-r)*(x-s)) := by
  simp [doubleRootQuotient]

private theorem doubleRootQuotient_left (e b c r s : ℝ)
    (he : 0 < e) (hb : 3 < b) (hc : 0 < c) (hr : r < 0) (hs : s < 0) :
    ∃ x < min r s, (doubleRootQuotient e b c r s).eval x < 0 := by
  let K := 1-r-s
  let T := K+(3*(1+K)+1)/(b-3)
  let A := T+r
  let B := T+s
  let D := T-K
  have hK : 0 < K := by dsimp [K]; linarith
  have hb' : 0 < b-3 := by linarith
  have hD : 0 < D := by
    have hval : D = (3*(1+K)+1)/(b-3) := by dsimp [D,T]; ring
    rw [hval]
    positivity
  have hDA : D ≤ A := by dsimp [D,A,K]; linarith
  have hDB : D ≤ B := by dsimp [D,B,K]; linarith
  have hA := hD.trans_le hDA
  have hB := hD.trans_le hDB
  have hT : 0 < T := by dsimp [D] at hD; linarith
  have hlinear : 3*(1+T) < b*D := by
    have hmul : (b-3)*D = 3*(1+K)+1 := by
      dsimp [D,T]
      field_simp [hb'.ne']
      ring
    calc
      _ < (b-3)*D+3*D := by rw [hmul]; dsimp [D]; linarith
      _ = _ := by ring
  have hsum : (2*B+A)*D ≤ 3*(A*B) := by
    have h1 := mul_le_mul_of_nonneg_left hDA hB.le
    have h2 := mul_le_mul_of_nonneg_left hDB hA.le
    linarith
  have hcompare : (1+T)*(2*B+A) < b*A*B := by
    apply (mul_lt_mul_iff_right₀ hD).1
    calc
      _ = (1+T)*((2*B+A)*D) := by ring
      _ ≤ (1+T)*(3*(A*B)) := mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = (3*(1+T))*(A*B) := by ring
      _ < (b*D)*(A*B) := mul_lt_mul_of_pos_right hlinear (mul_pos hA hB)
      _ = _ := by ring
  refine ⟨-T, lt_min (by dsimp [A] at hA; linarith) (by dsimp [B] at hB; linarith), ?_⟩
  rw [doubleRootQuotient_eval]
  have hrewrite : (-T)*(1-(-T))*(2*(-T-s)+(-T-r)) + (-e+b*(-T))*(-T-r)*(-T-s) =
      T*((1+T)*(2*B+A))-T*(b*A*B)-e*(A*B) := by dsimp [A,B]; ring
  rw [hrewrite]
  apply mul_neg_of_pos_of_neg hc
  have hd := mul_lt_mul_of_pos_left hcompare hT
  have hextra := mul_pos he (mul_pos hA hB)
  linarith

/-- A repeated negative input root in the endpoint cubic leaves one copy in
the inner quartic. The other three roots lie in disjoint open intervals. -/
theorem double_cubic_inner_roots (e M c r s : ℝ) (he : 0 < e) (hM : 3 < M)
    (hc : 0 < c) (hr : r < 0) (hs : s < 0) (hrs : r ≠ s) :
    let p := C c*(X-C r)^2*(X-C s)
    let q := ordinaryStep (-e) (M+e) p
    ∃ x < min r s, ∃ y ∈ Set.Ioo (min r s) (max r s), ∃ z ∈ Set.Ioo (0 : ℝ) 1,
      q.roots = ({r} : Multiset ℝ) + ({x,y,z} : Finset ℝ).val ∧ q.Splits ∧ q.roots.Nodup := by
  classical
  let p := C c*(X-C r)^2*(X-C s)
  let q := ordinaryStep (-e) (M+e) p
  let W := doubleRootQuotient e (M+e) c r s
  have hq : q = (X-C r)*W := by
    simp [q, p, W, doubleRootQuotient, ordinaryStep, derivative_mul, derivative_sq]
    ring
  have hdeg : W.natDegree ≤ 3 := by
    dsimp [W, doubleRootQuotient]
    compute_degree!
  have hval (x : ℝ) : W.eval x =
      c*(x*(1-x)*(2*(x-s)+(x-r)) + (-e+(M+e)*x)*(x-r)*(x-s)) :=
    doubleRootQuotient_eval e (M+e) c r s x
  have hvr : W.eval r = c*(r*(1-r)*(2*(r-s))) := by rw [hval]; ring
  have hvs : W.eval s = c*(s*(1-s)*(s-r)) := by rw [hval]; ring
  have hmin : 0 < W.eval (min r s) := by
    rcases lt_or_gt_of_ne hrs with h | h
    · rw [min_eq_left h.le, hvr]
      exact mul_pos hc (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hr (by linarith)) (by linarith))
    · rw [min_eq_right h.le, hvs]
      exact mul_pos hc (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hs (by linarith)) (by linarith))
  have hmax : W.eval (max r s) < 0 := by
    rcases lt_or_gt_of_ne hrs with h | h
    · rw [max_eq_right h.le, hvs]
      exact mul_neg_of_pos_of_neg hc (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hs (by linarith)) (by linarith))
    · rw [max_eq_left h.le, hvr]
      exact mul_neg_of_pos_of_neg hc (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hr (by linarith)) (by linarith))
  have h0 : W.eval 0 < 0 := by
    rw [hval, show c*(0*(1-0)*(2*(0-s)+(0-r))+(-e+(M+e)*0)*(0-r)*(0-s)) =
      c*((-e)*(-r)*(-s)) by ring]
    exact mul_neg_of_pos_of_neg hc (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr he) (neg_pos.mpr hr)) (neg_pos.mpr hs))
  have h1 : 0 < W.eval 1 := by
    rw [hval, show c*(1*(1-1)*(2*(1-s)+(1-r))+(-e+(M+e)*1)*(1-r)*(1-s)) =
      c*(M*(1-r)*(1-s)) by ring]
    exact mul_pos hc (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  have hWr : W.eval r ≠ 0 := by
    rw [hvr]
    exact mul_ne_zero hc.ne' (mul_ne_zero (mul_ne_zero hr.ne (by linarith))
      (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hrs)))
  obtain ⟨v, hv, hvneg⟩ := doubleRootQuotient_left e (M+e) c r s he (by linarith) hc hr hs
  obtain ⟨x, hx, hx0⟩ := root_between hv hvneg hmin
  have hminmax : min r s < max r s := by
    rcases lt_or_gt_of_ne hrs with h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · simpa [min_eq_right h.le, max_eq_left h.le] using h
  obtain ⟨y, hy, hy0⟩ := root_between' hminmax hmin hmax
  obtain ⟨z, hz, hz0⟩ := root_between (by norm_num : (0 : ℝ) < 1) h0 h1
  have hxy : x < y := hx.2.trans hy.1
  have hyz : y < z := hy.2.trans ((max_lt hr hs).trans hz.1)
  have hW : W ≠ 0 := by intro h; rw [h, eval_zero] at h0; exact (lt_irrefl _) h0
  let roots : Finset ℝ := {x,y,z}
  have hcard : roots.card = 3 := by simp [roots, hxy.ne, hyz.ne, (hxy.trans hyz).ne]
  obtain ⟨hroots, hsplit⟩ := roots_eq_of_witnesses hW roots (by
    intro v hv
    simp [roots] at hv
    rcases hv with rfl | rfl | rfl
    · exact hx0
    · exact hy0
    · exact hz0) (hcard ▸ hdeg)
  have hn : r ∉ W.roots := fun h => hWr ((mem_roots hW).mp h)
  have hqroots : q.roots = ({r} : Multiset ℝ)+roots.val := by
    rw [hq, roots_mul (mul_ne_zero (X_sub_C_ne_zero r) hW), roots_X_sub_C, hroots]
  have hqnodup : q.roots.Nodup := by
    rw [hqroots, Multiset.singleton_add, Multiset.nodup_cons]
    exact ⟨hroots ▸ hn, roots.nodup⟩
  refine ⟨x, hx.2, y, hy, z, hz, hqroots, ?_, hqnodup⟩
  change q.Splits
  rw [hq]
  exact (Splits.X_sub_C r).mul hsplit

end JacobiNegativeGap
