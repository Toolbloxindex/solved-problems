module

public import JacobiNegativeOuterSigns
public import JacobiNegativeRecurrence
public import Mathlib.Data.Finset.Sort

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace JacobiNegativeGap

open Polynomial JacobiProjective

/-- An explicit far-left point where the ordinary step reverses the input sign. -/
theorem ordinary_step_far_left {p : ℝ[X]} (hs : p.Splits) (hp : p ≠ 0)
    (hn : p.roots.Nodup) (a b K : ℝ) (ha : a ≤ 1) (hb : (p.natDegree : ℝ) < b)
    (hK : 0 < K) (hroot : ∀ r ∈ p.roots, -K ≤ r) :
    let d := (p.natDegree : ℝ)
    let T := K+(d*(1+K)+2)/(b-d)
    0 < T ∧ (∀ r ∈ p.roots, -T < r) ∧
      (ordinaryStep a b p).eval (-T) * p.eval (-T) < 0 := by
  classical
  let d := (p.natDegree : ℝ)
  let T := K+(d*(1+K)+2)/(b-d)
  let D := T-K
  let R := p.roots.toFinset
  let U := ∑ r ∈ R, 1/(T+r)
  let q := ordinaryStep a b p
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hb' : 0 < b-d := sub_pos.mpr hb
  have hD : 0 < D := by
    have heq : D = (d*(1+K)+2)/(b-d) := by dsimp [D,T]; ring
    rw [heq]
    positivity
  have hT : 0 < T := by dsimp [D] at hD; linarith
  have hleft (r : ℝ) (hr : r ∈ p.roots) : -T < r := by
    have := hroot r hr
    dsimp [D] at hD
    linarith
  have hval : p.eval (-T) ≠ 0 := fun hz =>
    (lt_irrefl (-T)) (hleft (-T) ((mem_roots hp).mpr hz))
  have hRval : R.val = p.roots :=
    (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hn)
  have hRcard : R.card = p.natDegree := by
    change R.val.card = _
    rw [hRval, hs.natDegree_eq_card_roots]
  have hU : U ≤ d/D := by
    calc
      U ≤ ∑ _r ∈ R, 1/D := by
        refine Finset.sum_le_sum fun r hr => one_div_le_one_div_of_le hD ?_
        have := hroot r (Multiset.mem_toFinset.mp hr)
        dsimp [D]
        linarith
      _ = _ := by simp [hRcard, d, div_eq_mul_inv]
  have hdereval : p.derivative.eval (-T) = p.eval (-T)*(-U) := by
    rw [hs.eval_derivative_eq_eval_mul_sum hval]
    congr 1
    rw [← hRval]
    change (∑ r ∈ R, 1/(-T-r)) = -U
    dsimp [U]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show -T-r = -(T+r) by ring, div_neg]
  have hratio : q.eval (-T) / p.eval (-T) = T*(1+T)*U+a-b*T := by
    simp only [q, ordinaryStep, eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C, hdereval]
    field_simp [hval]
    ring
  have hlinear : b*D-d*(1+T) = 2 := by
    have hmul : (b-d)*D = d*(1+K)+2 := by
      dsimp [D,T]
      field_simp [hb'.ne']
      ring
    have heq : b*D-d*(1+T) = (b-d)*D-d*(1+K) := by dsimp [D]; ring
    rw [heq, hmul]
    ring
  have hratio_neg : q.eval (-T) / p.eval (-T) < 0 := by
    rw [hratio]
    have hscaled := mul_le_mul_of_nonneg_left hU (show 0 ≤ T*(1+T) by positivity)
    have hcancel : T*(1+T)*(d/D) = b*T-2*(T/D) := by
      calc
        _ = T*((d*(1+T))/D) := by ring
        _ = T*((b*D-2)/D) := by rw [show d*(1+T) = b*D-2 by linarith]
        _ = _ := by rw [sub_div, mul_div_cancel_right₀ _ hD.ne']; ring
    rw [hcancel] at hscaled
    have hTD : 1 < T/D := (lt_div_iff₀ hD).2 (by dsimp [D]; linarith)
    linarith
  refine ⟨hT, hleft, ?_⟩
  change q.eval (-T)*p.eval (-T) < 0
  have hmul : q.eval (-T)*p.eval (-T) = (q.eval (-T)/p.eval (-T))*(p.eval (-T))^2 := by
    field_simp [hval]
  rw [hmul]
  exact mul_neg_of_neg_of_pos hratio_neg (sq_pos_of_ne_zero hval)

private theorem signed_prod_pos (S : Finset ℝ) (f : ℝ → ℝ) (h : ∀ r ∈ S, f r < 0) :
    0 < (-1 : ℝ)^S.card * ∏ r ∈ S, f r := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_pos fun r hr => mul_pos_of_neg_of_neg (by norm_num) (h r hr)

private theorem outer_step_left_bracket {p : ℝ[X]} (hs : p.Splits) (hn : p.roots.Nodup)
    (hzero : (0 : ℝ) ∉ p.roots) (hc : 0 < p.leadingCoeff) (b : ℝ) (hb : (p.natDegree : ℝ) < b)
    {m : ℝ} (hm : m ∈ insert 0 p.roots.toFinset)
    (hlow : ∀ r ∈ insert 0 p.roots.toFinset, m ≤ r) :
    ∃ x < m, (ordinaryStep 1 b p).eval x * (ordinaryStep 1 b p).eval m < 0 := by
  classical
  let R := p.roots.toFinset
  let S := insert (0 : ℝ) R
  let q := ordinaryStep 1 b p
  let d := (p.natDegree : ℝ)
  let K := 1-m
  let T := K+(d*(1+K)+2)/(b-d)
  have hm0 : m ≤ 0 := hlow 0 (Finset.mem_insert_self _ _)
  have hK : 0 < K := by dsimp [K]; linarith
  have hb' : 0 < b-d := sub_pos.mpr hb
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hp : p ≠ 0 := leadingCoeff_ne_zero.mp hc.ne'
  obtain ⟨hT, hleft, hx⟩ := ordinary_step_far_left hs hp hn 1 b K le_rfl hb hK (by
    intro r hr
    have := hlow r (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr hr))
    dsimp [K]
    linarith)
  change q.eval (-T)*p.eval (-T) < 0 at hx
  have hTm : -T < m := by
    have hfrac : 0 < (d*(1+K)+2)/(b-d) := by positivity
    dsimp [T, K] at hfrac ⊢
    linarith
  have hRval : R.val = p.roots :=
    (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hn)
  have hR0 : (0 : ℝ) ∉ R := fun hr => hzero (Multiset.mem_toFinset.mp hr)
  have hcard : (S.erase m).card = R.card := by
    rw [Finset.card_erase_of_mem hm, show S.card = R.card+1 from Finset.card_insert_of_notMem hR0]
    omega
  let sgn := (-1 : ℝ)^R.card
  have hpval : p.eval (-T) = p.leadingCoeff * ∏ r ∈ R, (-T-r) := by
    rw [hs.eval_eq_prod_roots, ← hRval]
    rfl
  have hpS : 0 < sgn*p.eval (-T) := by
    rw [hpval, show sgn*(p.leadingCoeff * ∏ r ∈ R, (-T-r)) =
      p.leadingCoeff * (sgn * ∏ r ∈ R, (-T-r)) by ring]
    exact mul_pos hc (signed_prod_pos R _ fun r hr => sub_neg.mpr (hleft r (Multiset.mem_toFinset.mp hr)))
  have hqval : q.eval m = (p.leadingCoeff*(1-m))*∏ r ∈ S.erase m, (m-r) := by
    rw [outer_step_at_node hs hn hzero b hm, cofactorSum_at_node S _ hm]
  have hqS : 0 < sgn*q.eval m := by
    rw [hqval, show sgn*((p.leadingCoeff*(1-m))*∏ r ∈ S.erase m, (m-r)) =
      (p.leadingCoeff*(1-m))*(sgn*∏ r ∈ S.erase m, (m-r)) by ring]
    apply mul_pos (mul_pos hc (by linarith))
    dsimp [sgn]
    rw [← hcard]
    refine signed_prod_pos _ _ fun r hr => sub_neg.mpr ?_
    exact lt_of_le_of_ne (hlow r (Finset.mem_erase.mp hr).2) (Finset.mem_erase.mp hr).1.symm
  have hsq : sgn^2 = 1 := by dsimp [sgn]; rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hsame : 0 < p.eval (-T)*q.eval m := by
    have h := mul_pos hpS hqS
    rwa [show (sgn*p.eval (-T))*(sgn*q.eval m) = sgn^2*(p.eval (-T)*q.eval m) by ring, hsq, one_mul] at h
  have hprod := mul_neg_of_neg_of_pos hx hsame
  rw [show (q.eval (-T)*p.eval (-T))*(p.eval (-T)*q.eval m) =
    (q.eval (-T)*q.eval m)*(p.eval (-T))^2 by ring] at hprod
  refine ⟨-T, hTm, ?_⟩
  by_contra! h
  exact hprod.not_ge (mul_nonneg h (sq_nonneg _))

private theorem zero_in_bracket {p : ℝ[X]} {l r : ℝ} (hlr : l < r)
    (h : p.eval l*p.eval r < 0) : ∃ x ∈ Set.Ioo l r, p.eval x = 0 := by
  have hcont := p.differentiable.continuous.continuousOn (s := Set.Icc l r)
  have hz : (0 : ℝ) ∈ p.eval '' Set.Icc l r := by
    rcases mul_neg_iff.mp h with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · exact intermediate_value_Icc' hlr.le hcont ⟨hneg.le, hpos.le⟩
    · exact intermediate_value_Icc hlr.le hcont ⟨hneg.le, hpos.le⟩
  obtain ⟨x, ⟨hl, hr⟩, hv⟩ := hz
  change p.eval x = 0 at hv
  have hl' : l ≠ x := by intro he; rw [he, hv, zero_mul] at h; linarith
  have hr' : x ≠ r := by intro he; rw [← he, hv, mul_zero] at h; linarith
  exact ⟨x, ⟨lt_of_le_of_ne hl hl', lt_of_le_of_ne hr hr'⟩, hv⟩

private theorem ordered_finset_gap (S : Finset ℝ) {n : ℕ} (hcard : S.card = n+1)
    (i : Fin n) {r : ℝ} (hr : r ∈ S) :
    r ≤ S.orderEmbOfFin hcard i.castSucc ∨ S.orderEmbOfFin hcard i.succ ≤ r := by
  have hrep : r ∈ Set.range (S.orderEmbOfFin hcard) := by simpa [S.range_orderEmbOfFin hcard] using hr
  obtain ⟨j, rfl⟩ := hrep
  rcases le_or_gt j i.castSucc with h | h
  · exact Or.inl ((S.orderEmbOfFin hcard).monotone h)
  · exact Or.inr ((S.orderEmbOfFin hcard).monotone (show i.succ ≤ j from h))

/-- The outer step gains one simple negative root and preserves the positive
root count. Every resulting root stays below one and away from zero. -/
theorem outer_step_root_count {p : ℝ[X]} (hs : p.Splits) (hn : p.roots.Nodup)
    (hzero : (0 : ℝ) ∉ p.roots) (hc : 0 < p.leadingCoeff)
    (hbound : ∀ r ∈ p.roots, r < 1) (b : ℝ) (hb : (p.natDegree : ℝ) < b) :
    let q := ordinaryStep 1 b p
    q.Splits ∧ q.roots.Nodup ∧ (∀ r ∈ q.roots, r < 1 ∧ r ≠ 0) ∧
      q.roots.countP (0 < ·) = p.roots.countP (0 < ·) := by
  classical
  let R := p.roots.toFinset
  let S := insert (0 : ℝ) R
  let q := ordinaryStep 1 b p
  let n := S.card
  let m := S.min' ⟨0, Finset.mem_insert_self _ _⟩
  have hm : m ∈ S := S.min'_mem _
  have hmin (r : ℝ) (hr : r ∈ S) : m ≤ r := S.min'_le r hr
  obtain ⟨x, hx, hflip_first⟩ := outer_step_left_bracket hs hn hzero hc b hb hm hmin
  have hxS : x ∉ S := fun h => (not_lt_of_ge (hmin x h)) hx
  let V := insert x S
  have hVcard : V.card = n+1 := Finset.card_insert_of_notMem hxS
  let pts := V.orderEmbOfFin hVcard
  have hpts (i : Fin (n+1)) : pts i ∈ V := V.orderEmbOfFin_mem hVcard i
  have hleast (i : Fin (n+1)) : x ≤ pts i := by
    rcases Finset.mem_insert.mp (hpts i) with h | h
    · exact h.ge
    · exact hx.le.trans (hmin _ h)
  have hright (i : Fin n) : pts i.succ ∈ S :=
    (Finset.mem_insert.mp (hpts i.succ)).resolve_left
      (ne_of_gt ((hleast i.castSucc).trans_lt (pts.strictMono i.castSucc_lt_succ)))
  have hgap (i : Fin n) (r : ℝ) (hr : r ∈ V) : r ≤ pts i.castSucc ∨ pts i.succ ≤ r :=
    ordered_finset_gap V hVcard i hr
  have hflip (i : Fin n) : q.eval (pts i.castSucc)*q.eval (pts i.succ) < 0 := by
    rcases Finset.mem_insert.mp (hpts i.castSucc) with h | h
    · have hupper : pts i.succ = m := by
        refine le_antisymm ?_ (hmin _ (hright i))
        exact (hgap i m (Finset.mem_insert_of_mem hm)).resolve_left (by rw [h]; exact not_le_of_gt hx)
      rw [h, hupper]
      exact hflip_first
    · exact outer_step_adjacent_signs hs hn hzero hc hbound b h (hright i)
        (pts.strictMono i.castSucc_lt_succ) (fun r hr => hgap i r (Finset.mem_insert_of_mem hr))
  choose root hroot hz using (fun i : Fin n => zero_in_bracket (pts.strictMono i.castSucc_lt_succ) (hflip i))
  have hroot_strict : StrictMono root := by
    intro i j hij
    exact (hroot i).2.trans ((pts.monotone (show i.succ ≤ j.castSucc by
      change i.val+1 ≤ j.val
      exact hij)).trans_lt (hroot j).1)
  let witnesses := Finset.univ.image root
  have hwcard : witnesses.card = n := by
    rw [show witnesses = Finset.univ.image root from rfl, Finset.card_image_of_injective _ hroot_strict.injective]
    simp
  have hRval : R.val = p.roots :=
    (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hn)
  have hR0 : (0 : ℝ) ∉ R := fun h => hzero (Multiset.mem_toFinset.mp h)
  have hncard : n = p.natDegree+1 := by
    change S.card = _
    rw [show S.card = R.card+1 from Finset.card_insert_of_notMem hR0]
    exact congrArg (·+1) (by change R.val.card = _; rw [hRval, hs.natDegree_eq_card_roots])
  have hqdeg := (ordinaryStep_degree_and_lead 1 b (leadingCoeff_ne_zero.mp hc.ne') hb.ne').1
  have hq : q ≠ 0 := by
    intro he
    change q.natDegree = _ at hqdeg
    rw [he, natDegree_zero] at hqdeg
    omega
  obtain ⟨hroots, hsplit⟩ := roots_eq_of_witnesses hq witnesses (by
    intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
    exact hz i) (by rw [hwcard, hncard]; exact hqdeg.le)
  have hzV : (0 : ℝ) ∈ V := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hpositive (i : Fin n) : 0 < root i ↔ 0 < pts i.succ := by
    refine ⟨fun h => h.trans (hroot i).2, ?_⟩
    intro h
    have hl := (hgap i 0 hzV).resolve_right (not_le_of_gt h)
    exact hl.trans_lt (hroot i).1
  have hroot0 (i : Fin n) : root i ≠ 0 := by
    intro h
    have hh := hroot i
    rw [h] at hh
    rcases hgap i 0 hzV with hl | hr
    · exact (not_le_of_gt hh.1) hl
    · exact (not_le_of_gt hh.2) hr
  have hright_inj : Function.Injective (fun i : Fin n => pts i.succ) :=
    pts.injective.comp (Fin.succ_injective n)
  have himage : Finset.univ.image (fun i : Fin n => pts i.succ) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
      exact hright i
    · rw [Finset.card_image_of_injective _ hright_inj]
      simp [n]
  have hcount : (witnesses.filter (0 < ·)).card = (S.filter (0 < ·)).card := by
    rw [show witnesses = Finset.univ.image root from rfl, ← himage, Finset.filter_image,
      Finset.filter_image, Finset.card_image_of_injective _ hroot_strict.injective,
      Finset.card_image_of_injective _ hright_inj]
    apply congrArg Finset.card
    ext i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hpositive i
  refine ⟨hsplit, hroots.symm ▸ witnesses.nodup, ?_, ?_⟩
  · intro r hr
    change r ∈ q.roots at hr
    rw [hroots, Finset.mem_val] at hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
    refine ⟨(hroot i).2.trans ?_, hroot0 i⟩
    rcases Finset.mem_insert.mp (hright i) with h | h
    · rw [h]
      norm_num
    · exact hbound _ (Multiset.mem_toFinset.mp h)
  · change q.roots.countP (0 < ·) = p.roots.countP (0 < ·)
    simp only [Multiset.countP_eq_card_filter]
    rw [hroots, ← hRval]
    change (witnesses.filter (0 < ·)).card = (R.filter (0 < ·)).card
    rw [hcount, show S.filter (0 < ·) = R.filter (0 < ·) by simp [S, Finset.filter_insert]]

end JacobiNegativeGap
