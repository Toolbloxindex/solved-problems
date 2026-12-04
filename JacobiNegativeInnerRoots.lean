module

public import JacobiNegativeOuterRoots

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace JacobiNegativeGap

open Polynomial JacobiProjective

noncomputable def negativeNodes (p : ℝ[X]) : Finset ℝ := p.roots.toFinset.filter (· < 0)

private theorem step_value_at_root {p : ℝ[X]} {r : ℝ} (hr : p.eval r = 0) (a b : ℝ) :
    (ordinaryStep a b p).eval r = (ordinaryStep 1 b p).eval r := by
  simp [ordinaryStep, hr]

private theorem signed_product_pos (S : Finset ℝ) (f : ℝ → ℝ) (h : ∀ r ∈ S, f r < 0) :
    0 < (-1 : ℝ)^S.card * ∏ r ∈ S, f r := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_pos fun r hr => mul_pos_of_neg_of_neg (by norm_num) (h r hr)

/-- The far-left bracket transfers to the first negative node for any inner constant at most one. -/
theorem inner_left_bracket {p : ℝ[X]} (hs : p.Splits) (hn : p.roots.Nodup)
    (hzero : (0 : ℝ) ∉ p.roots) (hc : 0 < p.leadingCoeff) (a b : ℝ) (ha : a ≤ 1)
    (hb : (p.natDegree : ℝ) < b) {m : ℝ} (hm : m ∈ negativeNodes p)
    (hmin : ∀ r ∈ negativeNodes p, m ≤ r) :
    ∃ x < m, (ordinaryStep a b p).eval x * (ordinaryStep a b p).eval m < 0 := by
  classical
  let R := p.roots.toFinset
  let S := insert (0 : ℝ) R
  let q := ordinaryStep a b p
  let d := (p.natDegree : ℝ)
  let K := 1-m
  let T := K+(d*(1+K)+2)/(b-d)
  have hmR : m ∈ R := (Finset.mem_filter.mp hm).1
  have hmn : m < 0 := (Finset.mem_filter.mp hm).2
  have hmS : m ∈ S := Finset.mem_insert_of_mem hmR
  have hlow (r : ℝ) (hr : r ∈ S) : m ≤ r := by
    by_cases h : r < 0
    · have hrR := (Finset.mem_insert.mp hr).resolve_left h.ne
      exact hmin r (Finset.mem_filter.mpr ⟨hrR, h⟩)
    · exact hmn.le.trans (le_of_not_gt h)
  have hK : 0 < K := by dsimp [K]; linarith
  have hp : p ≠ 0 := leadingCoeff_ne_zero.mp hc.ne'
  obtain ⟨-, hleft, hx⟩ := ordinary_step_far_left hs hp hn a b K ha hb hK (by
    intro r hr
    have := hlow r (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr hr))
    dsimp [K]
    linarith)
  change q.eval (-T)*p.eval (-T) < 0 at hx
  have hmroot := Multiset.mem_toFinset.mp hmR
  have hTm : -T < m := hleft m hmroot
  have hRval : R.val = p.roots :=
    (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hn)
  have hR0 : (0 : ℝ) ∉ R := fun h => hzero (Multiset.mem_toFinset.mp h)
  have hcard : (S.erase m).card = R.card := by
    rw [Finset.card_erase_of_mem hmS, show S.card = R.card+1 from Finset.card_insert_of_notMem hR0]
    omega
  let sign := (-1 : ℝ)^R.card
  have hps : 0 < sign*p.eval (-T) := by
    have hv : p.eval (-T) = p.leadingCoeff * ∏ r ∈ R, (-T-r) := by
      rw [hs.eval_eq_prod_roots, ← hRval]
      rfl
    rw [hv, mul_left_comm]
    exact mul_pos hc (signed_product_pos R _ fun r hr => sub_neg.mpr (hleft r (Multiset.mem_toFinset.mp hr)))
  have hqs : 0 < sign*q.eval m := by
    have hv : q.eval m = (p.leadingCoeff*(1-m))*∏ r ∈ S.erase m, (m-r) := by
      rw [step_value_at_root ((mem_roots hp).mp hmroot) a b,
        outer_step_at_node hs hn hzero b hmS, cofactorSum_at_node S _ hmS]
    rw [hv, mul_left_comm]
    apply mul_pos (mul_pos hc (by linarith))
    dsimp [sign]
    rw [← hcard]
    refine signed_product_pos _ _ fun r hr => sub_neg.mpr ?_
    exact lt_of_le_of_ne (hlow r (Finset.mem_erase.mp hr).2) (Finset.mem_erase.mp hr).1.symm
  have hsq : sign^2 = 1 := by dsimp [sign]; rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hsame : 0 < p.eval (-T)*q.eval m := by
    have h := mul_pos hps hqs
    rwa [show (sign*p.eval (-T))*(sign*q.eval m) = sign^2*(p.eval (-T)*q.eval m) by ring, hsq, one_mul] at h
  have ht := mul_neg_of_neg_of_pos hx hsame
  rw [show (q.eval (-T)*p.eval (-T))*(p.eval (-T)*q.eval m) =
    (q.eval (-T)*q.eval m)*(p.eval (-T))^2 by ring] at ht
  refine ⟨-T, hTm, ?_⟩
  by_contra! h
  exact ht.not_ge (mul_nonneg h (sq_nonneg _))

private theorem root_in_open_gap {p : ℝ[X]} {l r : ℝ} (hlr : l < r)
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

/-- The initial and internal negative gaps supply as many roots as there were negative nodes. -/
theorem inner_negative_gap_witnesses {p : ℝ[X]} (hs : p.Splits) (hn : p.roots.Nodup)
    (hzero : (0 : ℝ) ∉ p.roots) (hc : 0 < p.leadingCoeff)
    (hbound : ∀ r ∈ p.roots, r < 1) (a b : ℝ) (ha : a ≤ 1) (hb : (p.natDegree : ℝ) < b)
    (hR : (negativeNodes p).Nonempty) :
    ∃ W : Finset ℝ, W.card = (negativeNodes p).card ∧
      ∀ r ∈ W, r < (negativeNodes p).max' hR ∧ (ordinaryStep a b p).eval r = 0 := by
  classical
  let R := negativeNodes p
  let q := ordinaryStep a b p
  let n := R.card
  let m := R.min' hR
  have hm : m ∈ R := R.min'_mem hR
  have hmin (r : ℝ) (hr : r ∈ R) : m ≤ r := R.min'_le r hr
  have hp := leadingCoeff_ne_zero.mp hc.ne'
  obtain ⟨x,hx,hflip_first⟩ := inner_left_bracket hs hn hzero hc a b ha hb hm hmin
  have hxR : x ∉ R := fun h => (not_lt_of_ge (hmin x h)) hx
  let V := insert x R
  have hVcard : V.card = n+1 := Finset.card_insert_of_notMem hxR
  let pts := V.orderEmbOfFin hVcard
  have hpts (i : Fin (n+1)) : pts i ∈ V := V.orderEmbOfFin_mem hVcard i
  have hleast (i : Fin (n+1)) : x ≤ pts i := by
    rcases Finset.mem_insert.mp (hpts i) with h | h
    · exact h.ge
    · exact hx.le.trans (hmin _ h)
  have hright (i : Fin n) : pts i.succ ∈ R :=
    (Finset.mem_insert.mp (hpts i.succ)).resolve_left
      (ne_of_gt ((hleast i.castSucc).trans_lt (pts.strictMono i.castSucc_lt_succ)))
  have hgap (i : Fin n) (r : ℝ) (hr : r ∈ V) : r ≤ pts i.castSucc ∨ pts i.succ ≤ r := by
    have hrep : r ∈ Set.range pts := by simpa [pts, V.range_orderEmbOfFin hVcard] using hr
    obtain ⟨j,rfl⟩ := hrep
    rcases le_or_gt j i.castSucc with h | h
    · exact Or.inl (pts.monotone h)
    · exact Or.inr (pts.monotone (show i.succ ≤ j from h))
  have hflip (i : Fin n) : q.eval (pts i.castSucc)*q.eval (pts i.succ) < 0 := by
    rcases Finset.mem_insert.mp (hpts i.castSucc) with h | h
    · have hupper : pts i.succ = m := by
        refine le_antisymm ?_ (hmin _ (hright i))
        exact (hgap i m (Finset.mem_insert_of_mem hm)).resolve_left (by rw [h]; exact not_le_of_gt hx)
      rw [h,hupper]
      exact hflip_first
    · have hL := Finset.mem_filter.mp h
      have hU := Finset.mem_filter.mp (hright i)
      change (ordinaryStep a b p).eval (pts i.castSucc) * (ordinaryStep a b p).eval (pts i.succ) < 0
      rw [step_value_at_root ((mem_roots hp).mp (Multiset.mem_toFinset.mp hL.1)) a b,
        step_value_at_root ((mem_roots hp).mp (Multiset.mem_toFinset.mp hU.1)) a b]
      refine outer_step_adjacent_signs hs hn hzero hc hbound b
        (Finset.mem_insert_of_mem hL.1) (Finset.mem_insert_of_mem hU.1) (pts.strictMono i.castSucc_lt_succ) ?_
      intro r hr
      rcases Finset.mem_insert.mp hr with h0 | hroot
      · exact Or.inr (hU.2.le.trans h0.ge)
      · by_cases hr0 : r < 0
        · exact hgap i r (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hroot,hr0⟩))
        · exact Or.inr (hU.2.le.trans (le_of_not_gt hr0))
  choose root hroot hz using (fun i : Fin n => root_in_open_gap (pts.strictMono i.castSucc_lt_succ) (hflip i))
  have hstrict : StrictMono root := by
    intro i j hij
    exact (hroot i).2.trans ((pts.monotone (show i.succ ≤ j.castSucc by
      change i.val+1 ≤ j.val
      exact hij)).trans_lt (hroot j).1)
  refine ⟨Finset.univ.image root, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hstrict.injective]
    simp [n,R]
  · intro r hr
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(hroot i).2.trans_le (R.le_max' _ (hright i)), hz i⟩

private theorem eval_pos_after_all_roots {p : ℝ[X]} (hs : p.Splits) (hc : 0 < p.leadingCoeff)
    {x : ℝ} (hx : ∀ r ∈ p.roots, r < x) : 0 < p.eval x := by
  rw [hs.eval_eq_prod_roots]
  apply mul_pos hc
  apply Multiset.prod_pos
  intro y hy
  obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hy
  exact sub_pos.mpr (hx r hr)

/-- A simple all-negative input gives a simple inner output with one positive root. -/
theorem inner_step_from_all_negative {p : ℝ[X]} (hs : p.Splits) (hn : p.roots.Nodup)
    (hc : 0 < p.leadingCoeff) (hneg : ∀ r ∈ p.roots, r < 0) (hd : 0 < p.natDegree)
    (e M : ℝ) (he : 0 < e) (hM : 0 < M) (hb : (p.natDegree : ℝ) < M+e) :
    let q := ordinaryStep (-e) (M+e) p
    q.Splits ∧ q.roots.Nodup ∧ (∀ r ∈ q.roots, r < 1 ∧ r ≠ 0) ∧ q.roots.countP (0 < ·) = 1 := by
  classical
  let R := negativeNodes p
  let q := ordinaryStep (-e) (M+e) p
  have hzero : (0 : ℝ) ∉ p.roots := fun h => (lt_irrefl 0) (hneg 0 h)
  have hbound (r : ℝ) (hr : r ∈ p.roots) : r < 1 := (hneg r hr).trans (by norm_num)
  have hR_eq : R = p.roots.toFinset := Finset.filter_eq_self.mpr (fun r hr => hneg r (Multiset.mem_toFinset.mp hr))
  have hR_card : R.card = p.natDegree := by
    rw [hR_eq, Multiset.toFinset_card_of_nodup hn, hs.natDegree_eq_card_roots]
  have hR : R.Nonempty := Finset.card_pos.mp (hR_card.symm ▸ hd)
  obtain ⟨W,hW,hvals⟩ := inner_negative_gap_witnesses hs hn hzero hc hbound (-e) (M+e)
    (by linarith) hb hR
  have hWneg (r : ℝ) (hr : r ∈ W) : r < 0 :=
    (hvals r hr).1.trans (Finset.mem_filter.mp (R.max'_mem hR)).2
  have hp0 := eval_pos_after_all_roots hs hc hneg
  have hp1 := eval_pos_after_all_roots hs hc hbound
  have hq0 : q.eval 0 < 0 := by
    simpa [q,ordinaryStep] using mul_neg_of_neg_of_pos (neg_lt_zero.mpr he) hp0
  have hq1 : 0 < q.eval 1 := by
    change 0 < (ordinaryStep (-e) (M+e) p).eval 1
    rw [ordinaryStep_eval_one, show -e+(M+e) = M by ring]
    exact mul_pos hM hp1
  obtain ⟨z,hz,hzroot⟩ := root_in_open_gap (by norm_num : (0 : ℝ) < 1) (mul_neg_of_neg_of_pos hq0 hq1)
  have hzW : z ∉ W := fun h => (not_lt_of_ge hz.1.le) (hWneg z h)
  let V := insert z W
  have hp := leadingCoeff_ne_zero.mp hc.ne'
  have hqdeg := (ordinaryStep_degree_and_lead (-e) (M+e) hp hb.ne').1
  have hq : q ≠ 0 := by intro h; rw [h,eval_zero] at hq1; linarith
  obtain ⟨hroots, hsplit⟩ := roots_eq_of_witnesses hq V (by
    intro r hr
    rcases Finset.mem_insert.mp hr with hr | hr
    · simpa [hr] using hzroot
    · exact (hvals r hr).2) (by
      change q.natDegree ≤ (insert z W).card
      rw [Finset.card_insert_of_notMem hzW, hW, hR_card]
      exact hqdeg.le)
  refine ⟨hsplit, hroots.symm ▸ V.nodup, ?_, ?_⟩
  · intro r hr
    change r ∈ q.roots at hr
    rw [hroots, Finset.mem_val] at hr
    rcases Finset.mem_insert.mp hr with hr | hr
    · rw [hr]
      exact ⟨hz.2, hz.1.ne'⟩
    · exact ⟨(hWneg r hr).trans (by norm_num), (hWneg r hr).ne⟩
  · have hWpos : W.filter (0 < ·) = ∅ := Finset.filter_eq_empty_iff.mpr
      (fun r hr => not_lt_of_ge (hWneg r hr).le)
    change q.roots.countP (0 < ·) = 1
    rw [Multiset.countP_eq_card_filter, hroots]
    change (V.filter (0 < ·)).card = 1
    simp [V, Finset.filter_insert, hz.1, hWpos]

/-- Two extra final-gap roots exhaust the inner degree in the odd case. -/
theorem inner_step_from_two_final_gaps {p : ℝ[X]} (hs : p.Splits) (hn : p.roots.Nodup)
    (hzero : (0 : ℝ) ∉ p.roots) (hc : 0 < p.leadingCoeff) (hbound : ∀ r ∈ p.roots, r < 1)
    (e M : ℝ) (he : 0 < e) (hb : (p.natDegree : ℝ) < M+e)
    (hR : (negativeNodes p).Nonempty) (hcard : (negativeNodes p).card+1 = p.natDegree)
    (hfinal : ∃ x y : ℝ, (negativeNodes p).max' hR < x ∧ x < y ∧ y < 0 ∧
      (ordinaryStep (-e) (M+e) p).eval x = 0 ∧ (ordinaryStep (-e) (M+e) p).eval y = 0) :
    let q := ordinaryStep (-e) (M+e) p
    q.Splits ∧ q.roots.Nodup ∧ ∀ r ∈ q.roots, r < 0 := by
  classical
  let q := ordinaryStep (-e) (M+e) p
  obtain ⟨x,y,hx,hxy,hy,hqx,hqy⟩ := hfinal
  obtain ⟨W,hW,hvals⟩ := inner_negative_gap_witnesses hs hn hzero hc hbound (-e) (M+e)
    (by linarith) hb hR
  have hxW : x ∉ W := fun h => (not_lt_of_ge hx.le) (hvals x h).1
  have hyW : y ∉ W := fun h => (not_lt_of_ge (hx.trans hxy).le) (hvals y h).1
  have hyV : y ∉ insert x W := fun h => (Finset.mem_insert.mp h).elim hxy.ne' hyW
  let V := insert y (insert x W)
  have hp := leadingCoeff_ne_zero.mp hc.ne'
  have hqdeg := (ordinaryStep_degree_and_lead (-e) (M+e) hp hb.ne').1
  have hq : q ≠ 0 := by
    intro h
    change q.natDegree = _ at hqdeg
    rw [h,natDegree_zero] at hqdeg
    omega
  obtain ⟨hroots, hsplit⟩ := roots_eq_of_witnesses hq V (by
    intro r hr
    rcases Finset.mem_insert.mp hr with hr | hr
    · simpa [hr] using hqy
    · rcases Finset.mem_insert.mp hr with hr | hr
      · simpa [hr] using hqx
      · exact (hvals r hr).2) (by
      change q.natDegree ≤ (insert y (insert x W)).card
      rw [Finset.card_insert_of_notMem hyV, Finset.card_insert_of_notMem hxW, hW, hcard]
      exact hqdeg.le)
  refine ⟨hsplit, hroots.symm ▸ V.nodup, ?_⟩
  intro r hr
  change r ∈ q.roots at hr
  rw [hroots, Finset.mem_val] at hr
  rcases Finset.mem_insert.mp hr with hr | hr
  · simpa [hr] using hy
  · rcases Finset.mem_insert.mp hr with hr | hr
    · simpa [hr] using hxy.trans hy
    · exact (hvals r hr).1.trans (hx.trans (hxy.trans hy))

/-- Join the two source operators once the inner polynomial has its simple root count. -/
theorem literal_outer_finishes (e : ℝ) (he : 0 < e) (m c : ℕ) :
    let p := inverse (2*m+1) (projective (-1-e) m)
    let M : ℝ := 3*((m+1 : ℕ) : ℝ)+1
    let q := ordinaryStep (-e) (M+e) p
    let r := inverse (2*(m+1)+1) (projective (-1-e) (m+1))
    q.Splits → q.roots.Nodup → (∀ z ∈ q.roots, z < 1 ∧ z ≠ 0) →
      q.roots.countP (0 < ·) = c →
        r.Splits ∧ r.roots.Nodup ∧ (∀ z ∈ r.roots, z < 1 ∧ z ≠ 0) ∧ r.roots.countP (0 < ·) = c := by
  dsimp only
  let p := inverse (2*m+1) (projective (-1-e) m)
  let M : ℝ := 3*((m+1 : ℕ) : ℝ)+1
  let q := ordinaryStep (-e) (M+e) p
  have hpdata := negative_source_degree_and_lead e he m
  change p.natDegree = 2*m+1 ∧ 0 < p.leadingCoeff at hpdata
  have hp : p ≠ 0 := leadingCoeff_ne_zero.mp hpdata.2.ne'
  have hb : (p.natDegree : ℝ) < M+e := by
    rw [hpdata.1]
    dsimp [M]
    push_cast
    linarith [show 0 ≤ (m : ℝ) by positivity]
  obtain ⟨hqd, hqc⟩ := ordinaryStep_degree_and_lead (-e) (M+e) hp hb.ne'
  change q.natDegree = _ at hqd
  change q.leadingCoeff = _ at hqc
  have hqpos : 0 < q.leadingCoeff := by rw [hqc]; exact mul_pos (sub_pos.mpr hb) hpdata.2
  have hqmargin : (q.natDegree : ℝ) < M := by
    rw [hqd, hpdata.1]
    dsimp [M]
    push_cast
    linarith [show 0 ≤ (m : ℝ) by positivity]
  intro hs hn hr hc
  have hq0 : (0 : ℝ) ∉ q.roots := fun h => (hr 0 h).2 rfl
  obtain ⟨hS,hN,hB,hC⟩ := outer_step_root_count hs hn hq0 hqpos (fun z hz => (hr z hz).1) M hqmargin
  have hstep : inverse (2*(m+1)+1) (projective (-1-e) (m+1)) = ordinaryStep 1 M q := by
    rw [source_reduced_succ]
    change ordinaryStep 1 M (ordinaryStep (1+(-1-e)) (3*((m+1 : ℕ) : ℝ)-(-1-e)) p) = _
    rw [show 1+(-1-e) = -e by ring,
      show 3*((m+1 : ℕ) : ℝ)-(-1-e) = M+e by dsimp [M]; ring]
  rw [hstep]
  exact ⟨hS,hN,hB,hC.trans hc⟩

theorem literal_simple_all_negative_successor (e : ℝ) (he : 0 < e) (m : ℕ) :
    let p := inverse (2*m+1) (projective (-1-e) m)
    let r := inverse (2*(m+1)+1) (projective (-1-e) (m+1))
    p.Splits → p.roots.Nodup → (∀ z ∈ p.roots, z < 0) →
      r.Splits ∧ r.roots.Nodup ∧ (∀ z ∈ r.roots, z < 1 ∧ z ≠ 0) ∧ r.roots.countP (0 < ·) = 1 := by
  dsimp only
  let p := inverse (2*m+1) (projective (-1-e) m)
  let M : ℝ := 3*((m+1 : ℕ) : ℝ)+1
  have ⟨hd, hc⟩ := negative_source_degree_and_lead e he m
  change p.natDegree = 2*m+1 at hd
  have hdpos : 0 < p.natDegree := by omega
  have hM : 0 < M := by dsimp [M]; positivity
  have hb : (p.natDegree : ℝ) < M+e := by
    rw [hd]
    dsimp [M]
    push_cast
    linarith [show 0 ≤ (m : ℝ) by positivity]
  intro hs hn hneg
  obtain ⟨hS,hN,hB,hC⟩ := inner_step_from_all_negative hs hn hc hneg hdpos e M he hM hb
  exact literal_outer_finishes e he m 1 hS hN hB hC

theorem literal_simple_two_gaps_successor (e : ℝ) (he : 0 < e) (m : ℕ) :
    let p := inverse (2*m+1) (projective (-1-e) m)
    let M : ℝ := 3*((m+1 : ℕ) : ℝ)+1
    let q := ordinaryStep (-e) (M+e) p
    let r := inverse (2*(m+1)+1) (projective (-1-e) (m+1))
    p.Splits → p.roots.Nodup → (∀ z ∈ p.roots, z < 1 ∧ z ≠ 0) →
    ∀ hR : (negativeNodes p).Nonempty, (negativeNodes p).card+1 = p.natDegree →
    (∃ x y : ℝ, (negativeNodes p).max' hR < x ∧ x < y ∧ y < 0 ∧ q.eval x = 0 ∧ q.eval y = 0) →
      r.Splits ∧ r.roots.Nodup ∧ ∀ z ∈ r.roots, z < 0 := by
  dsimp only
  let p := inverse (2*m+1) (projective (-1-e) m)
  let M : ℝ := 3*((m+1 : ℕ) : ℝ)+1
  let q := ordinaryStep (-e) (M+e) p
  have ⟨hd, hc⟩ := negative_source_degree_and_lead e he m
  change p.natDegree = 2*m+1 at hd
  have hb : (p.natDegree : ℝ) < M+e := by
    rw [hd]
    dsimp [M]
    push_cast
    linarith [show 0 ≤ (m : ℝ) by positivity]
  intro hs hn hbound hR hcard hfinal
  have hz : (0 : ℝ) ∉ p.roots := fun h => (hbound 0 h).2 rfl
  obtain ⟨hS,hN,hB⟩ := inner_step_from_two_final_gaps hs hn hz hc (fun z hz => (hbound z hz).1)
    e M he hb hR hcard hfinal
  have hC : q.roots.countP (0 < ·) = 0 :=
    Multiset.countP_eq_zero.mpr (fun z hz => not_lt_of_ge (hB z hz).le)
  obtain ⟨hrS, hrN, hrB, hrC⟩ := literal_outer_finishes e he m 0 hS hN
    (fun z hz => ⟨(hB z hz).trans (by norm_num), (hB z hz).ne⟩) hC
  refine ⟨hrS,hrN,fun z hz => ?_⟩
  exact lt_of_le_of_ne (le_of_not_gt (Multiset.countP_eq_zero.mp hrC z hz)) (hrB z hz).2

end JacobiNegativeGap
