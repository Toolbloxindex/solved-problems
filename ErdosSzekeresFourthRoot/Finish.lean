module

public import ErdosSzekeresFourthRoot.Ladder

/-! From the final mask sum to the all-size logarithmic inequality. -/

@[expose] public section
noncomputable section
namespace ES
open Real

variable {χ l n e e₀ i : ℕ} {v b u r : ℝ} {P : Points}

theorem depth (hi : 2^i ≤ e^3) (he : e ≤ 2^l) : (i:ℝ) ≤ 3*l := by
  have hh := hi.trans (Nat.pow_le_pow_left he 3)
  rw [← pow_mul] at hh
  have hl := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  exact_mod_cast (show i ≤ 3*l by omega)

theorem final_cost (hb : Budget l e₀ e i v b u r) (hv : 0 < v) (hi : (i:ℝ) ≤ 3*l) :
    b ≤ 3600*(l:ℝ)^3 + 180*v ∧
    u ≤ exceptional v l ∧
    r ≤ 135000*(l:ℝ)^4 + e₀/2 := by
  obtain ⟨hb,hu,hr⟩ := hb
  have h0 : 0 ≤ scale e₀ e := sqrt_nonneg _
  refine ⟨?_,?_,?_⟩
  · have := (le_add_of_nonneg_right (by positivity)).trans hb
    linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (l:ℝ))]
  · have := (le_add_of_nonneg_right (by positivity)).trans hu
    unfold exceptional
    linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (l:ℝ)),sq_nonneg v,
      show 0 ≤ (l:ℝ)^3 by positivity]
  have := (le_add_of_nonneg_right (by positivity)).trans hr
  linarith [mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (l:ℝ)^3)]

theorem log_conversion (hp : P.Nonempty) (hb : 0 ≤ b)
    (hc : (P.card : ℝ) ≤ (2:ℝ)^r * ((2:ℝ)^n * (2*exp b))) :
    logb 2 (P.card : ℝ) ≤ r+n+1+3/2*b := by
  have hpos : (0:ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hp
  rw [logb_le_iff_le_rpow (by norm_num) hpos]
  apply hc.trans
  rw [add_assoc r,add_assoc r,Real.rpow_add (by norm_num),add_assoc,
    Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_add (by norm_num),Real.rpow_one]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)) (by positivity)
  rw [Real.rpow_def_of_pos (by norm_num),exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hb]

theorem large_log (G : Base χ l e₀ v) (hp : P.Nonempty)
    (hg : InGeneralPosition P) (hm : Limited P χ) :
    logb 2 (P.card : ℝ) ≤ (135000*(l:ℝ)^4 + e₀/2) + (χ+e₀:ℕ) + 1 +
      3/2*(3600*(l:ℝ)^3 + 180*v) := by
  obtain ⟨e,he,i,A,ε,b,u,r,C,hi,he',_,_,_,hb,hc,hcost,⟨acc⟩⟩ := reach_top G
  have hi' := depth hi he'
  obtain ⟨h1,h2,h3⟩ := final_cost hcost G.positive hi'
  have hl : (20:ℝ) ≤ l := by exact_mod_cast G.large
  have hQ : (i:ℝ)*l ≤ momentOrder l := by
    unfold momentOrder
    nlinarith
  have hn : χ+e₀+1 ≤ 2^l := by have := G.size; have := G.below; omega
  have hV : (l:ℝ)+1 ≤ exceptional v l := by
    unfold exceptional
    have := pow_le_pow_right₀ (show (1:ℝ) ≤ l by linarith) (show 1 ≤ 3 by decide)
    linarith [sq_nonneg v]
  obtain ⟨c,ho⟩ := shear P
  have ht := initial ho hg hm
  let y := rank c (-1) P
  have hu : Valid c (-1) P (e+1) y :=
    ⟨fun p hp t => (ht.cup.bound p hp t).trans (by omega),ht.cup.anti,ht.cup.grow⟩
  have hh : χ-1+(e+1) = χ+e := by have := G.chi; omega
  have hf := acc.finish G.lpos hQ hn hV hb h2 c P _ _ _ _ ho hg hm ⟨ht.cap,hu⟩ hh (by simp)
  have hc' := hf.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  linarith [log_conversion hp hb hc']

theorem large_index (h : 4*χ ≤ 2^l) (he : excess v l < χ-2) : 20 ≤ l := by
  unfold excess at he
  by_contra! hsmall
  have h2 : 2 ≤ l := by
    by_contra! hs
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show l ≤ 1 by omega)
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show l ≤ 19 by omega)
  have := Nat.pow_le_pow_left h2 3
  omega

theorem log_bound (hp : P.Nonempty) (hg : InGeneralPosition P) (hχ : 1 ≤ χ)
    (hm : Limited P χ) : Real.logb 2 (P.card : ℝ) ≤ bound χ := by
  let v := (χ:ℝ)^((1:ℝ)/4)
  let l := ⌈Real.logb 2 (4*(χ:ℝ))⌉₊
  have h0 : (0:ℝ) < χ := by positivity
  have hv : 0 < v := by unfold v; positivity
  have h4 : v^4 = χ := by
    unfold v
    rw [← Real.rpow_mul_natCast h0.le]
    norm_num
  have hl : 4*χ ≤ 2^l := by
    have h := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
      (by positivity : (0:ℝ) < 4*χ)).mp (Nat.le_ceil (Real.logb 2 (4*(χ:ℝ))))
    rw [Real.rpow_natCast] at h
    change 4*(χ:ℝ) ≤ (2:ℝ)^l at h
    exact_mod_cast h
  have hl1 : 1 ≤ l := by
    by_contra! h
    rw [show l = 0 by omega,pow_zero] at hl
    omega
  have h3 : 1 ≤ (l:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hl1)
  have h5 : (l:ℝ)^3 ≤ (l:ℝ)^4 := pow_le_pow_right₀ (by exact_mod_cast hl1) (by decide)
  have hu : (excess v l:ℝ) ≤ 600*v+1+32768*(l:ℝ)^3 := by
    unfold excess
    push_cast
    exact add_le_add (Nat.ceil_lt_add_one (by positivity)).le le_rfl
  by_cases he : excess v l < χ-2
  · have G : Base χ l (excess v l) v := by
      refine ⟨large_index hl he,hv,h4,hl,by unfold excess; omega,?_,he⟩
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
    have h20 : 20 * (l:ℝ)^3 ≤ (l:ℝ)^4 := by
      rw [pow_succ _ 3,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast G.large) (by positivity)
    apply (large_log G hp hg hm).trans
    rw [Nat.cast_add]
    change _ ≤ (χ:ℝ) + 1200*v + 170000*(l:ℝ)^4
    linarith
  apply small_log hp hg hm
  have hs : (χ:ℝ) ≤ (excess v l:ℝ) + 2 := by
    exact_mod_cast (show χ ≤ excess v l + 2 by omega)
  change _ ≤ 2+1200*v+170000*(l:ℝ)^4
  linarith

end ES
