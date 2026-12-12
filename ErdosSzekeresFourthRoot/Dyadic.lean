module

public import ErdosSzekeresFourthRoot.Layer

/-! Summing over the interval lengths by telescoping. -/

@[expose] public section
noncomputable section
namespace ES
open Real Finset
open scoped Classical

variable {m n h l k r D d dx dy i j K : ℕ} {p q : ℝ} {M : Mask} {s : Bits}

theorem tail_nn (h r : ℕ) : 0 ≤ tailProb h r := by unfold tailProb; positivity

theorem tail_four (h r : ℕ) : tailProb h r ≤ 4 := by
  unfold tailProb
  apply mul_le_of_le_one_right (by norm_num)
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem dyadic (hh : 0 < h) (K : ℕ) :
    ∑ k ∈ range K, tailProb h (width h (k+1)) / width h (k+1) ≤ 80 / (h:ℝ)^2 := by
  let z := fun k : ℕ => (h:ℝ)^2 / (10*width h (k+1))
  let F := fun k => exp (-z k)
  have he (k : ℕ) : tailProb h (width h (k+1)) / width h (k+1) ≤
      80/(h:ℝ)^2 * (F (k+1) - F k) := by
    have hw := hh.trans_le (width_pos hh (k+1))
    have hz : z (k+1) = z k / 2 := by
      unfold z
      rw [width_succ h (k+1),Nat.cast_add]
      field_simp
      ring
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (z k / 2)) (exp_pos (-z k)).le
    rw [← exp_add,show z k/2 + -z k = -z (k+1) by rw [hz]; ring] at ht
    calc
      _ = 80/(h:ℝ)^2 * ((z k/2) * exp (-z k)) := by
        unfold tailProb z
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold F; linarith) (by positivity)
  refine (sum_le_sum (s := range K) (fun k _ => he k)).trans ?_
  rw [← mul_sum,sum_range_sub]
  apply mul_le_of_le_one_right (by positivity)
  have h1 : F K ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold z; positivity))
  exact (sub_le_self _ (exp_pos _).le).trans h1

def momentOrder (l : ℕ) : ℝ := 3 * (l:ℝ)^2

theorem rare_bound (hl : 20 ≤ l) (hh : 2048*l^3 ≤ h) :
    (2:ℝ)^l * rare h l (momentOrder l) ≤ 1 := by
  have hl' : (20:ℝ) ≤ l := by exact_mod_cast hl
  have hh' : 2048*(l:ℝ)^3 ≤ h := by exact_mod_cast hh
  have hu : (2:ℝ)^l ≤ exp l := by
    rw [← mul_one (l:ℝ), exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le l
  have h4 : 4 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_two]
  unfold rare momentOrder
  apply le_trans (mul_le_mul hu (mul_le_mul_of_nonneg_right h4 (exp_pos _).le)
    (by positivity) (exp_pos _).le)
  rw [← exp_add,← exp_add,exp_le_one_iff]
  have h3 := pow_le_pow_right₀ (show (1:ℝ) ≤ l by linarith) (show 1 ≤ 3 by decide)
  linarith

def TableBound (m h l : ℕ) (D : Node → ℕ) (R : ℝ) :=
  ∀ k < l, ∑ j ∈ range (m / width h (k+1)), (D (k,j) : ℝ) ≤
    R / width h (k+1) + 24*h

theorem active_sum (m h k N : ℕ) (D : Node → ℕ) :
    ∑ j ∈ range N, (active m h k (D (k,j)) j : ℝ) ≤
    ∑ j ∈ range (m / width h (k+1)), (D (k,j) : ℝ) := by
  simp only [active,Nat.cast_ite,Nat.cast_zero,← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact mem_range.mpr (mem_filter.mp hj).2
  intros
  positivity

theorem scale_sum {R : ℝ} {D : Node → ℕ} (ht : TableBound m h l D R)
    (hl : 20 ≤ l) (hh : 2048*l^3 ≤ h) (hp : 1 ≤ p) (hk : k < l) :
    ∑ j ∈ range (2^l), (rare h l (momentOrder l) + 40*p*active m h k (D (k,j)) j/h *
        tailProb h (width h (k+1))) ≤
      p * 3841 + (40*p*R/h) * (tailProb h (width h (k+1)) / width h (k+1)) := by
  have hp0 : 0 ≤ p := by linarith
  have hh0 : 0 < h := lt_of_lt_of_le (by have : 0 < l := Nat.lt_of_lt_of_le (by decide) hl; positivity) hh
  have hr := hh0.trans_le (width_pos hh0 (k+1))
  let T := tailProb h (width h (k+1))
  have hn : 0 ≤ T := tail_nn _ _
  have hx : ∑ j ∈ range (2^l), 40*p*active m h k (D (k,j)) j/h*T =
      (40*p/h*T) * ∑ j ∈ range (2^l), (active m h k (D (k,j)) j : ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_pow,Nat.cast_ofNat,hx]
  have hu := (active_sum m h k (2^l) D).trans (ht k hk)
  refine (add_le_add (rare_bound hl hh) (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 40*p/h*T))).trans ?_
  rw [mul_add]
  have he : 40*p/h*T * (R / width h (k+1)) =
      40*p*R/h * (T / width h (k+1)) := by ring
  have he' : 40*p/h*T * (24*h) = 960*p*T := by field_simp; ring
  rw [he,he']
  have ht4 : T ≤ 4 := tail_four _ _
  change _ ≤ p*3841 + (40*p*R/h) * (T / width h (k+1))
  nlinarith

theorem scale_bound {R : ℝ} {D : Node → ℕ} (ht : TableBound m h l D R)
    (hleg : Mask.Legal m dx dy M) (hn : m = n + (dx+dy)) (hd : dx+dy ≤ 12*h)
    (hl : 20 ≤ l) (hh : 2048*l^3 ≤ h) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (he : ∀ u, 160*(l:ℝ)^2*D u ≤ h) (hk : k < l) :
    Moment n (momentOrder l) 1
      (p*l*385 + (p*3841 + (40*p*R/h) * (tailProb h (width h (k+1)) / width h (k+1))))
      (fun s => ∑ j ∈ range (2^l), p * log (factor h l (D (k,j)) (k,j) (reference m M s))) := by
  have hl0 : 0 < l := by omega
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hp0 : 0 ≤ p := by linarith
  have hl' : (20:ℝ) ≤ l := by exact_mod_cast hl
  have hq : 1 ≤ momentOrder l := by unfold momentOrder; nlinarith
  have hD (j : ℕ) : 40 * momentOrder l * active m h k (D (k,j)) j ≤ h := by
    have := he (k,j)
    unfold active momentOrder
    split
    · nlinarith [mul_nonneg (sq_nonneg (l:ℝ)) (Nat.cast_nonneg (α := ℝ) (D (k,j)))]
    simp
  have hc := scale_moment hleg hn hh0 hq hp0 hp' _ hD k l (2^l)
  have hc' := (Moment.const n (momentOrder l) (∑ j ∈ range (2^l), detCost m h l k p M j)).add hc
  rw [zero_add] at hc'
  refine hc'.mono (zero_le_one.trans hq)
    (add_le_add (det_sum hleg hh0 hd hp0 k l _) (scale_sum ht hl hh hp hk)) ?_
  intro s _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  apply node_bound hleg hh0 (by omega) _ hp0
  have hx := he (k,j)
  have h400 : (400:ℝ) * D (k,j) ≤ h := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hx
    nlinarith
  exact_mod_cast h400

def layerLog (m h l : ℕ) (D : Node → ℕ) (M : Mask) (s : Bits) :=
  log (layerCost h l l D (reference m M s))

def stageFee (h l : ℕ) (R : ℝ) := 600 * (l:ℝ)^2 + 3200*R/(h:ℝ)^3

theorem layer_moment {R : ℝ} {D : Node → ℕ} (ht : TableBound m h l D R) (hR : 0 ≤ R)
    (hleg : Mask.Legal m dx dy M) (hn : m = n + (dx+dy)) (hd : dx+dy ≤ 12*h)
    (hl : 20 ≤ l) (hh : 2048*l^3 ≤ h) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (he : ∀ u, 160*(l:ℝ)^2*D u ≤ h) :
    Moment n (momentOrder l) l (p * stageFee h l R)
      (fun s => p * layerLog m h l D M s) := by
  have hl0 : 0 < l := by omega
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hp0 : 0 ≤ p := by linarith
  have hl' : (20:ℝ) ≤ l := by exact_mod_cast hl
  let f := fun k s => ∑ j ∈ range (2^l), p * log (factor h l (D (k,j)) (k,j) (reference m M s))
  let B := fun k => p*l*385 + (p*3841 + (40*p*R/h) *
    (tailProb h (width h (k+1)) / width h (k+1)))
  have ht' := Moment.sum (range l) (fun _ => 1) B f
    (fun _ hk => scale_bound ht hleg hn hd hl hh hp hp' he (mem_range.mp hk))
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at ht'
  refine ht'.mono (by unfold momentOrder; positivity) ?_ ?_
  · unfold B stageFee
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_range,
      nsmul_eq_mul,nsmul_eq_mul,← mul_sum]
    have hu := mul_le_mul_of_nonneg_left (dyadic hh0 l) (by positivity : 0 ≤ 40*p*R/h)
    have h1 : 40*p*R/h * (80 / (h:ℝ)^2) = p * (3200*R/(h:ℝ)^3) := by
      field_simp
      ring
    rw [h1] at hu
    have h2 : (l:ℝ) * 385 + 3841 ≤ 600*l := by linarith
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ p*l by positivity)]
  intro s _
  unfold layerLog layerCost nodes f
  rw [log_prod (fun _ _ => (lt_of_lt_of_le zero_lt_one (factor_one _ _ _ _ _)).ne'),
    sum_product,mul_sum]
  exact (sum_congr rfl fun _ _ => mul_sum _ _ _).le

end ES
