module

public import ErdosSzekeresFourthRoot.Profile

/-! The exceptional words and the transfer of balance across insertions. -/

@[expose] public section
noncomputable section
namespace ES
open Real Finset
open scoped Classical

variable {m n h l k r D dx dy i j K e d χ B a H ε : ℕ} {M N : Mask}
    {s : Bits} {V : ℝ} {w : Walk}

def bad (V : ℝ) (i j : ℕ) (s : Bits) :=
  i ≤ j ∧ 32*V ≤ (↑(j-i : ℕ) : ℝ) ∧ Swing i j ((↑(j-i : ℕ) : ℝ)/2) s

def Good (n : ℕ) (V : ℝ) (s : Bits) := ∀ i ≤ n, ∀ j ≤ n, ¬bad V i j s

theorem bad_prob (hV : 0 < V) (hj : j ≤ n) :
    mean n (fun s => flag (bad V i j s)) ≤ 4 * exp (-4*V) := by
  by_cases h : i ≤ j ∧ 32*V ≤ (↑(j-i : ℕ) : ℝ)
  · have hh : 0 < (↑(j-i : ℕ) : ℝ) := by linarith [h.2]
    have he := (range_tail (half_pos hh) (show i + (j-i) ≤ n by omega)
      (Nat.cast_pos.mp hh) le_rfl).trans (min_le_right _ _)
    rw [Nat.add_sub_of_le h.1] at he
    simp only [bad,h.1,h.2,true_and]
    apply he.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    rw [show -(((↑(j-i : ℕ) : ℝ) / 2)^2 / (2 * ↑(j-i : ℕ))) =
      -(↑(j-i : ℕ) : ℝ)/8 by field_simp; ring]
    linarith [h.2]
  have hz (s) : ¬bad V i j s := fun h' => h ⟨h'.1,h'.2.1⟩
  simp only [flag,hz,ite_false,mean_const]
  positivity

theorem bad_union (hV : (l:ℝ) + 1 ≤ V) (hn : n+1 ≤ 2^l) :
    mean n (fun s => flag (¬Good n V s)) ≤ exp (-2*V) := by
  let I := range (n+1) ×ˢ range (n+1)
  have hh : ∀ s ∈ Words n, flag (¬Good n V s) ≤ ∑ z ∈ I, flag (bad V z.1 z.2 s) := by
    intro s _
    by_cases h : Good n V s
    · simp only [h,not_true_eq_false,flag,ite_false]
      exact sum_nonneg fun _ _ => by split <;> norm_num
    have hu := h
    unfold Good at hu
    push Not at hu
    obtain ⟨i,hi,j,hj,hb⟩ := hu
    have he : (i,j) ∈ I := mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr
      (by dsimp;omega)⟩
    exact le_trans (by simp [flag,h,hb]) (single_le_sum
      (f := fun z : ℕ × ℕ => flag (bad V z.1 z.2 s)) (fun _ _ => flag_nn _) he)
  have h0 : 0 < V := by linarith [Nat.cast_nonneg (α := ℝ) l]
  refine (mean_mono hh).trans ?_
  rw [mean_sum n I (fun z s => flag (bad V z.1 z.2 s))]
  refine (sum_le_sum (s := I) (fun z hz => bad_prob (i := z.1) h0
    (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hz).2)))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have he : ((n+1:ℕ) : ℝ) ≤ exp l := by
    refine le_trans (by exact_mod_cast hn : ((n+1:ℕ):ℝ) ≤ 2^l) ?_
    rw [← mul_one (l:ℝ),exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
  have h4 : 4 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_two]
  simp only [I,card_product,card_range,Nat.cast_mul]
  refine (mul_le_mul (mul_self_le_mul_self (by positivity) he)
    (mul_le_mul_of_nonneg_right h4 (exp_pos _).le) (by positivity) (by positivity)).trans ?_
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith

theorem Good.interval (hs : Good n V s) (hij : i ≤ j) (hj : j ≤ n)
    (hv : 32*V ≤ (↑(j-i : ℕ) : ℝ)) :
    4*ones s i+j ≤ 4*ones s j+i ∧ 4*ones s j+3*i ≤ 4*ones s i+3*j := by
  have he : |value s j - value s i| < (↑(j-i : ℕ) : ℝ)/2 :=
    lt_of_not_ge (fun h => hs i (hij.trans hj) j hj
      ⟨hij,hv,i,j,le_rfl,hij,le_rfl,h⟩)
  rw [Nat.cast_sub hij,abs_lt,value,value] at he
  constructor
  · exact_mod_cast (show 4*(ones s i:ℝ)+j ≤ 4*(ones s j:ℝ)+i by linarith)
  exact_mod_cast (show 4*(ones s j:ℝ)+3*i ≤ 4*(ones s i:ℝ)+3*j by linarith)

theorem Good.regular (hs : Good n V s) (hM : M.Fits m d) (hm : m = n+d)
    (hB : 32*V ≤ B) (he : 10*(d+ε) ≤ B)
    (hc : ∀ t ≤ m, Close ε (w t) (M.lift (ones s) t)) : Regular m B w := by
  obtain ⟨dx,dy,rfl,hl⟩ := hM
  intro i j hij hj
  have hi : i ≤ j := by omega
  have ht1 := hl.idx_eq i
  have ht2 := hl.idx_eq j
  have hu := (hl.plus hj).trans_eq hl.endP
  have hv := (hl.minus hj).trans_eq hl.endN
  have hm1 := hl.plus hi
  have hm2 := hl.minus hi
  unfold Mask.total at ht1 ht2
  have hg := hs.interval (hl.idx_mono hi) ((hl.idx_le hj).trans (by omega))
    (hB.trans (by exact_mod_cast (show B ≤ M.idx j - M.idx i by omega)))
  have hc1 := hc i (hi.trans hj)
  have hc2 := hc j hj
  unfold Close Mask.lift at hc1 hc2
  omega

theorem combine_means {f g : Random} (hn : n+1 ≤ 2^l) (hl : (l:ℝ)+1 ≤ V)
    {b : ℝ} (hb : 0 ≤ b) (hf : mean n (fun s => exp (f s)) ≤ exp b)
    (hg : mean n (fun s => exp (2*g s)) ≤ exp (2*V)) :
    mean n (fun s => exp (if Good n V s then f s else g s)) ≤ 2*exp b := by
  let B := fun s => flag (¬Good n V s)
  let R := fun s => exp (g s)
  have he : mean n (fun s => B s * R s) ≤ 1 := by
    have hc := mean_Cauchy n B R
    have h1 : (fun s => B s ^ 2) = B := by funext s; unfold B flag; split <;> norm_num
    have h2 : (fun s => R s ^ 2) = fun s => exp (2*g s) := by
      funext s
      unfold R
      rw [two_mul,exp_add,sq]
    rw [h1,h2] at hc
    have h0 : 0 ≤ mean n (fun s => exp (2*g s)) := by
      exact div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)
    have hh := hc.trans (mul_le_mul (bad_union hl hn) hg h0 (exp_pos _).le)
    rw [← exp_add,show -2*V + 2*V = 0 by ring,exp_zero] at hh
    nlinarith
  have hh (s) : exp (if Good n V s then f s else g s) ≤ exp (f s) + B s * R s := by
    by_cases h : Good n V s <;> simp [h,B,R,flag,(exp_pos _).le]
  refine (mean_mono (fun s _ => hh s)).trans ?_
  rw [mean_add]
  linarith [one_le_exp_iff.mpr hb]

end ES
