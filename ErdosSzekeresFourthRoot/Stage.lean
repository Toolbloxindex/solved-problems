module

public import ErdosSzekeresFourthRoot.Trace

/-! The two moment bounds used at a stage of the recursion. -/

@[expose] public section
noncomputable section
namespace ES
open Real Finset
open scoped Classical

variable {χ n l e ε A h d H a B : ℕ} {T V : ℝ} {M : Mask} {s : Bits}
    {w v : Walk} {ok : Bits → Walk → Prop}

structure Stage (χ l e ε d h H B a : ℕ) (T V : ℝ) : Prop where
  large : 20 ≤ l
  wide : 2048*l^3 ≤ h
  width : e ≤ 12*h
  size : χ+e+1 ≤ 2^l
  cut : χ + (χ+e) + 2*(3*h-1) ≤ 2*(χ+e-d)+5
  pos : 0 < a
  le : a ≤ H
  step : 0 < B
  uniform : 160*(l:ℝ)^2*ε ≤ h
  low : (e:ℝ) ≤ T → e ≤ χ ∧ T ≤ B ∧ 13*B*d ≤ 6*χ*a ∧ 32*V ≤ B ∧ 10*(e+ε) ≤ B

def regularR (χ e A ε : ℕ) (T : ℝ) :=
  if (e:ℝ) ≤ T then 10*(χ:ℝ)*A else ((χ+e:ℕ):ℝ)*ε

def costR (χ l e A ε h : ℕ) (T : ℝ) := stageFee h l (regularR χ e A ε T)
def costU (χ l e ε h : ℕ) := stageFee h l (((χ+e:ℕ):ℝ)*ε)
def stepMult (m d H B a : ℕ) := penalty m d H B a * (Mask.family m d H B a).card

namespace Stage
variable (hs : Stage χ l e ε d h H B a T V)
include hs

theorem hpos : 0 < h :=
  lt_of_lt_of_le (Nat.mul_pos (by decide) (pow_pos (lt_of_lt_of_le (by decide) hs.large) _)) hs.wide

theorem small_error (hn : 0 < χ) : 4*ε+2 ≤ 2^l := by
  have he := hs.uniform
  have hl : (20:ℝ) ≤ l := by exact_mod_cast hs.large
  have h4 : 4*ε ≤ h := by
    have hh : (4:ℝ)*ε ≤ h :=
      (mul_le_mul_of_nonneg_right (by nlinarith : (4:ℝ) ≤ 160*(l:ℝ)^2)
        (Nat.cast_nonneg ε)).trans he
    exact_mod_cast hh
  have := hs.cut
  have := hs.size
  omega

theorem table (R : Trace χ n e A ε T V ok) :
    TableBound (χ+e) h l (R.regularTable h) (regularR χ e A ε T) := by
  unfold regularR
  split
  · rename_i he
    have hm := (hs.low he).1
    have hc := R.sparse.table_bound he (show χ+e ≤ 2*χ by omega) hs.hpos hs.width l ε
    intro k hk
    refine le_trans (sum_le_sum ?_) (hc k hk)
    intro j hj
    have hr := hs.hpos.trans_le (width_pos hs.hpos (k+1))
    have hj' : Node.right h (k,j) ≤ χ+e := by
      have := (Nat.le_div_iff_mul_le hr).mp (show j+1 ≤ (χ+e)/ES.width h (k+1) from mem_range.mp hj)
      rwa [add_mul,one_mul] at this
    simp [Trace.regularTable,he,hj']
  rename_i he
  have hu : R.regularTable h = fun _ => ε := by ext; simp [Trace.regularTable,he]
  rw [hu]
  exact table_uniform hs.hpos _ _ _

theorem reg_moment (hn : χ ≤ n) (R : Trace χ n e A ε T V ok) :
    Moment n (momentOrder l) l (costR χ l e A ε h T)
      (layerLog (χ+e) h l (R.regularTable h) R.mask) := by
  obtain ⟨dx,dy,he,hl⟩ := R.fits
  have hlen := R.length
  have hw := hs.width
  have hu (u) : 160*(l:ℝ)^2*R.regularTable h u ≤ h :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (R.reg_le _ _)) (by positivity)).trans hs.uniform
  have hc := layer_moment (hs.table R) (by unfold regularR; split <;> positivity)
    hl (show χ+e = n+(dx+dy) by omega) (by omega) hs.large hs.wide
    (le_refl (1:ℝ)) (by norm_num) hu
  simpa only [one_mul,costR] using hc

theorem all_moment (hn : χ ≤ n) (R : Trace χ n e A ε T V ok) :
    Moment n (momentOrder l) l (2*costU χ l e ε h)
      (fun s => 2 * layerLog (χ+e) h l (fun _ => ε) R.mask s) := by
  obtain ⟨dx,dy,he,hl⟩ := R.fits
  have hlen := R.length
  have hw := hs.width
  exact layer_moment (table_uniform hs.hpos _ _ _) (by positivity) hl
    (show χ+e = n+(dx+dy) by omega) (by omega) hs.large hs.wide
    (by norm_num) le_rfl (fun _ => hs.uniform)

end Stage

theorem layer_pos (m h l : ℕ) (D : Node → ℕ) (M : Mask) (s : Bits) :
    0 < layerCost h l l D (reference m M s) :=
  prod_pos fun _ _ => lt_of_lt_of_le zero_lt_one (factor_one _ _ _ _ _)

def ticket (n : ℕ) (V c : ℝ) (f g : Random) (s : Bits) :=
  c * exp (if Good n V s then f s else g s)

theorem ticket_step (m n h l : ℕ) (V c b : ℝ) (f g : Random) (R : Trace χ n e A ε T V ok)
    (s : Bits) :
    ticket n V (b*c)
      (fun s => f s + layerLog m h l (R.regularTable h) R.mask s)
      (fun s => g s + layerLog m h l (fun _ => ε) R.mask s) s =
    b * ticket n V c f g s * layerCost h l l (R.deviation h s) (reference m R.mask s) := by
  by_cases hs : Good n V s
  · have he : R.deviation h s = R.regularTable h := by ext; simp [Trace.deviation,hs]
    simp only [ticket,hs,ite_true,he,exp_add,layerLog,exp_log (layer_pos _ _ _ _ _ _)]
    ring
  have he : R.deviation h s = fun _ => ε := by ext; simp [Trace.deviation,hs]
  simp only [ticket,hs,ite_false,he,exp_add,layerLog,exp_log (layer_pos _ _ _ _ _ _)]
  ring

end ES
