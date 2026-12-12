module

public import ErdosSzekeresFourthRoot.Moments
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Charges for deterministic insertions and rare swings of fair signs. -/

@[expose] public section
noncomputable section
namespace ES
open Real Finset
open scoped Classical

variable {m n h l k r D d dx dy i j : ℕ} {p q : ℝ} {M : Mask} {s : Bits}

def reference (m : ℕ) (M : Mask) (s : Bits) := height m (M.lift (ones s))

def startAt (m r : ℕ) (M : Mask) (j : ℕ) := M.idx (min (j*r) m)
def inserted (m r : ℕ) (M : Mask) (j : ℕ) := M.total (min (j*r) m)

def excursion (m r h : ℕ) (M : Mask) (j : ℕ) (s : Bits) :=
  Swing (startAt m r M j) (startAt m r M (j+1)) (9*(h:ℝ)/20) s

theorem start_mono (hl : Mask.Legal m dx dy M) (r : ℕ) : Monotone (startAt m r M) :=
  fun _ _ he => hl.idx_mono (min_le_min_right _ (Nat.mul_le_mul_right _ he))

theorem ins_mono (hl : Mask.Legal m dx dy M) (r : ℕ) : Monotone (inserted m r M) :=
  fun _ _ he => hl.stair.mono (min_le_min_right _ (Nat.mul_le_mul_right _ he))

theorem excursion_tail (hl : Mask.Legal m dx dy M) (hn : m = n + (dx + dy))
    (hr : 0 < r) (hh : 0 < h) (j : ℕ) :
    mean n (fun s => flag (excursion m r h M j s)) ≤ 4 * exp (-((h:ℝ)^2 / (10*r))) := by
  let i := startAt m r M j
  let e := startAt m r M (j+1)
  have he : i ≤ e := start_mono hl _ (Nat.le_succ j)
  have hend : e ≤ n := (hl.idx_le (min_le_right _ m)).trans (by omega)
  have hw : e-i ≤ r := by
    have hu := ins_mono hl r (show j ≤ j+1 by omega)
    unfold inserted at hu
    have hu1 := hl.idx_eq (min ((j+1)*r) m)
    have hu2 := hl.idx_eq (min (j*r) m)
    unfold e i startAt
    rw [add_mul,one_mul] at hu hu1 ⊢
    omega
  have hc := (range_tail (by positivity : 0 < 9*(h:ℝ)/20)
    (show i + (e-i) ≤ n by omega) hr hw).trans (min_le_right _ _)
  rw [Nat.add_sub_of_le he] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
  apply neg_le_neg
  field_simp
  nlinarith [sq_nonneg (h:ℝ)]

theorem excursion_of_spread (hl : Mask.Legal m dx dy M) (hh : 0 < h)
    (hD : 400*D ≤ h) (hr : r = width h (k+1))
    (hc : h < 2 * spread h (k,j) (reference m M s) + 8*D)
    (hm : 32 * (inserted m r M (j+1) - inserted m r M j) < h) :
    excursion m r h M j s := by
  have hleft : Node.left h (k,j) = j*r := by rw [hr]; rfl
  have hright : Node.right h (k,j) = (j+1)*r := by
    rw [Node.right,hleft,add_mul,one_mul,hr]
  unfold spread osc at hc
  rw [hleft,hright] at hc
  have he : j*r ≤ (j+1)*r := by rw [add_mul,one_mul]; omega
  obtain ⟨z,hz,hval⟩ := exists_mem_eq_sup
    (Icc (j*r) ((j+1)*r) ×ˢ Icc (j*r) ((j+1)*r))
    ⟨(j*r,j*r),mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl,he⟩,mem_Icc.mpr ⟨le_rfl,he⟩⟩⟩
      (fun z => (reference m M s z.1 - reference m M s z.2).natAbs)
  rw [hval] at hc
  obtain ⟨hz1,hz2⟩ := mem_product.mp hz
  have hx : ∃ a b, j*r ≤ a ∧ a ≤ b ∧ b ≤ (j+1)*r ∧
      h < 2 * (reference m M s a - reference m M s b).natAbs + 8*D := by
    obtain ⟨_,_⟩ := mem_Icc.mp hz1
    obtain ⟨_,_⟩ := mem_Icc.mp hz2
    rcases le_total z.1 z.2 with he'|he'
    · exact ⟨z.1,z.2,by omega⟩
    exact ⟨z.2,z.1,by omega⟩
  obtain ⟨a,b,ha,hab,hb,hs⟩ := hx
  let A := min a m
  let B := min b m
  have h1 : min (j*r) m ≤ A := min_le_min_right _ ha
  have h2 : A ≤ B := min_le_min_right _ hab
  have h3 : B ≤ min ((j+1)*r) m := min_le_min_right _ hb
  refine ⟨M.idx A,M.idx B,hl.idx_mono h1,hl.idx_mono h2,hl.idx_mono h3,?_⟩
  have hdiff : 9*(h:ℤ) ≤ 20 * |(2*(ones s (M.idx B):ℤ) - M.idx B) -
      (2*(ones s (M.idx A):ℤ) - M.idx A)| := by
    have ht1 := hl.idx_eq A
    have ht2 := hl.idx_eq B
    have := hl.stair.mono h1
    have := hl.stair.mono h3
    have := hl.plus h2
    have := hl.minus h2
    unfold inserted at hm
    simp only [Mask.total] at *
    change h < 2 * ((2 * (↑(ones s (M.idx A) + M.pos A) : ℤ) - ↑A) -
      (2 * (↑(ones s (M.idx B) + M.pos B) : ℤ) - ↑B)).natAbs + 8 * D at hs
    rw [abs_eq_max_neg]
    omega
  unfold value
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<20),mul_comm _ (20:ℝ)]
  exact_mod_cast hdiff

def rate (h l k D : ℕ) : ℝ := if k = 0 then l else 20*(D:ℝ)/h
def tailProb (h r : ℕ) : ℝ := 4 * exp (-((h:ℝ)^2/(10*r)))
def rare (h l : ℕ) (q : ℝ) := 4 * exp (2*q*l - h/20)

def randomCost (m h l k D : ℕ) (p : ℝ) (M : Mask) (j : ℕ) (s : Bits) :=
  if excursion m (width h (k+1)) h M j s then p * rate h l k D else 0

def detCost (m h l k : ℕ) (p : ℝ) (M : Mask) (j : ℕ) :=
  let r := width h (k+1)
  p*l * (32 * ((inserted m r M (j+1) : ℝ) - inserted m r M j) / h +
    if j = m/r then 1 else 0)

def active (m h k D j : ℕ) := if j < m / width h (k+1) then D else 0

theorem node_bound (hl : Mask.Legal m dx dy M) (hh : 0 < h) (hl1 : 1 ≤ l)
    (hD : 400*D ≤ h) (hp : 0 ≤ p) (j k : ℕ) (s : Bits) :
    p * log (factor h l D (k,j) (reference m M s)) ≤ detCost m h l k p M j +
      randomCost m h l k (active m h k D j) p M j s := by
  let r := width h (k+1)
  have hr : 0 < r := hh.trans_le (width_pos hh (k+1))
  have hs : (inserted m r M j : ℝ) ≤ inserted m r M (j+1) := by
    exact_mod_cast ins_mono hl r (Nat.le_succ j)
  have hd : 0 ≤ detCost m h l k p M j := by
    unfold detCost
    dsimp
    have h' := sub_nonneg.mpr hs
    unfold r at h'
    split <;> positivity
  have h0 : ∀ D, 0 ≤ randomCost m h l k D p M j s := by
    intro D
    unfold randomCost rate
    split_ifs <;> positivity
  have hu : rate h l k D ≤ l := by
    unfold rate
    split
    · exact le_rfl
    refine le_trans ?_ (show (1:ℝ) ≤ l by exact_mod_cast hl1)
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show 20*D ≤ h by omega)
  by_cases hc : 2*spread h (k,j) (reference m M s) + 8*D ≤ h
  · rw [factor,ite_eq_left hc,log_one,mul_zero]
    exact add_nonneg hd (h0 _)
  have hle : log (factor h l D (k,j) (reference m M s)) ≤ rate h l k D := by
    rw [factor,ite_eq_right hc]
    simp only [rate]
    split
    · rw [log_pow]
      exact mul_le_of_le_one_right (by positivity) (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    rw [log_exp]
  apply le_trans (mul_le_mul_of_nonneg_left hle hp)
  by_cases hbig : h ≤ 32*(inserted m r M (j+1) - inserted m r M j)
  · have h1 : (1:ℝ) ≤ 32 * ((inserted m r M (j+1) : ℝ) - inserted m r M j) / h := by
      rw [le_div_iff₀ (by positivity),one_mul]
      have h' := Nat.cast_le (α := ℝ) |>.mpr hbig
      rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (ins_mono hl r (Nat.le_succ j))] at h'
      exact h'
    refine le_add_of_le_of_nonneg (le_trans (mul_le_mul_of_nonneg_left hu hp) ?_) (h0 _)
    apply le_mul_of_one_le_right (by positivity)
    exact le_add_of_le_of_nonneg h1 (by split <;> norm_num)
  have hx := excursion_of_spread hl hh hD (rfl : r = width h (k+1)) (lt_of_not_ge hc)
    (lt_of_not_ge hbig)
  by_cases hj : j < m/r
  · unfold active randomCost
    rw [ite_eq_left hj,ite_eq_left hx]
    exact le_add_of_nonneg_left hd
  have hj' : j = m/r := by
    by_contra he
    have hm : m ≤ j*r := (Nat.lt_mul_div_succ m hr).le.trans (by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
    have hm' : m ≤ (j+1)*r := hm.trans (Nat.mul_le_mul_right r (by omega))
    obtain ⟨a,b,ha,hab,hb,hval⟩ := hx
    unfold startAt at ha hb
    rw [min_eq_right hm] at ha
    rw [min_eq_right hm'] at hb
    rw [show a=b by omega,sub_self,abs_zero] at hval
    have hh' : (0:ℝ)<h := by positivity
    linarith
  refine le_add_of_le_of_nonneg (le_trans (mul_le_mul_of_nonneg_left hu hp) ?_) (h0 _)
  apply le_mul_of_one_le_right (by positivity)
  rw [ite_eq_left hj']
  exact le_add_of_nonneg_left (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs))
    (by positivity))

end ES
