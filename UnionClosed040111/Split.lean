module

public import UnionClosed040111.Scalar
public import UnionClosed040111.Grid

@[expose] public section

namespace UnionClosed040111
open Finset Real Cert
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

def coin (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : Dist Bool where
  p b := if b then x else 1-x
  nonneg b := by split; exact hx.1; exact sub_nonneg.mpr hx.2
  sum_eq_one := by rw [Fintype.sum_bool]; simp

def labels := coin (4/5) (by constructor <;> norm_num)

abbrev State := Option Bool

/-- A present union can have one omitted arm (some b), or neither (none). -/
def splitLaw (r d : Dist Bool) : Dist State where
  p
    | none => r.p false
    | some b => r.p true * d.p b
  nonneg i := by
    cases i
    · exact r.nonneg _
    · exact mul_nonneg (r.nonneg _) (d.nonneg _)
  sum_eq_one := by
    rw [Fintype.sum_option]
    change r.p false + ∑ b, r.p true*d.p b = 1
    rw [← mul_sum,d.sum_eq_one,mul_one,bool_complement]
    ring

lemma split_ac {r s d f : Dist Bool} (hr : AbsCont r s) (hd : AbsCont d f) :
    AbsCont (splitLaw r d) (splitLaw s f) := by
  rintro (_|b) h
  · exact hr false h
  · change 0 < r.p true * d.p b at h
    exact mul_pos (hr _ (pos_of_mul_pos_left h (d.nonneg _)))
      (hd _ (pos_of_mul_pos_right h (r.nonneg _)))

lemma split_kl {r s d f : Dist Bool} (hr : AbsCont r s) (hd : AbsCont d f) :
    kl (splitLaw r d) (splitLaw s f) = kl r s + r.p true * kl d f := by
  have he (b : Bool) : r.p true*d.p b*log (r.p true*d.p b/(s.p true*f.p b)) =
      r.p true*log (r.p true/s.p true)*d.p b +
      r.p true*(d.p b*log (d.p b/f.p b)) := by
    rcases (r.nonneg true).eq_or_lt with h|h
    · simp [← h]
    rcases (d.nonneg b).eq_or_lt with h'|h'
    · simp [← h']
    rw [mul_div_mul_comm,log_mul (div_ne_zero h.ne' (hr true h).ne')
      (div_ne_zero h'.ne' (hd b h').ne')]
    ring
  unfold kl avg
  rw [Fintype.sum_option]
  simp only [splitLaw,he,sum_add_distrib,← mul_sum,d.sum_eq_one]
  rw [Fintype.sum_bool,Fintype.sum_bool]
  ring

namespace Cert

def ratio (u w x : ℕ) := if w = 0 then x/(N:ℝ) else u/(w:ℝ)

lemma ratio_mem {u w : ℕ} (h : u ≤ w) : (u:ℝ)/w ∈ Set.Icc (0:ℝ) 1 := by
  rcases Nat.eq_zero_or_pos w with rfl|hw
  · simp
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast h)⟩

def actualCoin (u w x : ℕ) (hu : u ≤ w) (hx : x ≤ N) : Dist Bool :=
  coin (ratio u w x) (by unfold ratio; split; exact ratio_mem hx; exact ratio_mem hu)
def refCoin (x : ℕ) (hx : x ≤ N) : Dist Bool := coin (x/(N:ℝ)) (ratio_mem hx)

lemma ratio_mul {u w x : ℕ} (h : u ≤ w) : (w:ℝ)*ratio u w x = u := by
  unfold ratio
  split
  · rename_i he
    rw [he,show u = 0 by omega]
    simp
  · exact mul_div_cancel₀ _ (by positivity)

lemma ratio_true {u w x : ℕ} (hu : u ≤ w) (hx : x ≤ N) :
    (w:ℝ)*(actualCoin u w x hu hx).p true = u := ratio_mul hu

lemma ratio_false {u w x : ℕ} (hu : u ≤ w) (hx : x ≤ N) :
    (w:ℝ)*(actualCoin u w x hu hx).p false = ↑(w-u) := by
  rw [bool_complement,mul_sub,mul_one,ratio_true,Nat.cast_sub hu]

lemma coin_ac {u w x : ℕ} (hu : u ≤ w) (hx : x ≤ N) (ha : admissible u w x = true) :
    AbsCont (actualCoin u w x hu hx) (refCoin x hx) := by
  by_cases hw : w = 0
  · simp only [actualCoin,ratio,ite_eq_left hw,refCoin]
    exact fun _ h => h
  simp only [admissible,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.blt_eq] at ha
  have hn : (0:ℝ) < N := by exact_mod_cast N_pos
  intro b hb
  have hh := mul_pos (show (0:ℝ) < w by positivity) hb
  cases b
  · rw [ratio_false,Nat.cast_pos] at hh
    change 0 < 1-x/(N:ℝ)
    exact sub_pos.mpr ((div_lt_one hn).mpr (by exact_mod_cast (show x < N by omega)))
  · rw [ratio_true,Nat.cast_pos] at hh
    exact div_pos (by exact_mod_cast (show 0 < x by omega)) hn

lemma coin_kl {u w x : ℕ} (hu : u ≤ w) (hx : x ≤ N) :
    (w:ℝ)*kl (actualCoin u w x hu hx) (refCoin x hx) = countKL u w x := by
  rcases Nat.eq_zero_or_pos w with hw|hw
  · subst w
    simp [countKL,show u = 0 by omega]
  have hn : (N:ℝ) ≠ 0 := by norm_num [N]
  have h1 : (actualCoin u w x hu hx).p true = u/(w:ℝ) := by
    change ratio u w x = _
    rw [ratio,ite_eq_right hw.ne']
  have h2 : (actualCoin u w x hu hx).p false = (↑(w-u):ℝ)/w := by
    rw [bool_complement,h1,Nat.cast_sub hu,sub_div,div_self (by positivity)]
  have h3 : (refCoin x hx).p false = (↑(N-x):ℝ)/N := by
    rw [bool_complement,Nat.cast_sub hx,sub_div,div_self hn]
    rfl
  rw [kl,avg,Fintype.sum_bool,mul_add,← mul_assoc,ratio_true,← mul_assoc,ratio_false,h1,h2,h3]
  rfl

end Cert
end
end UnionClosed040111
