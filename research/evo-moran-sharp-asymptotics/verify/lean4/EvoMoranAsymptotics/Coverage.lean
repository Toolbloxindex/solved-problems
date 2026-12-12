module

public import EvoMoranAsymptotics.Slow

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real

/-- A tangent inequality for the entropy term. It also covers a transition
to extinction, where the mass on the left vanishes. -/
lemma entropy_tangent {x y a b : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (ha : 0 < a) (hb : 0 < b) :
    (1 + log (a * x)) * y - a * x / b ≤ y * log (b * y) := by
  rcases hy.eq_or_lt with e|hy
  · rw [← e, mul_zero, zero_mul]
    exact sub_le_self _ (by positivity)
  have w := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (div_pos (mul_pos ha hx) (mul_pos hb hy))) hy.le
  rw [log_div (by positivity) (by positivity), sub_mul, sub_mul, div_mul_eq_mul_div,
    mul_div_mul_right _ _ hy.ne'] at w
  linarith

def missing (U S : State n) : ℝ := ((U \ S).card : ℝ)
def charge (U S : State n) (u : Fin n) : ℝ :=
  if u ∈ U \ S then 1 / missing U S else 0

lemma missing_nonneg (U S : State n) : 0 ≤ missing U S := Nat.cast_nonneg _

lemma charge_nonneg (U S : State n) (u : Fin n) : 0 ≤ charge U S u := by
  unfold charge
  split
  · exact div_nonneg zero_le_one (missing_nonneg _ _)
  · exact le_rfl

lemma missing_ratio (U S : State n) (v u : Fin n) :
    (missing U S + 1) / (missing U (copySite S v u) + 1) ≤ 1 + charge U S u := by
  let T := copySite S v u
  have sub : (U \ S).erase u ⊆ U \ T := by
    intro w hw
    obtain ⟨hne,hw'⟩ := mem_erase.mp hw
    simp only [mem_sdiff] at hw'
    simp [T,copySite,hw'.1,hne,hw'.2, apply_ite (fun s : State n => w ∈ s)]
  have pos : 0 < missing U T + 1 := by linarith [missing_nonneg U T]
  unfold charge
  split
  next hu =>
    have e : missing U S ≤ missing U T + 1 := by
      unfold missing
      exact_mod_cast (show (U \ S).card ≤ (U \ T).card + 1 by
        have := card_le_card sub
        rw [card_erase_of_mem hu] at this
        omega)
    have hpos : 0 < missing U S := by
      unfold missing
      exact_mod_cast card_pos.mpr (show (U \ S).Nonempty from ⟨_,hu⟩)
    calc
      _ ≤ (missing U S + 1) / missing U S :=
        div_le_div_of_nonneg_left (by positivity) hpos e
      _ = _ := by rw [add_div, div_self hpos.ne']
  next hu =>
    rw [add_zero, div_le_one pos]
    exact add_le_add
      (show missing U S ≤ missing U T by
        unfold missing
        rw [erase_eq_of_notMem hu] at sub
        exact_mod_cast card_le_card sub) le_rfl

lemma charge_sum {U : State n} {t : ℝ} (ht : 0 ≤ t) (hu : ∀ u ∈ U, theta G u ≤ t)
    (S : State n) : ∑ v, ∑ u, arrow G v u * charge U S u ≤ t := by
  rw [sum_comm]
  simp_rw [← sum_mul, charge, mul_ite, mul_zero]
  rw [← sum_filter]
  have e : univ.filter (fun u => u ∈ U \ S) = U \ S := by ext; simp
  rw [e]
  calc
    _ ≤ ∑ _u ∈ U \ S, t * (1 / missing U S) := by
      refine sum_le_sum fun u hm => mul_le_mul_of_nonneg_right (hu u (mem_sdiff.mp hm).1) ?_
      exact div_nonneg zero_le_one (missing_nonneg _ _)
    _ ≤ t := by
      rw [sum_const,nsmul_eq_mul]
      change missing U S * _ ≤ _
      rcases (missing_nonneg U S).eq_or_lt with h|h
      · rw [← h,zero_mul]
        exact ht
      · rw [mul_left_comm, mul_one_div_cancel h.ne',mul_one]

def entropy (G : Graph n) (r : ℝ) (U S : State n) : ℝ :=
  fixationProb G r S * log ((missing U S + 1) * fixationProb G r S)

lemma entropy_edge (h : Valid G) (hr : 1 < r) (U : State n) (hs : Interior S) (v u : Fin n) :
    let f := fixationProb G r
    let d := 1 + log ((missing U S + 1) * f S)
    d * (fit r S v * (f (copySite S v u) - f S)) - r * f S * charge U S u ≤
      fit r S v * (entropy G r U (copySite S v u) - entropy G r U S) := by
  let T := copySite S v u
  let f := fixationProb G r
  have hp := zero_lt_one.trans hr
  have hf : 0 < f S := fix_pos h hp (nonempty_iff_ne_empty.mpr hs.1)
  have h₁ := entropy_tangent hf (show 0 ≤ f T from fix_nonneg h hp T)
    (show 0 < missing U S + 1 by linarith [missing_nonneg U S])
    (show 0 < missing U T + 1 by linarith [missing_nonneg U T])
  have h₂ := mul_le_mul_of_nonneg_right (missing_ratio U S v u) hf.le
  rw [div_mul_eq_mul_div] at h₂
  have fl : fit r S v ≤ r := by unfold fit; split <;> first | exact hr.le | exact le_rfl
  have h₃ := mul_le_mul_of_nonneg_right fl (mul_nonneg hf.le (charge_nonneg U S u))
  dsimp only [entropy]
  unfold T f at *
  linarith only [mul_le_mul_of_nonneg_left h₁ (fit_pos hp S v).le,
    mul_le_mul_of_nonneg_left h₂ (fit_pos hp S v).le,h₃]

lemma entropy_gen (h : Valid G) (hr : 1 < r) {U : State n} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ u ∈ U, theta G u ≤ t) (hs : Interior S) :
    -(r * fixationProb G r S * t) ≤ gen G r S (entropy G r U) := by
  have hp := zero_lt_one.trans hr
  let d := 1 + log ((missing U S + 1) * fixationProb G r S)
  calc
    _ ≤ d * gen G r S (fixationProb G r) - r * fixationProb G r S *
        ∑ v, ∑ u, arrow G v u * charge U S u := by
      rw [fix_gen h hp hs,mul_zero,zero_sub]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (charge_sum ht hu S)
        (mul_nonneg hp.le (fix_nonneg h hp _)))
    _ ≤ _ := by
      unfold gen
      simp only [mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun v _ => sum_le_sum fun u _ => ?_
      rw [mul_left_comm d, mul_left_comm (r * _), ← mul_sub]
      exact mul_le_mul_of_nonneg_left (entropy_edge h hr U hs v u) (arrow_nonneg _ _ _)

end EvoMoranAsymptotics
