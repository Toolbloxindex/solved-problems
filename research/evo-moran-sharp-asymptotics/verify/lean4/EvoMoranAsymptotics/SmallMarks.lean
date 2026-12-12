module

public import EvoMoranAsymptotics.Collision

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

variable {p : Marks n → ℝ} {N : ℝ}

def smallHit (N : ℝ) (A : Marks n) (v : Fin n) : ℝ :=
  if A.val.card ≤ N then hit A {v} else 0
def marginal (p : Marks n → ℝ) (N : ℝ) (v : Fin n) :=
  ∑ A, p A * smallHit N A v

lemma cover (hn : 0 < N) (A : Marks n) (S : State n) :
    hit A S ≤ (∑ v ∈ S, smallHit N A v) + A.val.card / N := by
  have pos : 0 ≤ (A.val.card : ℝ) / N := by positivity
  have nn (v : Fin n) : 0 ≤ smallHit N A v := by
    unfold smallHit
    rw [hit_singleton]
    split_ifs <;> norm_num
  by_cases e : (A.val.card : ℝ) ≤ N
  · apply le_add_of_le_of_nonneg _ pos
    unfold hit
    split
    next hv =>
      obtain ⟨v,hv,hs⟩ := hv
      apply le_trans _ (single_le_sum (f := smallHit N A) (fun w _ => nn w) hs)
      simp [smallHit,e,hit_singleton,hv]
    · exact sum_nonneg fun v _ => nn v
  · apply le_add_of_nonneg_of_le (sum_nonneg fun v _ => nn v)
    apply le_trans _ ((one_le_div hn).mpr (not_le.mp e).le)
    unfold hit
    split <;> simp

lemma marginal_cover (h : Valid G) (hr : 1 ≤ r)
    (hp : (ancestorRates h hr).IsStationary p) (hn : 0 < N) (S : State n) :
    fixationProb G r S ≤ (∑ v ∈ S, marginal p N v) + n * rho G r / N := by
  have hf := fixation_of_stationary h hr hp
  have eq : n * rho G r = ∑ A, p A * A.val.card := by
    rw [scale_rho h]
    simp_rw [hf]
    rw [sum_comm]
    simp_rw [← mul_sum,hit_sum]
  have z := sum_le_sum (s := univ) (fun A _ =>
    mul_le_mul_of_nonneg_left (cover hn A S) (hp.1 A))
  rw [hf,eq]
  unfold marginal
  rw [sum_comm (s := S),div_eq_mul_inv,sum_mul]
  simpa only [mul_add,mul_sum,div_eq_mul_inv,← mul_assoc,sum_add_distrib] using z

lemma subset_weight (h : Valid G) (hs : 1 ≤ phi G S) :
    ∃ T ⊆ S, 1 ≤ phi G T ∧ phi G T ≤ 2 := by
  let z := S.powerset.filter fun T => 1 ≤ phi G T
  have mem : S ∈ z := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hs⟩
  obtain ⟨T,ht,m⟩ := z.exists_min_image card ⟨_,mem⟩
  obtain ⟨a,b⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp a
  refine ⟨T,sub,b,?_⟩
  have nn : T.Nonempty := nonempty_iff_ne_empty.mpr fun e => by norm_num [e,phi,score] at b
  obtain ⟨v,hv⟩ := nn
  have d : phi G (T.erase v) < 1 := by
    by_contra! hbad
    exact (card_erase_lt_of_mem hv).not_ge (m _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),hbad⟩))
  have e : phi G (T.erase v) = phi G T - 1 / deg G v := score_erase hv _ _
  linarith [recip_unit h v]

lemma bad_marks_weight (h : Valid G) (hr : 1 < r)
    (hp : (ancestorRates h hr.le).IsStationary p) (hn : 0 < N)
    (ht : n * rho G r / N < (1 - 1/r)/2)
    (hs : ∀ v ∈ S, marginal p N v ≤ (1 - 1/r)/4 / deg G v) :
    (1 - 1/r)/2 * phi G S ≤ n * rho G r / N := by
  have hp' := zero_lt_one.trans hr
  have b : 0 < 1 - 1 / r := sub_pos.mpr ((div_lt_one hp').mpr hr)
  have bd (T : State n) (e : T ⊆ S) :
      1 - Real.exp (-phi G T * Real.log r) ≤
        (1 - 1/r)/4 * phi G T + n * rho G r / N := by
    have low := (lower_drift_test h hr).1 T
    rw [Real.rpow_def_of_pos hp',mul_comm] at low
    apply low.trans
    apply (marginal_cover h hr.le hp hn T).trans
    unfold phi score weight
    rw [mul_sum]
    apply add_le_add _ le_rfl
    refine sum_le_sum fun v hv => ?_
    rw [← mul_div_assoc,mul_one]
    exact hs v (e hv)
  have small : phi G S ≤ 1 := by
    by_contra! z
    obtain ⟨T,sub,a,c⟩ := subset_weight h z.le
    have x := Real.exp_le_exp.mpr (show -phi G T * Real.log r ≤ -Real.log r by
      linarith [mul_le_mul_of_nonneg_right a (Real.log_pos hr).le])
    rw [Real.exp_neg,Real.exp_log hp'] at x
    have e := bd T sub
    rw [one_div] at e ht b
    linarith only [e,x,ht,mul_le_mul_of_nonneg_left c b.le]
  have nn := score_nonneg h (t := fun _ => 1) (fun _ => zero_le_one) S
  have pos : 0 ≤ phi G S := nn
  linarith only [chord_lo hp' pos small,bd S (Subset.refl _),mul_nonneg b.le pos]

end EvoMoranAsymptotics
