module

public import UnionClosed040111.Scalar
public import UnionClosed040111.Shearer

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000

abbrev Six := Option Outcome

def outcome : Trial → Six
  | ((true,true),(true,true)) => none
  | ((false,true),(true,true)) => some (some 0)
  | ((true,false),(true,true)) => some (some 1)
  | ((true,true),(false,true)) => some (some 2)
  | ((true,true),(true,false)) => some (some 3)
  | _ => some none

def bit (j : Fin 4) (x : Six) := match x with
  | none => true
  | some i => decide (i = some j)

theorem outcome_indicators : ∀ x j, bit j (outcome x) = indicators x j := by
  decide +kernel

def mixture (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (r : Dist Outcome) : Dist Six where
  p
    | none => t
    | some j => (1-t)*r.p j
  nonneg i := by
    cases i with
    | none => exact ht.1
    | some j => exact mul_nonneg (sub_nonneg.mpr ht.2) (r.nonneg _)
  sum_eq_one := by
    rw [Fintype.sum_option]
    change t + ∑ j, (1-t)*r.p j = 1
    rw [← mul_sum, r.sum_eq_one]
    ring

lemma bit_prob (X : Dist Six) (j : Fin 4) :
    (X.map (bit j)).p true = X.p none + X.p (some (some j)) := by
  classical
  rw [Dist.map_p, sum_filter, Fintype.sum_option]
  simp [bit]

lemma mix_entropy (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (r : Dist Outcome) :
    entropy (mixture t ht r) = binEntropy t + (1-t)*entropy r := by
  have he (j : Outcome) :
      (1-t)*r.p j*log ((1-t)*r.p j) =
        (1-t)*log (1-t)*r.p j + (1-t)*(r.p j*log (r.p j)) := by
    by_cases h : 1-t = 0
    · simp [h]
    by_cases hj : r.p j = 0
    · simp [hj]
    rw [log_mul h hj]
    ring
  rw [entropy_eq,entropy_eq,avg,Fintype.sum_option]
  change -(t*log t + ∑ j, (1-t)*r.p j*log ((1-t)*r.p j)) = _
  simp only [he,sum_add_distrib,← mul_sum,r.sum_eq_one,binEntropy_log_inv,log_inv,avg]
  ring

lemma mix_avg (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (r : Dist Outcome) (f : Six → ℝ) :
    avg (mixture t ht r) f = t*f none + (1-t)*avg r (fun j => f (some j)) := by
  rw [avg,Fintype.sum_option]
  change t*f none + ∑ j, (1-t)*r.p j*f (some j) = _
  simp only [mul_assoc, ← mul_sum,avg]

def bitMass (μ : Dist Six) (j : Fin 4) := (μ.map (bit j)).p true
def gMass (μ : Dist Six) (x : Six) := ∏ j : Fin 4, (μ.map (bit j)).p (bit j x)

lemma bit_abs {μ : Dist Six} (ha : ∀ j, bitMass μ j ∈ Set.Ioo (0:ℝ) 1)
    (j : Fin 4) (b : Bool) : 0 < (μ.map (bit j)).p b := by
  cases b
  · rw [bool_complement]
    exact sub_pos.mpr (ha j).2
  · exact (ha j).1

lemma g_pos {μ : Dist Six} (ha : ∀ j, bitMass μ j ∈ Set.Ioo (0:ℝ) 1)
    (x : Six) : 0 < gMass μ x := prod_pos fun j _ => bit_abs ha j _

lemma four_expand (ν μ : Dist Six) (ha : ∀ j, bitMass μ j ∈ Set.Ioo (0:ℝ) 1) :
    (∑ j, kl (ν.map (bit j)) (μ.map (bit j))) =
      -(∑ j, binEntropy (bitMass ν j)) - avg ν (fun x => log (gMass μ x)) := by
  have he (j : Fin 4) : kl (ν.map (bit j)) (μ.map (bit j)) =
      -binEntropy (bitMass ν j) - avg ν (fun x => log ((μ.map (bit j)).p (bit j x))) := by
    have h : AbsCont (ν.map (bit j)) (μ.map (bit j)) := fun b _ => bit_abs ha j b
    rw [kl_eq h,entropy_bool,avg_map]
    rfl
  simp only [he, sum_sub_distrib, sum_neg_distrib]
  congr 1
  unfold avg
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [← mul_sum,gMass,Real.log_prod (fun j _ => (bit_abs ha j (bit j x)).ne')]

lemma projected_shearer {A B C D : Dist Bool} (ν : Dist Six)
    (h : AbsCont ν (((A.prod B).prod (C.prod D)).map outcome)) :
    (∑ j, kl (ν.map (bit j)) ((((A.prod B).prod (C.prod D)).map outcome).map (bit j))) ≤
      3 * kl ν (((A.prod B).prod (C.prod D)).map outcome) := by
  let Q := (A.prod B).prod (C.prod D)
  let X := liftMarginal Q outcome ν h
  have hm : X.map outcome = ν := lift_map _ _ _ _
  have hk : kl X Q = kl ν (Q.map outcome) := lift_kl _ _ _ _
  have hp (Y : Dist Trial) (j : Fin 4) :
      Y.map (fun x => indicators x j) = (Y.map outcome).map (bit j) := by
    rw [Dist.map_comp]
    exact Y.map_congr_on_supp fun x _ => (outcome_indicators x j).symm
  have hs := four_indicators (show AbsCont X Q from lift_ac _ _ _ _)
  change (∑ j, kl (X.map fun x => indicators x j) (Q.map fun x => indicators x j)) ≤ 3*kl X Q at hs
  simp only [hp,hm,hk] at hs
  exact hs

/-- The cubic inequalities imply a single posterior inequality for every absolutely
continuous five-point law, with no restriction on the total omission probability. -/
theorem cubic_posterior (A B C D : Dist Bool) (y : Dist Outcome) (bound : ℝ)
    (μ : Dist Six) (href : μ = ((A.prod B).prod (C.prod D)).map outcome)
    (ha : ∀ j, bitMass μ j ∈ Set.Ioo (0:ℝ) 1)
    (hprod : gMass μ none = μ.p none ^ 3)
    (hc : ∀ i, 0 < y.p i → exp (4*bound) * y.p i ^ 3 * gMass μ (some i) ≤ μ.p (some i)^3)
    (r : Dist Outcome) (h : AbsCont r y) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    post t r y bound := by
  have hq : 0 < μ.p none := by
    have hp := g_pos ha none
    rw [hprod] at hp
    exact lt_of_le_of_ne (μ.nonneg _) (by intro he; simp [← he] at hp)
  have hm (i) (hi : 0 < r.p i) : 0 < μ.p (some i) := by
    have hp := h i hi
    have hh := hc i hp
    have hg := g_pos ha (some i)
    apply lt_of_le_of_ne (μ.nonneg _)
    intro he
    rw [← he, zero_pow (by decide)] at hh
    exact (not_lt_of_ge hh) (by positivity)
  have hac : AbsCont (mixture t ht r) μ := by
    rintro (_|i) hi
    · exact hq
    · apply hm
      apply lt_of_le_of_ne (r.nonneg _)
      intro he
      change 0 < (1-t)*r.p i at hi
      simp [← he] at hi
  have hs : (∑ j, kl ((mixture t ht r).map (bit j)) (μ.map (bit j))) ≤
      3*kl (mixture t ht r) μ := by
    rw [href] at hac ⊢
    exact projected_shearer _ hac
  have hg : log (gMass μ none) = 3*log (μ.p none) := by rw [hprod,log_pow]; norm_num
  have hp (j : Fin 4) : bitMass (mixture t ht r) j = t+(1-t)*r.p (some j) :=
    bit_prob _ _
  rw [four_expand _ _ ha,kl_eq hac,mix_entropy,mix_avg,mix_avg,hg] at hs
  simp only [hp] at hs
  have hi : 4*bound + 3*avg r (fun i => log (y.p i)) +
      avg r (fun i => log (gMass μ (some i))) ≤ 3*avg r (fun i => log (μ.p (some i))) := by
    have hpoint (i) : r.p i * (4*bound + 3*log (y.p i) + log (gMass μ (some i))) ≤
        r.p i * (3*log (μ.p (some i))) := by
      rcases (r.nonneg i).eq_or_lt with he|hi
      · simp [← he]
      have hy := h i hi
      have hgi := g_pos ha (some i)
      have hl := Real.log_le_log (by positivity) (hc i hy)
      rw [log_mul (by positivity) hgi.ne',log_mul (by positivity) (by positivity),
        log_exp,log_pow,log_pow] at hl
      norm_num only [Nat.cast_ofNat] at hl
      exact mul_le_mul_of_nonneg_left hl hi.le
    have hh := sum_le_sum (s := univ) (fun i _ => hpoint i)
    have he (f : Outcome → ℝ) : ∑ i, r.p i * (3*f i) = 3*avg r f := avg_mul r 3 f
    simp only [mul_add, sum_add_distrib, ← sum_mul,r.sum_eq_one] at hh
    rw [he (fun i => log (y.p i)), he (fun i => log (μ.p (some i)))] at hh
    simpa only [one_mul,avg] using hh
  unfold post
  rw [kl_eq h]
  linarith [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr ht.2)]

end
end UnionClosed040111
