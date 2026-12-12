module

public import PFRLogM.Lower
public import PFRLogM.Observations
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace PFRLogM
noncomputable section

theorem count_entropy (m : ℕ) (X : Dist (Fin (m+1))) :
    H X ≤ 1 + ∑ i, X.p i * (i.val:ℝ) := by
  let f (n : ℕ) := ((2:ℝ)^n)⁻¹
  have hf (n : ℕ) : f (n+1) = f n - f (n+1) := by
    unfold f
    rw [pow_succ]
    field_simp
    ring
  have hsum : ∑ i : Fin (m+1), f (i.val+1) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1)) (m+1)]
    calc _ = ∑ i ∈ Finset.range (m+1), (f i - f (i+1)) :=
            Finset.sum_congr rfl fun i _ => hf i
         _ = f 0 - f (m+1) := Finset.sum_range_sub' f _
         _ ≤ 1 := by simp [f]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp (i : Fin (m+1)) :
      -(X.p i * Real.logb 2 (X.p i)) ≤
      X.p i * ((i.val:ℝ)+1) + (f (i.val+1)-X.p i)/Real.log 2 := by
    have hc : 0 < f (i.val+1) := by unfold f; positivity
    rcases (X.nonneg i).eq_or_lt with hi|hi
    · rw [← hi,zero_mul,zero_mul,neg_zero,zero_add,sub_zero]
      exact (div_pos hc hlog).le
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hc hi)) hi.le
    rw [Real.log_div hc.ne' hi.ne',mul_sub (X.p i) (_ / _),mul_div_cancel₀ _ hi.ne',
      show Real.log (f (i.val+1)) = -(((i.val:ℝ)+1)*Real.log 2) by
        unfold f; rw [Real.log_inv,Real.log_pow]; push_cast; rfl] at hh
    unfold Real.logb
    field_simp
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hp i
  simp only [Finset.sum_neg_distrib,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib,
    mul_add,mul_one,X.sum_eq_one] at hs
  unfold H
  linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsum) hlog.le]

def coin (m : ℕ) (hm : 2 ≤ m) : Dist Bool where
  p i := if i then 1/(m:ℝ) else 1-1/(m:ℝ)
  nonneg := by
    intro i
    have h : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    split
    · positivity
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) h |>.trans (by norm_num))
  sum_eq_one := by simp

theorem singleton_probability (m : ℕ) (hm : 2 ≤ m) :
    1/3 ≤ (1-1/(m:ℝ))^(m-1) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h : 0 < (m:ℝ)-1 := by linarith
  have he : (1/((m:ℝ)-1)+1)^(m-1) ≤ 3 := by
    apply le_trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _)
    rw [← Real.exp_natCast_mul, Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one, mul_one_div,div_self h.ne']
    exact Real.exp_one_lt_three.le
  have hi : 1-1/(m:ℝ) = (1/((m:ℝ)-1)+1)⁻¹ := by
    field_simp
    ring
  rw [hi, inv_pow]
  exact one_div_le_one_div_of_le (by positivity) he |>.trans_eq (one_div _)

theorem diffuse_entropy {α : Type*} [Fintype α] (X : Dist α)
    (h : ∀ i, (1:ℝ)/3 / Fintype.card α ≤ X.p i) :
    Real.logb 2 (Fintype.card α)/3 ≤ H X := by
  classical
  have : Nonempty α := X.nonempty
  let U := Dist.uniform (Finset.univ : Finset α) Finset.univ_nonempty
  have hu (i : α) : U.p i = 1/(Fintype.card α : ℝ) := by simp [U,Dist.uniform_p]
  let R : Dist α := {
    p := fun i => (3*X.p i-U.p i)/2
    nonneg := fun i => by rw [hu]; have hh := h i; rw [div_right_comm] at hh; linarith
    sum_eq_one := by rw [← Finset.sum_div, Finset.sum_sub_distrib,← Finset.mul_sum,
      X.sum_eq_one,U.sum_eq_one]; norm_num }
  let w := coin 3 (by decide)
  let Z : Bool → Dist α := fun b => if b then U else R
  have he : Dist.mix w Z = X := by
    ext i
    simp [Dist.mix_p,w,Z,coin,R]
    ring
  have hmix := H_mix_ge w Z
  rw [he] at hmix
  have heU : H U = Real.logb 2 (Fintype.card α) := H_uniform _ _
  simp [Z,w,coin,heU] at hmix
  linarith [H_nonneg R]

def bitVal (b : Bool) : ℕ := if b then 1 else 0
def counts {m : ℕ} [NeZero m] (v : ZMod m → Bool) : Fin (m+1) :=
  ⟨∑ i, bitVal (v i), Nat.lt_succ_of_le (by
    calc _ ≤ ∑ _ : ZMod m, 1 := Finset.sum_le_sum fun i _ => by unfold bitVal; split <;> omega
         _ = m := by simp [ZMod.card])⟩

theorem weighted_obstruction (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    let μ := Dist.pi (fun _ : ZMod m => coin m hm)
    let Q := fun i (v : ZMod m → Bool) => (bitVal (v i) : ZMod m)
    E μ (fun v => ∑ i, Q i v) - E μ (Q 0) ≤ 2 ∧
    Real.logb 2 m / 3 - 1 ≤ E μ (fun v => ∑ i, i * Q i v) - E μ (Q 0) := by
  intro μ Q
  have hp : (0:ℝ) < m := by positivity
  have hb (i : ZMod m) : μ.map (fun v => v i) = coin m hm := Dist.pi_map_eval _ _
  have hx : E μ (Q 0) ≤ 1 := by
    have hu := H_map_le (coin m hm) (fun b => (bitVal b : ZMod m))
    have hv := H_le_log_card (coin m hm)
    rw [← hb 0,Dist.map_comp,hb] at hu
    norm_num [Real.logb_self_eq_one] at hv
    exact hu.trans hv
  constructor
  · have hs : ∑ i, (μ.map counts).p i * (i.val:ℝ) = 1 := by
      rw [Dist.sum_map μ counts (fun i => (i.val:ℝ))]
      simp only [counts,Nat.cast_sum,Finset.mul_sum]
      rw [Finset.sum_comm]
      have ht (i : ZMod m) :
          ∑ v, μ.p v * (bitVal (v i) : ℝ) = 1/(m:ℝ) := by
        rw [← Dist.sum_map μ (fun v => v i) (fun b => (bitVal b:ℝ)),hb]
        simp [coin,bitVal]
      simp_rw [ht]
      rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one_div,div_self hp.ne']
    have hh := count_entropy m (μ.map counts)
    rw [hs] at hh
    have hsum : μ.map (fun v => ∑ i, Q i v) =
        (μ.map counts).map (fun n => (n.val:ZMod m)) := by
      rw [Dist.map_comp]
      congr 1
      funext v
      simp [Q,counts]
    unfold E
    rw [hsum]
    linarith [H_map_le (μ.map counts) (fun n => (n.val:ZMod m)),H_nonneg (μ.map (Q 0))]
  · let W := fun v => ∑ i, i * Q i v
    have hlow (i : ZMod m) : 1/3/(Fintype.card (ZMod m):ℝ) ≤ (μ.map W).p i := by
      classical
      let v : ZMod m → Bool := fun j => decide (j = i)
      have hv : W v = i := by simp [W,v,Q,bitVal]
      have hmass : μ.p v = (1/m)*(1-1/(m:ℝ))^(m-1) := by
        unfold μ
        rw [Dist.pi_p,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have he : ∏ j ∈ Finset.univ.erase i, (coin m hm).p (v j) =
            ∏ _j ∈ Finset.univ.erase i, (1-1/(m:ℝ)) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          simp [coin,v,(Finset.mem_erase.mp hj).1]
        rw [he,Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ,ZMod.card]
        simp [coin,v]
      rw [Dist.map_p,Finset.sum_filter]
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ v))
      · rw [ite_eq_left hv]
        rw [hmass,ZMod.card,div_eq_mul_one_div (1/3:ℝ),mul_comm]
        exact mul_le_mul_of_nonneg_left (singleton_probability m hm) (by positivity)
      · split
        · exact μ.nonneg _
        · exact le_rfl
    have h := diffuse_entropy (μ.map W) hlow
    rw [ZMod.card] at h
    change _ ≤ H (μ.map W) - E μ (Q 0)
    linarith

end
end PFRLogM
