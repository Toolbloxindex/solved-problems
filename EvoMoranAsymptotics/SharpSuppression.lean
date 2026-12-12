module

public import EvoMoranAsymptotics.OptimalGraph
public import EvoMoranAsymptotics.SharpLower

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Optimal
variable {h : ℕ}

lemma high (hr : 1 < r) (hh : 3 ≤ h)
    (ht : (8*C r + 4) / (log r / 6)^3 ≤ h) :
    ((h:ℝ)+1)^2 ≤ spread r h ∧ 8*h*C r ≤ spread r h := by
  have a : (3:ℝ) ≤ h := by exact_mod_cast hh
  have lp := log_pos hr
  have cp := C_pos hr
  have z : ((8*C r + 4) * h^2) ≤ spread r h := by
    have e := (div_le_iff₀ (by positivity)).mp ht
    have b := add_one_le_exp ((h:ℝ) * (log r / 6))
    have c := pow_le_pow_left₀ (by positivity : 0 ≤ (h:ℝ)*(log r/6))
      (by linarith : (h:ℝ) * (log r/6) ≤ exp ((h:ℝ) * (log r/6))) 3
    rw [← exp_natCast_mul] at c
    norm_num at c
    rw [show (3:ℝ) * (h * (log r / 6)) = h * log r / 2 by ring] at c
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (h:ℝ))]) c
  have t := mul_le_mul_of_nonneg_left (show (h:ℝ) ≤ h^2 by nlinarith) cp.le
  constructor <;> nlinarith

lemma choose_depth (hr : 1 < r) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∃ h, Ready n r h := by
  obtain ⟨H,hH⟩ := exists_nat_gt ((8*C r + 4) / (log r / 6)^3)
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (I r * ((H:ℝ)+5)^2))
  refine ⟨max 2 N,le_max_left _ _,fun n hn => ?_⟩
  have m : (N:ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have np := (exp_pos _).trans (hN.trans_le m)
  have ip := I_pos hr
  have a : ((H:ℝ)+5)^2 ≤ log n / I r := by
    rw [le_div_iff₀ ip,mul_comm,le_log_iff_exp_le np]
    exact hN.le.trans m
  let y := √(log n / I r)
  have e : (H:ℝ)+5 ≤ y := Real.le_sqrt_of_sq_le a
  let k := ⌊y⌋₊
  have l : (k:ℝ) ≤ y := Nat.floor_le (sqrt_nonneg _)
  have u : y < k+1 := Nat.lt_floor_add_one _
  have g : H+4 ≤ k := by exact_mod_cast (show (H:ℝ)+4 ≤ k by linarith)
  let h := k-1
  have hh : 3 ≤ h := by unfold h; omega
  have ht := hH.le.trans (show (H:ℝ) ≤ h by exact_mod_cast (show H ≤ h by unfold h; omega))
  obtain ⟨b,c⟩ := high hr hh ht
  have eq : (k:ℝ) = h + 1 := by exact_mod_cast (show k = h+1 by unfold h; omega)
  have s : y^2 = log n / I r := sq_sqrt (le_trans (sq_nonneg _) a)
  refine ⟨h,⟨hr,hh,?_,?_⟩,b,c⟩
  · have z := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) l 2
    rw [s,eq,le_div_iff₀ ip,mul_comm] at z
    exact z
  · have z := pow_le_pow_left₀ (sqrt_nonneg _) u.le 2
    rw [s,eq,div_le_iff₀ ip,mul_comm] at z
    linarith

lemma scale_up (d : Depth n r h) :
    ((h:ℝ)+2) * (32*(C r * M r h)) ≤
      (64*C r / √(I r)) * √(log n) * exp (2 * √(I r * log n)) := by
  have cp := C_pos d.fit
  have ip := I_pos d.fit
  have hp := d.real_h
  have a : ((h:ℝ)+1) * √(I r) ≤ √(log n) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt ip.le,mul_comm]
    exact d.below
  have b : M r h ≤ exp (2 * √(I r * log n)) := by
    have m : h * I r ≤ √(I r * log n) := by
      apply Real.le_sqrt_of_sq_le
      have z : I r * h^2 ≤ log n := (mul_le_mul_of_nonneg_left
        (by nlinarith : (h:ℝ)^2 ≤ (h+1)^2) ip.le).trans d.below
      linarith only [mul_le_mul_of_nonneg_left z ip.le]
    exact exp_le_exp.mpr (by linarith)
  rw [← mul_assoc (32:ℝ),← mul_assoc]
  apply mul_le_mul _ b (exp_pos _).le (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have z : ((h:ℝ)+2) * √(I r) ≤ 2 * √(log n) := by nlinarith [sqrt_nonneg (I r)]
  linarith only [mul_le_mul_of_nonneg_left z cp.le]

end Optimal

open Optimal
theorem sharp_layer_upper (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ G : Graph n, G.Connected ∧ rho G r ≤ C * sharpScale n r := by
  have cp := C_pos hr
  have ip := I_pos hr
  obtain ⟨N,hN,f⟩ := choose_depth hr
  refine ⟨64 * C r / √(I r),by positivity,N,hN,fun n hn => ?_⟩
  obtain ⟨h,d⟩ := f n hn
  obtain ⟨G,hG,e⟩ := d.finite_upper (hN.trans hn)
  have np := (show Valid G from ⟨hN.trans hn,hG⟩).npos
  refine ⟨G,hG,le_of_mul_le_mul_left ((e.trans (scale_up d.toDepth)).trans ?_) np⟩
  rw [sharpScale]
  exact le_of_eq (by field_simp)

theorem sharp_min_fixation_asymptotics (hr : 1 < r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      c * sharpScale n r ≤ p_min n r ∧ p_min n r ≤ C * sharpScale n r := by
  obtain ⟨c,hc,l⟩ := sharp_min_lower hr
  obtain ⟨C,hC,N,hN,u⟩ := sharp_layer_upper hr
  refine ⟨c,C,hc,hC,N,hN,fun n hn => ⟨l n (hN.trans hn),?_⟩⟩
  obtain ⟨G,hG,b⟩ := u n hn
  exact ((minimum_attained (hN.trans hn) r).2 G hG).trans b

end EvoMoranAsymptotics
