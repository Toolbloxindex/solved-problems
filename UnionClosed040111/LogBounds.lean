module

public import UnionClosed040111.Series

@[expose] public section

namespace UnionClosed040111.Cert
open Real
set_option Elab.async false
set_option maxHeartbeats 200000

private lemma choose_exp {x : ℕ} (k : ℕ) (hx : x ≠ 0) :
    (bif (Nat.ble (Nat.pow 2 k) x && Nat.blt x (Nat.pow 2 (Nat.add k 1))) then k else x.log2) = x.log2 := by
  cases h : (Nat.ble (Nat.pow 2 k) x && Nat.blt x (Nat.pow 2 (Nat.add k 1))) with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    exact ((Nat.log2_eq_iff hx).mpr h).symm

lemma exponent_eq {x : ℕ} (hx : x ≠ 0) : exponent x = x.log2 :=
  choose_exp (guess x) hx

lemma residual_bound (t v : ℕ) (hv : 0 < v) (hle : v ≤ t) (hnear : 256*t < 257*v) :
    (short (t-v) (t+v) : ℝ) ≤ S*log ((t:ℝ)/v) ∧
    S*log ((t:ℝ)/v) ≤ (short (t-v) (t+v) : ℝ) + 5 := by
  let x := (↑(t-v) : ℝ) / ↑(t+v)
  have hn : 0 ≤ x := by unfold x; positivity
  have hx : x ≤ 1/513 := by
    apply (div_le_div_iff₀ (by positivity : 0 < (↑(t+v) : ℝ)) (by norm_num : (0:ℝ) < 513)).mpr
    exact_mod_cast (show (t-v)*513 ≤ 1*(t+v) by omega)
  have ht : 2*(S:ℝ)*x^9 / (1-x^2) ≤ 1 := by
    have d := pow_le_pow_left₀ hn hx 2
    rw [div_le_iff₀ (by linarith : 0 < 1-x^2)]
    have p := pow_le_pow_left₀ hn hx 9
    norm_num [S] at d p ⊢
    linarith
  have he : (1+x)/(1-x) = (t:ℝ)/v := by
    have hm : 0 < 1-x := by linarith
    rw [div_eq_div_iff hm.ne' (by positivity)]
    unfold x
    rw [Nat.cast_sub hle, Nat.cast_add]
    field_simp
    ring
  have h := series_enclosure (t-v) (t+v) 4 (by omega) (by omega) ht
  rw [series_four, ← he]
  norm_num only [Nat.cast_ofNat] at h
  convert h using 2
  ring

lemma table_log_two :
    (field table 256 72 : ℝ) ≤ S*log 2 ∧ S*log 2 ≤ (field table 256 72 : ℝ) + 25 := by
  have h := table_enclosure 256 (by decide)
  rw [show (256+(↑(256:ℕ):ℝ))/256 = 2 by norm_num] at h
  exact h

lemma mantissa_eq (a k b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    log (a:ℝ) = k*log 2 + log ((b:ℝ)/256) +
      log ((↑(256*a) : ℝ)/↑(b*2^k)) := by
  push_cast
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  ring

theorem log_enclosure (a : ℕ) (ha : 0 < a) :
    (lnLo a : ℝ) ≤ S*log (a:ℝ) ∧ S*log (a:ℝ) ≤ lnHi a := by
  let k := exponent a
  let b := (256*a) / 2^k
  have hk : 2^k ≤ a ∧ a < 2^(k+1) :=
    (Nat.log2_eq_iff ha.ne').mp (exponent_eq ha.ne').symm
  have hp : 0 < 2^k := by positivity
  have hb : 256 ≤ b := (Nat.le_div_iff_mul_le hp).mpr (Nat.mul_le_mul_left _ hk.1)
  have hb' : b < 512 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [pow_succ] at hk
    omega
  have hv : 0 < b*2^k := by positivity
  have ht : b*2^k ≤ 256*a := Nat.div_mul_le_self _ _
  have ht' : 256*a < (b+1)*2^k :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hc : 256*(256*a) < 257*(b*2^k) := by
    rw [add_mul, one_mul] at ht'
    have := Nat.mul_le_mul_right (2^k) hb
    omega
  have hr := residual_bound (256*a) (b*2^k) hv ht hc
  have hm := table_enclosure (b-256) (by omega)
  rw [Nat.cast_sub hb, Nat.cast_ofNat, add_sub_cancel] at hm
  have hl := mul_le_mul_of_nonneg_left table_log_two.1 (Nat.cast_nonneg (α := ℝ) k)
  have hh := mul_le_mul_of_nonneg_left table_log_two.2 (Nat.cast_nonneg (α := ℝ) k)
  have he : lnLo a = k * field table 256 72 + field table (b-256) 72 +
      short (256*a-b*2^k) (256*a+b*2^k) := by
    simp only [lnLo,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,Nat.shiftRight_eq',
      Nat.shiftLeft_eq',Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,k,b]
  have he' : lnHi a = lnLo a + (k+1)*25 + 5 := by
    simp only [lnHi,Nat.add_eq,Nat.mul_eq,k]
  rw [mantissa_eq a k b ha (by omega), he', he]
  push_cast
  push_cast at hr
  constructor <;> linarith

end UnionClosed040111.Cert
