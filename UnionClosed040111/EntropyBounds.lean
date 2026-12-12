module

public import UnionClosed040111.BinaryEntropy
public import UnionClosed040111.LogBounds

@[expose] public section

namespace UnionClosed040111.Cert
open Real
set_option Elab.async false
set_option maxHeartbeats 600000
noncomputable section

def massLog (x : ℕ) := (x:ℝ)*log (x:ℝ)

lemma mass_bounds (x : ℕ) :
    (x:ℝ)*lnLo x ≤ S*massLog x ∧ S*massLog x ≤ (x:ℝ)*lnHi x := by
  rcases Nat.eq_zero_or_pos x with h|h
  · simp [massLog,h]
  · have hh := log_enclosure x h
    unfold massLog
    constructor <;> linarith [mul_le_mul_of_nonneg_left hh.1 (Nat.cast_nonneg (α := ℝ) x),
      mul_le_mul_of_nonneg_left hh.2 (Nat.cast_nonneg (α := ℝ) x)]

lemma neg_mass_ratio (x n : ℕ) (hn : 0 < n) :
    (n:ℝ)*((x/(n:ℝ))*log (x/(n:ℝ))⁻¹) = (x:ℝ)*log n - massLog x := by
  rcases Nat.eq_zero_or_pos x with h|h
  · simp [h,massLog]
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity), log_inv,
    log_div (by positivity) (by positivity), massLog]
  ring

lemma binEntropy_int (x n : ℕ) (hn : 0 < n) (hx : x ≤ n) :
    (n:ℝ)*binEntropy (x/(n:ℝ)) = massLog n - massLog x - massLog (n-x) := by
  have he : 1 - x/(n:ℝ) = (↑(n-x) : ℝ)/n := by
    rw [Nat.cast_sub hx, sub_div, div_self (by positivity)]
  rw [binEntropy_log_inv, he, mul_add, neg_mass_ratio x n hn, neg_mass_ratio (n-x) n hn]
  rw [Nat.cast_sub hx]
  unfold massLog
  ring

theorem h_enclosure (x n : ℕ) (hn : 0 < n) (hx : x ≤ n) :
    (n:ℝ)*lnLo n - x*lnHi x - (↑(n-x) : ℝ)*lnHi (n-x) ≤
      S*((n:ℝ)*binEntropy (x/(n:ℝ))) ∧
    S*((n:ℝ)*binEntropy (x/(n:ℝ))) ≤
      (n:ℝ)*lnHi n - x*lnLo x - (↑(n-x) : ℝ)*lnLo (n-x) := by
  rw [binEntropy_int x n hn hx]
  constructor <;> linarith [mass_bounds x, mass_bounds n, mass_bounds (n-x)]

lemma N_pos : 0 < N := by decide

lemma endpoint_bounds {a : ℕ} (h : endpoint a = true) :
    (low a : ℝ) ≤ S*binEntropy (xVal a/(N:ℝ)) ∧
    S*binEntropy (xVal a/(N:ℝ)) ≤ high a := by
  let x := xVal a
  change (Nat.ble x N &&
    (Nat.beq (low a) 0 || Nat.ble (low a*N + x*lnHi x + (N-x)*lnHi (N-x)) (N*lnLo N)) &&
    Nat.ble (N*lnHi N) (high a*N + x*lnLo x + (N-x)*lnLo (N-x))) = true at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  have hN : (0:ℝ) < N := by exact_mod_cast N_pos
  obtain ⟨hl,hu⟩ := h_enclosure x N N_pos h.1.1
  constructor
  · rcases h.1.2 with he|hc
    · rw [he,Nat.cast_zero]
      exact mul_nonneg scale_pos.le (binEntropy_nonneg (by positivity)
        ((div_le_one hN).mpr (by exact_mod_cast h.1.1)))
    · have hh : (low a:ℝ)*N + (x:ℝ)*lnHi x + (↑(N-x):ℝ)*lnHi (N-x) ≤
          (N:ℝ)*lnLo N := by exact_mod_cast hc
      apply le_of_mul_le_mul_right _ hN
      linarith
  · have hh : (N:ℝ)*lnHi N ≤
        (high a:ℝ)*N + (x:ℝ)*lnLo x + (↑(N-x):ℝ)*lnLo (N-x) := by exact_mod_cast h.2
    apply le_of_mul_le_mul_right _ hN
    linarith

lemma entropy_term_le {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    x*log x⁻¹ ≤ -x*log p + p - x := by
  rcases hx.eq_or_lt with he|h
  · simp [← he,hp.le]
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp h)) hx
  rw [log_div hp.ne' h.ne',mul_sub x (p/x), mul_div_cancel₀ _ h.ne'] at hl
  rw [log_inv]
  linarith

def line (m x : ℝ) := -x*log m - (1-x)*log (1-m)

lemma tangent_upper {x m : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Ioo (0:ℝ) 1) :
    binEntropy x ≤ line m x := by
  rw [binEntropy_log_inv, line]
  linarith [entropy_term_le hx.1 hm.1, entropy_term_le (sub_nonneg.mpr hx.2)
    (sub_pos.mpr hm.2)]

lemma tangent_bound {a m : ℕ} (hx : xVal a ≤ N) (hm : 0 < m) (hm' : m < 2*N)
    (h : tangent a m = true) :
    S*line ((m:ℝ)/(2*N)) (xVal a/(N:ℝ)) ≤ high a := by
  let x := xVal a
  change Nat.ble (N*lnHi (2*N)) (high a*N+x*lnLo m+(N-x)*lnLo (2*N-m)) = true at h
  rw [Nat.ble_eq] at h
  have hN : (0:ℝ) < N := by exact_mod_cast N_pos
  have h' : (N:ℝ)*lnHi (2*N) ≤
      (high a:ℝ)*N + (x:ℝ)*lnLo m + (↑(N-x):ℝ)*lnLo (2*N-m) := by exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_left (log_enclosure (2*N) (by omega)).2 hN.le
  have h3 := mul_le_mul_of_nonneg_left (log_enclosure m hm).1 (Nat.cast_nonneg (α := ℝ) x)
  have h4 := mul_le_mul_of_nonneg_left (log_enclosure (2*N-m) (by omega)).1
    (Nat.cast_nonneg (α := ℝ) (N-x))
  have h2n : (0:ℝ) < ↑(2*N) := Nat.cast_pos.mpr (by omega)
  have hmn : (0:ℝ) < ↑(2*N-m) := Nat.cast_pos.mpr (by omega)
  have he : (N:ℝ) * line ((m:ℝ)/(2*N)) (x/(N:ℝ)) =
      (N:ℝ)*log ↑(2*N) - x*log m - (↑(N-x):ℝ)*log ↑(2*N-m) := by
    rw [line, show 1 - (m:ℝ)/(2*N) = ↑(2*N-m)/(↑(2*N):ℝ) by
      rw [Nat.cast_sub hm'.le, sub_div, div_self h2n.ne',Nat.cast_mul,Nat.cast_ofNat]]
    rw [log_div (Nat.cast_ne_zero.mpr hm.ne') (mul_ne_zero two_ne_zero hN.ne'),
      log_div hmn.ne' h2n.ne',
      Nat.cast_sub hx]
    push_cast
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hN
  rw [mul_left_comm, he]
  linarith

/-- Binary relative entropy in natural units with integral counts. -/
def countKL (u w x : ℕ) :=
  (u:ℝ)*log ((u/(w:ℝ))/(x/(N:ℝ))) +
  (↑(w-u):ℝ)*log ((↑(w-u)/(w:ℝ))/(↑(N-x)/(N:ℝ)))

lemma cost_term (u w x : ℕ) (huw : u ≤ w) (h : u = 0 ∨ 0 < x) :
    S * ((u:ℝ)*log ((u/(w:ℝ))/(x/(N:ℝ)))) ≤
    (u:ℝ)*lnHi u + (u:ℝ)*lnHi N - (u:ℝ)*lnLo w - (u:ℝ)*lnLo x := by
  rcases Nat.eq_zero_or_pos u with he|hu
  · simp [he]
  have hw : 0 < w := by omega
  have hx : 0 < x := by omega
  have hn := N_pos
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity)]
  have hp := Nat.cast_nonneg (α := ℝ) u
  linarith [mul_le_mul_of_nonneg_left (log_enclosure u hu).2 hp,
    mul_le_mul_of_nonneg_left (log_enclosure N hn).2 hp,
    mul_le_mul_of_nonneg_left (log_enclosure w hw).1 hp,
    mul_le_mul_of_nonneg_left (log_enclosure x hx).1 hp]

theorem cost_bound (u w x : ℕ) (huw : u ≤ w) (h : admissible u w x = true) :
    (S:ℝ) * countKL u w x ≤ (costPos u w:ℝ) - costNeg u w x := by
  simp only [admissible, Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.blt_eq] at h
  have h1 := cost_term u w x huw h.1
  have h2 := cost_term (w-u) w (N-x) (by omega) (by omega)
  change _ ≤ (↑(u*lnHi u+(w-u)*lnHi (w-u)+w*lnHi N):ℝ) -
    ↑(w*lnLo w+u*lnLo x+(w-u)*lnLo (N-x))
  unfold countKL
  push_cast
  rw [Nat.cast_sub huw] at h2 ⊢
  linarith

end
end UnionClosed040111.Cert
