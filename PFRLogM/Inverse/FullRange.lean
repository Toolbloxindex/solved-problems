module

public import PFRLogM.Inverse.Stability
public import PFRLogM.Inverse.Polynomial

/-!
# Inversion with a lower bound on the eighth power

Here η bounds the normalized cube average itself. Up to 11/12 we have
2η⁸ ≤ 1, so a factor of two costs at most eight powers of η. Above 11/12
the maximizing frequencies are linear by `large_cube_linear`.
-/

@[expose] public section

namespace PFRLogM.Inverse
open scoped BigOperators
open Finset
variable {p n : ℕ} {η C : ℝ}

private theorem small_threshold (hη : 0 < η) (hsmall : η ≤ 11/12) : 2 * η^8 ≤ 1 := by
  calc
    _ ≤ 2 * (11/12 : ℝ)^8 := by gcongr
    _ ≤ _ := by norm_num

private theorem cube_cover_bound (hc : (Nat.clog 2 p : ℝ) ≤ C)
    (hη : 0 < η) (hsmall : η ≤ 11/12) {r : ℝ} (hr : η^44 ≤ r) :
    η^(560*C) * (p * (16384/r^10)^C) ≤ 1 := by
  have hp : (p : ℝ) ≤ 2 ^ Nat.clog 2 p := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) p
  have h8 := small_threshold hη hsmall
  have hL : η^(8*C) * p ≤ 1 := by
    have hh := Real.rpow_le_rpow_of_exponent_ge hη (by linarith)
      (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 8))
    refine (mul_le_mul hh hp (by positivity) (by positivity)).trans ?_
    rw [Real.rpow_mul_natCast hη.le, ← mul_pow, mul_comm, Real.rpow_ofNat]
    exact pow_le_one₀ (by positivity) h8
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hk : η^552 * (16384/r^10) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    calc
      _ = (η^44)^10 * (2*η^8)^14 := by ring
      _ ≤ r^10 * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) hr 10)
        (pow_le_one₀ (by positivity) h8) (by positivity) (by positivity)
      _ = _ := mul_one _
  have hK := Real.rpow_le_one (by positivity) hk ((Nat.cast_nonneg _).trans hc)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hK
  rw [show 560*C = 8*C + 552*C by ring, Real.rpow_add hη, mul_mul_mul_comm]
  rw [← Real.rpow_ofNat η 552, ← Real.rpow_mul hη.le] at hK
  exact (mul_le_of_le_one_left (by positivity) hL).trans hK

variable [Fact p.Prime]

private theorem cube_linear_estimate (hc : (Nat.clog 2 p : ℝ) ≤ C) (hC : Cover p C)
    (hη : 0 < η) (hsmall : η ≤ 11/12) {f : V p n → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : η ≤ cube f) :
    ∃ (M : MatrixMap p n) (w : V p n), η^(78 + (560*C)*2) ≤ linearMean f M w := by
  have h8 := small_threshold hη hsmall
  let r := (η^9)^4 / 2
  have hr : η^44 ≤ r := by
    unfold r
    rw [show 44 = 9*4+8 by decide, pow_add, pow_mul]
    linarith [mul_le_mul_of_nonneg_left h8 (show 0 ≤ (η^9)^4 by positivity)]
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have ha : 2 * η^9 ≤ cube f := by
    rw [pow_succ]
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right h8 hη.le] : 2 * (η^8 * η) ≤ η) hu
  obtain ⟨M,w,hw⟩ := large_linearMean hf (pair_cover hC) (by positivity) hr'
    (by unfold r; ring) ha
  refine ⟨M, w, le_trans ?_ hw⟩
  let R := (p : ℝ) * (16384/r^10)^C
  have hR : η^(560*C)*R ≤ 1 := cube_cover_bound hc hη hsmall hr
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hRp : 0 < R := by unfold R; positivity
  change _ ≤ (η^9)^2 * r / (4*R^2)
  rw [le_div_iff₀ (by positivity), Real.rpow_add hη, Real.rpow_ofNat,
    Real.rpow_mul hη.le, Real.rpow_ofNat]
  calc
    _ = ((η^9)^2 * η^44) * ((2*η^8)^2 * (η^(560*C)*R)^2) := by ring
    _ ≤ ((η^9)^2 * η^44) * 1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) h8)).trans
        (pow_le_one₀ (by positivity) hR)
    _ ≤ _ := by rw [mul_one]; gcongr

/-- Invert a positive lower bound on the cube average, including the endpoint one. -/
theorem inverse_cube (hp : 3 ≤ p) (hc : (Nat.clog 2 p : ℝ) ≤ C) (hC : Cover p C)
    {e : ℝ} (he : 117 + 1680*C ≤ e) (hη : 0 < η) {f : V p n → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : η ≤ cube f) :
    ∃ q : MvPolynomial (Fin n) (ZMod p), q.totalDegree ≤ 2 ∧
      η^e ≤ ‖𝔼 x, f x * expc (MvPolynomial.eval x q)‖ := by
  have h1 : η ≤ 1 := hu.trans (Finset.expect_le univ_nonempty fun h _ =>
    Finset.expect_le univ_nonempty fun k _ => pow_le_one₀ (norm_nonneg _)
      ((norm_avg _).trans (Finset.expect_le univ_nonempty fun x _ =>
        deriv_le (deriv_le hf h) k x)))
  have hc0 : 0 ≤ C := (Nat.cast_nonneg _).trans hc
  have hl : ∃ (M : MatrixMap p n) (w : V p n), η^(78 + (560*C)*2) ≤ linearMean f M w := by
    rcases le_or_gt η (11/12) with hs|hs
    · exact cube_linear_estimate hc hC hη hs hf hu
    obtain ⟨M,hM⟩ := large_cube_linear hf (hs.trans_le hu)
    refine ⟨M, 0, le_trans ?_ (hu.trans hM)⟩
    exact Real.rpow_le_self_of_le_one hη.le h1 (by linarith)
  obtain ⟨M,w,hM⟩ := hl
  obtain ⟨u,hu'⟩ := phase_sq hp hf M w
  refine ⟨phasePoly M u, phase_degree M u, ?_⟩
  have hh : (𝔼 x, f x * expc (MvPolynomial.eval x (phasePoly M u))) = ft (chirp f M) u := by
    simp only [ft, phase_eval, qphase, expc_add, chirp, χ, mul_assoc]
  rw [hh]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) hM 3).trans hu')
  rw [← Real.rpow_mul_natCast hη.le, ← Real.rpow_mul_natCast hη.le]
  apply Real.rpow_le_rpow_of_exponent_ge hη h1
  push_cast
  linarith

theorem inverse_cube_log (hp : 3 ≤ p) (hη : 0 < η) {f : V p n → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : η ≤ cube f) :
    ∃ q : MvPolynomial (Fin n) (ZMod p), q.totalDegree ≤ 2 ∧
      η^(360965 * (Nat.clog 2 p : ℝ) - 138093) ≤ ‖𝔼 x, f x * expc (MvPolynomial.eval x q)‖ := by
  have hl : 1 ≤ Nat.clog 2 p := Nat.clog_pos (by decide) (by omega)
  have hl' : (1 : ℝ) ≤ Nat.clog 2 p := by exact_mod_cast hl
  exact inverse_cube hp (by linarith) (cover_log hp) (by linarith) hη hf hu

theorem inverse_cube_three (hη : 0 < η) {f : V 3 n → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : η ≤ cube f) :
    ∃ q : MvPolynomial (Fin n) (ZMod 3), q.totalDegree ≤ 2 ∧
      η^(153809/5 : ℝ) ≤ ‖𝔼 x, f x * expc (MvPolynomial.eval x q)‖ := by
  exact inverse_cube le_rfl (by rw [show Nat.clog 2 3 = 2 by decide]; norm_num)
    cover_three (by norm_num) hη hf hu

end PFRLogM.Inverse
