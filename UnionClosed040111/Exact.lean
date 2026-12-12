module

public import UnionClosed040111.DualCore
public import UnionClosed040111.Cert.Band22
public import UnionClosed040111.Continuum

@[expose] public section

namespace UnionClosed040111.Cert
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 150000

def branch (n e v a b c d w z l o i j k m : ℕ) :=
  Nat.beq n 0 || (Nat.ble n (P^2) && Nat.ble l v &&
    (if Nat.beq a l then
      Nat.ble ((a*z)^3) (w^2) && Nat.ble (e*(a^3+z^3+2*w)) (S*v^3)
    else cubic e v z a b c d o i j k m))

lemma branch_sound {n e v a b c d w z l o i j k m : ℕ}
    (h : branch n e v a b c d w z l o i j k m = true)
    (hd : 0 < v) (hz : z = v-l)
    (B : ℝ) (hnn : n = 0 → B ≤ 0) (he : n ≤ P^2 → (S:ℝ)*exp (4*B) ≤ e)
    (y : Dist Outcome) (hy : Normalized y v (five z a b c d))
    (x : Dist Outcome) (hac : AbsCont x y) (τ : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    post τ x y B := by
  simp only [branch,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  rcases h with hn|⟨⟨hn,hv⟩,h⟩
  · exact post_nonpos τ B hτ (hnn hn) x y hac
  by_cases ha : a = l
  · rw [ite_eq_left ha,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
    have hz0 : y.p none = (z:ℝ)/v := hy none
    have hsum : y.p none + total y = 1 := by
      have hh := y.sum_eq_one
      rw [Fintype.sum_option] at hh
      exact hh
    have hz' : 1-total y = (z:ℝ)/v := by linarith only [hz0,hsum]
    have ha' : total y = (a:ℝ)/v := by
      rw [ha]
      have hp : (v:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      rw [hz,Nat.cast_sub hv,sub_div,div_self hp] at hz'
      linarith only [hz']
    exact post_mono hτ.2
      (scalar_test hd h.1 h.2 (he hn) _ (total_mem y) ha' hz')
      (scalar_posterior x y hac τ hτ)
  · rw [ite_eq_right ha] at h
    exact cubic_sound h hd y hy B (he hn) x hac τ hτ

def dualRule (p q w e : ℕ) :=
  let v := common p q
  branch (num p q) e baseDen (v*entry p 2*entry q 2)
    (v*entry p 2*(N-entry q 2)) (v*(N-entry p 2)*entry q 2)
    (v*(N-entry p 2)*(N-entry q 2)) w (baseDen-v*N^2) (v*N^2) (w >>> 320)
    (field w 0 80) (field w 1 80) (field w 2 80) (field w 3 80)

lemma requested_nonpos {p q : ℕ} (hn : num p q = 0) : requested p q ≤ 0 := by
  have hh := Nat.sub_eq_zero_iff_le.mp (show posTerm p q - negTerm p q = 0 from hn)
  have h' : (posTerm p q:ℝ) ≤ negTerm p q := by exact_mod_cast hh
  have h0 : 4*requested p q ≤ 0 := by
    rw [request_eq]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h')) (Nat.cast_nonneg _)
  linarith only [h0]

lemma dual_rule {p q w e : ℕ} (h : dualRule p q w e = true)
    (he : num p q ≤ P^2 → (S:ℝ)*exp (4*requested p q) ≤ e)
    (y : Dist Outcome) (hy : Normalized y baseDen (probs p q))
    (x : Dist Outcome) (hac : AbsCont x y) (τ : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    post τ x y (requested p q) := by
  unfold dualRule at h
  exact branch_sound h (by decide +kernel) rfl (requested p q) requested_nonpos he y hy x hac τ hτ

end
end UnionClosed040111.Cert

namespace UnionClosed040111.Cert
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 150000

lemma checkDual_eq (p q w : ℕ) :
    checkDual p q w = dualRule p q w (expHi (2*num p q) (P^2)) := by
  simp only [checkDual, dualRule, branch, num, posTerm, negTerm, common, baseDen,
    Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq]
  rfl

theorem dual_sound {p q w : ℕ} (h : checkDual p q w = true)
    (y : Dist Outcome) (hy : Normalized y baseDen (probs p q))
    (x : Dist Outcome) (hac : AbsCont x y) (τ : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    post τ x y (requested p q) := by
  rw [checkDual_eq] at h
  exact dual_rule (p := p) (q := q) (w := w) (e := expHi (2*num p q) (P^2)) h
    exp_request y hy x hac τ hτ

theorem pair_posterior {b : Band} (h : Verified b) (i j : ℕ) (hij : i ≤ j) (hj : j < b.refs)
    (y : Dist Outcome) (hy : Normalized y baseDen (probs (refAt b i) (refAt b j)))
    (x : Dist Outcome) (hac : AbsCont x y) (τ : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    post τ x y (requested (refAt b i) (refAt b j)) := by
  obtain ⟨w,hw⟩ := h.dual_ok i (hij.trans_lt hj) j hij hj
  exact dual_sound (p := refAt b i) (q := refAt b j) (w := w) hw y hy x hac τ hτ

end
end UnionClosed040111.Cert

namespace UnionClosed040111.Cert
open Real
set_option Elab.async false
set_option maxHeartbeats 600000

theorem all_bands (e : ℝ) (hl : 3/10000 ≤ e) (hr : e ≤ log 2) :
    ∃ b : Band, Verified b ∧ b.lo/(N:ℝ) ≤ e ∧ e ≤ b.hi/(N:ℝ) :=
  continuum chain22 e hl hr

/-- A common band works for all forecasts, all node pairs and all ordered pairs
of references. The posterior law and its mixing parameter remain arbitrary. -/
theorem exact_certificate (e : ℝ) (hl : 3/10000 ≤ e) (hr : e ≤ log 2) :
    ∃ b : Band, b.lo/(N:ℝ) ≤ e ∧ e ≤ b.hi/(N:ℝ) ∧
    (∀ q : ℝ, q ∈ Set.Icc (0:ℝ) 1 →
      ∃ (i : ℕ) (θ : ℝ), i+1 < b.nodes ∧ θ ∈ Set.Icc (0:ℝ) 1 ∧
        q = (1-θ)*coord (node b i) + θ*coord (node b (i+1)) ∧
        (1-θ)*lower (node b i) + θ*lower (node b (i+1)) ≤ binEntropy q ∧
        binEntropy q ≤ (1-θ)*upper (node b i) + θ*upper (node b (i+1))) ∧
    (∀ i j : ℕ, i ≤ j → j < b.nodes → ∃ k u : ℕ, k < b.refs ∧
        checkGrid b (node b i) (node b j) (refAt b k) u = true ∧
        (1+1/10000000)*(upper (node b i) + upper (node b j))/2 +
          potential b (node b i) (node b j) + potential b (node b j) (node b i) ≤
          kernel (node b i) (node b j) (refAt b k) u) ∧
    (∀ i j : ℕ, i ≤ j → j < b.refs → ∀ y : Dist Outcome,
        Normalized y baseDen (probs (refAt b i) (refAt b j)) →
        ∀ x : Dist Outcome, AbsCont x y → ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 →
          post t x y (requested (refAt b i) (refAt b j))) := by
  obtain ⟨b,h,h1,h2⟩ := all_bands e hl hr
  exact ⟨b,h1,h2,round_forecast h,pointwise h,pair_posterior h⟩

end UnionClosed040111.Cert
