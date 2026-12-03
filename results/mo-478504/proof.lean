-- sprint: S126
-- model: gpt-6.2-sol
-- The projective quadric formulas adapt the earlier factory attempt.
import OMAStatements.S_mo_478504

open OMA.S_mo_478504
open Set Function Topology Filter
open scoped BigOperators ComplexConjugate

noncomputable section

namespace CartanIV

abbrev V (n : ℕ) := Fin n → ℂ
abbrev W (n : ℕ) := ℂ × ℂ × V n

def rad {n : ℕ} (z : V n) : ℝ := ∑ i, Complex.normSq (z i)
def Q {n : ℕ} (z : V n) : ℂ := cartanForm z z

lemma mem_D {n : ℕ} {z : V n} :
    z ∈ cartanDomain n ↔ 0 < 1 - 2 * rad z + Complex.normSq (Q z) ∧ rad z < 1 := Iff.rfl

lemma rad_nonneg {n : ℕ} (z : V n) : 0 ≤ rad z :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma rad_smul {n : ℕ} (c : ℂ) (z : V n) :
    rad (c • z) = Complex.normSq c * rad z := by
  simp [rad, Pi.smul_apply, Complex.normSq_mul, Finset.mul_sum]

lemma Q_smul {n : ℕ} (c : ℂ) (z : V n) : Q (c • z) = c ^ 2 * Q z := by
  simp only [Q, cartanForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma norm_Q_le {n : ℕ} (z : V n) : ‖Q z‖ ≤ rad z := by
  unfold Q cartanForm rad
  calc
    ‖∑ i, z i * z i‖ ≤ ∑ i, ‖z i * z i‖ := norm_sum_le _ _
    _ = _ := by simp [norm_mul, Complex.normSq_eq_norm_sq, pow_two]

lemma zero_D (n : ℕ) : (0 : V n) ∈ cartanDomain n := by
  norm_num [mem_D, rad, Q, cartanForm]

lemma smul_D {n : ℕ} {z : V n} (hz : z ∈ cartanDomain n) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    c • z ∈ cartanDomain n := by
  rw [mem_D] at hz ⊢
  rw [rad_smul, Q_smul, Complex.normSq_mul, map_pow]
  have hc' : Complex.normSq c ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg c]
  have hs : Complex.normSq (Q z) ≤ rad z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_Q_le z, rad_nonneg z, norm_nonneg (Q z)]
  constructor
  · have hb : 0 ≤ 2 * rad z - (1 + Complex.normSq c) * Complex.normSq (Q z) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc') (Complex.normSq_nonneg (Q z))]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc') hb]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hc') (rad_nonneg z)]

lemma continuous_rad {n : ℕ} : Continuous (rad : V n → ℝ) :=
  continuous_finset_sum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

lemma analytic_Q {n : ℕ} (z : V n) : AnalyticAt ℂ Q z := by
  unfold Q cartanForm
  have h : AnalyticAt ℂ (∑ i : Fin n, fun w : V n => w i * w i) z :=
    Finset.analyticAt_sum Finset.univ fun i _ => by
      have h := (ContinuousLinearMap.proj i : V n →L[ℂ] ℂ).analyticAt z
      exact h.mul h
  have he : (∑ i : Fin n, fun w : V n => w i * w i) =
      (fun w : V n => ∑ i, w i * w i) := by
    funext w
    exact Finset.sum_apply w Finset.univ _
  rwa [he] at h

lemma open_D (n : ℕ) : IsOpen (cartanDomain n) := by
  have hQ : Continuous (Q : V n → ℂ) := continuous_iff_continuousAt.mpr fun z =>
    (analytic_Q z).continuousAt
  exact (isOpen_lt continuous_const
    ((continuous_const.sub (continuous_const.mul continuous_rad)).add
      (Complex.continuous_normSq.comp hQ))).inter
    (isOpen_lt continuous_rad continuous_const)

lemma preconnected_D (n : ℕ) : IsPreconnected (cartanDomain n) := by
  have hs : StarConvex ℝ (0 : V n) (cartanDomain n) := by
    intro z hz a b ha hb hab
    have h : ‖(b : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]; linarith
    rw [smul_zero,zero_add]
    have he : b • z = (b : ℂ) • z := by funext i; rfl
    rw [he]
    exact smul_D hz h
  exact (IsPathConnected.isConnected (hs.isPathConnected (zero_D n))).isPreconnected

def B {n : ℕ} (x y : W n) : ℂ :=
  x.1 * y.1 + x.2.1 * y.2.1 - cartanForm x.2.2 y.2.2

def J {n : ℕ} (x : W n) : W n := (conj x.1, conj x.2.1, fun i => conj (x.2.2 i))

lemma B_comm {n : ℕ} (x y : W n) : B x y = B y x := by
  simp [B, cartanForm, mul_comm]

lemma B_add {n : ℕ} (x y z : W n) : B (x + y) z = B x z + B y z := by
  simp only [B, Prod.fst_add, Prod.snd_add, cartanForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma B_smul {n : ℕ} (c : ℂ) (x y : W n) : B (c • x) y = c * B x y := by
  change c * x.1 * y.1 + c * x.2.1 * y.2.1 - (∑ i, (c * x.2.2 i) * y.2.2 i) =
    c * (x.1 * y.1 + x.2.1 * y.2.1 - (∑ i, x.2.2 i * y.2.2 i))
  simp only [mul_sub,mul_add,Finset.mul_sum,mul_assoc]

lemma B_sub {n : ℕ} (x y z : W n) : B (x - y) z = B x z - B y z := by
  rw [sub_eq_add_neg, B_add, ← neg_one_smul ℂ y, B_smul]
  ring

lemma B_J {n : ℕ} (x y : W n) : B (J x) (J y) = conj (B x y) := by
  simp [B, J, cartanForm, map_sum]

@[simp] lemma J_J {n : ℕ} (x : W n) : J (J x) = x := by
  ext <;> simp [J]

lemma J_add {n : ℕ} (x y : W n) : J (x + y) = J x + J y := by
  ext <;> simp [J]

lemma J_sub {n : ℕ} (x y : W n) : J (x - y) = J x - J y := by
  ext <;> simp [J]

lemma J_smul {n : ℕ} (c : ℂ) (x : W n) : J (c • x) = conj c • J x := by
  ext <;> simp [J]

def height {n : ℕ} (x : W n) : ℝ := Complex.normSq x.1 + Complex.normSq x.2.1 - rad x.2.2

lemma B_herm {n : ℕ} (x : W n) : B x (J x) = (height x : ℂ) := by
  simp [B, J, cartanForm, height, rad, Complex.mul_conj]

def lift {n : ℕ} (z : V n) : W n :=
  ((1 + Q z) / 2, Complex.I * (1 - Q z) / 2, z)

def d {n : ℕ} (x : W n) : ℂ := x.1 - Complex.I * x.2.1
def u {n : ℕ} (x : W n) : ℂ := x.1 + Complex.I * x.2.1

lemma d_lift {n : ℕ} (z : V n) : d (lift z) = 1 := by
  simp only [d, lift]
  linear_combination ((Q z - 1) / 2) * Complex.I_sq

lemma u_lift {n : ℕ} (z : V n) : u (lift z) = Q z := by
  simp only [u, lift]
  linear_combination ((1 - Q z) / 2) * Complex.I_sq

lemma B_diag {n : ℕ} (x : W n) : B x x = d x * u x - Q x.2.2 := by
  unfold B d u Q
  linear_combination (x.2.1 ^ 2) * Complex.I_sq

lemma lift_null {n : ℕ} (z : V n) : B (lift z) (lift z) = 0 := by
  rw [B_diag, d_lift, u_lift, one_mul]
  exact sub_self _

lemma normSq_du {n : ℕ} (x : W n) :
    Complex.normSq (d x) + Complex.normSq (u x) =
      2 * (Complex.normSq x.1 + Complex.normSq x.2.1) := by
  simp [d, u, Complex.normSq_add, Complex.normSq_sub, Complex.normSq_mul]
  ring

lemma height_lift {n : ℕ} (z : V n) :
    2 * height (lift z) = 1 - 2 * rad z + Complex.normSq (Q z) := by
  have h := normSq_du (lift z)
  rw [d_lift, u_lift, map_one] at h
  change 1 + Complex.normSq (Q z) =
    2 * (Complex.normSq (lift z).1 + Complex.normSq (lift z).2.1) at h
  unfold height
  change 2 * (Complex.normSq (lift z).1 + Complex.normSq (lift z).2.1 - rad z) = _
  linarith

lemma chart_separate {n : ℕ} {x : W n} (hx : B x x = 0) (hh : 0 < height x) :
    ‖d x‖ ≠ ‖u x‖ := by
  intro he
  have hq : d x * u x = Q x.2.2 := by rw [B_diag, sub_eq_zero] at hx; exact hx
  have hr := norm_Q_le x.2.2
  rw [← hq, norm_mul, ← he] at hr
  have hd := normSq_du x
  simp only [Complex.normSq_eq_norm_sq, ← he] at hd
  unfold height at hh
  simp only [Complex.normSq_eq_norm_sq] at hh
  nlinarith

lemma d_smul {n : ℕ} (c : ℂ) (x : W n) : d (c • x) = c * d x := by
  change c * x.1 - Complex.I * (c * x.2.1) = c * (x.1 - Complex.I * x.2.1)
  ring

lemma u_smul {n : ℕ} (c : ℂ) (x : W n) : u (c • x) = c * u x := by
  change c * x.1 + Complex.I * (c * x.2.1) = c * (x.1 + Complex.I * x.2.1)
  ring

lemma height_smul {n : ℕ} (c : ℂ) (x : W n) :
    height (c • x) = Complex.normSq c * height x := by
  change Complex.normSq (c * x.1) + Complex.normSq (c * x.2.1) - rad (c • x.2.2) =
    Complex.normSq c * (Complex.normSq x.1 + Complex.normSq x.2.1 - rad x.2.2)
  simp only [Complex.normSq_mul, rad_smul]
  ring

def chart {n : ℕ} (x : W n) : V n := (d x)⁻¹ • x.2.2

lemma reconstruct {n : ℕ} {x : W n} (h : B x x = 0) (hd : d x ≠ 0) :
    lift (chart x) = (d x)⁻¹ • x := by
  have hq : d x * u x = Q x.2.2 := by rwa [B_diag, sub_eq_zero] at h
  have he : Q (chart x) = (d x)⁻¹ * u x := by
    rw [chart, Q_smul, ← hq]
    field_simp
  apply Prod.ext
  · change (1 + Q (chart x)) / 2 = (d x)⁻¹ * x.1
    rw [he]
    field_simp [hd]
    unfold d u
    ring
  · apply Prod.ext
    · change Complex.I * (1 - Q (chart x)) / 2 = (d x)⁻¹ * x.2.1
      rw [he]
      field_simp [hd]
      unfold d u
      linear_combination -2 * x.2.1 * Complex.I_sq
    · rfl

lemma chart_D {n : ℕ} {x : W n} (hx : B x x = 0) (hh : 0 < height x)
    (hs : ‖u x‖ < ‖d x‖) : chart x ∈ cartanDomain n := by
  have hd : d x ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hs)
  rw [mem_D, ← height_lift, reconstruct hx hd, height_smul]
  refine ⟨mul_pos (by norm_num) (mul_pos (Complex.normSq_pos.mpr (inv_ne_zero hd)) hh), ?_⟩
  have hdu := normSq_du x
  unfold height at hh
  have hlt : Complex.normSq (u x) < Complex.normSq (d x) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (u x)]
  have hr : rad x.2.2 < Complex.normSq (d x) := by linarith
  rw [chart, rad_smul, Complex.normSq_inv, ← div_eq_inv_mul]
  exact (div_lt_one (Complex.normSq_pos.mpr hd)).mpr hr


lemma B_add_right {n : ℕ} (x y z : W n) : B x (y + z) = B x y + B x z := by
  rw [B_comm x, B_add, B_comm y, B_comm z]

lemma B_sub_right {n : ℕ} (x y z : W n) : B x (y - z) = B x y - B x z := by
  rw [B_comm x, B_sub, B_comm y, B_comm z]

lemma B_smul_right {n : ℕ} (c : ℂ) (x y : W n) : B x (c • y) = c * B x y := by
  rw [B_comm x, B_smul, B_comm y]

def reflect {n : ℕ} (v : W n) : W n →ₗ[ℂ] W n where
  toFun x := x - (2 * B x v / B v v) • v
  map_add' x y := by
    simp only [B_add, mul_add, add_div, add_smul]
    abel
  map_smul' c x := by
    simp only [B_smul, smul_sub, smul_smul, RingHom.id_apply]
    congr 2
    ring

lemma reflect_apply {n : ℕ} (v x : W n) :
    reflect v x = x - (2 * B x v / B v v) • v := rfl

lemma reflect_fix {n : ℕ} {v x : W n} (h : B x v = 0) : reflect v x = x := by
  simp [reflect_apply, h]

lemma reflect_invol {n : ℕ} {v : W n} (hv : B v v ≠ 0) (x : W n) :
    reflect v (reflect v x) = x := by
  have h : B (reflect v x) v = -B x v := by
    rw [reflect_apply, B_sub, B_smul]
    field_simp
    ring
  rw [reflect_apply v (reflect v x), h, reflect_apply]
  simp only [mul_neg, neg_div, neg_smul]
  abel

lemma reflect_B {n : ℕ} {v : W n} (hv : B v v ≠ 0) (x y : W n) :
    B (reflect v x) (reflect v y) = B x y := by
  simp only [reflect_apply, B_sub, B_sub_right, B_smul, B_smul_right]
  rw [B_comm v y]
  field_simp
  ring

lemma reflect_J {n : ℕ} {v : W n} (hv : J v = v) (x : W n) :
    reflect v (J x) = J (reflect v x) := by
  have h₁ := B_J x v
  have h₂ := B_J v v
  rw [hv] at h₁ h₂
  rw [reflect_apply, reflect_apply, J_sub, J_smul, hv, h₁, map_div₀, map_mul, ← h₂]
  rw [show conj (2 : ℂ) = 2 from map_ofNat _ _]

def reflector {n : ℕ} (v : W n) (hv : B v v ≠ 0) : W n ≃ₗ[ℂ] W n :=
  { reflect v with
    invFun := reflect v
    left_inv := reflect_invol hv
    right_inv := reflect_invol hv }

def IsRealIso {n : ℕ} (T : W n ≃ₗ[ℂ] W n) : Prop :=
  (∀ x y, B (T x) (T y) = B x y) ∧ (∀ x, T (J x) = J (T x))

lemma reflector_iso {n : ℕ} {v : W n} (hv : B v v ≠ 0) (hr : J v = v) :
    IsRealIso (reflector v hv) :=
  ⟨reflect_B hv, reflect_J hr⟩

lemma iso_trans {n : ℕ} {T S : W n ≃ₗ[ℂ] W n}
    (hT : IsRealIso T) (hS : IsRealIso S) : IsRealIso (T.trans S) :=
  ⟨fun x y => (hS.1 _ _).trans (hT.1 _ _), fun x => by
    change S (T (J x)) = J (S (T x))
    rw [hT.2, hS.2]⟩

lemma iso_symm {n : ℕ} {T : W n ≃ₗ[ℂ] W n} (hT : IsRealIso T) :
    IsRealIso T.symm := by
  constructor
  · intro x y
    simpa using (hT.1 (T.symm x) (T.symm y)).symm
  · intro x
    apply T.injective
    simp only [LinearEquiv.apply_symm_apply, hT.2]

lemma iso_height {n : ℕ} {T : W n ≃ₗ[ℂ] W n} (hT : IsRealIso T) (x : W n) :
    height (T x) = height x := by
  have h := hT.1 x (J x)
  rw [hT.2, B_herm, B_herm] at h
  exact_mod_cast h

lemma exists_iso_move {n : ℕ} {x y : W n} (hx : J x = x) (hy : J y = y)
    (h : B x x = B y y) (hn : B x x ≠ 0) :
    ∃ T : W n ≃ₗ[ℂ] W n, IsRealIso T ∧ T x = y ∧
      ∀ z, B z x = 0 → B z y = 0 → T z = z := by
  have hdiff : B (x - y) (x - y) = 2 * (B x x - B x y) := by
    rw [B_sub, B_sub_right, B_sub_right, B_comm y x, ← h]
    ring
  by_cases hv : B (x - y) (x - y) = 0
  · have hs : B (x + y) (x + y) = 2 * (B x x + B x y) := by
      rw [B_add, B_add_right, B_add_right, B_comm y x, ← h]
      ring
    have hc : B x x = B x y := by
      rw [hdiff, mul_eq_zero, sub_eq_zero] at hv
      exact hv.resolve_left (by norm_num)
    have hne : B (x + y) (x + y) ≠ 0 := by
      rw [hs, ← hc, ← two_mul]
      exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hn)
    have hny : B y y ≠ 0 := h ▸ hn
    refine ⟨(reflector (x + y) hne).trans (reflector y hny),
      iso_trans (reflector_iso hne (by rw [J_add, hx, hy])) (reflector_iso hny hy), ?_, ?_⟩
    · change reflect y (reflect (x + y) x) = y
      have he : reflect (x + y) x = -y := by
        rw [reflect_apply, B_add_right, ← hs, div_self hne, one_smul]
        abel
      rw [he, reflect_apply, ← neg_one_smul ℂ y, B_smul]
      have hcalc : 2 * (-1 * B y y) / B y y = -2 := by field_simp
      rw [hcalc]
      module
    · intro z hz hz'
      change reflect y (reflect (x + y) z) = z
      have hm : B z (x + y) = 0 := by rw [B_add_right,hz,hz',add_zero]
      rw [reflect_fix hm, reflect_fix hz']
  · refine ⟨reflector (x - y) hv, reflector_iso hv (by rw [J_sub, hx, hy]), ?_, ?_⟩
    · change reflect (x - y) x = y
      rw [reflect_apply, B_sub_right, ← hdiff, div_self hv, one_smul]
      abel
    · intro z hz hz'
      exact reflect_fix (by rw [B_sub_right, hz, hz', sub_zero])

def realPart {n : ℕ} (w : W n) : W n := (1 / 2 : ℂ) • (w + J w)
def imagPart {n : ℕ} (w : W n) : W n := (-Complex.I / 2 : ℂ) • (w - J w)

lemma realPart_real {n : ℕ} (w : W n) : J (realPart w) = realPart w := by
  rw [realPart, J_smul, J_add, J_J, add_comm]
  simp only [map_div₀,map_one,map_ofNat]

lemma imagPart_real {n : ℕ} (w : W n) : J (imagPart w) = imagPart w := by
  rw [imagPart, J_smul, J_sub, J_J, ← neg_sub w (J w), smul_neg, ← neg_smul]
  simp only [map_div₀,map_neg,map_ofNat,Complex.conj_I,neg_neg,neg_div]

lemma split_parts {n : ℕ} (w : W n) : realPart w + Complex.I • imagPart w = w := by
  rw [realPart, imagPart, smul_smul]
  have h : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  rw [h, ← smul_add]
  have he : w + J w + (w - J w) = (2 : ℂ) • w := by rw [two_smul]; abel
  rw [he, smul_smul]
  norm_num

lemma parts_B {n : ℕ} {w : W n} (hw : B w w = 0) :
    B (realPart w) (realPart w) = (height w : ℂ) / 2 ∧
    B (imagPart w) (imagPart w) = (height w : ℂ) / 2 ∧
    B (imagPart w) (realPart w) = 0 := by
  have hj : B (J w) (J w) = 0 := by rw [B_J, hw, map_zero]
  have hc : B (J w) w = (height w : ℂ) := (B_comm _ _).trans (B_herm _)
  simp only [realPart, imagPart, B_smul, B_smul_right, B_add, B_add_right, B_sub,
    B_sub_right, hw, hj, hc, B_herm, zero_add, add_zero, sub_zero, zero_sub]
  refine ⟨by ring, ?_, by ring⟩
  linear_combination (-(height w : ℂ) / 2) * Complex.I_sq

lemma move_lift {n : ℕ} {a : V n} (ha : a ∈ cartanDomain n) :
    ∃ (T : W n ≃ₗ[ℂ] W n) (c : ℂ), IsRealIso T ∧ c ≠ 0 ∧
      T (lift a) = c • lift (0 : V n) := by
  let w := lift a
  have hh : 0 < height w := by linarith [height_lift a, (mem_D.mp ha).1]
  let r : ℝ := Real.sqrt (height w / 2)
  have hr : r ^ 2 = height w / 2 := Real.sq_sqrt (by positivity)
  have hp : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr' : (r : ℂ) ^ 2 = (height w : ℂ) / 2 := by exact_mod_cast hr
  let e : W n := (r, 0, 0)
  let f : W n := (0, r, 0)
  have he : B e e = (height w : ℂ) / 2 := by simpa [e, B, cartanForm, pow_two] using hr'
  have hf : B f f = (height w : ℂ) / 2 := by simpa [f, B, cartanForm, pow_two] using hr'
  have hfe : B e f = 0 := by simp [e, f, B, cartanForm]
  have hne : (height w : ℂ) / 2 ≠ 0 := by exact_mod_cast (ne_of_gt (show 0 < height w / 2 by positivity))
  obtain ⟨hx, hy, hxy⟩ := parts_B (lift_null a)
  obtain ⟨T, hT, hTe, _⟩ :=
    exists_iso_move (realPart_real w) (show J e = e by ext <;> simp [e, J])
      (hx.trans he.symm) (hx ▸ hne)
  have hTy : B (T (imagPart w)) (T (imagPart w)) = (height w : ℂ) / 2 :=
    (hT.1 _ _).trans hy
  obtain ⟨S, hS, hSf, hfix⟩ := exists_iso_move
    (show J (T (imagPart w)) = T (imagPart w) by rw [← hT.2, imagPart_real])
    (show J f = f by ext <;> simp [f, J])
    (hTy.trans hf.symm) (hTy ▸ hne)
  have hSe : S e = e := by
    apply hfix _ _ hfe
    rw [← hTe, hT.1, B_comm]
    exact hxy
  refine ⟨T.trans S, 2 * (r : ℂ), iso_trans hT hS,
    mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne'), ?_⟩
  change S (T w) = _
  conv_lhs => rw [← split_parts w]
  change S (T (realPart w + Complex.I • imagPart w)) = _
  rw [map_add, map_smul, map_add, map_smul, hTe, hSe, hSf]
  ext <;> simp [e, f, lift, Q, cartanForm, smul_eq_mul] <;> ring

lemma analytic_lift {n : ℕ} (z : V n) : AnalyticAt ℂ (lift : V n → W n) z := by
  apply AnalyticAt.prod
  · exact (analyticAt_const.add (analytic_Q z)).div_const
  · apply AnalyticAt.prod
    · exact (analyticAt_const.mul (analyticAt_const.sub (analytic_Q z))).div_const
    · exact analyticAt_id

lemma continuous_lift {n : ℕ} : Continuous (lift : V n → W n) :=
  continuous_iff_continuousAt.mpr fun z => (analytic_lift z).continuousAt

lemma d_analytic {n : ℕ} (z : W n) : AnalyticAt ℂ (d : W n → ℂ) z := by
  exact ((ContinuousLinearMap.fst ℂ ℂ (ℂ × V n)).analyticAt z).sub
    (analyticAt_const.mul (((ContinuousLinearMap.fst ℂ ℂ (V n)).analyticAt z.2).comp
      ((ContinuousLinearMap.snd ℂ ℂ (ℂ × V n)).analyticAt z)))

lemma d_continuous {n : ℕ} : Continuous (d : W n → ℂ) :=
  continuous_iff_continuousAt.mpr fun z => (d_analytic z).continuousAt

lemma u_continuous {n : ℕ} : Continuous (u : W n → ℂ) :=
  continuous_fst.add (continuous_const.mul (continuous_fst.comp continuous_snd))

lemma height_continuous {n : ℕ} : Continuous (height : W n → ℝ) :=
  ((Complex.continuous_normSq.comp continuous_fst).add
    (Complex.continuous_normSq.comp (continuous_fst.comp continuous_snd))).sub
      (continuous_rad.comp (continuous_snd.comp continuous_snd))

def normalized {n : ℕ} (T : W n ≃ₗ[ℂ] W n) (z : V n) : V n :=
  chart (T (lift z))

def normalizationDomain {n : ℕ} (T : W n ≃ₗ[ℂ] W n) : Set (V n) :=
  {z | d (T (lift z)) ≠ 0}

lemma normalizationDomain_open {n : ℕ} (T : W n ≃ₗ[ℂ] W n) :
    IsOpen (normalizationDomain T) :=
  isOpen_ne.preimage
    (d_continuous.comp (T.toLinearMap.continuous_of_finiteDimensional.comp continuous_lift))

lemma normalized_analytic {n : ℕ} (T : W n ≃ₗ[ℂ] W n) :
    AnalyticOnNhd ℂ (normalized T) (normalizationDomain T) := by
  intro z hz
  let L : W n →L[ℂ] W n := T.toLinearMap.toContinuousLinearMap
  have ht : AnalyticAt ℂ (fun w => T (lift w)) z :=
    (L.analyticAt (lift z)).comp (analytic_lift z)
  have hd : AnalyticAt ℂ (d ∘ fun w : V n => T (lift w)) z :=
    AnalyticAt.comp (g := d) (f := fun w : V n => T (lift w)) (d_analytic (T (lift z))) ht
  let P : W n →L[ℂ] V n := (ContinuousLinearMap.snd ℂ ℂ (V n)).comp
    (ContinuousLinearMap.snd ℂ ℂ (ℂ × V n))
  have hproj : AnalyticAt ℂ (P ∘ fun w : V n => T (lift w)) z :=
    AnalyticAt.comp (g := P) (f := fun w : V n => T (lift w))
      (P.analyticAt (T (lift z))) ht
  exact (hd.inv hz).smul hproj

lemma lift_chart_positive {n : ℕ} {a : V n} (ha : a ∈ cartanDomain n) :
    ‖u (lift a)‖ < ‖d (lift a)‖ := by
  rw [d_lift, u_lift, norm_one]
  exact (norm_Q_le a).trans_lt (mem_D.mp ha).2

lemma sign_of_seed {n : ℕ} {T : W n ≃ₗ[ℂ] W n} (hT : IsRealIso T)
    {a b : V n} (ha : a ∈ cartanDomain n) (hb : b ∈ cartanDomain n) {c : ℂ}
    (hc : c ≠ 0) (hseed : T (lift a) = c • lift b) :
    ∀ z ∈ cartanDomain n, ‖u (T (lift z))‖ < ‖d (T (lift z))‖ := by
  let P : Set (V n) := {z | ‖u (T (lift z))‖ < ‖d (T (lift z))‖}
  let N : Set (V n) := {z | ‖d (T (lift z))‖ < ‖u (T (lift z))‖}
  have hh : Continuous (fun z => T (lift z)) :=
    T.toLinearMap.continuous_of_finiteDimensional.comp continuous_lift
  have h1 := (u_continuous.comp hh).norm
  have h2 := (d_continuous.comp hh).norm
  have hP : IsOpen P := isOpen_lt h1 h2
  have hN : IsOpen N := isOpen_lt h2 h1
  have hx : Disjoint P N := Set.disjoint_left.mpr fun z hp hn => by
    change ‖u (T (lift z))‖ < ‖d (T (lift z))‖ at hp
    change ‖d (T (lift z))‖ < ‖u (T (lift z))‖ at hn
    exact lt_asymm hp hn
  have hcov : cartanDomain n ⊆ P ∪ N := by
    intro z hz
    have hnull : B (T (lift z)) (T (lift z)) = 0 := (hT.1 _ _).trans (lift_null z)
    have hheight : 0 < height (T (lift z)) := by
      rw [iso_height hT]
      linarith [height_lift z,(mem_D.mp hz).1]
    exact (ne_iff_lt_or_gt.mp (chart_separate hnull hheight).symm)
  have hapos : a ∈ P := by
    change ‖u (T (lift a))‖ < ‖d (T (lift a))‖
    rw [hseed,u_smul,d_smul,norm_mul,norm_mul]
    exact mul_lt_mul_of_pos_left (lift_chart_positive hb) (norm_pos_iff.mpr hc)
  rcases (preconnected_D n).subset_or_subset hP hN hx hcov with h | h
  · exact fun z hz => h hz
  · exact False.elim (Set.disjoint_left.mp hx hapos (h ha))

lemma rad_eq_zero {n : ℕ} {z : V n} (hz : rad z = 0) : z = 0 := by
  funext i
  have h : Complex.normSq (z i) ≤ rad z :=
    Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (z j)) (Finset.mem_univ i)
  rw [hz] at h
  exact Complex.normSq_eq_zero.mp (le_antisymm h (Complex.normSq_nonneg _))

lemma chart_denom_on_closure {n : ℕ} {T : W n ≃ₗ[ℂ] W n} (hT : IsRealIso T)
    (hs : ∀ z ∈ cartanDomain n, ‖u (T (lift z))‖ < ‖d (T (lift z))‖) :
    closure (cartanDomain n) ⊆ normalizationDomain T := by
  let L := fun z : V n => T (lift z)
  have hL : Continuous L := T.toLinearMap.continuous_of_finiteDimensional.comp continuous_lift
  have hclosed : IsClosed {z | ‖u (L z)‖ ≤ ‖d (L z)‖ ∧ 0 ≤ height (L z)} :=
    (isClosed_le (u_continuous.comp hL).norm (d_continuous.comp hL).norm).inter
      (isClosed_le continuous_const (height_continuous.comp hL))
  have hcontain : cartanDomain n ⊆ {z | ‖u (L z)‖ ≤ ‖d (L z)‖ ∧ 0 ≤ height (L z)} := by
    intro z hz
    refine ⟨le_of_lt (hs z hz),?_⟩
    change 0 ≤ height (T (lift z))
    rw [iso_height hT]
    linarith [height_lift z,(mem_D.mp hz).1]
  intro z hz hd
  change d (L z) = 0 at hd
  obtain ⟨hs',hh⟩ := closure_minimal hcontain hclosed hz
  have hu : u (L z) = 0 := norm_eq_zero.mp (le_antisymm (by simpa only [hd,norm_zero] using hs')
    (norm_nonneg _))
  have hFirst : (L z).1 = 0 := by
    unfold d at hd
    unfold u at hu
    linear_combination (hd + hu) / 2
  have hSecond : (L z).2.1 = 0 := by
    unfold d at hd
    rw [hFirst,zero_sub,neg_eq_zero,mul_eq_zero] at hd
    exact hd.resolve_left Complex.I_ne_zero
  have hr : rad (L z).2.2 = 0 := by
    change 0 ≤ Complex.normSq (L z).1 + Complex.normSq (L z).2.1 - rad (L z).2.2 at hh
    rw [hFirst,hSecond,map_zero,zero_add,zero_sub,neg_nonneg] at hh
    exact le_antisymm hh (rad_nonneg _)
  have hz0 : L z = 0 := Prod.ext hFirst (Prod.ext hSecond (rad_eq_zero hr))
  have hz' : lift z = 0 := T.map_eq_zero_iff.mp hz0
  have h := d_lift z
  rw [hz'] at h
  simpa [d] using h

lemma chart_scaled_lift {n : ℕ} (z : V n) {c : ℂ} (hc : c ≠ 0) :
    chart (c • lift z) = z := by
  unfold chart
  rw [d_smul,d_lift,mul_one]
  change c⁻¹ • (c • z) = z
  exact inv_smul_smul₀ hc z

lemma invert_normalized {n : ℕ} {T : W n ≃ₗ[ℂ] W n} (hT : IsRealIso T)
    {z : V n} (hz : z ∈ normalizationDomain T) :
    normalized T.symm (normalized T z) = z := by
  unfold normalized
  rw [reconstruct ((hT.1 _ _).trans (lift_null z)) hz, map_smul,
    LinearEquiv.symm_apply_apply]
  exact chart_scaled_lift z (inv_ne_zero hz)

structure CartanNormalization (n : ℕ) (a : V n) where
  forward : V n → V n
  backward : V n → V n
  neighborhood : Set (V n)
  forward_maps : MapsTo forward (cartanDomain n) (cartanDomain n)
  backward_maps : MapsTo backward (cartanDomain n) (cartanDomain n)
  inverses : InvOn backward forward (cartanDomain n) (cartanDomain n)
  forward_analytic : AnalyticOnNhd ℂ forward (cartanDomain n)
  open_neighborhood : IsOpen neighborhood
  neighborhood_closure : closure (cartanDomain n) ⊆ neighborhood
  backward_analytic : AnalyticOnNhd ℂ backward neighborhood
  at_point : forward a = 0

lemma exists_normalization {n : ℕ} {a : V n} (ha : a ∈ cartanDomain n) :
    Nonempty (CartanNormalization n a) := by
  obtain ⟨T,c,hT,hc,he⟩ := move_lift ha
  have hInv : T.symm (lift (0 : V n)) = c⁻¹ • lift a := by
    apply T.injective
    rw [LinearEquiv.apply_symm_apply,map_smul,he,smul_smul,inv_mul_cancel₀ hc,one_smul]
  have hS := iso_symm hT
  have hs := sign_of_seed hT ha (zero_D n) hc he
  have ht := sign_of_seed hS (zero_D n) ha (inv_ne_zero hc) hInv
  have hf := chart_denom_on_closure hT hs
  have hb := chart_denom_on_closure hS ht
  have hmaps {L : W n ≃ₗ[ℂ] W n} (hL : IsRealIso L)
      (hs' : ∀ z ∈ cartanDomain n, ‖u (L (lift z))‖ < ‖d (L (lift z))‖) :
      MapsTo (normalized L) (cartanDomain n) (cartanDomain n) := by
    intro z hz
    unfold normalized
    apply chart_D ((hL.1 _ _).trans (lift_null z)) ?_ (hs' z hz)
    rw [iso_height hL]
    linarith [height_lift z,(mem_D.mp hz).1]
  refine ⟨⟨normalized T,normalized T.symm,normalizationDomain T.symm,
    hmaps hT hs,hmaps hS ht,?_,(normalized_analytic T).mono (subset_closure.trans hf),
    normalizationDomain_open _,hb,normalized_analytic _,?_⟩⟩
  · exact ⟨fun z hz => invert_normalized hT (hf (subset_closure hz)),
      fun z hz => invert_normalized hS (hb (subset_closure hz))⟩
  · unfold normalized
    rw [he]
    exact chart_scaled_lift 0 hc

def realVector {n : ℕ} (z : V n) : Prop := ∀ i, (z i).im = 0

lemma ball_zero_iff {X : Type*} [NormedAddCommGroup X] {z : X} {r : ℝ} :
    z ∈ Metric.ball 0 r ↔ ‖z‖ < r := by rw [Metric.mem_ball, dist_zero_right]

lemma real_smul_vector {n : ℕ} {z : V n} (hz : realVector z) (r : ℝ) :
    realVector ((r : ℂ) • z) := by
  intro i
  simp [Pi.smul_apply, smul_eq_mul, Complex.mul_im, hz i]

lemma Q_real {n : ℕ} {z : V n} (hz : realVector z) : Q z = (rad z : ℂ) := by
  unfold Q cartanForm rad
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.mul_conj, Complex.conj_eq_iff_im.mpr (hz i)]

lemma real_unit_disk {n : ℕ} {z : V n} (hz : realVector z) (hr : rad z = 1)
    {t : ℂ} (ht : ‖t‖ < 1) : t • z ∈ cartanDomain n := by
  rw [mem_D, rad_smul, Q_smul, Q_real hz, hr, Complex.ofReal_one, mul_one, mul_one, map_pow]
  have h : Complex.normSq t < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg t]
  constructor
  · nlinarith [sq_pos_of_pos (show 0 < 1 - Complex.normSq t by linarith)]
  · exact h

lemma normSq_euclid {n : ℕ} (z : V n) :
    ‖(EuclideanSpace.equiv (Fin n) ℂ).symm z‖ ^ 2 = rad z := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [rad,Complex.normSq_eq_norm_sq]

lemma real_disk_rigidity {n : ℕ} {f : V n → V n}
    (hm : MapsTo f (cartanDomain n) (cartanDomain n))
    (hf : AnalyticOnNhd ℂ f (cartanDomain n))
    (h0 : f 0 = 0) (hD : HasFDerivAt f (ContinuousLinearMap.id ℂ (V n)) 0)
    {v : V n} (hv : realVector v) (hr : rad v = 1) :
    ∀ t : ℂ, ‖t‖ < 1 → f (t • v) = t • v := by
  let L := (EuclideanSpace.equiv (Fin n) ℂ).symm
  let F : ℂ → EuclideanSpace ℂ (Fin n) := fun t => L (f (t • v))
  have hl (t : ℂ) : AnalyticAt ℂ (fun c : ℂ => c • v) t :=
    analyticAt_id.smul analyticAt_const
  have ha : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    intro t ht
    have ht' := ball_zero_iff.mp ht
    have H₁ := AnalyticAt.comp (g := f) (f := fun c : ℂ => c • v)
      (hf _ (real_unit_disk hv hr ht')) (hl t)
    have H : AnalyticAt ℂ F t := AnalyticAt.comp (g := L) (f := fun c : ℂ => f (c • v))
      (L.toContinuousLinearMap.analyticAt (f (t • v))) H₁
    exact H.differentiableAt.differentiableWithinAt
  have hF0 : F 0 = 0 := by simp [F, h0]
  have hF : MapsTo F (Metric.ball 0 1) (Metric.closedBall (F 0) 1) := by
    intro t ht
    have hrad := (mem_D.mp (hm (real_unit_disk hv hr (ball_zero_iff.mp ht)))).2
    have hsq := normSq_euclid (f (t • v))
    rw [hF0, Metric.mem_closedBall, dist_zero_right]
    change ‖L (f (t • v))‖ ≤ 1
    nlinarith [norm_nonneg (L (f (t • v)))]
  have hDerL : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0 : ℂ)).smul_const v
  have hDerF : HasDerivAt (fun t : ℂ => f (t • v)) v 0 := by
    have h := hD.comp_hasDerivAt_of_eq 0 hDerL (by simp)
    simpa only [Function.comp_def, ContinuousLinearMap.id_apply] using h
  have hDer : HasDerivAt F (L v) 0 :=
    (L.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt 0 hDerF
  have hnorm : ‖L v‖ = 1 := by
    have hsq := normSq_euclid v
    nlinarith [norm_nonneg (L v)]
  have hfEq := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div ha hF
    (Metric.mem_ball_self (by norm_num) : (0 : ℂ) ∈ Metric.ball 0 1)
    (by simpa only [dslope_same,hDer.deriv,div_one] using hnorm)
  intro t ht
  apply L.injective
  have H := hfEq (ball_zero_iff.mpr ht)
  simpa only [F,hF0,zero_add,sub_zero,dslope_same,hDer.deriv,map_smul] using H

lemma real_points_rigidity {n : ℕ} {f : V n → V n}
    (hm : MapsTo f (cartanDomain n) (cartanDomain n))
    (hf : AnalyticOnNhd ℂ f (cartanDomain n))
    (h0 : f 0 = 0) (hD : HasFDerivAt f (ContinuousLinearMap.id ℂ (V n)) 0)
    {z : V n} (hz : z ∈ cartanDomain n) (hreal : realVector z) : f z = z := by
  by_cases he : z = 0
  · simpa only [he] using h0
  let r := Real.sqrt (rad z)
  have hpos : 0 < rad z := lt_of_le_of_ne (rad_nonneg z) (fun h => he (rad_eq_zero h.symm))
  have hr : r ^ 2 = rad z := Real.sq_sqrt (rad_nonneg z)
  have hposR : 0 < r := Real.sqrt_pos.mpr hpos
  have hr1 : r < 1 := by nlinarith [(mem_D.mp hz).2]
  let v : V n := ((r⁻¹ : ℝ) : ℂ) • z
  have hv : realVector v := real_smul_vector hreal r⁻¹
  have hvR : rad v = 1 := by
    change rad (((r⁻¹ : ℝ) : ℂ) • z) = 1
    rw [rad_smul, Complex.normSq_ofReal, ← hr]
    field_simp [hposR.ne']
  have hvz : (r : ℂ) • v = z := by
    change (r : ℂ) • ((↑(r⁻¹) : ℂ) • z) = z
    rw [Complex.ofReal_inv]
    exact smul_inv_smul₀ (by exact_mod_cast hposR.ne') z
  rw [← hvz]
  exact real_disk_rigidity hm hf h0 hD hv hvR r (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hposR]; exact hr1)

lemma real_plane_identity {n : ℕ} {f : V n → V n}
    (hf : AnalyticOnNhd ℂ f (cartanDomain n))
    (hr : ∀ z ∈ cartanDomain n, realVector z → f z = z) :
    EqOn f id (cartanDomain n) := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ((open_D n).mem_nhds (zero_D n))
  have heq : ∀ᶠ z : V n in 𝓝 0, f z = id z := by
    filter_upwards [Metric.ball_mem_nhds (0 : V n) (show 0 < ε / 4 by positivity)] with z hz
    let x : V n := fun i => (z i).re
    let y : V n := fun i => (z i).im
    have hx : ‖x‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => by
      change ‖((z i).re : ℂ)‖ ≤ ‖z‖
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm z i)
    have hy : ‖y‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => by
      change ‖((z i).im : ℂ)‖ ≤ ‖z‖
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm z i)
    let L : ℂ → V n := fun t => x + t • y
    have hmaps : MapsTo L (Metric.ball 0 2) (cartanDomain n) := by
      intro t ht
      apply hball
      rw [ball_zero_iff] at ht hz ⊢
      change ‖x + t • y‖ < ε
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul]
      nlinarith [mul_nonneg (norm_nonneg t) (sub_nonneg.mpr hy),
        mul_nonneg (sub_nonneg.mpr ht.le) (norm_nonneg z)]
    have hLa (t : ℂ) : AnalyticAt ℂ L t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hfa : AnalyticOnNhd ℂ (f ∘ L) (Metric.ball 0 2) :=
      fun w hw => (hf _ (hmaps hw)).comp (hLa w)
    have hCl : (0 : ℂ) ∈ closure ({t | (f ∘ L) t = L t} \ {0}) := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      let a := min 1 (δ / 2)
      have ha : 0 < a := lt_min (by norm_num) (by positivity)
      have ha1 : a ≤ 1 := min_le_left _ _
      have haδ : a < δ := (min_le_right _ _).trans_lt (by linarith)
      have hma : (a : ℂ) ∈ Metric.ball 0 2 := by
        rw [ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
        linarith
      have hreal : realVector (L (a : ℂ)) := by
        intro i
        simp [L,x,y,Pi.smul_apply,smul_eq_mul,Complex.mul_im]
      refine ⟨(a : ℂ),⟨hr _ (hmaps hma) hreal,?_⟩,?_⟩
      · simpa only [mem_singleton_iff, Complex.ofReal_eq_zero] using ha.ne'
      · rw [dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
        exact haδ
    have hident := hfa.eqOn_of_preconnected_of_mem_closure (fun t _ => hLa t)
      (convex_ball (0 : ℂ) 2).isPreconnected (Metric.mem_ball_self (by norm_num)) hCl
    have hI : Complex.I ∈ Metric.ball (0 : ℂ) 2 := by
      rw [ball_zero_iff,Complex.norm_I]
      norm_num
    have hval : L Complex.I = z := by
      funext i
      change (↑(z i).re : ℂ) + Complex.I * (↑(z i).im : ℂ) = z i
      rw [mul_comm Complex.I]
      exact Complex.re_add_im _
    have H := hident hI
    change f (L Complex.I) = L Complex.I at H
    simpa only [hval,id_eq] using H
  exact hf.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_id)
    (preconnected_D n) (zero_D n) heq

lemma cartan_identity {n : ℕ} {f : V n → V n}
    (hm : MapsTo f (cartanDomain n) (cartanDomain n))
    (hf : AnalyticOnNhd ℂ f (cartanDomain n))
    (h0 : f 0 = 0) (hD : HasFDerivAt f (ContinuousLinearMap.id ℂ (V n)) 0) :
    EqOn f id (cartanDomain n) :=
  real_plane_identity hf (fun _ hz hr => real_points_rigidity hm hf h0 hD hz hr)

lemma circle_equivariant {n : ℕ} {f g : V n → V n}
    (hmf : MapsTo f (cartanDomain n) (cartanDomain n))
    (hmg : MapsTo g (cartanDomain n) (cartanDomain n))
    (haf : AnalyticOnNhd ℂ f (cartanDomain n))
    (hag : AnalyticOnNhd ℂ g (cartanDomain n))
    (hi : InvOn g f (cartanDomain n) (cartanDomain n))
    (hf0 : f 0 = 0)
    {c : ℂ} (hc : ‖c‖ = 1) {z : V n} (hz : z ∈ cartanDomain n) :
    f (c • z) = c • f z := by
  let A := fderiv ℂ f (0 : V n)
  let B := fderiv ℂ g (0 : V n)
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hg0 : g 0 = 0 := by
    have H := hi.1 (zero_D n)
    simpa only [hf0] using H
  have hA : HasFDerivAt f A 0 := (haf _ (zero_D n)).differentiableAt.hasFDerivAt
  have hB : HasFDerivAt g B 0 := (hag _ (zero_D n)).differentiableAt.hasFDerivAt
  have hB' : HasFDerivAt g B (f 0) := by simpa only [hf0] using hB
  have H := (hB'.comp 0 hA).congr_of_eventuallyEq (f₁ := (id : V n → V n)) (by
    filter_upwards [(open_D n).mem_nhds (zero_D n)] with x hx
    exact (hi.1 hx).symm)
  have hBA : B.comp A = ContinuousLinearMap.id ℂ (V n) := H.unique (hasFDerivAt_id 0)
  let k : V n → V n := fun x => c⁻¹ • g (c • f x)
  have hmk : MapsTo k (cartanDomain n) (cartanDomain n) := by
    intro x hx
    exact smul_D (hmg (smul_D (hmf hx) hc.le)) (by rw [norm_inv, hc, inv_one])
  have hak : AnalyticOnNhd ℂ k (cartanDomain n) := by
    intro x hx
    have ha : AnalyticAt ℂ (fun y => c • f y) x :=
      AnalyticAt.const_smul (c := c) (haf x hx)
    have hb : AnalyticAt ℂ (g ∘ fun y => c • f y) x :=
      AnalyticAt.comp (g := g) (f := fun y => c • f y) (hag _ (smul_D (hmf hx) hc.le)) ha
    exact AnalyticAt.const_smul (c := c⁻¹) hb
  have hk0 : k 0 = 0 := by simp [k,hf0,hg0]
  have hA' : HasFDerivAt (fun y => c • f y) (c • A) (0 : V n) := hA.const_smul c
  have hB'' : HasFDerivAt g B (c • f 0) := by simpa only [hf0,smul_zero] using hB
  have hk' : HasFDerivAt k (c⁻¹ • B.comp (c • A)) 0 :=
    (hB''.comp 0 hA').const_smul c⁻¹
  have hlin : c⁻¹ • B.comp (c • A) = ContinuousLinearMap.id ℂ (V n) := by
    apply ContinuousLinearMap.ext
    intro x
    change c⁻¹ • B (c • A x) = x
    rw [map_smul, inv_smul_smul₀ hc0]
    exact DFunLike.congr_fun hBA x
  rw [hlin] at hk'
  have he := cartan_identity hmk hak hk0 hk' hz
  change c⁻¹ • g (c • f z) = z at he
  have hh : g (c • f z) = c • z := by
    have H := congrArg (c • ·) he
    simpa only [smul_inv_smul₀ hc0] using H
  have hg' := hi.2 (smul_D (hmf hz) hc.le)
  change f (g (c • f z)) = c • f z at hg'
  rwa [hh] at hg'

lemma linear_of_fixed_origin {n : ℕ} {f : V n → V n}
    (h : IsBiholomorphicAutomorphism (cartanDomain n) f) (h0 : f 0 = 0) :
    ∃ L : V n →L[ℂ] V n, EqOn L f (cartanDomain n) := by
  obtain ⟨hm,hf,g,hmg,hi,hg⟩ := h
  let A := fderiv ℂ f (0 : V n)
  refine ⟨A,?_⟩
  intro z hz
  let F : ℂ → V n := fun t => f (t • z)
  let G : ℂ → V n := fun t => t • f z
  have hlin (t : ℂ) : AnalyticAt ℂ (fun q : ℂ => q • z) t :=
    analyticAt_id.smul analyticAt_const
  have hF (t : ℂ) (ht : ‖t‖ ≤ 1) : AnalyticAt ℂ F t := by
    have H : AnalyticAt ℂ (f ∘ fun q : ℂ => q • z) t :=
      AnalyticAt.comp (g := f) (f := fun q : ℂ => q • z) (hf _ (smul_D hz ht)) (hlin t)
    exact H
  have hG (t : ℂ) : AnalyticAt ℂ G t := analyticAt_id.smul analyticAt_const
  have hd : DifferentiableOn ℂ (fun t => F t - G t) (closure (Metric.ball (0 : ℂ) 1)) := by
    intro t ht
    have hclosed := closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall ht
    have ht' : ‖t‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hclosed
    exact ((hF t ht').sub (hG t)).differentiableAt.differentiableWithinAt
  have hb (t : ℂ) (ht : t ∈ frontier (Metric.ball (0 : ℂ) 1)) : ‖F t - G t‖ ≤ 0 := by
    have hunit : ‖t‖ = 1 := by
      rw [frontier_ball (0 : ℂ) one_ne_zero] at ht
      simpa only [Metric.mem_sphere,dist_zero_right] using ht
    have H : F t = G t := circle_equivariant hm hmg hf hg hi h0 hunit hz
    rw [H, sub_self, norm_zero]
  have he : G =ᶠ[𝓝 0] F := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : 0 < (1:ℝ))] with t ht
    have H := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hd.diffContOnCl hb (subset_closure ht)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))).symm
  have hFDer : HasDerivAt F (A z) 0 := by
    have ha : HasFDerivAt f A 0 := (hf _ (zero_D n)).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun t : ℂ => t • z) z 0 := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id (0 : ℂ)).smul_const z
    exact ha.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hGDer : HasDerivAt G (f z) 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0 : ℂ)).smul_const (f z)
  exact (hFDer.congr_of_eventuallyEq he).unique hGDer

end CartanIV

open CartanIV

theorem OMA.solution : type_of% @OMA.S_mo_478504.main := by
  intro n _ φ h
  obtain ⟨hm,ha,ψ,hn,hinv,hψ⟩ := h
  let a := φ 0
  have haa : a ∈ cartanDomain n := hm (zero_D n)
  obtain ⟨C⟩ := exists_normalization haa
  let f := C.forward ∘ φ
  let g := ψ ∘ C.backward
  have hmf : MapsTo f (cartanDomain n) (cartanDomain n) := C.forward_maps.comp hm
  have hmg : MapsTo g (cartanDomain n) (cartanDomain n) := hn.comp C.backward_maps
  have hf : AnalyticOnNhd ℂ f (cartanDomain n) := C.forward_analytic.comp ha hm
  have hg : AnalyticOnNhd ℂ g (cartanDomain n) :=
    hψ.comp (C.backward_analytic.mono (subset_closure.trans C.neighborhood_closure)) C.backward_maps
  have hi : InvOn g f (cartanDomain n) (cartanDomain n) := by
    refine ⟨?_,?_⟩
    · intro z hz
      change ψ (C.backward (C.forward (φ z))) = z
      rw [C.inverses.1 (hm hz)]
      exact hinv.1 hz
    · intro z hz
      change C.forward (φ (ψ (C.backward z))) = z
      rw [hinv.2 (C.backward_maps hz)]
      exact C.inverses.2 hz
  obtain ⟨L,hL⟩ := linear_of_fixed_origin ⟨hmf,hf,g,hmg,hi,hg⟩ C.at_point
  have hmL : MapsTo L (cartanDomain n) (cartanDomain n) := by
    intro z hz
    rw [show L z = f z from hL hz]
    exact hmf hz
  have hcl : MapsTo L (closure (cartanDomain n)) (closure (cartanDomain n)) :=
    hmL.closure L.continuous
  refine ⟨L ⁻¹' C.neighborhood,C.backward ∘ L,
    C.open_neighborhood.preimage L.continuous, ?_, ?_, ?_⟩
  · intro z hz
    exact C.neighborhood_closure (hcl hz)
  · intro z hz
    exact (C.backward_analytic _ hz).comp (L.analyticAt z)
  · intro z hz
    change C.backward (L z) = φ z
    rw [hL hz]
    exact C.inverses.1 (hm hz)
