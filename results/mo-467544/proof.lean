import OMAStatements.S_mo_467544

open scoped ComplexConjugate BigOperators
open Complex OMA.S_mo_467544

namespace MO467544

noncomputable def rot (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * I)
noncomputable def angle (n : ℕ) : ℝ := Real.pi / n
noncomputable def root (n : ℕ) : ℂ := rot (2 * angle n)

lemma rot_add (x y : ℝ) : rot (x + y) = rot x * rot y := by
  simp only [rot, ofReal_add, add_mul, Complex.exp_add]

lemma rot_pow (x : ℝ) (j : ℕ) : rot x ^ j = rot ((j : ℝ) * x) := by
  rw [rot, rot, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma rot_conj (x : ℝ) : conj (rot x) = rot (-x) := by
  rw [rot, rot, ← Complex.exp_conj]
  simp

lemma rot_re (x : ℝ) : (rot x).re = Real.cos x := by
  simp [rot, Complex.exp_re, mul_re, mul_im]

lemma rot_im (x : ℝ) : (rot x).im = Real.sin x := by
  simp [rot, Complex.exp_im, mul_re, mul_im]

lemma rot_norm (x : ℝ) : ‖rot x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

lemma root_norm (n : ℕ) : ‖root n‖ = 1 := rot_norm _

lemma root_spec (n : ℕ) (hn : n ≠ 0) : IsPrimitiveRoot (root n) n := by
  convert Complex.isPrimitiveRoot_exp n hn using 2
  simp only [root, rot, angle, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_natCast]
  congr 1
  ring

lemma vertex_eq (k : ℕ) (c w : ℂ) (j : ℕ) :
    vertex k c w j = c + w * root k ^ j := by
  rw [vertex, root, rot_pow, rot, angle]
  simp only [ofReal_mul, ofReal_natCast, ofReal_ofNat, ofReal_div]
  congr 3
  ring

lemma unit_cancels {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, ← Complex.sq_norm, h]
  norm_num

lemma norm_cone {a : ℝ} (ha : 0 < a) (ha' : a < Real.pi / 2)
    {z : ℂ} (hz : ‖z‖ = 1)
    (hp : (z * (rot (2 * a) - 1)).re ≤ 0)
    (hm : (z * (rot (-(2 * a)) - 1)).re ≤ 0) : Real.cos a ≤ z.re := by
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha'⟩
  have hn := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at hn
  simp only [mul_re, sub_re, sub_im, one_re, one_im, sub_zero, rot_re, rot_im,
    Real.cos_neg, Real.sin_neg, Real.cos_two_mul, Real.sin_two_mul] at hp hm
  have hp' : 0 ≤ z.re * Real.sin a + z.im * Real.cos a := by
    apply nonneg_of_mul_nonneg_right _ hs
    nlinarith [congrArg (fun x : ℝ => z.re * x) (Real.sin_sq_add_cos_sq a)]
  have hm' : 0 ≤ z.re * Real.sin a - z.im * Real.cos a := by
    apply nonneg_of_mul_nonneg_right _ hs
    nlinarith [congrArg (fun x : ℝ => z.re * x) (Real.sin_sq_add_cos_sq a)]
  have hre : 0 ≤ z.re := by
    apply nonneg_of_mul_nonneg_right _ hs
    linarith
  have hsq :
      (z.re * Real.sin a + z.im * Real.cos a) *
      (z.re * Real.sin a - z.im * Real.cos a) = z.re ^ 2 - Real.cos a ^ 2 := by
    have h1 := congrArg (fun x : ℝ => z.re ^ 2 * x) (Real.sin_sq_add_cos_sq a)
    have h2 := congrArg (fun x : ℝ => x * Real.cos a ^ 2) hn
    simp only [one_pow, one_mul] at h2
    nlinarith
  have h := mul_nonneg hp' hm'
  rw [hsq] at h
  nlinarith

end MO467544
private lemma mo467_sum_pow {m : ℕ} {t : ℂ} (ht : IsPrimitiveRoot t m)
    {k : ℕ} (hk : k ≠ 0) (hkm : k < m) :
    (∑ j ∈ Finset.range m, (t ^ k) ^ j) = 0 := by
  rw [geom_sum_eq (ht.pow_ne_one_of_pos_of_lt hk hkm), ← pow_mul, Nat.mul_comm,
    pow_mul, ht.pow_eq_one, one_pow, sub_self, zero_div]

-- The first two harmonics and their squares have zero mean on the roots.
-- A perturbation of squared norm at most one half cannot make their real part a positive constant.
private lemma mo467_fourier {m : ℕ} (hm : 4 < m) {t : ℂ} (ht : IsPrimitiveRoot t m)
    (a b : ℂ) (e : ℕ → ℂ) (r : ℝ) (hr : 0 < r)
    (he : ∀ j < m, normSq (e j - 1) ≤ 1 / 2)
    (h : ∀ j < m, (e j * (a * t ^ j + b * (t ^ 2) ^ j)).re = r) : False := by
  let z : ℕ → ℂ := fun j => a * t ^ j + b * (t ^ 2) ^ j
  have H (k : ℕ) (h0 : k ≠ 0) (hk : k ≤ 4) :
      (∑ j ∈ Finset.range m, (t ^ k) ^ j) = 0 :=
    mo467_sum_pow ht h0 (by omega)
  have hz : (∑ j ∈ Finset.range m, z j) = 0 := by
    simp only [z, Finset.sum_add_distrib, ← Finset.mul_sum]
    simpa using show a * (∑ j ∈ Finset.range m, (t ^ 1) ^ j) +
      b * (∑ j ∈ Finset.range m, (t ^ 2) ^ j) = 0 by rw [H 1 (by decide)
        (by decide), H 2 (by decide) (by decide), mul_zero, mul_zero, add_zero]
  have hz2 : (∑ j ∈ Finset.range m, z j ^ 2) = 0 := by
    calc
      _ = ∑ j ∈ Finset.range m, (a ^ 2 * (t ^ 2) ^ j +
          2 * a * b * (t ^ 3) ^ j + b ^ 2 * (t ^ 4) ^ j) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [z, pow_right_comm t _ j]
        ring
      _ = 0 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
          H 2 (by decide) (by decide), H 3 (by decide) (by decide),
          H 4 (by decide) (by decide), mul_zero, add_zero]
  have hre : (∑ j ∈ Finset.range m, (z j).re) = 0 := by
    simpa only [map_sum, Complex.reCLM_apply, Complex.zero_re] using
      congrArg Complex.reCLM hz
  have hre2 : (∑ j ∈ Finset.range m, (z j ^ 2).re) = 0 := by
    simpa only [map_sum, Complex.reCLM_apply, Complex.zero_re] using
      congrArg Complex.reCLM hz2
  have hsum : (∑ j ∈ Finset.range m, ((r - (z j).re) ^ 2 - normSq (z j) / 2)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    have hjm := Finset.mem_range.mp hj
    have hjr : ((e j - 1) * z j).re = r - (z j).re := by
      rw [sub_mul, one_mul, sub_re, h j hjm]
    have hb : (((e j - 1) * z j).re) ^ 2 ≤ normSq (((e j - 1) * z j)) := by
      rw [normSq_apply]
      nlinarith [sq_nonneg (((e j - 1) * z j).im)]
    rw [hjr, normSq_mul] at hb
    have hmul := mul_le_mul_of_nonneg_right (he j hjm) (normSq_nonneg (z j))
    linarith
  have hid (j : ℕ) : (r - (z j).re) ^ 2 - normSq (z j) / 2 =
      r ^ 2 - 2 * r * (z j).re + (z j ^ 2).re / 2 := by
    rw [pow_two (z j), mul_re, normSq_apply]
    ring
  simp_rw [hid] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul, hre, hre2, mul_zero, zero_mul,
    sub_zero, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  exact (not_le_of_gt (mul_pos hmR (sq_pos_of_pos hr))) hsum
namespace MO467544

noncomputable def hull (n : ℕ) : Set ℂ := convexHull ℝ (Set.range fun j : Fin n => root n ^ (j : ℕ))
noncomputable def normal (n k : ℕ) : ℂ := rot (angle n) * root n ^ k
noncomputable def apothem (n : ℕ) : ℝ := Real.cos (angle n)

lemma angle_pos {n : ℕ} (hn : 0 < n) : 0 < angle n := by
  exact div_pos Real.pi_pos (by exact_mod_cast hn)

lemma angle_lt {n : ℕ} (hn : 3 ≤ n) : angle n < Real.pi / 2 := by
  have hnR : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) hnR

lemma two_angle_mul {n : ℕ} (hn : n ≠ 0) : (2 * angle n) * n = 2 * Real.pi := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold angle
  field_simp

lemma apothem_pos {n : ℕ} (hn : 3 ≤ n) : 0 < apothem n :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [angle_pos (show 0 < n by omega), Real.pi_pos], angle_lt hn⟩

lemma normal_norm (n k : ℕ) : ‖normal n k‖ = 1 := by
  simp [normal, norm_pow, root_norm, rot_norm]

lemma power_mod {s : ℂ} {n : ℕ} (hs : s ^ n = 1) (j : ℕ) :
    s ^ (j % n) = s ^ j := by
  calc
    _ = s ^ (j % n + n * (j / n)) := by rw [pow_add, pow_mul, hs, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

lemma hull_vertex {n : ℕ} (hn : 0 < n) (j : ℕ) : root n ^ j ∈ hull n := by
  apply subset_convexHull ℝ
  exact ⟨⟨j % n, Nat.mod_lt _ hn⟩, power_mod (root_spec n (ne_of_gt hn)).pow_eq_one j⟩

lemma hull_zero {n : ℕ} (hn : 1 < n) : (0 : ℂ) ∈ hull n := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : Convex ℝ (hull n) := convex_convexHull _ _
  have h := hc.sum_mem (t := Finset.range n) (w := fun _ => (n : ℝ)⁻¹)
    (by intro i hi; positivity)
    (by simp [nsmul_eq_mul, hnR])
    (fun i _ => hull_vertex (by omega) i)
  have hsum := mo467_sum_pow (root_spec n (by omega)) (by decide : 1 ≠ 0) hn
  rw [pow_one] at hsum
  rw [← Finset.smul_sum, hsum] at h
  simpa using h

lemma rot_sub (x y : ℝ) : rot (x - y) = rot x * conj (rot y) := by
  rw [sub_eq_add_neg, rot_add, rot_conj]

lemma edge_re_zero {n j : ℕ} (hn : 3 ≤ n) (hj : j < n) :
    (conj (rot (angle n)) * root n ^ j).re ≤ apothem n := by
  rw [mul_comm, root, rot_pow, ← rot_sub, rot_re, apothem]
  by_cases hjz : j = 0
  · simp [hjz]
  have aj := angle_pos (show 0 < n by omega)
  have aa := angle_lt hn
  have hL : angle n ≤ (j : ℝ) * (2 * angle n) - angle n := by
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    nlinarith
  have hU : (j : ℝ) * (2 * angle n) - angle n ≤ 2 * Real.pi - angle n := by
    have hjR : (j : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt hj)
    nlinarith [two_angle_mul (show n ≠ 0 by omega)]
  let x := (j : ℝ) * (2 * angle n) - angle n
  change Real.cos x ≤ Real.cos (angle n)
  by_cases hx : x ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi aj.le hx hL
  · have hcos : Real.cos (2 * Real.pi - x) = Real.cos x := by
      rw [← neg_sub, Real.cos_neg, Real.cos_sub_two_pi]
    rw [← hcos]
    exact Real.cos_le_cos_of_nonneg_of_le_pi aj.le (by linarith) (by linarith)

lemma hull_le_normal {n : ℕ} (hn : 3 ≤ n) (k : ℕ) {p : ℂ} (hp : p ∈ hull n) :
    (conj (normal n k) * p).re ≤ apothem n := by
  let L : ℂ →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp (LinearMap.mulLeft ℝ (conj (normal n k)))
  have hconv : Convex ℝ {p : ℂ | (conj (normal n k) * p).re ≤ apothem n} :=
    (convex_Iic (apothem n)).linear_preimage L
  apply convexHull_min _ hconv hp
  rintro _ ⟨j, rfl⟩
  let s := root n
  let d := ((j : ℕ) + n - k % n) % n
  have hperiod := (root_spec n (by omega)).pow_eq_one
  have hd : d < n := Nat.mod_lt _ (by omega)
  have hk : k % n ≤ (j : ℕ) + n := by
    have := Nat.mod_lt k (show 0 < n by omega)
    omega
  have hpow : s ^ k * s ^ d = s ^ (j : ℕ) := by
    change root n ^ k * root n ^ (((j : ℕ) + n - k % n) % n) = root n ^ (j : ℕ)
    calc
      _ = root n ^ (k % n) * root n ^ ((j : ℕ) + n - k % n) := by
        rw [power_mod hperiod k, power_mod hperiod ((j : ℕ) + n - k % n)]
      _ = root n ^ (j : ℕ) := by
        rw [mul_comm, ← pow_add, Nat.sub_add_cancel hk, pow_add, hperiod, mul_one]
  change (conj (normal n k) * s ^ (j : ℕ)).re ≤ _
  rw [← hpow]
  have hunit : ‖s ^ k‖ = 1 := by simp [s, norm_pow, root_norm]
  have hcancel := unit_cancels hunit
  have heq : conj (normal n k) * (s ^ k * s ^ d) = conj (rot (angle n)) * s ^ d := by
    change conj (rot (angle n) * s ^ k) * (s ^ k * s ^ d) = _
    rw [map_mul]
    linear_combination (conj (rot (angle n)) * s ^ d) * hcancel
  rw [heq]
  exact edge_re_zero hn hd

lemma polar_nonneg (p : ℂ) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 2 * Real.pi ∧ p = (‖p‖ : ℂ) * rot x := by
  have he : (‖p‖ : ℂ) * rot p.arg = p := Complex.norm_mul_exp_arg_mul_I p
  have hu := Complex.arg_le_pi p
  have hl := Complex.neg_pi_lt_arg p
  by_cases h : 0 ≤ p.arg
  · exact ⟨p.arg, h, by linarith [Real.pi_pos], he.symm⟩
  · have hp : rot (2 * Real.pi) = 1 := by
      simp [rot, Complex.exp_two_pi_mul_I]
    exact ⟨p.arg + 2 * Real.pi, by linarith [Real.pi_pos], by linarith,
      by rw [rot_add, hp, mul_one, he]⟩

-- The ray through p determines a sector between two consecutive vertices.
-- The corresponding half-plane inequality puts p in the triangle with those vertices and zero.
lemma hull_of_le_normals {n : ℕ} (hn : 3 ≤ n) (p : ℂ)
    (hp : ∀ k : Fin n, (conj (normal n k) * p).re ≤ apothem n) : p ∈ hull n := by
  obtain ⟨x, hx, hx', hpx⟩ := polar_nonneg p
  let a := angle n
  let s := root n
  have ha : 0 < a := angle_pos (by omega)
  have ha' : a < Real.pi / 2 := angle_lt hn
  have hn' := two_angle_mul (show n ≠ 0 by omega)
  change 2 * a * (n : ℝ) = _ at hn'
  let k := ⌊x / (2 * a)⌋₊
  let y := x - (k : ℝ) * (2 * a)
  have hxdiv : 0 ≤ x / (2 * a) := by positivity
  have hk : k < n := (Nat.floor_lt hxdiv).mpr (by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * a)).2
    linarith)
  have hy : 0 ≤ y := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * a)).mp (Nat.floor_le hxdiv)
    change (k : ℝ) * (2 * a) ≤ x at h
    dsimp [y]
    linarith
  have hy' : y ≤ 2 * a := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * a)).mp
      (Nat.lt_floor_add_one (x / (2 * a)))
    change x < ((k : ℝ) + 1) * (2 * a) at h
    dsimp [y]
    linarith
  let q := (‖p‖ : ℂ) * rot y
  have hq : p = s ^ k * q := by
    rw [hpx, show x = (k : ℝ) * (2 * a) + y by dsimp [y]; ring, rot_add]
    change _ = (rot (2 * a)) ^ k * ((‖p‖ : ℂ) * rot y)
    rw [rot_pow]
    ring
  have hsi : 0 < s.im := by
    change 0 < (rot (2 * a)).im
    rw [rot_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hqi : 0 ≤ q.im := by
    simpa [q, mul_im, rot_im] using
      mul_nonneg (norm_nonneg p) (Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith))
  have hqsi : (conj s * q).im ≤ 0 := by
    have heq : conj s * q = (‖p‖ : ℂ) * rot (y - 2 * a) := by
      rw [rot_sub]
      change _ = _ * (rot y * conj s)
      dsimp [q]
      ring
    rw [heq]
    simpa [mul_im, rot_im] using mul_nonpos_of_nonneg_of_nonpos (norm_nonneg p)
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  let b := q.im / s.im
  let c := q.re - b * s.re
  have hb : 0 ≤ b := div_nonneg hqi hsi.le
  have hcs : q = (c : ℂ) + (b : ℂ) * s := by
    apply Complex.ext
    · simp [c, mul_re]
    · simp [b, mul_im, hsi.ne']
  have hu : s * conj s = 1 := unit_cancels (root_norm n)
  have hc : 0 ≤ c := by
    have heq : conj s * q = (c : ℂ) * conj s + b := by
      rw [hcs]
      linear_combination (b : ℂ) * hu
    rw [heq] at hqsi
    simp [mul_im] at hqsi
    nlinarith
  have hcb : c + b ≤ 1 := by
    have hv : s ^ k * conj (s ^ k) = 1 := unit_cancels (by simp [s, norm_pow, root_norm])
    have heq : conj (normal n k) * p = conj (rot a) * q := by
      rw [hq]
      change conj (rot a * s ^ k) * (s ^ k * q) = _
      rw [map_mul]
      linear_combination (conj (rot a) * q) * hv
    have hrot : conj (rot a) * s = rot a := by
      change conj (rot a) * rot (2 * a) = _
      rw [mul_comm, ← rot_sub, show 2 * a - a = a by ring]
    have hre : (conj (rot a) * q).re = (c + b) * apothem n := by
      rw [hcs]
      have hh : conj (rot a) * ((c : ℂ) + (b : ℂ) * s) =
          (c : ℂ) * conj (rot a) + (b : ℂ) * rot a := by
        linear_combination (b : ℂ) * hrot
      rw [hh]
      simp [mul_re, rot_re, apothem, a, add_mul]
    have h := hp ⟨k, hk⟩
    change (conj (normal n k) * p).re ≤ _ at h
    rw [heq, hre] at h
    exact le_of_mul_le_mul_right (by simpa using h :
      (c + b) * apothem n ≤ 1 * apothem n) (apothem_pos hn)
  have hconv : Convex ℝ (hull n) := convex_convexHull _ _
  let f : Fin 3 → ℂ := ![0, s ^ k, s ^ (k + 1)]
  let w : Fin 3 → ℝ := ![1 - c - b, c, b]
  have hw (i : Fin 3) : 0 ≤ w i := by
    fin_cases i <;> simp [w] <;> linarith
  have hf (i : Fin 3) : f i ∈ hull n := by
    fin_cases i <;> simp [f, s, hull_zero (show 1 < n by omega), hull_vertex (show 0 < n by omega)]
  have h := hconv.sum_mem (t := Finset.univ) (w := w) (fun i _ => hw i)
    (by simp [Fin.sum_univ_three, w]; ring) (fun i _ => hf i)
  rw [Fin.sum_univ_three] at h
  simp [w, f, Algebra.smul_def] at h
  convert h using 1
  rw [hq, hcs, pow_succ]
  ring

lemma frontier_normal {n : ℕ} (hn : 3 ≤ n) {p : ℂ}
    (hp : p ∈ hull n) (hfront : p ∈ frontier (hull n)) :
    ∃ k : Fin n, (conj (normal n k) * p).re = apothem n := by
  by_contra! h
  have hlt : ∀ k : Fin n, (conj (normal n k) * p).re < apothem n :=
    fun k => lt_of_le_of_ne (hull_le_normal hn k hp) (h k)
  let U := ⋂ k : Fin n, {z : ℂ | (conj (normal n k) * z).re < apothem n}
  have ho : IsOpen U := isOpen_iInter_of_finite (fun k =>
    isOpen_lt (Complex.continuous_re.comp (continuous_const.mul continuous_id)) continuous_const)
  have hU : U ⊆ hull n := fun z hz => hull_of_le_normals hn z (fun k =>
    le_of_lt (Set.mem_iInter.mp hz k))
  exact hfront.2 ((interior_maximal hU ho) (Set.mem_iInter.mpr hlt))

end MO467544
namespace MO467544

lemma vertex_hull (m : ℕ) (c w : ℂ) (j : Fin m) : vertex m c w j ∈ polygon m c w :=
  subset_convexHull ℝ _ ⟨j, rfl⟩

lemma normalized {m n : ℕ} {c w c' w' : ℂ} (hw : w ≠ 0)
    (hsub : polygon m c' w' ⊆ polygon n c w)
    (hfront : ∀ j : Fin m, vertex m c' w' j ∈ frontier (polygon n c w)) :
    ∀ j : Fin m, ((c' - c) / w + (w' / w) * root m ^ (j : ℕ)) ∈ hull n ∧
      ((c' - c) / w + (w' / w) * root m ^ (j : ℕ)) ∈ frontier (hull n) := by
  let F : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ w hw).trans (Homeomorph.addLeft c)
  let A : ℂ →ᵃ[ℝ] ℂ := AffineMap.mk' (fun z => c + w * z) (LinearMap.mulLeft ℝ w) 0 (by
    intro z
    change c + w * z = w * (z - 0) + (c + w * 0)
    ring)
  have heq : F '' hull n = polygon n c w := by
    change A '' convexHull ℝ _ = _
    rw [AffineMap.image_convexHull]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, vertex_eq n c w j⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, (vertex_eq n c w j).symm⟩
  have heq' : F '' frontier (hull n) = frontier (polygon n c w) := by
    rw [F.image_frontier, heq]
  intro j
  let p := (c' - c) / w + w' / w * root m ^ (j : ℕ)
  have hp : F p = vertex m c' w' j := by
    rw [vertex_eq]
    change c + w * p = _
    dsimp [p]
    field_simp
    ring
  have h₁ : F p ∈ F '' hull n := heq ▸ hp ▸ hsub (vertex_hull m c' w' j)
  have h₂ : F p ∈ F '' frontier (hull n) := heq' ▸ hp ▸ hfront j
  obtain ⟨q, hq, he⟩ := h₁
  obtain ⟨q', hq', he'⟩ := h₂
  change p ∈ hull n ∧ p ∈ frontier (hull n)
  exact ⟨F.injective he ▸ hq, F.injective he' ▸ hq'⟩

lemma normal_relations (n k : ℕ) :
    normal n k ^ 2 = root n ^ (2 * k + 1) ∧
      (2 * (apothem n : ℂ)) * normal n k = (1 + root n) * root n ^ k := by
  have hh : rot (angle n) ^ 2 = root n := by rw [rot_pow]; norm_num [root]
  have hc := unit_cancels (rot_norm (angle n))
  have hre : 2 * (apothem n : ℂ) = rot (angle n) + conj (rot (angle n)) := by
    apply Complex.ext
    · simp only [add_re, conj_re, rot_re, apothem, mul_re, ofReal_re, ofReal_im]
      norm_num
      ring
    · simp
  constructor
  · rw [normal, mul_pow, hh, ← pow_mul, Nat.mul_comm k 2, pow_succ]
    ring
  · have hmid : (rot (angle n) + conj (rot (angle n))) * rot (angle n) =
        1 + root n := by
      rw [← hh]
      linear_combination hc
    rw [hre, normal, ← mul_assoc, hmid]

lemma reflect_equation {u z : ℂ} {r : ℝ} (hu : ‖u‖ = 1) (hz : (conj u * z).re = r) :
    z + u ^ 2 * conj z = (2 * (r : ℂ)) * u := by
  have h : (2 * (r : ℂ)) = conj u * z + conj (conj u * z) := by
    apply Complex.ext
    · rw [add_re, conj_re, hz]
      norm_num [mul_re]
      ring
    · simp
      ring
  rw [h, map_mul, Complex.conj_conj]
  linear_combination -z * unit_cancels hu

lemma unreflect_equation {u z y : ℂ} {r : ℝ} (hu : ‖u‖ = 1)
    (h : z + u ^ 2 * y = (2 * (r : ℂ)) * u) :
    (conj u * ((z + conj y) / 2)).re = r := by
  have hc := unit_cancels hu
  have h' : conj u * z + u * y = 2 * (r : ℂ) := by
    linear_combination conj u * h - (u * y - 2 * (r : ℂ)) * hc
  have h'' : (conj u * z).re + (u * y).re = 2 * r := by
    rw [← add_re, h']
    norm_num [mul_re]
  have hbar : (conj u * conj y).re = (u * y).re := by
    rw [← map_mul, Complex.conj_re]
  rw [← mul_div_assoc, mul_add, div_ofNat_re, add_re, hbar]
  linarith

lemma conj_is_inv {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact unit_cancels hz)

lemma close_normal {m : ℕ} (hm : 4 < m) {W : ℂ} (hW : W ≠ 0) (u : ℂ)
    (hu : ‖u‖ = 1) (j : ℕ)
    (hp : (conj u * (W * root m ^ j * (root m - 1))).re ≤ 0)
    (hn : (conj u * (W * root m ^ j * (conj (root m) - 1))).re ≤ 0) :
    Complex.normSq (conj u * ((W / (‖W‖ : ℂ)) * root m ^ j) - 1) ≤ 1 / 2 := by
  let e := conj u * ((W / (‖W‖ : ℂ)) * root m ^ j)
  have hWpos : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have he : ‖e‖ = 1 := by
    simp [e, norm_pow, root_norm, hu, hWpos.ne']
  have hew : (‖W‖ : ℂ) * e = conj u * (W * root m ^ j) := by
    dsimp [e]
    have hne : (‖W‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hWpos.ne'
    field_simp
  have hP : (e * (root m - 1)).re ≤ 0 := by
    rw [← mul_assoc, ← hew, mul_assoc, Complex.mul_re] at hp
    simp only [ofReal_re, ofReal_im, zero_mul, sub_zero] at hp
    exact nonpos_of_mul_nonpos_right hp (by positivity)
  have hN : (e * (conj (root m) - 1)).re ≤ 0 := by
    rw [← mul_assoc, ← hew, mul_assoc, Complex.mul_re] at hn
    simp only [ofReal_re, ofReal_im, zero_mul, sub_zero] at hn
    exact nonpos_of_mul_nonpos_right hn (by positivity)
  have hcone := norm_cone (angle_pos (show 0 < m by omega)) (angle_lt (show 3 ≤ m by omega)) he
    hP (by simpa only [root, rot_conj] using hN)
  have h5 : (5 : ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
  have hangle : angle m ≤ Real.pi / 5 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h5
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (angle_pos (show 0 < m by omega)).le (show Real.pi / 5 ≤ Real.pi by linarith [Real.pi_pos]) hangle
  have h2 : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [Real.cos_pi_div_five] at hcos
  have hsq := Complex.sq_norm e
  rw [he, Complex.normSq_apply] at hsq
  change Complex.normSq (e - 1) ≤ _
  rw [Complex.normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero]
  nlinarith

end MO467544
namespace MO467544

lemma root_pow_mul (a b : ℕ) (hb : b ≠ 0) : root (a * b) ^ b = root a := by
  simp only [root, rot_pow, angle, Nat.cast_mul]
  congr 1
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  by_cases ha : a = 0
  · simp [ha]
  · have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    field_simp

lemma pow_of_modEq {s : ℂ} {n a b : ℕ} (hs : s ^ n = 1) (h : a ≡ b [MOD n]) :
    s ^ a = s ^ b := by
  rw [← power_mod hs a, ← power_mod hs b, h]

-- The Chinese remainder theorem supplies an automorphism that fixes the outer root
-- and inverts the inner root. A linear retraction to the cyclotomic field transports
-- the equations even when the original placement has transcendental coordinates.
lemma reverse_system {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (hcop : m.Coprime n)
    (k : ℕ → ℕ) (C W D V : ℂ)
    (h : ∀ j < m, C + root m ^ j * W + root n ^ (2 * k j + 1) * D +
      (root n ^ (2 * k j + 1) * ((root m)⁻¹) ^ j) * V =
        (1 + root n) * root n ^ k j) :
    ∃ C' W' D' V' : ℂ, ∀ j < m, C' + ((root m)⁻¹) ^ j * W' +
      root n ^ (2 * k j + 1) * D' + (root n ^ (2 * k j + 1) * root m ^ j) * V' =
        (1 + root n) * root n ^ k j := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hp0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  let : NeZero (m * n) := ⟨hp0⟩
  let z := root (m * n)
  have hz : IsPrimitiveRoot z (m * n) := root_spec _ hp0
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  have hK : K.toSubalgebra = Algebra.adjoin ℚ ({z} : Set ℂ) := by
    apply IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ((hz.isIntegral (Nat.pos_of_ne_zero hp0)).tower_top (A := ℚ)).isAlgebraic
  let : IsCyclotomicExtension {m * n} ℚ ↥(Algebra.adjoin ℚ ({z} : Set ℂ)) :=
    hz.adjoin_isCyclotomicExtension ℚ
  let : IsCyclotomicExtension {m * n} ℚ K :=
    IsCyclotomicExtension.equiv _ _ _ (Subalgebra.equivOfEq _ _ hK.symm)
  let Z : K := ⟨z, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton z)⟩
  let T : K := Z ^ n
  let S : K := Z ^ m
  have hT : algebraMap K ℂ T = root m := root_pow_mul m n hn0
  have hS : algebraMap K ℂ S = root n := by
    change root (m * n) ^ m = root n
    rw [Nat.mul_comm m n, root_pow_mul n m hm0]
  obtain ⟨a, haM, haN⟩ := Nat.chineseRemainder hcop (m - 1) 1
  have haC : Nat.Coprime a (m * n) := by
    apply Nat.Coprime.mul_right
    · change a.gcd m = 1
      rw [haM.gcd_eq]
      exact ((Nat.coprime_self_sub_right (show 1 ≤ m by omega)).mpr
        (Nat.coprime_one_right m)).symm
    · change a.gcd n = 1
      rw [haN.gcd_eq]
      exact Nat.coprime_one_left n
  let f := IsCyclotomicExtension.autEquivPow K
    (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hp0))
  let u := ZMod.unitOfCoprime a haC
  let σ : K ≃ₐ[ℚ] K := f.symm u
  let ξ := IsCyclotomicExtension.zeta (m * n) ℚ K
  have hξ : IsPrimitiveRoot ξ (m * n) := IsCyclotomicExtension.zeta_spec _ _ _
  have hfσ : f σ = u := f.apply_symm_apply u
  have hξσ : σ ξ = ξ ^ (a % (m * n)) := by
    have hh := hξ.autToPow_spec ℚ σ
    change ξ ^ ((↑(f σ) : ZMod (m * n)).val) = σ ξ at hh
    rw [hfσ, ZMod.coe_unitOfCoprime, ZMod.val_natCast] at hh
    exact hh.symm
  have hZ1 : Z ^ (m * n) = 1 := by
    apply (algebraMap K ℂ).injective
    simp only [map_pow, map_one]
    exact hz.pow_eq_one
  obtain ⟨i, _, hi⟩ := hξ.eq_pow_of_pow_eq_one hZ1
  have hZσ : σ Z = Z ^ (a % (m * n)) := by
    rw [← hi, map_pow, hξσ, pow_right_comm]
  have hσpow (l : ℕ) :
      algebraMap K ℂ (σ (Z ^ l)) = (z ^ l) ^ a := by
    rw [map_pow, hZσ, map_pow, map_pow]
    change (z ^ (a % (m * n))) ^ l = (z ^ l) ^ a
    rw [power_mod hz.pow_eq_one, pow_right_comm]
  have hσS : algebraMap K ℂ (σ S) = root n := by
    change algebraMap K ℂ (σ (Z ^ m)) = _
    rw [hσpow]
    change (algebraMap K ℂ S) ^ a = _
    rw [hS, pow_of_modEq (root_spec n hn0).pow_eq_one haN, pow_one]
  have hσT : algebraMap K ℂ (σ T) = (root m)⁻¹ := by
    change algebraMap K ℂ (σ (Z ^ n)) = _
    rw [hσpow]
    change (algebraMap K ℂ T) ^ a = _
    rw [hT, pow_of_modEq (root_spec m hm0).pow_eq_one haM]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m), (root_spec m hm0).pow_eq_one]
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap K ℂ).injective)
  let F : ℂ → ℂ := fun x => algebraMap K ℂ (σ (L x))
  have hFadd (x y : ℂ) : F (x + y) = F x + F y := by simp [F]
  have hFcoeff (x : K) : F (algebraMap K ℂ x) = algebraMap K ℂ (σ x) := by
    have hx := LinearMap.congr_fun hL x
    change L (algebraMap K ℂ x) = x at hx
    dsimp only [F]
    rw [hx]
  have hFmul (x : K) (y : ℂ) :
      F (algebraMap K ℂ x * y) = algebraMap K ℂ (σ x) * F y := by
    change algebraMap K ℂ (σ (L (x • y))) = _
    simp only [F, map_smul, smul_eq_mul, map_mul]
  refine ⟨F C, F W, F D, F V, fun j hj => ?_⟩
  have he : C + algebraMap K ℂ (T ^ j) * W +
      algebraMap K ℂ (S ^ (2 * k j + 1)) * D +
      algebraMap K ℂ (S ^ (2 * k j + 1) * (T⁻¹) ^ j) * V =
        algebraMap K ℂ ((1 + S) * S ^ k j) := by
    simpa only [map_mul, map_add, map_one, map_pow, map_inv₀, hS, hT] using h j hj
  have hf := congrArg F he
  rw [hFadd, hFadd, hFadd, hFmul, hFmul, hFmul, hFcoeff] at hf
  simpa only [map_mul, map_add, map_one, map_pow, map_inv₀, hσT, hσS, inv_inv] using hf

end MO467544
open MO467544

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_467544.main := by
  intro m n hm hn hcop
  rintro ⟨c, w, c', w', hw, hw', hsub, hfront⟩
  let C := (c' - c) / w
  let W := w' / w
  let t := root m
  let s := root n
  let p : ℕ → ℂ := fun j => C + W * t ^ j
  have ht : IsPrimitiveRoot t m := root_spec m (by omega)
  have htbar : conj t = t⁻¹ := conj_is_inv (root_norm m)
  have ht_ne : t ≠ 0 := by
    intro he
    have h := root_norm m
    change ‖t‖ = 1 at h
    simp [he] at h
  have hW : W ≠ 0 := div_ne_zero hw' hw
  have hp (j : ℕ) : p j ∈ hull n ∧ p j ∈ frontier (hull n) := by
    have h := normalized hw hsub hfront ⟨j % m, Nat.mod_lt _ (by omega)⟩
    change p (j % m) ∈ hull n ∧ p (j % m) ∈ frontier (hull n) at h
    simpa only [p, power_mod ht.pow_eq_one j] using h
  choose k hk using (fun j : ℕ => frontier_normal hn (hp j).1 (hp j).2)
  let u : ℕ → ℂ := fun j => normal n (k j)
  let r := apothem n
  have hu (j : ℕ) : ‖u j‖ = 1 := normal_norm _ _
  have hrel₁ (j : ℕ) : (u j) ^ 2 = s ^ (2 * (k j : ℕ) + 1) :=
    (normal_relations n (k j)).1
  have hrel₂ (j : ℕ) : (2 * (r : ℂ)) * u j = (1 + s) * s ^ (k j : ℕ) :=
    (normal_relations n (k j)).2
  have hsys (j : ℕ) (hj : j < m) :
      C + t ^ j * W + s ^ (2 * (k j : ℕ) + 1) * conj C +
        (s ^ (2 * (k j : ℕ) + 1) * (t⁻¹) ^ j) * conj W =
          (1 + s) * s ^ (k j : ℕ) := by
    have h := reflect_equation (hu j) (show (conj (u j) * p j).re = r from hk j)
    rw [hrel₁, hrel₂] at h
    have hb : conj (p j) = conj C + conj W * (t⁻¹) ^ j := by
      simp only [p, map_add, map_mul, map_pow, htbar]
    rw [hb] at h
    dsimp only [p] at h
    linear_combination h
  obtain ⟨E, G, H, J, hrev⟩ :=
    reverse_system (m := m) (n := n) (by omega) (by omega) hcop
      (fun j => (k j : ℕ)) C W (conj C) (conj W) hsys
  let A := (E + conj H) / 2
  let B := (G + conj J) / 2
  have hcontact (j : ℕ) (hj : j < m) : (conj (u j) * (A + B * (t⁻¹) ^ j)).re = r := by
    have h : (E + G * (t⁻¹) ^ j) + (u j) ^ 2 * (H + J * t ^ j) =
        (2 * (r : ℂ)) * u j := by
      rw [hrel₁, hrel₂]
      linear_combination (hrev j hj)
    have he : ((E + G * (t⁻¹) ^ j) + conj (H + J * t ^ j)) / 2 = A + B * (t⁻¹) ^ j := by
      simp only [map_add, map_mul, map_pow, htbar, A, B]
      ring
    rw [← he]
    exact unreflect_equation (hu j) h
  let v := W / (‖W‖ : ℂ)
  let e : ℕ → ℂ := fun j => conj (u j) * (v * t ^ j)
  have hv : ‖v‖ = 1 := by simp [v, norm_ne_zero_iff.mpr hW]
  have hpred : t ^ (m - 1) = conj t := by
    rw [htbar]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m), ht.pow_eq_one]
  have hbound (j l : ℕ) : (conj (u j) * (p l - p j)).re ≤ 0 := by
    rw [mul_sub, sub_re, show (conj (u j) * p j).re = r from hk j]
    exact sub_nonpos.mpr (hull_le_normal hn (k j) (hp l).1)
  have he (j : ℕ) (hj : j < m) : Complex.normSq (e j - 1) ≤ 1 / 2 := by
    apply close_normal hm hW (u j) (hu j) j
    · have hstep : p (j + 1) - p j = W * t ^ j * (t - 1) := by
        simp only [p, pow_succ]
        ring
      rw [← hstep]
      exact hbound j (j + 1)
    · have hstep : p (j + (m - 1)) - p j = W * t ^ j * (conj t - 1) := by
        simp only [p, pow_add, hpred]
        ring
      rw [← hstep]
      exact hbound j (j + (m - 1))
  apply mo467_fourier hm ht.inv (conj v * A) (conj v * B) e r (apothem_pos hn) he
  intro j hj
  have hpow : t ^ j * (t⁻¹) ^ j = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht_ne, one_pow]
  have heq : e j * (conj v * A * (t⁻¹) ^ j + conj v * B * ((t⁻¹) ^ 2) ^ j) =
      conj (u j) * (A + B * (t⁻¹) ^ j) := by
    calc
      _ = conj (u j) * ((v * conj v) * (t ^ j * (t⁻¹) ^ j) * (A + B * (t⁻¹) ^ j)) := by
        dsimp only [e]
        rw [pow_right_comm (t⁻¹) 2 j]
        ring
      _ = _ := by rw [unit_cancels hv, hpow, one_mul, one_mul]
  change (e j * (conj v * A * (t⁻¹) ^ j + conj v * B * ((t⁻¹) ^ 2) ^ j)).re = _
  rw [heq]
  exact hcontact j hj
