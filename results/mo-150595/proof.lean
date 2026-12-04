import OMAStatements.S_mo_150595
import Mathlib.Analysis.Fourier.ZMod

-- Credit: @Toolbloxindex

namespace OMA.Mo150595Proof

open scoped BigOperators
open Complex OMA.S_mo_150595

private theorem fourier_kernel {N : ℕ} [NeZero N] (j k : Fin N) :
    Complex.exp (-(2 * Complex.ofReal Real.pi * Complex.I *
      (j.val : ℂ) * (k.val : ℂ) / (N : ℂ))) =
      ZMod.stdAddChar (-((j.val : ZMod N) * (k.val : ZMod N))) := by
  rw [AddChar.map_neg_eq_inv, ← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast,
    Complex.exp_neg]
  push_cast
  ring_nf

private theorem stdChar_conj {N : ℕ} [NeZero N] (x : ZMod N) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj]
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private theorem sum_stdChar {N : ℕ} [NeZero N] (d : ZMod N) :
    (∑ k : Fin N, ZMod.stdAddChar (d * (k.val : ZMod N))) =
      if d = 0 then (N : ℂ) else 0 := by
  classical
  let e : Fin N ≃ ZMod N :=
    { toFun := fun k => ↑k.val
      invFun := fun k => ⟨k.val, ZMod.val_lt k⟩
      left_inv := fun k => Fin.ext (ZMod.val_cast_of_lt k.isLt)
      right_inv := ZMod.natCast_zmod_val }
  have hs := Fintype.sum_equiv e (fun k => ZMod.stdAddChar (d * (k.val : ZMod N)))
    (fun k => ZMod.stdAddChar (d * k)) (fun _ => rfl)
  rw [hs]
  change (∑ k : ZMod N, (ZMod.stdAddChar.mulShift d) k) = _
  rw [AddChar.sum_eq_ite, ZMod.card]
  by_cases hd : d = 0
  · subst d
    have hz : (ZMod.stdAddChar : AddChar (ZMod N) ℂ).mulShift 0 = 0 := by
      ext k
      simp
    simp [hz]
  · have hn : ZMod.stdAddChar.mulShift d ≠ 0 := by
      intro h
      have h₁ := DFunLike.congr_fun h (1 : ZMod N)
      have hd' : ZMod.stdAddChar d = ZMod.stdAddChar (0 : ZMod N) := by
        simpa [AddChar.mulShift_apply] using h₁
      exact hd (ZMod.injective_stdAddChar hd')
    simp [hd, hn]

-- Orthogonality leaves one diagonal term for each element of A.
private theorem sum_fourier_pair {N : ℕ} (hN : 0 < N) (A B : Finset (Fin N))
    (hAB : A ⊆ B) :
    (∑ k : Fin N, fourier N A k * (starRingEnd ℂ) (fourier N B k)) = (A.card : ℂ) := by
  classical
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let K (j l k : Fin N) := ZMod.stdAddChar
    (((l.val : ZMod N) - (j.val : ZMod N)) * (k.val : ZMod N))
  have hk (j l : Fin N) :
      (∑ k : Fin N, K j l k) = if j = l then (N : ℂ) else 0 := by
    unfold K
    rw [sum_stdChar]
    have heq : (l.val : ZMod N) - (j.val : ZMod N) = 0 ↔ j = l := by
      rw [sub_eq_zero]
      constructor
      · intro h
        apply Fin.ext
        simpa only [ZMod.val_cast_of_lt l.isLt, ZMod.val_cast_of_lt j.isLt] using
          congrArg ZMod.val h.symm
      · rintro rfl
        rfl
    simp only [heq]
  calc
    _ = (∑ k : Fin N, ∑ j ∈ A, ∑ l ∈ B, K j l k) / (N : ℂ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      simp only [fourier, fourier_kernel, map_div₀, map_sum, Complex.conj_ofReal, stdChar_conj, neg_neg]
      rw [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
        Complex.ofReal_natCast, Finset.sum_mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      rw [← AddChar.map_add_eq_mul]
      unfold K
      congr 1
      ring
    _ = (∑ j ∈ A, ∑ l ∈ B, ∑ k : Fin N, K j l k) / (N : ℂ) := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = (A.card : ℂ) := by
      simp only [hk]
      have hinner (j : Fin N) (hj : j ∈ A) :
          (∑ l ∈ B, if j = l then (N : ℂ) else 0) = (N : ℂ) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl
          simp [Ne.symm hl]
        · exact fun h => (h (hAB hj)).elim
      rw [Finset.sum_congr rfl hinner]
      simp [Nat.ne_of_gt hN]


private theorem sum_fourier_energy {N : ℕ} (hN : 0 < N) (A : Finset (Fin N)) :
    (∑ k : Fin N, ‖fourier N A k‖ ^ 2) = (A.card : ℝ) := by
  have h := sum_fourier_pair hN A A (Finset.Subset.rfl)
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_natCast] using h)

private theorem corr_le_upper {N : ℕ} (hN : 0 < N) (A B : Finset (Fin N)) :
    corr N A B ≤ upper N (A.card : ℝ) (B.card : ℝ) := by
  let z : Fin N := ⟨0, hN⟩
  let S : Finset (Fin N) := Finset.univ.erase z
  have hz : z ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ z
  have hzero (C : Finset (Fin N)) :
      ‖fourier N C z‖ = (C.card : ℝ) / Real.sqrt (N : ℝ) := by
    simp [fourier, z, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
  -- Subtract the zero frequency from the Parseval identity.
  have henergy (C : Finset (Fin N)) :
      (∑ k ∈ S, ‖fourier N C k‖ ^ 2) = (C.card : ℝ) - (C.card : ℝ)^2 / (N : ℝ) := by
    have hs := Finset.sum_erase_add Finset.univ (fun k : Fin N => ‖fourier N C k‖ ^ 2) hz
    change (∑ k ∈ S, ‖fourier N C k‖ ^ 2) + ‖fourier N C z‖ ^ 2 =
      (∑ k : Fin N, ‖fourier N C k‖ ^ 2) at hs
    rw [sum_fourier_energy hN C, hzero C, div_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at hs
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun k => ‖fourier N A k‖) (fun k => ‖fourier N B k‖)
  rw [henergy A, henergy B] at hcs
  have hs := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (Finset.sum_nonneg fun k _ => mul_nonneg
    (norm_nonneg (fourier N A k)) (norm_nonneg (fourier N B k)))] at hs
  unfold corr upper
  simp only [norm_mul]
  rw [← Finset.sum_erase_add Finset.univ _ hz, hzero A, hzero B, div_mul_div_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg N)]
  exact (add_le_add_left hs _).trans_eq (add_comm _ _)

private theorem upper_estimates (N : ℕ) {a b : ℝ} (hn : 0 < (N : ℝ))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haN : a ≤ (N : ℝ)) (hbN : b ≤ (N : ℝ)) :
    upper N a b ≤ Real.sqrt (a*b) ∧ (0 < a → a < b → upper N a b < Real.sqrt (a*b)) := by
  let n : ℝ := N
  let r := Real.sqrt (a*b)
  let q := Real.sqrt ((a-a^2/n)*(b-b^2/n))
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hr : r^2 = a*b := Real.sq_sqrt (mul_nonneg ha hb)
  have hp (x : ℝ) (hx : 0 ≤ x) (hxN : x ≤ n) : 0 ≤ x-x^2/n := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hn, sq]
    exact mul_le_mul_of_nonneg_left hxN hx
  have hq : q^2 = (a-a^2/n)*(b-b^2/n) := Real.sq_sqrt (mul_nonneg (hp a ha haN) (hp b hb hbN))
  have hrN : r ≤ n := calc
    _ ≤ Real.sqrt (n*n) := Real.sqrt_le_sqrt (mul_le_mul haN hbN hb hn.le)
    _ = n := Real.sqrt_mul_self hn.le
  have hd : 0 ≤ r - a*b/n := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hn, ← hr, sq]
    exact mul_le_mul_of_nonneg_left hrN hr0
  have hgap : (r-a*b/n)^2 - q^2 = a*b/n*(a+b-2*r) := by
    rw [hq]
    calc
      _ = r^2 - a*b + a*b/n*(a+b-2*r) := by ring
      _ = _ := by rw [hr, sub_self, zero_add]
  have hroots : a+b-2*r = (Real.sqrt a - Real.sqrt b)^2 := by
    have hr' : r = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
    rw [hr']
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  constructor
  · have hle : q^2 ≤ (r-a*b/n)^2 := by
      apply sub_nonneg.mp
      rw [hgap, hroots]
      positivity
    have h := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq hq0, Real.sqrt_sq hd] at h
    change a*b/n + q ≤ r
    linarith
  · intro ha' hab
    have hlt : q^2 < (r-a*b/n)^2 := by
      apply sub_pos.mp
      rw [hgap, hroots]
      exact mul_pos (div_pos (mul_pos ha' (ha'.trans hab)) hn)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (Real.sqrt_lt_sqrt ha hab).ne))
    have h := Real.sqrt_lt_sqrt (sq_nonneg q) hlt
    rw [Real.sqrt_sq hq0, Real.sqrt_sq hd] at h
    change a*b/n + q < r
    linarith

end OMA.Mo150595Proof

open scoped BigOperators
open OMA.S_mo_150595 OMA.Mo150595Proof

theorem OMA.solution : type_of% @OMA.S_mo_150595.main := by
  intro N A B hN hAB
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc (C : Finset (Fin N)) : (C.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_univ C).trans_eq (Fintype.card_fin N)
  have hu := upper_estimates N hN' (Nat.cast_nonneg A.card) (Nat.cast_nonneg B.card) (hc A) (hc B)
  refine ⟨?_, corr_le_upper hN A B, hu.1, ?_⟩
  · calc
      (A.card : ℝ) = ‖(A.card : ℂ)‖ := by simp
      _ = ‖∑ k : Fin N, fourier N A k * (starRingEnd ℂ) (fourier N B k)‖ := by
        rw [sum_fourier_pair hN A B (fun _ hj => hAB _ hj)]
      _ ≤ ∑ k : Fin N, ‖fourier N A k * (starRingEnd ℂ) (fourier N B k)‖ :=
        norm_sum_le _ _
      _ = corr N A B := by simp [corr]
  · intro ha hab
    exact hu.2 (by exact_mod_cast ha) (by exact_mod_cast hab)
