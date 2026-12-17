module

public import RefinedBMV.Basic

@[expose] public section

/-!
# Anchor-Separated Three-Letter Splitting for All `n >= 4` (Section 5)

This file formalizes Section 5 of the paper:
- Parameters `p = n / 3`, `N = N_{n, 3}`, `delta = 1/16`, `c` (`0` for `n <= 12`, `19 / (200 p)` for `n >= 13`).
- Univariate functions `F_m3`, `g_m3`, `h_m3`.
- Symmetric kernels `Z_ker` on `(0, 1]^2` and `X_ker` on `[1, infty)^2`.
- Exact geometric-sum identities for `homSym n 3`.
- **Proposition 5.1** (`ordered_three_letter_splitting`): exact splitting of `D_{n, 3}(x, y, z)`
  for all `n >= 1` and `0 < x < y < z`.
- **Remark 5.2** (`K_m3`, `K_m3_isPSDKernel`, `K_m3_cyclic_split`): block-separated anchor kernel
  `K_a(y, z)` covering distinct, repeated, and all-equal positive triples.
-/

namespace RefinedBMV

noncomputable section

open scoped BigOperators
open Set

/-! ### Parameters and auxiliary functions -/

/-- Fractional exponent `p = n / 3`. -/
def pVal (n : ℕ) : ℝ := (n : ℝ) / 3

/-- Composition count `N_{n, 3} = (n + 1)(n + 2) / 2`. -/
def NVal (n : ℕ) : ℝ := ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2

/-- Constant `delta = 1 / 16`. -/
def deltaVal : ℝ := 1 / 16

/-- Correction coupling `c = 0` for `n <= 12` (`p <= 4`) and `19 / (200 p)` for `n >= 13` (`p > 4`). -/
def cVal (n : ℕ) : ℝ :=
  if n ≤ 12 then 0 else 19 / (200 * pVal n)

lemma pVal_pos {n : ℕ} (hn : 1 ≤ n) : 0 < pVal n := by
  unfold pVal; positivity

lemma three_mul_pVal (n : ℕ) : 3 * pVal n = (n : ℝ) := by
  unfold pVal; ring

lemma compCount_m3 (n : ℕ) : (compCount n 3 : ℝ) = NVal n := by
  unfold compCount NVal
  have h : Nat.choose (n + 3 - 1) (3 - 1) = Nat.choose (n + 2) 2 := by rfl
  rw [h, Nat.choose_two_right]
  have heven : 2 ∣ (n + 2) * (n + 2 - 1) := by
    have h1 : n + 2 - 1 = n + 1 := by omega
    rw [h1, mul_comm]
    exact Nat.even_mul_succ_self (n + 1) |>.two_dvd
  have hcast : (((n + 2) * (n + 2 - 1) / 2 : ℕ) : ℝ) * 2 =
      (((n + 2) * (n + 2 - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel heven
  have h1 : n + 2 - 1 = n + 1 := by omega
  rw [h1] at hcast ⊢
  push_cast at hcast
  linarith

lemma NVal_eq_pVal (n : ℕ) : NVal n = (3 * pVal n + 1) * (3 * pVal n + 2) / 2 := by
  unfold NVal; rw [three_mul_pVal]

lemma NVal_pos (n : ℕ) : 0 < NVal n := by
  unfold NVal; positivity

/-- Univariate endpoint function `F(t) = 1 - (n + 2) t^{n+1} + (n + 1) t^{n+2} - N (1 - t)^2 t^{2p}`. -/
def F_m3 (n : ℕ) (t : ℝ) : ℝ :=
  1 - ((n : ℝ) + 2) * t ^ (n + 1) + ((n : ℝ) + 1) * t ^ (n + 2) -
    NVal n * (1 - t) ^ 2 * t ^ (2 * pVal n)

/-- Auxiliary function `g(t) = (1 - t) [p(1 - t) - t(1 - t^p)]`. -/
def g_m3 (n : ℕ) (t : ℝ) : ℝ :=
  (1 - t) * (pVal n * (1 - t) - t * (1 - t ^ (pVal n)))

/-- Auxiliary function `h(t) = (1 - t) (1 - 5 t^{4p/5} + 4 t^p)`. -/
def h_m3 (n : ℕ) (t : ℝ) : ℝ :=
  (1 - t) * (1 - 5 * t ^ (4 * pVal n / 5) + 4 * t ^ (pVal n))

/-- Upper-anchor kernel `Z` on the ordered half `0 < u <= v <= 1` (Equation (5.1)). -/
def Z_up (n : ℕ) (u v : ℝ) : ℝ :=
  let p := pVal n
  let t := v ^ (1 / (2 * p))
  F_m3 n t + (NVal n / (2 * p)) * (v - u) * g_m3 n t +
    NVal n * cVal n * (v - u) ^ 2 * (t / v) * h_m3 n t * (1 - deltaVal * (u / v))

/-- Symmetric upper-anchor kernel `Z(u, v)` on `(0, 1]^2`. -/
def Z_ker (n : ℕ) (u v : ℝ) : ℝ :=
  if u ≤ v then Z_up n u v else Z_up n v u

/-- Lower-anchor auxiliary functions `W, V, J, Phi` and kernel `X` (Equation (5.2)). -/
def W_m3 (n : ℕ) (s : ℝ) : ℝ :=
  (1 / 2) * (s - 1) * (s ^ (pVal n) - 1) ^ 2

def V_m3 (n : ℕ) (s : ℝ) : ℝ :=
  (s - 1) * ((s ^ (2 * pVal n + 1) - s) / (2 * pVal n) - (s - 1) * s ^ (pVal n) -
    (1 / 2) * s * (s ^ (pVal n) - 1) ^ 2)

def J_m3 (n : ℕ) (s : ℝ) : ℝ :=
  (s - 1) * s * (s ^ (pVal n) - s ^ (-(pVal n))) ^ 2 * (1 - deltaVal * s ^ (-(2 * pVal n)))

def Phi_m3 (n : ℕ) (s t : ℝ) : ℝ :=
  t ^ (pVal n) - 5 * s ^ (4 * pVal n / 5) * t ^ (pVal n / 5) + 4 * s ^ (pVal n)

/-- Lower-anchor kernel `X` on the ordered half `1 <= s <= t` (Equation (5.2)). -/
def X_up (n : ℕ) (s t : ℝ) : ℝ :=
  F_m3 n s + NVal n * (W_m3 n s * (t ^ (pVal n + 1) - s ^ (pVal n + 1)) +
    V_m3 n s * (t ^ (pVal n) - s ^ (pVal n)) - cVal n * J_m3 n s * Phi_m3 n s t)

/-- Symmetric lower-anchor kernel `X(s, t)` on `[1, infty)^2`. -/
def X_ker (n : ℕ) (s t : ℝ) : ℝ :=
  if s ≤ t then X_up n s t else X_up n t s

lemma Z_ker_symm (n : ℕ) (u v : ℝ) : Z_ker n u v = Z_ker n v u := by
  unfold Z_ker
  rcases lt_trichotomy u v with h | rfl | h
  · simp [h.le, not_le.mpr h]
  · simp
  · simp [h.le, not_le.mpr h]

lemma X_ker_symm (n : ℕ) (s t : ℝ) : X_ker n s t = X_ker n t s := by
  unfold X_ker
  rcases lt_trichotomy s t with h | rfl | h
  · simp [h.le, not_le.mpr h]
  · simp
  · simp [h.le, not_le.mpr h]

lemma Phi_m3_diag (n : ℕ) {s : ℝ} (hs : 0 < s) : Phi_m3 n s s = 0 := by
  unfold Phi_m3
  have h1 : s ^ (4 * pVal n / 5) * s ^ (pVal n / 5) = s ^ (pVal n) := by
    rw [← Real.rpow_add hs]
    congr 1; ring
  rw [mul_assoc, h1]; ring

lemma X_up_diag (n : ℕ) {s : ℝ} (hs : 0 < s) : X_up n s s = F_m3 n s := by
  unfold X_up
  rw [sub_self, mul_zero, sub_self, mul_zero, Phi_m3_diag n hs, mul_zero]
  ring

lemma Z_up_diag (n : ℕ) (v : ℝ) : Z_up n v v = F_m3 n (v ^ (1 / (2 * pVal n))) := by
  unfold Z_up
  simp

/-! ### Exact geometric-sum identities for `homSym n 3` and `defectD n 3` -/

lemma homSym_perm (n m : ℕ) (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    homSym n m (x ∘ σ) = homSym n m x := by
  unfold homSym
  refine Finset.sum_bij (fun c _ => c ∘ σ.symm) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hc ⊢
    refine ⟨fun j => hc.1 (σ.symm j), ?_⟩
    simpa [Function.comp] using (Equiv.sum_comp σ.symm c).trans hc.2
  · intro c1 _ c2 _ h
    funext j
    have := congrFun h (σ j)
    simpa [Function.comp] using this
  · intro c hc
    refine ⟨c ∘ σ, ?_, by funext j; simp [Function.comp]⟩
    simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hc ⊢
    refine ⟨fun j => hc.1 (σ j), ?_⟩
    simpa [Function.comp] using (Equiv.sum_comp σ c).trans hc.2
  · intro c _
    have hprod := Equiv.prod_comp σ.symm (fun j : Fin m => (x (σ j)) ^ c j)
    simpa [Function.comp] using hprod.symm

lemma defectD_perm (n m : ℕ) (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    defectD n m (x ∘ σ) = defectD n m x := by
  unfold defectD
  rw [homSym_perm]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ x]

lemma defectD_three_swap01 (n : ℕ) (x y z : ℝ) :
    defectD n 3 ![x, y, z] = defectD n 3 ![y, x, z] := by
  have h := defectD_perm n 3 ![y, x, z] (Equiv.swap (0 : Fin 3) 1)
  have hvec : (![y, x, z] ∘ Equiv.swap (0 : Fin 3) 1) = ![x, y, z] := by
    funext i; fin_cases i <;> rfl
  rw [hvec] at h
  exact h

lemma defectD_three_swap12 (n : ℕ) (x y z : ℝ) :
    defectD n 3 ![x, y, z] = defectD n 3 ![x, z, y] := by
  have h := defectD_perm n 3 ![x, z, y] (Equiv.swap (1 : Fin 3) 2)
  have hvec : (![x, z, y] ∘ Equiv.swap (1 : Fin 3) 2) = ![x, y, z] := by
    funext i; fin_cases i <;> rfl
  rw [hvec] at h
  exact h

lemma defectD_three_cycle (n : ℕ) (x y z : ℝ) :
    defectD n 3 ![x, y, z] = defectD n 3 ![y, z, x] := by
  rw [defectD_three_swap01, defectD_three_swap12]

/-- Recurrence for `homSym (n + 1) 3 ![x, y, z]`. -/
lemma homSym_three_succ (n : ℕ) (x y z : ℝ) :
    homSym (n + 1) 3 ![x, y, z] =
      x * homSym n 3 ![x, y, z] + ∑ j ∈ Finset.range (n + 2), y ^ j * z ^ (n + 1 - j) := by
  unfold homSym
  let Spos : Finset (Fin 3 → ℕ) := (compositions (n + 1) 3).filter fun c => 0 < c 0
  let Szero : Finset (Fin 3 → ℕ) := (compositions (n + 1) 3).filter fun c => ¬ 0 < c 0
  have hpart : ∑ c ∈ compositions (n + 1) 3, ∏ j : Fin 3, (![x, y, z] j) ^ c j =
      (∑ c ∈ Spos, ∏ j : Fin 3, (![x, y, z] j) ^ c j) +
      (∑ c ∈ Szero, ∏ j : Fin 3, (![x, y, z] j) ^ c j) := by
    rw [← Finset.sum_filter_add_sum_filter_not (compositions (n + 1) 3) (fun c => 0 < c 0)]
  rw [hpart]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun c _ => ![c 0 - 1, c 1, c 2]) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Spos, compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Fin.sum_univ_three] at hc ⊢
      have h0 : 0 < c 0 := hc.2
      have hsum : c 0 + c 1 + c 2 = n + 1 := hc.1.2
      refine ⟨fun j => by fin_cases j <;> simp <;> omega, by simp; omega⟩
    · intro c1 hc1 c2 hc2 heq
      simp only [Spos, Finset.mem_filter] at hc1 hc2
      have h0 : c1 0 - 1 = c2 0 - 1 := congrFun heq 0
      have h1 : c1 1 = c2 1 := congrFun heq 1
      have h2 : c1 2 = c2 2 := congrFun heq 2
      funext j; match j with
      | 0 => omega
      | 1 => exact h1
      | 2 => exact h2
    · intro c hc
      simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Fin.sum_univ_three] at hc
      have hc0 := hc.1 0; have hc1 := hc.1 1; have hc2 := hc.1 2
      refine ⟨![c 0 + 1, c 1, c 2], ?_, ?_⟩
      · simp only [Spos, compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Fin.sum_univ_three]
        exact ⟨⟨fun j => by fin_cases j <;> simp <;> omega, by simp; omega⟩, by simp⟩
      · funext j; fin_cases j <;> simp
    · intro c hc
      simp only [Spos, Finset.mem_filter] at hc
      have h0 : c 0 = (c 0 - 1) + 1 := by omega
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      conv_lhs => rw [h0, pow_succ]
      ring
  · refine Finset.sum_bij (fun c _ => c 1) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Szero, compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Fin.sum_univ_three] at hc ⊢
      omega
    · intro c1 hc1 c2 hc2 heq
      simp only [Szero, compositions, Finset.mem_filter, Fin.sum_univ_three] at hc1 hc2
      funext j; match j with
      | 0 => omega
      | 1 => exact heq
      | 2 => omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨![0, j, n + 1 - j], ?_, by simp⟩
      simp only [Szero, compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Fin.sum_univ_three]
      exact ⟨⟨fun k => by match k with | 0 => simp | 1 => simp; omega | 2 => simp,
        by simp; omega⟩, by simp⟩
    · intro c hc
      simp only [Szero, compositions, Finset.mem_filter, Fin.sum_univ_three] at hc
      have h0 : c 0 = 0 := by omega
      have h2 : c 2 = n + 1 - c 1 := by omega
      simp [Fin.prod_univ_three, h0, h2]

/-- Two-variable geometric sum identity. -/
lemma geom_sum_two (k : ℕ) (y z : ℝ) :
    (z - y) * ∑ j ∈ Finset.range (k + 1), y ^ j * z ^ (k - j) = z ^ (k + 1) - y ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range (k + 1), y ^ j * z ^ (k + 1 - j) =
        z * ∑ j ∈ Finset.range (k + 1), y ^ j * z ^ (k - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp : k + 1 - j = (k - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hsplit, Nat.sub_self, pow_zero, mul_one, mul_add]
    have h1 : (z - y) * (z * ∑ j ∈ Finset.range (k + 1), y ^ j * z ^ (k - j)) =
        z * ((z - y) * ∑ j ∈ Finset.range (k + 1), y ^ j * z ^ (k - j)) := by ring
    rw [h1, ih]
    ring

/-- Closed-form geometric-sum identity for `homSym n 3 ![x, y, z]`. -/
lemma homSym_three_geom (n : ℕ) (x y z : ℝ) :
    (y - x) * (z - y) * (z - x) * homSym n 3 ![x, y, z] =
      (y - x) * (z ^ (n + 2) - y ^ (n + 2)) - (z - y) * (y ^ (n + 2) - x ^ (n + 2)) := by
  induction n with
  | zero =>
    have h0 : homSym 0 3 ![x, y, z] = 1 := by
      unfold homSym
      have hcomp : compositions 0 3 = {fun _ => 0} := by
        ext c
        simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Fin.sum_univ_three, Finset.mem_singleton]
        constructor
        · intro ⟨_, hsum⟩; funext j; match j with | 0 => omega | 1 => omega | 2 => omega
        · rintro rfl; exact ⟨fun _ => Nat.zero_lt_one, by simp⟩
      rw [hcomp]; simp
    rw [h0]; ring
  | succ n ih =>
    rw [homSym_three_succ, mul_add]
    have h1 : (y - x) * (z - y) * (z - x) * (x * homSym n 3 ![x, y, z]) =
        x * ((y - x) * (z - y) * (z - x) * homSym n 3 ![x, y, z]) := by ring
    have h2 : (y - x) * (z - y) * (z - x) * ∑ j ∈ Finset.range (n + 2), y ^ j * z ^ (n + 1 - j) =
        (y - x) * (z - x) * ((z - y) * ∑ j ∈ Finset.range (n + 2), y ^ j * z ^ (n + 1 - j)) := by
      ring
    rw [h1, ih, h2, geom_sum_two (n + 1) y z]
    ring

/-- Diagonal weighted geometric-sum identity for `homSym n 3 ![x, y, y]`. -/
lemma homSym_three_diag (n : ℕ) (x y : ℝ) :
    (x - y) ^ 2 * homSym n 3 ![x, y, y] =
      x ^ (n + 2) - ((n : ℝ) + 2) * x * y ^ (n + 1) + ((n : ℝ) + 1) * y ^ (n + 2) := by
  induction n with
  | zero =>
    have h0 : homSym 0 3 ![x, y, y] = 1 := by
      unfold homSym
      have hcomp : compositions 0 3 = {fun _ => 0} := by
        ext c
        simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Fin.sum_univ_three, Finset.mem_singleton]
        constructor
        · intro ⟨_, hsum⟩; funext j; match j with | 0 => omega | 1 => omega | 2 => omega
        · rintro rfl; exact ⟨fun _ => Nat.zero_lt_one, by simp⟩
      rw [hcomp]; simp
    rw [h0]; norm_num; ring
  | succ n ih =>
    rw [homSym_three_succ]
    have hsum : ∑ j ∈ Finset.range (n + 2), y ^ j * y ^ (n + 1 - j) =
        ((n : ℝ) + 2) * y ^ (n + 1) := by
      have hterm : ∀ j ∈ Finset.range (n + 2), y ^ j * y ^ (n + 1 - j) = y ^ (n + 1) := by
        intro j hj
        have hle : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    rw [hsum, mul_add]
    have h1 : (x - y) ^ 2 * (x * homSym n 3 ![x, y, y]) =
        x * ((x - y) ^ 2 * homSym n 3 ![x, y, y]) := by ring
    rw [h1, ih]
    push_cast
    ring

/-- Diagonal defect identity `(x - y)^2 * D_{n,3}(x, y, y) = x^{n+2} * F_m3 n (y / x)`. -/
lemma defectD_three_diag {n : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x - y) ^ 2 * defectD n 3 ![x, y, y] = x ^ (n + 2) * F_m3 n (y / x) := by
  unfold defectD F_m3
  rw [mul_sub, homSym_three_diag, compCount_m3]
  have hprod : (∏ j : Fin 3, ![x, y, y] j) ^ ((n : ℝ) / (3 : ℕ)) =
      x ^ (pVal n) * y ^ (2 * pVal n) := by
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.cast_ofNat]
    change (x * y * y) ^ (pVal n) = x ^ (pVal n) * y ^ (2 * pVal n)
    rw [Real.mul_rpow (mul_nonneg hx.le hy.le) hy.le, Real.mul_rpow hx.le hy.le, mul_assoc,
      ← Real.rpow_add hy]
    congr 2; ring
  rw [hprod]
  have hr1 : x ^ (n + 2) * (y / x) ^ (n + 1) = x * y ^ (n + 1) := by
    rw [div_pow]; field_simp [hx.ne']; ring
  have hr2 : x ^ (n + 2) * (y / x) ^ (n + 2) = y ^ (n + 2) := by
    rw [div_pow]; field_simp [hx.ne']
  have hr3 : x ^ (n + 2) * (1 - y / x) ^ 2 * (y / x) ^ (2 * pVal n) =
      (x - y) ^ 2 * (x ^ (pVal n) * y ^ (2 * pVal n)) := by
    rw [Real.div_rpow hy.le hx.le]
    have hxn : x ^ (n : ℝ) = x ^ (pVal n) * x ^ (2 * pVal n) := by
      rw [← Real.rpow_add hx]
      congr 1; unfold pVal; ring
    have hxn2 : x ^ (n + 2) = x ^ 2 * (x ^ (pVal n) * x ^ (2 * pVal n)) := by
      rw [← hxn, Real.rpow_natCast, pow_add]; ring
    have hsub : x ^ 2 * (1 - y / x) ^ 2 = (x - y) ^ 2 := by
      field_simp [hx.ne']
    have hxp : x ^ (2 * pVal n) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    calc
      x ^ (n + 2) * (1 - y / x) ^ 2 * (y ^ (2 * pVal n) / x ^ (2 * pVal n))
        = (x ^ 2 * (1 - y / x) ^ 2) * (x ^ (pVal n) * y ^ (2 * pVal n)) *
            (x ^ (2 * pVal n) / x ^ (2 * pVal n)) := by rw [hxn2]; ring
      _ = (x - y) ^ 2 * (x ^ (pVal n) * y ^ (2 * pVal n)) := by
          rw [hsub, div_self hxp, mul_one]
  calc
    x ^ (n + 2) - ((n : ℝ) + 2) * x * y ^ (n + 1) + ((n : ℝ) + 1) * y ^ (n + 2) -
        (x - y) ^ 2 * (NVal n * (x ^ (pVal n) * y ^ (2 * pVal n)))
      = x ^ (n + 2) - ((n : ℝ) + 2) * (x ^ (n + 2) * (y / x) ^ (n + 1)) +
          ((n : ℝ) + 1) * (x ^ (n + 2) * (y / x) ^ (n + 2)) -
          NVal n * (x ^ (n + 2) * (1 - y / x) ^ 2 * (y / x) ^ (2 * pVal n)) := by
        rw [hr1, hr2, hr3]; ring
    _ = x ^ (n + 2) * (1 - ((n : ℝ) + 2) * (y / x) ^ (n + 1) +
          ((n : ℝ) + 1) * (y / x) ^ (n + 2) -
          NVal n * (1 - y / x) ^ 2 * (y / x) ^ (2 * pVal n)) := by ring

/-- Homogeneity of degree `n` for `homSym n m`. -/
lemma homSym_scale (n m : ℕ) (c : ℝ) (x : Fin m → ℝ) :
    homSym n m (fun j => c * x j) = c ^ n * homSym n m x := by
  unfold homSym
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [compositions, Finset.mem_filter] at hk
  have hprod : ∏ j : Fin m, (c * x j) ^ k j = (∏ j : Fin m, c ^ k j) * ∏ j : Fin m, (x j) ^ k j := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => mul_pow c (x j) (k j)
  rw [hprod, Finset.prod_pow_eq_pow_sum, hk.2]

/-- Homogeneity of degree `n` for `defectD n 3` under positive scaling. -/
lemma defectD_three_scale (n : ℕ) {c x y z : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    defectD n 3 ![c * x, c * y, c * z] = c ^ n * defectD n 3 ![x, y, z] := by
  unfold defectD
  have hvec : (![c * x, c * y, c * z] : Fin 3 → ℝ) = fun j => c * ![x, y, z] j := by
    funext j; fin_cases j <;> rfl
  rw [hvec, homSym_scale, mul_sub]
  congr 1
  have hprod : ∏ j : Fin 3, c * ![x, y, z] j = c ^ (3 : ℕ) * ∏ j : Fin 3, ![x, y, z] j := by
    simp [Fin.prod_univ_three]; ring
  rw [hprod, Real.mul_rpow (pow_nonneg hc.le 3) (by simp [Fin.prod_univ_three]; positivity)]
  have hcp : (c ^ (3 : ℕ)) ^ ((n : ℝ) / (3 : ℕ)) = c ^ n := by
    rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hc.le]
    have : ((3 : ℕ) : ℝ) * ((n : ℝ) / (3 : ℕ)) = (n : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [hcp]; ring

/-! ### Proposition 5.1: Ordered three-letter splitting identity -/

/-- Normalized form of Proposition 5.1 at `x = 1 < s < t`, cleared of denominators. -/
lemma ordered_three_letter_splitting_unit {n : ℕ} (hn : 1 ≤ n) {s t : ℝ}
    (hs : 1 < s) (hst : s < t) :
    (s - 1) * (t - s) * (t - 1) * defectD n 3 ![1, s, t] =
      (t - s) * X_up n s t +
      (s - 1) * (t ^ (n + 2) * Z_up n (t ^ (-(2 * pVal n))) ((s / t) ^ (2 * pVal n))) := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hp : 0 < pVal n := pVal_pos hn
  have hpne : pVal n ≠ 0 := hp.ne'
  set p := pVal n
  set N := NVal n
  set c := cVal n
  set e := s ^ (p / 5)
  set f := t ^ (p / 5)
  have he0 : 0 < e := Real.rpow_pos_of_pos hs0 _
  have hf0 : 0 < f := Real.rpow_pos_of_pos ht0 _
  have hene : e ≠ 0 := he0.ne'
  have hfne : f ≠ 0 := hf0.ne'
  -- Express every fractional and integer power of `s`, `t`, `s / t` in terms of `s, t, e, f`.
  have hsp : s ^ p = e ^ 5 := by
    rw [← Real.rpow_natCast e 5, ← Real.rpow_mul hs0.le]
    congr 1; ring
  have htp : t ^ p = f ^ 5 := by
    rw [← Real.rpow_natCast f 5, ← Real.rpow_mul ht0.le]
    congr 1; ring
  have hs2p : s ^ (2 * p) = e ^ 10 := by
    rw [← Real.rpow_natCast e 10, ← Real.rpow_mul hs0.le]
    congr 1; ring
  have ht2p : t ^ (2 * p) = f ^ 10 := by
    rw [← Real.rpow_natCast f 10, ← Real.rpow_mul ht0.le]
    congr 1; ring
  have hsn : s ^ n = e ^ 15 := by
    rw [← Real.rpow_natCast s n, ← Real.rpow_natCast e 15, ← Real.rpow_mul hs0.le]
    congr 1; unfold p; rw [← three_mul_pVal]; ring
  have htn : t ^ n = f ^ 15 := by
    rw [← Real.rpow_natCast t n, ← Real.rpow_natCast f 15, ← Real.rpow_mul ht0.le]
    congr 1; unfold p; rw [← three_mul_pVal]; ring
  have hsn1 : s ^ (n + 1) = s * e ^ 15 := by rw [pow_succ, hsn]; ring
  have hsn2 : s ^ (n + 2) = s ^ 2 * e ^ 15 := by rw [pow_add, hsn]; ring
  have htn1 : t ^ (n + 1) = t * f ^ 15 := by rw [pow_succ, htn]; ring
  have htn2 : t ^ (n + 2) = t ^ 2 * f ^ 15 := by rw [pow_add, htn]; ring
  have hs45 : s ^ (4 * p / 5) = e ^ 4 := by
    rw [← Real.rpow_natCast e 4, ← Real.rpow_mul hs0.le]; congr 1; ring
  have hsp1 : s ^ (p + 1) = s * e ^ 5 := by
    rw [Real.rpow_add hs0, Real.rpow_one, hsp]; ring
  have htp1 : t ^ (p + 1) = t * f ^ 5 := by
    rw [Real.rpow_add ht0, Real.rpow_one, htp]; ring
  have hs2p1 : s ^ (2 * p + 1) = s * e ^ 10 := by
    rw [Real.rpow_add hs0, Real.rpow_one, hs2p]; ring
  have hsmp : s ^ (-p) = (e ^ 5)⁻¹ := by
    rw [Real.rpow_neg hs0.le, hsp]
  have hsm2p : s ^ (-(2 * p)) = (e ^ 10)⁻¹ := by
    rw [Real.rpow_neg hs0.le, hs2p]
  have htm2p : t ^ (-(2 * p)) = (f ^ 10)⁻¹ := by
    rw [Real.rpow_neg ht0.le, ht2p]
  have hst_2p : (s / t) ^ (2 * p) = e ^ 10 / f ^ 10 := by
    rw [Real.div_rpow hs0.le ht0.le, hs2p, ht2p]
  have hst_root : ((s / t) ^ (2 * p)) ^ (1 / (2 * p)) = s / t := by
    rw [← Real.rpow_mul (div_nonneg hs0.le ht0.le)]
    have : 2 * p * (1 / (2 * p)) = 1 := by field_simp [hpne]
    rw [this, Real.rpow_one]
  have hst_p : (s / t) ^ p = e ^ 5 / f ^ 5 := by
    rw [Real.div_rpow hs0.le ht0.le, hsp, htp]
  have hst_45 : (s / t) ^ (4 * p / 5) = e ^ 4 / f ^ 4 := by
    rw [Real.div_rpow hs0.le ht0.le, hs45]
    congr 1
    rw [← Real.rpow_natCast f 4, ← Real.rpow_mul ht0.le]; congr 1; ring
  have hst_n1 : (s / t) ^ (n + 1) = s * e ^ 15 / (t * f ^ 15) := by
    rw [div_pow, hsn1, htn1]
  have hst_n2 : (s / t) ^ (n + 2) = s ^ 2 * e ^ 15 / (t ^ 2 * f ^ 15) := by
    rw [div_pow, hsn2, htn2]
  -- Rewrite LHS
  have hLHS : (s - 1) * (t - s) * (t - 1) * defectD n 3 ![1, s, t] =
      (s - 1) * (t ^ 2 * f ^ 15 - s ^ 2 * e ^ 15) - (t - s) * (s ^ 2 * e ^ 15 - 1) -
        N * (s - 1) * (t - s) * (t - 1) * e ^ 5 * f ^ 5 := by
    unfold defectD
    rw [mul_sub, homSym_three_geom, compCount_m3, one_pow, hsn2, htn2]
    have hprod : (∏ j : Fin 3, ![1, s, t] j) ^ ((n : ℝ) / (3 : ℕ)) = e ^ 5 * f ^ 5 := by
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_mul, Nat.cast_ofNat]
      change (s * t) ^ p = e ^ 5 * f ^ 5
      rw [Real.mul_rpow hs0.le ht0.le, hsp, htp]
    rw [hprod]
    ring
  rw [hLHS]
  -- Unfold X_up and Z_up and substitute every rpow in terms of `(p, s, e, t, f, c, N)`
  unfold X_up Z_up F_m3 g_m3 h_m3 W_m3 V_m3 J_m3 Phi_m3 deltaVal
  dsimp only
  change _ = (t - s) * (1 - ((n : ℝ) + 2) * s ^ (n + 1) + ((n : ℝ) + 1) * s ^ (n + 2) -
        N * (1 - s) ^ 2 * s ^ (2 * p) +
        N * ((1 / 2) * (s - 1) * (s ^ p - 1) ^ 2 * (t ^ (p + 1) - s ^ (p + 1)) +
          (s - 1) * ((s ^ (2 * p + 1) - s) / (2 * p) - (s - 1) * s ^ p -
            (1 / 2) * s * (s ^ p - 1) ^ 2) * (t ^ p - s ^ p) -
          c * ((s - 1) * s * (s ^ p - s ^ (-p)) ^ 2 * (1 - 1 / 16 * s ^ (-(2 * p)))) *
            (t ^ p - 5 * s ^ (4 * p / 5) * f + 4 * s ^ p))) +
      (s - 1) * (t ^ (n + 2) *
        (1 - ((n : ℝ) + 2) * (((s / t) ^ (2 * p)) ^ (1 / (2 * p))) ^ (n + 1) +
          ((n : ℝ) + 1) * (((s / t) ^ (2 * p)) ^ (1 / (2 * p))) ^ (n + 2) -
          N * (1 - ((s / t) ^ (2 * p)) ^ (1 / (2 * p))) ^ 2 *
            (((s / t) ^ (2 * p)) ^ (1 / (2 * p))) ^ (2 * p) +
          N / (2 * p) * ((s / t) ^ (2 * p) - t ^ (-(2 * p))) *
            ((1 - ((s / t) ^ (2 * p)) ^ (1 / (2 * p))) *
              (p * (1 - ((s / t) ^ (2 * p)) ^ (1 / (2 * p))) -
                ((s / t) ^ (2 * p)) ^ (1 / (2 * p)) *
                  (1 - (((s / t) ^ (2 * p)) ^ (1 / (2 * p))) ^ p))) +
          N * c * ((s / t) ^ (2 * p) - t ^ (-(2 * p))) ^ 2 *
            (((s / t) ^ (2 * p)) ^ (1 / (2 * p)) / (s / t) ^ (2 * p)) *
            ((1 - ((s / t) ^ (2 * p)) ^ (1 / (2 * p))) *
              (1 - 5 * (((s / t) ^ (2 * p)) ^ (1 / (2 * p))) ^ (4 * p / 5) +
                4 * (((s / t) ^ (2 * p)) ^ (1 / (2 * p))) ^ p)) *
            (1 - 1 / 16 * (t ^ (-(2 * p)) / (s / t) ^ (2 * p)))))
  have hn_eq : (n : ℝ) = 3 * p := (three_mul_pVal n).symm
  rw [hst_root, hst_n1, hst_n2, hst_2p, hst_p, hst_45,
    hsn1, hsn2, htn2, hsp, htp, hs2p, hs45, hsp1, htp1, hs2p1, hsmp, hsm2p, htm2p, hn_eq]
  field_simp [hpne, hs0.ne', ht0.ne', hene, hfne]
  ring

/-- **Proposition 5.1 (Ordered three-letter splitting identity)**:
For all `n >= 1` and `0 < x < y < z`,
`D_{n,3}(x, y, z) = x^{n+2} X(y/x, z/x) / ((y - x)(z - x)) + z^{n+2} Z((x/z)^{2p}, (y/z)^{2p}) / ((z - x)(z - y))`. -/
theorem ordered_three_letter_splitting {n : ℕ} (hn : 1 ≤ n) {x y z : ℝ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    defectD n 3 ![x, y, z] =
      x ^ (n + 2) * X_ker n (y / x) (z / x) / ((y - x) * (z - x)) +
      z ^ (n + 2) * Z_ker n ((x / z) ^ (2 * pVal n)) ((y / z) ^ (2 * pVal n)) /
        ((z - x) * (z - y)) := by
  have hy : 0 < y := hx.trans hxy
  have hz : 0 < z := hy.trans hyz
  set s := y / x
  set t := z / x
  have hs1 : 1 < s := (one_lt_div hx).mpr hxy
  have hst : s < t := div_lt_div_of_pos_right hyz hx
  have hscale : defectD n 3 ![x, y, z] = x ^ n * defectD n 3 ![1, s, t] := by
    have hvec : (![x, y, z] : Fin 3 → ℝ) = ![x * 1, x * s, x * t] := by
      simp [s, t, mul_div_cancel₀ _ hx.ne']
    rw [hvec]
    exact defectD_three_scale n hx zero_le_one (by linarith) (by linarith)
  have hXeq : X_ker n s t = X_up n s t := by simp [X_ker, hst.le]
  have hu_le_v : (x / z) ^ (2 * pVal n) ≤ (y / z) ^ (2 * pVal n) :=
    Real.rpow_le_rpow (div_nonneg hx.le hz.le) (div_le_div_of_nonneg_right hxy.le hz.le)
      (by linarith [pVal_pos hn])
  have hZeq : Z_ker n ((x / z) ^ (2 * pVal n)) ((y / z) ^ (2 * pVal n)) =
      Z_up n (t ^ (-(2 * pVal n))) ((s / t) ^ (2 * pVal n)) := by
    simp only [Z_ker, hu_le_v, ↓reduceIte]
    have h1 : x / z = t⁻¹ := by simp [t]
    have h2 : y / z = s / t := by simp [s, t, div_div_div_cancel_right₀ hx.ne']
    rw [h1, h2, Real.inv_rpow (by linarith : 0 ≤ t), Real.rpow_neg (by linarith : 0 ≤ t)]
  rw [hscale, hXeq, hZeq]
  have hunit := ordered_three_letter_splitting_unit hn hs1 hst
  have hzx : z = x * t := by simp [t, mul_div_cancel₀ _ hx.ne']
  have hyx : y = x * s := by simp [s, mul_div_cancel₀ _ hx.ne']
  have hs_ne : s - 1 ≠ 0 := by linarith
  have hts_ne : t - s ≠ 0 := by linarith
  have ht_ne : t - 1 ≠ 0 := by linarith
  have hD : defectD n 3 ![1, s, t] =
      X_up n s t / ((s - 1) * (t - 1)) +
      t ^ (n + 2) * Z_up n (t ^ (-(2 * pVal n))) ((s / t) ^ (2 * pVal n)) / ((t - 1) * (t - s)) := by
    field_simp [hs_ne, hts_ne, ht_ne]
    linarith [hunit]
  rw [hD, hzx, hyx, mul_pow]
  have h1 : x * s - x = x * (s - 1) := by ring
  have h2 : x * t - x = x * (t - 1) := by ring
  have h3 : x * t - x * s = x * (t - s) := by ring
  rw [h1, h2, h3]
  have hxne : x ≠ 0 := hx.ne'
  field_simp [hxne, hs_ne, hts_ne, ht_ne]
  ring

/-! ### Remark 5.2: Block-separated anchor kernel `K_a(y, z)` -/

/-- Block-separated three-letter anchor kernel `K_a(y, z)` for anchor `a > 0` (Remark 5.2).
Supported on the two open quadrants `(a, infty)^2` (via `X_ker`) and `(0, a)^2` (via `Z_ker`),
and zero on the cross quadrants and on the anchor lines `y = a` or `z = a`. -/
def K_m3 (n : ℕ) (a y z : ℝ) : ℝ :=
  if a < y ∧ a < z then
    a ^ (n + 2) * X_ker n (y / a) (z / a) / ((y - a) * (z - a))
  else if y < a ∧ z < a then
    a ^ (n + 2) * Z_ker n ((y / a) ^ (2 * pVal n)) ((z / a) ^ (2 * pVal n)) / ((a - y) * (a - z))
  else
    0

/-- **Remark 5.2 (Block PSDness)**: If `Z_ker n` is PSD on `(0, 1]` and `X_ker n` is PSD on `[1, infty)`,
then for every anchor `a > 0`, `K_m3 n a` is PSD on `(0, infty)`. -/
theorem K_m3_isPSDKernel {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (hZ : IsPSDKernel (Ioc 0 1) (Z_ker n))
    (hX : IsPSDKernel (Ici 1) (X_ker n)) :
    IsPSDKernel (Ioi 0) (K_m3 n a) := by
  have hp : 0 < pVal n := pVal_pos hn
  have hZ' := isPSDKernel_iff_quadratic.mp hZ
  have hX' := isPSDKernel_iff_quadratic.mp hX
  rw [isPSDKernel_iff_quadratic]
  refine ⟨fun y _ z _ => ?_, fun r x c hx => ?_⟩
  · unfold K_m3
    by_cases h1 : a < y ∧ a < z
    · simp only [h1.1, h1.2, and_self, ↓reduceIte, X_ker_symm]; ring
    · have h1' : ¬ (a < z ∧ a < y) := fun h => h1 ⟨h.2, h.1⟩
      by_cases h2 : y < a ∧ z < a
      · simp only [h1, h1', h2.1, h2.2, and_self, ↓reduceIte, Z_ker_symm]; ring
      · have h2' : ¬ (z < a ∧ y < a) := fun h => h2 ⟨h.2, h.1⟩
        simp only [h1, h1', h2, h2', ↓reduceIte]
  · -- Split the quadratic form into the upper block (`a < x i`) and the lower block (`x i < a`).
    let dUp : Fin r → ℝ := fun i => if a < x i then c i / (x i - a) else 0
    let dLo : Fin r → ℝ := fun i => if x i < a then c i / (a - x i) else 0
    let xUp : Fin r → ℝ := fun i => if a < x i then x i / a else 1
    let xLo : Fin r → ℝ := fun i => if x i < a then (x i / a) ^ (2 * pVal n) else 1
    have hsplit :
        ∑ i : Fin r, ∑ j : Fin r, c i * K_m3 n a (x i) (x j) * c j =
          a ^ (n + 2) * (∑ i : Fin r, ∑ j : Fin r, dUp i * X_ker n (xUp i) (xUp j) * dUp j) +
          a ^ (n + 2) * (∑ i : Fin r, ∑ j : Fin r, dLo i * Z_ker n (xLo i) (xLo j) * dLo j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold K_m3
      by_cases hi1 : a < x i <;> by_cases hj1 : a < x j
      · have hi2 : ¬ x i < a := not_lt.mpr hi1.le
        have hj2 : ¬ x j < a := not_lt.mpr hj1.le
        simp only [hi1, hj1, hi2, hj2, and_self, ↓reduceIte, dUp, dLo, xUp, xLo, zero_mul,
          mul_zero, add_zero]
        field_simp [(sub_pos.mpr hi1).ne', (sub_pos.mpr hj1).ne']
      · by_cases hi2 : x i < a <;> by_cases hj2 : x j < a
        · exfalso; linarith
        · exfalso; linarith
        · simp [hi1, hj1, hi2, hj2, dUp, dLo]
        · simp [hi1, hj1, hi2, hj2, dUp, dLo]
      · by_cases hi2 : x i < a <;> by_cases hj2 : x j < a
        · exfalso; linarith
        · simp [hi1, hj1, hi2, hj2, dUp, dLo]
        · exfalso; linarith
        · simp [hi1, hj1, hi2, hj2, dUp, dLo]
      · by_cases hi2 : x i < a <;> by_cases hj2 : x j < a
        · simp only [hi1, hj1, hi2, hj2, and_self, ↓reduceIte, dUp, dLo, xUp, xLo,
            zero_mul, mul_zero, zero_add]
          field_simp [(sub_pos.mpr hi2).ne', (sub_pos.mpr hj2).ne']
        · simp [hi1, hj1, hi2, hj2, dUp, dLo]
        · simp [hi1, hj1, hi2, hj2, dUp, dLo]
        · simp [hi1, hj1, hi2, hj2, dUp, dLo]
    rw [hsplit]
    have hUp_nn : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, dUp i * X_ker n (xUp i) (xUp j) * dUp j := by
      refine hX'.2 r xUp dUp fun i => ?_
      simp only [xUp]
      split_ifs with hi
      · exact (one_le_div ha).mpr hi.le
      · exact le_rfl
    have hLo_nn : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, dLo i * Z_ker n (xLo i) (xLo j) * dLo j := by
      refine hZ'.2 r xLo dLo fun i => ?_
      simp only [xLo]
      split_ifs with hi
      · refine ⟨Real.rpow_pos_of_pos (div_pos (hx i) ha) _, ?_⟩
        exact Real.rpow_le_one (div_nonneg (hx i).le ha.le) ((div_le_one ha).mpr hi.le) (by linarith)
      · exact ⟨zero_lt_one, le_rfl⟩
    exact add_nonneg (mul_nonneg (pow_nonneg ha.le _) hUp_nn)
      (mul_nonneg (pow_nonneg ha.le _) hLo_nn)

/-- Evaluation `homSym n 3 ![1, 1, 1] = NVal n`. -/
lemma homSym_three_ones (n : ℕ) : homSym n 3 ![1, 1, 1] = NVal n := by
  induction n with
  | zero =>
    unfold homSym NVal
    have hcomp : compositions 0 3 = {fun _ => 0} := by
      ext c
      simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Fin.sum_univ_three, Finset.mem_singleton]
      constructor
      · intro ⟨_, hsum⟩; funext j; match j with | 0 => omega | 1 => omega | 2 => omega
      · rintro rfl; exact ⟨fun _ => Nat.zero_lt_one, by simp⟩
    rw [hcomp]; norm_num
  | succ k ih =>
    rw [homSym_three_succ, one_mul, ih]
    simp only [one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold NVal; push_cast; ring

/-- **Remark 5.2 (Cyclic splitting for all positive triples)**:
For every `n >= 1` and ALL `x, y, z > 0` (distinct, repeated, or equal),
`D_{n,3}(x, y, z) = K_m3 n x y z + K_m3 n y z x + K_m3 n z x y`. -/
theorem K_m3_cyclic_split {n : ℕ} (hn : 1 ≤ n) {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    defectD n 3 ![x, y, z] = K_m3 n x y z + K_m3 n y z x + K_m3 n z x y := by
  -- Helper for ordered triple `a < b < c`
  have hord : ∀ {a b c : ℝ}, 0 < a → a < b → b < c →
      defectD n 3 ![a, b, c] = K_m3 n a b c + K_m3 n b c a + K_m3 n c a b := by
    intro a b c ha hab hbc
    have hac : a < c := hab.trans hbc
    have hKa : K_m3 n a b c = a ^ (n + 2) * X_ker n (b / a) (c / a) / ((b - a) * (c - a)) := by
      unfold K_m3; simp [hab, hac]
    have hKb : K_m3 n b c a = 0 := by
      unfold K_m3
      have h1 : ¬ (b < c ∧ b < a) := fun h => not_lt.mpr hab.le h.2
      have h2 : ¬ (c < b ∧ a < b) := fun h => not_lt.mpr hbc.le h.1
      simp [h1, h2]
    have hKc : K_m3 n c a b =
        c ^ (n + 2) * Z_ker n ((a / c) ^ (2 * pVal n)) ((b / c) ^ (2 * pVal n)) /
          ((c - a) * (c - b)) := by
      unfold K_m3
      have h1 : ¬ (c < a ∧ c < b) := fun h => not_lt.mpr hac.le h.1
      simp [h1, hac, hbc]
    rw [hKa, hKb, hKc, add_zero]
    exact ordered_three_letter_splitting hn ha hab hbc
  -- Helper for two equal: `a = b < c`
  have hlo2 : ∀ {a c : ℝ}, 0 < a → a < c →
      defectD n 3 ![a, a, c] = K_m3 n a a c + K_m3 n a c a + K_m3 n c a a := by
    intro a c ha hac
    have h1 : K_m3 n a a c = 0 := by unfold K_m3; simp
    have h2 : K_m3 n a c a = 0 := by unfold K_m3; simp
    have h3 : K_m3 n c a a = c ^ (n + 2) * F_m3 n (a / c) / (c - a) ^ 2 := by
      unfold K_m3
      have hlt : ¬ c < a := not_lt.mpr hac.le
      simp only [hlt, hac, and_self, ↓reduceIte, Z_ker, le_rfl, Z_up_diag]
      have hroot : ((a / c) ^ (2 * pVal n)) ^ (1 / (2 * pVal n)) = a / c := by
        rw [← Real.rpow_mul (div_nonneg ha.le (ha.trans hac).le)]
        have hpne : pVal n ≠ 0 := (pVal_pos hn).ne'
        have : 2 * pVal n * (1 / (2 * pVal n)) = 1 := by field_simp [hpne]
        rw [this, Real.rpow_one]
      rw [hroot, sq]
    rw [h1, h2, h3, zero_add, zero_add]
    have hD := defectD_three_diag (n := n) (ha.trans hac) ha
    rw [defectD_three_cycle] at hD
    have hne : (c - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hac.ne')
    exact (eq_div_iff hne).mpr (by rw [mul_comm]; exact hD)
  -- Helper for two equal: `a < c = c`
  have hhi2 : ∀ {a c : ℝ}, 0 < a → a < c →
      defectD n 3 ![a, c, c] = K_m3 n a c c + K_m3 n c c a + K_m3 n c a c := by
    intro a c ha hac
    have h2 : K_m3 n c c a = 0 := by unfold K_m3; simp
    have h3 : K_m3 n c a c = 0 := by unfold K_m3; simp
    have h1 : K_m3 n a c c = a ^ (n + 2) * F_m3 n (c / a) / (c - a) ^ 2 := by
      unfold K_m3
      simp only [hac, and_self, ↓reduceIte, X_ker, le_rfl, X_up_diag n (div_pos (ha.trans hac) ha), sq]
    rw [h1, h2, h3, add_zero, add_zero]
    have hD := defectD_three_diag (n := n) ha (ha.trans hac)
    have hsq : (a - c) ^ 2 = (c - a) ^ 2 := by ring
    rw [hsq] at hD
    have hne : (c - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hac.ne')
    exact (eq_div_iff hne).mpr (by rw [mul_comm]; exact hD)
  -- Helper for all three equal
  have heq3 : ∀ {a : ℝ}, 0 < a →
      defectD n 3 ![a, a, a] = K_m3 n a a a + K_m3 n a a a + K_m3 n a a a := by
    intro a ha
    have hK : K_m3 n a a a = 0 := by unfold K_m3; simp
    rw [hK, add_zero, add_zero]
    unfold defectD homSym
    have hterm : ∀ c ∈ compositions n 3, ∏ j : Fin 3, (![a, a, a] j) ^ c j = a ^ n := by
      intro c hc
      simp only [compositions, Finset.mem_filter, Fin.sum_univ_three] at hc
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← pow_add, ← pow_add, hc.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((compositions n 3).card : ℝ) = (compCount n 3 : ℝ) := by
      have h1 : homSym n 3 ![1, 1, 1] = ((compositions n 3).card : ℝ) := by
        unfold homSym
        have ht : ∀ c ∈ compositions n 3, ∏ j : Fin 3, (![(1 : ℝ), 1, 1] j) ^ c j = 1 := by
          intro c _; simp [Fin.prod_univ_three]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← h1, compCount_m3, homSym_three_ones]
    rw [hcard]
    have hprod : (∏ j : Fin 3, ![a, a, a] j) ^ ((n : ℝ) / (3 : ℕ)) = a ^ n := by
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Nat.cast_ofNat]
      have : a * a * a = a ^ (3 : ℕ) := by ring
      rw [this, ← Real.rpow_natCast a 3, ← Real.rpow_mul ha.le]
      have h3 : ((3 : ℕ) : ℝ) * ((n : ℝ) / 3) = (n : ℝ) := by push_cast; ring
      rw [h3, Real.rpow_natCast]
    rw [hprod, sub_self]
  -- Case split on the relative order of `x, y, z`
  have hKsym : ∀ u v w, K_m3 n u v w = K_m3 n u w v := fun u v w => by
    unfold K_m3
    by_cases h1 : u < v ∧ u < w
    · simp only [h1.1, h1.2, and_self, ↓reduceIte, X_ker_symm]; ring
    · have h1' : ¬ (u < w ∧ u < v) := fun h => h1 ⟨h.2, h.1⟩
      by_cases h2 : v < u ∧ w < u
      · simp only [h1, h1', h2.1, h2.2, and_self, ↓reduceIte, Z_ker_symm]; ring
      · have h2' : ¬ (w < u ∧ v < u) := fun h => h2 ⟨h.2, h.1⟩
        simp only [h1, h1', h2, h2', ↓reduceIte]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact hord hx hxy hyz
    · exact hhi2 hx hxy
    · rcases lt_trichotomy x z with hxz | rfl | hzx
      · rw [defectD_three_swap12, hord hx hxz hzy]
        rw [hKsym x z y, hKsym z y x, hKsym y x z]; ring
      · rw [defectD_three_swap12, hlo2 hx hxy]
        rw [hKsym x x y, hKsym x y x, hKsym y x x]; ring
      · rw [defectD_three_cycle, defectD_three_cycle, hord hz hzx hxy]; ring
  · rcases lt_trichotomy x z with hxz | rfl | hzx
    · exact hlo2 hx hxz
    · exact heq3 hx
    · rw [defectD_three_cycle, defectD_three_cycle, hhi2 hz hzx]; ring
  · rcases lt_trichotomy x z with hxz | rfl | hzx
    · rw [defectD_three_swap01, hord hy hyx hxz]
      rw [hKsym y x z, hKsym x z y, hKsym z y x]; ring
    · rw [defectD_three_cycle, hhi2 hy hyx]; ring
    · rcases lt_trichotomy y z with hyz | rfl | hzy
      · rw [defectD_three_cycle, hord hy hyz hzx]; ring
      · rw [defectD_three_cycle, hlo2 hy hyx]; ring
      · rw [defectD_three_swap01, defectD_three_swap12, defectD_three_swap01, hord hz hzy hyx]
        rw [hKsym z y x, hKsym y x z, hKsym x z y]; ring

end
end RefinedBMV
