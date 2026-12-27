module

public import NonnegProj.SchurProjection
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Closed-Form Infinite Counterexample Families for All `n ≥ 4` (Theorems 6, 7, 8 & Corollary 9)

Formalizes Section 5 of the manuscript together with the `{0, 1}` unimodular upper-bidiagonal
family covering every `n ≥ 4`:
1. `{0, 1}` unimodular upper-bidiagonal family `unimodularBidiag n` (`det = 1`) for ALL `n ≥ 4`.
2. Theorem 6: Doubly stochastic circulant family `W_n = (I_n + C_n) / 2` for all odd `n ≥ 5`,
   including `det(I_n + C_n) = 2`, exact inverse, exact Gram inverse `(1/4)(-1)^d (n - 2d)`,
   exact projection coordinates `(-1)^{d+1} (n - 2d) / n`, squared residual `1/n`, and exact count
   `2 ⌊(n - 1) / 4⌋ ≥ 2` of strictly negative coordinates per column.
3. Theorem 7: Unimodular `det = 1` integer family `G_n = I_n + C_n + E_{n-1,n-1}` for all even
   `n ≥ 4`, including `det = 1`, exact integer inverse, exact integer Gram inverse `P_n`, exact
   negative coordinate count `n/2 - 1 ≥ 1`, and exact extrema `-(2n-5)/(2n-3)` and `-(2n-2)/n`.
4. Theorem 8: Unified one-parameter doubly stochastic circulant family
   `W_n^{(α)} = α I_n + (1 - α) C_n` for ALL `n ≥ 4` and ALL `α ∈ (0, 1) \ {1/2}`, including
   Gram symmetry `gram(W_n^{(1-α)}) = gram(W_n^{(α)})`, exact inverse, exact Gram inverse,
   positivity of `P_{(k+2) mod n, k}`, and strictly positive doubly stochastic circulant
   perturbations.
5. Corollary 9: `n² × n` Shannon channel-inclusion dictionary submatrix `dictMat K` satisfying
   `gram (dictMat K) = n • gram K` for every circulant `K`, realizing genuine channel-inclusion
   counterexamples for every `n ≥ 4`.
-/

@[expose] public section

namespace NonnegProj

open scoped Matrix BigOperators

/-! ### Auxiliary Parity, Modular Arithmetic, and Shift-Matrix Lemmas -/

lemma left_inv_of_right_inv {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : A * B = 1) :
    B * A = 1 := by
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 : (A * B).det = 1 := by rw [h, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    norm_num at h1
  rw [← Matrix.inv_eq_right_inv h]
  exact Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)

lemma neg_one_pow_add_mod {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h]
  simp [pow_add, pow_mul]

lemma pred_mod_eq {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (i.val + n - 1) % n = if i.val = 0 then n - 1 else i.val - 1 := by
  have hi := i.isLt
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte, zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [hi0, ↓reduceIte]
    have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma pred_succ_mod {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ((i.val + n - 1) % n + 1) % n = i.val := by
  rw [pred_mod_eq hn i]
  have hi := i.isLt
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, Nat.mod_self]
  · simp only [hi0, ↓reduceIte]
    have h1 : i.val - 1 + 1 = i.val := by omega
    rw [h1, Nat.mod_eq_of_lt hi]

lemma mod_pred_of_succ_eq {n : ℕ} (hn : 0 < n) {i k : Fin n}
    (h : i.val = (k.val + 1) % n) : k.val = (i.val + n - 1) % n := by
  rw [pred_mod_eq hn i]
  have hk := k.isLt
  by_cases hk1 : k.val + 1 < n
  · rw [Nat.mod_eq_of_lt hk1] at h
    have hi0 : i.val ≠ 0 := by omega
    simp only [hi0, ↓reduceIte]
    omega
  · have hk2 : k.val + 1 = n := by omega
    rw [hk2, Nat.mod_self] at h
    simp only [h, ↓reduceIte]
    omega

lemma cyclicDist_eq_ite {n : ℕ} (i j : Fin n) :
    cyclicDist n i j = if j.val ≤ i.val then i.val - j.val else i.val + n - j.val := by
  unfold cyclicDist
  have hi := i.isLt; have hj := j.isLt
  by_cases hle : j.val ≤ i.val
  · simp only [hle, ↓reduceIte]
    have h1 : i.val + n - j.val = (i.val - j.val) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [hle, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)

lemma cyclicDist_lt {n : ℕ} (hn : 0 < n) (i j : Fin n) : cyclicDist n i j < n :=
  Nat.mod_lt _ hn

lemma cyclicDist_self {n : ℕ} (i : Fin n) : cyclicDist n i i = 0 := by
  rw [cyclicDist_eq_ite]; simp

lemma cyclicDist_eq_zero_iff {n : ℕ} (i j : Fin n) : cyclicDist n i j = 0 ↔ i = j := by
  rw [cyclicDist_eq_ite]
  have hi := i.isLt; have hj := j.isLt
  constructor
  · intro h
    apply Fin.ext
    split_ifs at h with hle <;> omega
  · rintro rfl; simp

lemma cyclicDist_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    cyclicDist n i j = 1 ↔ i.val = (j.val + 1) % n := by
  rw [cyclicDist_eq_ite]
  have hi := i.isLt; have hj := j.isLt
  by_cases hj1 : j.val + 1 < n
  · rw [Nat.mod_eq_of_lt hj1]
    split_ifs with hle <;> constructor <;> intro h <;> omega
  · have hj2 : j.val + 1 = n := by omega
    rw [hj2, Nat.mod_self]
    split_ifs with hle <;> constructor <;> intro h <;> omega

lemma cyclicDist_invol {n : ℕ} (i s : Fin n) :
    (i.val + n - cyclicDist n i s) % n = s.val := by
  rw [cyclicDist_eq_ite]
  have hi := i.isLt; have hs := s.isLt
  by_cases h : s.val ≤ i.val
  · simp only [h, ↓reduceIte]
    have h1 : i.val + n - (i.val - s.val) = s.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  · simp only [h, ↓reduceIte]
    have h1 : i.val + n - (i.val + n - s.val) = s.val := by omega
    rw [h1, Nat.mod_eq_of_lt hs]

lemma cyclicDist_add_mod {n : ℕ} (hn : 0 < n) (k : Fin n) {d : ℕ} (hd : d < n) :
    cyclicDist n ⟨(k.val + d) % n, Nat.mod_lt _ hn⟩ k = d := by
  rw [cyclicDist_eq_ite]
  dsimp only
  have hk := k.isLt
  by_cases hkd : k.val + d < n
  · have hmod : (k.val + d) % n = k.val + d := Nat.mod_eq_of_lt hkd
    simp only [hmod]
    have hle : k.val ≤ k.val + d := by omega
    simp only [hle, ↓reduceIte]; omega
  · have hmod : (k.val + d) % n = k.val + d - n := by
      have h1 : k.val + d = (k.val + d - n) + n := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod]
    have hnot : ¬ k.val ≤ k.val + d - n := by omega
    simp only [hnot, ↓reduceIte]; omega

lemma add_cyclicDist_mod {n : ℕ} (j k : Fin n) :
    (k.val + cyclicDist n j k) % n = j.val := by
  rw [cyclicDist_eq_ite]
  have hj := j.isLt; have hk := k.isLt
  by_cases h : k.val ≤ j.val
  · simp only [h, ↓reduceIte]
    have h1 : k.val + (j.val - k.val) = j.val := by omega
    rw [h1, Nat.mod_eq_of_lt hj]
  · simp only [h, ↓reduceIte]
    have h1 : k.val + (j.val + n - k.val) = j.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

lemma cyclicDist_pred {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    cyclicDist n ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩ j =
      if i = j then n - 1 else cyclicDist n i j - 1 := by
  rw [cyclicDist_eq_ite, cyclicDist_eq_ite]
  dsimp only
  simp only [pred_mod_eq hn i]
  have hi := i.isLt; have hj := j.isLt
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    split_ifs <;> omega
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [hij, ↓reduceIte]
    split_ifs <;> omega

lemma cyclicDist_sub_eq {n : ℕ} (i j s : Fin n) :
    cyclicDist n j s =
      if cyclicDist n i j ≤ cyclicDist n i s then cyclicDist n i s - cyclicDist n i j
      else cyclicDist n i s + n - cyclicDist n i j := by
  rw [cyclicDist_eq_ite j s, cyclicDist_eq_ite i j, cyclicDist_eq_ite i s]
  have hi := i.isLt; have hj := j.isLt; have hs := s.isLt
  split_ifs <;> omega

/-- Cyclic shift bijection `s ↦ cyclicDist n i s` on `Fin n`. -/
def cyclicDistEquiv {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n ≃ Fin n where
  toFun s := ⟨cyclicDist n i s, cyclicDist_lt hn i s⟩
  invFun t := ⟨(i.val + n - t.val) % n, Nat.mod_lt _ hn⟩
  left_inv s := Fin.ext (cyclicDist_invol i s)
  right_inv t := Fin.ext (cyclicDist_invol i t)

lemma shiftMat_pow_apply {n : ℕ} (hn : 0 < n) (r : ℕ) (i j : Fin n) :
    ((shiftMat n) ^ r) i j = if i.val = (j.val + r) % n then 1 else 0 := by
  induction r generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt j.isLt]
    by_cases h : i = j
    · subst h; simp
    · have hv : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hv]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    let s : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩
    have hsum : ∑ k : Fin n, ((shiftMat n) ^ r) i k * shiftMat n k j =
        ((shiftMat n) ^ r) i s := by
      rw [Finset.sum_eq_single s]
      · simp [shiftMat, s]
      · intro k _ hks
        have hne : k.val ≠ (j.val + 1) % n := fun hk => hks (Fin.ext hk)
        simp [shiftMat, hne]
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [hsum, ih i s]
    have hmod : ((j.val + 1) % n + r) % n = (j.val + (r + 1)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 r]
    simpa [s] using congr_arg (fun x => if i.val = x then (1 : ℝ) else 0) hmod

lemma shiftMat_transpose_mul_self {n : ℕ} (hn : 0 < n) :
    (shiftMat n)ᵀ * shiftMat n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let si : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
  rw [Finset.sum_eq_single si]
  · simp only [Matrix.transpose_apply, shiftMat, si, ↓reduceIte, one_mul]
    by_cases h : i = j
    · subst h; simp
    · have hne : (i.val + 1) % n ≠ (j.val + 1) % n := by
        intro heq
        apply h; apply Fin.ext
        have h1 := mod_pred_of_succ_eq hn (i := si) (k := i) rfl
        have h2 := mod_pred_of_succ_eq hn (i := si) (k := j) heq
        exact h1.trans h2.symm
      simp [h, hne]
  · intro k _ hksi
    have hne : k.val ≠ (i.val + 1) % n := fun hk => hksi (Fin.ext hk)
    simp [Matrix.transpose_apply, shiftMat, hne]
  · intro h; exact absurd (Finset.mem_univ si) h

lemma shiftMat_mul_transpose_self {n : ℕ} (hn : 0 < n) :
    shiftMat n * (shiftMat n)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let sj : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
  have hsj : (sj.val + 1) % n = i.val := pred_succ_mod hn i
  rw [Finset.sum_eq_single sj]
  · simp only [Matrix.transpose_apply, shiftMat, hsj, ↓reduceIte, one_mul]
    by_cases h : i = j
    · subst h; simp
    · have hne : j.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
      simp [h, hne]
  · intro k _ hksj
    have hne : i.val ≠ (k.val + 1) % n := fun hik =>
      hksj (Fin.ext (mod_pred_of_succ_eq hn hik))
    simp [Matrix.transpose_apply, shiftMat, hne]
  · intro h; exact absurd (Finset.mem_univ sj) h

lemma shiftMat_mul_circ_entry {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    (shiftMat n * M) i j = M ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩ j := by
  rw [Matrix.mul_apply]
  let s : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
  have hs : (s.val + 1) % n = i.val := pred_succ_mod hn i
  rw [Finset.sum_eq_single s]
  · simp [shiftMat, hs, s]
  · intro k _ hks
    have hne : i.val ≠ (k.val + 1) % n := fun hik =>
      hks (Fin.ext (mod_pred_of_succ_eq hn hik))
    simp [shiftMat, hne]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma mul_shiftMat_pow_entry {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (i j : Fin n) :
    (M * (shiftMat n) ^ r) i j = M i ⟨(j.val + r) % n, Nat.mod_lt _ hn⟩ := by
  rw [Matrix.mul_apply]
  let s : Fin n := ⟨(j.val + r) % n, Nat.mod_lt _ hn⟩
  rw [Finset.sum_eq_single s]
  · simp [shiftMat_pow_apply hn, s]
  · intro k _ hks
    have hne : k.val ≠ (j.val + r) % n := fun hk => hks (Fin.ext hk)
    simp [shiftMat_pow_apply hn, hne]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma sum_shiftMat_row {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ∑ j : Fin n, shiftMat n i j = 1 := by
  let s : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
  have hs : (s.val + 1) % n = i.val := pred_succ_mod hn i
  rw [Finset.sum_eq_single s]
  · simp [shiftMat, hs]
  · intro j _ hjs
    have hne : i.val ≠ (j.val + 1) % n := fun hik =>
      hjs (Fin.ext (mod_pred_of_succ_eq hn hik))
    simp [shiftMat, hne]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma sum_shiftMat_col {n : ℕ} (hn : 0 < n) (j : Fin n) :
    ∑ i : Fin n, shiftMat n i j = 1 := by
  let s : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩
  rw [Finset.sum_eq_single s]
  · simp [shiftMat, s]
  · intro i _ his
    have hne : i.val ≠ (j.val + 1) % n := fun h => his (Fin.ext h)
    simp [shiftMat, hne]
  · intro h; exact absurd (Finset.mem_univ s) h

/-! ### 1. `{0, 1}` Unimodular Upper-Bidiagonal Family for ALL `n ≥ 4` -/

/-- `{0, 1}` upper-bidiagonal integer matrix `U_n` (`1` on diagonal and superdiagonal). -/
def unimodularBidiagInt (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i.val = j.val ∨ i.val + 1 = j.val then 1 else 0

/-- Real cast of `unimodularBidiagInt n`. -/
def unimodularBidiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (unimodularBidiagInt n).map Int.cast

/-- Exact alternating upper-triangular inverse `B_n` of `U_n`. -/
def unimodularBidiagInv (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val ≤ j.val then (-1 : ℝ) ^ (j.val - i.val) else 0

lemma unimodularBidiagInt_det (n : ℕ) : (unimodularBidiagInt n).det = 1 := by
  have htri : (unimodularBidiagInt n).IsUpperTriangular := by
    intro i j hij
    change j.val < i.val at hij
    have h1 : ¬ (i.val = j.val ∨ i.val + 1 = j.val) := by omega
    simp [unimodularBidiagInt, h1]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [unimodularBidiagInt]

lemma unimodularBidiag_mul_inv (n : ℕ) :
    unimodularBidiag n * unimodularBidiagInv n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi1 : i.val + 1 < n
  · let i1 : Fin n := ⟨i.val + 1, hi1⟩
    have hi_ne : i ≠ i1 := fun h => by have := congr_arg Fin.val h; dsimp [i1] at this; omega
    have hsum : ∑ k : Fin n, unimodularBidiag n i k * unimodularBidiagInv n k j =
        unimodularBidiag n i i * unimodularBidiagInv n i j +
        unimodularBidiag n i i1 * unimodularBidiagInv n i1 j := by
      rw [← Finset.sum_subset (Finset.subset_univ {i, i1})]
      · rw [Finset.sum_pair hi_ne]
      · intro k _ hk
        have h1 : k ≠ i := fun h => hk (by simp [h])
        have h2 : k ≠ i1 := fun h => hk (by simp [h])
        have hv1 : i.val ≠ k.val := fun h => h1 (Fin.ext h.symm)
        have hv2 : i.val + 1 ≠ k.val := fun h => h2 (Fin.ext h.symm)
        simp [unimodularBidiag, unimodularBidiagInt, hv1, hv2]
    rw [hsum]
    have hu1 : unimodularBidiag n i i = 1 := by simp [unimodularBidiag, unimodularBidiagInt]
    have hu2 : unimodularBidiag n i i1 = 1 := by simp [unimodularBidiag, unimodularBidiagInt, i1]
    rw [hu1, hu2, one_mul, one_mul]
    by_cases hij : i = j
    · subst hij
      have hlt : ¬ i1.val ≤ i.val := by dsimp [i1]; omega
      simp [unimodularBidiagInv, hlt]
    · simp only [hij, ↓reduceIte]
      by_cases hle : i.val ≤ j.val
      · have hle1 : i1.val ≤ j.val := by
          have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          dsimp [i1]; omega
        simp only [unimodularBidiagInv, hle, hle1, ↓reduceIte]
        have hsub : j.val - i.val = (j.val - i1.val) + 1 := by dsimp [i1]; omega
        rw [hsub, pow_succ]
        ring
      · have hle1 : ¬ i1.val ≤ j.val := by dsimp [i1]; omega
        simp [unimodularBidiagInv, hle, hle1]
  · have hsum : ∑ k : Fin n, unimodularBidiag n i k * unimodularBidiagInv n k j =
        unimodularBidiag n i i * unimodularBidiagInv n i j := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki
        have h1 : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
        have h2 : i.val + 1 ≠ k.val := by have := k.isLt; omega
        simp [unimodularBidiag, unimodularBidiagInt, h1, h2]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum]
    have hu1 : unimodularBidiag n i i = 1 := by simp [unimodularBidiag, unimodularBidiagInt]
    rw [hu1, one_mul]
    by_cases hij : i = j
    · subst hij; simp [unimodularBidiagInv]
    · have hnot : ¬ i.val ≤ j.val := by
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have := j.isLt; omega
      simp [hij, unimodularBidiagInv, hnot]

lemma inv_mul_unimodularBidiag (n : ℕ) :
    unimodularBidiagInv n * unimodularBidiag n = 1 :=
  left_inv_of_right_inv (unimodularBidiag_mul_inv n)

lemma inv_gram_unimodularBidiag_entry (n : ℕ) (i j : Fin n) :
    (gram (unimodularBidiag n))⁻¹ i j =
      ((n - max i.val j.val : ℕ) : ℝ) * (-1 : ℝ) ^ (max i.val j.val - min i.val j.val) := by
  rw [inv_gram_eq_mul_transpose_of_inv (unimodularBidiag_mul_inv n) (inv_mul_unimodularBidiag n)]
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin n,
      unimodularBidiagInv n i k * (unimodularBidiagInv n)ᵀ k j =
        if max i.val j.val ≤ k.val then (-1 : ℝ) ^ (max i.val j.val - min i.val j.val) else 0 := by
    intro k
    simp only [Matrix.transpose_apply, unimodularBidiagInv]
    by_cases hk : max i.val j.val ≤ k.val
    · have hki : i.val ≤ k.val := le_trans (le_max_left _ _) hk
      have hkj : j.val ≤ k.val := le_trans (le_max_right _ _) hk
      simp only [hk, hki, hkj, ↓reduceIte]
      rw [← pow_add]
      apply neg_one_pow_add_mod
      have hparity : (k.val - i.val) + (k.val - j.val) =
          (max i.val j.val - min i.val j.val) + 2 * (k.val - max i.val j.val) := by omega
      rw [hparity]
      omega
    · simp only [hk, ↓reduceIte]
      have hnot : ¬ (i.val ≤ k.val ∧ j.val ≤ k.val) := by omega
      by_cases hki : i.val ≤ k.val
      · have hkj : ¬ j.val ≤ k.val := fun h => hnot ⟨hki, h⟩
        simp [hki, hkj]
      · simp [hki]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun k : Fin n => max i.val j.val ≤ k.val)).card =
      n - max i.val j.val := by
    have hbij : (Finset.univ.filter (fun k : Fin n => max i.val j.val ≤ k.val)).card =
        (Finset.Ico (max i.val j.val) n).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_Ico.mpr ⟨hk, k.isLt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
        refine ⟨⟨m, h2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact h1
    rw [hbij, Nat.card_Ico]
  rw [hcard]

/-- **`{0, 1}` Unimodular Family (All `n ≥ 4`):** For every integer `n ≥ 4`, the `{0, 1}`
upper-bidiagonal matrix `U_n` is unimodular (`det = 1`), has `{0, 1}` entries, has linearly
independent columns, and violates Conjecture 1 on every column. -/
theorem unimodular_bidiag_disproof (n : ℕ) (hn : 4 ≤ n) :
    IsUnimodularInt (unimodularBidiagInt n) ∧
    (∀ i j, unimodularBidiag n i j = 0 ∨ unimodularBidiag n i j = 1) ∧
    NonnegMatrix (unimodularBidiag n) ∧
    HasIndepCols (unimodularBidiag n) ∧
    ¬ SatisfiesConj1 (unimodularBidiag n) := by
  have h01 : ∀ i j, unimodularBidiag n i j = 0 ∨ unimodularBidiag n i j = 1 := by
    intro i j
    by_cases h : i.val = j.val ∨ i.val + 1 = j.val <;>
      simp [unimodularBidiag, unimodularBidiagInt, h]
  have hnn : NonnegMatrix (unimodularBidiag n) := by
    intro i j; rcases h01 i j with h | h <;> simp [h]
  have hG : HasIndepCols (unimodularBidiag n) :=
    hasIndepCols_of_left_inv (inv_mul_unimodularBidiag n)
  have hfail : ¬ SatisfiesConj1 (unimodularBidiag n) := by
    rw [lemma2_not_conj1_iff_invGram _ hG]
    intro k
    by_cases hk : k.val + 2 < n
    · refine ⟨⟨k.val + 2, hk⟩, fun h => by have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
      rw [inv_gram_unimodularBidiag_entry]
      have hmax : max (k.val + 2) k.val = k.val + 2 := by omega
      have hmin : min (k.val + 2) k.val = k.val := by omega
      simp only [hmax, hmin]
      have hdiff : k.val + 2 - k.val = 2 := by omega
      rw [hdiff]
      have hpos : (0 : ℝ) < ((n - (k.val + 2) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    · have hk2 : 2 ≤ k.val := by omega
      refine ⟨⟨k.val - 2, by omega⟩, fun h => by have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
      rw [inv_gram_unimodularBidiag_entry]
      have hmax : max (k.val - 2) k.val = k.val := by omega
      have hmin : min (k.val - 2) k.val = k.val - 2 := by omega
      simp only [hmax, hmin]
      have hdiff : k.val - (k.val - 2) = 2 := by omega
      rw [hdiff]
      have hpos : (0 : ℝ) < ((n - k.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
  exact ⟨unimodularBidiagInt_det n, h01, hnn, hG, hfail⟩

/-! ### 2. Theorem 6: Doubly Stochastic Circulant Family for All Odd `n ≥ 5` -/

/-- Integer matrix `G_n = I_n + C_n` for odd `n`. -/
def oddIntMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (if i = j then 1 else 0) + (if i.val = (j.val + 1) % n then 1 else 0)

/-- Real matrix `G_n = I_n + C_n`. -/
def oddMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) + shiftMat n

/-- Doubly stochastic circulant matrix `W_n = (I_n + C_n) / 2` (Theorem 6). -/
noncomputable def oddCirculantMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((1 : ℝ) / 2) • oddMat n

/-- Exact inverse `G_n⁻¹` for odd `n` (Eq. (7)). -/
noncomputable def oddMatInv (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ((1 : ℝ) / 2) * (-1 : ℝ) ^ (cyclicDist n i j)

lemma oddIntMat_cast (n : ℕ) : (oddIntMat n).map Int.cast = oddMat n := by
  ext i j
  by_cases h1 : i = j <;> by_cases h2 : i.val = (j.val + 1) % n <;>
    simp [oddIntMat, oddMat, shiftMat, h1, h2]

/-- Row-0 cofactor determinant for `I_n + C_n + d * E_{n-1,n-1}` over `ℤ`. -/
lemma det_one_add_shift_add_corner (n : ℕ) (hn : 2 ≤ n) (d : ℤ) :
    let M : Matrix (Fin n) (Fin n) ℤ :=
      fun i j => (if i = j then 1 else 0) +
        (if i.val = (j.val + 1) % n then 1 else 0) +
        (if i.val + 1 = n ∧ j.val + 1 = n then d else 0)
    M.det = (1 + d) + (-1 : ℤ) ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    intro M
    have hm : 1 ≤ m := by omega
    rw [Matrix.det_succ_row_zero]
    have h0 : M 0 0 = 1 := by
      have h2 : ¬ ((0 : Fin (m + 1)).val = ((0 : Fin (m + 1)).val + 1) % (m + 1)) := by
        simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
      have h3 : ¬ ((0 : Fin (m + 1)).val + 1 = m + 1 ∧ (0 : Fin (m + 1)).val + 1 = m + 1) := by
        simp; omega
      dsimp only [M]
      rw [ite_eq_left rfl, ite_eq_right h2, ite_eq_right h3]
      norm_num
    have hne_0_last : (0 : Fin (m + 1)) ≠ Fin.last m := by
      intro h; have := congr_arg Fin.val h; simp [Fin.last] at this; omega
    have hlast : M 0 (Fin.last m) = 1 := by
      have h2 : (0 : Fin (m + 1)).val = ((Fin.last m).val + 1) % (m + 1) := by simp
      have h3 : ¬ ((0 : Fin (m + 1)).val + 1 = m + 1 ∧ (Fin.last m).val + 1 = m + 1) := by
        simp; omega
      dsimp only [M]
      rw [ite_eq_right hne_0_last, ite_eq_left h2, ite_eq_right h3]
      norm_num
    have hzero : ∀ j : Fin (m + 1), j ≠ 0 → j ≠ Fin.last m → M 0 j = 0 := by
      intro j hj0 hjlast
      have h2 : ¬ ((0 : Fin (m + 1)).val = (j.val + 1) % (m + 1)) := by
        have hne : j.val ≠ m := fun hv => hjlast (Fin.ext hv)
        have hlt : j.val + 1 < m + 1 := by have := j.isLt; omega
        simp [Nat.mod_eq_of_lt hlt]
      have h3 : ¬ ((0 : Fin (m + 1)).val + 1 = m + 1 ∧ j.val + 1 = m + 1) := by simp; omega
      dsimp only [M]
      rw [ite_eq_right hj0.symm, ite_eq_right h2, ite_eq_right h3]
      norm_num
    have hsum : ∑ j : Fin (m + 1),
        (-1 : ℤ) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det =
        (-1 : ℤ) ^ (0 : ℕ) * M 0 0 * (M.submatrix Fin.succ (0 : Fin (m + 1)).succAbove).det +
        (-1 : ℤ) ^ (m : ℕ) * M 0 (Fin.last m) *
          (M.submatrix Fin.succ (Fin.last m).succAbove).det := by
      rw [← Finset.sum_subset (Finset.subset_univ {0, Fin.last m})]
      · rw [Finset.sum_pair hne_0_last]; simp [Fin.last]
      · intro j _ hj
        have h1 : j ≠ 0 := fun h => hj (by simp [h])
        have h2 : j ≠ Fin.last m := fun h => hj (by simp [h])
        simp [hzero j h1 h2]
    rw [hsum, h0, hlast]
    -- Minor 0: lower triangular with diagonal (1, ..., 1, 1 + d)
    have hdet0 : (M.submatrix Fin.succ (0 : Fin (m + 1)).succAbove).det = 1 + d := by
      let A0 := M.submatrix Fin.succ (0 : Fin (m + 1)).succAbove
      have hA0_eq : ∀ i j : Fin m, A0 i j = M i.succ j.succ := fun i j => by
        simp [A0, Fin.succAbove_zero]
      have htri : A0.IsLowerTriangular := by
        intro i j hij
        change i.val < j.val at hij
        rw [hA0_eq]
        have h1 : i.succ ≠ j.succ := fun h => by
          have := congr_arg Fin.val h; simp at this; omega
        have h2 : ¬ (i.val + 1 = (j.val + 1 + 1) % (m + 1)) := by
          by_cases hj : j.val + 2 < m + 1
          · rw [Nat.mod_eq_of_lt hj]; omega
          · have : j.val + 2 = m + 1 := by have := j.isLt; omega
            rw [this, Nat.mod_self]; omega
        have h3 : ¬ (i.val + 1 + 1 = m + 1 ∧ j.val + 1 + 1 = m + 1) := by omega
        dsimp only [M, Fin.val_succ]
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        norm_num
      rw [Matrix.det_of_isLowerTriangular A0 htri]
      let l : Fin m := ⟨m - 1, by omega⟩
      have hl : l.val + 1 = m := by dsimp [l]; omega
      rw [Finset.prod_eq_single l]
      · rw [hA0_eq]
        have h2 : ¬ (l.val + 1 = (l.val + 1 + 1) % (m + 1)) := by
          have : l.val + 1 + 1 = m + 1 := by omega
          rw [this, Nat.mod_self]; omega
        have h3 : l.val + 1 + 1 = m + 1 ∧ l.val + 1 + 1 = m + 1 := by omega
        dsimp only [M, Fin.val_succ]
        rw [ite_eq_left rfl, ite_eq_right h2, ite_eq_left h3]
        norm_num
      · intro i _ hil
        have hne : i.val + 1 ≠ m := fun h => hil (Fin.ext (by dsimp [l]; omega))
        rw [hA0_eq]
        have h2 : ¬ (i.val + 1 = (i.val + 1 + 1) % (m + 1)) := by
          rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]; omega
        have h3 : ¬ (i.val + 1 + 1 = m + 1 ∧ i.val + 1 + 1 = m + 1) := by omega
        dsimp only [M, Fin.val_succ]
        rw [ite_eq_left rfl, ite_eq_right h2, ite_eq_right h3]
        norm_num
      · intro h; exact absurd (Finset.mem_univ l) h
    -- Minor last: upper triangular with all-ones diagonal
    have hdetlast : (M.submatrix Fin.succ (Fin.last m).succAbove).det = 1 := by
      let Al := M.submatrix Fin.succ (Fin.last m).succAbove
      have hAl_eq : ∀ i j : Fin m, Al i j = M i.succ j.castSucc := fun i j => by
        simp [Al, Fin.succAbove_last]
      have htri : Al.IsUpperTriangular := by
        intro i j hij
        change j.val < i.val at hij
        rw [hAl_eq]
        have h1 : i.succ ≠ j.castSucc := fun h => by
          have := congr_arg Fin.val h; simp at this; omega
        have h2 : ¬ (i.val + 1 = (j.val + 1) % (m + 1)) := by
          rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]; omega
        have h3 : ¬ (i.val + 1 + 1 = m + 1 ∧ j.val + 1 = m + 1) := by
          have := j.isLt; omega
        dsimp only [M, Fin.val_succ, Fin.val_castSucc]
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        norm_num
      rw [Matrix.det_of_isUpperTriangular htri]
      apply Finset.prod_eq_one
      intro i _
      rw [hAl_eq]
      have h1 : i.succ ≠ i.castSucc := fun h => by
        have := congr_arg Fin.val h; simp at this
      have h2 : i.val + 1 = (i.val + 1) % (m + 1) := (Nat.mod_eq_of_lt (by have := i.isLt; omega)).symm
      have h3 : ¬ (i.val + 1 + 1 = m + 1 ∧ i.val + 1 = m + 1) := by have := i.isLt; omega
      dsimp only [M, Fin.val_succ, Fin.val_castSucc]
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
      norm_num
    rw [hdet0, hdetlast]
    simp

lemma oddIntMat_det {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (oddIntMat n).det = 2 := by
  have h := det_one_add_shift_add_corner n (by omega) 0
  have heq : oddIntMat n = (fun i j => (if i = j then 1 else 0) +
      (if i.val = (j.val + 1) % n then 1 else 0) +
      (if i.val + 1 = n ∧ j.val + 1 = n then (0 : ℤ) else 0)) := by
    ext i j; simp [oddIntMat]
  rw [heq, h]
  obtain ⟨k, rfl⟩ := hodd
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hsub, pow_mul]
  norm_num

lemma oddMat_mul_inv {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    oddMat n * oddMatInv n = 1 := by
  have hn0 : 0 < n := by omega
  ext i j
  rw [oddMat, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, shiftMat_mul_circ_entry hn0,
    oddMatInv, oddMatInv, cyclicDist_pred hn0, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, cyclicDist_self, pow_zero, mul_one]
    obtain ⟨k, rfl⟩ := hodd
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub, pow_mul]
    norm_num
  · simp only [hij, ↓reduceIte]
    have hpos : 1 ≤ cyclicDist n i j := by
      have hne0 : cyclicDist n i j ≠ 0 := fun h => hij ((cyclicDist_eq_zero_iff i j).mp h)
      omega
    have hsucc : cyclicDist n i j = (cyclicDist n i j - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hsucc, pow_succ]
    ring

lemma inv_mul_oddMat {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    oddMatInv n * oddMat n = 1 :=
  left_inv_of_right_inv (oddMat_mul_inv hn hodd)

lemma inv_gram_oddMat_entry {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) (i j : Fin n) :
    (gram (oddMat n))⁻¹ i j =
      ((1 : ℝ) / 4) * (-1 : ℝ) ^ (cyclicDist n i j) * ((n : ℝ) - 2 * (cyclicDist n i j : ℝ)) := by
  have hn0 : 0 < n := by omega
  rw [inv_gram_eq_mul_transpose_of_inv (oddMat_mul_inv hn hodd) (inv_mul_oddMat hn hodd)]
  rw [Matrix.mul_apply]
  let d : ℕ := cyclicDist n i j
  have hd_lt : d < n := cyclicDist_lt hn0 i j
  have hreindex : ∑ s : Fin n, oddMatInv n i s * (oddMatInv n)ᵀ s j =
      ∑ t : Fin n, ((1 : ℝ) / 4) *
        (if d ≤ t.val then (-1 : ℝ) ^ d else -((-1 : ℝ) ^ d)) := by
    refine Fintype.sum_equiv (cyclicDistEquiv hn0 i) _ _ (fun s => ?_)
    simp only [Matrix.transpose_apply, oddMatInv, cyclicDistEquiv, Equiv.coe_fn_mk]
    set t : ℕ := cyclicDist n i s
    have ht_lt : t < n := cyclicDist_lt hn0 i s
    have hjs : cyclicDist n j s = if d ≤ t then t - d else t + n - d := cyclicDist_sub_eq i j s
    change ((1 : ℝ) / 2) * (-1 : ℝ) ^ t * (((1 : ℝ) / 2) * (-1 : ℝ) ^ (cyclicDist n j s)) =
      ((1 : ℝ) / 4) * (if d ≤ t then (-1 : ℝ) ^ d else -((-1 : ℝ) ^ d))
    rw [hjs]
    have hmul : ((1 : ℝ) / 2) * (-1 : ℝ) ^ t * (((1 : ℝ) / 2) * (-1 : ℝ) ^ (if d ≤ t then t - d else t + n - d)) =
        ((1 : ℝ) / 4) * ((-1 : ℝ) ^ t * (-1 : ℝ) ^ (if d ≤ t then t - d else t + n - d)) := by ring
    rw [hmul]
    congr 1
    by_cases hdt : d ≤ t
    · simp only [hdt, ↓reduceIte]
      rw [← pow_add]
      apply neg_one_pow_add_mod
      omega
    · simp only [hdt, ↓reduceIte]
      rw [← pow_add]
      obtain ⟨k, hk⟩ := hodd
      have hpar : (t + (t + n - d)) % 2 = (d + 1) % 2 := by omega
      rw [neg_one_pow_add_mod hpar, pow_succ]
      ring
  rw [hreindex, ← Finset.mul_sum, Finset.sum_ite]
  have h1 : (Finset.univ.filter (fun t : Fin n => d ≤ t.val)).card = n - d := by
    have hbij : (Finset.univ.filter (fun t : Fin n => d ≤ t.val)).card =
        (Finset.Ico d n).card := by
      refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact Finset.mem_Ico.mpr ⟨ht, t.isLt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm; obtain ⟨a, b⟩ := Finset.mem_Ico.mp hm
        exact ⟨⟨m, b⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact a, rfl⟩
    rw [hbij, Nat.card_Ico]
  have h2 : (Finset.univ.filter (fun t : Fin n => ¬ d ≤ t.val)).card = d := by
    have hbij : (Finset.univ.filter (fun t : Fin n => ¬ d ≤ t.val)).card =
        (Finset.range d).card := by
      refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ht
        exact Finset.mem_range.mpr ht
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm; have := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact this, rfl⟩
    rw [hbij, Finset.card_range]
  simp only [Finset.sum_const, h1, h2, nsmul_eq_mul]
  have hsub : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub (le_of_lt hd_lt)
  rw [hsub]
  ring

/-- **Theorem 6 (Closed-form doubly stochastic circulant family for all odd `n ≥ 5`).**
For every odd `n ≥ 5`, `W_n = (I_n + C_n) / 2` is doubly stochastic, circulant, full rank,
has `det(I_n + C_n) = 2`, exact inverse and Gram inverse, exact projection coordinates
`(-1)^{d+1} (n - 2d) / n`, squared residual `1/n`, strictly negative coordinate `-(n - 4)/n`
at `d = 2`, exactly `2 ⌊(n - 1) / 4⌋ ≥ 2` strictly negative coordinates per column, and violates
Conjecture 1 on every column. -/
theorem theorem6_odd_circulant (n : ℕ) (hn : 5 ≤ n) (hodd : Odd n) :
    DoublyStochastic (oddCirculantMat n) ∧
    IsCirculant (by omega : 0 < n) (oddCirculantMat n) ∧
    (oddIntMat n).det = 2 ∧
    HasIndepCols (oddCirculantMat n) ∧
    (∀ k : Fin n, ∀ d : ℕ, 1 ≤ d → d ≤ n - 1 →
      let j : Fin n := ⟨(k.val + d) % n, Nat.mod_lt _ (by omega)⟩
      j ≠ k ∧
      -((gram (oddCirculantMat n))⁻¹ j k) / (gram (oddCirculantMat n))⁻¹ k k =
        (-1 : ℝ) ^ (d + 1) * (((n : ℝ) - 2 * (d : ℝ)) / (n : ℝ))) ∧
    (∀ k : Fin n, 1 / (gram (oddCirculantMat n))⁻¹ k k = 1 / (n : ℝ)) ∧
    (∀ k : Fin n,
      (Finset.univ.filter (fun j : Fin n =>
        j ≠ k ∧ -((gram (oddCirculantMat n))⁻¹ j k) / (gram (oddCirculantMat n))⁻¹ k k < 0)).card =
        2 * ((n - 1) / 4)) ∧
    ¬ SatisfiesConj1 (oddCirculantMat n) := by
  have hn0 : 0 < n := by omega
  have hnn : NonnegMatrix (oddCirculantMat n) := by
    intro i j
    simp only [oddCirculantMat, oddMat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.one_apply, shiftMat]
    split_ifs <;> norm_num
  have hds : DoublyStochastic (oddCirculantMat n) := by
    refine ⟨hnn, ?_, ?_⟩
    · intro i
      simp only [oddCirculantMat, oddMat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [h1, sum_shiftMat_row hn0 i]; norm_num
    · intro j
      simp only [oddCirculantMat, oddMat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib]
      have h1 : ∑ i : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [h1, sum_shiftMat_col hn0 j]; norm_num
  have hcirc : IsCirculant hn0 (oddCirculantMat n) := by
    intro i j
    simp only [oddCirculantMat, oddMat, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      shiftMat]
    have h1 : (i = j) ↔ (⟨cyclicDist n i j, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨0, hn0⟩ := by
      rw [← cyclicDist_eq_zero_iff i j]
      exact ⟨fun h => Fin.ext h, fun h => congr_arg Fin.val h⟩
    have h2 : (i.val = (j.val + 1) % n) ↔ (cyclicDist n i j = (0 + 1) % n) := by
      have h1mod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1mod]
      exact (cyclicDist_eq_one_iff (by omega) i j).symm
    simp only [h1, h2]
  have hgram_eq : gram (oddCirculantMat n) = ((1 : ℝ) / 4) • gram (oddMat n) := by
    simp only [gram, oddCirculantMat, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    norm_num
  have hGodd : HasIndepCols (oddMat n) := hasIndepCols_of_left_inv (inv_mul_oddMat (by omega) hodd)
  obtain ⟨hW, hPinv, _, _⟩ :=
    gram_smul_invariance (oddCirculantMat n) (oddMat n) (by norm_num) hgram_eq hGodd
  have hP_entry : ∀ i j : Fin n,
      (gram (oddCirculantMat n))⁻¹ i j =
        (-1 : ℝ) ^ (cyclicDist n i j) * ((n : ℝ) - 2 * (cyclicDist n i j : ℝ)) := by
    intro i j
    rw [hPinv, Matrix.smul_apply, smul_eq_mul, inv_gram_oddMat_entry (by omega) hodd]
    ring
  have hcoord : ∀ k : Fin n, ∀ d : ℕ, 1 ≤ d → d ≤ n - 1 →
      let j : Fin n := ⟨(k.val + d) % n, Nat.mod_lt _ hn0⟩
      j ≠ k ∧
      -((gram (oddCirculantMat n))⁻¹ j k) / (gram (oddCirculantMat n))⁻¹ k k =
        (-1 : ℝ) ^ (d + 1) * (((n : ℝ) - 2 * (d : ℝ)) / (n : ℝ)) := by
    intro k d hd1 hd2 j
    have hdist : cyclicDist n j k = d := cyclicDist_add_mod hn0 k (by omega)
    have hne : j ≠ k := by
      intro heq
      have h0 : cyclicDist n j k = 0 := (cyclicDist_eq_zero_iff j k).mpr heq
      omega
    refine ⟨hne, ?_⟩
    rw [hP_entry j k, hP_entry k k, hdist, cyclicDist_self]
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero, pow_succ]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have hres : ∀ k : Fin n, 1 / (gram (oddCirculantMat n))⁻¹ k k = 1 / (n : ℝ) := by
    intro k
    rw [hP_entry k k, cyclicDist_self]
    simp
  have hcount : ∀ k : Fin n,
      (Finset.univ.filter (fun j : Fin n =>
        j ≠ k ∧ -((gram (oddCirculantMat n))⁻¹ j k) / (gram (oddCirculantMat n))⁻¹ k k < 0)).card =
        2 * ((n - 1) / 4) := by
    intro k
    let S := (Finset.Icc 1 (n - 1)).filter (fun d =>
      (d % 2 = 0 ∧ 2 * d < n) ∨ (d % 2 = 1 ∧ n < 2 * d))
    have hbij : (Finset.univ.filter (fun j : Fin n =>
        j ≠ k ∧ -((gram (oddCirculantMat n))⁻¹ j k) / (gram (oddCirculantMat n))⁻¹ k k < 0)).card =
        S.card := by
      refine Finset.card_bij (fun j _ => cyclicDist n j k) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        set d := cyclicDist n j k
        have hd_lt : d < n := cyclicDist_lt hn0 j k
        have hd_pos : 1 ≤ d := by
          have hne0 : d ≠ 0 := fun h0 => hj.1 ((cyclicDist_eq_zero_iff j k).mp h0)
          omega
        have hj_eq : j = ⟨(k.val + d) % n, Nat.mod_lt _ hn0⟩ :=
          Fin.ext (add_cyclicDist_mod j k).symm
        have hc := (hcoord k d hd_pos (by omega)).2
        rw [← hj_eq] at hc
        have hneg : (-1 : ℝ) ^ (d + 1) * (((n : ℝ) - 2 * (d : ℝ)) / (n : ℝ)) < 0 := by
          rw [← hc]; exact hj.2
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hd_pos, by omega⟩, ?_⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
        rcases Nat.mod_two_eq_zero_or_one d with hev | hod
        · left
          refine ⟨hev, ?_⟩
          have hpow : (-1 : ℝ) ^ (d + 1) = -1 := by
            rw [← Nat.div_add_mod d 2, hev]; simp [pow_succ, pow_mul]
          rw [hpow] at hneg
          have hpos : 0 < ((n : ℝ) - 2 * (d : ℝ)) / (n : ℝ) := by linarith
          have hnum : 0 < (n : ℝ) - 2 * (d : ℝ) := (div_pos_iff_of_pos_right hn_pos).mp hpos
          have : (2 * d : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast this
        · right
          refine ⟨hod, ?_⟩
          have hpow : (-1 : ℝ) ^ (d + 1) = 1 := by
            rw [← Nat.div_add_mod d 2, hod]; simp [pow_add, pow_mul]
          rw [hpow, one_mul] at hneg
          have hnum : (n : ℝ) - 2 * (d : ℝ) < 0 := by
            have := mul_neg_of_neg_of_pos hneg hn_pos
            rwa [div_mul_cancel₀ _ (ne_of_gt hn_pos)] at this
          have : (n : ℝ) < (2 * d : ℝ) := by linarith
          exact_mod_cast this
      · intro j₁ _ j₂ _ heq
        apply Fin.ext
        rw [← add_cyclicDist_mod j₁ k, ← add_cyclicDist_mod j₂ k, heq]
      · intro d hd
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
        let j : Fin n := ⟨(k.val + d) % n, Nat.mod_lt _ hn0⟩
        have hdist : cyclicDist n j k = d := cyclicDist_add_mod hn0 k (by omega)
        obtain ⟨hne, hc⟩ := hcoord k d hd.1.1 hd.1.2
        refine ⟨j, ?_, hdist⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hne, ?_⟩
        rw [hc]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
        rcases hd.2 with ⟨hev, hlt⟩ | ⟨hod, hgt⟩
        · have hpow : (-1 : ℝ) ^ (d + 1) = -1 := by
            rw [← Nat.div_add_mod d 2, hev]; simp [pow_succ, pow_mul]
          rw [hpow]
          have hnum : (0 : ℝ) < (n : ℝ) - 2 * (d : ℝ) := by
            have : (2 * d : ℝ) < (n : ℝ) := by exact_mod_cast hlt
            linarith
          have hdiv : 0 < ((n : ℝ) - 2 * (d : ℝ)) / (n : ℝ) := div_pos hnum hn_pos
          linarith
        · have hpow : (-1 : ℝ) ^ (d + 1) = 1 := by
            rw [← Nat.div_add_mod d 2, hod]; simp [pow_add, pow_mul]
          rw [hpow, one_mul]
          have hnum : (n : ℝ) - 2 * (d : ℝ) < 0 := by
            have : (n : ℝ) < (2 * d : ℝ) := by exact_mod_cast hgt
            linarith
          exact div_neg_of_neg_of_pos hnum hn_pos
    rw [hbij]
    let S1 := (Finset.Icc 1 (n - 1)).filter (fun d => d % 2 = 0 ∧ 2 * d < n)
    let S2 := (Finset.Icc 1 (n - 1)).filter (fun d => d % 2 = 1 ∧ n < 2 * d)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [S1, S2, Finset.mem_filter] at hd1 hd2
      omega
    have hunion : S = S1 ∪ S2 := by
      ext d; simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
    have hcard1 : S1.card = (n - 1) / 4 := by
      have hbi : S1.card = (Finset.range ((n - 1) / 4)).card := by
        refine Finset.card_bij (fun d _ => d / 2 - 1) ?_ ?_ ?_
        · intro d hd
          simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hd
          exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb heq
          simp only [S1, Finset.mem_filter, Finset.mem_Icc] at ha hb
          omega
        · intro m hm
          have hmlt := Finset.mem_range.mp hm
          refine ⟨2 * (m + 1), ?_, by omega⟩
          simp only [S1, Finset.mem_filter, Finset.mem_Icc]
          omega
      rw [hbi, Finset.card_range]
    have hcard2 : S2.card = S1.card := by
      refine Finset.card_bij (fun d _ => n - d) ?_ ?_ ?_
      · intro d hd
        simp only [S1, S2, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
        obtain ⟨m, rfl⟩ := hodd
        omega
      · intro a ha b hb heq
        simp only [S2, Finset.mem_filter, Finset.mem_Icc] at ha hb
        omega
      · intro d hd
        simp only [S1, S2, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
        obtain ⟨m, rfl⟩ := hodd
        exact ⟨2 * m + 1 - d, ⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard2, hcard1, two_mul]
  have hfail : ¬ SatisfiesConj1 (oddCirculantMat n) := by
    rw [lemma2_not_conj1_iff_invGram _ hW]
    intro k
    obtain ⟨hne, hc⟩ := hcoord k 2 (by omega) (by omega)
    let j : Fin n := ⟨(k.val + 2) % n, Nat.mod_lt _ hn0⟩
    refine ⟨j, hne, ?_⟩
    have hPkk : 0 < (gram (oddCirculantMat n))⁻¹ k k := (inv_gram_posDef hW).diag_pos
    have hneg : -((gram (oddCirculantMat n))⁻¹ j k) / (gram (oddCirculantMat n))⁻¹ k k < 0 := by
      rw [hc]
      have hn4 : (0 : ℝ) < (n : ℝ) - 4 := by
        have : (4 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 4 < n)
        linarith
      have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
      have : (-1 : ℝ) ^ (2 + 1) * (((n : ℝ) - 2 * (2 : ℕ)) / (n : ℝ)) = -(((n : ℝ) - 4) / (n : ℝ)) := by
        norm_num
      rw [this]
      linarith [div_pos hn4 hnp]
    have hmul := mul_neg_of_neg_of_pos hneg hPkk
    rw [div_mul_cancel₀ _ (ne_of_gt hPkk)] at hmul
    linarith
  exact ⟨hds, hcirc, oddIntMat_det (by omega) hodd, hW, hcoord, hres, hcount, hfail⟩

/-! ### 3. Theorem 7: Unimodular `det = 1` Family for All Even `n ≥ 4` -/

/-- Even-dimension unimodular integer matrix `G_n = I_n + C_n + E_{n-1,n-1}` (Theorem 7). -/
def evenUnimodularInt (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    (if i = j then 1 else 0) +
    (if i.val = (j.val + 1) % n then 1 else 0) +
    (if i.val + 1 = n ∧ j.val + 1 = n then 1 else 0)

/-- Real cast of `evenUnimodularInt n`. -/
def evenUnimodularMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (evenUnimodularInt n).map Int.cast

lemma evenUnimodularMat_apply (n : ℕ) (i j : Fin n) :
    evenUnimodularMat n i j =
      (if i = j then (1 : ℝ) else 0) +
      (if i.val = (j.val + 1) % n then 1 else 0) +
      (if i.val + 1 = n ∧ j.val + 1 = n then 1 else 0) := by
  simp only [evenUnimodularMat, evenUnimodularInt, Matrix.map_apply, Int.cast_add]
  split_ifs <;> norm_num

/-- Coefficient `c_{i, j}` in the exact inverse `(G_n⁻¹)_{i, j} = (-1)^{i+j} c_{i, j}` (Eq. (10)). -/
def evenInvCoeff (n : ℕ) (i j : Fin n) : ℝ :=
  if j.val ≤ i.val ∧ i.val + 2 ≤ n then 2 else 1

/-- Exact integer inverse `H_n = G_n⁻¹` for even `n ≥ 4` (Eq. (10)). -/
def evenUnimodularInv (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (-1 : ℝ) ^ (i.val + j.val) * evenInvCoeff n i j

lemma evenUnimodularInt_det {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (evenUnimodularInt n).det = 1 := by
  have h := det_one_add_shift_add_corner n (by omega) 1
  change (evenUnimodularInt n).det = (1 + 1) + (-1 : ℤ) ^ (n - 1) at h
  rw [h]
  obtain ⟨k, rfl⟩ := heven
  have hsub : k + k - 1 = 2 * (k - 1) + 1 := by omega
  rw [hsub, pow_succ, pow_mul]
  norm_num

lemma evenUnimodular_mul_inv {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    evenUnimodularMat n * evenUnimodularInv n = 1 := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 2 ≤ m := by omega
  have hpow_last : (-1 : ℝ) ^ (m + m - 1) = -1 := by
    have : m + m - 1 = 2 * (m - 1) + 1 := by omega
    rw [this, pow_succ, pow_mul]; norm_num
  have hpow_penult : (-1 : ℝ) ^ (m + m - 2) = 1 := by
    have : m + m - 2 = 2 * (m - 1) := by omega
    rw [this, pow_mul]; norm_num
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi0 : i.val = 0
  · let last : Fin (m + m) := ⟨m + m - 1, by omega⟩
    have hi_ne : i ≠ last := fun h => by have := congr_arg Fin.val h; dsimp [last] at this; omega
    have hsum : ∑ k : Fin (m + m), evenUnimodularMat (m + m) i k * evenUnimodularInv (m + m) k j =
        evenUnimodularMat (m + m) i i * evenUnimodularInv (m + m) i j +
        evenUnimodularMat (m + m) i last * evenUnimodularInv (m + m) last j := by
      rw [← Finset.sum_subset (Finset.subset_univ {i, last})]
      · rw [Finset.sum_pair hi_ne]
      · intro k _ hk
        have h1 : k ≠ i := fun h => hk (by simp [h])
        have h2 : k ≠ last := fun h => hk (by simp [h])
        have hne2 : ¬ (i.val = (k.val + 1) % (m + m)) := by
          have hklt : k.val + 1 < m + m := by
            have := k.isLt; have hv : k.val ≠ m + m - 1 := fun h => h2 (Fin.ext h); omega
          rw [Nat.mod_eq_of_lt hklt]; omega
        have hne3 : ¬ (i.val + 1 = m + m ∧ k.val + 1 = m + m) := by omega
        rw [evenUnimodularMat_apply, ite_eq_right h1.symm, ite_eq_right hne2, ite_eq_right hne3]; ring
    rw [hsum]
    have he1 : evenUnimodularMat (m + m) i i = 1 := by
      have hne2 : ¬ (i.val = (i.val + 1) % (m + m)) := by rw [hi0, Nat.mod_eq_of_lt (by omega)]; omega
      have hne3 : ¬ (i.val + 1 = m + m ∧ i.val + 1 = m + m) := by omega
      rw [evenUnimodularMat_apply, ite_eq_left rfl, ite_eq_right hne2, ite_eq_right hne3]; ring
    have he2 : evenUnimodularMat (m + m) i last = 1 := by
      have hmod : i.val = (last.val + 1) % (m + m) := by
        dsimp [last]; have : m + m - 1 + 1 = m + m := by omega
        rw [this, Nat.mod_self, hi0]
      have hne3 : ¬ (i.val + 1 = m + m ∧ last.val + 1 = m + m) := by omega
      rw [evenUnimodularMat_apply, ite_eq_right hi_ne, ite_eq_left hmod, ite_eq_right hne3]; ring
    rw [he1, he2, one_mul, one_mul]
    have hclast : evenInvCoeff (m + m) last j = 1 := by
      unfold evenInvCoeff
      rw [ite_eq_right (by dsimp [last]; omega)]
    have hpow_l : (-1 : ℝ) ^ (last.val + j.val) = -((-1 : ℝ) ^ j.val) := by
      dsimp [last]; rw [pow_add, hpow_last]; ring
    dsimp only [evenUnimodularInv]
    rw [hi0, zero_add, hclast, hpow_l]
    by_cases hj0 : j.val = 0
    · have hij : i = j := Fin.ext (hi0.trans hj0.symm)
      have hci : evenInvCoeff (m + m) i j = 2 := by
        unfold evenInvCoeff; rw [ite_eq_left (by omega)]
      rw [ite_eq_left hij, hci, hj0]; norm_num
    · have hij : i ≠ j := fun h => hj0 (by rw [← hi0]; exact (congr_arg Fin.val h).symm)
      have hci : evenInvCoeff (m + m) i j = 1 := by
        unfold evenInvCoeff; rw [ite_eq_right (by omega)]
      rw [ite_eq_right hij, hci]; ring
  · by_cases hilast : i.val + 1 = m + m
    · let prev : Fin (m + m) := ⟨m + m - 2, by omega⟩
      have hi_ne : i ≠ prev := fun h => by have := congr_arg Fin.val h; dsimp [prev] at this; omega
      have hsum : ∑ k : Fin (m + m), evenUnimodularMat (m + m) i k * evenUnimodularInv (m + m) k j =
          evenUnimodularMat (m + m) i i * evenUnimodularInv (m + m) i j +
          evenUnimodularMat (m + m) i prev * evenUnimodularInv (m + m) prev j := by
        rw [← Finset.sum_subset (Finset.subset_univ {i, prev})]
        · rw [Finset.sum_pair hi_ne]
        · intro k _ hk
          have h1 : k ≠ i := fun h => hk (by simp [h])
          have h2 : k ≠ prev := fun h => hk (by simp [h])
          have hne2 : ¬ (i.val = (k.val + 1) % (m + m)) := by
            have hk1 : k.val ≠ m + m - 1 := fun h => h1 (Fin.ext (by omega))
            have hk2 : k.val ≠ m + m - 2 := fun h => h2 (Fin.ext h)
            have hklt : k.val + 1 < m + m := by have := k.isLt; omega
            rw [Nat.mod_eq_of_lt hklt]; omega
          have hne3 : ¬ (i.val + 1 = m + m ∧ k.val + 1 = m + m) := fun h =>
            h1 (Fin.ext (by omega))
          rw [evenUnimodularMat_apply, ite_eq_right h1.symm, ite_eq_right hne2, ite_eq_right hne3]; ring
      rw [hsum]
      have he1 : evenUnimodularMat (m + m) i i = 2 := by
        have hne2 : ¬ (i.val = (i.val + 1) % (m + m)) := by rw [hilast, Nat.mod_self]; omega
        rw [evenUnimodularMat_apply, ite_eq_left rfl, ite_eq_right hne2, ite_eq_left ⟨hilast, hilast⟩]; norm_num
      have he2 : evenUnimodularMat (m + m) i prev = 1 := by
        have hmod : i.val = (prev.val + 1) % (m + m) := by
          dsimp [prev]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hne3 : ¬ (i.val + 1 = m + m ∧ prev.val + 1 = m + m) := by dsimp [prev]; omega
        rw [evenUnimodularMat_apply, ite_eq_right hi_ne, ite_eq_left hmod, ite_eq_right hne3]; ring
      rw [he1, he2, one_mul]
      have hci : evenInvCoeff (m + m) i j = 1 := by
        unfold evenInvCoeff; rw [ite_eq_right (by omega)]
      have hpow_i : (-1 : ℝ) ^ (i.val + j.val) = -((-1 : ℝ) ^ j.val) := by
        have hival : i.val = m + m - 1 := by omega
        rw [hival, pow_add, hpow_last]; ring
      have hpow_p : (-1 : ℝ) ^ (prev.val + j.val) = (-1 : ℝ) ^ j.val := by
        dsimp [prev]; rw [pow_add, hpow_penult, one_mul]
      dsimp only [evenUnimodularInv]
      rw [hci, hpow_i, hpow_p]
      by_cases hjlast : j.val + 1 = m + m
      · have hij : i = j := Fin.ext (by omega)
        have hcp : evenInvCoeff (m + m) prev j = 1 := by
          unfold evenInvCoeff; rw [ite_eq_right (by dsimp [prev]; omega)]
        have hpow_j : (-1 : ℝ) ^ j.val = -1 := by
          have hjval : j.val = m + m - 1 := by omega
          rw [hjval, hpow_last]
        rw [ite_eq_left hij, hcp, hpow_j]; norm_num
      · have hij : i ≠ j := fun h => hjlast (by rw [← congr_arg Fin.val h]; exact hilast)
        have hcp : evenInvCoeff (m + m) prev j = 2 := by
          unfold evenInvCoeff; rw [ite_eq_left (by dsimp [prev]; have := j.isLt; omega)]
        rw [ite_eq_right hij, hcp]; ring
    · -- Middle row 1 ≤ i ≤ n - 2
      let prev : Fin (m + m) := ⟨i.val - 1, by omega⟩
      have hi_ne : i ≠ prev := fun h => by have := congr_arg Fin.val h; dsimp [prev] at this; omega
      have hsum : ∑ k : Fin (m + m), evenUnimodularMat (m + m) i k * evenUnimodularInv (m + m) k j =
          evenUnimodularMat (m + m) i i * evenUnimodularInv (m + m) i j +
          evenUnimodularMat (m + m) i prev * evenUnimodularInv (m + m) prev j := by
        rw [← Finset.sum_subset (Finset.subset_univ {i, prev})]
        · rw [Finset.sum_pair hi_ne]
        · intro k _ hk
          have h1 : k ≠ i := fun h => hk (by simp [h])
          have h2 : k ≠ prev := fun h => hk (by simp [h])
          have hne2 : ¬ (i.val = (k.val + 1) % (m + m)) := by
            by_cases hklt : k.val + 1 < m + m
            · rw [Nat.mod_eq_of_lt hklt]
              intro heq; apply h2; exact Fin.ext (by dsimp [prev]; omega)
            · have : k.val + 1 = m + m := by have := k.isLt; omega
              rw [this, Nat.mod_self]; omega
          have hne3 : ¬ (i.val + 1 = m + m ∧ k.val + 1 = m + m) := fun h => hilast h.1
          rw [evenUnimodularMat_apply, ite_eq_right h1.symm, ite_eq_right hne2, ite_eq_right hne3]; ring
      rw [hsum]
      have he1 : evenUnimodularMat (m + m) i i = 1 := by
        have hne2 : ¬ (i.val = (i.val + 1) % (m + m)) := by
          rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]; omega
        have hne3 : ¬ (i.val + 1 = m + m ∧ i.val + 1 = m + m) := fun h => hilast h.1
        rw [evenUnimodularMat_apply, ite_eq_left rfl, ite_eq_right hne2, ite_eq_right hne3]; ring
      have he2 : evenUnimodularMat (m + m) i prev = 1 := by
        have hmod : i.val = (prev.val + 1) % (m + m) := by
          dsimp [prev]; rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]; omega
        have hne3 : ¬ (i.val + 1 = m + m ∧ prev.val + 1 = m + m) := fun h => hilast h.1
        rw [evenUnimodularMat_apply, ite_eq_right hi_ne, ite_eq_left hmod, ite_eq_right hne3]; ring
      rw [he1, he2, one_mul, one_mul]
      dsimp only [evenUnimodularInv]
      have hpow_prev : (-1 : ℝ) ^ (prev.val + j.val) = -((-1 : ℝ) ^ (i.val + j.val)) := by
        have hsucc : i.val + j.val = (prev.val + j.val) + 1 := by dsimp [prev]; omega
        rw [hsucc, pow_succ]; ring
      rw [hpow_prev]
      by_cases hij : i = j
      · subst hij
        have hc1 : evenInvCoeff (m + m) i i = 2 := by
          unfold evenInvCoeff; rw [ite_eq_left (by have := i.isLt; omega)]
        have hc2 : evenInvCoeff (m + m) prev i = 1 := by
          unfold evenInvCoeff; rw [ite_eq_right (by dsimp [prev]; omega)]
        rw [ite_eq_left rfl, hc1, hc2]
        have h2i : (-1 : ℝ) ^ (i.val + i.val) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        rw [h2i]; norm_num
      · rw [ite_eq_right hij]
        have hc_eq : evenInvCoeff (m + m) i j = evenInvCoeff (m + m) prev j := by
          have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hle_iff : (j.val ≤ i.val ∧ i.val + 2 ≤ m + m) ↔
              (j.val ≤ prev.val ∧ prev.val + 2 ≤ m + m) := by
            dsimp [prev]; have := i.isLt; omega
          simp only [evenInvCoeff, hle_iff]
        rw [hc_eq]; ring

lemma inv_mul_evenUnimodular {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    evenUnimodularInv n * evenUnimodularMat n = 1 :=
  left_inv_of_right_inv (evenUnimodular_mul_inv hn heven)

/-- Exact closed-form Gram inverse `P_n` magnitude in Eq. (11). -/
def evenGramInvMag (n : ℕ) (i k : Fin n) : ℝ :=
  if max i.val k.val + 2 ≤ n then
    (n : ℝ) + 3 + 2 * ((min i.val k.val : ℕ) : ℝ) + ((max i.val k.val : ℕ) : ℝ)
  else if min i.val k.val + 2 ≤ n then
    (n : ℝ) + 1 + ((min i.val k.val : ℕ) : ℝ)
  else
    (n : ℝ)

lemma inv_gram_evenUnimodular_entry {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (i k : Fin n) :
    (gram (evenUnimodularMat n))⁻¹ i k =
      (-1 : ℝ) ^ (i.val + k.val) * evenGramInvMag n i k := by
  rw [inv_gram_eq_mul_transpose_of_inv (evenUnimodular_mul_inv hn heven)
    (inv_mul_evenUnimodular hn heven)]
  rw [Matrix.mul_apply]
  have hfactor : ∀ j : Fin n,
      evenUnimodularInv n i j * (evenUnimodularInv n)ᵀ j k =
        (-1 : ℝ) ^ (i.val + k.val) * (evenInvCoeff n i j * evenInvCoeff n k j) := by
    intro j
    simp only [Matrix.transpose_apply, evenUnimodularInv]
    have hpow : (-1 : ℝ) ^ (i.val + j.val) * (-1 : ℝ) ^ (k.val + j.val) =
        (-1 : ℝ) ^ (i.val + k.val) := by
      rw [← pow_add]
      apply neg_one_pow_add_mod
      omega
    calc
      (-1 : ℝ) ^ (i.val + j.val) * evenInvCoeff n i j *
          ((-1 : ℝ) ^ (k.val + j.val) * evenInvCoeff n k j)
          = ((-1 : ℝ) ^ (i.val + j.val) * (-1 : ℝ) ^ (k.val + j.val)) *
            (evenInvCoeff n i j * evenInvCoeff n k j) := by ring
      _ = (-1 : ℝ) ^ (i.val + k.val) * (evenInvCoeff n i j * evenInvCoeff n k j) := by rw [hpow]
  simp_rw [hfactor]
  rw [← Finset.mul_sum]
  congr 1
  set a := min i.val k.val
  set b := max i.val k.val
  have hab : a ≤ b := min_le_max
  have hb_lt : b < n := max_lt i.isLt k.isLt
  have hcard_le : ∀ m : ℕ, m < n →
      (Finset.univ.filter (fun j : Fin n => j.val ≤ m)).card = m + 1 := by
    intro m hm
    have hbi : (Finset.univ.filter (fun j : Fin n => j.val ≤ m)).card = (Finset.range (m + 1)).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro x _ y _ h; exact Fin.ext h
      · intro r hr; have := Finset.mem_range.mp hr
        exact ⟨⟨r, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
    rw [hbi, Finset.card_range]
  have hci : ∀ j : Fin n, evenInvCoeff n i j = 1 + if j.val ≤ i.val ∧ i.val + 2 ≤ n then (1 : ℝ) else 0 := by
    intro j
    unfold evenInvCoeff
    by_cases h : j.val ≤ i.val ∧ i.val + 2 ≤ n
    · rw [ite_eq_left h, ite_eq_left h]; norm_num
    · rw [ite_eq_right h, ite_eq_right h]; norm_num
  have hck : ∀ j : Fin n, evenInvCoeff n k j = 1 + if j.val ≤ k.val ∧ k.val + 2 ≤ n then (1 : ℝ) else 0 := by
    intro j
    unfold evenInvCoeff
    by_cases h : j.val ≤ k.val ∧ k.val + 2 ≤ n
    · rw [ite_eq_left h, ite_eq_left h]; norm_num
    · rw [ite_eq_right h, ite_eq_right h]; norm_num
  by_cases hble : b + 2 ≤ n
  · have hi_le : i.val + 2 ≤ n := by omega
    have hk_le : k.val + 2 ≤ n := by omega
    have hsum_eq : ∀ j : Fin n, evenInvCoeff n i j * evenInvCoeff n k j =
        1 + (if j.val ≤ i.val then (1 : ℝ) else 0) +
        (if j.val ≤ k.val then (1 : ℝ) else 0) +
        (if j.val ≤ a then (1 : ℝ) else 0) := by
      intro j
      rw [hci j, hck j]
      simp only [hi_le, hk_le, and_true]
      by_cases h1 : j.val ≤ i.val <;> by_cases h2 : j.val ≤ k.val
      · have h3 : j.val ≤ a := le_min h1 h2
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]; norm_num
      · have h3 : ¬ j.val ≤ a := fun h => h2 (le_trans h (min_le_right _ _))
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]; norm_num
      · have h3 : ¬ j.val ≤ a := fun h => h1 (le_trans h (min_le_left _ _))
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]; norm_num
      · have h3 : ¬ j.val ≤ a := fun h => h1 (le_trans h (min_le_left _ _))
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; norm_num
    simp_rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      hcard_le i.val i.isLt, hcard_le k.val k.isLt, hcard_le a (by omega)]
    rw [evenGramInvMag, ite_eq_left hble]
    have hab_sum : (i.val : ℝ) + (k.val : ℝ) = (a : ℝ) + (b : ℝ) := by
      rcases le_total i.val k.val with h | h
      · have ha' : a = i.val := min_eq_left h
        have hb' : b = k.val := max_eq_right h
        rw [ha', hb']
      · have ha' : a = k.val := min_eq_right h
        have hb' : b = i.val := max_eq_left h
        rw [ha', hb']; ring
    have ha_eq : ((min i.val k.val : ℕ) : ℝ) = (a : ℝ) := rfl
    have hb_eq : ((max i.val k.val : ℕ) : ℝ) = (b : ℝ) := rfl
    rw [ha_eq, hb_eq]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith
  · by_cases hale : a + 2 ≤ n
    · have hor : (i.val + 2 ≤ n ∧ ¬ k.val + 2 ≤ n) ∨ (¬ i.val + 2 ≤ n ∧ k.val + 2 ≤ n) := by
        rcases le_total i.val k.val with h | h
        · left; constructor <;> omega
        · right; constructor <;> omega
      rcases hor with ⟨hi_le, hk_not⟩ | ⟨hi_not, hk_le⟩
      · have ha_eq : a = i.val := by omega
        have hsum_eq : ∀ j : Fin n, evenInvCoeff n i j * evenInvCoeff n k j =
            1 + if j.val ≤ a then (1 : ℝ) else 0 := by
          intro j
          rw [hci j, hck j]
          simp only [hi_le, hk_not, and_true, and_false, ↓reduceIte, add_zero, mul_one, ha_eq]
        simp_rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          hcard_le a (by omega)]
        rw [evenGramInvMag, ite_eq_right hble, ite_eq_left hale]
        have ha_c : ((min i.val k.val : ℕ) : ℝ) = (a : ℝ) := rfl
        rw [ha_c]
        simp only [Nat.cast_add, Nat.cast_one]; ring
      · have ha_eq : a = k.val := by omega
        have hsum_eq : ∀ j : Fin n, evenInvCoeff n i j * evenInvCoeff n k j =
            1 + if j.val ≤ a then (1 : ℝ) else 0 := by
          intro j
          rw [hci j, hck j]
          simp only [hi_not, hk_le, and_true, and_false, ↓reduceIte, add_zero, one_mul, ha_eq]
        simp_rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          hcard_le a (by omega)]
        rw [evenGramInvMag, ite_eq_right hble, ite_eq_left hale]
        have ha_c : ((min i.val k.val : ℕ) : ℝ) = (a : ℝ) := rfl
        rw [ha_c]
        simp only [Nat.cast_add, Nat.cast_one]; ring
    · have hi_not : ¬ i.val + 2 ≤ n := by omega
      have hk_not : ¬ k.val + 2 ≤ n := by omega
      have hsum_eq : ∀ j : Fin n, evenInvCoeff n i j * evenInvCoeff n k j = 1 := by
        intro j; simp [evenInvCoeff, hi_not, hk_not]
      simp_rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [evenGramInvMag, ite_eq_right hble, ite_eq_right hale]

lemma evenGramInvMag_pos {n : ℕ} (hn : 4 ≤ n) (i k : Fin n) :
    0 < evenGramInvMag n i k := by
  unfold evenGramInvMag
  split_ifs <;> positivity

/-- **Theorem 7 (Closed-form unimodular `det = 1` family for all even `n ≥ 4`).**
For every even `n ≥ 4`, `G_n = I_n + C_n + E_{n-1,n-1}` has `det = 1`, exact integer inverse
and Gram inverse, exactly `n/2 - 1 ≥ 1` strictly negative projection coordinates per column,
exact extrema `-(2n - 5)/(2n - 3)` and `-(2n - 2)/n`, and violates Conjecture 1 on every column. -/
theorem theorem7_even_unimodular (n : ℕ) (hn : 4 ≤ n) (heven : Even n) :
    IsUnimodularInt (evenUnimodularInt n) ∧
    NonnegMatrix (evenUnimodularMat n) ∧
    HasIndepCols (evenUnimodularMat n) ∧
    (∀ i k : Fin n, (gram (evenUnimodularMat n))⁻¹ i k =
      (-1 : ℝ) ^ (i.val + k.val) * evenGramInvMag n i k) ∧
    (∀ k : Fin n,
      (Finset.univ.filter (fun i : Fin n =>
        i ≠ k ∧ -((gram (evenUnimodularMat n))⁻¹ i k) / (gram (evenUnimodularMat n))⁻¹ k k < 0)).card =
        n / 2 - 1) ∧
    (∀ k : Fin n, ∃ i : Fin n, i ≠ k ∧
      -((gram (evenUnimodularMat n))⁻¹ i k) / (gram (evenUnimodularMat n))⁻¹ k k ≤
        -(2 * (n : ℝ) - 5) / (2 * (n : ℝ) - 3)) ∧
    (∃ k : Fin n, ∀ i : Fin n, i ≠ k →
      -(2 * (n : ℝ) - 5) / (2 * (n : ℝ) - 3) ≤
        -((gram (evenUnimodularMat n))⁻¹ i k) / (gram (evenUnimodularMat n))⁻¹ k k) ∧
    (∀ k : Fin n, ∀ i : Fin n, i ≠ k →
      -(2 * (n : ℝ) - 2) / (n : ℝ) ≤
        -((gram (evenUnimodularMat n))⁻¹ i k) / (gram (evenUnimodularMat n))⁻¹ k k) ∧
    (∃ k : Fin n, ∃ i : Fin n, i ≠ k ∧
      -((gram (evenUnimodularMat n))⁻¹ i k) / (gram (evenUnimodularMat n))⁻¹ k k =
        -(2 * (n : ℝ) - 2) / (n : ℝ)) ∧
    ¬ SatisfiesConj1 (evenUnimodularMat n) := by
  have hnn : NonnegMatrix (evenUnimodularMat n) := by
    intro i j
    rw [evenUnimodularMat_apply]
    split_ifs <;> norm_num
  have hG : HasIndepCols (evenUnimodularMat n) :=
    hasIndepCols_of_left_inv (inv_mul_evenUnimodular hn heven)
  have hP := inv_gram_evenUnimodular_entry hn heven
  have hPkk : ∀ k : Fin n, (gram (evenUnimodularMat n))⁻¹ k k = evenGramInvMag n k k := by
    intro k
    rw [hP k k]
    have h2 : (-1 : ℝ) ^ (k.val + k.val) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [h2, one_mul]
  have hcoord : ∀ i k : Fin n,
      -((gram (evenUnimodularMat n))⁻¹ i k) / (gram (evenUnimodularMat n))⁻¹ k k =
        -((-1 : ℝ) ^ (i.val + k.val)) * (evenGramInvMag n i k / evenGramInvMag n k k) := by
    intro i k
    rw [hP i k, hPkk k]
    ring
  have hneg_iff : ∀ k i : Fin n,
      (i ≠ k ∧ -((gram (evenUnimodularMat n))⁻¹ i k) / (gram (evenUnimodularMat n))⁻¹ k k < 0) ↔
      (i ≠ k ∧ i.val % 2 = k.val % 2) := by
    intro k i
    rw [hcoord i k]
    have hmag_pos : 0 < evenGramInvMag n i k / evenGramInvMag n k k :=
      div_pos (evenGramInvMag_pos hn i k) (evenGramInvMag_pos hn k k)
    constructor
    · rintro ⟨hne, hlt⟩
      refine ⟨hne, ?_⟩
      by_contra hpar
      have hodd_sum : (i.val + k.val) % 2 = 1 := by omega
      have hpow : (-1 : ℝ) ^ (i.val + k.val) = -1 := by
        rw [← Nat.div_add_mod (i.val + k.val) 2, hodd_sum]; simp [pow_succ, pow_mul]
      rw [hpow] at hlt
      linarith
    · rintro ⟨hne, hpar⟩
      refine ⟨hne, ?_⟩
      have hev_sum : (i.val + k.val) % 2 = 0 := by omega
      have hpow : (-1 : ℝ) ^ (i.val + k.val) = 1 := by
        rw [← Nat.div_add_mod (i.val + k.val) 2, hev_sum]; simp [pow_mul]
      rw [hpow]
      linarith
  have hcount : ∀ k : Fin n,
      (Finset.univ.filter (fun i : Fin n =>
        i ≠ k ∧ -((gram (evenUnimodularMat n))⁻¹ i k) / (gram (evenUnimodularMat n))⁻¹ k k < 0)).card =
        n / 2 - 1 := by
    intro k
    have hfilt : Finset.univ.filter (fun i : Fin n =>
        i ≠ k ∧ -((gram (evenUnimodularMat n))⁻¹ i k) / (gram (evenUnimodularMat n))⁻¹ k k < 0) =
        (Finset.univ.filter (fun i : Fin n => i.val % 2 = k.val % 2)).erase k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hneg_iff k i]
    rw [hfilt, Finset.card_erase_of_mem (by simp)]
    have hpar_card : (Finset.univ.filter (fun i : Fin n => i.val % 2 = k.val % 2)).card = n / 2 := by
      obtain ⟨m, rfl⟩ := heven
      have hbi : (Finset.univ.filter (fun i : Fin (m + m) => i.val % 2 = k.val % 2)).card =
          (Finset.range m).card := by
        refine Finset.card_bij (fun i _ => i.val / 2) ?_ ?_ ?_
        · intro i _; exact Finset.mem_range.mpr (by have := i.isLt; omega)
        · intro a ha b hb heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by omega)
        · intro r hr
          have hrlt := Finset.mem_range.mp hr
          refine ⟨⟨2 * r + k.val % 2, by omega⟩, ?_, by dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [hbi, Finset.card_range]
      omega
    rw [hpar_card]
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmin_le : ∀ k : Fin n, ∃ i : Fin n, i ≠ k ∧
      -((gram (evenUnimodularMat n))⁻¹ i k) / (gram (evenUnimodularMat n))⁻¹ k k ≤
        -(2 * (n : ℝ) - 5) / (2 * (n : ℝ) - 3) := by
    intro k
    obtain ⟨m, rfl⟩ := heven
    have hm : 2 ≤ m := by omega
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    by_cases hk : k.val + 4 ≤ m + m
    · -- k ≤ n - 4: pick i = k + 2 (so max = k + 2 ≤ n - 2)
      let i : Fin (m + m) := ⟨k.val + 2, by omega⟩
      have hne : i ≠ k := fun h => by have := congr_arg Fin.val h; dsimp [i] at this; omega
      refine ⟨i, hne, ?_⟩
      rw [hcoord i k]
      have hpow : (-1 : ℝ) ^ (i.val + k.val) = 1 := by
        have : i.val + k.val = 2 * (k.val + 1) := by dsimp [i]; omega
        rw [this, pow_mul]; norm_num
      rw [hpow, neg_one_mul]
      have hk_r : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
      have hden_k : evenGramInvMag (m + m) k k = (m + m : ℕ) + 3 + 3 * (k.val : ℝ) := by
        rw [evenGramInvMag, max_self, min_self, ite_eq_left (by omega)]; ring
      have hnum : evenGramInvMag (m + m) i k = (m + m : ℕ) + 5 + 3 * (k.val : ℝ) := by
        have hmax : max i.val k.val = k.val + 2 := by dsimp [i]; omega
        have hmin : min i.val k.val = k.val := by dsimp [i]; omega
        rw [evenGramInvMag, hmax, hmin, ite_eq_left (by omega)]
        push_cast; ring
      rw [hnum, hden_k, neg_div, neg_le_neg_iff]
      rw [div_le_div_iff₀ (by push_cast; linarith) (by push_cast; linarith)]
      push_cast; nlinarith
    · by_cases hk2 : 2 ≤ k.val
      · -- k ∈ {n - 3 (for n ≥ 6), n - 2, n - 1}: pick i = k - 2
        let i : Fin (m + m) := ⟨k.val - 2, by omega⟩
        have hne : i ≠ k := fun h => by have := congr_arg Fin.val h; dsimp [i] at this; omega
        refine ⟨i, hne, ?_⟩
        rw [hcoord i k]
        have hpow : (-1 : ℝ) ^ (i.val + k.val) = 1 := by
          have : i.val + k.val = 2 * (k.val - 1) := by dsimp [i]; omega
          rw [this, pow_mul]; norm_num
        rw [hpow, neg_one_mul]
        have hmax : max i.val k.val = k.val := by dsimp [i]; omega
        have hmin : min i.val k.val = i.val := by dsimp [i]; omega
        by_cases hk_le2 : k.val + 2 ≤ m + m
        · have hden : evenGramInvMag (m + m) k k = (m + m : ℕ) + 3 + 3 * (k.val : ℝ) := by
            rw [evenGramInvMag, max_self, min_self, ite_eq_left hk_le2]; ring
          have hnum : evenGramInvMag (m + m) i k = (m + m : ℕ) + 3 + 2 * (i.val : ℝ) + (k.val : ℝ) := by
            rw [evenGramInvMag, hmax, hmin, ite_eq_left hk_le2]
          have hi_r : (i.val : ℝ) = (k.val : ℝ) - 2 := by
            have : i.val = k.val - 2 := rfl
            rw [this, Nat.cast_sub hk2]; norm_num
          have hk_lb : (m : ℝ) + (m : ℝ) - 3 ≤ (k.val : ℝ) := by
            have h1 : m + m - 3 ≤ k.val := by omega
            have h2 : ((m + m - 3 : ℕ) : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.mpr h1
            rw [Nat.cast_sub (by omega)] at h2; push_cast at h2; linarith
          rw [hnum, hden, hi_r, neg_div, neg_le_neg_iff]
          rw [div_le_div_iff₀ (by push_cast; linarith) (by push_cast; linarith)]
          push_cast; nlinarith
        · have hk1 : k.val = m + m - 1 := by have := k.isLt; omega
          have hden : evenGramInvMag (m + m) k k = ((m + m : ℕ) : ℝ) := by
            rw [evenGramInvMag, max_self, min_self, ite_eq_right hk_le2, ite_eq_right hk_le2]
          have hnum : evenGramInvMag (m + m) i k = (m + m : ℕ) + 1 + (i.val : ℝ) := by
            rw [evenGramInvMag, hmax, hmin, ite_eq_right hk_le2, ite_eq_left (by dsimp [i]; omega)]
          have hi_r : (i.val : ℝ) = (m : ℝ) + (m : ℝ) - 3 := by
            have : i.val = m + m - 3 := by dsimp [i]; omega
            rw [this, Nat.cast_sub (by omega)]; push_cast; ring
          rw [hnum, hden, hi_r, neg_div, neg_le_neg_iff]
          rw [div_le_div_iff₀ (by push_cast; linarith) (by push_cast; linarith)]
          push_cast; nlinarith
      · -- Remaining case: m = 2 (n = 4) and k = 1, pick i = 3
        have hm2 : m = 2 := by omega
        subst hm2
        have hk1 : k.val = 1 := by omega
        let i : Fin (2 + 2) := ⟨3, by omega⟩
        have hne : i ≠ k := fun h => by have := congr_arg Fin.val h; dsimp [i] at this; omega
        refine ⟨i, hne, ?_⟩
        rw [hcoord i k]
        have hpow : (-1 : ℝ) ^ (i.val + k.val) = 1 := by
          have : i.val + k.val = 4 := by dsimp [i]; omega
          rw [this]; norm_num
        have hmax : max i.val k.val = 3 := by dsimp [i]; omega
        have hmin : min i.val k.val = 1 := by dsimp [i]; omega
        have hden : evenGramInvMag (2 + 2) k k = 10 := by
          rw [evenGramInvMag, max_self, min_self, ite_eq_left (by omega), hk1]; norm_num
        have hnum : evenGramInvMag (2 + 2) i k = 6 := by
          rw [evenGramInvMag, hmax, hmin, ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num
        rw [hpow, hnum, hden]; norm_num
  have hmax_att : ∃ k : Fin n, ∀ i : Fin n, i ≠ k →
      -(2 * (n : ℝ) - 5) / (2 * (n : ℝ) - 3) ≤
        -((gram (evenUnimodularMat n))⁻¹ i k) / (gram (evenUnimodularMat n))⁻¹ k k := by
    let k : Fin n := ⟨n - 3, by omega⟩
    refine ⟨k, fun i hik => ?_⟩
    rw [hcoord i k]
    by_cases hpar : i.val % 2 = k.val % 2
    · have hpow : (-1 : ℝ) ^ (i.val + k.val) = 1 := by
        have : (i.val + k.val) % 2 = 0 := by omega
        rw [← Nat.div_add_mod (i.val + k.val) 2, this]; simp [pow_mul]
      rw [hpow, neg_one_mul, neg_div, neg_le_neg_iff]
      have hden : evenGramInvMag n k k = 4 * (n : ℝ) - 6 := by
        rw [evenGramInvMag, max_self, min_self, ite_eq_left (by dsimp [k]; omega)]
        have hkr : (k.val : ℝ) = (n : ℝ) - 3 := by dsimp [k]; rw [Nat.cast_sub (by omega)]; norm_num
        rw [hkr]; ring
      rw [hden]
      by_cases hi_gt : k.val < i.val
      · have hi_eq : i.val = n - 1 := by have := i.isLt; dsimp [k] at hi_gt hpar; omega
        have hnum : evenGramInvMag n i k = 2 * (n : ℝ) - 2 := by
          have hmax : max i.val k.val = n - 1 := by dsimp [k]; omega
          have hmin : min i.val k.val = n - 3 := by dsimp [k]; omega
          rw [evenGramInvMag, hmax, hmin, ite_eq_right (by omega), ite_eq_left (by omega)]
          rw [Nat.cast_sub (by omega)]; norm_num; ring
        rw [hnum, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      · have hi_le : i.val ≤ n - 5 := by
          have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
          dsimp [k] at hi_gt hpar hne; omega
        have hnum : evenGramInvMag n i k = 2 * (n : ℝ) + 2 * (i.val : ℝ) := by
          have hmax : max i.val k.val = n - 3 := by dsimp [k]; omega
          have hmin : min i.val k.val = i.val := by dsimp [k]; omega
          rw [evenGramInvMag, hmax, hmin, ite_eq_left (by omega)]
          rw [Nat.cast_sub (by omega)]; norm_num; ring
        rw [hnum, div_le_div_iff₀ (by linarith) (by linarith)]
        have hn5 : 5 ≤ n := by dsimp [k] at hi_gt hpar; omega
        have hir : (i.val : ℝ) ≤ (n : ℝ) - 5 := by
          have h1 : (i.val : ℝ) ≤ ((n - 5 : ℕ) : ℝ) := Nat.cast_le.mpr hi_le
          rw [Nat.cast_sub hn5] at h1; simpa using h1
        nlinarith
    · have hpow : (-1 : ℝ) ^ (i.val + k.val) = -1 := by
        have : (i.val + k.val) % 2 = 1 := by omega
        rw [← Nat.div_add_mod (i.val + k.val) 2, this]; simp [pow_succ, pow_mul]
      rw [hpow]
      have hpos1 : 0 < evenGramInvMag n i k / evenGramInvMag n k k :=
        div_pos (evenGramInvMag_pos hn i k) (evenGramInvMag_pos hn k k)
      have hneg1 : -(2 * (n : ℝ) - 5) / (2 * (n : ℝ) - 3) < 0 := by
        rw [neg_div]; exact neg_lt_zero.mpr (div_pos (by linarith) (by linarith))
      linarith
  have hglob_lb : ∀ k i : Fin n, i ≠ k →
      -(2 * (n : ℝ) - 2) / (n : ℝ) ≤
        -((gram (evenUnimodularMat n))⁻¹ i k) / (gram (evenUnimodularMat n))⁻¹ k k := by
    intro k i hik
    rw [hcoord i k]
    by_cases hpar : i.val % 2 = k.val % 2
    · have hpow : (-1 : ℝ) ^ (i.val + k.val) = 1 := by
        have : (i.val + k.val) % 2 = 0 := by omega
        rw [← Nat.div_add_mod (i.val + k.val) 2, this]; simp [pow_mul]
      rw [hpow, neg_one_mul, neg_div, neg_le_neg_iff]
      have hnum_le : evenGramInvMag n i k ≤
          if k.val + 2 ≤ n then (n : ℝ) + 3 + 2 * (k.val : ℝ) + ((n : ℝ) - 2)
          else 2 * (n : ℝ) - 2 := by
        by_cases hk : k.val + 2 ≤ n
        · simp only [hk, ↓reduceIte]
          unfold evenGramInvMag
          split_ifs with h1 h2
          · have hmin : ((min i.val k.val : ℕ) : ℝ) ≤ (k.val : ℝ) :=
              Nat.cast_le.mpr (min_le_right _ _)
            have hmax : ((max i.val k.val : ℕ) : ℝ) ≤ (n : ℝ) - 2 := by
              have : ((max i.val k.val : ℕ) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h1
              linarith
            linarith
          · have hmin : ((min i.val k.val : ℕ) : ℝ) ≤ (k.val : ℝ) :=
              Nat.cast_le.mpr (min_le_right _ _)
            have hk_r : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
            linarith
          · omega
        · simp only [hk, ↓reduceIte]
          have hk1 : k.val = n - 1 := by have := k.isLt; omega
          have hi_le : i.val ≤ n - 3 := by
            have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
            have := i.isLt; omega
          have hmax : max i.val k.val = n - 1 := by omega
          have hmin : min i.val k.val = i.val := by omega
          rw [evenGramInvMag, hmax, hmin, ite_eq_right (by omega), ite_eq_left (by omega)]
          have hir : (i.val : ℝ) ≤ (n : ℝ) - 3 := by
            have h1 : (i.val : ℝ) ≤ ((n - 3 : ℕ) : ℝ) := Nat.cast_le.mpr hi_le
            rw [Nat.cast_sub (by omega)] at h1; simpa using h1
          linarith
      by_cases hk : k.val + 2 ≤ n
      · simp only [hk, ↓reduceIte] at hnum_le
        have hden : evenGramInvMag n k k = (n : ℝ) + 3 + 3 * (k.val : ℝ) := by
          rw [evenGramInvMag, max_self, min_self, ite_eq_left hk]; ring
        have hkr : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
        rw [hden, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      · simp only [hk, ↓reduceIte] at hnum_le
        have hden : evenGramInvMag n k k = (n : ℝ) := by
          rw [evenGramInvMag, max_self, min_self, ite_eq_right hk, ite_eq_right hk]
        rw [hden, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
    · have hpow : (-1 : ℝ) ^ (i.val + k.val) = -1 := by
        have : (i.val + k.val) % 2 = 1 := by omega
        rw [← Nat.div_add_mod (i.val + k.val) 2, this]; simp [pow_succ, pow_mul]
      rw [hpow]
      have hpos1 : 0 < evenGramInvMag n i k / evenGramInvMag n k k :=
        div_pos (evenGramInvMag_pos hn i k) (evenGramInvMag_pos hn k k)
      have hneg1 : -(2 * (n : ℝ) - 2) / (n : ℝ) < 0 := by
        rw [neg_div]; exact neg_lt_zero.mpr (div_pos (by linarith) (by linarith))
      linarith
  have hmin_att : ∃ k : Fin n, ∃ i : Fin n, i ≠ k ∧
      -((gram (evenUnimodularMat n))⁻¹ i k) / (gram (evenUnimodularMat n))⁻¹ k k =
        -(2 * (n : ℝ) - 2) / (n : ℝ) := by
    let k : Fin n := ⟨n - 1, by omega⟩
    let i : Fin n := ⟨n - 3, by omega⟩
    have hne : i ≠ k := fun h => by have := congr_arg Fin.val h; dsimp [i, k] at this; omega
    refine ⟨k, i, hne, ?_⟩
    rw [hcoord i k]
    have hpow : (-1 : ℝ) ^ (i.val + k.val) = 1 := by
      have : i.val + k.val = 2 * (n - 2) := by dsimp [i, k]; omega
      rw [this, pow_mul]; norm_num
    have hden : evenGramInvMag n k k = (n : ℝ) := by
      rw [evenGramInvMag, max_self, min_self, ite_eq_right (by dsimp [k]; omega),
        ite_eq_right (by dsimp [k]; omega)]
    have hnum : evenGramInvMag n i k = 2 * (n : ℝ) - 2 := by
      have hmax : max i.val k.val = n - 1 := by dsimp [i, k]; omega
      have hmin : min i.val k.val = n - 3 := by dsimp [i, k]; omega
      rw [evenGramInvMag, hmax, hmin, ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [Nat.cast_sub (by omega)]; norm_num; ring
    rw [hpow, hnum, hden]
    ring
  have hfail : ¬ SatisfiesConj1 (evenUnimodularMat n) := by
    rw [lemma2_not_conj1_iff_invGram _ hG]
    intro k
    obtain ⟨i, hne, hle⟩ := hmin_le k
    refine ⟨i, hne, ?_⟩
    have hPkk : 0 < (gram (evenUnimodularMat n))⁻¹ k k := (inv_gram_posDef hG).diag_pos
    have hneg : -((gram (evenUnimodularMat n))⁻¹ i k) / (gram (evenUnimodularMat n))⁻¹ k k < 0 := by
      have hstrict : -(2 * (n : ℝ) - 5) / (2 * (n : ℝ) - 3) < 0 := by
        rw [neg_div]; exact neg_lt_zero.mpr (div_pos (by linarith) (by linarith))
      linarith
    have hmul := mul_neg_of_neg_of_pos hneg hPkk
    rw [div_mul_cancel₀ _ (ne_of_gt hPkk)] at hmul
    linarith
  exact ⟨evenUnimodularInt_det hn heven, hnn, hG, hP, hcount, hmin_le, hmax_att, hglob_lb,
    hmin_att, hfail⟩

/-! ### 4. Theorem 8: Unified One-Parameter Doubly Stochastic Circulant Family (All `n ≥ 4`) -/

/-- Unified one-parameter doubly stochastic circulant matrix `W_n^{(α)} = α I_n + (1 - α) C_n`. -/
def unifiedCircMat (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 - α) • shiftMat n

/-- Explicit inverse of `W_n^{(α)}` for `α ∈ (1/2, 1)` (Eq. (13)). -/
noncomputable def unifiedCircInv (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let r : ℝ := (1 - α) / α
  fun i j => (-r) ^ (cyclicDist n i j) / (α * (1 - (-r) ^ n))

lemma unifiedCircMat_doublyStochastic {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    DoublyStochastic (unifiedCircMat n α) := by
  have hn0 : 0 < n := by omega
  have hnn : NonnegMatrix (unifiedCircMat n α) := by
    intro i j
    simp only [unifiedCircMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, shiftMat]
    split_ifs <;> linarith
  refine ⟨hnn, ?_, ?_⟩
  · intro i
    simp only [unifiedCircMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have s1 : ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [s1, sum_shiftMat_row hn0 i]; ring
  · intro j
    simp only [unifiedCircMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have s1 : ∑ i : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [s1, sum_shiftMat_col hn0 j]; ring

lemma unifiedCircMat_isCirculant {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    IsCirculant (by omega : 0 < n) (unifiedCircMat n α) := by
  have hn0 : 0 < n := by omega
  intro i j
  simp only [unifiedCircMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, shiftMat]
  have h1 : (i = j) ↔ (⟨cyclicDist n i j, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨0, hn0⟩ := by
    rw [← cyclicDist_eq_zero_iff i j]
    exact ⟨fun h => Fin.ext h, fun h => congr_arg Fin.val h⟩
  have h2 : (i.val = (j.val + 1) % n) ↔ (cyclicDist n i j = (0 + 1) % n) := by
    have h1mod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1mod]
    exact (cyclicDist_eq_one_iff hn i j).symm
  simp only [h1, h2]

/-- Gram-matrix symmetry `(W_n^{(1 - α)})ᵀ W_n^{(1 - α)} = (W_n^{(α)})ᵀ W_n^{(α)}`. -/
lemma gram_unifiedCircMat_symm {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    gram (unifiedCircMat n (1 - α)) = gram (unifiedCircMat n α) := by
  have hn0 : 0 < n := by omega
  have hrel : unifiedCircMat n (1 - α) = shiftMat n * (unifiedCircMat n α)ᵀ := by
    simp only [unifiedCircMat, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, shiftMat_mul_transpose_self hn0]
    have h1 : 1 - (1 - α) = α := by ring
    rw [h1, add_comm]
  have hnorm : (unifiedCircMat n α) * (unifiedCircMat n α)ᵀ =
      (unifiedCircMat n α)ᵀ * (unifiedCircMat n α) := by
    simp only [unifiedCircMat, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, shiftMat_mul_transpose_self hn0, shiftMat_transpose_mul_self hn0,
      smul_add, smul_smul]
    rw [mul_comm (1 - α) α]
    abel
  calc
    gram (unifiedCircMat n (1 - α))
        = (shiftMat n * (unifiedCircMat n α)ᵀ)ᵀ * (shiftMat n * (unifiedCircMat n α)ᵀ) := by
          rw [gram, hrel]
    _ = unifiedCircMat n α * ((shiftMat n)ᵀ * shiftMat n) * (unifiedCircMat n α)ᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = unifiedCircMat n α * (unifiedCircMat n α)ᵀ := by
          rw [shiftMat_transpose_mul_self hn0, Matrix.mul_one]
    _ = gram (unifiedCircMat n α) := hnorm

lemma unifiedCirc_mul_inv {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) :
    unifiedCircMat n α * unifiedCircInv n α = 1 := by
  have hn0 : 0 < n := by omega
  set r : ℝ := (1 - α) / α
  have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
  have hr_lt1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1mrn : 0 < 1 - (-r) ^ n := by
    have habs : |(-r) ^ n| < 1 := by
      rw [abs_pow, abs_neg, abs_of_pos hr_pos]
      exact pow_lt_one₀ (le_of_lt hr_pos) hr_lt1 (by omega)
    linarith [(abs_lt.mp habs).2]
  have hden_ne : α * (1 - (-r) ^ n) ≠ 0 := mul_ne_zero (by linarith) (ne_of_gt h1mrn)
  have hα_ne : α ≠ 0 := by linarith
  have h1mα : 1 - α = α * r := by dsimp [r]; field_simp [hα_ne]
  ext i j
  rw [unifiedCircMat, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    shiftMat_mul_circ_entry hn0, Matrix.one_apply]
  dsimp only [unifiedCircInv]
  rw [cyclicDist_pred hn0]
  change α * ((-r) ^ cyclicDist n i j / (α * (1 - (-r) ^ n))) +
      (1 - α) * ((-r) ^ (if i = j then n - 1 else cyclicDist n i j - 1) / (α * (1 - (-r) ^ n))) =
      if i = j then 1 else 0
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, cyclicDist_self, pow_zero]
    rw [h1mα]
    have hpow : r * (-r) ^ (n - 1) = -((-r) ^ n) := by
      have hsucc : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hsucc, pow_succ]
      ring
    calc
      α * (1 / (α * (1 - (-r) ^ n))) + α * r * ((-r) ^ (n - 1) / (α * (1 - (-r) ^ n)))
          = (α * (1 + r * (-r) ^ (n - 1))) / (α * (1 - (-r) ^ n)) := by ring
      _ = (α * (1 - (-r) ^ n)) / (α * (1 - (-r) ^ n)) := by rw [hpow]; ring
      _ = 1 := div_self hden_ne
  · simp only [hij, ↓reduceIte]
    have hd_pos : 1 ≤ cyclicDist n i j := by
      have hne0 : cyclicDist n i j ≠ 0 := fun h => hij ((cyclicDist_eq_zero_iff i j).mp h)
      omega
    have hsucc : cyclicDist n i j = (cyclicDist n i j - 1) + 1 := by omega
    rw [h1mα]
    conv_lhs => arg 1; rw [hsucc, pow_succ]
    ring

lemma inv_mul_unifiedCirc {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) :
    unifiedCircInv n α * unifiedCircMat n α = 1 :=
  left_inv_of_right_inv (unifiedCirc_mul_inv hn hα hα1)

lemma inv_gram_unifiedCirc_entry {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1)
    (i j : Fin n) :
    let r : ℝ := (1 - α) / α
    let d : ℕ := cyclicDist n i j
    (gram (unifiedCircMat n α))⁻¹ i j =
      ((-1 : ℝ) ^ d * r ^ d * (1 - r ^ (2 * (n - d))) +
       (-1 : ℝ) ^ (n - d) * r ^ (n - d) * (1 - r ^ (2 * d))) /
      (α ^ 2 * (1 - (-r) ^ n) ^ 2 * (1 - r ^ 2)) := by
  have hn0 : 0 < n := by omega
  intro r d
  have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
  have hr_lt1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1mr2_ne : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hd_lt : d < n := cyclicDist_lt hn0 i j
  rw [inv_gram_eq_mul_transpose_of_inv (unifiedCirc_mul_inv hn hα hα1)
    (inv_mul_unifiedCirc hn hα hα1)]
  rw [Matrix.mul_apply]
  set D : ℝ := α * (1 - (-r) ^ n)
  have hreindex : ∑ s : Fin n, unifiedCircInv n α i s * (unifiedCircInv n α)ᵀ s j =
      (∑ t : Fin n, if d ≤ t.val then (-r) ^ (2 * t.val - d) else (-r) ^ (2 * t.val + n - d)) /
      D ^ 2 := by
    rw [Finset.sum_div]
    refine Fintype.sum_equiv (cyclicDistEquiv hn0 i) _ _ (fun s => ?_)
    simp only [unifiedCircInv, cyclicDistEquiv, Equiv.coe_fn_mk]
    set t : ℕ := cyclicDist n i s
    have hjs : cyclicDist n j s = if d ≤ t then t - d else t + n - d := cyclicDist_sub_eq i j s
    change ((-r) ^ t / D) * ((-r) ^ (cyclicDist n j s) / D) =
      (if d ≤ t then (-r) ^ (2 * t - d) else (-r) ^ (2 * t + n - d)) / D ^ 2
    rw [hjs]
    by_cases hdt : d ≤ t
    · simp only [hdt, ↓reduceIte]
      have hexp : t + (t - d) = 2 * t - d := by omega
      rw [div_mul_div_comm, ← pow_add, hexp, sq]
    · simp only [hdt, ↓reduceIte]
      have hexp : t + (t + n - d) = 2 * t + n - d := by omega
      rw [div_mul_div_comm, ← pow_add, hexp, sq]
  rw [hreindex, Finset.sum_ite]
  have hr2m1_ne : r ^ 2 - 1 ≠ 0 := by nlinarith
  have hsum1 : ∑ t ∈ Finset.univ.filter (fun t : Fin n => d ≤ t.val), (-r) ^ (2 * t.val - d) =
      (-1 : ℝ) ^ d * r ^ d * ((1 - r ^ (2 * (n - d))) / (1 - r ^ 2)) := by
    have hre : ∑ t ∈ Finset.univ.filter (fun t : Fin n => d ≤ t.val), (-r) ^ (2 * t.val - d) =
        ∑ m ∈ Finset.range (n - d), (-1 : ℝ) ^ d * r ^ d * (r ^ 2) ^ m := by
      refine Finset.sum_bij (fun t _ => t.val - d) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact Finset.mem_range.mpr (by have := t.isLt; omega)
      · intro a ha b hb heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by omega)
      · intro m hm; have := Finset.mem_range.mp hm
        exact ⟨⟨m + d, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          by dsimp; omega⟩
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have hexp : 2 * t.val - d = d + 2 * (t.val - d) := by omega
        rw [hexp, pow_add, pow_mul, neg_sq]
        rw [neg_eq_neg_one_mul, mul_pow]
    rw [hre, ← Finset.mul_sum, geom_sum_eq (by nlinarith : r ^ 2 ≠ 1)]
    rw [← pow_mul, mul_comm 2 (n - d)]
    congr 1
    field_simp [h1mr2_ne, hr2m1_ne]
    ring
  have hsum2 : ∑ t ∈ Finset.univ.filter (fun t : Fin n => ¬ d ≤ t.val), (-r) ^ (2 * t.val + n - d) =
      (-1 : ℝ) ^ (n - d) * r ^ (n - d) * ((1 - r ^ (2 * d)) / (1 - r ^ 2)) := by
    have hre : ∑ t ∈ Finset.univ.filter (fun t : Fin n => ¬ d ≤ t.val), (-r) ^ (2 * t.val + n - d) =
        ∑ m ∈ Finset.range d, (-1 : ℝ) ^ (n - d) * r ^ (n - d) * (r ^ 2) ^ m := by
      refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ht
        exact Finset.mem_range.mpr ht
      · intro a _ b _ heq; exact Fin.ext heq
      · intro m hm; have := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact this, rfl⟩
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ht
        have hexp : 2 * t.val + n - d = (n - d) + 2 * t.val := by omega
        rw [hexp, pow_add, pow_mul, neg_sq]
        rw [neg_eq_neg_one_mul, mul_pow]
    rw [hre, ← Finset.mul_sum, geom_sum_eq (by nlinarith : r ^ 2 ≠ 1)]
    rw [← pow_mul, mul_comm 2 d]
    congr 1
    field_simp [h1mr2_ne, hr2m1_ne]
    ring
  rw [hsum1, hsum2]
  have hDsq : D ^ 2 = α ^ 2 * (1 - (-r) ^ n) ^ 2 := by dsimp [D]; ring
  rw [hDsq]
  field_simp [h1mr2_ne]

/-- **Theorem 8 (Unified one-parameter doubly stochastic circulant family for ALL `n ≥ 4`).**
For every integer `n ≥ 4` and every `α ∈ (0, 1) \ {1/2}`, `W_n^{(α)} = α I_n + (1 - α) C_n`
is doubly stochastic, circulant, full rank, satisfies `P_{(k+2) mod n, k} > 0` on every column `k`,
violates Conjecture 1, and admits strictly positive doubly stochastic circulant perturbations
`(1 - ε) W_n^{(α)} + (ε/n) J_n` that also violate Conjecture 1. -/
theorem theorem8_unified_circulant (n : ℕ) (hn : 4 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα_half : α ≠ 1 / 2) :
    DoublyStochastic (unifiedCircMat n α) ∧
    IsCirculant (by omega : 0 < n) (unifiedCircMat n α) ∧
    HasIndepCols (unifiedCircMat n α) ∧
    (∀ k : Fin n,
      let j : Fin n := ⟨(k.val + 2) % n, Nat.mod_lt _ (by omega)⟩
      j ≠ k ∧ 0 < (gram (unifiedCircMat n α))⁻¹ j k) ∧
    ¬ SatisfiesConj1 (unifiedCircMat n α) ∧
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      let W' := (1 - ε) • unifiedCircMat n α + (ε / (n : ℝ)) • allOnes n n
      PosMatrix W' ∧ DoublyStochastic W' ∧ IsCirculant (by omega : 0 < n) W' ∧
      HasIndepCols W' ∧ ¬ SatisfiesConj1 W') := by
  have hn0 : 0 < n := by omega
  have hgt_half : ∀ β : ℝ, 1 / 2 < β → β < 1 →
      HasIndepCols (unifiedCircMat n β) ∧
      ∀ k : Fin n,
        let j : Fin n := ⟨(k.val + 2) % n, Nat.mod_lt _ hn0⟩
        j ≠ k ∧ 0 < (gram (unifiedCircMat n β))⁻¹ j k := by
    intro β hβ0 hβ1
    have hG : HasIndepCols (unifiedCircMat n β) :=
      hasIndepCols_of_left_inv (inv_mul_unifiedCirc (by omega) hβ0 hβ1)
    refine ⟨hG, fun k => ?_⟩
    let j : Fin n := ⟨(k.val + 2) % n, Nat.mod_lt _ hn0⟩
    have hdist : cyclicDist n j k = 2 := cyclicDist_add_mod hn0 k (by omega)
    have hne : j ≠ k := by
      intro heq
      have h0 := (cyclicDist_eq_zero_iff j k).mpr heq
      omega
    refine ⟨hne, ?_⟩
    rw [inv_gram_unifiedCirc_entry (by omega) hβ0 hβ1 j k]
    rw [hdist]
    set r : ℝ := (1 - β) / β
    have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
    have hr_lt1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1mrn_pos : 0 < 1 - (-r) ^ n := by
      have habs : |(-r) ^ n| < 1 := by
        rw [abs_pow, abs_neg, abs_of_pos hr_pos]
        exact pow_lt_one₀ (le_of_lt hr_pos) hr_lt1 (by omega)
      linarith [(abs_lt.mp habs).2]
    have hden_pos : 0 < β ^ 2 * (1 - (-r) ^ n) ^ 2 * (1 - r ^ 2) := by
      have h1 : 0 < β ^ 2 := sq_pos_of_pos (by linarith)
      have h2 : 0 < (1 - (-r) ^ n) ^ 2 := sq_pos_of_pos h1mrn_pos
      have h3 : 0 < 1 - r ^ 2 := by nlinarith
      positivity
    apply div_pos _ hden_pos
    have hpow2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
    rw [hpow2, one_mul]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hpow_nm2 : (-1 : ℝ) ^ (n - 2) = 1 := by
        have : n - 2 = 2 * (m - 1) := by omega
        rw [this, pow_mul]; norm_num
      rw [hpow_nm2, one_mul]
      have h1 : 0 < r ^ 2 * (1 - r ^ (2 * (n - 2))) := by
        have hlt : r ^ (2 * (n - 2)) < 1 := pow_lt_one₀ (le_of_lt hr_pos) hr_lt1 (by omega)
        exact mul_pos (sq_pos_of_pos hr_pos) (by linarith)
      have h2 : 0 < r ^ (n - 2) * (1 - r ^ (2 * 2)) := by
        have hlt : r ^ (2 * 2) < 1 := pow_lt_one₀ (le_of_lt hr_pos) hr_lt1 (by omega)
        exact mul_pos (pow_pos hr_pos _) (by linarith)
      linarith
    · have hpow_nm2 : (-1 : ℝ) ^ (n - 2) = -1 := by
        have : n - 2 = 2 * (m - 1) + 1 := by omega
        rw [this, pow_succ, pow_mul]; norm_num
      rw [hpow_nm2]
      have hexp1 : r ^ 2 * r ^ (2 * (n - 2)) = r ^ (2 * n - 2) := by
        rw [← pow_add]; congr 1; omega
      have hexp2 : r ^ (n - 2) * r ^ (2 * 2) = r ^ (n + 2) := by
        rw [← pow_add]; congr 1; omega
      have hre : r ^ 2 * (1 - r ^ (2 * (n - 2))) + -1 * r ^ (n - 2) * (1 - r ^ (2 * 2)) =
          (r ^ 2 - r ^ (n - 2)) + (r ^ (n + 2) - r ^ (2 * n - 2)) := by
        calc
          r ^ 2 * (1 - r ^ (2 * (n - 2))) + -1 * r ^ (n - 2) * (1 - r ^ (2 * 2))
              = r ^ 2 - r ^ 2 * r ^ (2 * (n - 2)) - r ^ (n - 2) + r ^ (n - 2) * r ^ (2 * 2) := by ring
          _ = r ^ 2 - r ^ (2 * n - 2) - r ^ (n - 2) + r ^ (n + 2) := by rw [hexp1, hexp2]
          _ = (r ^ 2 - r ^ (n - 2)) + (r ^ (n + 2) - r ^ (2 * n - 2)) := by ring
      rw [hre]
      have hlt1 : r ^ (n - 2) < r ^ 2 :=
        pow_lt_pow_right_of_lt_one₀ hr_pos hr_lt1 (by omega : 2 < n - 2)
      have hle2 : r ^ (2 * n - 2) ≤ r ^ (n + 2) := by
        have hadd : 2 * n - 2 = (n + 2) + (n - 4) := by omega
        rw [hadd, pow_add]
        have h1 : r ^ (n - 4) ≤ 1 := pow_le_one₀ (le_of_lt hr_pos) (le_of_lt hr_lt1)
        nlinarith [pow_pos hr_pos (n + 2)]
      linarith
  have hds := unifiedCircMat_doublyStochastic (by omega : 2 ≤ n) (le_of_lt hα0) (le_of_lt hα1)
  have hcirc := unifiedCircMat_isCirculant (by omega : 2 ≤ n) α
  have hG_and_P : HasIndepCols (unifiedCircMat n α) ∧
      ∀ k : Fin n,
        let j : Fin n := ⟨(k.val + 2) % n, Nat.mod_lt _ hn0⟩
        j ≠ k ∧ 0 < (gram (unifiedCircMat n α))⁻¹ j k := by
    rcases lt_or_gt_of_ne hα_half with hlt | hgt
    · obtain ⟨hG1, hP1⟩ := hgt_half (1 - α) (by linarith) (by linarith)
      have hgram := gram_unifiedCircMat_symm (by omega : 1 ≤ n) α
      have hG : HasIndepCols (unifiedCircMat n α) := by
        rw [hasIndepCols_iff_det_gram_ne_zero, ← hgram]
        exact (hasIndepCols_iff_det_gram_ne_zero _).mp hG1
      refine ⟨hG, fun k => ?_⟩
      rw [← hgram]
      exact hP1 k
    · exact hgt_half α hgt hα1
  have hfail : ¬ SatisfiesConj1 (unifiedCircMat n α) := by
    rw [lemma2_not_conj1_iff_invGram _ hG_and_P.1]
    intro k
    obtain ⟨hne, hpos⟩ := hG_and_P.2 k
    exact ⟨⟨(k.val + 2) % n, Nat.mod_lt _ hn0⟩, hne, hpos⟩
  have hpert := lemma2_pos_doubly_stochastic_circulant_perturbation hn0 hds hcirc hG_and_P.1 hfail
  exact ⟨hds, hcirc, hG_and_P.1, hG_and_P.2, hfail, hpert⟩

/-! ### 5. Corollary 9: `n² × n` Shannon Channel-Inclusion Dictionary Realization -/

/-- **Corollary 9 (Gram identity for circulant channel-inclusion dictionaries):**
For every circulant matrix `K ∈ ℝ^{n × n}` (`n ≥ 1`), the `n² × n` Shannon channel-inclusion
dictionary submatrix `G_dict = [vec(K C_n^j)]_{j=0}^{n-1}` satisfies
`G_dictᵀ G_dict = n • (Kᵀ K)`. -/
theorem cor9_dict_gram {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    (hcirc : IsCirculant hn K) :
    gram (dictMat K) = (n : ℝ) • gram K := by
  ext j k
  rw [gram, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, gram, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, dictMat]
  have hsum_prod : ∑ r : Fin (n * n),
      (K * (shiftMat n) ^ j.val) (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 *
      (K * (shiftMat n) ^ k.val) (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 =
      ∑ b : Fin n, ∑ a : Fin n,
        K a ⟨(b.val + j.val) % n, Nat.mod_lt _ hn⟩ *
        K a ⟨(b.val + k.val) % n, Nat.mod_lt _ hn⟩ := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [mul_shiftMat_pow_entry hn K j.val a b, mul_shiftMat_pow_entry hn K k.val a b]
  rw [hsum_prod]
  have hinner : ∀ b : Fin n,
      ∑ a : Fin n,
        K a ⟨(b.val + j.val) % n, Nat.mod_lt _ hn⟩ *
        K a ⟨(b.val + k.val) % n, Nat.mod_lt _ hn⟩ =
      ∑ a : Fin n, K a j * K a k := by
    intro b
    let shift : Fin n ≃ Fin n :=
      { toFun := fun a => ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩
        invFun := fun a => ⟨(a.val + n - b.val) % n, Nat.mod_lt _ hn⟩
        left_inv := fun a => by
          apply Fin.ext
          change ((a.val + b.val) % n + n - b.val) % n = a.val
          rw [add_comm a.val b.val]
          exact cyclicDist_add_mod hn b a.isLt
        right_inv := fun a => by
          apply Fin.ext
          change ((a.val + n - b.val) % n + b.val) % n = a.val
          rw [add_comm]
          exact add_cyclicDist_mod a b }
    symm
    refine Fintype.sum_equiv shift _ _ (fun a => ?_)
    have hK_shift : ∀ t : Fin n,
        K (shift a) ⟨(b.val + t.val) % n, Nat.mod_lt _ hn⟩ = K a t := by
      intro t
      rw [hcirc (shift a) _, hcirc a t]
      congr 1
      apply Fin.ext
      change cyclicDist n (shift a) ⟨(b.val + t.val) % n, Nat.mod_lt _ hn⟩ = cyclicDist n a t
      rw [cyclicDist_eq_ite, cyclicDist_eq_ite]
      dsimp only [shift, Equiv.coe_fn_mk]
      have ha := a.isLt; have hb := b.isLt; have ht := t.isLt
      have hmod1 : (a.val + b.val) % n = if a.val + b.val < n then a.val + b.val else a.val + b.val - n := by
        by_cases hab : a.val + b.val < n
        · simp only [hab, ↓reduceIte]; exact Nat.mod_eq_of_lt hab
        · simp only [hab, ↓reduceIte]
          have : a.val + b.val = (a.val + b.val - n) + n := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (b.val + t.val) % n = if b.val + t.val < n then b.val + t.val else b.val + t.val - n := by
        by_cases hbt : b.val + t.val < n
        · simp only [hbt, ↓reduceIte]; exact Nat.mod_eq_of_lt hbt
        · simp only [hbt, ↓reduceIte]
          have : b.val + t.val = (b.val + t.val - n) + n := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod1, hmod2]
      split_ifs <;> omega
    rw [hK_shift j, hK_shift k]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Corollary 9 (Realization inside the `n² × n` Shannon channel-inclusion dictionary):**
For every `n ≥ 4` and every `α ∈ (0, 1) \ {1/2}` (or `α = 1/2` when `n` is odd), the
`n² × n` channel-inclusion dictionary `dictMat (unifiedCircMat n α)` is nonnegative, has
linearly independent columns, has `gram = n • gram K`, shares identical least-squares
projection vectors with `K`, and violates Conjecture 1 on every column. -/
theorem cor9_dict_disproof (n : ℕ) (hn : 4 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα_ok : α ≠ 1 / 2 ∨ Odd n) :
    let K := unifiedCircMat n α
    let G := dictMat K
    NonnegMatrix G ∧
    HasIndepCols G ∧
    gram G = (n : ℝ) • gram K ∧
    (∀ (k : Fin n) (j : {j : Fin n // j ≠ k}),
      -((gram G)⁻¹ j.1 k) / (gram G)⁻¹ k k = -((gram K)⁻¹ j.1 k) / (gram K)⁻¹ k k) ∧
    ¬ SatisfiesConj1 G := by
  have hn0 : 0 < n := by omega
  intro K G
  have hKds : DoublyStochastic K := unifiedCircMat_doublyStochastic (by omega) (le_of_lt hα0) (le_of_lt hα1)
  have hKcirc : IsCirculant hn0 K := unifiedCircMat_isCirculant (by omega) α
  have hK_ind_fail : HasIndepCols K ∧ ¬ SatisfiesConj1 K := by
    rcases hα_ok with hne | hodd
    · obtain ⟨_, _, hG, _, hfail, _⟩ := theorem8_unified_circulant n hn hα0 hα1 hne
      exact ⟨hG, hfail⟩
    · by_cases hne : α = 1 / 2
      · have hn5 : 5 ≤ n := by obtain ⟨m, rfl⟩ := hodd; omega
        have hKeq : K = oddCirculantMat n := by
          ext i j
          simp only [K, unifiedCircMat, oddCirculantMat, oddMat, hne, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul]
          ring
        obtain ⟨_, _, _, hG, _, _, _, hfail⟩ := theorem6_odd_circulant n hn5 hodd
        rw [hKeq]
        exact ⟨hG, hfail⟩
      · obtain ⟨_, _, hG, _, hfail, _⟩ := theorem8_unified_circulant n hn hα0 hα1 hne
        exact ⟨hG, hfail⟩
  have hgram : gram G = (n : ℝ) • gram K := cor9_dict_gram hn0 K hKcirc
  obtain ⟨hGind, _, hproj, hiff⟩ :=
    gram_smul_invariance G K (Nat.cast_pos.mpr hn0) hgram hK_ind_fail.1
  have hnn : NonnegMatrix G := by
    intro r j
    dsimp [G, dictMat]
    rw [mul_shiftMat_pow_entry hn0]
    exact hKds.1 _ _
  have hfail : ¬ SatisfiesConj1 G := fun h => hK_ind_fail.2 (hiff.mp h)
  exact ⟨hnn, hGind, hgram, hproj, hfail⟩

end NonnegProj
