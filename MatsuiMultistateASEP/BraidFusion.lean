module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MatsuiMultistateASEP.FusedTL

@[expose] public section

namespace MatsuiMultistateASEP

open Finset Matrix

/-!
# Section 4: `U_q(sl_2)` Intertwiner Decomposition, Single-Path Braid Action, and Exact Braid-Fusion Identity

Defines the rectangular `m^2`-crossing Hecke braid operator `rectBraid` and its fused restriction
`fusedBraid`, proves the uniform all-`q > 0` multiplicity-free decomposition and endomorphism
dimension formula `Module.finrank ℝ (EndUq l q) = l + 1` (Lemma 4.1), upper-triangular fused basis
(Lemma 4.2), Single-Path Braid Action Lemma (Lemma 4.3), and the Exact Braid-Fusion Identity
(Theorem 2).
-/

/-! ### Rectangular Hecke braid operator `B_m` and fused restriction `B̂_m` -/

/-- Row-sweep operator `S_a = T_{l - a + m - 1} ... T_{l - a + 1} T_{l - a}` (0-based indices
`l - 1 - a + b` for `0 ≤ b < m`, rightmost `b = 0` acting first on kets). -/
noncomputable def sweepOp (l m a : ℕ) (q : ℝ) :
    Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ :=
  if h : m ≤ l ∧ a < m then
    (List.finRange m).foldl
      (fun acc b =>
        heckeT (2 * l) q
          ⟨l - 1 - a + b.val,
            ((Nat.sub_add_comm (Nat.lt_of_le_of_lt (Nat.zero_le a) (Nat.lt_of_lt_of_le h.2 h.1))).symm.trans
              (congrArg (· - 1) (Nat.two_mul l).symm)) ▸
              Nat.add_lt_add_of_le_of_lt (Nat.sub_le (l - 1) a) (Nat.lt_of_lt_of_le b.isLt h.1)⟩ * acc)
      1
  else 1

/-- Rectangular `m^2`-crossing Hecke braid operator `B_m = S_{m-1} ... S_1 S_0` (Eq. 1.12). -/
noncomputable def rectBraid (l m : ℕ) (q : ℝ) :
    Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ :=
  if m ≤ l then
    (List.finRange m).foldl (fun acc a => sweepOp l m a.val q * acc) 1
  else 1

/-- Fused rectangular Hecke braid operator `B̂_m = (Y^{(l)} ⊗ Y^{(l)}) B_m (Y^{(l)} ⊗ Y^{(l)})`
expressed in the fused two-site basis `TwoSite l`. -/
noncomputable def fusedBraid (l m : ℕ) (q : ℝ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  fusedMatEl l q (rectBraid l m q)

/-! ### `U_q(sl_2)` action on `SpinBasis M` and `TwoSiteVec l` (uniform for all `q > 0`) -/

/-- Two-site state vector space `V_{l/2} ⊗ V_{l/2} ≅ TwoSite l → ℝ`. -/
abbrev TwoSiteVec (l : ℕ) := TwoSite l → ℝ

/-- Spin-`z` weight `∑_{lo ≤ k < hi} (1 if bit=0 else -1)` on an index window `[lo, hi)`. -/
def spinZWeight {M : ℕ} (w : SpinBasis M) (lo hi : ℕ) : ℤ :=
  ∑ k : Fin M, if lo ≤ k.val ∧ k.val < hi then (if w k = true then (-1 : ℤ) else 1) else 0

/-- Iterated coproduct `Δ^{(M)}(S^-)` on `(ℝ^2)^{⊗ M}` (Eq. 2.5). -/
noncomputable def deltaSminus (M : ℕ) (q : ℝ) :
    Matrix (SpinBasis M) (SpinBasis M) ℝ :=
  Matrix.of fun w' w =>
    ∑ j : Fin M,
      if w' = Function.update w j true ∧ w j = false then
        (Real.sqrt q) ^ (spinZWeight w 0 j.val - spinZWeight w (j.val + 1) M)
      else 0

/-- Iterated coproduct `Δ^{(M)}(S^+) = (Δ^{(M)}(S^-))ᵀ` on `(ℝ^2)^{⊗ M}` (Eq. 2.5). -/
noncomputable def deltaSplus (M : ℕ) (q : ℝ) :
    Matrix (SpinBasis M) (SpinBasis M) ℝ :=
  (deltaSminus M q)ᵀ

/-- Concrete raising matrix `E_mat` representing `Δ^{(2l)}(S^+)` on `TwoSite l`. -/
noncomputable def E_mat (l : ℕ) (q : ℝ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  Matrix.of fun pL pR =>
    (if pL.1.val + 1 = pR.1.val ∧ pL.2 = pR.2 then
      (Real.sqrt q) ^ (-((l : ℤ) - 2 * pR.2.val)) * qIntNat q pR.1.val
    else 0) +
    (if pL.1 = pR.1 ∧ pL.2.val + 1 = pR.2.val then
      (Real.sqrt q) ^ ((l : ℤ) - 2 * pR.1.val) * qIntNat q pR.2.val
    else 0)

/-- Concrete lowering matrix `F_mat` representing `Δ^{(2l)}(S^-)` on `TwoSite l`. -/
noncomputable def F_mat (l : ℕ) (q : ℝ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  Matrix.of fun pL pR =>
    (if pL.1.val = pR.1.val + 1 ∧ pL.2 = pR.2 then
      (Real.sqrt q) ^ (-((l : ℤ) - 2 * pR.2.val)) * qIntNat q (l - pR.1.val)
    else 0) +
    (if pL.1 = pR.1 ∧ pL.2.val = pR.2.val + 1 then
      (Real.sqrt q) ^ ((l : ℤ) - 2 * pR.1.val) * qIntNat q (l - pR.2.val)
    else 0)

/-- Raising operator `E = Δ^{(2l)}(S^+)` as an endomorphism of `TwoSiteVec l`. -/
noncomputable def E_op (l : ℕ) (q : ℝ) : Module.End ℝ (TwoSiteVec l) :=
  Matrix.toLin' (E_mat l q)

/-- Lowering operator `F = Δ^{(2l)}(S^-)` as an endomorphism of `TwoSiteVec l`. -/
noncomputable def F_op (l : ℕ) (q : ℝ) : Module.End ℝ (TwoSiteVec l) :=
  Matrix.toLin' (F_mat l q)

/-- The `U_q(sl_2)` intertwiner algebra `End_{U_q(sl_2)}(V_{l/2} ⊗ V_{l/2})` as a submodule
of `Module.End ℝ (TwoSiteVec l)` (valid uniformly for all `q > 0`, including `q = 1`). -/
noncomputable def EndUq (l : ℕ) (q : ℝ) : Submodule ℝ (Module.End ℝ (TwoSiteVec l)) where
  carrier := {T | T * E_op l q = E_op l q * T ∧ T * F_op l q = F_op l q * T}
  zero_mem' := by simp
  add_mem' := by
    rintro T₁ T₂ ⟨h1E, h1F⟩ ⟨h2E, h2F⟩
    exact ⟨by simp [add_mul, mul_add, h1E, h2E], by simp [add_mul, mul_add, h1F, h2F]⟩
  smul_mem' := by
    rintro a T ⟨hE, hF⟩
    exact ⟨by simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hE],
      by simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hF]⟩

/-! ### `U_q(sl_2)` invariance of `eOp`, `heckeT`, `diamondOp`, and `rectBraid` -/

private theorem spinZWeight_eq_of_agree {M : ℕ} (w₁ w₂ : SpinBasis M) (lo hi : ℕ)
    (h : ∀ k : Fin M, lo ≤ k.val → k.val < hi → w₁ k = w₂ k) :
    spinZWeight w₁ lo hi = spinZWeight w₂ lo hi := by
  unfold spinZWeight
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : lo ≤ k.val ∧ k.val < hi
  · rw [ite_eq_left hk, ite_eq_left hk, h k hk.1 hk.2]
  · rw [ite_eq_right hk, ite_eq_right hk]

private theorem spinZWeight_pair_zero {M : ℕ} (w₁ w₂ : SpinBasis M) (p : Fin (M - 1))
    (lo hi : ℕ) (hlo : lo ≤ p.val) (hhi : p.val + 1 < hi)
    (h1 : w₁ ⟨p.val, by omega⟩ ≠ w₁ ⟨p.val + 1, by omega⟩)
    (h2 : w₂ ⟨p.val, by omega⟩ ≠ w₂ ⟨p.val + 1, by omega⟩)
    (hout : ∀ k : Fin M, lo ≤ k.val → k.val < hi →
      k ≠ ⟨p.val, by omega⟩ → k ≠ ⟨p.val + 1, by omega⟩ → w₁ k = w₂ k) :
    spinZWeight w₁ lo hi = spinZWeight w₂ lo hi := by
  unfold spinZWeight
  let p0 : Fin M := ⟨p.val, by omega⟩
  let p1 : Fin M := ⟨p.val + 1, by omega⟩
  have hp01 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  have hsplit : ∀ w : SpinBasis M,
      ∑ k : Fin M, (if lo ≤ k.val ∧ k.val < hi then (if w k = true then (-1 : ℤ) else 1) else 0) =
        (if w p0 = true then (-1 : ℤ) else 1) + (if w p1 = true then (-1 : ℤ) else 1) +
          ∑ k ∈ (Finset.univ.erase p0).erase p1,
            if lo ≤ k.val ∧ k.val < hi then (if w k = true then (-1 : ℤ) else 1) else 0 := by
    intro w
    have hmem0 : p0 ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ p0
    have hmem1 : p1 ∈ (Finset.univ : Finset (Fin M)).erase p0 :=
      Finset.mem_erase.mpr ⟨hp01.symm, Finset.mem_univ p1⟩
    rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem1]
    have hc0 : lo ≤ p0.val ∧ p0.val < hi := ⟨hlo, by dsimp [p0]; omega⟩
    have hc1 : lo ≤ p1.val ∧ p1.val < hi := ⟨by dsimp [p1]; omega, hhi⟩
    rw [ite_eq_left hc0, ite_eq_left hc1]
    ring
  rw [hsplit w₁, hsplit w₂]
  have hp_zero : ∀ w : SpinBasis M, w p0 ≠ w p1 →
      (if w p0 = true then (-1 : ℤ) else 1) + (if w p1 = true then (-1 : ℤ) else 1) = 0 := by
    intro w hne
    cases ha : w p0 <;> cases hb : w p1 <;> simp [ha, hb] at hne ⊢
  rw [hp_zero w₁ h1, hp_zero w₂ h2]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : k ≠ p1 := (Finset.mem_erase.mp hk).1
  have hk0 : k ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  by_cases hwin : lo ≤ k.val ∧ k.val < hi
  · rw [ite_eq_left hwin, ite_eq_left hwin, hout k hwin.1 hwin.2 hk0 hk1]
  · rw [ite_eq_right hwin, ite_eq_right hwin]

private theorem psiVec_ne_zero_imp {q : ℝ} {a b : Bool} (h : psiVec q a b ≠ 0) : a ≠ b := by
  cases a <;> cases b <;> simp [psiVec] at h ⊢

private theorem eOp_comm_deltaSminus (M : ℕ) {q : ℝ} (hq : 0 < q) (p : Fin (M - 1)) :
    eOp M q p * deltaSminus M q = deltaSminus M q * eOp M q p := by
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hsq_ne : Real.sqrt q ≠ 0 := ne_of_gt hsq_pos
  let p0 : Fin M := ⟨p.val, by omega⟩
  let p1 : Fin M := ⟨p.val + 1, by omega⟩
  have hp01 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  ext w' w
  simp only [Matrix.mul_apply, deltaSminus, Matrix.of_apply]
  -- Swap the sum over u and the sum over j on both sides
  have hL :
      ∑ u : SpinBasis M, eOp M q p w' u *
          (∑ j : Fin M,
            if u = Function.update w j true ∧ w j = false then
              (Real.sqrt q) ^ (spinZWeight w 0 j.val - spinZWeight w (j.val + 1) M)
            else 0) =
        ∑ j : Fin M,
          if w j = false then
            eOp M q p w' (Function.update w j true) *
              (Real.sqrt q) ^ (spinZWeight w 0 j.val - spinZWeight w (j.val + 1) M)
          else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hwj : w j = false
    · rw [ite_eq_left hwj]
      trans ∑ u : SpinBasis M,
          if u = Function.update w j true then
            eOp M q p w' u * (Real.sqrt q) ^ (spinZWeight w 0 j.val - spinZWeight w (j.val + 1) M)
          else 0
      · apply Finset.sum_congr rfl
        intro u _
        simp [hwj, mul_ite]
      · simp
    · rw [ite_eq_right hwj]
      apply Finset.sum_eq_zero
      intro u _
      simp [hwj]
  have hR :
      ∑ u : SpinBasis M,
          (∑ j : Fin M,
            if w' = Function.update u j true ∧ u j = false then
              (Real.sqrt q) ^ (spinZWeight u 0 j.val - spinZWeight u (j.val + 1) M)
            else 0) * eOp M q p u w =
        ∑ j : Fin M,
          if w' j = true then
            (Real.sqrt q) ^ (spinZWeight w' 0 j.val - spinZWeight w' (j.val + 1) M) *
              eOp M q p (Function.update w' j false) w
          else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hw'j : w' j = true
    · rw [ite_eq_left hw'j]
      trans ∑ u : SpinBasis M,
          if u = Function.update w' j false then
            (Real.sqrt q) ^ (spinZWeight w' 0 j.val - spinZWeight w' (j.val + 1) M) * eOp M q p u w
          else 0
      · apply Finset.sum_congr rfl
        intro u _
        have hiff : (w' = Function.update u j true ∧ u j = false) ↔ u = Function.update w' j false := by
          constructor
          · rintro ⟨h1, h2⟩
            ext k
            by_cases hkj : k = j
            · subst hkj; simp [h2]
            · have := congrFun h1 k; simp [hkj] at this; rw [Function.update_of_ne hkj]; exact this.symm
          · rintro rfl
            refine ⟨?_, by simp⟩
            ext k
            by_cases hkj : k = j
            · subst hkj; simp [hw'j]
            · simp [hkj]
        by_cases hu : u = Function.update w' j false
        · rw [ite_eq_left (hiff.mpr hu), ite_eq_left hu]
          subst hu
          have hz1 : spinZWeight (Function.update w' j false) 0 j.val = spinZWeight w' 0 j.val :=
            spinZWeight_eq_of_agree _ _ _ _ (fun k _ hk => by
              have hne : k ≠ j := fun h => by subst h; omega
              simp [hne])
          have hz2 : spinZWeight (Function.update w' j false) (j.val + 1) M =
              spinZWeight w' (j.val + 1) M :=
            spinZWeight_eq_of_agree _ _ _ _ (fun k hk _ => by
              have hne : k ≠ j := fun h => by subst h; omega
              simp [hne])
          rw [hz1, hz2]
        · rw [ite_eq_right (mt hiff.mp hu), ite_eq_right hu, zero_mul]
      · simp
    · rw [ite_eq_right hw'j]
      apply Finset.sum_eq_zero
      intro u _
      have hnot : ¬ (w' = Function.update u j true ∧ u j = false) := by
        rintro ⟨h1, _⟩
        have := congrFun h1 j
        simp at this
        exact hw'j this
      rw [ite_eq_right hnot, zero_mul]
  rw [hL, hR]
  -- Split the j-sum into {p0, p1} vs univ \ {p0, p1}
  have hsplit_sum : ∀ f : Fin M → ℝ,
      ∑ j : Fin M, f j = (f p0 + f p1) + ∑ j ∈ (Finset.univ.erase p0).erase p1, f j := by
    intro f
    have h0 : p0 ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ p0
    have h1 : p1 ∈ (Finset.univ : Finset (Fin M)).erase p0 :=
      Finset.mem_erase.mpr ⟨hp01.symm, Finset.mem_univ p1⟩
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
    ring
  rw [hsplit_sum, hsplit_sum]
  congr 1
  · -- Inner 2-qubit bond {p0, p1}: both LHS and RHS vanish identically!
    have hL0 :
        (if w p0 = false then
          eOp M q p w' (Function.update w p0 true) *
            (Real.sqrt q) ^ (spinZWeight w 0 p0.val - spinZWeight w (p0.val + 1) M)
        else 0) +
        (if w p1 = false then
          eOp M q p w' (Function.update w p1 true) *
            (Real.sqrt q) ^ (spinZWeight w 0 p1.val - spinZWeight w (p1.val + 1) M)
        else 0) = 0 := by
      -- Pull out outer agreement condition
      by_cases hout : ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = w k
      · have hagree0 : ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = Function.update w p0 true k := by
          intro k h1 h2; rw [Function.update_of_ne h1, hout k h1 h2]
        have hagree1 : ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = Function.update w p1 true k := by
          intro k h1 h2; rw [Function.update_of_ne h2, hout k h1 h2]
        have hzw_rel :
            spinZWeight w 0 p1.val - spinZWeight w (p1.val + 1) M =
              (spinZWeight w 0 p0.val - spinZWeight w (p0.val + 1) M) +
                (if w p0 = true then (-1 : ℤ) else 1) + (if w p1 = true then (-1 : ℤ) else 1) := by
          unfold spinZWeight
          have hA :
              ∑ k : Fin M, (if 0 ≤ k.val ∧ k.val < p1.val then (if w k = true then (-1 : ℤ) else 1) else 0) =
                (∑ k : Fin M, if 0 ≤ k.val ∧ k.val < p0.val then (if w k = true then (-1 : ℤ) else 1) else 0) +
                (if w p0 = true then (-1 : ℤ) else 1) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
            have hc1 : 0 ≤ p0.val ∧ p0.val < p1.val := ⟨Nat.zero_le _, by dsimp [p0, p1]; omega⟩
            have hc2 : ¬ (0 ≤ p0.val ∧ p0.val < p0.val) := by omega
            rw [ite_eq_left hc1, ite_eq_right hc2, zero_add]
            have hrest :
                ∑ k ∈ Finset.univ.erase p0,
                    (if 0 ≤ k.val ∧ k.val < p1.val then (if w k = true then (-1 : ℤ) else 1) else 0) =
                  ∑ k ∈ Finset.univ.erase p0,
                    (if 0 ≤ k.val ∧ k.val < p0.val then (if w k = true then (-1 : ℤ) else 1) else 0) := by
              apply Finset.sum_congr rfl
              intro k hk
              have hne : k.val ≠ p0.val := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
              have hiff : (0 ≤ k.val ∧ k.val < p1.val) ↔ (0 ≤ k.val ∧ k.val < p0.val) := by
                dsimp [p0, p1] at hne ⊢; omega
              rw [if_congr hiff rfl rfl]
            rw [hrest]; ring
          have hB :
              ∑ k : Fin M, (if p0.val + 1 ≤ k.val ∧ k.val < M then (if w k = true then (-1 : ℤ) else 1) else 0) =
                (∑ k : Fin M, if p1.val + 1 ≤ k.val ∧ k.val < M then (if w k = true then (-1 : ℤ) else 1) else 0) +
                (if w p1 = true then (-1 : ℤ) else 1) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p1),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ p1)]
            have hc1 : p0.val + 1 ≤ p1.val ∧ p1.val < M := ⟨by dsimp [p0, p1]; omega, p1.isLt⟩
            have hc2 : ¬ (p1.val + 1 ≤ p1.val ∧ p1.val < M) := by omega
            rw [ite_eq_left hc1, ite_eq_right hc2, zero_add]
            have hrest :
                ∑ k ∈ Finset.univ.erase p1,
                    (if p0.val + 1 ≤ k.val ∧ k.val < M then (if w k = true then (-1 : ℤ) else 1) else 0) =
                  ∑ k ∈ Finset.univ.erase p1,
                    (if p1.val + 1 ≤ k.val ∧ k.val < M then (if w k = true then (-1 : ℤ) else 1) else 0) := by
              apply Finset.sum_congr rfl
              intro k hk
              have hne : k.val ≠ p1.val := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
              have hiff : (p0.val + 1 ≤ k.val ∧ k.val < M) ↔ (p1.val + 1 ≤ k.val ∧ k.val < M) := by
                dsimp [p0, p1] at hne ⊢; omega
              rw [if_congr hiff rfl rfl]
            rw [hrest]; ring
          linarith
        unfold eOp ePair twoSiteOp
        simp only [Matrix.of_apply]
        change (if w p0 = false then
            (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = Function.update w p0 true k then
              psiVec q (w' p0) (w' p1) *
                psiVec q (Function.update w p0 true p0) (Function.update w p0 true p1)
            else 0) * (Real.sqrt q) ^ (spinZWeight w 0 p0.val - spinZWeight w (p0.val + 1) M)
          else 0) +
          (if w p1 = false then
            (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = Function.update w p1 true k then
              psiVec q (w' p0) (w' p1) *
                psiVec q (Function.update w p1 true p0) (Function.update w p1 true p1)
            else 0) * (Real.sqrt q) ^ (spinZWeight w 0 p1.val - spinZWeight w (p1.val + 1) M)
          else 0) = 0
        rw [ite_eq_left hagree0, ite_eq_left hagree1, Function.update_self, Function.update_of_ne hp01.symm,
          Function.update_self, Function.update_of_ne hp01, hzw_rel]
        cases h0 : w p0 <;> cases h1 : w p1 <;>
          simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, psiVec, mul_zero, zero_mul,
            add_zero]
        -- Only (false, false) survives:
        rw [show (spinZWeight w 0 p0.val - spinZWeight w (p0.val + 1) M) + 1 + 1 =
            (spinZWeight w 0 p0.val - spinZWeight w (p0.val + 1) M) + 2 by ring,
          zpow_add₀ hsq_ne, zpow_two]
        have : (Real.sqrt q)⁻¹ * (Real.sqrt q * Real.sqrt q) = Real.sqrt q := by
          field_simp
        calc
          psiVec q (w' p0) (w' p1) * -Real.sqrt q *
              (Real.sqrt q) ^ (spinZWeight w 0 p0.val - spinZWeight w (p0.val + 1) M) +
            psiVec q (w' p0) (w' p1) * (Real.sqrt q)⁻¹ *
              ((Real.sqrt q) ^ (spinZWeight w 0 p0.val - spinZWeight w (p0.val + 1) M) *
                (Real.sqrt q * Real.sqrt q))
              = psiVec q (w' p0) (w' p1) *
                  (Real.sqrt q) ^ (spinZWeight w 0 p0.val - spinZWeight w (p0.val + 1) M) *
                  (-Real.sqrt q + (Real.sqrt q)⁻¹ * (Real.sqrt q * Real.sqrt q)) := by ring
          _ = 0 := by rw [this]; ring
      · have hnot0 : ¬ ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = Function.update w p0 true k := by
          intro h; apply hout; intro k h1 h2; simpa [Function.update_of_ne h1] using h k h1 h2
        have hnot1 : ¬ ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = Function.update w p1 true k := by
          intro h; apply hout; intro k h1 h2; simpa [Function.update_of_ne h2] using h k h1 h2
        unfold eOp ePair twoSiteOp
        simp only [Matrix.of_apply]
        change (if w p0 = false then
            (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = Function.update w p0 true k then _ else 0) * _
          else 0) +
          (if w p1 = false then
            (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = Function.update w p1 true k then _ else 0) * _
          else 0) = 0
        rw [ite_eq_right hnot0, ite_eq_right hnot1]
        simp
    have hR0 :
        (if w' p0 = true then
          (Real.sqrt q) ^ (spinZWeight w' 0 p0.val - spinZWeight w' (p0.val + 1) M) *
            eOp M q p (Function.update w' p0 false) w
        else 0) +
        (if w' p1 = true then
          (Real.sqrt q) ^ (spinZWeight w' 0 p1.val - spinZWeight w' (p1.val + 1) M) *
            eOp M q p (Function.update w' p1 false) w
        else 0) = 0 := by
      by_cases hout : ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = w k
      · have hagree0 : ∀ k : Fin M, k ≠ p0 → k ≠ p1 → Function.update w' p0 false k = w k := by
          intro k h1 h2; rw [Function.update_of_ne h1, hout k h1 h2]
        have hagree1 : ∀ k : Fin M, k ≠ p0 → k ≠ p1 → Function.update w' p1 false k = w k := by
          intro k h1 h2; rw [Function.update_of_ne h2, hout k h1 h2]
        have hzw_rel :
            spinZWeight w' 0 p1.val - spinZWeight w' (p1.val + 1) M =
              (spinZWeight w' 0 p0.val - spinZWeight w' (p0.val + 1) M) +
                (if w' p0 = true then (-1 : ℤ) else 1) + (if w' p1 = true then (-1 : ℤ) else 1) := by
          unfold spinZWeight
          have hA :
              ∑ k : Fin M, (if 0 ≤ k.val ∧ k.val < p1.val then (if w' k = true then (-1 : ℤ) else 1) else 0) =
                (∑ k : Fin M, if 0 ≤ k.val ∧ k.val < p0.val then (if w' k = true then (-1 : ℤ) else 1) else 0) +
                (if w' p0 = true then (-1 : ℤ) else 1) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
            have hc1 : 0 ≤ p0.val ∧ p0.val < p1.val := ⟨Nat.zero_le _, by dsimp [p0, p1]; omega⟩
            have hc2 : ¬ (0 ≤ p0.val ∧ p0.val < p0.val) := by omega
            rw [ite_eq_left hc1, ite_eq_right hc2, zero_add]
            have hrest :
                ∑ k ∈ Finset.univ.erase p0,
                    (if 0 ≤ k.val ∧ k.val < p1.val then (if w' k = true then (-1 : ℤ) else 1) else 0) =
                  ∑ k ∈ Finset.univ.erase p0,
                    (if 0 ≤ k.val ∧ k.val < p0.val then (if w' k = true then (-1 : ℤ) else 1) else 0) := by
              apply Finset.sum_congr rfl
              intro k hk
              have hne : k.val ≠ p0.val := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
              have hiff : (0 ≤ k.val ∧ k.val < p1.val) ↔ (0 ≤ k.val ∧ k.val < p0.val) := by
                dsimp [p0, p1] at hne ⊢; omega
              rw [if_congr hiff rfl rfl]
            rw [hrest]; ring
          have hB :
              ∑ k : Fin M, (if p0.val + 1 ≤ k.val ∧ k.val < M then (if w' k = true then (-1 : ℤ) else 1) else 0) =
                (∑ k : Fin M, if p1.val + 1 ≤ k.val ∧ k.val < M then (if w' k = true then (-1 : ℤ) else 1) else 0) +
                (if w' p1 = true then (-1 : ℤ) else 1) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p1),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ p1)]
            have hc1 : p0.val + 1 ≤ p1.val ∧ p1.val < M := ⟨by dsimp [p0, p1]; omega, p1.isLt⟩
            have hc2 : ¬ (p1.val + 1 ≤ p1.val ∧ p1.val < M) := by omega
            rw [ite_eq_left hc1, ite_eq_right hc2, zero_add]
            have hrest :
                ∑ k ∈ Finset.univ.erase p1,
                    (if p0.val + 1 ≤ k.val ∧ k.val < M then (if w' k = true then (-1 : ℤ) else 1) else 0) =
                  ∑ k ∈ Finset.univ.erase p1,
                    (if p1.val + 1 ≤ k.val ∧ k.val < M then (if w' k = true then (-1 : ℤ) else 1) else 0) := by
              apply Finset.sum_congr rfl
              intro k hk
              have hne : k.val ≠ p1.val := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
              have hiff : (p0.val + 1 ≤ k.val ∧ k.val < M) ↔ (p1.val + 1 ≤ k.val ∧ k.val < M) := by
                dsimp [p0, p1] at hne ⊢; omega
              rw [if_congr hiff rfl rfl]
            rw [hrest]; ring
          linarith
        unfold eOp ePair twoSiteOp
        simp only [Matrix.of_apply]
        change (if w' p0 = true then
            (Real.sqrt q) ^ (spinZWeight w' 0 p0.val - spinZWeight w' (p0.val + 1) M) *
              (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → Function.update w' p0 false k = w k then
                psiVec q (Function.update w' p0 false p0) (Function.update w' p0 false p1) *
                  psiVec q (w p0) (w p1)
              else 0)
          else 0) +
          (if w' p1 = true then
            (Real.sqrt q) ^ (spinZWeight w' 0 p1.val - spinZWeight w' (p1.val + 1) M) *
              (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → Function.update w' p1 false k = w k then
                psiVec q (Function.update w' p1 false p0) (Function.update w' p1 false p1) *
                  psiVec q (w p0) (w p1)
              else 0)
          else 0) = 0
        rw [ite_eq_left hagree0, ite_eq_left hagree1, Function.update_self, Function.update_of_ne hp01.symm,
          Function.update_self, Function.update_of_ne hp01, hzw_rel]
        cases h0 : w' p0 <;> cases h1 : w' p1 <;>
          simp only [Bool.false_eq_true, ↓reduceIte, psiVec, mul_zero, zero_mul, add_zero]
        -- Only (true, true) survives:
        rw [show (spinZWeight w' 0 p0.val - spinZWeight w' (p0.val + 1) M) + -1 + -1 =
            (spinZWeight w' 0 p0.val - spinZWeight w' (p0.val + 1) M) + (-2) by ring,
          zpow_add₀ hsq_ne, zpow_neg, zpow_two]
        have : (Real.sqrt q * Real.sqrt q)⁻¹ * (-Real.sqrt q) = -(Real.sqrt q)⁻¹ := by
          field_simp
        calc
          (Real.sqrt q) ^ (spinZWeight w' 0 p0.val - spinZWeight w' (p0.val + 1) M) *
              ((Real.sqrt q)⁻¹ * psiVec q (w p0) (w p1)) +
            (Real.sqrt q) ^ (spinZWeight w' 0 p0.val - spinZWeight w' (p0.val + 1) M) *
              (Real.sqrt q * Real.sqrt q)⁻¹ * (-Real.sqrt q * psiVec q (w p0) (w p1))
              = (Real.sqrt q) ^ (spinZWeight w' 0 p0.val - spinZWeight w' (p0.val + 1) M) *
                  psiVec q (w p0) (w p1) *
                  ((Real.sqrt q)⁻¹ + (Real.sqrt q * Real.sqrt q)⁻¹ * (-Real.sqrt q)) := by ring
          _ = 0 := by rw [this]; ring
      · have hnot0 : ¬ ∀ k : Fin M, k ≠ p0 → k ≠ p1 → Function.update w' p0 false k = w k := by
          intro h; apply hout; intro k h1 h2; simpa [Function.update_of_ne h1] using h k h1 h2
        have hnot1 : ¬ ∀ k : Fin M, k ≠ p0 → k ≠ p1 → Function.update w' p1 false k = w k := by
          intro h; apply hout; intro k h1 h2; simpa [Function.update_of_ne h2] using h k h1 h2
        unfold eOp ePair twoSiteOp
        simp only [Matrix.of_apply]
        change (if w' p0 = true then
            _ * (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → Function.update w' p0 false k = w k then _ else 0)
          else 0) +
          (if w' p1 = true then
            _ * (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → Function.update w' p1 false k = w k then _ else 0)
          else 0) = 0
        rw [ite_eq_right hnot0, ite_eq_right hnot1]
        simp
    rw [hL0, hR0]
  · -- Outer j ∉ {p0, p1}: eOp commutes with flipping bit j
    apply Finset.sum_congr rfl
    intro j hj
    have hjp1 : j ≠ p1 := (Finset.mem_erase.mp hj).1
    have hjp0 : j ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    unfold eOp ePair twoSiteOp
    simp only [Matrix.of_apply]
    change (if w j = false then
        (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = Function.update w j true k then
          psiVec q (w' p0) (w' p1) *
            psiVec q (Function.update w j true p0) (Function.update w j true p1)
        else 0) * (Real.sqrt q) ^ (spinZWeight w 0 j.val - spinZWeight w (j.val + 1) M)
      else 0) =
      (if w' j = true then
        (Real.sqrt q) ^ (spinZWeight w' 0 j.val - spinZWeight w' (j.val + 1) M) *
          (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → Function.update w' j false k = w k then
            psiVec q (Function.update w' j false p0) (Function.update w' j false p1) *
              psiVec q (w p0) (w p1)
          else 0)
      else 0)
    rw [Function.update_of_ne hjp0.symm, Function.update_of_ne hjp1.symm,
      Function.update_of_ne hjp0.symm, Function.update_of_ne hjp1.symm]
    by_cases hcond : w j = false ∧ w' j = true ∧
        ∀ k : Fin M, k ≠ p0 → k ≠ p1 → k ≠ j → w' k = w k
    · rcases hcond with ⟨hwj, hw'j, hout⟩
      have h1 : ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = Function.update w j true k := by
        intro k h1 h2
        by_cases hkj : k = j
        · subst hkj; simp [hw'j]
        · rw [Function.update_of_ne hkj, hout k h1 h2 hkj]
      have h2 : ∀ k : Fin M, k ≠ p0 → k ≠ p1 → Function.update w' j false k = w k := by
        intro k h1 h2
        by_cases hkj : k = j
        · subst hkj; simp [hwj]
        · rw [Function.update_of_ne hkj, hout k h1 h2 hkj]
      rw [ite_eq_left hwj, ite_eq_left h1, ite_eq_left hw'j, ite_eq_left h2]
      by_cases hpsi : psiVec q (w' p0) (w' p1) * psiVec q (w p0) (w p1) = 0
      · rw [hpsi, zero_mul, mul_zero]
      · have hne1 : w' p0 ≠ w' p1 := psiVec_ne_zero_imp (left_ne_zero_of_mul hpsi)
        have hne2 : w p0 ≠ w p1 := psiVec_ne_zero_imp (right_ne_zero_of_mul hpsi)
        have hne0 : j.val ≠ p.val := fun h => hjp0 (Fin.ext h)
        have hne1' : j.val ≠ p.val + 1 := fun h => hjp1 (Fin.ext h)
        have hzw1 : spinZWeight w 0 j.val = spinZWeight w' 0 j.val := by
          by_cases hlt : j.val < p.val
          · exact spinZWeight_eq_of_agree _ _ _ _ (fun k _ hk => (hout k (by
              intro heq; subst heq; dsimp [p0] at hk; omega) (by
              intro heq; subst heq; dsimp [p1] at hk; omega) (by
              intro heq; subst heq; omega)).symm)
          · have hgt : p.val + 1 < j.val := by omega
            exact spinZWeight_pair_zero w w' p 0 j.val (Nat.zero_le _) hgt hne2 hne1
              (fun k _ hk hk0 hk1 => (hout k hk0 hk1 (by intro heq; subst heq; omega)).symm)
        have hzw2 : spinZWeight w (j.val + 1) M = spinZWeight w' (j.val + 1) M := by
          by_cases hlt : j.val < p.val
          · exact spinZWeight_pair_zero w w' p (j.val + 1) M (by omega) (by omega) hne2 hne1
              (fun k hk _ hk0 hk1 => (hout k hk0 hk1 (by intro heq; subst heq; omega)).symm)
          · exact spinZWeight_eq_of_agree _ _ _ _ (fun k hk _ => (hout k (by
              intro heq; subst heq; dsimp [p0] at hk; omega) (by
              intro heq; subst heq; dsimp [p1] at hk; omega) (by
              intro heq; subst heq; omega)).symm)
        rw [hzw1, hzw2, mul_comm]
    · -- At least one of w j = false, w' j = true, hout fails -> both sides are 0!
      have hL_zero :
          (if w j = false then
            (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = Function.update w j true k then
              psiVec q (w' p0) (w' p1) * psiVec q (w p0) (w p1)
            else 0) * (Real.sqrt q) ^ (spinZWeight w 0 j.val - spinZWeight w (j.val + 1) M)
          else 0) = 0 := by
        split_ifs with h1 h2
        · exfalso; apply hcond
          refine ⟨h1, ?_, ?_⟩
          · have := h2 j hjp0 hjp1; simpa using this
          · intro k hk0 hk1 hkj; have := h2 k hk0 hk1; simpa [hkj] using this
        · simp
        · rfl
      have hR_zero :
          (if w' j = true then
            (Real.sqrt q) ^ (spinZWeight w' 0 j.val - spinZWeight w' (j.val + 1) M) *
              (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → Function.update w' j false k = w k then
                psiVec q (w' p0) (w' p1) * psiVec q (w p0) (w p1)
              else 0)
          else 0) = 0 := by
        split_ifs with h1 h2
        · exfalso; apply hcond
          refine ⟨?_, h1, ?_⟩
          · have := h2 j hjp0 hjp1; simpa using this.symm
          · intro k hk0 hk1 hkj; have := h2 k hk0 hk1; simpa [hkj] using this
        · simp
        · rfl
      rw [hL_zero, hR_zero]

private theorem eOp_transpose (M : ℕ) (q : ℝ) (p : Fin (M - 1)) : (eOp M q p)ᵀ = eOp M q p := by
  ext w' w
  simp only [Matrix.transpose_apply, eOp, ePair, twoSiteOp, Matrix.of_apply]
  have hsymm :
      (∀ k : Fin M, k ≠ ⟨p.val, by omega⟩ → k ≠ ⟨p.val + 1, by omega⟩ → w k = w' k) ↔
      (∀ k : Fin M, k ≠ ⟨p.val, by omega⟩ → k ≠ ⟨p.val + 1, by omega⟩ → w' k = w k) :=
    ⟨fun h k h1 h2 => (h k h1 h2).symm, fun h k h1 h2 => (h k h1 h2).symm⟩
  by_cases h : ∀ k : Fin M, k ≠ ⟨p.val, by omega⟩ → k ≠ ⟨p.val + 1, by omega⟩ → w' k = w k
  · rw [ite_eq_left (hsymm.mpr h), ite_eq_left h, mul_comm]
  · rw [ite_eq_right (mt hsymm.mp h), ite_eq_right h]

private theorem eOp_comm_deltaSplus (M : ℕ) {q : ℝ} (hq : 0 < q) (p : Fin (M - 1)) :
    eOp M q p * deltaSplus M q = deltaSplus M q * eOp M q p := by
  unfold deltaSplus
  have h := congrArg Matrix.transpose (eOp_comm_deltaSminus M hq p)
  simp only [Matrix.transpose_mul, eOp_transpose] at h
  exact h.symm

private theorem heckeT_comm_deltaSminus (M : ℕ) {q : ℝ} (hq : 0 < q) (p : Fin (M - 1)) :
    heckeT M q p * deltaSminus M q = deltaSminus M q * heckeT M q p := by
  unfold heckeT
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    eOp_comm_deltaSminus M hq p]

private theorem heckeT_comm_deltaSplus (M : ℕ) {q : ℝ} (hq : 0 < q) (p : Fin (M - 1)) :
    heckeT M q p * deltaSplus M q = deltaSplus M q * heckeT M q p := by
  unfold heckeT
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    eOp_comm_deltaSplus M hq p]

private theorem foldr_comm {α β : Type*} [Monoid α] (xs : List β) (f : β → α) (Y : α)
    (h : ∀ b ∈ xs, f b * Y = Y * f b) :
    xs.foldr (fun b acc => f b * acc) 1 * Y = Y * xs.foldr (fun b acc => f b * acc) 1 := by
  induction xs with
  | nil => simp
  | cons b tl ih =>
    simp only [List.foldr_cons, mul_assoc]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem b hx)), ← mul_assoc, h b List.mem_cons_self,
      mul_assoc]

private theorem foldl_comm {α β : Type*} [Monoid α] (xs : List β) (f : β → α) (Y : α)
    (h : ∀ b ∈ xs, f b * Y = Y * f b) :
    xs.foldl (fun acc b => f b * acc) 1 * Y = Y * xs.foldl (fun acc b => f b * acc) 1 := by
  have hgen : ∀ (A : α), A * Y = Y * A →
      xs.foldl (fun acc b => f b * acc) A * Y = Y * xs.foldl (fun acc b => f b * acc) A := by
    induction xs with
    | nil => intro A hA; exact hA
    | cons b tl ih =>
      intro A hA
      simp only [List.foldl_cons]
      apply ih (fun x hx => h x (List.mem_cons_of_mem b hx))
      rw [mul_assoc, hA, ← mul_assoc, h b List.mem_cons_self, mul_assoc]
  exact hgen 1 (by simp)

private theorem diamondOp_comm_delta (l r : ℕ) {q : ℝ} (hq : 0 < q) :
    diamondOp l r q * deltaSminus (2 * l) q = deltaSminus (2 * l) q * diamondOp l r q ∧
    diamondOp l r q * deltaSplus (2 * l) q = deltaSplus (2 * l) q * diamondOp l r q := by
  have hlayer : ∀ d,
      layerA l q d * deltaSminus (2 * l) q = deltaSminus (2 * l) q * layerA l q d ∧
      layerA l q d * deltaSplus (2 * l) q = deltaSplus (2 * l) q * layerA l q d := by
    intro d
    unfold layerA
    split_ifs with hdl
    · exact ⟨foldr_comm _ _ _ (fun k _ => eOp_comm_deltaSminus (2 * l) hq _),
        foldr_comm _ _ _ (fun k _ => eOp_comm_deltaSplus (2 * l) hq _)⟩
    · simp
  unfold diamondOp
  split_ifs with hr0
  · simp
  · have hH1 : diamondHalf l r q * deltaSminus (2 * l) q =
        deltaSminus (2 * l) q * diamondHalf l r q :=
      foldr_comm _ _ _ (fun d _ => (hlayer d).1)
    have hH2 : diamondHalf l r q * deltaSplus (2 * l) q =
        deltaSplus (2 * l) q * diamondHalf l r q :=
      foldr_comm _ _ _ (fun d _ => (hlayer d).2)
    have hHR1 : diamondHalfRev l r q * deltaSminus (2 * l) q =
        deltaSminus (2 * l) q * diamondHalfRev l r q :=
      foldl_comm _ _ _ (fun d _ => (hlayer d).1)
    have hHR2 : diamondHalfRev l r q * deltaSplus (2 * l) q =
        deltaSplus (2 * l) q * diamondHalfRev l r q :=
      foldl_comm _ _ _ (fun d _ => (hlayer d).2)
    refine ⟨?_, ?_⟩
    · calc
        diamondHalf l r q * layerA l q (r - 1) * diamondHalfRev l r q * deltaSminus (2 * l) q
            = diamondHalf l r q * layerA l q (r - 1) * (diamondHalfRev l r q * deltaSminus (2 * l) q) := by
              simp only [Matrix.mul_assoc]
        _ = diamondHalf l r q * (layerA l q (r - 1) * deltaSminus (2 * l) q) * diamondHalfRev l r q := by
              rw [hHR1]; simp only [Matrix.mul_assoc]
        _ = (diamondHalf l r q * deltaSminus (2 * l) q) * layerA l q (r - 1) * diamondHalfRev l r q := by
              rw [(hlayer (r - 1)).1]; simp only [Matrix.mul_assoc]
        _ = deltaSminus (2 * l) q * (diamondHalf l r q * layerA l q (r - 1) * diamondHalfRev l r q) := by
              rw [hH1]; simp only [Matrix.mul_assoc]
    · calc
        diamondHalf l r q * layerA l q (r - 1) * diamondHalfRev l r q * deltaSplus (2 * l) q
            = diamondHalf l r q * layerA l q (r - 1) * (diamondHalfRev l r q * deltaSplus (2 * l) q) := by
              simp only [Matrix.mul_assoc]
        _ = diamondHalf l r q * (layerA l q (r - 1) * deltaSplus (2 * l) q) * diamondHalfRev l r q := by
              rw [hHR2]; simp only [Matrix.mul_assoc]
        _ = (diamondHalf l r q * deltaSplus (2 * l) q) * layerA l q (r - 1) * diamondHalfRev l r q := by
              rw [(hlayer (r - 1)).2]; simp only [Matrix.mul_assoc]
        _ = deltaSplus (2 * l) q * (diamondHalf l r q * layerA l q (r - 1) * diamondHalfRev l r q) := by
              rw [hH2]; simp only [Matrix.mul_assoc]

private theorem rectBraid_comm_delta (l m : ℕ) {q : ℝ} (hq : 0 < q) :
    rectBraid l m q * deltaSminus (2 * l) q = deltaSminus (2 * l) q * rectBraid l m q ∧
    rectBraid l m q * deltaSplus (2 * l) q = deltaSplus (2 * l) q * rectBraid l m q := by
  have hsweep : ∀ a,
      sweepOp l m a q * deltaSminus (2 * l) q = deltaSminus (2 * l) q * sweepOp l m a q ∧
      sweepOp l m a q * deltaSplus (2 * l) q = deltaSplus (2 * l) q * sweepOp l m a q := by
    intro a
    unfold sweepOp
    split_ifs with h
    · exact ⟨foldl_comm _ _ _ (fun b _ => heckeT_comm_deltaSminus (2 * l) hq _),
        foldl_comm _ _ _ (fun b _ => heckeT_comm_deltaSplus (2 * l) hq _)⟩
    · simp
  unfold rectBraid
  split_ifs with hml
  · exact ⟨foldl_comm _ _ _ (fun a _ => (hsweep a.val).1),
      foldl_comm _ _ _ (fun a _ => (hsweep a.val).2)⟩
  · simp

/-! ### Action of `Δ^{(l)}(S^±)` on `|s⟩` and `|s⟩_norm`, and intertwining of `fusedMatEl` -/

private theorem spinZWeight_full {M : ℕ} (w : SpinBasis M) :
    spinZWeight w 0 M = (M : ℤ) - 2 * (hammingWeight w : ℤ) := by
  unfold spinZWeight hammingWeight
  have h1 : ∀ k : Fin M, (0 ≤ k.val ∧ k.val < M) := fun k => ⟨Nat.zero_le _, k.isLt⟩
  simp_rw [ite_eq_left (h1 _)]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin M))
    (fun k => w k = true) (fun k => if w k = true then (-1 : ℤ) else 1)
  have hcard_sum :
      (Finset.univ.filter (fun k : Fin M => w k = true)).card +
        (Finset.univ.filter (fun k : Fin M => ¬ w k = true)).card = M := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have ht : ∑ k ∈ Finset.univ.filter (fun k : Fin M => w k = true),
      (if w k = true then (-1 : ℤ) else 1) =
      -((Finset.univ.filter (fun k : Fin M => w k = true)).card : ℤ) := by
    trans ∑ _k ∈ Finset.univ.filter (fun k : Fin M => w k = true), (-1 : ℤ)
    · apply Finset.sum_congr rfl; intro k hk; rw [ite_eq_left (Finset.mem_filter.mp hk).2]
    · simp
  have hf : ∑ k ∈ Finset.univ.filter (fun k : Fin M => ¬ w k = true),
      (if w k = true then (-1 : ℤ) else 1) =
      ((Finset.univ.filter (fun k : Fin M => ¬ w k = true)).card : ℤ) := by
    trans ∑ _k ∈ Finset.univ.filter (fun k : Fin M => ¬ w k = true), (1 : ℤ)
    · apply Finset.sum_congr rfl; intro k hk; rw [ite_eq_right (Finset.mem_filter.mp hk).2]
    · simp
  rw [← hsplit, ht, hf]
  omega

private theorem deltaSminus_mulVec_ketCoeff (l : ℕ) {q : ℝ} (hq : 0 < q) (s : ℕ) :
    deltaSminus l q *ᵥ ketCoeff l q s = qIntNat q (s + 1) • ketCoeff l q (s + 1) := by
  have hsq_ne : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  ext w'
  simp only [Matrix.mulVec, dotProduct, deltaSminus, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  -- Swap sum over w and j
  have hswap :
      ∑ w : SpinBasis l,
          (∑ j : Fin l,
            if w' = Function.update w j true ∧ w j = false then
              (Real.sqrt q) ^ (spinZWeight w 0 j.val - spinZWeight w (j.val + 1) l)
            else 0) * ketCoeff l q s w =
        ∑ j : Fin l,
          if w' j = true then
            (Real.sqrt q) ^ (spinZWeight w' 0 j.val - spinZWeight w' (j.val + 1) l) *
              ketCoeff l q s (Function.update w' j false)
          else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hw'j : w' j = true
    · rw [ite_eq_left hw'j]
      trans ∑ w : SpinBasis l,
          if w = Function.update w' j false then
            (Real.sqrt q) ^ (spinZWeight w' 0 j.val - spinZWeight w' (j.val + 1) l) * ketCoeff l q s w
          else 0
      · apply Finset.sum_congr rfl
        intro w _
        have hiff : (w' = Function.update w j true ∧ w j = false) ↔ w = Function.update w' j false := by
          constructor
          · rintro ⟨h1, h2⟩; ext k
            by_cases hkj : k = j
            · subst hkj; simp [h2]
            · have := congrFun h1 k; simp [hkj] at this; rw [Function.update_of_ne hkj]; exact this.symm
          · rintro rfl; refine ⟨?_, by simp⟩; ext k
            by_cases hkj : k = j
            · subst hkj; simp [hw'j]
            · simp [hkj]
        by_cases hw : w = Function.update w' j false
        · rw [ite_eq_left (hiff.mpr hw), ite_eq_left hw]
          subst hw
          rw [spinZWeight_eq_of_agree (Function.update w' j false) w' 0 j.val (fun k _ hk => by
              have hne : k ≠ j := fun h => by subst h; omega
              simp [hne]),
            spinZWeight_eq_of_agree (Function.update w' j false) w' (j.val + 1) l (fun k hk _ => by
              have hne : k ≠ j := fun h => by subst h; omega
              simp [hne])]
        · rw [ite_eq_right (mt hiff.mp hw), ite_eq_right hw, zero_mul]
      · simp
    · rw [ite_eq_right hw'j]
      apply Finset.sum_eq_zero
      intro w _
      have hnot : ¬ (w' = Function.update w j true ∧ w j = false) := by
        rintro ⟨h1, _⟩; have := congrFun h1 j; simp at this; exact hw'j this
      rw [ite_eq_right hnot, zero_mul]
  rw [hswap]
  -- Helper: weight and posSum of Function.update w' j false when w' j = true
  have hwt_upd : ∀ j : Fin l, w' j = true →
      hammingWeight (Function.update w' j false) + 1 = hammingWeight w' := by
    intro j hj
    unfold hammingWeight
    have hfil : Finset.univ.filter (fun k : Fin l => Function.update w' j false k = true) =
        (Finset.univ.filter (fun k : Fin l => w' k = true)).erase j := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    rw [hfil, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)]
  have hpos_upd : ∀ j : Fin l, w' j = true →
      posSum (Function.update w' j false) + (j.val + 1) = posSum w' := by
    intro j hj
    unfold posSum
    have hfil : Finset.univ.filter (fun k : Fin l => Function.update w' j false k = true) =
        (Finset.univ.filter (fun k : Fin l => w' k = true)).erase j := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    rw [hfil, Finset.sum_erase_add _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)]
  by_cases hwt : hammingWeight w' = s + 1
  · unfold ketCoeff
    rw [ite_eq_left hwt]
    let T : Finset (Fin l) := Finset.univ.filter (fun k : Fin l => w' k = true)
    have hTcard : T.card = s + 1 := hwt
    rw [← Finset.sum_filter]
    -- Each j ∈ T has rank r(j) = #{k ∈ T | k < j} ∈ range (s + 1), giving a bijection T ≃ range (s + 1)
    have hrank_eq : ∀ j ∈ T,
        spinZWeight w' 0 j.val - spinZWeight w' (j.val + 1) l =
          2 * (j.val : ℤ) + 1 - (l : ℤ) + 2 * (s : ℤ) -
            4 * ((T.filter (fun k => k < j)).card : ℤ) := by
      intro j hj
      have hjT : w' j = true := (Finset.mem_filter.mp hj).2
      have hlo : spinZWeight w' 0 j.val =
          (j.val : ℤ) - 2 * ((T.filter (fun k => k < j)).card : ℤ) := by
        unfold spinZWeight
        have hlt_card : (Finset.univ.filter (fun k : Fin l => k.val < j.val)).card = j.val := by
          trans (Finset.range j.val).card
          · refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hk).2
            · intro k1 _ k2 _ h; exact Fin.ext h
            · intro n hn; rw [Finset.mem_range] at hn
              exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
          · exact Finset.card_range j.val
        have h1 : ∑ k : Fin l,
              (if 0 ≤ k.val ∧ k.val < j.val then (if w' k = true then (-1 : ℤ) else 1) else 0) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin l => k.val < j.val),
              (if w' k = true then (-1 : ℤ) else 1) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro k _; simp
        rw [h1]
        have hsp := Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun k : Fin l => k.val < j.val)) (fun k => w' k = true)
          (fun k => if w' k = true then (-1 : ℤ) else 1)
        have hfil_eq : (Finset.univ.filter (fun k : Fin l => k.val < j.val)).filter (fun k => w' k = true) =
            T.filter (fun k => k < j) := by
          ext k; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, and_comm]
        have hcs := Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter (fun k : Fin l => k.val < j.val)) (p := fun k => w' k = true)
        rw [hlt_card, hfil_eq] at hcs
        have ht : ∑ k ∈ (Finset.univ.filter (fun k : Fin l => k.val < j.val)).filter (fun k => w' k = true),
            (if w' k = true then (-1 : ℤ) else 1) = -((T.filter (fun k => k < j)).card : ℤ) := by
          rw [hfil_eq]
          trans ∑ _k ∈ T.filter (fun k => k < j), (-1 : ℤ)
          · apply Finset.sum_congr rfl; intro k hk
            rw [ite_eq_left (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2]
          · simp
        have hf : ∑ k ∈ (Finset.univ.filter (fun k : Fin l => k.val < j.val)).filter (fun k => ¬ w' k = true),
            (if w' k = true then (-1 : ℤ) else 1) =
            (((Finset.univ.filter (fun k : Fin l => k.val < j.val)).filter (fun k => ¬ w' k = true)).card : ℤ) := by
          trans ∑ _k ∈ (Finset.univ.filter (fun k : Fin l => k.val < j.val)).filter (fun k => ¬ w' k = true), (1 : ℤ)
          · apply Finset.sum_congr rfl; intro k hk; rw [ite_eq_right (Finset.mem_filter.mp hk).2]
          · simp
        rw [← hsp, ht, hf]
        omega
      have htot : spinZWeight w' 0 j.val + (-1 : ℤ) + spinZWeight w' (j.val + 1) l =
          spinZWeight w' 0 l := by
        unfold spinZWeight
        have hsum_j :
            ∑ k : Fin l, (if 0 ≤ k.val ∧ k.val < l then (if w' k = true then (-1 : ℤ) else 1) else 0) =
              (if w' j = true then (-1 : ℤ) else 1) +
                ∑ k ∈ Finset.univ.erase j,
                  (if 0 ≤ k.val ∧ k.val < l then (if w' k = true then (-1 : ℤ) else 1) else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_eq_left ⟨Nat.zero_le _, j.isLt⟩]
        rw [hsum_j, ite_eq_left hjT]
        have hsum_l :
            ∑ k : Fin l,
                ((if 0 ≤ k.val ∧ k.val < j.val then (if w' k = true then (-1 : ℤ) else 1) else 0) +
                  (if j.val + 1 ≤ k.val ∧ k.val < l then (if w' k = true then (-1 : ℤ) else 1) else 0)) =
              ∑ k ∈ Finset.univ.erase j,
                (if 0 ≤ k.val ∧ k.val < l then (if w' k = true then (-1 : ℤ) else 1) else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hj0 : ¬ (0 ≤ j.val ∧ j.val < j.val) := by omega
          have hj1 : ¬ (j.val + 1 ≤ j.val ∧ j.val < l) := by omega
          rw [ite_eq_right hj0, ite_eq_right hj1, add_zero, zero_add]
          apply Finset.sum_congr rfl
          intro k hk
          have hne : k.val ≠ j.val := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          have hkl : 0 ≤ k.val ∧ k.val < l := ⟨Nat.zero_le _, k.isLt⟩
          by_cases hlt : k.val < j.val
          · have hnot : ¬ (j.val + 1 ≤ k.val ∧ k.val < l) := by omega
            rw [ite_eq_left ⟨Nat.zero_le _, hlt⟩, ite_eq_right hnot, ite_eq_left hkl, add_zero]
          · have hnot : ¬ (0 ≤ k.val ∧ k.val < j.val) := by omega
            rw [ite_eq_right hnot, ite_eq_left ⟨by omega, k.isLt⟩, ite_eq_left hkl, zero_add]
        have hsum_comb :
            (∑ k : Fin l, if 0 ≤ k.val ∧ k.val < j.val then (if w' k = true then (-1 : ℤ) else 1) else 0) +
              (∑ k : Fin l, if j.val + 1 ≤ k.val ∧ k.val < l then (if w' k = true then (-1 : ℤ) else 1) else 0) =
            ∑ k : Fin l,
              ((if 0 ≤ k.val ∧ k.val < j.val then (if w' k = true then (-1 : ℤ) else 1) else 0) +
                (if j.val + 1 ≤ k.val ∧ k.val < l then (if w' k = true then (-1 : ℤ) else 1) else 0)) :=
          (Finset.sum_add_distrib).symm
        linarith
      have hfull := spinZWeight_full w'
      rw [hwt] at hfull
      push_cast at hfull
      linarith
    -- Pull out ketCoeff l q (s + 1) w' and evaluate the sum via order-isomorphism T ≃ Fin (s + 1)
    have hterm_eq : ∀ j ∈ T,
        (Real.sqrt q) ^ (spinZWeight w' 0 j.val - spinZWeight w' (j.val + 1) l) *
          (if hammingWeight (Function.update w' j false) = s then
            (Real.sqrt q) ^ (2 * (posSum (Function.update w' j false) : ℤ) - (s : ℤ) * ((l : ℤ) + 1))
          else 0) =
        q ^ ((s : ℤ) - 2 * ((T.filter (fun k => k < j)).card : ℤ)) *
          (Real.sqrt q) ^ (2 * (posSum w' : ℤ) - ((s + 1 : ℕ) : ℤ) * ((l : ℤ) + 1)) := by
      intro j hj
      have hjT : w' j = true := (Finset.mem_filter.mp hj).2
      have hwu : hammingWeight (Function.update w' j false) = s := by
        have := hwt_upd j hjT; omega
      have hpu : (posSum (Function.update w' j false) : ℤ) = (posSum w' : ℤ) - (j.val : ℤ) - 1 := by
        have := hpos_upd j hjT; omega
      rw [ite_eq_left hwu, hrank_eq j hj, hpu, ← zpow_add₀ hsq_ne, ← sqrt_zpow_two_mul hq,
        ← zpow_add₀ hsq_ne]
      congr 1
      push_cast; ring
    have hsum_T :
        ∑ j ∈ T,
            (Real.sqrt q) ^ (spinZWeight w' 0 j.val - spinZWeight w' (j.val + 1) l) *
              (if hammingWeight (Function.update w' j false) = s then
                (Real.sqrt q) ^ (2 * (posSum (Function.update w' j false) : ℤ) - (s : ℤ) * ((l : ℤ) + 1))
              else 0) =
          (∑ j ∈ T, q ^ ((s : ℤ) - 2 * ((T.filter (fun k => k < j)).card : ℤ))) *
            (Real.sqrt q) ^ (2 * (posSum w' : ℤ) - ((s + 1 : ℕ) : ℤ) * ((l : ℤ) + 1)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl hterm_eq
    change ∑ j ∈ T, _ = _
    rw [hsum_T]
    congr 1
    -- Bijection j ↦ s - (T.filter (· < j)).card from T to Finset.range (s + 1)
    unfold qIntNat
    let e := T.orderIsoOfFin hTcard
    have hrank_iso : ∀ k : Fin (s + 1), (T.filter (fun x => x < (e k).1)).card = k.val := by
      intro k
      trans (Finset.univ.filter (fun m : Fin (s + 1) => m < k)).card
      · refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
        · intro x hx
          have h1 : x ∈ T := (Finset.mem_filter.mp hx).1
          have h2 : x < (e k).1 := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← e.lt_iff_lt, e.apply_symm_apply ⟨x, h1⟩]
          exact h2
        · intro x1 hx1 x2 hx2 heq
          have h := congrArg (fun z => (e z).1) heq
          simpa using h
        · intro m hm
          have hmk : m < k := (Finset.mem_filter.mp hm).2
          refine ⟨(e m).1, Finset.mem_filter.mpr ⟨(e m).2, ?_⟩, by simp⟩
          exact e.strictMono hmk
      · trans (Finset.range k.val).card
        · refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hm).2
          · intro m1 _ m2 _ h; exact Fin.ext h
          · intro n hn; rw [Finset.mem_range] at hn
            exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
        · exact Finset.card_range k.val
    refine Finset.sum_bij (fun j hj => s - (e.symm ⟨j, hj⟩).val) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range]; omega
    · intro j1 hj1 j2 hj2 heq
      have h1 : (e.symm ⟨j1, hj1⟩).val < s + 1 := (e.symm ⟨j1, hj1⟩).isLt
      have h2 : (e.symm ⟨j2, hj2⟩).val < s + 1 := (e.symm ⟨j2, hj2⟩).isLt
      have hev : e.symm ⟨j1, hj1⟩ = e.symm ⟨j2, hj2⟩ := Fin.ext (by omega)
      have hsub := e.symm.injective hev
      exact congrArg Subtype.val hsub
    · intro n hn
      have hns : n ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      refine ⟨(e ⟨s - n, by omega⟩).1, (e ⟨s - n, by omega⟩).2, ?_⟩
      rw [Subtype.coe_eta, OrderIso.symm_apply_apply]
      dsimp; omega
    · intro j hj
      set k := e.symm ⟨j, hj⟩
      have hje : (e k).1 = j := by simp [k]
      have hrk := hrank_iso k
      rw [hje] at hrk
      rw [hrk]
      congr 1
      have hks : k.val ≤ s := Nat.lt_succ_iff.mp k.isLt
      zify [hks]; ring
  · unfold ketCoeff
    rw [ite_eq_right hwt, mul_zero]
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hj hwu
    · exfalso; have := hwt_upd j hj; omega
    · ring
    · rfl

private theorem deltaSplus_mulVec_ketCoeff (l : ℕ) {q : ℝ} (hq : 0 < q) (s : ℕ) (hs : s ≤ l) :
    deltaSplus l q *ᵥ ketCoeff l q s =
      if s = 0 then 0 else qIntNat q (l - s + 1) • ketCoeff l q (s - 1) := by
  have hsq_ne : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  ext w'
  simp only [Matrix.mulVec, dotProduct, deltaSplus, Matrix.transpose_apply, deltaSminus,
    Matrix.of_apply]
  have hswap :
      ∑ w : SpinBasis l,
          (∑ j : Fin l,
            if w = Function.update w' j true ∧ w' j = false then
              (Real.sqrt q) ^ (spinZWeight w' 0 j.val - spinZWeight w' (j.val + 1) l)
            else 0) * ketCoeff l q s w =
        ∑ j : Fin l,
          if w' j = false then
            (Real.sqrt q) ^ (spinZWeight w' 0 j.val - spinZWeight w' (j.val + 1) l) *
              ketCoeff l q s (Function.update w' j true)
          else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hw'j : w' j = false
    · rw [ite_eq_left hw'j]
      trans ∑ w : SpinBasis l,
          if w = Function.update w' j true then
            (Real.sqrt q) ^ (spinZWeight w' 0 j.val - spinZWeight w' (j.val + 1) l) * ketCoeff l q s w
          else 0
      · apply Finset.sum_congr rfl
        intro w _; simp [hw'j]
      · simp
    · rw [ite_eq_right hw'j]
      apply Finset.sum_eq_zero
      intro w _; simp [hw'j]
  rw [hswap]
  have hwt_upd : ∀ j : Fin l, w' j = false →
      hammingWeight (Function.update w' j true) = hammingWeight w' + 1 := by
    intro j hj
    unfold hammingWeight
    have hfil : Finset.univ.filter (fun k : Fin l => Function.update w' j true k = true) =
        insert j (Finset.univ.filter (fun k : Fin l => w' k = true)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    have hnot : j ∉ Finset.univ.filter (fun k : Fin l => w' k = true) := by simp [hj]
    rw [hfil, Finset.card_insert_of_notMem hnot]
  have hpos_upd : ∀ j : Fin l, w' j = false →
      posSum (Function.update w' j true) = posSum w' + (j.val + 1) := by
    intro j hj
    unfold posSum
    have hfil : Finset.univ.filter (fun k : Fin l => Function.update w' j true k = true) =
        insert j (Finset.univ.filter (fun k : Fin l => w' k = true)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    have hnot : j ∉ Finset.univ.filter (fun k : Fin l => w' k = true) := by simp [hj]
    rw [hfil, Finset.sum_insert hnot, add_comm]
  by_cases hs0 : s = 0
  · subst hs0
    simp only [↓reduceIte, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hj
    · unfold ketCoeff
      rw [hwt_upd j hj, ite_eq_right (Nat.succ_ne_zero _), mul_zero]
    · rfl
  · rw [ite_eq_right hs0]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hwt : hammingWeight w' = s - 1
    · unfold ketCoeff
      rw [ite_eq_left hwt]
      let Z : Finset (Fin l) := Finset.univ.filter (fun k : Fin l => w' k = false)
      have hZcard : Z.card = l - s + 1 := by
        have hsum_card :
            (Finset.univ.filter (fun k : Fin l => w' k = true)).card +
              (Finset.univ.filter (fun k : Fin l => w' k = false)).card = l := by
          have hunion :
              Finset.univ.filter (fun k : Fin l => w' k = true) ∪
                Finset.univ.filter (fun k : Fin l => w' k = false) = Finset.univ := by
            ext k; cases h : w' k <;> simp [h]
          have hdisj :
              Disjoint (Finset.univ.filter (fun k : Fin l => w' k = true))
                (Finset.univ.filter (fun k : Fin l => w' k = false)) := by
            rw [Finset.disjoint_filter]; intro k _ h1 h2; rw [h1] at h2; cases h2
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        change (Finset.univ.filter (fun k : Fin l => w' k = false)).card = _
        have : (Finset.univ.filter (fun k : Fin l => w' k = true)).card = s - 1 := hwt
        omega
      rw [← Finset.sum_filter]
      have hrank_eq : ∀ j ∈ Z,
          spinZWeight w' 0 j.val - spinZWeight w' (j.val + 1) l =
            4 * ((Z.filter (fun k => k < j)).card : ℤ) - 2 * (j.val : ℤ) -
              (l : ℤ) + 2 * (s : ℤ) - 1 := by
        intro j hj
        have hjZ : w' j = false := (Finset.mem_filter.mp hj).2
        have hlo : spinZWeight w' 0 j.val =
            2 * ((Z.filter (fun k => k < j)).card : ℤ) - (j.val : ℤ) := by
          unfold spinZWeight
          have hlt_card : (Finset.univ.filter (fun k : Fin l => k.val < j.val)).card = j.val := by
            trans (Finset.range j.val).card
            · refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
              · intro k hk; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hk).2
              · intro k1 _ k2 _ h; exact Fin.ext h
              · intro n hn; rw [Finset.mem_range] at hn
                exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
            · exact Finset.card_range j.val
          have h1 : ∑ k : Fin l,
                (if 0 ≤ k.val ∧ k.val < j.val then (if w' k = true then (-1 : ℤ) else 1) else 0) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin l => k.val < j.val),
                (if w' k = true then (-1 : ℤ) else 1) := by
            rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro k _; simp
          rw [h1]
          have hsp := Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun k : Fin l => k.val < j.val)) (fun k => w' k = false)
            (fun k => if w' k = true then (-1 : ℤ) else 1)
          have hfil_eq : (Finset.univ.filter (fun k : Fin l => k.val < j.val)).filter (fun k => w' k = false) =
              Z.filter (fun k => k < j) := by
            ext k; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, and_comm]
          have hcs := Finset.card_filter_add_card_filter_not
            (s := Finset.univ.filter (fun k : Fin l => k.val < j.val)) (p := fun k => w' k = false)
          rw [hlt_card, hfil_eq] at hcs
          have hf : ∑ k ∈ (Finset.univ.filter (fun k : Fin l => k.val < j.val)).filter (fun k => w' k = false),
              (if w' k = true then (-1 : ℤ) else 1) = ((Z.filter (fun k => k < j)).card : ℤ) := by
            rw [hfil_eq]
            trans ∑ _k ∈ Z.filter (fun k => k < j), (1 : ℤ)
            · apply Finset.sum_congr rfl; intro k hk
              have hkf := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
              simp [hkf]
            · simp
          have ht : ∑ k ∈ (Finset.univ.filter (fun k : Fin l => k.val < j.val)).filter (fun k => ¬ w' k = false),
              (if w' k = true then (-1 : ℤ) else 1) =
              -(((Finset.univ.filter (fun k : Fin l => k.val < j.val)).filter (fun k => ¬ w' k = false)).card : ℤ) := by
            trans ∑ _k ∈ (Finset.univ.filter (fun k : Fin l => k.val < j.val)).filter (fun k => ¬ w' k = false), (-1 : ℤ)
            · apply Finset.sum_congr rfl; intro k hk
              have hkt : w' k = true := by
                have := (Finset.mem_filter.mp hk).2; cases h : w' k <;> simp [h] at this ⊢
              rw [ite_eq_left hkt]
            · simp
          rw [← hsp, hf, ht]
          omega
        have htot : spinZWeight w' 0 j.val + (1 : ℤ) + spinZWeight w' (j.val + 1) l =
            spinZWeight w' 0 l := by
          unfold spinZWeight
          have hsum_j :
              ∑ k : Fin l, (if 0 ≤ k.val ∧ k.val < l then (if w' k = true then (-1 : ℤ) else 1) else 0) =
                (if w' j = true then (-1 : ℤ) else 1) +
                  ∑ k ∈ Finset.univ.erase j,
                    (if 0 ≤ k.val ∧ k.val < l then (if w' k = true then (-1 : ℤ) else 1) else 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_eq_left ⟨Nat.zero_le _, j.isLt⟩]
          rw [hsum_j, hjZ]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsum_l :
              ∑ k : Fin l,
                  ((if 0 ≤ k.val ∧ k.val < j.val then (if w' k = true then (-1 : ℤ) else 1) else 0) +
                    (if j.val + 1 ≤ k.val ∧ k.val < l then (if w' k = true then (-1 : ℤ) else 1) else 0)) =
                ∑ k ∈ Finset.univ.erase j,
                  (if 0 ≤ k.val ∧ k.val < l then (if w' k = true then (-1 : ℤ) else 1) else 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            have hj0 : ¬ (0 ≤ j.val ∧ j.val < j.val) := by omega
            have hj1 : ¬ (j.val + 1 ≤ j.val ∧ j.val < l) := by omega
            rw [ite_eq_right hj0, ite_eq_right hj1, add_zero, zero_add]
            apply Finset.sum_congr rfl
            intro k hk
            have hne : k.val ≠ j.val := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
            have hkl : 0 ≤ k.val ∧ k.val < l := ⟨Nat.zero_le _, k.isLt⟩
            by_cases hlt : k.val < j.val
            · have hnot : ¬ (j.val + 1 ≤ k.val ∧ k.val < l) := by omega
              rw [ite_eq_left ⟨Nat.zero_le _, hlt⟩, ite_eq_right hnot, ite_eq_left hkl, add_zero]
            · have hnot : ¬ (0 ≤ k.val ∧ k.val < j.val) := by omega
              rw [ite_eq_right hnot, ite_eq_left ⟨by omega, k.isLt⟩, ite_eq_left hkl, zero_add]
          have hsum_comb := (Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin l)))
            (f := fun k => if 0 ≤ k.val ∧ k.val < j.val then (if w' k = true then (-1 : ℤ) else 1) else 0)
            (g := fun k => if j.val + 1 ≤ k.val ∧ k.val < l then (if w' k = true then (-1 : ℤ) else 1) else 0)).symm
          linarith
        have hfull := spinZWeight_full w'
        rw [hwt] at hfull
        have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
        zify [hs1] at hfull
        linarith
      have hterm_eq : ∀ j ∈ Z,
          (Real.sqrt q) ^ (spinZWeight w' 0 j.val - spinZWeight w' (j.val + 1) l) *
            (if hammingWeight (Function.update w' j true) = s then
              (Real.sqrt q) ^ (2 * (posSum (Function.update w' j true) : ℤ) - (s : ℤ) * ((l : ℤ) + 1))
            else 0) =
          q ^ (2 * ((Z.filter (fun k => k < j)).card : ℤ) + 1 - ((l - s + 1 : ℕ) : ℤ)) *
            (Real.sqrt q) ^ (2 * (posSum w' : ℤ) - ((s - 1 : ℕ) : ℤ) * ((l : ℤ) + 1)) := by
        intro j hj
        have hjZ : w' j = false := (Finset.mem_filter.mp hj).2
        have hwu : hammingWeight (Function.update w' j true) = s := by
          have := hwt_upd j hjZ; omega
        have hpu : (posSum (Function.update w' j true) : ℤ) = (posSum w' : ℤ) + (j.val : ℤ) + 1 := by
          have := hpos_upd j hjZ; omega
        rw [ite_eq_left hwu, hrank_eq j hj, hpu, ← zpow_add₀ hsq_ne, ← sqrt_zpow_two_mul hq,
          ← zpow_add₀ hsq_ne]
        congr 1
        have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
        zify [hs, hs1]; ring
      have hsum_Z :
          ∑ j ∈ Z,
              (Real.sqrt q) ^ (spinZWeight w' 0 j.val - spinZWeight w' (j.val + 1) l) *
                (if hammingWeight (Function.update w' j true) = s then
                  (Real.sqrt q) ^ (2 * (posSum (Function.update w' j true) : ℤ) - (s : ℤ) * ((l : ℤ) + 1))
                else 0) =
            (∑ j ∈ Z, q ^ (2 * ((Z.filter (fun k => k < j)).card : ℤ) + 1 - ((l - s + 1 : ℕ) : ℤ))) *
              (Real.sqrt q) ^ (2 * (posSum w' : ℤ) - ((s - 1 : ℕ) : ℤ) * ((l : ℤ) + 1)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl hterm_eq
      change ∑ j ∈ Z, _ = _
      rw [hsum_Z]
      congr 1
      unfold qIntNat
      let e := Z.orderIsoOfFin hZcard
      have hrank_iso : ∀ k : Fin (l - s + 1), (Z.filter (fun x => x < (e k).1)).card = k.val := by
        intro k
        trans (Finset.univ.filter (fun m : Fin (l - s + 1) => m < k)).card
        · refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
          · intro x hx
            have h1 : x ∈ Z := (Finset.mem_filter.mp hx).1
            have h2 : x < (e k).1 := (Finset.mem_filter.mp hx).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [← e.lt_iff_lt, e.apply_symm_apply ⟨x, h1⟩]
            exact h2
          · intro x1 hx1 x2 hx2 heq
            have h := congrArg (fun z => (e z).1) heq
            simpa using h
          · intro m hm
            have hmk : m < k := (Finset.mem_filter.mp hm).2
            refine ⟨(e m).1, Finset.mem_filter.mpr ⟨(e m).2, ?_⟩, by simp⟩
            exact e.strictMono hmk
        · trans (Finset.range k.val).card
          · refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
            · intro m hm; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hm).2
            · intro m1 _ m2 _ h; exact Fin.ext h
            · intro n hn; rw [Finset.mem_range] at hn
              exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
          · exact Finset.card_range k.val
      refine Finset.sum_bij (fun j hj => (e.symm ⟨j, hj⟩).val) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range]; exact (e.symm ⟨j, hj⟩).isLt
      · intro j1 hj1 j2 hj2 heq
        have hev : e.symm ⟨j1, hj1⟩ = e.symm ⟨j2, hj2⟩ := Fin.ext heq
        exact congrArg Subtype.val (e.symm.injective hev)
      · intro n hn
        have hnl : n < l - s + 1 := Finset.mem_range.mp hn
        exact ⟨(e ⟨n, hnl⟩).1, (e ⟨n, hnl⟩).2, by simp⟩
      · intro j hj
        set k := e.symm ⟨j, hj⟩
        have hje : (e k).1 = j := by simp [k]
        have hrk := hrank_iso k
        rw [hje] at hrk
        rw [hrk]
    · unfold ketCoeff
      rw [ite_eq_right hwt, mul_zero]
      apply Finset.sum_eq_zero
      intro j _
      split_ifs with hj hwu
      · exfalso; have := hwt_upd j hj; omega
      · ring
      · rfl

private theorem qBinom_step_up {q : ℝ} (hq : 0 < q) {l s : ℕ} (hs : s < l) :
    (qBinom q l s)⁻¹ * qIntNat q (s + 1) = qIntNat q (l - s) * (qBinom q l (s + 1))⁻¹ := by
  have hsl : s ≤ l := le_of_lt hs
  have hs1l : s + 1 ≤ l := hs
  unfold qBinom
  rw [ite_eq_left hsl, ite_eq_left hs1l]
  have hf1 : qFact q (s + 1) = qFact q s * qIntNat q (s + 1) := qFact_succ q s
  have hsub : l - s = (l - (s + 1)) + 1 := by omega
  have hf2 : qFact q (l - s) = qFact q (l - (s + 1)) * qIntNat q (l - s) := by
    conv_lhs => rw [hsub, qFact_succ, ← hsub]
  have hn := qFact_ne_zero hq l
  have hs_ne := qFact_ne_zero hq s
  have hls_ne := qFact_ne_zero hq (l - (s + 1))
  have hi1 := qIntNat_ne_zero hq (Nat.succ_pos s)
  have hi2 := qIntNat_ne_zero hq (by omega : 0 < l - s)
  rw [hf1, hf2]
  field_simp

private theorem deltaSminus_mulVec_ketNormCoeff (l : ℕ) {q : ℝ} (hq : 0 < q) (s : ℕ) (hs : s ≤ l) :
    deltaSminus l q *ᵥ ketNormCoeff l q s =
      if s < l then qIntNat q (l - s) • ketNormCoeff l q (s + 1) else 0 := by
  have hdef : ketNormCoeff l q s = (qBinom q l s)⁻¹ • ketCoeff l q s := rfl
  rw [hdef, Matrix.mulVec_smul, deltaSminus_mulVec_ketCoeff l hq s, smul_smul]
  by_cases hsl : s < l
  · rw [ite_eq_left hsl, qBinom_step_up hq hsl]
    ext w; simp [ketNormCoeff, mul_assoc]
  · rw [ite_eq_right hsl]
    have hse : s = l := by omega
    rw [hse]
    ext w
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ketCoeff]
    have hlt : hammingWeight w ≠ l + 1 := by
      have hle : hammingWeight w ≤ l := by
        unfold hammingWeight
        calc (Finset.univ.filter (fun k : Fin l => w k = true)).card
            ≤ (Finset.univ : Finset (Fin l)).card := Finset.card_filter_le _ _
          _ = l := Fintype.card_fin l
      omega
    rw [ite_eq_right hlt, mul_zero]

private theorem deltaSplus_mulVec_ketNormCoeff (l : ℕ) {q : ℝ} (hq : 0 < q) (s : ℕ) (hs : s ≤ l) :
    deltaSplus l q *ᵥ ketNormCoeff l q s =
      if 0 < s then qIntNat q s • ketNormCoeff l q (s - 1) else 0 := by
  have hdef : ketNormCoeff l q s = (qBinom q l s)⁻¹ • ketCoeff l q s := rfl
  rw [hdef, Matrix.mulVec_smul, deltaSplus_mulVec_ketCoeff l hq s hs]
  by_cases hs0 : s = 0
  · subst hs0; simp
  · have hpos : 0 < s := Nat.pos_of_ne_zero hs0
    rw [ite_eq_right hs0, ite_eq_left hpos, smul_smul]
    have hstep := qBinom_step_up hq (l := l) (s := s - 1) (by omega)
    have hs1 : s - 1 + 1 = s := by omega
    have hls : l - (s - 1) = l - s + 1 := by omega
    rw [hs1, hls] at hstep
    have hqb1 : qBinom q l s ≠ 0 := qBinom_ne_zero hq hs
    have hqb2 : qBinom q l (s - 1) ≠ 0 := qBinom_ne_zero hq (by omega)
    have hrat : (qBinom q l s)⁻¹ * qIntNat q (l - s + 1) =
        qIntNat q s * (qBinom q l (s - 1))⁻¹ := by
      have hmul := congrArg (fun x => qBinom q l (s - 1) * x * qBinom q l s) hstep
      have h1 : qBinom q l (s - 1) * ((qBinom q l (s - 1))⁻¹ * qIntNat q s) * qBinom q l s =
          qIntNat q s * qBinom q l s := by field_simp
      have h2 : qBinom q l (s - 1) * (qIntNat q (l - s + 1) * (qBinom q l s)⁻¹) * qBinom q l s =
          qIntNat q (l - s + 1) * qBinom q l (s - 1) := by field_simp
      rw [h1, h2] at hmul
      field_simp
      linarith
    rw [hrat]
    ext w; simp [ketNormCoeff, mul_assoc]

/-! ### Coproduct splitting on `SpinBasis (2 * l)` and `fusedMatEl_mem_EndUq` -/

private theorem sum_fin_two_mul {α : Type*} [AddCommMonoid α] (l : ℕ) (f : Fin (2 * l) → α) :
    ∑ j : Fin (2 * l), f j =
      (∑ j : Fin l, f ⟨j.val, by omega⟩) + (∑ j : Fin l, f ⟨l + j.val, by omega⟩) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * l)))
    (fun j => j.val < l)]
  congr 1
  · refine Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin l)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    · intro j _; rfl
  · refine Finset.sum_bij (fun j hj => (⟨j.val - l, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin l))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      have ha' : ¬ a.val < l := (Finset.mem_filter.mp ha).2
      have hb' : ¬ b.val < l := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val h; dsimp at hv
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨l + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
    · intro j hj
      have hj' : ¬ j.val < l := (Finset.mem_filter.mp hj).2
      congr 1; ext; dsimp; omega

private theorem deltaSminus_two_site_split (l : ℕ) {q : ℝ} (hq : 0 < q)
    (w' w : SpinBasis (2 * l)) :
    deltaSminus (2 * l) q w' w =
      (if splitRight w' = splitRight w then
        deltaSminus l q (splitLeft w') (splitLeft w) *
          (Real.sqrt q) ^ (-spinZWeight (splitRight w) 0 l)
      else 0) +
      (if splitLeft w' = splitLeft w then
        (Real.sqrt q) ^ (spinZWeight (splitLeft w) 0 l) *
          deltaSminus l q (splitRight w') (splitRight w)
      else 0) := by
  have hsq_ne : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  unfold deltaSminus
  simp only [Matrix.of_apply]
  rw [sum_fin_two_mul]
  congr 1
  · -- Left site j < l
    rw [Finset.sum_mul]
    split_ifs with hR
    · apply Finset.sum_congr rfl
      intro j _
      have hiff :
          (w' = Function.update w ⟨j.val, by omega⟩ true ∧ w ⟨j.val, by omega⟩ = false) ↔
          (splitLeft w' = Function.update (splitLeft w) j true ∧ splitLeft w j = false) := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          ext k
          have hk := congrFun h1 ⟨k.val, by omega⟩
          by_cases hkj : k = j
          · subst hkj; simpa [splitLeft] using hk
          · have hne : (⟨k.val, by omega⟩ : Fin (2 * l)) ≠ ⟨j.val, by omega⟩ :=
              fun heq => hkj (Fin.ext (by simpa using congrArg Fin.val heq))
            simpa [splitLeft, hkj, hne] using hk
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          ext k
          by_cases hlt : k.val < l
          · have hk := congrFun h1 ⟨k.val, hlt⟩
            by_cases hkj : (⟨k.val, hlt⟩ : Fin l) = j
            · have hke : k = ⟨j.val, by omega⟩ := by ext; have := congrArg Fin.val hkj; exact this
              rw [hke]
              have hk' : w' k = true := by simpa [splitLeft, hkj] using hk
              simpa [hke] using hk'
            · have hne : k ≠ ⟨j.val, by omega⟩ := fun heq => hkj (by
                ext; exact (by simpa using congrArg Fin.val heq))
              simpa [splitLeft, hkj, hne] using hk
          · have hne : k ≠ ⟨j.val, by omega⟩ := fun heq => hlt (by rw [heq]; exact j.isLt)
            have hr := congrFun hR ⟨k.val - l, by omega⟩
            have hidx : (⟨l + (k.val - l), by omega⟩ : Fin (2 * l)) = k := by ext; dsimp; omega
            rw [Function.update_of_ne hne]
            simpa [splitRight, hidx] using hr
      by_cases hc : splitLeft w' = Function.update (splitLeft w) j true ∧ splitLeft w j = false
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, ← zpow_add₀ hsq_ne]
        congr 1
        have hz1 : spinZWeight w 0 j.val = spinZWeight (splitLeft w) 0 j.val := by
          unfold spinZWeight
          rw [sum_fin_two_mul]
          have h2 : ∑ k : Fin l, (if 0 ≤ l + k.val ∧ l + k.val < j.val then
              (if w ⟨l + k.val, by omega⟩ = true then (-1 : ℤ) else 1) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro k _; rw [ite_eq_right (by omega)]
          rw [h2, add_zero]; rfl
        have hz2 : spinZWeight w (j.val + 1) (2 * l) =
            spinZWeight (splitLeft w) (j.val + 1) l + spinZWeight (splitRight w) 0 l := by
          unfold spinZWeight
          rw [sum_fin_two_mul]
          congr 1
          · apply Finset.sum_congr rfl; intro k _
            have hiff2 : (j.val + 1 ≤ k.val ∧ k.val < 2 * l) ↔ (j.val + 1 ≤ k.val ∧ k.val < l) := by
              omega
            rw [if_congr hiff2 rfl rfl]; rfl
          · apply Finset.sum_congr rfl; intro k _
            have hiff2 : (j.val + 1 ≤ l + k.val ∧ l + k.val < 2 * l) ↔ (0 ≤ k.val ∧ k.val < l) := by
              omega
            rw [if_congr hiff2 rfl rfl]; rfl
        rw [hz1, hz2]; ring
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc, zero_mul]
    · apply Finset.sum_eq_zero
      intro j _
      have hnot : ¬ (w' = Function.update w ⟨j.val, by omega⟩ true ∧ w ⟨j.val, by omega⟩ = false) := by
        rintro ⟨h1, _⟩; apply hR; ext k
        have hne : (⟨l + k.val, by omega⟩ : Fin (2 * l)) ≠ ⟨j.val, by omega⟩ := by
          simp [Fin.ext_iff]; omega
        have hk := congrFun h1 ⟨l + k.val, by omega⟩
        simpa [splitRight, hne] using hk
      rw [ite_eq_right hnot]
  · -- Right site j ≥ l
    rw [Finset.mul_sum]
    split_ifs with hL
    · apply Finset.sum_congr rfl
      intro j _
      have hiff :
          (w' = Function.update w ⟨l + j.val, by omega⟩ true ∧ w ⟨l + j.val, by omega⟩ = false) ↔
          (splitRight w' = Function.update (splitRight w) j true ∧ splitRight w j = false) := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          ext k
          have hk := congrFun h1 ⟨l + k.val, by omega⟩
          by_cases hkj : k = j
          · subst hkj; simpa [splitRight] using hk
          · have hne : (⟨l + k.val, by omega⟩ : Fin (2 * l)) ≠ ⟨l + j.val, by omega⟩ :=
              fun heq => hkj (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
            simpa [splitRight, hkj, hne] using hk
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          ext k
          by_cases hlt : k.val < l
          · have hne : k ≠ ⟨l + j.val, by omega⟩ := fun heq => by
              have := congrArg Fin.val heq; dsimp at this; omega
            have hl_eq := congrFun hL ⟨k.val, hlt⟩
            rw [Function.update_of_ne hne]
            simpa [splitLeft] using hl_eq
          · have hk := congrFun h1 ⟨k.val - l, by omega⟩
            have hidx : (⟨l + (k.val - l), by omega⟩ : Fin (2 * l)) = k := by ext; dsimp; omega
            by_cases hkj : (⟨k.val - l, by omega⟩ : Fin l) = j
            · have hke : k = ⟨l + j.val, by omega⟩ := by
                ext; have := congrArg Fin.val hkj; dsimp at this ⊢; omega
              rw [hke]
              have hk' : w' k = true := by simpa [splitRight, hkj, hidx] using hk
              simpa [hke] using hk'
            · have hne : k ≠ ⟨l + j.val, by omega⟩ := fun heq => hkj (by
                ext; have := congrArg Fin.val heq; dsimp at this ⊢; omega)
              simpa [splitRight, hkj, hne, hidx] using hk
      by_cases hc : splitRight w' = Function.update (splitRight w) j true ∧ splitRight w j = false
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, ← zpow_add₀ hsq_ne]
        congr 1
        have hz1 : spinZWeight w 0 (l + j.val) =
            spinZWeight (splitLeft w) 0 l + spinZWeight (splitRight w) 0 j.val := by
          unfold spinZWeight
          rw [sum_fin_two_mul]
          congr 1
          · apply Finset.sum_congr rfl; intro k _
            have hiff2 : (0 ≤ k.val ∧ k.val < l + j.val) ↔ (0 ≤ k.val ∧ k.val < l) := by omega
            rw [if_congr hiff2 rfl rfl]; rfl
          · apply Finset.sum_congr rfl; intro k _
            have hiff2 : (0 ≤ l + k.val ∧ l + k.val < l + j.val) ↔ (0 ≤ k.val ∧ k.val < j.val) := by
              omega
            rw [if_congr hiff2 rfl rfl]; rfl
        have hz2 : spinZWeight w (l + j.val + 1) (2 * l) =
            spinZWeight (splitRight w) (j.val + 1) l := by
          unfold spinZWeight
          rw [sum_fin_two_mul]
          have h1 : ∑ k : Fin l, (if l + j.val + 1 ≤ k.val ∧ k.val < 2 * l then
              (if w ⟨k.val, by omega⟩ = true then (-1 : ℤ) else 1) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro k _; rw [ite_eq_right (by omega)]
          rw [h1, zero_add]
          apply Finset.sum_congr rfl; intro k _
          have hiff2 : (l + j.val + 1 ≤ l + k.val ∧ l + k.val < 2 * l) ↔
              (j.val + 1 ≤ k.val ∧ k.val < l) := by omega
          rw [if_congr hiff2 rfl rfl]; rfl
        rw [hz1, hz2]; ring
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc, mul_zero]
    · apply Finset.sum_eq_zero
      intro j _
      have hnot : ¬ (w' = Function.update w ⟨l + j.val, by omega⟩ true ∧ w ⟨l + j.val, by omega⟩ = false) := by
        rintro ⟨h1, _⟩; apply hL; ext k
        have hne : (⟨k.val, by omega⟩ : Fin (2 * l)) ≠ ⟨l + j.val, by omega⟩ := by
          simp [Fin.ext_iff]; omega
        have hk := congrFun h1 ⟨k.val, by omega⟩
        simpa [splitLeft, hne] using hk
      rw [ite_eq_right hnot]

private theorem deltaSminus_twoKetNorm (l : ℕ) {q : ℝ} (hq : 0 < q) (pR : TwoSite l) :
    deltaSminus (2 * l) q *ᵥ twoKetNorm l q pR =
      ∑ pL : TwoSite l, F_mat l q pL pR • twoKetNorm l q pL := by
  ext w'
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_equiv (spinSplitEquiv l) _ (fun p =>
    deltaSminus (2 * l) q w' (joinSpin p.1 p.2) *
      (ketNormCoeff l q pR.1.val p.1 * ketNormCoeff l q pR.2.val p.2))
    (fun w => by
      have hj : joinSpin (splitLeft w) (splitRight w) = w := (spinSplitEquiv l).symm_apply_apply w
      simp [twoKetNorm, spinSplitEquiv, hj])]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (wL wR : SpinBasis l),
      deltaSminus (2 * l) q w' (joinSpin wL wR) *
          (ketNormCoeff l q pR.1.val wL * ketNormCoeff l q pR.2.val wR) =
        (if splitRight w' = wR then
          (deltaSminus l q (splitLeft w') wL * ketNormCoeff l q pR.1.val wL) *
            ((Real.sqrt q) ^ (-((l : ℤ) - 2 * pR.2.val)) * ketNormCoeff l q pR.2.val wR)
        else 0) +
        (if splitLeft w' = wL then
          ((Real.sqrt q) ^ ((l : ℤ) - 2 * pR.1.val) * ketNormCoeff l q pR.1.val wL) *
            (deltaSminus l q (splitRight w') wR * ketNormCoeff l q pR.2.val wR)
        else 0) := by
    intro wL wR
    rw [deltaSminus_two_site_split l hq]
    have hsl : splitLeft (joinSpin wL wR) = wL := by ext k; simp [splitLeft, joinSpin, k.isLt]
    have hsr : splitRight (joinSpin wL wR) = wR := by ext k; simp [splitRight, joinSpin]
    rw [hsl, hsr, add_mul]
    congr 1
    · split_ifs
      · by_cases hwR : hammingWeight wR = pR.2.val
        · rw [spinZWeight_full wR, hwR]; ring
        · simp [ketNormCoeff, ketCoeff, hwR]
      · ring
    · split_ifs
      · by_cases hwL : hammingWeight wL = pR.1.val
        · rw [spinZWeight_full wL, hwL]; ring
        · simp [ketNormCoeff, ketCoeff, hwL]
      · ring
  simp_rw [hterm, Finset.sum_add_distrib]
  -- Collapse the first sum on wR = splitRight w' and the second on wL = splitLeft w'
  have h1 :
      ∑ wL : SpinBasis l, ∑ wR : SpinBasis l,
          (if splitRight w' = wR then
            (deltaSminus l q (splitLeft w') wL * ketNormCoeff l q pR.1.val wL) *
              ((Real.sqrt q) ^ (-((l : ℤ) - 2 * pR.2.val)) * ketNormCoeff l q pR.2.val wR)
          else 0) =
        (if pR.1.val < l then
          (Real.sqrt q) ^ (-((l : ℤ) - 2 * pR.2.val)) * qIntNat q (l - pR.1.val) *
            ketNormCoeff l q (pR.1.val + 1) (splitLeft w') * ketNormCoeff l q pR.2.val (splitRight w')
        else 0) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
    have hmv := congrFun (deltaSminus_mulVec_ketNormCoeff l hq pR.1.val (Nat.lt_succ_iff.mp pR.1.isLt))
      (splitLeft w')
    simp only [Matrix.mulVec, dotProduct] at hmv
    rw [hmv]
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]; ring
    · simp
  have h2 :
      ∑ wL : SpinBasis l, ∑ wR : SpinBasis l,
          (if splitLeft w' = wL then
            ((Real.sqrt q) ^ ((l : ℤ) - 2 * pR.1.val) * ketNormCoeff l q pR.1.val wL) *
              (deltaSminus l q (splitRight w') wR * ketNormCoeff l q pR.2.val wR)
          else 0) =
        (if pR.2.val < l then
          (Real.sqrt q) ^ ((l : ℤ) - 2 * pR.1.val) * qIntNat q (l - pR.2.val) *
            ketNormCoeff l q pR.1.val (splitLeft w') * ketNormCoeff l q (pR.2.val + 1) (splitRight w')
        else 0) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    have hmv := congrFun (deltaSminus_mulVec_ketNormCoeff l hq pR.2.val (Nat.lt_succ_iff.mp pR.2.isLt))
      (splitRight w')
    simp only [Matrix.mulVec, dotProduct] at hmv
    rw [hmv]
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]; ring
    · simp
  rw [h1, h2]
  -- Expand RHS sum over pL : TwoSite l
  simp only [F_mat, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · by_cases hlt : pR.1.val < l
    · rw [ite_eq_left hlt]
      let target : TwoSite l := (⟨pR.1.val + 1, by omega⟩, pR.2)
      rw [Finset.sum_eq_single target]
      · simp only [target, and_self, ↓reduceIte, twoKetNorm]; ring
      · intro pL _ hne
        have hnot : ¬ (pL.1.val = pR.1.val + 1 ∧ pL.2 = pR.2) := by
          rintro ⟨ha, hb⟩; apply hne; exact Prod.ext (Fin.ext ha) hb
        rw [ite_eq_right hnot, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [ite_eq_right hlt]
      symm; apply Finset.sum_eq_zero; intro pL _
      have hnot : ¬ (pL.1.val = pR.1.val + 1 ∧ pL.2 = pR.2) := by
        rintro ⟨ha, _⟩; have := pL.1.isLt; omega
      rw [ite_eq_right hnot, zero_mul]
  · by_cases hlt : pR.2.val < l
    · rw [ite_eq_left hlt]
      let target : TwoSite l := (pR.1, ⟨pR.2.val + 1, by omega⟩)
      rw [Finset.sum_eq_single target]
      · simp only [target, and_self, ↓reduceIte, twoKetNorm]; ring
      · intro pL _ hne
        have hnot : ¬ (pL.1 = pR.1 ∧ pL.2.val = pR.2.val + 1) := by
          rintro ⟨ha, hb⟩; apply hne; exact Prod.ext ha (Fin.ext hb)
        rw [ite_eq_right hnot, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [ite_eq_right hlt]
      symm; apply Finset.sum_eq_zero; intro pL _
      have hnot : ¬ (pL.1 = pR.1 ∧ pL.2.val = pR.2.val + 1) := by
        rintro ⟨_, hb⟩; have := pL.2.isLt; omega
      rw [ite_eq_right hnot, zero_mul]

private theorem deltaSplus_twoKetNorm (l : ℕ) {q : ℝ} (hq : 0 < q) (pR : TwoSite l) :
    deltaSplus (2 * l) q *ᵥ twoKetNorm l q pR =
      ∑ pL : TwoSite l, E_mat l q pL pR • twoKetNorm l q pL := by
  ext w'
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, deltaSplus,
    Matrix.transpose_apply]
  rw [Fintype.sum_equiv (spinSplitEquiv l) _ (fun p =>
    deltaSminus (2 * l) q (joinSpin p.1 p.2) w' *
      (ketNormCoeff l q pR.1.val p.1 * ketNormCoeff l q pR.2.val p.2))
    (fun w => by
      have hj : joinSpin (splitLeft w) (splitRight w) = w := (spinSplitEquiv l).symm_apply_apply w
      simp [twoKetNorm, spinSplitEquiv, hj])]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (wL wR : SpinBasis l),
      deltaSminus (2 * l) q (joinSpin wL wR) w' *
          (ketNormCoeff l q pR.1.val wL * ketNormCoeff l q pR.2.val wR) =
        (if wR = splitRight w' then
          (deltaSplus l q (splitLeft w') wL * ketNormCoeff l q pR.1.val wL) *
            ((Real.sqrt q) ^ (-((l : ℤ) - 2 * pR.2.val)) * ketNormCoeff l q pR.2.val wR)
        else 0) +
        (if wL = splitLeft w' then
          ((Real.sqrt q) ^ ((l : ℤ) - 2 * pR.1.val) * ketNormCoeff l q pR.1.val wL) *
            (deltaSplus l q (splitRight w') wR * ketNormCoeff l q pR.2.val wR)
        else 0) := by
    intro wL wR
    rw [deltaSminus_two_site_split l hq]
    have hsl : splitLeft (joinSpin wL wR) = wL := by ext k; simp [splitLeft, joinSpin, k.isLt]
    have hsr : splitRight (joinSpin wL wR) = wR := by ext k; simp [splitRight, joinSpin]
    rw [hsl, hsr, add_mul]
    congr 1
    · split_ifs with hR
      · rw [← hR]
        by_cases hwR : hammingWeight wR = pR.2.val
        · rw [spinZWeight_full wR, hwR]; simp [deltaSplus]; ring
        · simp [ketNormCoeff, ketCoeff, hwR]
      · ring
    · split_ifs with hL
      · rw [← hL]
        by_cases hwL : hammingWeight wL = pR.1.val
        · rw [spinZWeight_full wL, hwL]; simp [deltaSplus]; ring
        · simp [ketNormCoeff, ketCoeff, hwL]
      · ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 :
      ∑ wL : SpinBasis l, ∑ wR : SpinBasis l,
          (if wR = splitRight w' then
            (deltaSplus l q (splitLeft w') wL * ketNormCoeff l q pR.1.val wL) *
              ((Real.sqrt q) ^ (-((l : ℤ) - 2 * pR.2.val)) * ketNormCoeff l q pR.2.val wR)
          else 0) =
        (if 0 < pR.1.val then
          (Real.sqrt q) ^ (-((l : ℤ) - 2 * pR.2.val)) * qIntNat q pR.1.val *
            ketNormCoeff l q (pR.1.val - 1) (splitLeft w') * ketNormCoeff l q pR.2.val (splitRight w')
        else 0) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
    have hmv := congrFun (deltaSplus_mulVec_ketNormCoeff l hq pR.1.val (Nat.lt_succ_iff.mp pR.1.isLt))
      (splitLeft w')
    simp only [Matrix.mulVec, dotProduct] at hmv
    rw [hmv]
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]; ring
    · simp
  have h2 :
      ∑ wL : SpinBasis l, ∑ wR : SpinBasis l,
          (if wL = splitLeft w' then
            ((Real.sqrt q) ^ ((l : ℤ) - 2 * pR.1.val) * ketNormCoeff l q pR.1.val wL) *
              (deltaSplus l q (splitRight w') wR * ketNormCoeff l q pR.2.val wR)
          else 0) =
        (if 0 < pR.2.val then
          (Real.sqrt q) ^ ((l : ℤ) - 2 * pR.1.val) * qIntNat q pR.2.val *
            ketNormCoeff l q pR.1.val (splitLeft w') * ketNormCoeff l q (pR.2.val - 1) (splitRight w')
        else 0) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    have hmv := congrFun (deltaSplus_mulVec_ketNormCoeff l hq pR.2.val (Nat.lt_succ_iff.mp pR.2.isLt))
      (splitRight w')
    simp only [Matrix.mulVec, dotProduct] at hmv
    rw [hmv]
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]; ring
    · simp
  rw [h1, h2]
  simp only [E_mat, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · by_cases hpos : 0 < pR.1.val
    · rw [ite_eq_left hpos]
      let target : TwoSite l := (⟨pR.1.val - 1, by omega⟩, pR.2)
      rw [Finset.sum_eq_single target]
      · have h1' : target.1.val + 1 = pR.1.val := by dsimp [target]; omega
        simp only [h1', target, and_self, ↓reduceIte, twoKetNorm]; ring
      · intro pL _ hne
        have hnot : ¬ (pL.1.val + 1 = pR.1.val ∧ pL.2 = pR.2) := by
          rintro ⟨ha, hb⟩; apply hne; exact Prod.ext (Fin.ext (by dsimp [target]; omega)) hb
        rw [ite_eq_right hnot, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [ite_eq_right hpos]
      symm; apply Finset.sum_eq_zero; intro pL _
      have hnot : ¬ (pL.1.val + 1 = pR.1.val ∧ pL.2 = pR.2) := by rintro ⟨ha, _⟩; omega
      rw [ite_eq_right hnot, zero_mul]
  · by_cases hpos : 0 < pR.2.val
    · rw [ite_eq_left hpos]
      let target : TwoSite l := (pR.1, ⟨pR.2.val - 1, by omega⟩)
      rw [Finset.sum_eq_single target]
      · have h2' : target.2.val + 1 = pR.2.val := by dsimp [target]; omega
        simp only [h2', target, and_self, ↓reduceIte, twoKetNorm]; ring
      · intro pL _ hne
        have hnot : ¬ (pL.1 = pR.1 ∧ pL.2.val + 1 = pR.2.val) := by
          rintro ⟨ha, hb⟩; apply hne; exact Prod.ext ha (Fin.ext (by dsimp [target]; omega))
        rw [ite_eq_right hnot, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [ite_eq_right hpos]
      symm; apply Finset.sum_eq_zero; intro pL _
      have hnot : ¬ (pL.1 = pR.1 ∧ pL.2.val + 1 = pR.2.val) := by rintro ⟨_, hb⟩; omega
      rw [ite_eq_right hnot, zero_mul]

private theorem twoKet_vecMul_deltaSminus (l : ℕ) {q : ℝ} (hq : 0 < q) (pL : TwoSite l) :
    twoKet l q pL ᵥ* deltaSminus (2 * l) q =
      ∑ pR : TwoSite l, F_mat l q pL pR • twoKet l q pR := by
  -- Use v ᵥ* M = Mᵀ *ᵥ v = deltaSplus *ᵥ twoKet, plus qBinom scaling
  have hscaling : ∀ p : TwoSite l,
      twoKet l q p = (qBinom q l p.1.val * qBinom q l p.2.val) • twoKetNorm l q p := by
    intro p
    ext w
    unfold twoKet twoKetNorm ketNormCoeff
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1 : qBinom q l p.1.val ≠ 0 := qBinom_ne_zero hq (Nat.lt_succ_iff.mp p.1.isLt)
    have h2 : qBinom q l p.2.val ≠ 0 := qBinom_ne_zero hq (Nat.lt_succ_iff.mp p.2.isLt)
    field_simp
  have hrel : ∀ pR : TwoSite l,
      (qBinom q l pL.1.val * qBinom q l pL.2.val) * E_mat l q pR pL =
        F_mat l q pL pR * (qBinom q l pR.1.val * qBinom q l pR.2.val) := by
    intro pR
    simp only [E_mat, F_mat, Matrix.of_apply, mul_add, add_mul]
    congr 1
    · by_cases hc : pR.1.val + 1 = pL.1.val ∧ pR.2 = pL.2
      · rcases hc with ⟨h1, h2⟩
        have hc' : pL.1.val = pR.1.val + 1 ∧ pL.2 = pR.2 := ⟨h1.symm, h2.symm⟩
        rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left hc', h2]
        have hstep := qBinom_step_up hq (l := l) (s := pR.1.val) (by omega)
        rw [h1] at hstep
        have hqb1 : qBinom q l pR.1.val ≠ 0 := qBinom_ne_zero hq (Nat.lt_succ_iff.mp pR.1.isLt)
        have hqb2 : qBinom q l pL.1.val ≠ 0 := qBinom_ne_zero hq (Nat.lt_succ_iff.mp pL.1.isLt)
        have hmul : qBinom q l pL.1.val * qIntNat q pL.1.val =
            qIntNat q (l - pR.1.val) * qBinom q l pR.1.val := by
          have := congrArg (fun x => qBinom q l pR.1.val * x * qBinom q l pL.1.val) hstep
          field_simp at this
          linarith
        calc
          qBinom q l pL.1.val * qBinom q l pL.2.val *
              ((Real.sqrt q) ^ (-((l : ℤ) - 2 * pL.2.val)) * qIntNat q pL.1.val)
              = (Real.sqrt q) ^ (-((l : ℤ) - 2 * pL.2.val)) * qBinom q l pL.2.val *
                  (qBinom q l pL.1.val * qIntNat q pL.1.val) := by ring
          _ = (Real.sqrt q) ^ (-((l : ℤ) - 2 * pL.2.val)) * qBinom q l pL.2.val *
                  (qIntNat q (l - pR.1.val) * qBinom q l pR.1.val) := by rw [hmul]
          _ = _ := by ring
      · have hc' : ¬ (pL.1.val = pR.1.val + 1 ∧ pL.2 = pR.2) := by
          rintro ⟨h1, h2⟩; exact hc ⟨h1.symm, h2.symm⟩
        rw [ite_eq_right hc, ite_eq_right hc']; ring
    · by_cases hc : pR.1 = pL.1 ∧ pR.2.val + 1 = pL.2.val
      · rcases hc with ⟨h1, h2⟩
        have hc' : pL.1 = pR.1 ∧ pL.2.val = pR.2.val + 1 := ⟨h1.symm, h2.symm⟩
        rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left hc', h1]
        have hstep := qBinom_step_up hq (l := l) (s := pR.2.val) (by omega)
        rw [h2] at hstep
        have hqb1 : qBinom q l pR.2.val ≠ 0 := qBinom_ne_zero hq (Nat.lt_succ_iff.mp pR.2.isLt)
        have hqb2 : qBinom q l pL.2.val ≠ 0 := qBinom_ne_zero hq (Nat.lt_succ_iff.mp pL.2.isLt)
        have hmul : qBinom q l pL.2.val * qIntNat q pL.2.val =
            qIntNat q (l - pR.2.val) * qBinom q l pR.2.val := by
          have := congrArg (fun x => qBinom q l pR.2.val * x * qBinom q l pL.2.val) hstep
          field_simp at this
          linarith
        calc
          qBinom q l pL.1.val * qBinom q l pL.2.val *
              ((Real.sqrt q) ^ ((l : ℤ) - 2 * pL.1.val) * qIntNat q pL.2.val)
              = (Real.sqrt q) ^ ((l : ℤ) - 2 * pL.1.val) * qBinom q l pL.1.val *
                  (qBinom q l pL.2.val * qIntNat q pL.2.val) := by ring
          _ = (Real.sqrt q) ^ ((l : ℤ) - 2 * pL.1.val) * qBinom q l pL.1.val *
                  (qIntNat q (l - pR.2.val) * qBinom q l pR.2.val) := by rw [hmul]
          _ = _ := by ring
      · have hc' : ¬ (pL.1 = pR.1 ∧ pL.2.val = pR.2.val + 1) := by
          rintro ⟨h1, h2⟩; exact hc ⟨h1.symm, h2.symm⟩
        rw [ite_eq_right hc, ite_eq_right hc']; ring
  have hvec : twoKet l q pL ᵥ* deltaSminus (2 * l) q = deltaSplus (2 * l) q *ᵥ twoKet l q pL := by
    ext w; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, deltaSplus, mul_comm]
  rw [hvec, hscaling pL, Matrix.mulVec_smul, deltaSplus_twoKetNorm l hq pL, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro pR _
  rw [smul_smul, hrel pR, ← smul_smul, ← hscaling pR]

private theorem twoKet_vecMul_deltaSplus (l : ℕ) {q : ℝ} (hq : 0 < q) (pL : TwoSite l) :
    twoKet l q pL ᵥ* deltaSplus (2 * l) q =
      ∑ pR : TwoSite l, E_mat l q pL pR • twoKet l q pR := by
  have hscaling : ∀ p : TwoSite l,
      twoKet l q p = (qBinom q l p.1.val * qBinom q l p.2.val) • twoKetNorm l q p := by
    intro p; ext w; unfold twoKet twoKetNorm ketNormCoeff
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1 : qBinom q l p.1.val ≠ 0 := qBinom_ne_zero hq (Nat.lt_succ_iff.mp p.1.isLt)
    have h2 : qBinom q l p.2.val ≠ 0 := qBinom_ne_zero hq (Nat.lt_succ_iff.mp p.2.isLt)
    field_simp
  have hrel : ∀ pR : TwoSite l,
      (qBinom q l pL.1.val * qBinom q l pL.2.val) * F_mat l q pR pL =
        E_mat l q pL pR * (qBinom q l pR.1.val * qBinom q l pR.2.val) := by
    intro pR
    simp only [E_mat, F_mat, Matrix.of_apply, mul_add, add_mul]
    congr 1
    · by_cases hc : pR.1.val = pL.1.val + 1 ∧ pR.2 = pL.2
      · rcases hc with ⟨h1, h2⟩
        have hc' : pL.1.val + 1 = pR.1.val ∧ pL.2 = pR.2 := ⟨h1.symm, h2.symm⟩
        rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left hc', h2]
        have hstep := qBinom_step_up hq (l := l) (s := pL.1.val) (by omega)
        rw [← h1] at hstep
        have hqb1 : qBinom q l pL.1.val ≠ 0 := qBinom_ne_zero hq (Nat.lt_succ_iff.mp pL.1.isLt)
        have hqb2 : qBinom q l pR.1.val ≠ 0 := qBinom_ne_zero hq (Nat.lt_succ_iff.mp pR.1.isLt)
        have hmul : qBinom q l pL.1.val * qIntNat q (l - pL.1.val) =
            qIntNat q pR.1.val * qBinom q l pR.1.val := by
          have := congrArg (fun x => qBinom q l pL.1.val * x * qBinom q l pR.1.val) hstep
          field_simp at this
          linarith
        calc
          qBinom q l pL.1.val * qBinom q l pL.2.val *
              ((Real.sqrt q) ^ (-((l : ℤ) - 2 * pL.2.val)) * qIntNat q (l - pL.1.val))
              = (Real.sqrt q) ^ (-((l : ℤ) - 2 * pL.2.val)) * qBinom q l pL.2.val *
                  (qBinom q l pL.1.val * qIntNat q (l - pL.1.val)) := by ring
          _ = (Real.sqrt q) ^ (-((l : ℤ) - 2 * pL.2.val)) * qBinom q l pL.2.val *
                  (qIntNat q pR.1.val * qBinom q l pR.1.val) := by rw [hmul]
          _ = _ := by ring
      · have hc' : ¬ (pL.1.val + 1 = pR.1.val ∧ pL.2 = pR.2) := by
          rintro ⟨h1, h2⟩; exact hc ⟨h1.symm, h2.symm⟩
        rw [ite_eq_right hc, ite_eq_right hc']; ring
    · by_cases hc : pR.1 = pL.1 ∧ pR.2.val = pL.2.val + 1
      · rcases hc with ⟨h1, h2⟩
        have hc' : pL.1 = pR.1 ∧ pL.2.val + 1 = pR.2.val := ⟨h1.symm, h2.symm⟩
        rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left hc', h1]
        have hstep := qBinom_step_up hq (l := l) (s := pL.2.val) (by omega)
        rw [← h2] at hstep
        have hqb1 : qBinom q l pL.2.val ≠ 0 := qBinom_ne_zero hq (Nat.lt_succ_iff.mp pL.2.isLt)
        have hqb2 : qBinom q l pR.2.val ≠ 0 := qBinom_ne_zero hq (Nat.lt_succ_iff.mp pR.2.isLt)
        have hmul : qBinom q l pL.2.val * qIntNat q (l - pL.2.val) =
            qIntNat q pR.2.val * qBinom q l pR.2.val := by
          have := congrArg (fun x => qBinom q l pL.2.val * x * qBinom q l pR.2.val) hstep
          field_simp at this
          linarith
        calc
          qBinom q l pL.1.val * qBinom q l pL.2.val *
              ((Real.sqrt q) ^ ((l : ℤ) - 2 * pL.1.val) * qIntNat q (l - pL.2.val))
              = (Real.sqrt q) ^ ((l : ℤ) - 2 * pL.1.val) * qBinom q l pL.1.val *
                  (qBinom q l pL.2.val * qIntNat q (l - pL.2.val)) := by ring
          _ = (Real.sqrt q) ^ ((l : ℤ) - 2 * pL.1.val) * qBinom q l pL.1.val *
                  (qIntNat q pR.2.val * qBinom q l pR.2.val) := by rw [hmul]
          _ = _ := by ring
      · have hc' : ¬ (pL.1 = pR.1 ∧ pL.2.val + 1 = pR.2.val) := by
          rintro ⟨h1, h2⟩; exact hc ⟨h1.symm, h2.symm⟩
        rw [ite_eq_right hc, ite_eq_right hc']; ring
  have hvec : twoKet l q pL ᵥ* deltaSplus (2 * l) q = deltaSminus (2 * l) q *ᵥ twoKet l q pL := by
    ext w; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, deltaSplus, mul_comm]
  rw [hvec, hscaling pL, Matrix.mulVec_smul, deltaSminus_twoKetNorm l hq pL, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro pR _
  rw [smul_smul, hrel pR, ← smul_smul, ← hscaling pR]

/-- Any spin-chain operator `X` commuting with `Δ^{(2l)}(S^±)` restricts to `EndUq l q`. -/
theorem fusedMatEl_mem_EndUq (l : ℕ) {q : ℝ} (hq : 0 < q)
    (X : Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ)
    (hFm : X * deltaSminus (2 * l) q = deltaSminus (2 * l) q * X)
    (hEp : X * deltaSplus (2 * l) q = deltaSplus (2 * l) q * X) :
    Matrix.toLin' (fusedMatEl l q X) ∈ EndUq l q := by
  have hcomm_mat : ∀ (A : Matrix (TwoSite l) (TwoSite l) ℝ)
      (D : Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ),
      X * D = D * X →
      (∀ pR, D *ᵥ twoKetNorm l q pR = ∑ pM, A pM pR • twoKetNorm l q pM) →
      (∀ pL, twoKet l q pL ᵥ* D = ∑ pM, A pL pM • twoKet l q pM) →
      fusedMatEl l q X * A = A * fusedMatEl l q X := by
    intro A D hXD hRight hLeft
    ext pL pR
    have h1 : (fusedMatEl l q X * A) pL pR =
        twoKet l q pL ⬝ᵥ ((X * D) *ᵥ twoKetNorm l q pR) := by
      rw [← Matrix.mulVec_mulVec, hRight pR]
      simp only [Matrix.mul_apply, fusedMatEl, Matrix.of_apply, Matrix.mulVec_sum, Matrix.mulVec_smul,
        dotProduct_sum, dotProduct_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro pM _
      simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w' _
      apply Finset.sum_congr rfl
      intro w _
      ring
    have h2 : (A * fusedMatEl l q X) pL pR =
        twoKet l q pL ⬝ᵥ ((D * X) *ᵥ twoKetNorm l q pR) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, hLeft pL, sum_dotProduct]
      simp only [Matrix.mul_apply, fusedMatEl, Matrix.of_apply, smul_dotProduct, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro pM _
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w' _
      apply Finset.sum_congr rfl
      intro w _
      ring
    rw [h1, h2, hXD]
  have hE := hcomm_mat (E_mat l q) (deltaSplus (2 * l) q) hEp
    (deltaSplus_twoKetNorm l hq) (twoKet_vecMul_deltaSplus l hq)
  have hF := hcomm_mat (F_mat l q) (deltaSminus (2 * l) q) hFm
    (deltaSminus_twoKetNorm l hq) (twoKet_vecMul_deltaSminus l hq)
  constructor
  · change Matrix.toLin' (fusedMatEl l q X) * Matrix.toLin' (E_mat l q) =
      Matrix.toLin' (E_mat l q) * Matrix.toLin' (fusedMatEl l q X)
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hE]
  · change Matrix.toLin' (fusedMatEl l q X) * Matrix.toLin' (F_mat l q) =
      Matrix.toLin' (F_mat l q) * Matrix.toLin' (fusedMatEl l q X)
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hF]

theorem fusedE_mem_EndUq (l r : ℕ) {q : ℝ} (hq : 0 < q) :
    Matrix.toLin' (fusedE l r q) ∈ EndUq l q :=
  fusedMatEl_mem_EndUq l hq (diamondOp l r q)
    (diamondOp_comm_delta l r hq).1 (diamondOp_comm_delta l r hq).2

theorem fusedBraid_mem_EndUq (l m : ℕ) {q : ℝ} (hq : 0 < q) :
    Matrix.toLin' (fusedBraid l m q) ∈ EndUq l q :=
  fusedMatEl_mem_EndUq l hq (rectBraid l m q)
    (rectBraid_comm_delta l m hq).1 (rectBraid_comm_delta l m hq).2

/-! ### Lemma 4.1: Uniform all-`q > 0` weight decomposition and `finrank (EndUq l q) = l + 1` -/

/-- Weight subspace `W_N = {v : TwoSiteVec l | ∀ p, p.1.val + p.2.val ≠ N → v p = 0}`. -/
noncomputable def weightSpace (l N : ℕ) : Submodule ℝ (TwoSiteVec l) where
  carrier := {v | ∀ p : TwoSite l, p.1.val + p.2.val ≠ N → v p = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} ha hb p hp => by simp [ha p hp, hb p hp]
  smul_mem' := fun c {a} ha p hp => by simp [ha p hp]

private theorem E_op_apply (l : ℕ) (q : ℝ) (v : TwoSiteVec l) (p : TwoSite l) :
    E_op l q v p =
      (if h : p.1.val < l then
        (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (p.1.val + 1) *
          v (⟨p.1.val + 1, by omega⟩, p.2)
      else 0) +
      (if h : p.2.val < l then
        (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (p.2.val + 1) *
          v (p.1, ⟨p.2.val + 1, by omega⟩)
      else 0) := by
  change (E_mat l q *ᵥ v) p = _
  simp only [Matrix.mulVec, dotProduct, E_mat, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · by_cases hlt : p.1.val < l
    · rw [dite_eq_left hlt]
      let target : TwoSite l := (⟨p.1.val + 1, by omega⟩, p.2)
      rw [Finset.sum_eq_single target]
      · simp [target]
      · intro pR _ hne
        have hnot : ¬ (p.1.val + 1 = pR.1.val ∧ p.2 = pR.2) := by
          rintro ⟨h1, h2⟩; apply hne; exact Prod.ext (Fin.ext h1.symm) h2.symm
        rw [ite_eq_right hnot, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [dite_eq_right hlt]
      apply Finset.sum_eq_zero; intro pR _
      have hnot : ¬ (p.1.val + 1 = pR.1.val ∧ p.2 = pR.2) := by
        rintro ⟨h1, _⟩; have := pR.1.isLt; omega
      rw [ite_eq_right hnot, zero_mul]
  · by_cases hlt : p.2.val < l
    · rw [dite_eq_left hlt]
      let target : TwoSite l := (p.1, ⟨p.2.val + 1, by omega⟩)
      rw [Finset.sum_eq_single target]
      · simp [target]
      · intro pR _ hne
        have hnot : ¬ (p.1 = pR.1 ∧ p.2.val + 1 = pR.2.val) := by
          rintro ⟨h1, h2⟩; apply hne; exact Prod.ext h1.symm (Fin.ext h2.symm)
        rw [ite_eq_right hnot, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [dite_eq_right hlt]
      apply Finset.sum_eq_zero; intro pR _
      have hnot : ¬ (p.1 = pR.1 ∧ p.2.val + 1 = pR.2.val) := by
        rintro ⟨_, h2⟩; have := pR.2.isLt; omega
      rw [ite_eq_right hnot, zero_mul]

private theorem F_op_apply (l : ℕ) (q : ℝ) (v : TwoSiteVec l) (p : TwoSite l) :
    F_op l q v p =
      (if h : 0 < p.1.val then
        (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (l - (p.1.val - 1)) *
          v (⟨p.1.val - 1, by omega⟩, p.2)
      else 0) +
      (if h : 0 < p.2.val then
        (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (l - (p.2.val - 1)) *
          v (p.1, ⟨p.2.val - 1, by omega⟩)
      else 0) := by
  change (F_mat l q *ᵥ v) p = _
  simp only [Matrix.mulVec, dotProduct, F_mat, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · by_cases hpos : 0 < p.1.val
    · rw [dite_eq_left hpos]
      let target : TwoSite l := (⟨p.1.val - 1, by omega⟩, p.2)
      rw [Finset.sum_eq_single target]
      · have h1 : p.1.val = target.1.val + 1 := by dsimp [target]; omega
        rw [ite_eq_left ⟨h1, rfl⟩]
      · intro pR _ hne
        have hnot : ¬ (p.1.val = pR.1.val + 1 ∧ p.2 = pR.2) := by
          rintro ⟨h1, h2⟩; apply hne; exact Prod.ext (Fin.ext (by dsimp [target]; omega)) h2.symm
        rw [ite_eq_right hnot, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [dite_eq_right hpos]
      apply Finset.sum_eq_zero; intro pR _
      have hnot : ¬ (p.1.val = pR.1.val + 1 ∧ p.2 = pR.2) := by rintro ⟨h1, _⟩; omega
      rw [ite_eq_right hnot, zero_mul]
  · by_cases hpos : 0 < p.2.val
    · rw [dite_eq_left hpos]
      let target : TwoSite l := (p.1, ⟨p.2.val - 1, by omega⟩)
      rw [Finset.sum_eq_single target]
      · have h2 : p.2.val = target.2.val + 1 := by dsimp [target]; omega
        rw [ite_eq_left ⟨rfl, h2⟩]
      · intro pR _ hne
        have hnot : ¬ (p.1 = pR.1 ∧ p.2.val = pR.2.val + 1) := by
          rintro ⟨h1, h2⟩; apply hne; exact Prod.ext h1.symm (Fin.ext (by dsimp [target]; omega))
        rw [ite_eq_right hnot, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [dite_eq_right hpos]
      apply Finset.sum_eq_zero; intro pR _
      have hnot : ¬ (p.1 = pR.1 ∧ p.2.val = pR.2.val + 1) := by rintro ⟨_, h2⟩; omega
      rw [ite_eq_right hnot, zero_mul]

private theorem E_op_maps_weightSpace {l N : ℕ} {q : ℝ} {v : TwoSiteVec l}
    (hv : v ∈ weightSpace l (N + 1)) : E_op l q v ∈ weightSpace l N := by
  intro p hp
  rw [E_op_apply]
  have h1 : (if h : p.1.val < l then
      (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (p.1.val + 1) *
        v (⟨p.1.val + 1, by omega⟩, p.2) else 0) = 0 := by
    split_ifs with hlt
    · rw [hv (⟨p.1.val + 1, by omega⟩, p.2) (by dsimp; omega), mul_zero]
    · rfl
  have h2 : (if h : p.2.val < l then
      (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (p.2.val + 1) *
        v (p.1, ⟨p.2.val + 1, by omega⟩) else 0) = 0 := by
    split_ifs with hlt
    · rw [hv (p.1, ⟨p.2.val + 1, by omega⟩) (by dsimp; omega), mul_zero]
    · rfl
  rw [h1, h2, add_zero]

private theorem E_op_weightSpace_zero {l : ℕ} {q : ℝ} {v : TwoSiteVec l}
    (hv : v ∈ weightSpace l 0) : E_op l q v = 0 := by
  ext p
  rw [E_op_apply, Pi.zero_apply]
  have h1 : (if h : p.1.val < l then
      (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (p.1.val + 1) *
        v (⟨p.1.val + 1, by omega⟩, p.2) else 0) = 0 := by
    split_ifs with hlt
    · rw [hv (⟨p.1.val + 1, by omega⟩, p.2) (by dsimp; omega), mul_zero]
    · rfl
  have h2 : (if h : p.2.val < l then
      (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (p.2.val + 1) *
        v (p.1, ⟨p.2.val + 1, by omega⟩) else 0) = 0 := by
    split_ifs with hlt
    · rw [hv (p.1, ⟨p.2.val + 1, by omega⟩) (by dsimp; omega), mul_zero]
    · rfl
  rw [h1, h2, add_zero]

private theorem F_op_maps_weightSpace {l N : ℕ} {q : ℝ} {v : TwoSiteVec l}
    (hv : v ∈ weightSpace l N) : F_op l q v ∈ weightSpace l (N + 1) := by
  intro p hp
  rw [F_op_apply]
  have h1 : (if h : 0 < p.1.val then
      (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (l - (p.1.val - 1)) *
        v (⟨p.1.val - 1, by omega⟩, p.2) else 0) = 0 := by
    split_ifs with hpos
    · rw [hv (⟨p.1.val - 1, by omega⟩, p.2) (by dsimp; omega), mul_zero]
    · rfl
  have h2 : (if h : 0 < p.2.val then
      (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (l - (p.2.val - 1)) *
        v (p.1, ⟨p.2.val - 1, by omega⟩) else 0) = 0 := by
    split_ifs with hpos
    · rw [hv (p.1, ⟨p.2.val - 1, by omega⟩) (by dsimp; omega), mul_zero]
    · rfl
  rw [h1, h2, add_zero]

private theorem F_op_pow_maps_weightSpace {l N : ℕ} {q : ℝ} {v : TwoSiteVec l}
    (hv : v ∈ weightSpace l N) (n : ℕ) : (F_op l q ^ n) v ∈ weightSpace l (N + n) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    simpa [Nat.add_assoc] using F_op_maps_weightSpace ih

private theorem weightSpace_eq_zero_of_gt {l N : ℕ} (hN : 2 * l < N) {v : TwoSiteVec l}
    (hv : v ∈ weightSpace l N) : v = 0 := by
  ext p
  exact hv p (by have := p.1.isLt; have := p.2.isLt; omega)

/-- Exact commutator `[E, F]` on `TwoSiteVec l`, valid uniformly for all `q > 0` (including `q = 1`). -/
private theorem comm_E_F_apply (l : ℕ) {q : ℝ} (hq : 0 < q) (v : TwoSiteVec l) (p : TwoSite l) :
    (E_op l q * F_op l q - F_op l q * E_op l q) v p =
      qInt q (2 * ((l : ℤ) - (p.1.val + p.2.val))) * v p := by
  have hsq_ne : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply]
  rw [E_op_apply, F_op_apply]
  -- Split E(Fv) and F(Ev) into their 4 terms
  let e1 : TwoSiteVec l → ℝ := fun u =>
    if h : p.1.val < l then
      (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (p.1.val + 1) *
        u (⟨p.1.val + 1, by omega⟩, p.2)
    else 0
  let e2 : TwoSiteVec l → ℝ := fun u =>
    if h : p.2.val < l then
      (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (p.2.val + 1) *
        u (p.1, ⟨p.2.val + 1, by omega⟩)
    else 0
  let f1 : TwoSiteVec l → ℝ := fun u =>
    if h : 0 < p.1.val then
      (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (l - (p.1.val - 1)) *
        u (⟨p.1.val - 1, by omega⟩, p.2)
    else 0
  let f2 : TwoSiteVec l → ℝ := fun u =>
    if h : 0 < p.2.val then
      (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (l - (p.2.val - 1)) *
        u (p.1, ⟨p.2.val - 1, by omega⟩)
    else 0
  change (e1 (F_op l q v) + e2 (F_op l q v)) - (f1 (E_op l q v) + f2 (E_op l q v)) = _
  -- Evaluate each of the 4 pieces
  have he1 : e1 (F_op l q v) =
      q ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (p.1.val + 1) * qIntNat q (l - p.1.val) * v p +
      (if h : p.1.val < l ∧ 0 < p.2.val then
        (Real.sqrt q) ^ (2 * (p.2.val : ℤ) - 2 * (p.1.val : ℤ) - 2) *
          qIntNat q (p.1.val + 1) * qIntNat q (l - (p.2.val - 1)) *
          v (⟨p.1.val + 1, by omega⟩, ⟨p.2.val - 1, by omega⟩)
      else 0) := by
    dsimp only [e1]
    by_cases h1 : p.1.val < l
    · rw [dite_eq_left h1, F_op_apply, mul_add]
      congr 1
      · have hpos : 0 < p.1.val + 1 := Nat.succ_pos _
        rw [dite_eq_left hpos]
        have hpt : ((⟨p.1.val + 1 - 1, by omega⟩, p.2) : TwoSite l) = p := by
          ext <;> simp
        rw [hpt, Nat.add_sub_cancel]
        have hsq2 : (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) *
            (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) = q ^ (-((l : ℤ) - 2 * p.2.val)) := by
          rw [← zpow_add₀ hsq_ne, ← sqrt_zpow_two_mul hq]
          congr 1; ring
        calc
          (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (p.1.val + 1) *
              ((Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (l - p.1.val) * v p)
              = ((Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) *
                  (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val))) *
                  qIntNat q (p.1.val + 1) * qIntNat q (l - p.1.val) * v p := by ring
          _ = _ := by rw [hsq2]
      · by_cases h2 : 0 < p.2.val
        · rw [dite_eq_left h2, dite_eq_left ⟨h1, h2⟩]
          have hsq2 : (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) *
              (Real.sqrt q) ^ ((l : ℤ) - 2 * ((p.1.val + 1 : ℕ) : ℤ)) =
              (Real.sqrt q) ^ (2 * (p.2.val : ℤ) - 2 * (p.1.val : ℤ) - 2) := by
            rw [← zpow_add₀ hsq_ne]; congr 1; push_cast; ring
          calc
            (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (p.1.val + 1) *
                ((Real.sqrt q) ^ ((l : ℤ) - 2 * ((p.1.val + 1 : ℕ) : ℤ)) *
                  qIntNat q (l - (p.2.val - 1)) *
                  v (⟨p.1.val + 1, by omega⟩, ⟨p.2.val - 1, by omega⟩))
                = ((Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) *
                    (Real.sqrt q) ^ ((l : ℤ) - 2 * ((p.1.val + 1 : ℕ) : ℤ))) *
                    qIntNat q (p.1.val + 1) * qIntNat q (l - (p.2.val - 1)) *
                    v (⟨p.1.val + 1, by omega⟩, ⟨p.2.val - 1, by omega⟩) := by ring
            _ = _ := by rw [hsq2]
        · rw [dite_eq_right h2, dite_eq_right (fun h => h2 h.2), mul_zero]
    · have hEq : p.1.val = l := by have := p.1.isLt; omega
      rw [dite_eq_right h1, dite_eq_right (fun h => h1 h.1), hEq, Nat.sub_self, qIntNat_zero]
      ring
  have hf2 : f2 (E_op l q v) =
      q ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (l - p.2.val + 1) * qIntNat q p.2.val * v p +
      (if h : p.1.val < l ∧ 0 < p.2.val then
        (Real.sqrt q) ^ (2 * (p.2.val : ℤ) - 2 * (p.1.val : ℤ) - 2) *
          qIntNat q (p.1.val + 1) * qIntNat q (l - (p.2.val - 1)) *
          v (⟨p.1.val + 1, by omega⟩, ⟨p.2.val - 1, by omega⟩)
      else 0) := by
    dsimp only [f2]
    by_cases h2 : 0 < p.2.val
    · rw [dite_eq_left h2, E_op_apply, mul_add, add_comm]
      congr 1
      · have hlt : p.2.val - 1 < l := by have := p.2.isLt; omega
        rw [dite_eq_left hlt]
        have hpt : ((p.1, ⟨p.2.val - 1 + 1, by omega⟩) : TwoSite l) = p := by
          ext; rfl; dsimp; omega
        have hval1 : p.2.val - 1 + 1 = p.2.val := by omega
        have hval2 : l - (p.2.val - 1) = l - p.2.val + 1 := by have := p.2.isLt; omega
        rw [hpt, hval1, hval2]
        have hsq2 : (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) *
            (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) = q ^ ((l : ℤ) - 2 * p.1.val) := by
          rw [← zpow_add₀ hsq_ne, ← sqrt_zpow_two_mul hq]; congr 1; ring
        calc
          (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (l - p.2.val + 1) *
              ((Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q p.2.val * v p)
              = ((Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) *
                  (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val)) *
                  qIntNat q (l - p.2.val + 1) * qIntNat q p.2.val * v p := by ring
          _ = _ := by rw [hsq2]
      · by_cases h1 : p.1.val < l
        · rw [dite_eq_left h1, dite_eq_left ⟨h1, h2⟩]
          have hsq2 : (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) *
              (Real.sqrt q) ^ (-((l : ℤ) - 2 * ((p.2.val - 1 : ℕ) : ℤ))) =
              (Real.sqrt q) ^ (2 * (p.2.val : ℤ) - 2 * (p.1.val : ℤ) - 2) := by
            rw [← zpow_add₀ hsq_ne]; congr 1; zify [h2]; ring
          calc
            (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (l - (p.2.val - 1)) *
                ((Real.sqrt q) ^ (-((l : ℤ) - 2 * ((p.2.val - 1 : ℕ) : ℤ))) *
                  qIntNat q (p.1.val + 1) *
                  v (⟨p.1.val + 1, by omega⟩, ⟨p.2.val - 1, by omega⟩))
                = ((Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) *
                    (Real.sqrt q) ^ (-((l : ℤ) - 2 * ((p.2.val - 1 : ℕ) : ℤ)))) *
                    qIntNat q (p.1.val + 1) * qIntNat q (l - (p.2.val - 1)) *
                    v (⟨p.1.val + 1, by omega⟩, ⟨p.2.val - 1, by omega⟩) := by ring
            _ = _ := by rw [hsq2]
        · rw [dite_eq_right h1, dite_eq_right (fun h => h1 h.1), mul_zero]
    · have h0 : p.2.val = 0 := by omega
      rw [dite_eq_right h2, dite_eq_right (fun h => h2 h.2), h0, qIntNat_zero]
      ring
  have he2 : e2 (F_op l q v) =
      q ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (p.2.val + 1) * qIntNat q (l - p.2.val) * v p +
      (if h : 0 < p.1.val ∧ p.2.val < l then
        (Real.sqrt q) ^ (2 * (p.2.val : ℤ) - 2 * (p.1.val : ℤ) + 2) *
          qIntNat q (p.2.val + 1) * qIntNat q (l - (p.1.val - 1)) *
          v (⟨p.1.val - 1, by omega⟩, ⟨p.2.val + 1, by omega⟩)
      else 0) := by
    dsimp only [e2]
    by_cases h2 : p.2.val < l
    · rw [dite_eq_left h2, F_op_apply, mul_add, add_comm]
      congr 1
      · have hpos : 0 < p.2.val + 1 := Nat.succ_pos _
        rw [dite_eq_left hpos]
        have hpt : ((p.1, ⟨p.2.val + 1 - 1, by omega⟩) : TwoSite l) = p := by
          ext <;> simp
        rw [hpt, Nat.add_sub_cancel]
        have hsq2 : (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) *
            (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) = q ^ ((l : ℤ) - 2 * p.1.val) := by
          rw [← zpow_add₀ hsq_ne, ← sqrt_zpow_two_mul hq]; congr 1; ring
        calc
          (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (p.2.val + 1) *
              ((Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (l - p.2.val) * v p)
              = ((Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) *
                  (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val)) *
                  qIntNat q (p.2.val + 1) * qIntNat q (l - p.2.val) * v p := by ring
          _ = _ := by rw [hsq2]
      · by_cases h1 : 0 < p.1.val
        · rw [dite_eq_left h1, dite_eq_left ⟨h1, h2⟩]
          have hsq2 : (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) *
              (Real.sqrt q) ^ (-((l : ℤ) - 2 * ((p.2.val + 1 : ℕ) : ℤ))) =
              (Real.sqrt q) ^ (2 * (p.2.val : ℤ) - 2 * (p.1.val : ℤ) + 2) := by
            rw [← zpow_add₀ hsq_ne]; congr 1; push_cast; ring
          calc
            (Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (p.2.val + 1) *
                ((Real.sqrt q) ^ (-((l : ℤ) - 2 * ((p.2.val + 1 : ℕ) : ℤ))) *
                  qIntNat q (l - (p.1.val - 1)) *
                  v (⟨p.1.val - 1, by omega⟩, ⟨p.2.val + 1, by omega⟩))
                = ((Real.sqrt q) ^ ((l : ℤ) - 2 * p.1.val) *
                    (Real.sqrt q) ^ (-((l : ℤ) - 2 * ((p.2.val + 1 : ℕ) : ℤ)))) *
                    qIntNat q (p.2.val + 1) * qIntNat q (l - (p.1.val - 1)) *
                    v (⟨p.1.val - 1, by omega⟩, ⟨p.2.val + 1, by omega⟩) := by ring
            _ = _ := by rw [hsq2]
        · rw [dite_eq_right h1, dite_eq_right (fun h => h1 h.1), mul_zero]
    · have hEq : p.2.val = l := by have := p.2.isLt; omega
      rw [dite_eq_right h2, dite_eq_right (fun h => h2 h.2), hEq, Nat.sub_self, qIntNat_zero]
      ring
  have hf1 : f1 (E_op l q v) =
      q ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (l - p.1.val + 1) * qIntNat q p.1.val * v p +
      (if h : 0 < p.1.val ∧ p.2.val < l then
        (Real.sqrt q) ^ (2 * (p.2.val : ℤ) - 2 * (p.1.val : ℤ) + 2) *
          qIntNat q (p.2.val + 1) * qIntNat q (l - (p.1.val - 1)) *
          v (⟨p.1.val - 1, by omega⟩, ⟨p.2.val + 1, by omega⟩)
      else 0) := by
    dsimp only [f1]
    by_cases h1 : 0 < p.1.val
    · rw [dite_eq_left h1, E_op_apply, mul_add]
      congr 1
      · have hlt : p.1.val - 1 < l := by have := p.1.isLt; omega
        rw [dite_eq_left hlt]
        have hpt : ((⟨p.1.val - 1 + 1, by omega⟩, p.2) : TwoSite l) = p := by
          ext; dsimp; omega; rfl
        have hval1 : p.1.val - 1 + 1 = p.1.val := by omega
        have hval2 : l - (p.1.val - 1) = l - p.1.val + 1 := by have := p.1.isLt; omega
        rw [hpt, hval1, hval2]
        have hsq2 : (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) *
            (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) = q ^ (-((l : ℤ) - 2 * p.2.val)) := by
          rw [← zpow_add₀ hsq_ne, ← sqrt_zpow_two_mul hq]; congr 1; ring
        calc
          (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (l - p.1.val + 1) *
              ((Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q p.1.val * v p)
              = ((Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) *
                  (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val))) *
                  qIntNat q (l - p.1.val + 1) * qIntNat q p.1.val * v p := by ring
          _ = _ := by rw [hsq2]
      · by_cases h2 : p.2.val < l
        · rw [dite_eq_left h2, dite_eq_left ⟨h1, h2⟩]
          have hsq2 : (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) *
              (Real.sqrt q) ^ ((l : ℤ) - 2 * ((p.1.val - 1 : ℕ) : ℤ)) =
              (Real.sqrt q) ^ (2 * (p.2.val : ℤ) - 2 * (p.1.val : ℤ) + 2) := by
            rw [← zpow_add₀ hsq_ne]; congr 1; zify [h1]; ring
          calc
            (Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (l - (p.1.val - 1)) *
                ((Real.sqrt q) ^ ((l : ℤ) - 2 * ((p.1.val - 1 : ℕ) : ℤ)) *
                  qIntNat q (p.2.val + 1) *
                  v (⟨p.1.val - 1, by omega⟩, ⟨p.2.val + 1, by omega⟩))
                = ((Real.sqrt q) ^ (-((l : ℤ) - 2 * p.2.val)) *
                    (Real.sqrt q) ^ ((l : ℤ) - 2 * ((p.1.val - 1 : ℕ) : ℤ))) *
                    qIntNat q (p.2.val + 1) * qIntNat q (l - (p.1.val - 1)) *
                    v (⟨p.1.val - 1, by omega⟩, ⟨p.2.val + 1, by omega⟩) := by ring
            _ = _ := by rw [hsq2]
        · rw [dite_eq_right h2, dite_eq_right (fun h => h2 h.2), mul_zero]
    · have h0 : p.1.val = 0 := by omega
      rw [dite_eq_right h1, dite_eq_right (fun h => h1 h.1), h0, qIntNat_zero]
      ring
  rw [he1, he2, hf1, hf2]
  have hc1 : qIntNat q (p.1.val + 1) * qIntNat q (l - p.1.val) -
      qIntNat q (l - p.1.val + 1) * qIntNat q p.1.val = qInt q ((l : ℤ) - 2 * p.1.val) := by
    have hle : p.1.val ≤ l := Nat.lt_succ_iff.mp p.1.isLt
    have h := qInt_comm_id hq (l : ℤ) (p.1.val : ℤ)
    rw [show (l : ℤ) - p.1.val = ((l - p.1.val : ℕ) : ℤ) by zify [hle],
      show (p.1.val : ℤ) + 1 = ((p.1.val + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((l - p.1.val : ℕ) : ℤ) + 1 = ((l - p.1.val + 1 : ℕ) : ℤ) by push_cast; ring,
      qInt_ofNat, qInt_ofNat, qInt_ofNat, qInt_ofNat] at h
    linarith
  have hc2 : qIntNat q (p.2.val + 1) * qIntNat q (l - p.2.val) -
      qIntNat q (l - p.2.val + 1) * qIntNat q p.2.val = qInt q ((l : ℤ) - 2 * p.2.val) := by
    have hle : p.2.val ≤ l := Nat.lt_succ_iff.mp p.2.isLt
    have h := qInt_comm_id hq (l : ℤ) (p.2.val : ℤ)
    rw [show (l : ℤ) - p.2.val = ((l - p.2.val : ℕ) : ℤ) by zify [hle],
      show (p.2.val : ℤ) + 1 = ((p.2.val + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((l - p.2.val : ℕ) : ℤ) + 1 = ((l - p.2.val + 1 : ℕ) : ℤ) by push_cast; ring,
      qInt_ofNat, qInt_ofNat, qInt_ofNat, qInt_ofNat] at h
    linarith
  have hadd := qInt_add' hq ((l : ℤ) - 2 * p.1.val) ((l : ℤ) - 2 * p.2.val)
  rw [show ((l : ℤ) - 2 * p.1.val) + ((l : ℤ) - 2 * p.2.val) =
      2 * ((l : ℤ) - (p.1.val + p.2.val)) by ring] at hadd
  calc
    (q ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (p.1.val + 1) * qIntNat q (l - p.1.val) * v p + _ +
        (q ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (p.2.val + 1) * qIntNat q (l - p.2.val) * v p + _)) -
      (q ^ (-((l : ℤ) - 2 * p.2.val)) * qIntNat q (l - p.1.val + 1) * qIntNat q p.1.val * v p + _ +
        (q ^ ((l : ℤ) - 2 * p.1.val) * qIntNat q (l - p.2.val + 1) * qIntNat q p.2.val * v p + _))
        = (q ^ (-((l : ℤ) - 2 * p.2.val)) *
            (qIntNat q (p.1.val + 1) * qIntNat q (l - p.1.val) -
              qIntNat q (l - p.1.val + 1) * qIntNat q p.1.val) +
          q ^ ((l : ℤ) - 2 * p.1.val) *
            (qIntNat q (p.2.val + 1) * qIntNat q (l - p.2.val) -
              qIntNat q (l - p.2.val + 1) * qIntNat q p.2.val)) * v p := by ring
    _ = (q ^ (-((l : ℤ) - 2 * p.2.val)) * qInt q ((l : ℤ) - 2 * p.1.val) +
          q ^ ((l : ℤ) - 2 * p.1.val) * qInt q ((l : ℤ) - 2 * p.2.val)) * v p := by rw [hc1, hc2]
    _ = qInt q (2 * ((l : ℤ) - (p.1.val + p.2.val))) * v p := by rw [← hadd]

private theorem comm_E_F_weightSpace {l N : ℕ} {q : ℝ} (hq : 0 < q) {v : TwoSiteVec l}
    (hv : v ∈ weightSpace l N) :
    (E_op l q * F_op l q - F_op l q * E_op l q) v = qInt q (2 * ((l : ℤ) - N)) • v := by
  ext p
  rw [comm_E_F_apply l hq v p, Pi.smul_apply, smul_eq_mul]
  by_cases hp : p.1.val + p.2.val = N
  · have hcast : (p.1.val : ℤ) + (p.2.val : ℤ) = (N : ℤ) := by exact_mod_cast hp
    rw [hcast]
  · rw [hv p hp, mul_zero, mul_zero]

private theorem E_op_F_op_pow {l N : ℕ} {q : ℝ} (hq : 0 < q) (v : TwoSiteVec l)
    (hvW : v ∈ weightSpace l N) (hvE : E_op l q v = 0) :
    ∀ n : ℕ, 1 ≤ n →
      E_op l q ((F_op l q ^ n) v) =
        (qIntNat q n * qInt q (2 * ((l : ℤ) - N) - n + 1)) • (F_op l q ^ (n - 1)) v := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, pow_one, pow_zero, one_apply_eq_self, Nat.sub_self,
        qIntNat_one, one_mul]
      have hcomm := comm_E_F_weightSpace hq hvW
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, hvE, map_zero, sub_zero] at hcomm
      simpa using hcomm
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hcomm := comm_E_F_weightSpace hq (F_op_pow_maps_weightSpace (q := q) hvW (k + 1))
      simp only [LinearMap.sub_apply, mul_apply_eq_comp] at hcomm
      have hEF : E_op l q ((F_op l q ^ (k + 2)) v) =
          F_op l q (E_op l q ((F_op l q ^ (k + 1)) v)) +
            qInt q (2 * ((l : ℤ) - ((N + (k + 1) : ℕ) : ℤ))) • (F_op l q ^ (k + 1)) v := by
        have hstep : (F_op l q ^ (k + 2)) v = F_op l q ((F_op l q ^ (k + 1)) v) := by
          rw [pow_succ', mul_apply_eq_comp]
        rw [hstep, ← hcomm]
        abel
      rw [hEF, ih hk1, map_smul]
      have hFpow : F_op l q ((F_op l q ^ (k + 1 - 1)) v) = (F_op l q ^ (k + 1)) v := by
        rw [Nat.add_sub_cancel, ← mul_apply_eq_comp, ← pow_succ']
      rw [hFpow, ← add_smul, Nat.add_sub_cancel]
      congr 1
      have hsum1 := qInt_sum_step hq ((l : ℤ) - N) (k + 1)
      have hsum2 := qInt_sum_step hq ((l : ℤ) - N) (k + 2)
      rw [Finset.sum_range_succ, hsum1] at hsum2
      have harg : 2 * ((l : ℤ) - ((N + (k + 1) : ℕ) : ℤ)) =
          2 * (((l : ℤ) - N) - ((k + 1 : ℕ) : ℤ)) := by push_cast; ring
      rw [harg, ← hsum2]

private theorem E_op_pow_F_op_pow {l N : ℕ} {q : ℝ} (hq : 0 < q) (v : TwoSiteVec l)
    (hvW : v ∈ weightSpace l N) (hvE : E_op l q v = 0) (m n : ℕ) :
    (E_op l q ^ m) ((F_op l q ^ n) v) =
      if m ≤ n then
        (∏ j ∈ Finset.range m,
          qIntNat q (n - j) * qInt q (2 * ((l : ℤ) - N) - ((n - j : ℕ) : ℤ) + 1)) •
          (F_op l q ^ (n - m)) v
      else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    by_cases hmn : m + 1 ≤ n
    · have hle : m ≤ n := by omega
      rw [ite_eq_left hle, ite_eq_left hmn, map_smul, E_op_F_op_pow hq v hvW hvE (n - m) (by omega),
        smul_smul, Finset.prod_range_succ]
      have hsub : n - m - 1 = n - (m + 1) := by omega
      rw [hsub]
    · rw [ite_eq_right hmn]
      by_cases hle : m ≤ n
      · have heq : m = n := by omega
        subst heq
        rw [ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_apply_eq_self, map_smul, hvE, smul_zero]
      · rw [ite_eq_right hle, map_zero]

private theorem finrank_weightSpace (l N : ℕ) (hN : N ≤ l) :
    Module.finrank ℝ (weightSpace l N) = N + 1 := by
  let e : weightSpace l N ≃ₗ[ℝ] (Fin (N + 1) → ℝ) :=
    { toFun := fun v j => v.1 (⟨j.val, by omega⟩, ⟨N - j.val, by omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun p => if h : p.1.val + p.2.val = N then f ⟨p.1.val, by omega⟩ else 0,
         fun p hp => by simp [hp]⟩
      left_inv := fun v => by
        apply Subtype.ext
        funext p
        dsimp
        by_cases hp : p.1.val + p.2.val = N
        · rw [dite_eq_left hp]
          exact congrArg v.1 (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)))
        · rw [dite_eq_right hp, v.2 p hp]
      right_inv := fun f => by
        ext j
        dsimp
        have h : j.val + (N - j.val) = N := by omega
        simp [h] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private theorem exists_hwVec (l : ℕ) (q : ℝ) (k : Fin (l + 1)) :
    ∃ v : TwoSiteVec l, v ∈ weightSpace l k.val ∧ E_op l q v = 0 ∧ v ≠ 0 := by
  by_cases hk0 : k.val = 0
  · refine ⟨Pi.single (⟨0, Nat.succ_pos l⟩, ⟨0, Nat.succ_pos l⟩) 1, ?_, ?_, ?_⟩
    · intro p hp
      rw [hk0] at hp
      have hne : p ≠ (⟨0, Nat.succ_pos l⟩, ⟨0, Nat.succ_pos l⟩) := by
        intro h; subst h; simp at hp
      exact Pi.single_eq_of_ne hne _
    · apply E_op_weightSpace_zero
      intro p hp
      have hne : p ≠ (⟨0, Nat.succ_pos l⟩, ⟨0, Nat.succ_pos l⟩) := by
        intro h; subst h; simp at hp
      exact Pi.single_eq_of_ne hne _
    · intro h
      have := congrFun h (⟨0, Nat.succ_pos l⟩, ⟨0, Nat.succ_pos l⟩)
      simp at this
  · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
    have hkl : k.val ≤ l := Nat.lt_succ_iff.mp k.isLt
    let E_res : weightSpace l k.val →ₗ[ℝ] weightSpace l (k.val - 1) :=
      { toFun := fun v =>
          ⟨E_op l q v.1, by
            have hv : v.1 ∈ weightSpace l ((k.val - 1) + 1) := by
              rw [Nat.sub_add_cancel hk1]; exact v.2
            exact E_op_maps_weightSpace hv⟩
        map_add' := fun u v => by ext p; simp
        map_smul' := fun c v => by ext p; simp }
    have hrn := LinearMap.finrank_range_add_finrank_ker E_res
    rw [finrank_weightSpace l k.val hkl] at hrn
    have hrle : Module.finrank ℝ (LinearMap.range E_res) ≤ k.val := by
      calc Module.finrank ℝ (LinearMap.range E_res)
          ≤ Module.finrank ℝ (weightSpace l (k.val - 1)) := Submodule.finrank_le _
        _ = (k.val - 1) + 1 := finrank_weightSpace l (k.val - 1) (by omega)
        _ = k.val := Nat.sub_add_cancel hk1
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker E_res) := by omega
    have hne_bot : LinearMap.ker E_res ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    refine ⟨v.1, v.2, ?_, ?_⟩
    · have h0 : E_res v = 0 := LinearMap.mem_ker.mp hv_mem
      exact congrArg Subtype.val h0
    · intro h0; apply hv_ne; exact Subtype.ext h0

private noncomputable def hwVec (l : ℕ) (q : ℝ) (k : Fin (l + 1)) : TwoSiteVec l :=
  Classical.choose (exists_hwVec l q k)

private theorem hwVec_mem (l : ℕ) (q : ℝ) (k : Fin (l + 1)) :
    hwVec l q k ∈ weightSpace l k.val := (Classical.choose_spec (exists_hwVec l q k)).1

private theorem hwVec_E_zero (l : ℕ) (q : ℝ) (k : Fin (l + 1)) :
    E_op l q (hwVec l q k) = 0 := (Classical.choose_spec (exists_hwVec l q k)).2.1

private theorem hwVec_ne_zero (l : ℕ) (q : ℝ) (k : Fin (l + 1)) :
    hwVec l q k ≠ 0 := (Classical.choose_spec (exists_hwVec l q k)).2.2

/-- Index type for the Clebsch-Gordan basis `{(k, n) | 0 ≤ k ≤ l, 0 ≤ n ≤ 2(l - k)}`. -/
private abbrev CGIdx (l : ℕ) := Σ k : Fin (l + 1), Fin (2 * (l - k.val) + 1)

private theorem card_CGIdx (l : ℕ) : Fintype.card (CGIdx l) = (l + 1) * (l + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∀ n : ℕ, ∑ k : Fin (n + 1), (2 * (n - k.val) + 1) = (n + 1) * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_succ]
      have htail : ∑ k : Fin (n + 1), (2 * (n + 1 - (k.succ).val) + 1) =
          ∑ k : Fin (n + 1), (2 * (n - k.val) + 1) := by
        apply Finset.sum_congr rfl; intro k _
        simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      rw [htail, ih]
      simp only [Fin.val_zero, Nat.sub_zero]
      ring
  exact hsum l

private noncomputable def cgVec (l : ℕ) (q : ℝ) (x : CGIdx l) : TwoSiteVec l :=
  (F_op l q ^ x.2.val) (hwVec l q x.1)

private theorem cgVec_mem_weightSpace (l : ℕ) (q : ℝ) (x : CGIdx l) :
    cgVec l q x ∈ weightSpace l (x.1.val + x.2.val) :=
  F_op_pow_maps_weightSpace (hwVec_mem l q x.1) x.2.val

private theorem cgVec_E_pow_self_pos (l : ℕ) {q : ℝ} (hq : 0 < q) (x : CGIdx l) :
    0 < ∏ j ∈ Finset.range x.2.val,
      qIntNat q (x.2.val - j) * qInt q (2 * ((l : ℤ) - x.1.val) - ((x.2.val - j : ℕ) : ℤ) + 1) := by
  apply Finset.prod_pos
  intro j hj
  have hjlt : j < x.2.val := Finset.mem_range.mp hj
  have hx2 : x.2.val ≤ 2 * (l - x.1.val) := Nat.lt_succ_iff.mp x.2.isLt
  have hx1 : x.1.val ≤ l := Nat.lt_succ_iff.mp x.1.isLt
  have hle : j ≤ x.2.val := le_of_lt hjlt
  exact mul_pos (qIntNat_pos hq (by omega))
    (qInt_pos hq (by zify [hle]; omega))

private noncomputable def projW (l N : ℕ) : TwoSiteVec l →ₗ[ℝ] TwoSiteVec l where
  toFun v p := if p.1.val + p.2.val = N then v p else 0
  map_add' u v := by
    ext p; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private theorem projW_of_mem {l N M : ℕ} {v : TwoSiteVec l} (hv : v ∈ weightSpace l M) :
    projW l N v = if M = N then v else 0 := by
  ext p
  simp only [projW, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hMN : M = N
  · subst hMN; rw [ite_eq_left rfl]
    by_cases hp : p.1.val + p.2.val = M
    · rw [ite_eq_left hp]
    · rw [ite_eq_right hp, hv p hp]
  · rw [ite_eq_right hMN, Pi.zero_apply]
    by_cases hp : p.1.val + p.2.val = N
    · rw [ite_eq_left hp, hv p (by omega)]
    · rw [ite_eq_right hp]

private theorem cgVec_linearIndependent (l : ℕ) {q : ℝ} (hq : 0 < q) :
    LinearIndependent ℝ (cgVec l q) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  let S : Finset (CGIdx l) := Finset.univ.filter (fun x => g x ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  obtain ⟨x₀, hx₀S, hx₀max⟩ := Finset.exists_max_image S (fun x => x.2.val) hSne
  have hgx₀ : g x₀ ≠ 0 := (Finset.mem_filter.mp hx₀S).2
  let N₀ : ℕ := x₀.1.val + x₀.2.val
  have hproj : (E_op l q ^ x₀.2.val) (projW l N₀ (∑ x : CGIdx l, g x • cgVec l q x)) = 0 := by
    rw [hg, map_zero, map_zero]
  rw [map_sum, map_sum] at hproj
  have hterm : ∀ x : CGIdx l,
      (E_op l q ^ x₀.2.val) (projW l N₀ (g x • cgVec l q x)) =
        if x = x₀ then
          (g x₀ * ∏ j ∈ Finset.range x₀.2.val,
            qIntNat q (x₀.2.val - j) *
              qInt q (2 * ((l : ℤ) - x₀.1.val) - ((x₀.2.val - j : ℕ) : ℤ) + 1)) •
            hwVec l q x₀.1
        else 0 := by
    intro x
    rw [map_smul, map_smul, projW_of_mem (cgVec_mem_weightSpace l q x)]
    by_cases hxx₀ : x = x₀
    · subst hxx₀
      rw [ite_eq_left rfl, ite_eq_left rfl]
      unfold cgVec
      rw [E_op_pow_F_op_pow hq (hwVec l q x.1) (hwVec_mem l q x.1) (hwVec_E_zero l q x.1),
        ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_apply_eq_self, smul_smul]
    · rw [ite_eq_right hxx₀]
      by_cases hgx : g x = 0
      · rw [hgx, zero_smul]
      · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgx⟩
        have hle : x.2.val ≤ x₀.2.val := hx₀max x hxS
        by_cases hwt : x.1.val + x.2.val = N₀
        · have hlt : x.2.val < x₀.2.val := by
            by_contra hge
            have heq2 : x.2.val = x₀.2.val := by omega
            have heq1 : x.1.val = x₀.1.val := by dsimp [N₀] at hwt; omega
            apply hxx₀
            have hk : x.1 = x₀.1 := Fin.ext heq1
            cases x with
            | mk x1 x2 =>
              cases x₀ with
              | mk y1 y2 =>
                dsimp at hk heq2
                subst hk
                congr
                exact Fin.ext heq2
          rw [ite_eq_left hwt]
          unfold cgVec
          rw [E_op_pow_F_op_pow hq (hwVec l q x.1) (hwVec_mem l q x.1) (hwVec_E_zero l q x.1),
            ite_eq_right (by omega), smul_zero]
        · rw [ite_eq_right hwt, map_zero, smul_zero]
  simp_rw [hterm] at hproj
  rw [Finset.sum_ite_eq' Finset.univ x₀, ite_eq_left (Finset.mem_univ x₀)] at hproj
  have hprod_pos := cgVec_E_pow_self_pos l hq x₀
  have hsc_ne : g x₀ * ∏ j ∈ Finset.range x₀.2.val,
      qIntNat q (x₀.2.val - j) *
        qInt q (2 * ((l : ℤ) - x₀.1.val) - ((x₀.2.val - j : ℕ) : ℤ) + 1) ≠ 0 :=
    mul_ne_zero hgx₀ (ne_of_gt hprod_pos)
  exact hwVec_ne_zero l q x₀.1 ((smul_eq_zero.mp hproj).resolve_left hsc_ne)

private noncomputable def cgBasis (l : ℕ) {q : ℝ} (hq : 0 < q) :
    Module.Basis (CGIdx l) ℝ (TwoSiteVec l) :=
  basisOfLinearIndependentOfCardEqFinrank (cgVec_linearIndependent l hq) (by
    rw [card_CGIdx, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin])

private theorem hw_line_unique (l : ℕ) {q : ℝ} (hq : 0 < q) (k : Fin (l + 1))
    {v : TwoSiteVec l} (hvW : v ∈ weightSpace l k.val) (hvE : E_op l q v = 0) :
    ∃ μ : ℝ, v = μ • hwVec l q k := by
  let b := cgBasis l hq
  let c : CGIdx l → ℝ := fun x => b.repr v x
  have hv_exp : v = ∑ x : CGIdx l, c x • cgVec l q x := by
    have h := (b.sum_repr v).symm
    simpa [b, cgBasis, c] using h
  -- First show c x = 0 whenever x.1.val + x.2.val ≠ k.val
  have hwt_only : ∀ x : CGIdx l, x.1.val + x.2.val ≠ k.val → c x = 0 := by
    have hproj : projW l k.val v = v := by
      rw [projW_of_mem hvW, ite_eq_left rfl]
    have hdiff : ∑ x : CGIdx l,
        (c x - if x.1.val + x.2.val = k.val then c x else 0) • cgVec l q x = 0 := by
      have h1 : projW l k.val (∑ x : CGIdx l, c x • cgVec l q x) =
          ∑ x : CGIdx l, (if x.1.val + x.2.val = k.val then c x else 0) • cgVec l q x := by
        rw [map_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [map_smul, projW_of_mem (cgVec_mem_weightSpace l q x)]
        split_ifs <;> simp
      rw [← hv_exp, hproj] at h1
      calc ∑ x : CGIdx l, (c x - if x.1.val + x.2.val = k.val then c x else 0) • cgVec l q x
          = (∑ x : CGIdx l, c x • cgVec l q x) -
              ∑ x : CGIdx l, (if x.1.val + x.2.val = k.val then c x else 0) • cgVec l q x := by
            simp only [sub_smul, Finset.sum_sub_distrib]
        _ = v - v := by rw [← hv_exp, ← h1]
        _ = 0 := sub_self v
    have hzero := (Fintype.linearIndependent_iff.mp (cgVec_linearIndependent l hq)) _ hdiff
    intro x hne
    have hx := hzero x
    rw [ite_eq_right hne, sub_zero] at hx
    exact hx
  -- Next show c x = 0 whenever 0 < x.2.val
  have hzero_pos : ∀ x : CGIdx l, 0 < x.2.val → c x = 0 := by
    by_contra h
    push Not at h
    let S : Finset (CGIdx l) := Finset.univ.filter (fun x => c x ≠ 0 ∧ 0 < x.2.val)
    have hSne : S.Nonempty := by
      obtain ⟨x, hxpos, hcx⟩ := h
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx, hxpos⟩⟩
    obtain ⟨x₀, hx₀S, hx₀max⟩ := Finset.exists_max_image S (fun x => x.2.val) hSne
    have hcx₀ : c x₀ ≠ 0 := (Finset.mem_filter.mp hx₀S).2.1
    have hx₀pos : 0 < x₀.2.val := (Finset.mem_filter.mp hx₀S).2.2
    have hx₀wt : x₀.1.val + x₀.2.val = k.val := by
      by_contra hne; exact hcx₀ (hwt_only x₀ hne)
    have hEv : (E_op l q ^ x₀.2.val) v = 0 := by
      have h1 : x₀.2.val = (x₀.2.val - 1) + 1 := by omega
      rw [h1, pow_succ, mul_apply_eq_comp, hvE, map_zero]
    rw [hv_exp, map_sum] at hEv
    have hterm : ∀ x : CGIdx l, (E_op l q ^ x₀.2.val) (c x • cgVec l q x) =
        if x = x₀ then
          (c x₀ * ∏ j ∈ Finset.range x₀.2.val,
            qIntNat q (x₀.2.val - j) *
              qInt q (2 * ((l : ℤ) - x₀.1.val) - ((x₀.2.val - j : ℕ) : ℤ) + 1)) •
            hwVec l q x₀.1
        else 0 := by
      intro x
      rw [map_smul]
      by_cases hxx₀ : x = x₀
      · subst hxx₀; rw [ite_eq_left rfl]
        unfold cgVec
        rw [E_op_pow_F_op_pow hq (hwVec l q x.1) (hwVec_mem l q x.1) (hwVec_E_zero l q x.1),
          ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_apply_eq_self, smul_smul]
      · rw [ite_eq_right hxx₀]
        by_cases hcx : c x = 0
        · rw [hcx, zero_smul]
        · have hxwt : x.1.val + x.2.val = k.val := by
            by_contra hne; exact hcx (hwt_only x hne)
          have hlt : x.2.val < x₀.2.val := by
            by_cases hx2p : 0 < x.2.val
            · have hle : x.2.val ≤ x₀.2.val :=
                hx₀max x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx, hx2p⟩)
              by_contra hge
              have heq2 : x.2.val = x₀.2.val := by omega
              have heq1 : x.1.val = x₀.1.val := by omega
              apply hxx₀
              have hk : x.1 = x₀.1 := Fin.ext heq1
              cases x with
              | mk x1 x2 =>
                cases x₀ with
                | mk y1 y2 =>
                  dsimp at hk heq2; subst hk; congr; exact Fin.ext heq2
            · omega
          unfold cgVec
          rw [E_op_pow_F_op_pow hq (hwVec l q x.1) (hwVec_mem l q x.1) (hwVec_E_zero l q x.1),
            ite_eq_right (by omega), smul_zero]
    simp_rw [hterm] at hEv
    rw [Finset.sum_ite_eq' Finset.univ x₀, ite_eq_left (Finset.mem_univ x₀)] at hEv
    have hsc_ne := mul_ne_zero hcx₀ (ne_of_gt (cgVec_E_pow_self_pos l hq x₀))
    exact hwVec_ne_zero l q x₀.1 ((smul_eq_zero.mp hEv).resolve_left hsc_ne)
  -- Only x = ⟨k, ⟨0, _⟩⟩ survives
  let xk : CGIdx l := ⟨k, ⟨0, Nat.succ_pos _⟩⟩
  refine ⟨c xk, ?_⟩
  rw [hv_exp, Finset.sum_eq_single xk]
  · simp [xk, cgVec]
  · intro x _ hne
    by_cases hx2 : 0 < x.2.val
    · rw [hzero_pos x hx2, zero_smul]
    · have hx20 : x.2.val = 0 := by omega
      have hne_wt : x.1.val + x.2.val ≠ k.val := by
        intro heq; apply hne
        have hk : x.1 = k := Fin.ext (by omega)
        cases x with
        | mk x1 x2 =>
          dsimp at hk hx20; subst hk; congr; exact Fin.ext hx20
      rw [hwt_only x hne_wt, zero_smul]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem endUq_preserves_weightSpace {l N : ℕ} {q : ℝ} (hq : 0 < q)
    {T : Module.End ℝ (TwoSiteVec l)} (hT : T ∈ EndUq l q)
    {v : TwoSiteVec l} (hv : v ∈ weightSpace l N) : T v ∈ weightSpace l N := by
  intro p hp
  have hcomm : T * (E_op l q * F_op l q - F_op l q * E_op l q) =
      (E_op l q * F_op l q - F_op l q * E_op l q) * T := by
    rcases hT with ⟨hE, hF⟩
    simp only [mul_sub, sub_mul, ← mul_assoc, hE, hF]
    rw [mul_assoc (E_op l q), hF, ← mul_assoc (E_op l q), mul_assoc (F_op l q), hE,
      ← mul_assoc (F_op l q)]
  have happ := congrFun (congrArg (fun f : Module.End ℝ (TwoSiteVec l) => f v) hcomm) p
  simp only [mul_apply_eq_comp] at happ
  rw [comm_E_F_weightSpace hq hv, map_smul, Pi.smul_apply, smul_eq_mul,
    comm_E_F_apply l hq (T v) p] at happ
  have harg_ne : (2 * ((l : ℤ) - (N : ℤ))) ≠ 2 * ((l : ℤ) - (p.1.val + p.2.val)) := by omega
  have hval_ne : qInt q (2 * ((l : ℤ) - N)) ≠ qInt q (2 * ((l : ℤ) - (p.1.val + p.2.val))) :=
    fun heq => harg_ne ((qInt_strictMono hq).injective heq)
  have hmul : (qInt q (2 * ((l : ℤ) - N)) - qInt q (2 * ((l : ℤ) - (p.1.val + p.2.val)))) *
      T v p = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hval_ne)

private theorem finrank_EndUq_le (l : ℕ) {q : ℝ} (hq : 0 < q) :
    Module.finrank ℝ (EndUq l q) ≤ l + 1 := by
  have hmu : ∀ (T : EndUq l q) (k : Fin (l + 1)), ∃ μ : ℝ, T.1 (hwVec l q k) = μ • hwVec l q k := by
    intro T k
    refine hw_line_unique l hq k (endUq_preserves_weightSpace hq T.2 (hwVec_mem l q k)) ?_
    have hE := congrArg (fun f : Module.End ℝ (TwoSiteVec l) => f (hwVec l q k)) T.2.1
    simp only [mul_apply_eq_comp, hwVec_E_zero, map_zero] at hE
    exact hE.symm
  let evFun : EndUq l q → (Fin (l + 1) → ℝ) := fun T k => Classical.choose (hmu T k)
  have hev_spec : ∀ T k, T.1 (hwVec l q k) = evFun T k • hwVec l q k :=
    fun T k => Classical.choose_spec (hmu T k)
  let evLin : EndUq l q →ₗ[ℝ] (Fin (l + 1) → ℝ) :=
    { toFun := evFun
      map_add' := fun T₁ T₂ => by
        ext k
        have h1 : (T₁ + T₂).1 (hwVec l q k) = (evFun T₁ k + evFun T₂ k) • hwVec l q k := by
          change T₁.1 (hwVec l q k) + T₂.1 (hwVec l q k) = _
          rw [hev_spec T₁ k, hev_spec T₂ k, add_smul]
        have h2 := hev_spec (T₁ + T₂) k
        have hsub : (evFun (T₁ + T₂) k - (evFun T₁ k + evFun T₂ k)) • hwVec l q k = 0 := by
          rw [sub_smul, ← h2, ← h1, sub_self]
        have := (smul_eq_zero.mp hsub).resolve_right (hwVec_ne_zero l q k)
        simp only [Pi.add_apply]; linarith
      map_smul' := fun c T => by
        ext k
        have h1 : (c • T).1 (hwVec l q k) = (c * evFun T k) • hwVec l q k := by
          change c • T.1 (hwVec l q k) = _
          rw [hev_spec T k, smul_smul]
        have h2 := hev_spec (c • T) k
        have hsub : (evFun (c • T) k - c * evFun T k) • hwVec l q k = 0 := by
          rw [sub_smul, ← h2, ← h1, sub_self]
        have := (smul_eq_zero.mp hsub).resolve_right (hwVec_ne_zero l q k)
        simpa using sub_eq_zero.mp this }
  have hinj : Function.Injective evLin := by
    rw [injective_iff_map_eq_zero]
    intro T hT0
    ext1
    apply (cgBasis l hq).ext
    intro x
    simp only [cgBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
    unfold cgVec
    have hcommF : ∀ n : ℕ, T.1 ((F_op l q ^ n) (hwVec l q x.1)) =
        (F_op l q ^ n) (T.1 (hwVec l q x.1)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ← mul_apply_eq_comp T.1, T.2.2,
          mul_apply_eq_comp, ih, ← mul_apply_eq_comp, ← pow_succ']
    rw [hcommF x.2.val, hev_spec T x.1]
    have h0 : evFun T x.1 = 0 := congrFun hT0 x.1
    rw [h0, zero_smul, map_zero]
    rfl
  calc Module.finrank ℝ (EndUq l q)
      ≤ Module.finrank ℝ (Fin (l + 1) → ℝ) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = l + 1 := Module.finrank_fin_fun ℝ

/-! ### Lemma 4.2: Upper-triangular fused basis and completion of Lemma 4.1 -/

/-- Lemma 4.2 (Eq. 4.4): Exact evaluation of `fusedE l k q` on column `|0, l⟩`. -/
theorem lemma4_2_fusedE_column_0l (l : ℕ) (hl : 1 ≤ l) {q : ℝ} (hq : 0 < q)
    (r k : Fin (l + 1)) :
    fusedE l k.val q (r, ⟨l - r.val, by omega⟩) (⟨0, by omega⟩, ⟨l, by omega⟩) =
      if r.val ≤ k.val then
        (-1 : ℝ) ^ r.val * q ^ ((r.val : ℤ) * ((l : ℤ) - k.val + 1) - k.val) * qBinom q k.val r.val
      else 0 := by
  by_cases hk0 : k.val = 0
  · rw [hk0, fusedE_zero l hq]
    simp only [Matrix.one_apply]
    by_cases hr0 : r.val = 0
    · have hpair : ((r, ⟨l - r.val, by omega⟩) : TwoSite l) = (⟨0, by omega⟩, ⟨l, by omega⟩) := by
        ext <;> dsimp <;> omega
      rw [ite_eq_left hpair, ite_eq_left (by omega), hr0]; simp [qBinom_zero_right hq]
    · have hpair : ((r, ⟨l - r.val, by omega⟩) : TwoSite l) ≠ (⟨0, by omega⟩, ⟨l, by omega⟩) := by
        intro h; apply hr0; have := congrArg (fun p : TwoSite l => p.1.val) h; exact this
      rw [ite_eq_right hpair, ite_eq_right (by omega)]
  · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
    have hkl : k.val ≤ l := Nat.lt_succ_iff.mp k.isLt
    rw [prop2_3_closed_form l k.val hl hk1 hkl q hq r ⟨l - r.val, by omega⟩
      ⟨0, by omega⟩ ⟨l, by omega⟩]
    have hcons : r.val + (l - r.val) = 0 + l := by have := r.isLt; omega
    dsimp only
    rw [ite_eq_left hcons, qBinom_zero_right hq, qBinom_self hq, mul_one, div_one]
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, qBinom_zero_right hq,
        qBinomInt_ofNat, mul_one]
      have hqbi0 : qBinomInt q k.val 0 = 1 := by
        change qBinomInt q k.val ((0 : ℕ) : ℤ) = 1
        rw [qBinomInt_ofNat, qBinom_zero_right hq]
      have hsub : ((l : ℤ) - k.val) = ((l - k.val : ℕ) : ℤ) := by zify [hkl]
      have hqb_ll : qBinomInt q (l - k.val) (0 + (l : ℤ) - k.val) = 1 := by
        rw [zero_add, hsub, qBinomInt_ofNat, qBinom_self hq]
      rw [hqbi0, hqb_ll, mul_one, mul_one]
      have hsign : (-1 : ℝ) ^ (((l - r.val : ℕ) : ℤ) - (l : ℤ)) = (-1 : ℝ) ^ r.val := by
        have hle : r.val ≤ l := Nat.lt_succ_iff.mp r.isLt
        rw [show ((l - r.val : ℕ) : ℤ) - (l : ℤ) = -(r.val : ℤ) by zify [hle]; ring,
          zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
      have hexp : ((r.val : ℤ) - k.val) * ((l : ℤ) + 1) + (k.val : ℤ) * ((l : ℤ) - r.val) =
          (r.val : ℤ) * ((l : ℤ) - k.val + 1) - k.val := by ring
      rw [hsign, hexp]
      by_cases hrk : r.val ≤ k.val
      · rw [ite_eq_left hrk]; ring
      · rw [ite_eq_right hrk, qBinom_eq_zero_of_lt q (by omega)]; ring
    · intro a _ ha0
      have hneg : (0 : ℤ) - (a : ℤ) < 0 := by omega
      rw [Nat.cast_zero, qBinomInt_eq_zero_of_neg q _ hneg]; ring
    · intro h; exact False.elim (h (Finset.mem_range.mpr (Nat.succ_pos _)))

/-- Upper-triangular injectivity on column `|0, l⟩`: if a linear combination of `fusedE l k q`
vanishes on `(r, l - r; 0, l)` for all `r`, all coefficients vanish. -/
theorem eq_zero_of_fusedE_sum_column_0l_zero (l : ℕ) (hl : 1 ≤ l) {q : ℝ} (hq : 0 < q)
    (g : Fin (l + 1) → ℝ)
    (h : ∀ r : Fin (l + 1),
      (∑ k : Fin (l + 1), g k • fusedE l k.val q)
        (r, ⟨l - r.val, by omega⟩) (⟨0, by omega⟩, ⟨l, by omega⟩) = 0) :
    ∀ k : Fin (l + 1), g k = 0 := by
  have hdown : ∀ t : ℕ, (ht : t ≤ l) → g ⟨l - t, by omega⟩ = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      let r : Fin (l + 1) := ⟨l - t, by omega⟩
      have hr := h r
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hr
      have hterm : ∀ k : Fin (l + 1),
          g k * fusedE l k.val q (r, ⟨l - r.val, by omega⟩) (⟨0, by omega⟩, ⟨l, by omega⟩) =
            if k = r then
              g r * ((-1 : ℝ) ^ r.val * q ^ ((r.val : ℤ) * ((l : ℤ) - r.val + 1) - r.val))
            else 0 := by
        intro k
        rw [lemma4_2_fusedE_column_0l l hl hq r k]
        by_cases hkr : k = r
        · subst hkr; rw [ite_eq_left rfl, ite_eq_left le_rfl, qBinom_self hq, mul_one]
        · rw [ite_eq_right hkr]
          by_cases hrk : r.val ≤ k.val
          · have hlt : r.val < k.val := by
              by_contra hle; apply hkr; exact Fin.ext (by omega)
            have ht' : l - k.val < t := by dsimp [r] at hlt; omega
            have hgk : g k = 0 := by
              have := ih (l - k.val) ht' (by omega)
              have hk_eq : (⟨l - (l - k.val), by omega⟩ : Fin (l + 1)) = k := by
                ext; dsimp; have := k.isLt; omega
              rwa [hk_eq] at this
            rw [hgk, zero_mul]
          · rw [ite_eq_right hrk, mul_zero]
      simp_rw [hterm] at hr
      rw [Finset.sum_ite_eq' Finset.univ r, ite_eq_left (Finset.mem_univ r)] at hr
      have hdiag_ne : (-1 : ℝ) ^ r.val * q ^ ((r.val : ℤ) * ((l : ℤ) - r.val + 1) - r.val) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt (zpow_pos hq _))
      exact (mul_eq_zero.mp hr).resolve_right hdiag_ne
  intro k
  have hk := hdown (l - k.val) (by omega)
  have hkeq : (⟨l - (l - k.val), by omega⟩ : Fin (l + 1)) = k := by
    ext; dsimp; have := k.isLt; omega
  rwa [hkeq] at hk

private theorem fusedE_linearIndependent_end (l : ℕ) (hl : 1 ≤ l) {q : ℝ} (hq : 0 < q) :
    LinearIndependent ℝ (fun k : Fin (l + 1) => Matrix.toLin' (fusedE l k.val q)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmat : ∑ k : Fin (l + 1), g k • fusedE l k.val q = 0 := by
    have hlin : Matrix.toLin' (∑ k : Fin (l + 1), g k • fusedE l k.val q) = 0 := by
      rw [map_sum]
      simp_rw [map_smul]
      exact hg
    exact Matrix.toLin'.injective (by simpa using hlin)
  exact eq_zero_of_fusedE_sum_column_0l_zero l hl hq g (fun r => by rw [hmat]; rfl)

theorem fusedE_linearIndependent (l : ℕ) (hl : 1 ≤ l) {q : ℝ} (hq : 0 < q) :
    LinearIndependent ℝ
      (fun k : Fin (l + 1) => (⟨Matrix.toLin' (fusedE l k.val q), fusedE_mem_EndUq l k.val hq⟩ : EndUq l q)) :=
  LinearIndependent.of_comp (EndUq l q).subtype (fusedE_linearIndependent_end l hl hq)

/-- Lemma 4.1 (Eq. 4.3): Uniform all-`q > 0` dimension `dim End_{U_q(sl_2)}(V_{l/2} ⊗ V_{l/2}) = l + 1`. -/
theorem lemma4_1_end_uq_finrank (l : ℕ) (hl : 1 ≤ l) (q : ℝ) (hq : 0 < q) :
    Module.finrank ℝ (EndUq l q) = l + 1 := by
  have hle : Module.finrank ℝ (EndUq l q) ≤ l + 1 := finrank_EndUq_le l hq
  have hsub : Submodule.span ℝ (Set.range (fun k : Fin (l + 1) => Matrix.toLin' (fusedE l k.val q))) ≤
      EndUq l q := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact fusedE_mem_EndUq l k.val hq
  have hge : l + 1 ≤ Module.finrank ℝ (EndUq l q) := by
    have hsp := finrank_span_eq_card (fusedE_linearIndependent_end l hl hq)
    rw [Fintype.card_fin] at hsp
    have hmono := Submodule.finrank_mono hsub
    exact hsp ▸ hmono
  exact le_antisymm hle hge

/-- Lemma 4.2 (basis expansion): every element of `EndUq l q` is a linear combination of `fusedE l k q`. -/
theorem endUq_eq_span_fusedE (l : ℕ) (hl : 1 ≤ l) {q : ℝ} (hq : 0 < q)
    {M : Matrix (TwoSite l) (TwoSite l) ℝ} (hM : Matrix.toLin' M ∈ EndUq l q) :
    ∃ α : Fin (l + 1) → ℝ, M = ∑ k : Fin (l + 1), α k • fusedE l k.val q := by
  let S : Submodule ℝ (Module.End ℝ (TwoSiteVec l)) :=
    Submodule.span ℝ (Set.range (fun k : Fin (l + 1) => Matrix.toLin' (fusedE l k.val q)))
  have hle : S ≤ EndUq l q := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact fusedE_mem_EndUq l k.val hq
  have hdim : Module.finrank ℝ S = Module.finrank ℝ (EndUq l q) := by
    rw [finrank_span_eq_card (fusedE_linearIndependent_end l hl hq), Fintype.card_fin,
      lemma4_1_end_uq_finrank l hl q hq]
  have heq : S = EndUq l q := Submodule.eq_of_le_of_finrank_eq hle hdim
  have hmem : Matrix.toLin' M ∈ S := by rwa [heq]
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨α, hα⟩ := hmem
  refine ⟨α, ?_⟩
  have hlin : Matrix.toLin' (∑ k : Fin (l + 1), α k • fusedE l k.val q) = Matrix.toLin' M := by
    rw [map_sum]
    simp_rw [map_smul]
    exact hα
  exact (Matrix.toLin'.injective hlin).symm

/-! ### Lemma 4.3: Single-Path Braid Action Lemma -/

private theorem heckeT_mulVec_single_01 {M : ℕ} {q : ℝ} (hq : 0 < q) (p : Fin (M - 1))
    (w : SpinBasis M)
    (h0 : w ⟨p.val, by omega⟩ = false) (h1 : w ⟨p.val + 1, by omega⟩ = true) :
    heckeT M q p *ᵥ Pi.single w (1 : ℝ) =
      Pi.single (Function.update (Function.update w ⟨p.val, by omega⟩ true) ⟨p.val + 1, by omega⟩ false) 1 := by
  let p0 : Fin M := ⟨p.val, by omega⟩
  let p1 : Fin M := ⟨p.val + 1, by omega⟩
  have hp01 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  let wSwap : SpinBasis M := Function.update (Function.update w p0 true) p1 false
  ext w'
  simp only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply,
    heckeT, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    eOp, ePair, twoSiteOp, Matrix.of_apply]
  change (if w' = w then q⁻¹ * 1 else q⁻¹ * 0) -
      (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = w k then
        psiVec q (w' p0) (w' p1) * psiVec q (w p0) (w p1) else 0) =
      (Pi.single wSwap (1 : ℝ) : SpinBasis M → ℝ) w'
  rw [h0, h1]
  by_cases hout : ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = w k
  · rw [ite_eq_left hout]
    cases hw'0 : w' p0 <;> cases hw'1 : w' p1
    · -- (false, false): neither w nor wSwap
      have hnew : w' ≠ w := fun h => by rw [h, h1] at hw'1; cases hw'1
      have hnes : w' ≠ wSwap := fun h => by
        have := congrFun h p0; simp [wSwap, hp01, hw'0] at this
      rw [ite_eq_right hnew, Pi.single_eq_of_ne hnes]
      simp [psiVec]
    · -- (false, true): w' = w, cancels q⁻¹ - q⁻¹ = 0
      have heqw : w' = w := by
        ext k
        by_cases hk0 : k = p0
        · subst hk0; rw [hw'0, h0]
        · by_cases hk1 : k = p1
          · subst hk1; rw [hw'1, h1]
          · exact hout k hk0 hk1
      have hnes : w' ≠ wSwap := fun h => by
        have := congrFun h p0; simp [wSwap, hp01, hw'0] at this
      rw [ite_eq_left heqw, Pi.single_eq_of_ne hnes, mul_one]
      simp only [psiVec]
      have hsq2 : (Real.sqrt q)⁻¹ * (Real.sqrt q)⁻¹ = q⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hq)]
      rw [hsq2, sub_self]
    · -- (true, false): w' = wSwap, gives 0 - (-1) = 1
      have hnew : w' ≠ w := fun h => by rw [h, h0] at hw'0; cases hw'0
      have heqs : w' = wSwap := by
        ext k
        by_cases hk1 : k = p1
        · subst hk1; simp [wSwap, hw'1]
        · by_cases hk0 : k = p0
          · subst hk0; simp [wSwap, hp01, hw'0]
          · simp [wSwap, hk1, hk0, hout k hk0 hk1]
      rw [ite_eq_right hnew, heqs, Pi.single_eq_same, mul_zero, zero_sub]
      simp only [psiVec]
      have hsq_ne : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
      field_simp
    · -- (true, true): neither w nor wSwap
      have hnew : w' ≠ w := fun h => by rw [h, h0] at hw'0; cases hw'0
      have hnes : w' ≠ wSwap := fun h => by
        have := congrFun h p1; simp [wSwap, hw'1] at this
      rw [ite_eq_right hnew, Pi.single_eq_of_ne hnes]
      simp [psiVec]
  · rw [ite_eq_right hout]
    have hnew : w' ≠ w := fun h => hout (fun k _ _ => congrFun h k)
    have hnes : w' ≠ wSwap := fun h => hout (fun k hk0 hk1 => by
      have := congrFun h k; simp [wSwap, hk0, hk1] at this; exact this)
    rw [ite_eq_right hnew, Pi.single_eq_of_ne hnes]
    ring

private theorem foldl_finRange_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (f : Fin n → Matrix α α ℝ) (v : ℕ → α → ℝ)
    (hstep : ∀ k : Fin n, f k *ᵥ v k.val = v (k.val + 1)) :
    ((List.finRange n).foldl (fun acc k => f k * acc) 1) *ᵥ v 0 = v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_map, ← Matrix.mulVec_mulVec]
    have hih := ih (fun k => f k.castSucc) (fun k => hstep k.castSucc)
    rw [hih]
    simpa using hstep (Fin.last n)

/-- Outer sweep state `0^(l - a) 1^m 0^a 1^(l - m)` for `0 ≤ a ≤ m ≤ l`. -/
private def outerBraidState (l m a : ℕ) : SpinBasis (2 * l) :=
  fun i => decide ((l - a ≤ i.val ∧ i.val < l - a + m) ∨ l + m ≤ i.val)

/-- Inner sweep state `0^(l - a - 1) 1^b 0 1^(m - b) 0^a 1^(l - m)` for `0 ≤ a < m`, `0 ≤ b ≤ m`. -/
private def innerBraidState (l m a b : ℕ) : SpinBasis (2 * l) :=
  fun i => decide
    ((l - 1 - a ≤ i.val ∧ i.val < l - 1 - a + b) ∨
     (l - a + b ≤ i.val ∧ i.val < l - a + m) ∨
     l + m ≤ i.val)

private theorem innerBraidState_zero {l m a : ℕ} (hml : m ≤ l) (ha : a < m) :
    innerBraidState l m a 0 = outerBraidState l m a := by
  ext i
  simp only [innerBraidState, outerBraidState, decide_eq_decide]
  omega

private theorem innerBraidState_end {l m a : ℕ} (hml : m ≤ l) (ha : a < m) :
    innerBraidState l m a m = outerBraidState l m (a + 1) := by
  ext i
  simp only [innerBraidState, outerBraidState, decide_eq_decide]
  omega

private theorem rectBraid_mulVec_0l1l (l m : ℕ) (hml : m ≤ l) {q : ℝ} (hq : 0 < q) :
    rectBraid l m q *ᵥ Pi.single (outerBraidState l m 0) (1 : ℝ) =
      Pi.single (outerBraidState l m m) 1 := by
  unfold rectBraid
  rw [ite_eq_left hml]
  refine foldl_finRange_mulVec m (fun a => sweepOp l m a.val q)
    (fun a => Pi.single (outerBraidState l m a) 1) ?_
  intro a
  unfold sweepOp
  rw [dite_eq_left ⟨hml, a.isLt⟩, ← innerBraidState_zero hml a.isLt, ← innerBraidState_end hml a.isLt]
  refine foldl_finRange_mulVec m
    (fun b => heckeT (2 * l) q ⟨l - 1 - a.val + b.val, by omega⟩)
    (fun b => Pi.single (innerBraidState l m a.val b) 1) ?_
  intro b
  have h0 : innerBraidState l m a.val b.val ⟨l - 1 - a.val + b.val, by omega⟩ = false := by
    simp only [innerBraidState, decide_eq_false_iff_not]; omega
  have h1 : innerBraidState l m a.val b.val ⟨l - 1 - a.val + b.val + 1, by omega⟩ = true := by
    simp only [innerBraidState, decide_eq_true_eq]; omega
  rw [heckeT_mulVec_single_01 hq _ _ h0 h1]
  congr 1
  ext i
  by_cases hi1 : i = ⟨l - 1 - a.val + b.val + 1, by omega⟩
  · subst hi1
    rw [Function.update_self]
    have ha := a.isLt; have hb := b.isLt
    symm; simp only [innerBraidState, decide_eq_false_iff_not]; omega
  · rw [Function.update_of_ne hi1]
    by_cases hi0 : i = ⟨l - 1 - a.val + b.val, by omega⟩
    · subst hi0
      rw [Function.update_self]
      have ha := a.isLt; have hb := b.isLt
      symm; simp only [innerBraidState, decide_eq_true_eq]; omega
    · rw [Function.update_of_ne hi0]
      have hne0 : i.val ≠ l - 1 - a.val + b.val := fun h => hi0 (Fin.ext h)
      have hne1 : i.val ≠ l - 1 - a.val + b.val + 1 := fun h => hi1 (Fin.ext h)
      simp only [innerBraidState, decide_eq_decide]
      omega

private theorem twoKetNorm_0l_eq_single (l m : ℕ) (_hml : m ≤ l) {q : ℝ} (hq : 0 < q) :
    twoKetNorm l q (⟨0, Nat.succ_pos l⟩, ⟨l, Nat.lt_succ_self l⟩) =
      Pi.single (outerBraidState l m 0) 1 := by
  have hsq_ne : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  ext w
  unfold twoKetNorm ketNormCoeff ketCoeff
  simp only [qBinom_zero_right hq, qBinom_self hq, inv_one, one_mul]
  by_cases hw : w = outerBraidState l m 0
  · subst hw
    rw [Pi.single_eq_same]
    have hL : splitLeft (outerBraidState l m 0) = fun _ => false := by
      ext k; simp only [splitLeft, outerBraidState, decide_eq_false_iff_not]; omega
    have hR : splitRight (outerBraidState l m 0) = fun _ => true := by
      ext k; simp only [splitRight, outerBraidState, decide_eq_true_eq]; omega
    have hwtL : hammingWeight (splitLeft (outerBraidState l m 0)) = 0 := by
      rw [hL]; simp [hammingWeight]
    have hposL : posSum (splitLeft (outerBraidState l m 0)) = 0 := by
      rw [hL]; simp [posSum]
    have hwtR : hammingWeight (splitRight (outerBraidState l m 0)) = l := by
      rw [hR]; simp [hammingWeight]
    have hposR : 2 * posSum (splitRight (outerBraidState l m 0)) = l * (l + 1) := by
      rw [hR]; unfold posSum
      simp only [Finset.filter_true]
      have htri : ∀ n : ℕ, 2 * ∑ k : Fin n, (k.val + 1) = n * (n + 1) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Fin.sum_univ_castSucc, mul_add]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]
          ring
      exact htri l
    rw [ite_eq_left hwtL, ite_eq_left hwtR, hposL]
    have hexpR : 2 * (posSum (splitRight (outerBraidState l m 0)) : ℤ) - (l : ℤ) * ((l : ℤ) + 1) = 0 := by
      have : (2 * posSum (splitRight (outerBraidState l m 0)) : ℤ) = (l : ℤ) * ((l : ℤ) + 1) := by
        exact_mod_cast hposR
      linarith
    rw [hexpR]
    simp
  · rw [Pi.single_eq_of_ne hw]
    by_cases hwtL : hammingWeight (splitLeft w) = 0
    · by_cases hwtR : hammingWeight (splitRight w) = l
      · exfalso; apply hw; ext i
        by_cases hilt : i.val < l
        · have hfalse : splitLeft w ⟨i.val, hilt⟩ = false := by
            by_contra h
            have htrue : splitLeft w ⟨i.val, hilt⟩ = true := by cases hc : splitLeft w ⟨i.val, hilt⟩ <;> simp [hc] at h ⊢
            have hpos : 0 < hammingWeight (splitLeft w) :=
              Finset.card_pos.mpr ⟨⟨i.val, hilt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩⟩
            omega
          have hr : outerBraidState l m 0 i = false := by
            simp only [outerBraidState, decide_eq_false_iff_not]; omega
          rw [hr]; exact hfalse
        · have htrue : splitRight w ⟨i.val - l, by omega⟩ = true := by
            have hcard : (Finset.univ.filter (fun k : Fin l => splitRight w k = true)).card =
                (Finset.univ : Finset (Fin l)).card := by rw [Finset.card_univ, Fintype.card_fin]; exact hwtR
            have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard.symm)
            have hmem : (⟨i.val - l, by omega⟩ : Fin l) ∈
                Finset.univ.filter (fun k : Fin l => splitRight w k = true) := by
              rw [heq]; exact Finset.mem_univ _
            exact (Finset.mem_filter.mp hmem).2
          have hr : outerBraidState l m 0 i = true := by
            simp only [outerBraidState, decide_eq_true_eq]; omega
          have hidx : (⟨l + (i.val - l), by omega⟩ : Fin (2 * l)) = i := by ext; dsimp; omega
          rw [hr]; simpa [splitRight, hidx] using htrue
      · rw [ite_eq_right hwtR, mul_zero]
    · rw [ite_eq_right hwtL, zero_mul]

/-- Lemma 4.3 (Eq. 4.5): Single-Path Braid Action Lemma. -/
theorem lemma4_3_single_path_braid (l m : ℕ) (hl : 1 ≤ l) (hm1 : 1 ≤ m) (hml : m ≤ l)
    (q : ℝ) (hq : 0 < q) (r : Fin (l + 1)) :
    fusedBraid l m q (r, ⟨l - r.val, by omega⟩) (⟨0, by omega⟩, ⟨l, by omega⟩) =
      if r.val = m then q ^ (m * (l - m)) else 0 := by
  have _ := hl
  have _ := hm1
  have hsq_ne : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  unfold fusedBraid fusedMatEl
  simp only [Matrix.of_apply]
  have hdot :
      ∑ w' : SpinBasis (2 * l), ∑ w : SpinBasis (2 * l),
          twoKet l q (r, ⟨l - r.val, by omega⟩) w' * rectBraid l m q w' w *
            twoKetNorm l q (⟨0, by omega⟩, ⟨l, by omega⟩) w =
        twoKet l q (r, ⟨l - r.val, by omega⟩) ⬝ᵥ
          (rectBraid l m q *ᵥ twoKetNorm l q (⟨0, by omega⟩, ⟨l, by omega⟩)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w' _
    apply Finset.sum_congr rfl; intro w _; ring
  rw [hdot, twoKetNorm_0l_eq_single l m hml hq, rectBraid_mulVec_0l1l l m hml hq,
    dotProduct_single, mul_one]
  unfold twoKet ketCoeff
  -- Compute hammingWeight and posSum of splitLeft and splitRight of outerBraidState l m m
  let wL := splitLeft (outerBraidState l m m)
  let wR := splitRight (outerBraidState l m m)
  have hL_char : ∀ k : Fin l, wL k = true ↔ l - m ≤ k.val := by
    intro k; simp only [wL, splitLeft, outerBraidState, decide_eq_true_eq]; omega
  have hR_char : ∀ k : Fin l, wR k = true ↔ m ≤ k.val := by
    intro k; simp only [wR, splitRight, outerBraidState, decide_eq_true_eq]; omega
  have hwtL : hammingWeight wL = m := by
    unfold hammingWeight
    trans (Finset.range m).card
    · refine Finset.card_bij (fun k _ => k.val - (l - m)) ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range]; have := (hL_char k).mp (Finset.mem_filter.mp hk).2; omega
      · intro k1 hk1 k2 hk2 heq
        have h1 := (hL_char k1).mp (Finset.mem_filter.mp hk1).2
        have h2 := (hL_char k2).mp (Finset.mem_filter.mp hk2).2
        exact Fin.ext (by omega)
      · intro n hn; rw [Finset.mem_range] at hn
        refine ⟨⟨l - m + n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hL_char _).mpr (by dsimp; omega)⟩, ?_⟩
        dsimp; omega
    · exact Finset.card_range m
  have hwtR : hammingWeight wR = l - m := by
    unfold hammingWeight
    trans (Finset.range (l - m)).card
    · refine Finset.card_bij (fun k _ => k.val - m) ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range]; have := (hR_char k).mp (Finset.mem_filter.mp hk).2; omega
      · intro k1 hk1 k2 hk2 heq
        have h1 := (hR_char k1).mp (Finset.mem_filter.mp hk1).2
        have h2 := (hR_char k2).mp (Finset.mem_filter.mp hk2).2
        exact Fin.ext (by omega)
      · intro n hn; rw [Finset.mem_range] at hn
        refine ⟨⟨m + n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hR_char _).mpr (by dsimp; omega)⟩, ?_⟩
        dsimp; omega
    · exact Finset.card_range (l - m)
  change (if hammingWeight wL = r.val then _ else 0) *
      (if hammingWeight wR = l - r.val then _ else 0) = _
  rw [hwtL, hwtR]
  by_cases hrm : r.val = m
  · rw [ite_eq_left hrm.symm, ite_eq_left (by omega), ite_eq_left hrm]
    dsimp only
    rw [hrm]
    have htri : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, j = n * (n - 1) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        cases n with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; ring
    have hposL : 2 * posSum wL = m * (2 * l - m + 1) := by
      unfold posSum
      have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin l => wL k = true), (k.val + 1) =
          ∑ j ∈ Finset.range m, (l - m + 1 + j) := by
        refine Finset.sum_bij (fun k _ => k.val - (l - m)) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range]; have := (hL_char k).mp (Finset.mem_filter.mp hk).2; omega
        · intro k1 hk1 k2 hk2 heq
          have h1 := (hL_char k1).mp (Finset.mem_filter.mp hk1).2
          have h2 := (hL_char k2).mp (Finset.mem_filter.mp hk2).2
          exact Fin.ext (by omega)
        · intro j hj; rw [Finset.mem_range] at hj
          refine ⟨⟨l - m + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hL_char _).mpr (by dsimp; omega)⟩, ?_⟩
          dsimp; omega
        · intro k hk; have := (hL_char k).mp (Finset.mem_filter.mp hk).2; omega
      rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_add, htri m]
      zify [hml, hm1]
      have h2m : m ≤ 2 * l := by omega
      zify [h2m]; ring
    have hposR : 2 * posSum wR = (l - m) * (l + m + 1) := by
      unfold posSum
      have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin l => wR k = true), (k.val + 1) =
          ∑ j ∈ Finset.range (l - m), (m + 1 + j) := by
        refine Finset.sum_bij (fun k _ => k.val - m) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range]; have := (hR_char k).mp (Finset.mem_filter.mp hk).2; omega
        · intro k1 hk1 k2 hk2 heq
          have h1 := (hR_char k1).mp (Finset.mem_filter.mp hk1).2
          have h2 := (hR_char k2).mp (Finset.mem_filter.mp hk2).2
          exact Fin.ext (by omega)
        · intro j hj; rw [Finset.mem_range] at hj
          refine ⟨⟨m + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hR_char _).mpr (by dsimp; omega)⟩, ?_⟩
          dsimp; omega
        · intro k hk; have := (hR_char k).mp (Finset.mem_filter.mp hk).2; omega
      rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_add, htri (l - m)]
      cases hlm : l - m with
      | zero => simp
      | succ d =>
        have hlm' : l = m + (d + 1) := by omega
        subst hlm'; simp only [Nat.add_sub_cancel]; ring
    rw [← zpow_add₀ hsq_ne]
    have hposL_z : 2 * (posSum wL : ℤ) = (m : ℤ) * (2 * (l : ℤ) - m + 1) := by
      have h2m : m ≤ 2 * l := by omega
      zify [h2m] at hposL
      linarith
    have hposR_z : 2 * (posSum wR : ℤ) = ((l - m : ℕ) : ℤ) * ((l : ℤ) + m + 1) := by
      exact_mod_cast hposR
    have hexp :
        (2 * (posSum wL : ℤ) - (m : ℤ) * ((l : ℤ) + 1)) +
          (2 * (posSum wR : ℤ) - ((l - m : ℕ) : ℤ) * ((l : ℤ) + 1)) =
        2 * ((m * (l - m) : ℕ) : ℤ) := by
      rw [hposL_z, hposR_z]
      push_cast; zify [hml]; ring
    rw [hexp, sqrt_zpow_two_mul hq, zpow_natCast]
  · rw [ite_eq_right (Ne.symm hrm), ite_eq_right hrm, zero_mul]

/-! ### Theorem 2: Exact Braid-Fusion Identity -/

/-- Theorem 2 (Eq. 1.13): Exact Braid-Fusion Identity `B̂_m = ∑_{k=0}^m (-1)^k q^{-m(m-k)} [m choose k]_q e^{(l;k)}`. -/
theorem theorem2_braid_fusion_identity (l m : ℕ) (hl : 1 ≤ l) (hm1 : 1 ≤ m) (hml : m ≤ l)
    (q : ℝ) (hq : 0 < q) :
    fusedBraid l m q =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ k * q ^ (-((m * (m - k) : ℕ) : ℤ)) * qBinom q m k) • fusedE l k q := by
  obtain ⟨α, hα⟩ := endUq_eq_span_fusedE l hl hq (fusedBraid_mem_EndUq l m hq)
  let β : Fin (l + 1) → ℝ := fun k =>
    if k.val ≤ m then
      (-1 : ℝ) ^ k.val * q ^ (-((m * (m - k.val) : ℕ) : ℤ)) * qBinom q m k.val
    else 0
  have hcol : ∀ r : Fin (l + 1),
      (∑ k : Fin (l + 1), β k • fusedE l k.val q)
        (r, ⟨l - r.val, by omega⟩) (⟨0, by omega⟩, ⟨l, by omega⟩) =
      fusedBraid l m q (r, ⟨l - r.val, by omega⟩) (⟨0, by omega⟩, ⟨l, by omega⟩) := by
    intro r
    rw [lemma4_3_single_path_braid l m hl hm1 hml q hq r]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hrm : r.val ≤ m
    · -- Filter to r.val ≤ k.val ≤ m and reindex k.val = r.val + t for t ∈ range (m - r.val + 1)
      have hq_ne : q ≠ 0 := ne_of_gt hq
      let d := m - r.val
      have hsub_sum :
          ∑ k : Fin (l + 1),
              β k * fusedE l k.val q (r, ⟨l - r.val, by omega⟩) (⟨0, by omega⟩, ⟨l, by omega⟩) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (l + 1) => r.val ≤ k.val ∧ k.val ≤ m),
              β k * fusedE l k.val q (r, ⟨l - r.val, by omega⟩) (⟨0, by omega⟩, ⟨l, by omega⟩) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k _ hk
        rw [Finset.mem_filter] at hk
        rw [lemma4_2_fusedE_column_0l l hl hq r k]
        by_cases hkm : k.val ≤ m
        · have hnot : ¬ (r.val ≤ k.val) := fun h => hk ⟨Finset.mem_univ k, h, hkm⟩
          rw [ite_eq_right hnot, mul_zero]
        · simp [β, hkm]
      rw [hsub_sum]
      have hsum_eq :
          ∑ k ∈ Finset.univ.filter (fun k : Fin (l + 1) => r.val ≤ k.val ∧ k.val ≤ m),
              β k * fusedE l k.val q (r, ⟨l - r.val, by omega⟩) (⟨0, by omega⟩, ⟨l, by omega⟩) =
            ∑ t ∈ Finset.range (d + 1),
              q ^ ((r.val : ℤ) * ((l : ℤ) - r.val) - (m : ℤ) * d) * qBinom q m r.val *
                ((-1 : ℝ) ^ t * q ^ ((1 : ℤ) * ((t : ℤ) * ((d : ℤ) - 1))) * qBinom q d t) := by
        refine Finset.sum_bij (fun k _ => k.val - r.val) ?_ ?_ ?_ ?_
        · intro k hk
          have hkr := (Finset.mem_filter.mp hk).2
          rw [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 heq
          have h1 := (Finset.mem_filter.mp hk1).2
          have h2 := (Finset.mem_filter.mp hk2).2
          exact Fin.ext (by omega)
        · intro t ht
          have htd : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          refine ⟨⟨r.val + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
          dsimp; omega
        · intro k hk
          have hkr := (Finset.mem_filter.mp hk).2
          rw [lemma4_2_fusedE_column_0l l hl hq r k, ite_eq_left hkr.1]
          dsimp only [β]
          rw [ite_eq_left hkr.2]
          have hqb := qBinom_mul_qBinom hq hkr.1 hkr.2
          have hsign : (-1 : ℝ) ^ k.val * (-1 : ℝ) ^ r.val = (-1 : ℝ) ^ (k.val - r.val) := by
            have hk_eq : k.val = (k.val - r.val) + r.val := (Nat.sub_add_cancel hkr.1).symm
            conv_lhs => rw [hk_eq, pow_add]
            have hsq : (-1 : ℝ) ^ r.val * (-1 : ℝ) ^ r.val = 1 := by
              rw [← mul_pow]; norm_num
            calc (-1 : ℝ) ^ (k.val - r.val) * (-1 : ℝ) ^ r.val * (-1 : ℝ) ^ r.val
                = (-1 : ℝ) ^ (k.val - r.val) * ((-1 : ℝ) ^ r.val * (-1 : ℝ) ^ r.val) := by ring
              _ = (-1 : ℝ) ^ (k.val - r.val) := by rw [hsq, mul_one]
          have hpow :
              q ^ (-((m * (m - k.val) : ℕ) : ℤ)) *
                  q ^ ((r.val : ℤ) * ((l : ℤ) - k.val + 1) - k.val) =
                q ^ ((r.val : ℤ) * ((l : ℤ) - r.val) - (m : ℤ) * d) *
                  q ^ ((1 : ℤ) * (((k.val - r.val : ℕ) : ℤ) * ((d : ℤ) - 1))) := by
            rw [← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
            congr 1
            dsimp only [d]
            push_cast
            zify [hkr.1, hkr.2, hrm]
            ring
          calc
            (-1 : ℝ) ^ k.val * q ^ (-((m * (m - k.val) : ℕ) : ℤ)) * qBinom q m k.val *
                ((-1 : ℝ) ^ r.val * q ^ ((r.val : ℤ) * ((l : ℤ) - k.val + 1) - k.val) * qBinom q k.val r.val)
                = ((-1 : ℝ) ^ k.val * (-1 : ℝ) ^ r.val) *
                    (q ^ (-((m * (m - k.val) : ℕ) : ℤ)) *
                      q ^ ((r.val : ℤ) * ((l : ℤ) - k.val + 1) - k.val)) *
                    (qBinom q m k.val * qBinom q k.val r.val) := by ring
            _ = (-1 : ℝ) ^ (k.val - r.val) *
                  (q ^ ((r.val : ℤ) * ((l : ℤ) - r.val) - (m : ℤ) * d) *
                    q ^ ((1 : ℤ) * (((k.val - r.val : ℕ) : ℤ) * ((d : ℤ) - 1)))) *
                  (qBinom q m r.val * qBinom q d (k.val - r.val)) := by rw [hsign, hpow, hqb]
            _ = _ := by ring
      rw [hsum_eq, ← Finset.mul_sum]
      have halt := lemma2_1_alt_qbinom_zero d q hq true
      simp only [↓reduceIte] at halt
      rw [halt]
      by_cases hd0 : d = 0
      · have hreq : r.val = m := by dsimp [d] at hd0; omega
        rw [ite_eq_left hd0, ite_eq_left hreq, mul_one, hd0, hreq, qBinom_self hq, mul_one]
        simp only [Nat.cast_zero, mul_zero, sub_zero]
        have hcast : (m : ℤ) * ((l : ℤ) - m) = ((m * (l - m) : ℕ) : ℤ) := by
          push_cast; zify [hml]
        rw [hcast, zpow_natCast]
      · have hrne : r.val ≠ m := by dsimp [d] at hd0; omega
        rw [ite_eq_right hd0, ite_eq_right hrne, mul_zero]
    · -- r.val > m: both sides are 0
      rw [ite_eq_right (by omega)]
      apply Finset.sum_eq_zero; intro k _
      rw [lemma4_2_fusedE_column_0l l hl hq r k]
      by_cases hkm : k.val ≤ m
      · rw [ite_eq_right (by omega), mul_zero]
      · simp [β, hkm]
  have hdiff : ∀ k : Fin (l + 1), α k - β k = 0 := by
    apply eq_zero_of_fusedE_sum_column_0l_zero l hl hq
    intro r
    have h1 : (∑ k : Fin (l + 1), (α k - β k) • fusedE l k.val q) =
        fusedBraid l m q - ∑ k : Fin (l + 1), β k • fusedE l k.val q := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hα]
    rw [h1, Matrix.sub_apply, hcol r, sub_self]
  have hαβ : ∀ k : Fin (l + 1), α k = β k := fun k => sub_eq_zero.mp (hdiff k)
  rw [hα]
  simp_rw [hαβ]
  have hfil :
      ∑ k : Fin (l + 1), β k • fusedE l k.val q =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (l + 1) => k.val ≤ m), β k • fusedE l k.val q := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hk
    rw [Finset.mem_filter] at hk
    have hkm : ¬ (k.val ≤ m) := fun h => hk ⟨Finset.mem_univ k, h⟩
    simp [β, hkm]
  rw [hfil]
  refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hk).2; omega
  · intro k1 _ k2 _ h; exact Fin.ext h
  · intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩
  · intro k hk; simp [β, (Finset.mem_filter.mp hk).2]

/-! ### Entrywise nonnegativity of `heckeT` and `rectBraid` for `0 < q ≤ 1` -/

theorem heckeT_nonneg {M : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (p : Fin (M - 1))
    (w' w : SpinBasis M) : 0 ≤ heckeT M q p w' w := by
  let p0 : Fin M := ⟨p.val, by omega⟩
  let p1 : Fin M := ⟨p.val + 1, by omega⟩
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq2 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (le_of_lt hq0)
  have hsq_inv2 : (Real.sqrt q)⁻¹ * (Real.sqrt q)⁻¹ = q⁻¹ := by rw [← mul_inv, hsq2]
  have hqinv : q ≤ q⁻¹ := by
    have h1 : 1 ≤ q⁻¹ := (one_le_inv₀ hq0).mpr hq1
    linarith
  simp only [heckeT, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    eOp, ePair, twoSiteOp, Matrix.of_apply]
  change 0 ≤ (if w' = w then q⁻¹ * 1 else q⁻¹ * 0) -
      (if ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = w k then
        psiVec q (w' p0) (w' p1) * psiVec q (w p0) (w p1) else 0)
  by_cases hout : ∀ k : Fin M, k ≠ p0 → k ≠ p1 → w' k = w k
  · rw [ite_eq_left hout]
    cases hw'0 : w' p0 <;> cases hw'1 : w' p1 <;> cases hw0 : w p0 <;> cases hw1 : w p1
    · -- (0,0), (0,0)
      have heq : w' = w := by
        ext k; by_cases hk0 : k = p0; · subst hk0; rw [hw'0, hw0]
        by_cases hk1 : k = p1; · subst hk1; rw [hw'1, hw1]
        exact hout k hk0 hk1
      rw [ite_eq_left heq]; simp only [psiVec, mul_one, mul_zero, sub_zero]; exact inv_nonneg.mpr (le_of_lt hq0)
    · -- (0,0), (0,1)
      have hne : w' ≠ w := fun h => by rw [h, hw1] at hw'1; cases hw'1
      rw [ite_eq_right hne]; simp [psiVec]
    · -- (0,0), (1,0)
      have hne : w' ≠ w := fun h => by rw [h, hw0] at hw'0; cases hw'0
      rw [ite_eq_right hne]; simp [psiVec]
    · -- (0,0), (1,1)
      have hne : w' ≠ w := fun h => by rw [h, hw0] at hw'0; cases hw'0
      rw [ite_eq_right hne]; simp [psiVec]
    · -- (0,1), (0,0)
      have hne : w' ≠ w := fun h => by rw [h, hw1] at hw'1; cases hw'1
      rw [ite_eq_right hne]; simp [psiVec]
    · -- (0,1), (0,1)
      have heq : w' = w := by
        ext k; by_cases hk0 : k = p0; · subst hk0; rw [hw'0, hw0]
        by_cases hk1 : k = p1; · subst hk1; rw [hw'1, hw1]
        exact hout k hk0 hk1
      rw [ite_eq_left heq]; simp only [psiVec, mul_one, hsq_inv2, sub_self, le_refl]
    · -- (0,1), (1,0)
      have hne : w' ≠ w := fun h => by rw [h, hw0] at hw'0; cases hw'0
      rw [ite_eq_right hne]; simp only [psiVec, mul_zero, zero_sub]
      have h1 : (Real.sqrt q)⁻¹ * -Real.sqrt q = -1 := by
        have hne' : Real.sqrt q ≠ 0 := ne_of_gt hsq_pos
        field_simp
      rw [h1]; norm_num
    · -- (0,1), (1,1)
      have hne : w' ≠ w := fun h => by rw [h, hw0] at hw'0; cases hw'0
      rw [ite_eq_right hne]; simp [psiVec]
    · -- (1,0), (0,0)
      have hne : w' ≠ w := fun h => by rw [h, hw0] at hw'0; cases hw'0
      rw [ite_eq_right hne]; simp [psiVec]
    · -- (1,0), (0,1)
      have hne : w' ≠ w := fun h => by rw [h, hw0] at hw'0; cases hw'0
      rw [ite_eq_right hne]; simp only [psiVec, mul_zero, zero_sub]
      have h1 : -Real.sqrt q * (Real.sqrt q)⁻¹ = -1 := by
        have hne' : Real.sqrt q ≠ 0 := ne_of_gt hsq_pos
        field_simp
      rw [h1]; norm_num
    · -- (1,0), (1,0)
      have heq : w' = w := by
        ext k; by_cases hk0 : k = p0; · subst hk0; rw [hw'0, hw0]
        by_cases hk1 : k = p1; · subst hk1; rw [hw'1, hw1]
        exact hout k hk0 hk1
      rw [ite_eq_left heq]; simp only [psiVec, mul_one, neg_mul_neg, hsq2]
      linarith
    · -- (1,0), (1,1)
      have hne : w' ≠ w := fun h => by rw [h, hw1] at hw'1; cases hw'1
      rw [ite_eq_right hne]; simp [psiVec]
    · -- (1,1), (0,0)
      have hne : w' ≠ w := fun h => by rw [h, hw0] at hw'0; cases hw'0
      rw [ite_eq_right hne]; simp [psiVec]
    · -- (1,1), (0,1)
      have hne : w' ≠ w := fun h => by rw [h, hw0] at hw'0; cases hw'0
      rw [ite_eq_right hne]; simp [psiVec]
    · -- (1,1), (1,0)
      have hne : w' ≠ w := fun h => by rw [h, hw1] at hw'1; cases hw'1
      rw [ite_eq_right hne]; simp [psiVec]
    · -- (1,1), (1,1)
      have heq : w' = w := by
        ext k; by_cases hk0 : k = p0; · subst hk0; rw [hw'0, hw0]
        by_cases hk1 : k = p1; · subst hk1; rw [hw'1, hw1]
        exact hout k hk0 hk1
      rw [ite_eq_left heq]; simp only [psiVec, mul_one, mul_zero, sub_zero]; exact inv_nonneg.mpr (le_of_lt hq0)
  · rw [ite_eq_right hout]
    have hne : w' ≠ w := fun h => hout (fun k _ _ => congrFun h k)
    rw [ite_eq_right hne]; simp

private theorem mat_mul_nonneg {α : Type*} [Fintype α] {A B : Matrix α α ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i j : α) : 0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hA i k) (hB k j))

private theorem foldl_mat_nonneg {α β : Type*} [Fintype α] [DecidableEq α]
    (xs : List β) (f : β → Matrix α α ℝ)
    (hf : ∀ b ∈ xs, ∀ i j, 0 ≤ f b i j) :
    ∀ i j, 0 ≤ (xs.foldl (fun acc b => f b * acc) (1 : Matrix α α ℝ)) i j := by
  have hgen : ∀ (A : Matrix α α ℝ), (∀ i j, 0 ≤ A i j) →
      ∀ i j, 0 ≤ (xs.foldl (fun acc b => f b * acc) A) i j := by
    induction xs with
    | nil => intro A hA; exact hA
    | cons b tl ih =>
      intro A hA
      simp only [List.foldl_cons]
      exact ih (fun x hx => hf x (List.mem_cons_of_mem b hx)) _
        (mat_mul_nonneg (hf b List.mem_cons_self) hA)
  exact hgen 1 (fun i j => by simp only [Matrix.one_apply]; split_ifs <;> norm_num)

theorem rectBraid_nonneg {l m : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (w' w : SpinBasis (2 * l)) : 0 ≤ rectBraid l m q w' w := by
  have hsweep : ∀ a i j, 0 ≤ sweepOp l m a q i j := by
    intro a i j
    unfold sweepOp
    split_ifs with h
    · exact foldl_mat_nonneg _ _ (fun b _ => heckeT_nonneg hq0 hq1 _) i j
    · simp only [Matrix.one_apply]; split_ifs <;> norm_num
  unfold rectBraid
  split_ifs with hml
  · exact foldl_mat_nonneg _ _ (fun a _ => hsweep a.val) w' w
  · simp only [Matrix.one_apply]; split_ifs <;> norm_num

end MatsuiMultistateASEP
