module

public import DrumondTerraCunha.Basic
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace DrumondTerraCunha

/-!
# Lemma 2: White-Noise Separability Bound and Exact Supporting-Ray Uniqueness

Formalizes Lemma 2 of Drumond, Duarte, Terra Cunha, and Nemes / `RESULT-1.md`:
For every bipartite density operator `ω` on `ℂ^{dA} ⊗ ℂ^{dB}` (`dA, dB ≥ 2`),
`whiteNoiseMix ω = (I_D + 2 ω) / (D + 2)` is separable, and lies on the boundary
of the separable states (`¬ IsInteriorSeparable (whiteNoiseMix ω)`) if and only if
`ω ∈ M_2` (rank-one projector with Schmidt coefficients `(1/√2, 1/√2)`).

Key measure-free ingredients:
1. `Z_3^r` discrete phase-average separable decomposition of `I_D + 2 P_v` for
   arbitrary Schmidt vectors (also reused directly in Proposition 5).
2. Unitary-invariant finite 6-Pauli 2-design identity `I_4 + F = ∑_{k=1}^6 P_{p_k ⊗ p_k}`
   replacing the Haar integral in supporting-ray uniqueness, paired with a 9-point
   evaluation killing the symmetric block `P_Sym Z P_Sym` purely algebraically.
3. Hahn-Banach open-point separation and Hilbert-Schmidt Riesz representation on
   `HermOp dA dB` to classify all boundary equality states (ruling out mixed states).
-/

/-- The white-noise mixture `η(ω) = (I_D + 2 ω) / (D + 2)`. -/
noncomputable def whiteNoiseMix {dA dB : ℕ} (ω : Op dA dB) : Op dA dB :=
  (((dA * dB + 2 : ℕ) : ℂ)⁻¹) • ((1 : Op dA dB) + ((2 : ℕ) : ℂ) • ω)

/-- Block-positive Hermitian operator (element of the dual separable cone `Sep^*`). -/
def IsBlockPositive {dA dB : ℕ} (W : Op dA dB) : Prop :=
  W.IsHermitian ∧ ∀ (x : Fin dA → ℂ) (y : Fin dB → ℂ),
    0 ≤ (star (vecKron x y) ⬝ᵥ (W *ᵥ vecKron x y)).re

/-- Canonical supporting witness `W_0 = (I_4 - 2 P_{bell0}) ⊕ 0 = 2 (P_{psiMinus})^Γ`. -/
noncomputable def witnessBell0 (dA dB : ℕ) (hA : 2 ≤ dA) (hB : 2 ≤ dB) : Op dA dB :=
  (2 : ℂ) • partialTranspose (projVec (psiMinus dA dB hA hB))

/-! ### Part 1: Primitive cube root of unity and the `Z_3^r` phase-average decomposition -/

/-- Algebraic primitive cube root of unity `ζ = (-1 + i √3) / 2`. -/
noncomputable def omega3 : ℂ :=
  ((-1 : ℂ) + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2

lemma omega3_sq_add_omega3_add_one : omega3 ^ 2 + omega3 + 1 = 0 := by
  unfold omega3
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  ring_nf
  rw [Complex.I_sq, hsq]
  ring

lemma omega3_cube : omega3 ^ 3 = 1 := by
  linear_combination (omega3 - 1) * omega3_sq_add_omega3_add_one

lemma star_omega3 : star omega3 = omega3 ^ 2 := by
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  unfold omega3
  simp only [Complex.star_def, map_div₀, map_add, map_neg, map_one, map_mul,
    Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring_nf
  rw [Complex.I_sq, hsq]
  ring

lemma omega3_pow_mod_three (k : ℕ) : omega3 ^ k = omega3 ^ (k % 3) := by
  have hdiv := Nat.div_add_mod k 3
  conv_lhs => rw [← hdiv, pow_add, pow_mul, omega3_cube, one_pow, one_mul]

lemma omega3_star_pow (a : Fin 3) : star (omega3 ^ a.val) = omega3 ^ (2 * a.val) := by
  rw [star_pow, star_omega3, ← pow_mul, mul_comm]

lemma omega3_sum_fin3 (e : ℤ) (hlo : -2 ≤ e) (hhi : e ≤ 2) :
    (∑ a : Fin 3, omega3 ^ (a.val * ((e % 3).toNat))) = if e = 0 then 3 else 0 := by
  have hmod : e % 3 = 0 ↔ e = 0 := by omega
  have hcases : (e % 3).toNat = 0 ∨ (e % 3).toNat = 1 ∨ (e % 3).toNat = 2 := by omega
  rw [Fin.sum_univ_three]
  rcases hcases with hc | hc | hc
  · have he0 : e = 0 := hmod.mp (by omega)
    simp [he0]
    norm_num
  · have hne : e ≠ 0 := fun h0 => by subst h0; omega
    simp only [hc, hne, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul,
      pow_zero, pow_one]
    linear_combination omega3_sq_add_omega3_add_one
  · have hne : e ≠ 0 := fun h0 => by subst h0; omega
    simp only [hc, hne, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul,
      pow_zero]
    linear_combination (omega3 ^ 2 - omega3 + 1) * omega3_sq_add_omega3_add_one

lemma omega3_zpow_factor (a : Fin 3) (e1 e2 e3 e4 : ℕ)
    (h1 : e1 ≤ 1) (h2 : e2 ≤ 1) (h3 : e3 ≤ 1) (h4 : e4 ≤ 1) :
    omega3 ^ (a.val * e1) * star (omega3 ^ (a.val * e2)) *
      star (omega3 ^ (a.val * e3)) * omega3 ^ (a.val * e4) =
    omega3 ^ (a.val * ((((e1 : ℤ) + (e4 : ℤ) - (e2 : ℤ) - (e3 : ℤ)) % 3).toNat)) := by
  rw [star_pow, star_pow, star_omega3, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  rw [omega3_pow_mod_three]
  conv_rhs => rw [omega3_pow_mod_three]
  congr 1
  fin_cases a <;> interval_cases e1 <;> interval_cases e2 <;> interval_cases e3 <;>
    interval_cases e4 <;> decide

/-- Diagonal Schmidt vector `∑_{k < min dA dB} s_k |k, k⟩`. -/
def schmidtDiagVec {dA dB : ℕ} (s : Fin (min dA dB) → ℝ) : Bip dA dB → ℂ :=
  fun p =>
    if h : p.1.val = p.2.val then
      ((s ⟨p.1.val, lt_min p.1.isLt (h ▸ p.2.isLt)⟩ : ℝ) : ℂ)
    else 0

/-- The `Z_3^r` phase-average operator `B(s) = 3^{-r} ∑_{z ∈ Z_3^r} |x_z ⊗ y_z⟩⟨x_z ⊗ y_z|`
for nonnegative Schmidt coefficients `s : Fin (min dA dB) → ℝ`. -/
noncomputable def z3PhaseAvg {dA dB : ℕ} (s : Fin (min dA dB) → ℝ) : Op dA dB :=
  (((3 : ℝ) ^ (min dA dB) : ℂ)⁻¹) •
    ∑ z : Fin (min dA dB) → Fin 3,
      projVec (vecKron
        (fun i : Fin dA =>
          if h : i.val < min dA dB then
            ((Real.sqrt (s ⟨i.val, h⟩) : ℝ) : ℂ) * omega3 ^ (z ⟨i.val, h⟩).val
          else 0)
        (fun j : Fin dB =>
          if h : j.val < min dA dB then
            ((Real.sqrt (s ⟨j.val, h⟩) : ℝ) : ℂ) * star (omega3 ^ (z ⟨j.val, h⟩).val)
          else 0))

lemma z3PhaseAvg_isSeparableCone {dA dB : ℕ} (s : Fin (min dA dB) → ℝ) :
    IsSeparableCone (z3PhaseAvg s) := by
  unfold z3PhaseAvg
  have hnn : (0 : ℝ) ≤ ((3 : ℝ) ^ (min dA dB))⁻¹ := inv_nonneg.mpr (pow_nonneg (by norm_num) _)
  have hcoe : (((3 : ℝ) ^ (min dA dB) : ℂ)⁻¹) = ((((3 : ℝ) ^ (min dA dB))⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcoe]
  refine isSeparableCone_smul hnn ?_
  exact isSeparableCone_sum Finset.univ fun _ _ => isSeparableCone_projVec_kron _ _

/-- Exact matrix entry identity for the `Z_3^r` phase average:
`z3PhaseAvg s = projVec (schmidtDiagVec s) + ∑_{i ≠ j < r} (s_i s_j) P_{e_i ⊗ f_j}`. -/
theorem z3PhaseAvg_eq {dA dB : ℕ} {s : Fin (min dA dB) → ℝ} (hs : ∀ k, 0 ≤ s k) :
    z3PhaseAvg s =
      projVec (schmidtDiagVec s) +
      Matrix.diagonal (fun p : Bip dA dB =>
        if h : p.1.val ≠ p.2.val ∧ p.1.val < min dA dB ∧ p.2.val < min dA dB then
          ((s ⟨p.1.val, h.2.1⟩ * s ⟨p.2.val, h.2.2⟩ : ℝ) : ℂ)
        else 0) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [z3PhaseAvg, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply,
    projVec_apply, vecKron_apply, Matrix.diagonal_apply, smul_eq_mul, star_mul',
    schmidtDiagVec]
  by_cases ha : a.val < min dA dB
  · by_cases hb : b.val < min dA dB
    · by_cases hc : c.val < min dA dB
      · by_cases hd : d.val < min dA dB
        · let a' : Fin (min dA dB) := ⟨a.val, ha⟩
          let b' : Fin (min dA dB) := ⟨b.val, hb⟩
          let c' : Fin (min dA dB) := ⟨c.val, hc⟩
          let d' : Fin (min dA dB) := ⟨d.val, hd⟩
          have hamp :
              (∑ z : Fin (min dA dB) → Fin 3,
                ((Real.sqrt (s a') : ℂ) * omega3 ^ (z a').val *
                 ((Real.sqrt (s b') : ℂ) * star (omega3 ^ (z b').val))) *
                (star ((Real.sqrt (s c') : ℂ) * omega3 ^ (z c').val) *
                 star ((Real.sqrt (s d') : ℂ) * star (omega3 ^ (z d').val)))) =
              ((Real.sqrt (s a') * Real.sqrt (s b') * Real.sqrt (s c') * Real.sqrt (s d') : ℝ) : ℂ) *
              (∑ z : Fin (min dA dB) → Fin 3,
                ∏ m : Fin (min dA dB),
                  omega3 ^ ((z m).val *
                    ((((if m = a' then (1 : ℤ) else 0) + (if m = d' then 1 else 0) -
                       (if m = b' then 1 else 0) - (if m = c' then 1 else 0)) % 3).toNat))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hstar_sq : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => Complex.conj_ofReal x
            have hprod :
                ∏ m : Fin (min dA dB),
                  omega3 ^ ((z m).val *
                    ((((if m = a' then (1 : ℤ) else 0) + (if m = d' then 1 else 0) -
                       (if m = b' then 1 else 0) - (if m = c' then 1 else 0)) % 3).toNat)) =
                omega3 ^ (z a').val * star (omega3 ^ (z b').val) *
                  star (omega3 ^ (z c').val) * omega3 ^ (z d').val := by
              have hfactor : ∀ m : Fin (min dA dB),
                  omega3 ^ ((z m).val *
                    ((((if m = a' then (1 : ℤ) else 0) + (if m = d' then 1 else 0) -
                       (if m = b' then 1 else 0) - (if m = c' then 1 else 0)) % 3).toNat)) =
                  omega3 ^ ((z m).val * (if m = a' then 1 else 0)) *
                  star (omega3 ^ ((z m).val * (if m = b' then 1 else 0))) *
                  star (omega3 ^ ((z m).val * (if m = c' then 1 else 0))) *
                  omega3 ^ ((z m).val * (if m = d' then 1 else 0)) := by
                intro m
                have h := omega3_zpow_factor (z m)
                  (if m = a' then 1 else 0) (if m = b' then 1 else 0)
                  (if m = c' then 1 else 0) (if m = d' then 1 else 0)
                  (by split_ifs <;> omega) (by split_ifs <;> omega)
                  (by split_ifs <;> omega) (by split_ifs <;> omega)
                rw [h]
                congr 3
                split_ifs <;> rfl
              simp_rw [hfactor, Finset.prod_mul_distrib]
              have hp : ∀ (f : Fin (min dA dB) → ℂ) (k : Fin (min dA dB)),
                  (∏ m : Fin (min dA dB), (if m = k then f m else (1 : ℂ))) = f k := fun f k => by
                rw [Finset.prod_eq_single k]
                · simp
                · intro m _ hm; simp [hm]
                · simp
              have hpa : (∏ m : Fin (min dA dB), omega3 ^ ((z m).val * if m = a' then 1 else 0)) =
                  omega3 ^ (z a').val := by
                have : ∀ m : Fin (min dA dB), omega3 ^ ((z m).val * if m = a' then 1 else 0) =
                    if m = a' then omega3 ^ (z m).val else 1 := by
                  intro m; split_ifs <;> simp
                simp_rw [this]; exact hp _ a'
              have hpb : (∏ m : Fin (min dA dB), star (omega3 ^ ((z m).val * if m = b' then 1 else 0))) =
                  star (omega3 ^ (z b').val) := by
                have : ∀ m : Fin (min dA dB), star (omega3 ^ ((z m).val * if m = b' then 1 else 0)) =
                    if m = b' then star (omega3 ^ (z m).val) else 1 := by
                  intro m; split_ifs <;> simp
                simp_rw [this]; exact hp _ b'
              have hpc : (∏ m : Fin (min dA dB), star (omega3 ^ ((z m).val * if m = c' then 1 else 0))) =
                  star (omega3 ^ (z c').val) := by
                have : ∀ m : Fin (min dA dB), star (omega3 ^ ((z m).val * if m = c' then 1 else 0)) =
                    if m = c' then star (omega3 ^ (z m).val) else 1 := by
                  intro m; split_ifs <;> simp
                simp_rw [this]; exact hp _ c'
              have hpd : (∏ m : Fin (min dA dB), omega3 ^ ((z m).val * if m = d' then 1 else 0)) =
                  omega3 ^ (z d').val := by
                have : ∀ m : Fin (min dA dB), omega3 ^ ((z m).val * if m = d' then 1 else 0) =
                    if m = d' then omega3 ^ (z m).val else 1 := by
                  intro m; split_ifs <;> simp
                simp_rw [this]; exact hp _ d'
              rw [hpa, hpb, hpc, hpd]
            rw [hprod]
            simp only [star_mul', star_star, hstar_sq, Complex.ofReal_mul]
            ring
          simp only [dite_eq_left ha, dite_eq_left hb, dite_eq_left hc, dite_eq_left hd]
          rw [hamp]
          -- Apply `Fintype.prod_sum` to factor the sum over `z : Fin (min dA dB) → Fin 3`!
          have hfact :
              (∑ z : Fin (min dA dB) → Fin 3,
                ∏ m : Fin (min dA dB),
                  omega3 ^ ((z m).val *
                    ((((if m = a' then (1 : ℤ) else 0) + (if m = d' then 1 else 0) -
                       (if m = b' then 1 else 0) - (if m = c' then 1 else 0)) % 3).toNat))) =
              ∏ m : Fin (min dA dB),
                (∑ t : Fin 3,
                  omega3 ^ (t.val *
                    ((((if m = a' then (1 : ℤ) else 0) + (if m = d' then 1 else 0) -
                       (if m = b' then 1 else 0) - (if m = c' then 1 else 0)) % 3).toNat))) := by
            exact (Fintype.prod_sum fun (m : Fin (min dA dB)) (t : Fin 3) =>
              omega3 ^ (t.val *
                ((((if m = a' then (1 : ℤ) else 0) + (if m = d' then 1 else 0) -
                   (if m = b' then 1 else 0) - (if m = c' then 1 else 0)) % 3).toNat))).symm
          rw [hfact]
          have heval : ∀ m : Fin (min dA dB),
              (∑ t : Fin 3,
                omega3 ^ (t.val *
                  ((((if m = a' then (1 : ℤ) else 0) + (if m = d' then 1 else 0) -
                     (if m = b' then 1 else 0) - (if m = c' then 1 else 0)) % 3).toNat))) =
              if (if m = a' then (1 : ℤ) else 0) + (if m = d' then 1 else 0) -
                 (if m = b' then 1 else 0) - (if m = c' then 1 else 0) = 0 then 3 else 0 := by
            intro m
            refine omega3_sum_fin3 _ ?_ ?_ <;> split_ifs <;> omega
          simp_rw [heval]
          have hcond :
              (∀ m : Fin (min dA dB),
                (if m = a' then (1 : ℤ) else 0) + (if m = d' then 1 else 0) -
                (if m = b' then 1 else 0) - (if m = c' then 1 else 0) = 0) ↔
              (a' = b' ∧ c' = d') ∨ (a' = c' ∧ b' = d' ∧ a' ≠ b') := by
            constructor
            · intro hall
              have hma := hall a'
              have hmb := hall b'
              have hmc := hall c'
              by_cases hab : a' = b'
              · left
                refine ⟨hab, ?_⟩
                rw [hab] at hmc
                by_contra hcd
                simp [hcd] at hmc
              · right
                have hac : a' = c' := by
                  by_contra hne
                  simp [hab, hne] at hma
                  split_ifs at hma <;> omega
                rw [hac] at hmb hab
                have hbd : b' = d' := by
                  by_contra hne
                  simp [Ne.symm hab, hne] at hmb
                exact ⟨hac, hbd, fun h => hab (hac.symm.trans h)⟩
            · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩) m
              · rw [h1, h2]; split_ifs <;> omega
              · rw [h1, h2]; split_ifs <;> omega
          have h3r_ne : ((3 : ℂ) ^ (min dA dB)) ≠ 0 := pow_ne_zero (min dA dB) (by norm_num)
          have hinv_eq : (((3 : ℝ) ^ (min dA dB) : ℂ)⁻¹) * ((3 : ℂ) ^ (min dA dB)) = 1 := by
            have : ((3 : ℝ) : ℂ) = (3 : ℂ) := by norm_num
            rw [this, inv_mul_cancel₀ h3r_ne]
          by_cases hmult : (a' = b' ∧ c' = d') ∨ (a' = c' ∧ b' = d' ∧ a' ≠ b')
          · have hall := hcond.mpr hmult
            have hprod3 : (∏ m : Fin (min dA dB),
                if (if m = a' then (1 : ℤ) else 0) + (if m = d' then 1 else 0) -
                   (if m = b' then 1 else 0) - (if m = c' then 1 else 0) = 0 then (3 : ℂ) else 0) =
                (3 : ℂ) ^ (min dA dB) := by
              have : ∀ m : Fin (min dA dB),
                  (if (if m = a' then (1 : ℤ) else 0) + (if m = d' then 1 else 0) -
                     (if m = b' then 1 else 0) - (if m = c' then 1 else 0) = 0 then (3 : ℂ) else 0) = 3 :=
                fun m => ite_eq_left (hall m)
              simp_rw [this, Finset.prod_const, Finset.card_fin]
            rw [hprod3]
            have hcancel : (((3 : ℝ) ^ (min dA dB) : ℂ)⁻¹) *
                (((Real.sqrt (s a') * Real.sqrt (s b') * Real.sqrt (s c') * Real.sqrt (s d') : ℝ) : ℂ) *
                 (3 : ℂ) ^ (min dA dB)) =
                ((Real.sqrt (s a') * Real.sqrt (s b') * Real.sqrt (s c') * Real.sqrt (s d') : ℝ) : ℂ) := by
              calc (((3 : ℝ) ^ (min dA dB) : ℂ)⁻¹) *
                    (((Real.sqrt (s a') * Real.sqrt (s b') * Real.sqrt (s c') * Real.sqrt (s d') : ℝ) : ℂ) *
                     (3 : ℂ) ^ (min dA dB))
                  = (((3 : ℝ) ^ (min dA dB) : ℂ)⁻¹ * (3 : ℂ) ^ (min dA dB)) *
                    ((Real.sqrt (s a') * Real.sqrt (s b') * Real.sqrt (s c') * Real.sqrt (s d') : ℝ) : ℂ) := by ring
                _ = _ := by rw [hinv_eq, one_mul]
            rw [hcancel]
            rcases hmult with ⟨hab', hcd'⟩ | ⟨hac', hbd', hab'⟩
            · have habv : a.val = b.val := congr_arg (Fin.val : Fin (min dA dB) → ℕ) hab'
              have hcdv : c.val = d.val := congr_arg (Fin.val : Fin (min dA dB) → ℕ) hcd'
              simp only [habv, hcdv, ↓reduceDIte, ne_eq, not_true_eq_false, false_and,
                ite_self, add_zero, Complex.star_def, Complex.conj_ofReal]
              rw [← hab', ← hcd']
              have hsq1 : Real.sqrt (s a') * Real.sqrt (s a') = s a' := Real.mul_self_sqrt (hs a')
              have hsq2 : Real.sqrt (s c') * Real.sqrt (s c') = s c' := Real.mul_self_sqrt (hs c')
              have hreal : Real.sqrt (s a') * Real.sqrt (s a') * Real.sqrt (s c') * Real.sqrt (s c') =
                  s a' * s c' := by nlinarith [hsq1, hsq2]
              rw [hreal, Complex.ofReal_mul]
              congr 1
              · congr 1; exact congr_arg s (Fin.ext habv)
              · congr 1; exact congr_arg s (Fin.ext hcdv)
            · have hac : a = c := Fin.ext (congr_arg (Fin.val : Fin (min dA dB) → ℕ) hac')
              have hbd : b = d := Fin.ext (congr_arg (Fin.val : Fin (min dA dB) → ℕ) hbd')
              have habv : a.val ≠ b.val := fun h => hab' (Fin.ext h)
              have hdiag1 : a.val ≠ b.val ∧ a.val < min dA dB ∧ b.val < min dA dB := ⟨habv, ha, hb⟩
              have heq_ab : (a, b) = (c, d) := Prod.ext hac hbd
              rw [← hac', ← hbd']
              simp only [heq_ab, dite_eq_right habv, dite_eq_left hdiag1, ↓reduceIte, zero_mul, zero_add]
              have hsq1 : Real.sqrt (s a') * Real.sqrt (s a') = s a' := Real.mul_self_sqrt (hs a')
              have hsq2 : Real.sqrt (s b') * Real.sqrt (s b') = s b' := Real.mul_self_sqrt (hs b')
              have hreal : Real.sqrt (s a') * Real.sqrt (s b') * Real.sqrt (s a') * Real.sqrt (s b') =
                  s a' * s b' := by nlinarith [hsq1, hsq2]
              rw [hreal]
          · have hnotall : ¬ ∀ m : Fin (min dA dB),
                (if m = a' then (1 : ℤ) else 0) + (if m = d' then 1 else 0) -
                (if m = b' then 1 else 0) - (if m = c' then 1 else 0) = 0 :=
              fun hall => hmult (hcond.mp hall)
            push Not at hnotall
            rcases hnotall with ⟨m0, hm0⟩
            have hprod0 : (∏ m : Fin (min dA dB),
                if (if m = a' then (1 : ℤ) else 0) + (if m = d' then 1 else 0) -
                   (if m = b' then 1 else 0) - (if m = c' then 1 else 0) = 0 then (3 : ℂ) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ m0) (ite_eq_right hm0)
            rw [hprod0, mul_zero, mul_zero]
            have h1 : ¬ (a.val = b.val ∧ c.val = d.val) := by
              rintro ⟨h1, h2⟩; exact hmult (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
            have h2 : ¬ ((a, b) = (c, d) ∧ a.val ≠ b.val) := by
              rintro ⟨heq, hne⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact hmult (Or.inr ⟨rfl, rfl, fun h => hne (congr_arg Fin.val h)⟩)
            symm
            have hp0 : (if h : a.val = b.val then (s ⟨a.val, lt_min a.isLt (h ▸ b.isLt)⟩ : ℂ) else 0) *
                star (if h : c.val = d.val then (s ⟨c.val, lt_min c.isLt (h ▸ d.isLt)⟩ : ℂ) else 0) = 0 := by
              by_cases hab : a.val = b.val
              · have hcd : c.val ≠ d.val := fun h => h1 ⟨hab, h⟩
                simp [hab, hcd]
              · simp [hab]
            have hd0 : (if (a, b) = (c, d) then
                if h : a.val ≠ b.val ∧ a.val < min dA dB ∧ b.val < min dA dB then
                  ((s ⟨a.val, h.2.1⟩ * s ⟨b.val, h.2.2⟩ : ℝ) : ℂ)
                else 0 else 0) = 0 := by
              by_cases heq : (a, b) = (c, d)
              · have hne : ¬ a.val ≠ b.val := fun h => h2 ⟨heq, h⟩
                simp [heq, hne]
              · simp [heq]
            rw [hp0, hd0, add_zero]
        · simp only [dite_eq_right hd, star_zero, mul_zero, Finset.sum_const_zero]
          have hcd : c.val ≠ d.val := by omega
          have hne : (a, b) ≠ (c, d) ∨ ¬ (a.val ≠ b.val ∧ a.val < min dA dB ∧ b.val < min dA dB) := by
            by_cases h : (a, b) = (c, d)
            · right; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; intro h'; exact hd h'.2.2
            · left; exact h
          simp only [dite_eq_right hcd, star_zero, mul_zero, zero_add]
          rcases hne with h | h
          · simp only [ite_eq_right h]
          · simp only [dite_eq_right h, ite_self]
      · simp only [dite_eq_right hc, star_zero, zero_mul, mul_zero, Finset.sum_const_zero]
        have hcd : c.val ≠ d.val := by omega
        have hne : (a, b) ≠ (c, d) ∨ ¬ (a.val ≠ b.val ∧ a.val < min dA dB ∧ b.val < min dA dB) := by
          by_cases h : (a, b) = (c, d)
          · right; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; intro h'; exact hc h'.2.1
          · left; exact h
        simp only [dite_eq_right hcd, star_zero, mul_zero, zero_add]
        rcases hne with h | h
        · simp only [ite_eq_right h]
        · simp only [dite_eq_right h, ite_self]
    · simp only [dite_eq_right hb, mul_zero, zero_mul, Finset.sum_const_zero]
      have hab : a.val ≠ b.val := by omega
      have hdiag0 : ¬ (a.val ≠ b.val ∧ a.val < min dA dB ∧ b.val < min dA dB) := fun h => hb h.2.2
      simp only [dite_eq_right hab, zero_mul, dite_eq_right hdiag0, ite_self, add_zero]
  · simp only [dite_eq_right ha, zero_mul, Finset.sum_const_zero, mul_zero]
    have hab : a.val ≠ b.val := by omega
    have hdiag0 : ¬ (a.val ≠ b.val ∧ a.val < min dA dB ∧ b.val < min dA dB) := fun h => ha h.2.1
    simp only [dite_eq_right hab, zero_mul, dite_eq_right hdiag0, ite_self, add_zero]

lemma isHermitian_conj_same {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) : (A * X * Aᴴ).IsHermitian := by
  change (A * X * Aᴴ)ᴴ = A * X * Aᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc]

/-- Local unitary invariance of `IsSeparableCone` and `interior (sepConeSet)`. -/
lemma mem_interior_sepConeSet_conj_local_unitary {dA dB : ℕ}
    (U : Matrix.unitaryGroup (Fin dA) ℂ) (V : Matrix.unitaryGroup (Fin dB) ℂ)
    {X : HermOp dA dB} (hX : X ∈ interior (sepConeSet dA dB)) :
    (⟨matKron U.1 V.1 * X.1 * (matKron U.1 V.1)ᴴ,
      isHermitian_conj_same (matKron U.1 V.1) X.2⟩ : HermOp dA dB) ∈
      interior (sepConeSet dA dB) := by
  let W := matKron U.1 V.1
  have hWW : W * Wᴴ = 1 := by
    simpa [W, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (matKron_mem_unitary U V)
  have hWstarW : Wᴴ * W = 1 := by
    simpa [W, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (matKron_mem_unitary U V)
  let conjBack : HermOp dA dB → HermOp dA dB := fun Y =>
    ⟨Wᴴ * Y.1 * W, by
      have hYH : Y.1ᴴ = Y.1 := (Matrix.isHermitian_iff_isSelfAdjoint.mpr Y.2).eq
      change (Wᴴ * Y.1 * W)ᴴ = Wᴴ * Y.1 * W
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hYH, Matrix.mul_assoc]⟩
  have hcont : Continuous conjBack := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous fun Y : HermOp dA dB =>
      ∑ k : Bip dA dB, (∑ l : Bip dA dB, Wᴴ i l * Y.1 l k) * W k j
    refine continuous_finsetSum _ fun k _ => ?_
    refine Continuous.mul ?_ continuous_const
    refine continuous_finsetSum _ fun l _ => ?_
    exact continuous_const.mul ((continuous_apply k).comp ((continuous_apply l).comp continuous_subtypeVal))
  rw [mem_interior] at hX ⊢
  rcases hX with ⟨O, hOsub, hOopen, hXO⟩
  refine ⟨conjBack ⁻¹' O, ?_, hOopen.preimage hcont, ?_⟩
  · intro Y hY
    have hsep : IsSeparableCone (Wᴴ * Y.1 * W) := hOsub hY
    have hconj := isSeparableCone_conj_local U.1 V.1 hsep
    have heq : W * (Wᴴ * Y.1 * W) * Wᴴ = Y.1 := by
      calc W * (Wᴴ * Y.1 * W) * Wᴴ = (W * Wᴴ) * Y.1 * (W * Wᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = Y.1 := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at hconj
  · change conjBack ⟨W * X.1 * Wᴴ, _⟩ ∈ O
    have heq : conjBack ⟨W * X.1 * Wᴴ,
        isHermitian_conj_same W X.2⟩ = X := by
      apply Subtype.ext
      change Wᴴ * (W * X.1 * Wᴴ) * W = X.1
      calc Wᴴ * (W * X.1 * Wᴴ) * W = (Wᴴ * W) * X.1 * (Wᴴ * W) := by
            simp only [Matrix.mul_assoc]
        _ = X.1 := by rw [hWstarW, Matrix.one_mul, Matrix.mul_one]
    rwa [heq]

/-- Helper: diagonal matrix with nonnegative entries is in the separable cone. -/
lemma diagonal_isSeparableCone {dA dB : ℕ} {d : Bip dA dB → ℝ} (hd : ∀ p, 0 ≤ d p) :
    IsSeparableCone (Matrix.diagonal fun p => (d p : ℂ)) := by
  have h : Matrix.diagonal (fun p : Bip dA dB => (d p : ℂ)) =
      ∑ p : Bip dA dB, (d p : ℂ) •
        projVec (vecKron (Pi.single (M := fun _ => ℂ) p.1 1) (Pi.single (M := fun _ => ℂ) p.2 1)) := by
    ext ⟨a, b⟩ ⟨c, e⟩
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, projVec_apply,
      vecKron_apply, Pi.single_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases h1 : a = c <;> by_cases h2 : b = e
    · subst h1; subst h2
      rw [Finset.sum_eq_single (a, b)]
      · simp
      · intro p _ hp
        have : a ≠ p.1 ∨ b ≠ p.2 := by
          by_contra hcon; push Not at hcon; exact hp (Prod.ext hcon.1.symm hcon.2.symm)
        rcases this with h' | h' <;> simp [h']
      · simp
    · simp only [h1, h2, and_false, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hb : b = p.2
      · have he : e ≠ p.2 := fun h => h2 (hb.trans h.symm)
        simp [hb, he]
      · simp [hb]
    · simp only [h1, false_and, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases ha : a = p.1
      · have hc : c ≠ p.1 := fun h => h1 (ha.trans h.symm)
        simp [ha, hc]
      · simp [ha]
    · simp only [h1, false_and, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases ha : a = p.1
      · have hc : c ≠ p.1 := fun h => h1 (ha.trans h.symm)
        simp [ha, hc]
      · simp [ha]
  rw [h]
  exact isSeparableCone_sum Finset.univ fun p _ =>
    isSeparableCone_smul (hd p) (isSeparableCone_projVec_kron _ _)

/-- Schmidt remainder algebraic bound (`0 ≤ 1 - 2 s t`, equality iff `s = t` and `s^2 + t^2 = 1`). -/
lemma schmidt_remainder_bound {s t : ℝ} (h : s ^ 2 + t ^ 2 ≤ 1) :
    0 ≤ 1 - 2 * s * t ∧ (1 - 2 * s * t = 0 ↔ s = t ∧ s ^ 2 + t ^ 2 = 1) := by
  constructor
  · nlinarith [sq_nonneg (s - t)]
  · constructor
    · intro he
      have hz : (s - t) ^ 2 = 0 := by nlinarith [sq_nonneg (s - t)]
      have hst : s = t := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
      exact ⟨hst, by nlinarith [sq_nonneg (s - t)]⟩
    · rintro ⟨rfl, hss⟩; nlinarith

/-- For any unit vector `v`, `1 + 2 P_v` lies in the separable cone; and if `P_v ∉ M_2`,
`1 + 2 P_v` lies in the interior of the separable cone. -/
theorem one_add_two_projVec_sep_and_interior {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {v : Bip dA dB → ℂ} (hv : IsUnitVec v) :
    IsSeparableCone ((1 : Op dA dB) + (2 : ℂ) • projVec v) ∧
      (¬ IsM2 hA hB (projVec v) →
        (⟨(1 : Op dA dB) + (2 : ℂ) • projVec v,
          Matrix.isHermitian_one.add (by
            change ((2 : ℂ) • projVec v)ᴴ = (2 : ℂ) • projVec v
            rw [Matrix.conjTranspose_smul, (projVec_isHermitian v).eq]
            simp)⟩ : HermOp dA dB) ∈ interior (sepConeSet dA dB)) := by
  obtain ⟨U, V, s, hs_nn, hs_anti, hs_sum, rfl⟩ := schmidt_decomposition hv
  have hr2 : 2 ≤ min dA dB := le_min hA hB
  let k0 : Fin (min dA dB) := ⟨0, by omega⟩
  let k1 : Fin (min dA dB) := ⟨1, by omega⟩
  have hsum01 : s k0 ^ 2 + s k1 ^ 2 ≤ 1 := by
    rw [← hs_sum]
    have hsub : ({k0, k1} : Finset (Fin (min dA dB))) ⊆ Finset.univ := Finset.subset_univ _
    have hne : k0 ≠ k1 := by intro h; have := congr_arg Fin.val h; simp [k0, k1] at this
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => s k ^ 2) hsub
      (fun _ _ _ => sq_nonneg _)
    simpa [Finset.sum_pair hne] using hle
  have hrem := schmidt_remainder_bound hsum01
  -- Diagonal remainder `R = 1 - 2 * diagOff`
  let remDiag : Bip dA dB → ℝ := fun p =>
    if h : p.1.val ≠ p.2.val ∧ p.1.val < min dA dB ∧ p.2.val < min dA dB then
      1 - 2 * (s ⟨p.1.val, h.2.1⟩ * s ⟨p.2.val, h.2.2⟩)
    else 1
  have hrem_lb : ∀ p : Bip dA dB, 1 - 2 * s k0 * s k1 ≤ remDiag p := by
    intro p
    dsimp only [remDiag]
    split_ifs with h
    · let i : Fin (min dA dB) := ⟨p.1.val, h.2.1⟩
      let j : Fin (min dA dB) := ⟨p.2.val, h.2.2⟩
      have hij : i ≠ j := fun heq => h.1 (congr_arg Fin.val heq)
      have hprod_le : s i * s j ≤ s k0 * s k1 := by
        by_cases hi0 : i = k0
        · rw [hi0]
          have hj1 : k1 ≤ j := by
            have hjne : j.val ≠ 0 := fun h0 => hij (hi0.trans (Fin.ext h0.symm))
            exact Fin.mk_le_mk.mpr (show 1 ≤ p.2.val by dsimp [j] at hjne; omega)
          exact mul_le_mul_of_nonneg_left (hs_anti hj1) (hs_nn k0)
        · have hi1 : k1 ≤ i := by
            have hine : i.val ≠ 0 := fun h0 => hi0 (Fin.ext h0)
            exact Fin.mk_le_mk.mpr (show 1 ≤ p.1.val by dsimp [i] at hine; omega)
          have hj0 : k0 ≤ j := Fin.mk_le_mk.mpr (Nat.zero_le _)
          calc s i * s j ≤ s k1 * s k0 :=
                mul_le_mul (hs_anti hi1) (hs_anti hj0) (hs_nn j) (hs_nn k1)
            _ = s k0 * s k1 := mul_comm _ _
      linarith
    · have h0 : 0 ≤ 2 * s k0 * s k1 := mul_nonneg (mul_nonneg (by norm_num) (hs_nn k0)) (hs_nn k1)
      linarith
  have hdecomp_diag :
      (1 : Op dA dB) + (2 : ℂ) • projVec (schmidtDiagVec s) =
        (2 : ℂ) • z3PhaseAvg s + Matrix.diagonal (fun p => (remDiag p : ℂ)) := by
    rw [z3PhaseAvg_eq hs_nn]
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul, remDiag]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      split_ifs with h <;> push_cast <;> ring
    · simp only [hpq, ↓reduceIte, add_zero, zero_add]
  have hconj_eq :
      (1 : Op dA dB) + (2 : ℂ) • projVec (matKron U.1 V.1 *ᵥ schmidtDiagVec s) =
        matKron U.1 V.1 * ((1 : Op dA dB) + (2 : ℂ) • projVec (schmidtDiagVec s)) *
          (matKron U.1 V.1)ᴴ := by
    have hUU : matKron U.1 V.1 * (matKron U.1 V.1)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (matKron_mem_unitary U V)
    rw [← mul_projVec_mul_conjTranspose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      hUU, Matrix.mul_smul, Matrix.smul_mul]
  constructor
  · change IsSeparableCone ((1 : Op dA dB) + (2 : ℂ) • projVec (matKron U.1 V.1 *ᵥ schmidtDiagVec s))
    rw [hconj_eq, hdecomp_diag]
    refine isSeparableCone_conj_local U.1 V.1 ?_
    refine isSeparableCone_add (isSeparableCone_smul (by norm_num) (z3PhaseAvg_isSeparableCone s)) ?_
    exact diagonal_isSeparableCone fun p => le_trans hrem.1 (hrem_lb p)
  · intro hnotM2
    have heps_pos : 0 < 1 - 2 * s k0 * s k1 := by
      refine lt_of_le_of_ne hrem.1 fun h0 => hnotM2 ?_
      have heq := hrem.2.mp h0.symm
      have hs01 : s k0 = s k1 ∧ s k0 ^ 2 + s k1 ^ 2 = 1 := heq
      have hs0_val : s k0 = (Real.sqrt 2)⁻¹ := by
        have hsq : s k0 ^ 2 = 1 / 2 := by nlinarith [hs01.1, hs01.2]
        have h1 : s k0 = Real.sqrt (1 / 2) := by
          rw [← Real.sqrt_sq (hs_nn k0), hsq]
        rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
      have hs1_val : s k1 = (Real.sqrt 2)⁻¹ := by rw [← hs01.1, hs0_val]
      have hrest0 : ∀ k : Fin (min dA dB), 2 ≤ k.val → s k = 0 := by
        intro k hk
        have hsub : ({k0, k1, k} : Finset (Fin (min dA dB))) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => s x ^ 2) hsub
          (fun _ _ _ => sq_nonneg _)
        have h01 : k0 ≠ k1 := fun h => by have := congr_arg Fin.val h; simp [k0, k1] at this
        have h0k : k0 ≠ k := fun h => by have := congr_arg Fin.val h; simp [k0] at this; omega
        have h1k : k1 ≠ k := fun h => by have := congr_arg Fin.val h; simp [k1] at this; omega
        have hpair : ∑ x ∈ ({k0, k1, k} : Finset (Fin (min dA dB))), s x ^ 2 =
            s k0 ^ 2 + s k1 ^ 2 + s k ^ 2 := by
          rw [Finset.sum_insert (by simp [h01, h0k]), Finset.sum_insert (by simp [h1k]),
            Finset.sum_singleton]
          ring
        rw [hpair, hs_sum, hs01.2] at hle
        exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hvec_eq : schmidtDiagVec s = bell0 dA dB hA hB := by
        ext ⟨a, b⟩
        simp only [schmidtDiagVec, bell0, Prod.mk.injEq]
        by_cases h00 : a = ⟨0, by omega⟩ ∧ b = ⟨0, by omega⟩
        · rcases h00 with ⟨rfl, rfl⟩
          simp [hs0_val, k0]
        · by_cases h11 : a = ⟨1, by omega⟩ ∧ b = ⟨1, by omega⟩
          · rcases h11 with ⟨rfl, rfl⟩
            simp [hs1_val, k1]
          · simp only [h00, h11, or_self, ↓reduceIte]
            split_ifs with hab
            · have ha2 : 2 ≤ a.val := by
                by_contra hlt
                have hcases : a.val = 0 ∨ a.val = 1 := by omega
                rcases hcases with ha0 | ha1
                · exact h00 ⟨Fin.ext ha0, Fin.ext (hab.symm.trans ha0)⟩
                · exact h11 ⟨Fin.ext ha1, Fin.ext (hab.symm.trans ha1)⟩
              have hz := hrest0 ⟨a.val, lt_min a.isLt (hab ▸ b.isLt)⟩ ha2
              simp [hz]
            · rfl
      refine ⟨U, V, ?_⟩
      change projVec (matKron U.1 V.1 *ᵥ schmidtDiagVec s) = _
      rw [← mul_projVec_mul_conjTranspose, hvec_eq]
    -- Peel off `ε • 1` from `remDiag` to write `1 + 2 P_diag = A_sep + ε • 1`!
    set ε := 1 - 2 * s k0 * s k1
    have hpeel : (1 : Op dA dB) + (2 : ℂ) • projVec (schmidtDiagVec s) =
        ((2 : ℂ) • z3PhaseAvg s + Matrix.diagonal (fun p => ((remDiag p - ε : ℝ) : ℂ))) +
        (ε : ℂ) • (1 : Op dA dB) := by
      rw [hdecomp_diag]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
        smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq; simp; ring
      · simp [hpq]
    have hAsep : IsSeparableCone
        ((2 : ℂ) • z3PhaseAvg s + Matrix.diagonal (fun p => ((remDiag p - ε : ℝ) : ℂ))) :=
      isSeparableCone_add (isSeparableCone_smul (by norm_num) (z3PhaseAvg_isSeparableCone s))
        (diagonal_isSeparableCone fun p => sub_nonneg.mpr (hrem_lb p))
    have hA_H : ((2 : ℂ) • z3PhaseAvg s +
        Matrix.diagonal (fun p => ((remDiag p - ε : ℝ) : ℂ))).IsHermitian :=
      isSeparableCone_isHermitian hAsep
    have hdiag_int :
        (⟨(1 : Op dA dB) + (2 : ℂ) • projVec (schmidtDiagVec s),
          Matrix.isHermitian_one.add (by
            change ((2 : ℂ) • projVec (schmidtDiagVec s))ᴴ = (2 : ℂ) • projVec (schmidtDiagVec s)
            rw [Matrix.conjTranspose_smul, (projVec_isHermitian _).eq]; simp)⟩ : HermOp dA dB) ∈
          interior (sepConeSet dA dB) := by
      -- Write as `((1 + ε)⁻¹) • ((1 + ε) • A) + ...` using `blend_interior_sepCone`!
      let Aop : HermOp dA dB := ⟨_, hA_H⟩
      let Iop : HermOp dA dB := ⟨1, Matrix.isHermitian_one⟩
      have h1int : Iop ∈ interior (sepConeSet dA dB) :=
        one_mem_interior_sepConeSet (by omega) (by omega)
      have hA_scaled : (2 : ℝ) • Aop ∈ sepConeSet dA dB := by
        change IsSeparableCone ((2 : ℝ) • Aop.1)
        rw [real_smul_op]
        exact isSeparableCone_smul (by norm_num) hAsep
      have hI_int : (2 * ε : ℝ) • Iop ∈ interior (sepConeSet dA dB) := by
        have hpos : 0 < 2 * ε := by linarith
        rw [mem_interior] at h1int ⊢
        rcases h1int with ⟨O, hOsub, hOopen, h1O⟩
        refine ⟨(fun Y : HermOp dA dB => (2 * ε)⁻¹ • Y) ⁻¹' O, ?_,
          hOopen.preimage (continuous_const_smul _), ?_⟩
        · intro Y hY
          have hsep : IsSeparableCone ((2 * ε)⁻¹ • Y.1) := hOsub hY
          have hsc := isSeparableCone_smul (le_of_lt hpos) hsep
          have heq : ((2 * ε : ℝ) : ℂ) • ((2 * ε)⁻¹ • Y.1) = Y.1 := by
            rw [real_smul_op, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hpos),
              Complex.ofReal_one, one_smul]
          rwa [heq] at hsc
        · change (2 * ε)⁻¹ • ((2 * ε) • Iop) ∈ O
          rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul]
      have hbl := blend_interior_sepCone hA_scaled hI_int (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      convert hbl using 1
      apply Subtype.ext
      change (1 : Op dA dB) + (2 : ℂ) • projVec (schmidtDiagVec s) =
        ((1 / 2 : ℝ) • ((2 : ℝ) • Aop.1) + (1 - 1 / 2 : ℝ) • ((2 * ε : ℝ) • Iop.1))
      rw [hpeel]
      simp only [smul_smul, Iop]
      rw [real_smul_op, real_smul_op]
      have h1 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
      have h2 : (1 - 1 / 2 : ℝ) * (2 * ε) = ε := by ring
      rw [h1, h2, Complex.ofReal_one, one_smul]
    have hfin := mem_interior_sepConeSet_conj_local_unitary U V hdiag_int
    convert hfin using 1
    exact Subtype.ext hconj_eq

/-- For every density operator `ω`, `whiteNoiseMix ω` is a separable state. -/
theorem whiteNoiseMix_isSeparable {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {ω : Op dA dB} (hω : IsDensityOp ω) :
    IsSeparable (whiteNoiseMix ω) := by
  have hD : (0 : ℝ) < (dA * dB + 2 : ℕ) := by
    exact_mod_cast (by positivity : 0 < dA * dB + 2)
  have hDc : ((dA * dB + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_ev : ∑ k : Bip dA dB, hω.1.1.eigenvalues k = 1 := by
    have htr := congr_arg Matrix.trace (psd_spectral_sum hω.1)
    conv_lhs at htr => rw [hω.2]
    rw [Matrix.trace_sum] at htr
    have hterm : ∀ k : Bip dA dB,
        (((hω.1.1.eigenvalues k : ℝ) : ℂ) • projVec (⇑(hω.1.1.eigenvectorBasis k))).trace =
          (hω.1.1.eigenvalues k : ℂ) := by
      intro k
      rw [Matrix.trace_smul, projVec_trace, psd_eigenvector_unit hω.1.1 k, Complex.ofReal_one,
        smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl fun k _ => hterm k, ← Complex.ofReal_sum] at htr
    exact (Complex.ofReal_eq_one.mp htr.symm)
  have h12_sep : IsSeparableCone ((1 : Op dA dB) + (2 : ℂ) • ω) := by
    have hexp : (1 : Op dA dB) + (2 : ℂ) • ω =
        ∑ k : Bip dA dB, ((hω.1.1.eigenvalues k : ℝ) : ℂ) •
          ((1 : Op dA dB) + (2 : ℂ) • projVec (⇑(hω.1.1.eigenvectorBasis k))) := by
      conv_lhs => arg 2; arg 2; rw [psd_spectral_sum hω.1]
      rw [Finset.smul_sum]
      simp_rw [smul_add, smul_smul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum_ev, Complex.ofReal_one, one_smul]
      · refine Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    rw [hexp]
    refine isSeparableCone_sum Finset.univ fun k _ => ?_
    exact isSeparableCone_smul (hω.1.eigenvalues_nonneg k)
      (one_add_two_projVec_sep_and_interior hA hB (psd_eigenvector_unit hω.1.1 k)).1
  have hsep : IsSeparableCone (whiteNoiseMix ω) := by
    unfold whiteNoiseMix
    simp only [Nat.cast_ofNat]
    have hcoe : (((dA * dB + 2 : ℕ) : ℂ)⁻¹) = ((((dA * dB + 2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hcoe]
    exact isSeparableCone_smul (inv_nonneg.mpr (le_of_lt hD)) h12_sep
  refine ⟨⟨isSeparableCone_posSemidef hsep, ?_⟩, hsep⟩
  unfold whiteNoiseMix
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, hω.2]
  simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  exact inv_mul_cancel₀ (by simpa [Nat.cast_add, Nat.cast_mul] using hDc)

/-! ### Part 2: Measure-free 6-Pauli 2-design identity and supporting-ray uniqueness -/

/-- The 6 Pauli eigenstates on `ℂ^2`: `|0⟩, |1⟩, |+⟩, |-⟩, |+i⟩, |-i⟩`. -/
noncomputable def pauli6 : Fin 6 → (Fin 2 → ℂ)
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹]
  | 3 => ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹]
  | 4 => ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹]
  | 5 => ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹]

/-- The 2-qubit SWAP operator `F` on `ℂ^2 ⊗ ℂ^2`. -/
def swap2 : Op 2 2 :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Finite 6-Pauli 2-design identity: `∑_{k=0}^5 |p_k ⊗ p_k⟩⟨p_k ⊗ p_k| = I_4 + F`.
Replaces the Haar measure integral `I_4 + F = 6 E[P_{x ⊗ x}]` with zero measure theory. -/
theorem sixPauli_two_design :
    ∑ k : Fin 6, projVec (vecKron (pauli6 k) (pauli6 k)) = (1 : Op 2 2) + swap2 := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hs2_inv : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, hs2]
  have hs2_inv4 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 4 = (4 : ℂ)⁻¹ := by
    calc (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 4 = ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2) ^ 2 := by ring
      _ = ((2 : ℂ)⁻¹) ^ 2 := by rw [hs2_inv]
      _ = (4 : ℂ)⁻¹ := by norm_num
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.sum_apply, Fin.sum_univ_six, projVec_apply, vecKron_apply,
    Matrix.add_apply, Matrix.one_apply, swap2, Matrix.of_apply, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pauli6, Complex.conj_ofReal] <;>
    ring_nf <;>
    simp [Complex.I_sq, hs2_inv4] <;>
    norm_num

/-- Unitary invariance of `I_4 + F` under `U ⊗ U` for every `2 × 2` unitary `U`. -/
private lemma id_add_swap2_unitary_invariant (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    matKron U.1 U.1 * ((1 : Op 2 2) + swap2) * (matKron U.1 U.1)ᴴ = (1 : Op 2 2) + swap2 := by
  have hUU : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hK : matKron U.1 U.1 * (matKron U.1 U.1)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (matKron_mem_unitary U U)
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hK]
  congr 1
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matKron_apply, swap2,
    Matrix.of_apply, Fintype.sum_prod_type, star_mul']
  have hrow : ∀ x y : Fin 2, (∑ k : Fin 2, U.1 x k * star (U.1 y k)) = if x = y then 1 else 0 := by
    intro x y
    have hxy := congr_fun (congr_fun hUU x) y
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hxy
  have hlhs :
      (∑ i : Fin 2, ∑ j : Fin 2,
        (∑ p : Fin 2, ∑ q : Fin 2,
          U.1 a p * U.1 b q * (if p = j ∧ q = i then 1 else 0)) *
        (star (U.1 c i) * star (U.1 d j))) =
      (∑ j : Fin 2, U.1 a j * star (U.1 d j)) * (∑ i : Fin 2, U.1 b i * star (U.1 c i)) := by
    have hinner : ∀ i j : Fin 2,
        (∑ p : Fin 2, ∑ q : Fin 2, U.1 a p * U.1 b q * (if p = j ∧ q = i then 1 else 0)) =
        U.1 a j * U.1 b i := fun i j => by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro q _ hq; simp [hq]
        · simp
      · intro p _ hp; simp [hp]
      · simp
    simp_rw [hinner]
    rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs, hrow a d, hrow b c]
  by_cases h1 : a = d <;> by_cases h2 : b = c <;> simp [h1, h2]

/-- Explicit `2 × 2` unitary mapping `|0⟩ ↦ x` for any unit vector `x : Fin 2 → ℂ`. -/
def unitaryFromVec2 {x : Fin 2 → ℂ} (hx : IsUnitVec x) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![x 0, -star (x 1); x 1, star (x 0)], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hsum : x 0 * (starRingEnd ℂ) (x 0) + x 1 * (starRingEnd ℂ) (x 1) = 1 := by
      have h1 : star x ⬝ᵥ x = 1 := by rw [star_dotProduct_self, hx, Complex.ofReal_one]
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def] at h1
      linear_combination h1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hsum
    · ring
    · ring
    · linear_combination hsum⟩

private lemma unitaryFromVec2_mul_e0 {x : Fin 2 → ℂ} (hx : IsUnitVec x) :
    (unitaryFromVec2 hx).1 *ᵥ pauli6 0 = x := by
  ext i
  fin_cases i <;> simp [unitaryFromVec2, pauli6, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Embedding `ℂ^2 ↪ ℂ^n` on coordinates `0, 1` when `2 ≤ n`. -/
def embed2 {n : ℕ} (_hn : 2 ≤ n) (x : Fin 2 → ℂ) : Fin n → ℂ :=
  fun i => if h : i.val < 2 then x ⟨i.val, h⟩ else 0

private lemma embed2_apply_zero {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ℂ) :
    embed2 hn x ⟨0, by omega⟩ = x 0 := by simp [embed2]

private lemma embed2_apply_one {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ℂ) :
    embed2 hn x ⟨1, by omega⟩ = x 1 := by simp [embed2]

private lemma embed2_apply_ge {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ℂ) (i : Fin n) (hi : 2 ≤ i.val) :
    embed2 hn x i = 0 := by
  have : ¬ i.val < 2 := by omega
  simp [embed2, this]

/-- Partial transpose of `1 + 2 P_{bell0}` equals `(1 - Q) + ((I_4 + F) ⊕ 0)`. -/
private lemma partialTranspose_one_add_two_bell0 {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB) :
    partialTranspose ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB)) =
      Matrix.diagonal (fun p : Bip dA dB => if 2 ≤ p.1.val ∨ 2 ≤ p.2.val then (1 : ℂ) else 0) +
      ∑ k : Fin 6, projVec (vecKron (embed2 hA (pauli6 k)) (embed2 hB (pauli6 k))) := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [← mul_inv, h]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, partialTranspose_apply,
    projVec_apply, Matrix.diagonal_apply, Matrix.sum_apply, vecKron_apply, smul_eq_mul,
    Prod.mk.injEq]
  by_cases ha : a.val < 2
  · by_cases hb : b.val < 2
    · by_cases hc : c.val < 2
      · by_cases hd : d.val < 2
        · have hnot : ¬ (2 ≤ a.val ∨ 2 ≤ b.val) := by omega
          simp only [ite_eq_right hnot, ite_self, zero_add]
          set a2 : Fin 2 := ⟨a.val, ha⟩
          set b2 : Fin 2 := ⟨b.val, hb⟩
          set c2 : Fin 2 := ⟨c.val, hc⟩
          set d2 : Fin 2 := ⟨d.val, hd⟩
          have h6 := congr_fun (congr_fun sixPauli_two_design (a2, b2)) (c2, d2)
          simp only [Matrix.sum_apply, projVec_apply, vecKron_apply, Matrix.add_apply,
            Matrix.one_apply, swap2, Matrix.of_apply, Prod.mk.injEq] at h6
          have hrhs :
              (∑ k : Fin 6,
                embed2 hA (pauli6 k) a * embed2 hB (pauli6 k) b *
                  star (embed2 hA (pauli6 k) c * embed2 hB (pauli6 k) d)) =
              (if a2 = c2 ∧ b2 = d2 then 1 else 0) + (if a2 = d2 ∧ b2 = c2 then 1 else 0) := by
            rw [← h6]
            refine Finset.sum_congr rfl fun k _ => by
              simp [embed2, ha, hb, hc, hd, a2, b2, c2, d2]
          rw [hrhs]
          have h1 : (if a = c ∧ d = b then (1 : ℂ) else 0) = if a2 = c2 ∧ b2 = d2 then 1 else 0 := by
            congr 1; simp [Fin.ext_iff, a2, b2, c2, d2, eq_comm]
          rw [h1]
          congr 1
          have ha_c : a.val = 0 ∨ a.val = 1 := by omega
          have hb_c : b.val = 0 ∨ b.val = 1 := by omega
          have hc_c : c.val = 0 ∨ c.val = 1 := by omega
          have hd_c : d.val = 0 ∨ d.val = 1 := by omega
          have hs2_a : (2 : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 := by
            rw [hs2]; norm_num
          rcases ha_c with ha | ha <;> rcases hb_c with hb | hb <;>
            rcases hc_c with hc | hc <;> rcases hd_c with hd | hd <;>
            simp [bell0, Fin.ext_iff, a2, b2, c2, d2, ha, hb, hc, hd,
              Complex.conj_ofReal, hs2_a]
        · have hd2 : 2 ≤ d.val := by omega
          have hne1 : ¬ (a = c ∧ b = d) := fun h => by have := congr_arg Fin.val h.2; omega
          have hne2 : ¬ (a = c ∧ d = b) := fun h => by have := congr_arg Fin.val h.2; omega
          have hbell : bell0 dA dB hA hB (a, d) = 0 := by
            simp [bell0, Prod.mk.injEq, Fin.ext_iff]; omega
          simp [hne1, hne2, hbell, embed2_apply_ge hB _ d hd2]
      · have hc2 : 2 ≤ c.val := by omega
        have hne1 : ¬ (a = c ∧ b = d) := fun h => by have := congr_arg Fin.val h.1; omega
        have hne2 : ¬ (a = c ∧ d = b) := fun h => by have := congr_arg Fin.val h.1; omega
        have hbell : bell0 dA dB hA hB (c, b) = 0 := by
          simp [bell0, Prod.mk.injEq, Fin.ext_iff]; omega
        simp [hne1, hne2, hbell, embed2_apply_ge hA _ c hc2]
    · have hb2 : 2 ≤ b.val := by omega
      have hbell : bell0 dA dB hA hB (c, b) = 0 := by
        simp [bell0, Prod.mk.injEq, Fin.ext_iff]; omega
      simp [hbell, embed2_apply_ge hB _ b hb2, hb2, eq_comm]
  · have ha2 : 2 ≤ a.val := by omega
    have hbell : bell0 dA dB hA hB (a, d) = 0 := by
      simp [bell0, Prod.mk.injEq, Fin.ext_iff]; omega
    simp [hbell, embed2_apply_ge hA _ a ha2, ha2, eq_comm]

/-- Complement annihilation and block reduction for a block-positive `Z` vanishing on
`partialTranspose (1 + 2 P_{bell0})`. -/
theorem supporting_ray_uniqueness_bell0 {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {W : Op dA dB} (hW : IsBlockPositive W)
    (hzero : (W * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB))).trace.re = 0) :
    ∃ μ : ℝ, 0 ≤ μ ∧ W = (μ : ℂ) • witnessBell0 dA dB hA hB := by
  let Z : Op dA dB := partialTranspose W
  have hZ_herm : Z.IsHermitian := partialTranspose_isHermitian hW.1
  have hZ_bp : IsBlockPositive Z := by
    refine ⟨hZ_herm, fun x y => ?_⟩
    have htr : star (vecKron x y) ⬝ᵥ (Z *ᵥ vecKron x y) =
        star (vecKron x (star y)) ⬝ᵥ (W *ᵥ vecKron x (star y)) := by
      rw [← trace_mul_projVec, ← trace_mul_projVec]
      change (partialTranspose W * projVec (vecKron x y)).trace = _
      rw [trace_partialTranspose_mul]
      congr 2
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [partialTranspose_apply, projVec_apply, vecKron_apply, star_mul']
      ring
    rw [htr]
    exact hW.2 x (star y)
  -- `trace (Z * partialTranspose (1 + 2 P_bell0)) = 0`
  have hZ_zero : (Z * partialTranspose ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB))).trace.re = 0 := by
    have htr : (Z * partialTranspose ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB))).trace =
        (W * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB))).trace := by
      change (partialTranspose W * _).trace = _
      rw [trace_partialTranspose_mul, partialTranspose_involutive]
    rw [htr, hzero]
  rw [partialTranspose_one_add_two_bell0 hA hB, Matrix.mul_add, Matrix.trace_add,
    Complex.add_re] at hZ_zero
  -- Both terms in the sum are nonnegative!
  have hdiag_nonneg :
      0 ≤ (Z * Matrix.diagonal (fun p : Bip dA dB =>
        if 2 ≤ p.1.val ∨ 2 ≤ p.2.val then (1 : ℂ) else 0)).trace.re := by
    have hsum :
        (Z * Matrix.diagonal (fun p : Bip dA dB =>
          if 2 ≤ p.1.val ∨ 2 ≤ p.2.val then (1 : ℂ) else 0)).trace =
        ∑ p : Bip dA dB,
          if 2 ≤ p.1.val ∨ 2 ≤ p.2.val then
            star (vecKron (Pi.single (M := fun _ => ℂ) p.1 1) (Pi.single (M := fun _ => ℂ) p.2 1)) ⬝ᵥ
              (Z *ᵥ vecKron (Pi.single (M := fun _ => ℂ) p.1 1) (Pi.single (M := fun _ => ℂ) p.2 1))
          else 0 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with h
      · symm
        rw [← trace_mul_projVec]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, projVec_apply, vecKron_apply,
          Pi.single_apply]
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single p]
          · simp
          · intro q _ hq
            have : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
              by_contra hcon; push Not at hcon; exact hq (Prod.ext hcon.1 hcon.2)
            rcases this with h' | h' <;> simp [h']
          · simp
        · intro q _ hq
          refine Finset.sum_eq_zero fun r _ => ?_
          have : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
            by_contra hcon; push Not at hcon; exact hq (Prod.ext hcon.1 hcon.2)
          rcases this with h' | h' <;> simp [h']
        · simp
      · rfl
    rw [hsum, Complex.re_sum]
    refine Finset.sum_nonneg fun p _ => ?_
    split_ifs
    · exact hZ_bp.2 _ _
    · simp
  have h6_nonneg :
      0 ≤ (Z * ∑ k : Fin 6,
        projVec (vecKron (embed2 hA (pauli6 k)) (embed2 hB (pauli6 k)))).trace.re := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [trace_mul_projVec]
    exact hZ_bp.2 _ _
  have hdiag_zero :
      (Z * Matrix.diagonal (fun p : Bip dA dB =>
        if 2 ≤ p.1.val ∨ 2 ≤ p.2.val then (1 : ℂ) else 0)).trace.re = 0 := by linarith
  have h6_zero :
      (Z * ∑ k : Fin 6,
        projVec (vecKron (embed2 hA (pauli6 k)) (embed2 hB (pauli6 k)))).trace.re = 0 := by linarith
  -- Step 1: Complement annihilation `Z *ᵥ (a ⊗ b) = 0` when `a ∈ P_A^⊥` or `b ∈ P_B^⊥`!
  -- First show `⟨e_i ⊗ f_j, Z (e_i ⊗ f_j)⟩ = 0` for all `2 ≤ i` or `2 ≤ j`.
  -- Actually, even better: for ANY `a` supported on `≥ 2` and ANY `b`, prove
  -- `⟨a ⊗ b, Z (a ⊗ b)⟩ = 0` directly using `Z`'s trace against `P_A^⊥ ⊗ I_B`!
  -- Wait: `I_D - Q = P_A^⊥ ⊗ I_B + P_A ⊗ P_B^⊥`, and both `P_A^⊥ ⊗ I_B` and `P_A ⊗ P_B^⊥` are
  -- separable, and for any unit `a ∈ P_A^⊥` and unit `b ∈ ℂ^{dB}`, we can choose an orthonormal
  -- basis of `P_A^⊥` containing `a` and of `ℂ^{dB}` containing `b`!
  -- EVEN SIMPLER: prove `∀ p, (2 ≤ p.1.val ∨ 2 ≤ p.2.val) → (Z p p).re = 0` first, THEN use
  -- `psd_mulVec_eq_zero_of_dotProduct_eq_zero` on the compression `M_b` for basis vectors `b = e_j`
  -- AND `b = e_j + e_l` AND `b = e_j + I e_l`!
  -- WAIT A SECOND! Look how clean that is!
  -- For ANY fixed `j : Fin dB` and ANY `i : Fin dA` with `2 ≤ i.val`, `Z (i, j) (i, j) = 0`!
  -- Wait: for ANY fixed `b : Fin dB → ℂ`, let `M_b : Matrix (Fin dA) (Fin dA) ℂ` be the
  -- compression `(M_b) i k = ∑ j l, star (b j) * Z (i, j) (k, l) * b l`.
  -- Notice `M_b` is `PosSemidef` by `hZ_bp`!
  -- And what is `trace (P_A^⊥ * M_b)` when `‖b‖ = 1`?
  -- By `hdiag_zero`, for EVERY unit `b`, extend `b` to an orthonormal basis `U_B` of `ℂ^{dB}`:
  -- `P_A^⊥ ⊗ I_B = ∑_{i ≥ 2, m} P_{e_i ⊗ (U_B e_m)}`!
  -- Its trace with `Z` is `≤ trace (Z * (I_D - Q)) = 0`!
  -- So EVERY term `⟨e_i ⊗ b, Z (e_i ⊗ b)⟩ = 0` for `i ≥ 2` and arbitrary `b`!!
  have hcomp_zero_A : ∀ (i : Fin dA), 2 ≤ i.val → ∀ (u : Fin dA → ℂ) (b : Fin dB → ℂ),
      star (vecKron u b) ⬝ᵥ (Z *ᵥ vecKron (Pi.single (M := fun _ => ℂ) i 1) b) = 0 := by
    intro i hi u b
    -- Define the PSD compression `M_b : Matrix (Fin dA) (Fin dA) ℂ`.
    let Mb : Matrix (Fin dA) (Fin dA) ℂ :=
      Matrix.of fun r s => ∑ j : Fin dB, ∑ l : Fin dB, star (b j) * Z (r, j) (s, l) * b l
    have hMb_quad : ∀ x y : Fin dA → ℂ,
        star x ⬝ᵥ (Mb *ᵥ y) = star (vecKron x b) ⬝ᵥ (Z *ᵥ vecKron y b) := by
      intro x y
      simp only [dotProduct, Matrix.mulVec, Mb, Matrix.of_apply, vecKron_apply, Pi.star_apply,
        Fintype.sum_prod_type, star_mul', Finset.mul_sum, Finset.sum_mul]
      calc ∑ r : Fin dA, ∑ s : Fin dA, ∑ j : Fin dB, ∑ l : Fin dB,
            star (x r) * (star (b j) * Z (r, j) (s, l) * b l * y s)
          = ∑ r : Fin dA, ∑ j : Fin dB, ∑ s : Fin dA, ∑ l : Fin dB,
            star (x r) * (star (b j) * Z (r, j) (s, l) * b l * y s) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : Fin dA, ∑ j : Fin dB, ∑ s : Fin dA, ∑ l : Fin dB,
            star (x r) * star (b j) * (Z (r, j) (s, l) * (y s * b l)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hMb_herm : Mb.IsHermitian := by
      ext r s
      simp only [Matrix.conjTranspose_apply, Mb, Matrix.of_apply, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      have hZij : star (Z (s, l) (r, j)) = Z (r, j) (s, l) := by
        have := congr_fun (congr_fun hZ_herm.eq (r, j)) (s, l)
        simpa [Matrix.conjTranspose_apply] using this
      rw [hZij]; ring
    have hMb_psd : Mb.PosSemidef :=
      psd_of_re_dotProduct_nonneg hMb_herm fun x => by rw [hMb_quad x x]; exact hZ_bp.2 x b
    -- Prove `(Mb i i).re = 0`!
    -- If `b = 0`, trivial; otherwise normalize `b` and bound `P_{e_i ⊗ b_unit} ≤ P_{e_i} ⊗ I_B ≤ I_D - Q`!
    have hMb_ii : (star (Pi.single (M := fun _ => ℂ) i 1) ⬝ᵥ
        (Mb *ᵥ Pi.single (M := fun _ => ℂ) i 1)).re = 0 := by
      by_cases hb0 : vecNormSq b = 0
      · have hb' : b = 0 := (vecNormSq_eq_zero_iff b).mp hb0
        simp [hb', Mb, dotProduct, Matrix.mulVec]
      · -- `I_B - (‖b‖²)^{-1} projVec b` is PSD, so `projVec (e_i) ⊗ (I_B - P_{b_unit})` is in SepCone!
        let M_i : Matrix (Fin dB) (Fin dB) ℂ := Matrix.of fun j l => Z (i, j) (i, l)
        have hMi_herm : M_i.IsHermitian := by
          ext j l
          have := congr_fun (congr_fun hZ_herm.eq (i, j)) (i, l)
          simpa [M_i, Matrix.conjTranspose_apply] using this
        have hMi_psd : M_i.PosSemidef :=
          psd_of_re_dotProduct_nonneg hMi_herm fun y => by
            have hq : star y ⬝ᵥ (M_i *ᵥ y) =
                star (vecKron (Pi.single (M := fun _ => ℂ) i 1) y) ⬝ᵥ
                  (Z *ᵥ vecKron (Pi.single (M := fun _ => ℂ) i 1) y) := by
              simp only [dotProduct, Matrix.mulVec, M_i, Matrix.of_apply, vecKron_apply,
                Pi.single_apply, Pi.star_apply, Fintype.sum_prod_type]
              symm
              rw [Finset.sum_eq_single i]
              · simp only [↓reduceIte, one_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_eq_single i]
                · simp
                · intro k _ hk; simp [hk]
                · simp
              · intro k _ hk; simp [hk]
              · simp
            rw [hq]; exact hZ_bp.2 _ y
        -- `M_i.trace.re = ∑ j, (Z (i, j) (i, j)).re = 0`!
        have hMi_tr : M_i.trace = 0 := by
          have hre0 : M_i.trace.re = 0 := by
            have hsum_all : (∑ p : Bip dA dB,
                if 2 ≤ p.1.val ∨ 2 ≤ p.2.val then (Z p p).re else 0) = 0 := by
              have h1 : (Z * Matrix.diagonal (fun p : Bip dA dB =>
                  if 2 ≤ p.1.val ∨ 2 ≤ p.2.val then (1 : ℂ) else 0)).trace.re =
                  ∑ p : Bip dA dB, if 2 ≤ p.1.val ∨ 2 ≤ p.2.val then (Z p p).re else 0 := by
                simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
                  mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
                  Complex.re_sum]
                refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
              rw [← h1]; exact hdiag_zero
            have hZpp_nn : ∀ p : Bip dA dB, 0 ≤ (Z p p).re := fun p => by
              have hq : star (vecKron (Pi.single (M := fun _ => ℂ) p.1 1)
                  (Pi.single (M := fun _ => ℂ) p.2 1)) ⬝ᵥ
                  (Z *ᵥ vecKron (Pi.single (M := fun _ => ℂ) p.1 1)
                    (Pi.single (M := fun _ => ℂ) p.2 1)) = Z p p := by
                rw [← trace_mul_projVec]
                simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, projVec_apply,
                  vecKron_apply, Pi.single_apply]
                rw [Finset.sum_eq_single p]
                · rw [Finset.sum_eq_single p]
                  · simp
                  · intro q _ hq
                    have : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
                      by_contra hcon; push Not at hcon; exact hq (Prod.ext hcon.1 hcon.2)
                    rcases this with h' | h' <;> simp [h']
                  · simp
                · intro q _ hq
                  refine Finset.sum_eq_zero fun r _ => ?_
                  have : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
                    by_contra hcon; push Not at hcon; exact hq (Prod.ext hcon.1 hcon.2)
                  rcases this with h' | h' <;> simp [h']
                · simp
              rw [← hq]; exact hZ_bp.2 _ _
            have hterm0 : ∀ j : Fin dB, (Z (i, j) (i, j)).re = 0 := fun j => by
              have h := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => by
                split_ifs; exact hZpp_nn p; rfl)).mp hsum_all (i, j) (Finset.mem_univ _)
              simpa [hi] using h
            simp only [Matrix.trace, Matrix.diag, M_i, Matrix.of_apply, Complex.re_sum]
            exact Finset.sum_eq_zero fun j _ => hterm0 j
          rw [← hermitian_trace_re hMi_herm, hre0, Complex.ofReal_zero]
        have hMi_zero : M_i = 0 := hMi_psd.trace_eq_zero_iff.mp hMi_tr
        have hzero_val : star (Pi.single (M := fun _ => ℂ) i 1) ⬝ᵥ
            (Mb *ᵥ Pi.single (M := fun _ => ℂ) i 1) = star b ⬝ᵥ (M_i *ᵥ b) := by
          simp only [dotProduct, Matrix.mulVec, Mb, M_i, Matrix.of_apply, Pi.single_apply,
            Pi.star_apply, Finset.mul_sum]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, star_one, one_mul]
            rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte, mul_one]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
            · intro k _ hk; simp [hk]
            · simp
          · intro k _ hk; simp [hk]
          · simp
        rw [hzero_val, hMi_zero, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
    have hmul0 := psd_mulVec_eq_zero_of_dotProduct_eq_zero hMb_psd hMb_ii
    rw [← hMb_quad u _, hmul0, dotProduct_zero]
  -- Now by polarization in `b`, `Z (r, s) (i, l) = 0` whenever `2 ≤ i.val`!
  have hZ_col_geA : ∀ (r : Fin dA) (s : Fin dB) (i : Fin dA) (l : Fin dB),
      2 ≤ i.val → Z (r, s) (i, l) = 0 := by
    intro r s i l hi
    have hform : ∀ b : Fin dB → ℂ,
        ∑ j : Fin dB, ∑ k : Fin dB, star (b j) * Z (r, j) (i, k) * b k = 0 := by
      intro b
      have h := hcomp_zero_A i hi (Pi.single (M := fun _ => ℂ) r 1) b
      simp only [dotProduct, Matrix.mulVec, vecKron_apply, Pi.single_apply, Pi.star_apply,
        Fintype.sum_prod_type, star_mul'] at h
      rw [Finset.sum_eq_single r] at h
      · simp only [↓reduceIte, star_one] at h
        have hinner : ∀ j : Fin dB,
            (∑ k1 : Fin dA, ∑ k2 : Fin dB,
              Z (r, j) (k1, k2) * ((if k1 = i then 1 else 0) * b k2)) =
            ∑ k2 : Fin dB, Z (r, j) (i, k2) * b k2 := fun j => by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k1 _ hk1; simp [hk1]
          · simp
        simp_rw [hinner] at h
        rw [← h]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      · intro k _ hk; simp [hk]
      · simp
    -- Complex polarization on `(e_s, e_l)`:
    let F : (Fin dB → ℂ) → (Fin dB → ℂ) → ℂ := fun u v =>
      ∑ j : Fin dB, ∑ k : Fin dB, star (u j) * Z (r, j) (i, k) * v k
    have hF_diag : ∀ b, F b b = 0 := hform
    have hpol : ∀ u v : Fin dB → ℂ, F u v = 0 := by
      intro u v
      have h1 := hF_diag (u + v)
      have h3 := hF_diag (u + Complex.I • v)
      have hexp : ∀ (c : ℂ),
          F (u + c • v) (u + c • v) =
            F u u + c * F u v + star c * F v u + (star c * c) * F v v := fun c => by
        dsimp only [F]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun k _ => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul']
          ring
      have he1 : F u v + F v u = 0 := by
        have h1' := hexp 1
        rw [one_smul, h1, hF_diag u, hF_diag v] at h1'
        simp only [one_mul, star_one, zero_add, add_zero, mul_zero] at h1'
        exact h1'.symm
      have he2 : Complex.I * F u v - Complex.I * F v u = 0 := by
        have h3' := hexp Complex.I
        rw [h3, hF_diag u, hF_diag v] at h3'
        simp only [Complex.star_def, Complex.conj_I, zero_add, add_zero, mul_zero] at h3'
        linear_combination -h3'
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have h2I : 2 * Complex.I * F u v = 0 := by linear_combination Complex.I * he1 + he2
      exact (mul_eq_zero.mp h2I).resolve_left (mul_ne_zero (by norm_num) hI)
    have hres := hpol (Pi.single (M := fun _ => ℂ) s 1) (Pi.single (M := fun _ => ℂ) l 1)
    simp only [F, Pi.single_apply] at hres
    rw [Finset.sum_eq_single s] at hres
    · rw [Finset.sum_eq_single l] at hres
      · simpa using hres
      · intro k _ hk; simp [hk]
      · simp
    · intro j _ hj; simp [hj]
    · simp
  -- Symmetrically, `Z (r, s) (k, j) = 0` whenever `2 ≤ j.val`!
  have hZ_col_geB : ∀ (r : Fin dA) (s : Fin dB) (k : Fin dA) (j : Fin dB),
      2 ≤ j.val → Z (r, s) (k, j) = 0 := by
    intro r s k j hj
    have hcomp_zero_B : ∀ (a : Fin dA → ℂ) (v : Fin dB → ℂ),
        star (vecKron a v) ⬝ᵥ (Z *ᵥ vecKron a (Pi.single (M := fun _ => ℂ) j 1)) = 0 := by
      intro a v
      let Ma : Matrix (Fin dB) (Fin dB) ℂ :=
        Matrix.of fun r1 s1 => ∑ p : Fin dA, ∑ q : Fin dA, star (a p) * Z (p, r1) (q, s1) * a q
      have hMa_quad : ∀ x y : Fin dB → ℂ,
          star x ⬝ᵥ (Ma *ᵥ y) = star (vecKron a x) ⬝ᵥ (Z *ᵥ vecKron a y) := by
        intro x y
        simp only [dotProduct, Matrix.mulVec, Ma, Matrix.of_apply, vecKron_apply, Pi.star_apply,
          Fintype.sum_prod_type, star_mul', Finset.mul_sum, Finset.sum_mul]
        calc ∑ r1 : Fin dB, ∑ s1 : Fin dB, ∑ p : Fin dA, ∑ q : Fin dA,
              star (x r1) * (star (a p) * Z (p, r1) (q, s1) * a q * y s1)
            = ∑ r1 : Fin dB, ∑ p : Fin dA, ∑ s1 : Fin dB, ∑ q : Fin dA,
              star (x r1) * (star (a p) * Z (p, r1) (q, s1) * a q * y s1) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p : Fin dA, ∑ r1 : Fin dB, ∑ s1 : Fin dB, ∑ q : Fin dA,
              star (x r1) * (star (a p) * Z (p, r1) (q, s1) * a q * y s1) := Finset.sum_comm
          _ = ∑ p : Fin dA, ∑ r1 : Fin dB, ∑ q : Fin dA, ∑ s1 : Fin dB,
              star (a p) * star (x r1) * (Z (p, r1) (q, s1) * (a q * y s1)) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hMa_herm : Ma.IsHermitian := by
        ext r1 s1
        simp only [Matrix.conjTranspose_apply, Ma, Matrix.of_apply, star_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hZpq : star (Z (q, s1) (p, r1)) = Z (p, r1) (q, s1) := by
          have := congr_fun (congr_fun hZ_herm.eq (p, r1)) (q, s1)
          simpa [Matrix.conjTranspose_apply] using this
        rw [hZpq]; ring
      have hMa_psd : Ma.PosSemidef :=
        psd_of_re_dotProduct_nonneg hMa_herm fun y => by rw [hMa_quad y y]; exact hZ_bp.2 a y
      have hMa_jj : (star (Pi.single (M := fun _ => ℂ) j 1) ⬝ᵥ
          (Ma *ᵥ Pi.single (M := fun _ => ℂ) j 1)).re = 0 := by
        let M_j : Matrix (Fin dA) (Fin dA) ℂ := Matrix.of fun p q => Z (p, j) (q, j)
        have hMj_herm : M_j.IsHermitian := by
          ext p q
          have := congr_fun (congr_fun hZ_herm.eq (p, j)) (q, j)
          simpa [M_j, Matrix.conjTranspose_apply] using this
        have hMj_psd : M_j.PosSemidef :=
          psd_of_re_dotProduct_nonneg hMj_herm fun x => by
            have hq : star x ⬝ᵥ (M_j *ᵥ x) =
                star (vecKron x (Pi.single (M := fun _ => ℂ) j 1)) ⬝ᵥ
                  (Z *ᵥ vecKron x (Pi.single (M := fun _ => ℂ) j 1)) := by
              simp only [dotProduct, Matrix.mulVec, M_j, Matrix.of_apply, vecKron_apply,
                Pi.single_apply, Pi.star_apply, Fintype.sum_prod_type]
              symm
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_eq_single j]
              · simp only [↓reduceIte, mul_one, Finset.mul_sum]
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [Finset.sum_eq_single j]
                · simp
                · intro l _ hl; simp [hl]
                · simp
              · intro l _ hl; simp [hl]
              · simp
            rw [hq]; exact hZ_bp.2 x _
        have hMj_tr : M_j.trace = 0 := by
          have hre0 : M_j.trace.re = 0 := by
            have hsum_all : (∑ p : Bip dA dB,
                if 2 ≤ p.1.val ∨ 2 ≤ p.2.val then (Z p p).re else 0) = 0 := by
              have h1 : (Z * Matrix.diagonal (fun p : Bip dA dB =>
                  if 2 ≤ p.1.val ∨ 2 ≤ p.2.val then (1 : ℂ) else 0)).trace.re =
                  ∑ p : Bip dA dB, if 2 ≤ p.1.val ∨ 2 ≤ p.2.val then (Z p p).re else 0 := by
                simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
                  mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
                  Complex.re_sum]
                refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
              rw [← h1]; exact hdiag_zero
            have hZpp_nn : ∀ p : Bip dA dB, 0 ≤ (Z p p).re := fun p => by
              have hq : star (vecKron (Pi.single (M := fun _ => ℂ) p.1 1)
                  (Pi.single (M := fun _ => ℂ) p.2 1)) ⬝ᵥ
                  (Z *ᵥ vecKron (Pi.single (M := fun _ => ℂ) p.1 1)
                    (Pi.single (M := fun _ => ℂ) p.2 1)) = Z p p := by
                rw [← trace_mul_projVec]
                simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, projVec_apply,
                  vecKron_apply, Pi.single_apply]
                rw [Finset.sum_eq_single p]
                · rw [Finset.sum_eq_single p]
                  · simp
                  · intro q _ hq
                    have : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
                      by_contra hcon; push Not at hcon; exact hq (Prod.ext hcon.1 hcon.2)
                    rcases this with h' | h' <;> simp [h']
                  · simp
                · intro q _ hq
                  refine Finset.sum_eq_zero fun r _ => ?_
                  have : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
                    by_contra hcon; push Not at hcon; exact hq (Prod.ext hcon.1 hcon.2)
                  rcases this with h' | h' <;> simp [h']
                · simp
              rw [← hq]; exact hZ_bp.2 _ _
            have hterm0 : ∀ i : Fin dA, (Z (i, j) (i, j)).re = 0 := fun i => by
              have h := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => by
                split_ifs; exact hZpp_nn p; rfl)).mp hsum_all (i, j) (Finset.mem_univ _)
              simpa [hj] using h
            simp only [Matrix.trace, Matrix.diag, M_j, Matrix.of_apply, Complex.re_sum]
            exact Finset.sum_eq_zero fun i _ => hterm0 i
          rw [← hermitian_trace_re hMj_herm, hre0, Complex.ofReal_zero]
        have hMj_zero : M_j = 0 := hMj_psd.trace_eq_zero_iff.mp hMj_tr
        have hzero_val : star (Pi.single (M := fun _ => ℂ) j 1) ⬝ᵥ
            (Ma *ᵥ Pi.single (M := fun _ => ℂ) j 1) = star a ⬝ᵥ (M_j *ᵥ a) := by
          simp only [dotProduct, Matrix.mulVec, Ma, M_j, Matrix.of_apply, Pi.single_apply,
            Pi.star_apply, Finset.mul_sum]
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte, star_one, one_mul]
            rw [Finset.sum_eq_single j]
            · simp only [↓reduceIte, mul_one]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
            · intro l _ hl; simp [hl]
            · simp
          · intro l _ hl; simp [hl]
          · simp
        rw [hzero_val, hMj_zero, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
      have hmul0 := psd_mulVec_eq_zero_of_dotProduct_eq_zero hMa_psd hMa_jj
      rw [← hMa_quad v _, hmul0, dotProduct_zero]
    have hform : ∀ a : Fin dA → ℂ,
        ∑ p : Fin dA, ∑ q : Fin dA, star (a p) * Z (p, s) (q, j) * a q = 0 := by
      intro a
      have h := hcomp_zero_B a (Pi.single (M := fun _ => ℂ) s 1)
      simp only [dotProduct, Matrix.mulVec, vecKron_apply, Pi.single_apply, Pi.star_apply,
        Fintype.sum_prod_type, star_mul'] at h
      have h1 : ∀ p : Fin dA,
          (∑ b1 : Fin dB, (if b1 = s then (1 : ℂ) else 0) * star (a p) *
            ∑ q : Fin dA, ∑ b2 : Fin dB, Z (p, b1) (q, b2) * (a q * if b2 = j then 1 else 0)) =
          ∑ q : Fin dA, star (a p) * Z (p, s) (q, j) * a q := fun p => by
        rw [Finset.sum_eq_single s]
        · simp only [↓reduceIte, one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single j]
          · simp; ring
          · intro b2 _ hb2; simp [hb2]
          · simp
        · intro b1 _ hb1; simp [hb1]
        · simp
      convert h using 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← h1 p]
      refine Finset.sum_congr rfl fun b1 _ => by
        by_cases hb1 : b1 = s <;> simp [hb1]
    let F : (Fin dA → ℂ) → (Fin dA → ℂ) → ℂ := fun u v =>
      ∑ p : Fin dA, ∑ q : Fin dA, star (u p) * Z (p, s) (q, j) * v q
    have hF_diag : ∀ a, F a a = 0 := hform
    have hpol : ∀ u v : Fin dA → ℂ, F u v = 0 := by
      intro u v
      have h1 := hF_diag (u + v)
      have h3 := hF_diag (u + Complex.I • v)
      have hexp : ∀ (c : ℂ),
          F (u + c • v) (u + c • v) =
            F u u + c * F u v + star c * F v u + (star c * c) * F v v := fun c => by
        dsimp only [F]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun q _ => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul']
          ring
      have he1 : F u v + F v u = 0 := by
        have h1' := hexp 1
        rw [one_smul, h1, hF_diag u, hF_diag v] at h1'
        simp only [one_mul, star_one, zero_add, add_zero, mul_zero] at h1'
        exact h1'.symm
      have he2 : Complex.I * F u v - Complex.I * F v u = 0 := by
        have h3' := hexp Complex.I
        rw [h3, hF_diag u, hF_diag v] at h3'
        simp only [Complex.star_def, Complex.conj_I, zero_add, add_zero, mul_zero] at h3'
        linear_combination -h3'
      have h2I : 2 * Complex.I * F u v = 0 := by linear_combination Complex.I * he1 + he2
      exact (mul_eq_zero.mp h2I).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have hres := hpol (Pi.single (M := fun _ => ℂ) r 1) (Pi.single (M := fun _ => ℂ) k 1)
    simp only [F, Pi.single_apply] at hres
    rw [Finset.sum_eq_single r] at hres
    · rw [Finset.sum_eq_single k] at hres
      · simpa using hres
      · intro q _ hq; simp [hq]
      · simp
    · intro p _ hp; simp [hp]
    · simp
  -- By Hermiticity of `Z`, `Z p q = 0` whenever ANY coordinate of `p` or `q` is `≥ 2`!
  have hZ_outside : ∀ p q : Bip dA dB,
      (2 ≤ p.1.val ∨ 2 ≤ p.2.val ∨ 2 ≤ q.1.val ∨ 2 ≤ q.2.val) → Z p q = 0 := by
    intro ⟨a, b⟩ ⟨c, d⟩ h
    rcases h with ha | hb | hc | hd
    · have h1 := hZ_col_geA c d a b ha
      have h2 := congr_fun (congr_fun hZ_herm.eq (a, b)) (c, d)
      simp only [Matrix.conjTranspose_apply] at h2
      rw [← h2, h1, star_zero]
    · have h1 := hZ_col_geB c d a b hb
      have h2 := congr_fun (congr_fun hZ_herm.eq (a, b)) (c, d)
      simp only [Matrix.conjTranspose_apply] at h2
      rw [← h2, h1, star_zero]
    · exact hZ_col_geA a b c d hc
    · exact hZ_col_geB a b c d hd
  -- Step 2: Restrict `Z` to the `2 × 2` block `Z2 : Op 2 2`!
  let Z2 : Op 2 2 := Matrix.of fun p q =>
    Z (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩) (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩)
  have hZ2_herm : Z2.IsHermitian := by
    ext p q
    have := congr_fun (congr_fun hZ_herm.eq
      (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)) (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩)
    simpa [Z2, Matrix.conjTranspose_apply] using this
  have hZ2_bp : IsBlockPositive Z2 := by
    refine ⟨hZ2_herm, fun x y => ?_⟩
    have hq : star (vecKron x y) ⬝ᵥ (Z2 *ᵥ vecKron x y) =
        star (vecKron (embed2 hA x) (embed2 hB y)) ⬝ᵥ
          (Z *ᵥ vecKron (embed2 hA x) (embed2 hB y)) := by
      simp only [dotProduct, Matrix.mulVec, Z2, Matrix.of_apply, vecKron_apply, Pi.star_apply,
        Fintype.sum_prod_type]
      symm
      have hsumA : ∀ (f : Fin dA → ℂ), (∀ i : Fin dA, 2 ≤ i.val → f i = 0) →
          ∑ i : Fin dA, f i = ∑ i : Fin 2, f ⟨i.val, by omega⟩ := fun f hf => by
        let emb : Fin 2 ↪ Fin dA := (Fin.castLEOrderEmb hA).toEmbedding
        change ∑ i : Fin dA, f i = ∑ i : Fin 2, f (emb i)
        rw [← Finset.sum_image (f := f) (fun a _ b _ hab => emb.injective hab)]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i ?_
        by_contra hlt
        exact hi (Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hsumB : ∀ (f : Fin dB → ℂ), (∀ j : Fin dB, 2 ≤ j.val → f j = 0) →
          ∑ j : Fin dB, f j = ∑ j : Fin 2, f ⟨j.val, by omega⟩ := fun f hf => by
        let emb : Fin 2 ↪ Fin dB := (Fin.castLEOrderEmb hB).toEmbedding
        change ∑ j : Fin dB, f j = ∑ j : Fin 2, f (emb j)
        rw [← Finset.sum_image (f := f) (fun a _ b _ hab => emb.injective hab)]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hf j ?_
        by_contra hlt
        exact hj (Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [hsumA _ fun i hi => by simp [embed2_apply_ge hA x i hi]]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsumB _ fun j hj => by simp [embed2_apply_ge hB y j hj]]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      · simp [embed2, i.isLt, j.isLt]
      · rw [hsumA _ fun k hk => by simp [embed2_apply_ge hA x k hk]]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hsumB _ fun l hl => by simp [embed2_apply_ge hB y l hl]]
        refine Finset.sum_congr rfl fun l _ => by simp [embed2, k.isLt, l.isLt]
    rw [hq]; exact hZ_bp.2 _ _
  -- `trace (Z2 * (1 + swap2)) = 0`!
  have hZ2_swap_zero : (Z2 * ((1 : Op 2 2) + swap2)).trace.re = 0 := by
    rw [← sixPauli_two_design, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    have h6' : (∑ k : Fin 6, (Z * projVec (vecKron (embed2 hA (pauli6 k)) (embed2 hB (pauli6 k)))).trace.re) = 0 := by
      simpa [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] using h6_zero
    rw [← h6']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [trace_mul_projVec, trace_mul_projVec]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Z2, Matrix.of_apply, vecKron_apply, Pi.star_apply,
      Fintype.sum_prod_type]
    symm
    have hsumA : ∀ (f : Fin dA → ℂ), (∀ i : Fin dA, 2 ≤ i.val → f i = 0) →
        ∑ i : Fin dA, f i = ∑ i : Fin 2, f ⟨i.val, by omega⟩ := fun f hf => by
      let emb : Fin 2 ↪ Fin dA := (Fin.castLEOrderEmb hA).toEmbedding
      change ∑ i : Fin dA, f i = ∑ i : Fin 2, f (emb i)
      rw [← Finset.sum_image (f := f) (fun a _ b _ hab => emb.injective hab)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i ?_
      by_contra hlt
      exact hi (Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hsumB : ∀ (f : Fin dB → ℂ), (∀ j : Fin dB, 2 ≤ j.val → f j = 0) →
        ∑ j : Fin dB, f j = ∑ j : Fin 2, f ⟨j.val, by omega⟩ := fun f hf => by
      let emb : Fin 2 ↪ Fin dB := (Fin.castLEOrderEmb hB).toEmbedding
      change ∑ j : Fin dB, f j = ∑ j : Fin 2, f (emb j)
      rw [← Finset.sum_image (f := f) (fun a _ b _ hab => emb.injective hab)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hf j ?_
      by_contra hlt
      exact hj (Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hsumA _ fun i hi => by simp [embed2_apply_ge hA _ i hi]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsumB _ fun j hj => by simp [embed2_apply_ge hB _ j hj]]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · simp [embed2, i.isLt, j.isLt]
    · rw [hsumA _ fun r hr => by simp [embed2_apply_ge hA _ r hr]]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hsumB _ fun l hl => by simp [embed2_apply_ge hB _ l hl]]
      refine Finset.sum_congr rfl fun l _ => by simp [embed2, r.isLt, l.isLt]
  -- Step 3: Using the 6-Pauli 2-design conjugated by `U ⊗ U`, `⟨x ⊗ x, Z2 (x ⊗ x)⟩ = 0` for ALL `x : Fin 2 → ℂ`!
  have hZ2_xx : ∀ x : Fin 2 → ℂ, star (vecKron x x) ⬝ᵥ (Z2 *ᵥ vecKron x x) = 0 := by
    intro x
    by_cases hx0 : vecNormSq x = 0
    · have hx' : x = 0 := (vecNormSq_eq_zero_iff x).mp hx0
      simp [hx', vecKron, dotProduct, Matrix.mulVec]
    · have hxpos : 0 < vecNormSq x := (vecNormSq_nonneg x).lt_of_ne' hx0
      let r := Real.sqrt (vecNormSq x)
      have hrpos : 0 < r := Real.sqrt_pos.mpr hxpos
      let x0 : Fin 2 → ℂ := ((r⁻¹ : ℝ) : ℂ) • x
      have hx0_unit : IsUnitVec x0 := by
        change ∑ i : Fin 2, ‖(((r⁻¹ : ℝ) : ℂ) • x) i‖ ^ 2 = 1
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hrpos)), mul_pow, ← Finset.mul_sum,
          inv_pow]
        change (r ^ 2)⁻¹ * vecNormSq x = 1
        rw [Real.sq_sqrt (le_of_lt hxpos), inv_mul_cancel₀ (ne_of_gt hxpos)]
      let U := unitaryFromVec2 hx0_unit
      have hsum_rot :
          (1 : Op 2 2) + swap2 =
            ∑ k : Fin 6, projVec (vecKron (U.1 *ᵥ pauli6 k) (U.1 *ᵥ pauli6 k)) := by
        rw [← id_add_swap2_unitary_invariant U, ← sixPauli_two_design,
          Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_projVec_mul_conjTranspose, matKron_mulVec_vecKron]
      have hsum_zero :
          (∑ k : Fin 6, (star (vecKron (U.1 *ᵥ pauli6 k) (U.1 *ᵥ pauli6 k)) ⬝ᵥ
            (Z2 *ᵥ vecKron (U.1 *ᵥ pauli6 k) (U.1 *ᵥ pauli6 k))).re) = 0 := by
        have h := hZ2_swap_zero
        rw [hsum_rot, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] at h
        simpa [trace_mul_projVec] using h
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hZ2_bp.2 _ _)).mp
        hsum_zero 0 (Finset.mem_univ 0)
      rw [unitaryFromVec2_mul_e0 hx0_unit] at hk0
      have hre0 : (star (vecKron x0 x0) ⬝ᵥ (Z2 *ᵥ vecKron x0 x0)).re = 0 := hk0
      have h0 : star (vecKron x0 x0) ⬝ᵥ (Z2 *ᵥ vecKron x0 x0) = 0 := by
        rw [← hermitian_re_dotProduct_eq hZ2_herm, hre0, Complex.ofReal_zero]
      have hscale : vecKron x x = ((r * r : ℝ) : ℂ) • vecKron x0 x0 := by
        ext p
        simp only [vecKron_apply, x0, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
          Complex.ofReal_inv]
        have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrpos)
        field_simp [hrne]
      rw [hscale, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, h0]
      simp
  -- Step 4: 9-point evaluation kills ALL symmetric matrix elements of `Z2`!
  let s0 : Bip 2 2 → ℂ := vecKron ![1, 0] ![1, 0]
  let s1 : Bip 2 2 → ℂ := fun p => vecKron ![1, 0] ![0, 1] p + vecKron ![0, 1] ![1, 0] p
  let s2 : Bip 2 2 → ℂ := vecKron ![0, 1] ![0, 1]
  let a_ij : (Bip 2 2 → ℂ) → (Bip 2 2 → ℂ) → ℂ := fun u v => star u ⬝ᵥ (Z2 *ᵥ v)
  have hpoly : ∀ z : ℂ,
      a_ij s0 s0 + z * a_ij s0 s1 + star z * a_ij s1 s0 +
      z ^ 2 * a_ij s0 s2 + (star z * z) * a_ij s1 s1 + (star z) ^ 2 * a_ij s2 s0 +
      (star z * z ^ 2) * a_ij s1 s2 + ((star z) ^ 2 * z) * a_ij s2 s1 +
      ((star z) ^ 2 * z ^ 2) * a_ij s2 s2 = 0 := by
    intro z
    have hvec : vecKron ![1, z] ![1, z] = s0 + z • s1 + z ^ 2 • s2 := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [s0, s1, s2, vecKron_apply, sq]
    have h0 := hZ2_xx ![1, z]
    rw [hvec] at h0
    simp only [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, star_pow] at h0
    dsimp only [a_ij]
    linear_combination h0
  have ha00 : a_ij s0 s0 = 0 := hZ2_xx ![1, 0]
  have ha22 : a_ij s2 s2 = 0 := hZ2_xx ![0, 1]
  have hf1 := hpoly 1
  have hfm1 := hpoly (-1)
  have hfI := hpoly Complex.I
  have hfmI := hpoly (-Complex.I)
  have hf1I := hpoly (1 + Complex.I)
  have hfm1I := hpoly (-(1 + Complex.I))
  have hf2 := hpoly 2
  have hf2I := hpoly (2 * Complex.I)
  simp only [ha00, ha22, zero_add, add_zero, mul_zero, star_one, star_neg, star_add, star_mul',
    Complex.star_def, Complex.conj_I, map_ofNat] at hf1 hfm1 hfI hfmI hf1I hfm1I hf2 hf2I
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf at hf1 hfm1 hfI hfmI hf1I hfm1I hf2 hf2I
  simp only [hI2, hI3] at hfI hfmI hf1I hfm1I hf2I
  have ha11 : a_ij s1 s1 = 0 := by
    have h4 : 4 * a_ij s1 s1 = 0 := by
      linear_combination hf1 + hfm1 + hfI + hfmI
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  have ha02_plus : a_ij s0 s2 + a_ij s2 s0 = 0 := by
    have h2 : 2 * (a_ij s0 s2 + a_ij s2 s0) = 0 := by
      linear_combination hf1 + hfm1 - 2 * ha11
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have ha02_minus : a_ij s0 s2 - a_ij s2 s0 = 0 := by
    have h4I : 4 * Complex.I * (a_ij s0 s2 - a_ij s2 s0) = 0 := by
      linear_combination hf1I + hfm1I - 4 * ha11
    exact (mul_eq_zero.mp h4I).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have ha02 : a_ij s0 s2 = 0 := by
    have : 2 * a_ij s0 s2 = 0 := by linear_combination ha02_plus + ha02_minus
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have ha20 : a_ij s2 s0 = 0 := by linear_combination ha02_plus - ha02
  have hsum_real1 : (a_ij s0 s1 + a_ij s1 s0) + (a_ij s1 s2 + a_ij s2 s1) = 0 := by
    linear_combination hf1 - ha11 - ha02 - ha20
  have hsum_real2 : 2 * (a_ij s0 s1 + a_ij s1 s0) + 8 * (a_ij s1 s2 + a_ij s2 s1) = 0 := by
    linear_combination hf2 - 4 * ha11 - 4 * ha02 - 4 * ha20
  have ha01_plus : a_ij s0 s1 + a_ij s1 s0 = 0 := by
    have : 6 * (a_ij s0 s1 + a_ij s1 s0) = 0 := by linear_combination 8 * hsum_real1 - hsum_real2
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have ha12_plus : a_ij s1 s2 + a_ij s2 s1 = 0 := by
    linear_combination hsum_real1 - ha01_plus
  have hsum_imag1 : Complex.I * (a_ij s0 s1 - a_ij s1 s0) + Complex.I * (a_ij s1 s2 - a_ij s2 s1) = 0 := by
    linear_combination hfI - ha11 + ha02 + ha20
  have hsum_imag2 : 2 * Complex.I * (a_ij s0 s1 - a_ij s1 s0) + 8 * Complex.I * (a_ij s1 s2 - a_ij s2 s1) = 0 := by
    linear_combination hf2I - 4 * ha11 + 4 * ha02 + 4 * ha20
  have ha01_minus : a_ij s0 s1 - a_ij s1 s0 = 0 := by
    have : 6 * Complex.I * (a_ij s0 s1 - a_ij s1 s0) = 0 := by
      linear_combination 8 * hsum_imag1 - hsum_imag2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have ha12_minus : a_ij s1 s2 - a_ij s2 s1 = 0 := by
    have : Complex.I * (a_ij s1 s2 - a_ij s2 s1) = 0 := by
      linear_combination hsum_imag1 - Complex.I * ha01_minus
    exact (mul_eq_zero.mp this).resolve_left Complex.I_ne_zero
  have ha01 : a_ij s0 s1 = 0 := by
    have : 2 * a_ij s0 s1 = 0 := by linear_combination ha01_plus + ha01_minus
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have ha10 : a_ij s1 s0 = 0 := by linear_combination ha01_plus - ha01
  have ha12 : a_ij s1 s2 = 0 := by
    have : 2 * a_ij s1 s2 = 0 := by linear_combination ha12_plus + ha12_minus
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have ha21 : a_ij s2 s1 = 0 := by linear_combination ha12_plus - ha12
  -- Step 5: Kill symmetric-antisymmetric coupling using block positivity on `H_A ⊗ x`!
  -- For any `x`, the compression `M_x` on `Fin 2` is PSD and vanishes at `x`, so
  -- `⟨u ⊗ x, Z2 (x ⊗ x)⟩ = 0` for all `u`!
  have hZ2_ux : ∀ u x : Fin 2 → ℂ, star (vecKron u x) ⬝ᵥ (Z2 *ᵥ vecKron x x) = 0 := by
    intro u x
    let Mx : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun r s => ∑ j : Fin 2, ∑ l : Fin 2, star (x j) * Z2 (r, j) (s, l) * x l
    have hMx_quad : ∀ v w : Fin 2 → ℂ,
        star v ⬝ᵥ (Mx *ᵥ w) = star (vecKron v x) ⬝ᵥ (Z2 *ᵥ vecKron w x) := by
      intro v w
      simp only [dotProduct, Matrix.mulVec, Mx, Matrix.of_apply, vecKron_apply, Pi.star_apply,
        Fintype.sum_prod_type, star_mul', Finset.mul_sum, Finset.sum_mul]
      calc ∑ r : Fin 2, ∑ s : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2,
            star (v r) * (star (x j) * Z2 (r, j) (s, l) * x l * w s)
          = ∑ r : Fin 2, ∑ j : Fin 2, ∑ s : Fin 2, ∑ l : Fin 2,
            star (v r) * (star (x j) * Z2 (r, j) (s, l) * x l * w s) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : Fin 2, ∑ j : Fin 2, ∑ s : Fin 2, ∑ l : Fin 2,
            star (v r) * star (x j) * (Z2 (r, j) (s, l) * (w s * x l)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hMx_herm : Mx.IsHermitian := by
      ext r s
      simp only [Matrix.conjTranspose_apply, Mx, Matrix.of_apply, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      have h : star (Z2 (s, l) (r, j)) = Z2 (r, j) (s, l) := by
        have h' := congr_fun (congr_fun hZ2_herm.eq (r, j)) (s, l)
        simpa [Matrix.conjTranspose_apply] using h'
      rw [h]; ring
    have hMx_psd : Mx.PosSemidef :=
      psd_of_re_dotProduct_nonneg hMx_herm fun v => by rw [hMx_quad v v]; exact hZ2_bp.2 v x
    have hMx_0 : (star x ⬝ᵥ (Mx *ᵥ x)).re = 0 := by
      rw [hMx_quad x x, hZ2_xx x, Complex.zero_re]
    rw [← hMx_quad u x, psd_mulVec_eq_zero_of_dotProduct_eq_zero hMx_psd hMx_0, dotProduct_zero]
  -- Evaluate `hZ2_ux` at three concrete pairs to kill all `ψ^-` couplings directly!
  -- `u = (0, 1), x = (1, 0)` kills `⟨10, Z2 00⟩`;
  -- `u = (1, 0), x = (0, 1)` kills `⟨01, Z2 11⟩`;
  -- `u = (1, -1), x = (1, 1)` kills `⟨01 - 10, Z2 (00 + 01 + 10 + 11)⟩`!
  have hZ2_explicit : ∀ i j : Fin 2, ∀ k l : Fin 2,
      Z2 (i, j) (k, l) =
        (Z2 (0, 1) (0, 1)) * (2 : ℂ) * projVec (psiMinus 2 2 le_rfl le_rfl) (i, j) (k, l) := by
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [← mul_inv, h]
    -- Unpack `ha00..ha22` directly into the 16 entries of `Z2`!
    simp only [a_ij, dotProduct, Matrix.mulVec, s0, s1, s2, vecKron_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_zero, star_one, mul_zero, zero_mul, mul_one, one_mul,
      add_zero, zero_add] at ha00 ha01 ha02 ha10 ha11 ha12 ha20 ha21 ha22
    have hux1 := hZ2_ux ![0, 1] ![1, 0]
    have hux2 := hZ2_ux ![1, 0] ![0, 1]
    have hux3 := hZ2_ux ![1, -1] ![1, 1]
    simp only [dotProduct, Matrix.mulVec, vecKron_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_zero, star_one, star_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at hux1 hux2 hux3
    -- Use Hermiticity `Z2 p q = star (Z2 q p)` for the remaining symmetric entries!
    have hsym : ∀ p q : Bip 2 2, Z2 p q = star (Z2 q p) := fun p q => by
      have h := congr_fun (congr_fun hZ2_herm.eq p) q
      simpa [Matrix.conjTranspose_apply] using h.symm
    have h00_00 : Z2 (0, 0) (0, 0) = 0 := ha00
    have h11_11 : Z2 (1, 1) (1, 1) = 0 := ha22
    have h00_11 : Z2 (0, 0) (1, 1) = 0 := ha02
    have h11_00 : Z2 (1, 1) (0, 0) = 0 := ha20
    have h10_00 : Z2 (1, 0) (0, 0) = 0 := hux1
    have h00_10 : Z2 (0, 0) (1, 0) = 0 := by rw [hsym, h10_00, star_zero]
    have h00_01 : Z2 (0, 0) (0, 1) = 0 := by linear_combination ha01 - h00_10
    have h01_00 : Z2 (0, 1) (0, 0) = 0 := by rw [hsym, h00_01, star_zero]
    have h01_11 : Z2 (0, 1) (1, 1) = 0 := hux2
    have h11_01 : Z2 (1, 1) (0, 1) = 0 := by rw [hsym, h01_11, star_zero]
    have h11_10 : Z2 (1, 1) (1, 0) = 0 := by linear_combination ha21 - h11_01
    have h10_11 : Z2 (1, 0) (1, 1) = 0 := by rw [hsym, h11_10, star_zero]
    -- Now only the `2 × 2` `(0,1), (1,0)` block survives!
    -- From `hux3`: `Z2 (0,1)(0,1) + Z2 (0,1)(1,0) - Z2 (1,0)(0,1) - Z2 (1,0)(1,0) = 0`
    -- From `ha11`: `Z2 (0,1)(0,1) + Z2 (0,1)(1,0) + Z2 (1,0)(0,1) + Z2 (1,0)(1,0) = 0`!
    -- Adding gives `Z2 (0,1)(0,1) + Z2 (0,1)(1,0) = 0`, subtracting gives `Z2 (1,0)(0,1) + Z2 (1,0)(1,0) = 0`!
    have hblock1 : Z2 (0, 1) (0, 1) + Z2 (0, 1) (1, 0) = 0 := by
      have h2 : 2 * (Z2 (0, 1) (0, 1) + Z2 (0, 1) (1, 0)) = 0 := by
        linear_combination hux3 + ha11 - h00_00 - h00_01 - h00_10 - h00_11 -
          h01_00 - h01_11 + h10_00 + h10_11 + h11_00 + h11_01 + h11_10 + h11_11
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have h01_10 : Z2 (0, 1) (1, 0) = -Z2 (0, 1) (0, 1) := by linear_combination hblock1
    have h10_01 : Z2 (1, 0) (0, 1) = -Z2 (0, 1) (0, 1) := by
      rw [hsym, h01_10, star_neg]
      have hre : star (Z2 (0, 1) (0, 1)) = Z2 (0, 1) (0, 1) := (hsym (0, 1) (0, 1)).symm
      rw [hre]
    have h10_10 : Z2 (1, 0) (1, 0) = Z2 (0, 1) (0, 1) := by
      linear_combination ha11 - h01_10 - h10_01
    have hs2_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [sq, hs2]
    intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [projVec_apply, psiMinus, Complex.conj_ofReal, h00_00, h00_01, h00_10, h00_11,
        h01_00, h01_10, h01_11, h10_00, h10_01, h10_10, h10_11, h11_00, h11_01, h11_10, h11_11] <;>
      ring_nf <;> rw [hs2_sq] <;> ring
  -- Step 6: Lift back to `Z` and partial-transpose back to `W`!
  set μ : ℝ := (Z2 (0, 1) (0, 1)).re
  have hμ_nn : 0 ≤ μ := by
    have h := hZ2_bp.2 ![1, 0] ![0, 1]
    simp only [dotProduct, Matrix.mulVec, vecKron_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_zero, star_one, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h
    exact h
  have hμ_eq : (μ : ℂ) = Z2 (0, 1) (0, 1) := by
    have hstar : star (Z2 (0, 1) (0, 1)) = Z2 (0, 1) (0, 1) := by
      have h := congr_fun (congr_fun hZ2_herm.eq (0, 1)) (0, 1)
      simpa [Matrix.conjTranspose_apply] using h
    exact Complex.conj_eq_iff_re.mp hstar
  refine ⟨μ, hμ_nn, ?_⟩
  have hZ_eq : Z = (μ : ℂ) • ((2 : ℂ) • projVec (psiMinus dA dB hA hB)) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.smul_apply, smul_eq_mul, projVec_apply]
    by_cases h2 : a.val < 2 ∧ b.val < 2 ∧ c.val < 2 ∧ d.val < 2
    · rcases h2 with ⟨ha, hb, hc, hd⟩
      have hZ2_entry : Z (a, b) (c, d) = Z2 (⟨a.val, ha⟩, ⟨b.val, hb⟩) (⟨c.val, hc⟩, ⟨d.val, hd⟩) := rfl
      rw [hZ2_entry, hZ2_explicit, ← hμ_eq]
      have hpsi : projVec (psiMinus 2 2 le_rfl le_rfl)
            (⟨a.val, ha⟩, ⟨b.val, hb⟩) (⟨c.val, hc⟩, ⟨d.val, hd⟩) =
          psiMinus dA dB hA hB (a, b) * star (psiMinus dA dB hA hB (c, d)) := by
        simp only [projVec_apply, psiMinus, Prod.mk.injEq, Fin.ext_iff]
      rw [hpsi]
      ring
    · have hout : 2 ≤ a.val ∨ 2 ≤ b.val ∨ 2 ≤ c.val ∨ 2 ≤ d.val := by omega
      rw [hZ_outside (a, b) (c, d) hout]
      rcases hout with ha | hb | hc | hd
      · have hne0 : a.val ≠ 0 := by omega
        have hne1 : a.val ≠ 1 := by omega
        have : psiMinus dA dB hA hB (a, b) = 0 := by
          simp [psiMinus, Prod.mk.injEq, Fin.ext_iff, hne0, hne1]
        simp [this]
      · have hne0 : b.val ≠ 0 := by omega
        have hne1 : b.val ≠ 1 := by omega
        have : psiMinus dA dB hA hB (a, b) = 0 := by
          simp [psiMinus, Prod.mk.injEq, Fin.ext_iff, hne0, hne1]
        simp [this]
      · have hne0 : c.val ≠ 0 := by omega
        have hne1 : c.val ≠ 1 := by omega
        have : psiMinus dA dB hA hB (c, d) = 0 := by
          simp [psiMinus, Prod.mk.injEq, Fin.ext_iff, hne0, hne1]
        simp [this]
      · have hne0 : d.val ≠ 0 := by omega
        have hne1 : d.val ≠ 1 := by omega
        have : psiMinus dA dB hA hB (c, d) = 0 := by
          simp [psiMinus, Prod.mk.injEq, Fin.ext_iff, hne0, hne1]
        simp [this]
  calc W = partialTranspose Z := (partialTranspose_involutive W).symm
    _ = partialTranspose ((μ : ℂ) • ((2 : ℂ) • projVec (psiMinus dA dB hA hB))) := by rw [hZ_eq]
    _ = (μ : ℂ) • witnessBell0 dA dB hA hB := by
      simp only [witnessBell0, partialTranspose_smul]

/-! ### Part 3: Properties of `witnessBell0`, Riesz representation, and full Lemma 2 -/

lemma witnessBell0_isBlockPositive {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB) :
    IsBlockPositive (witnessBell0 dA dB hA hB) := by
  refine ⟨?_, fun x y => ?_⟩
  · unfold witnessBell0
    change ((2 : ℂ) • partialTranspose (projVec (psiMinus dA dB hA hB)))ᴴ = _
    rw [Matrix.conjTranspose_smul, (partialTranspose_isHermitian (projVec_isHermitian _)).eq]
    simp
  · rw [← trace_mul_projVec]
    unfold witnessBell0
    rw [Matrix.smul_mul, Matrix.trace_smul, trace_partialTranspose_mul, smul_eq_mul]
    have hpt : partialTranspose (projVec (vecKron x y)) = projVec (vecKron x (star y)) := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [partialTranspose_apply, projVec_apply, vecKron_apply, star_mul']
      ring
    rw [hpt, trace_mul_projVec]
    have hnn := psd_re_dotProduct_nonneg (projVec_posSemidef (psiMinus dA dB hA hB))
      (vecKron x (star y))
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith

lemma witnessBell0_trace {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB) :
    (witnessBell0 dA dB hA hB).trace = 2 := by
  unfold witnessBell0
  rw [Matrix.trace_smul, partialTranspose_trace, projVec_trace]
  have hunit : vecNormSq (psiMinus dA dB hA hB) = 1 := by
    unfold vecNormSq
    have h01 : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ (Finset.univ : Finset (Bip dA dB)) := Finset.mem_univ _
    have h10 : (⟨1, by omega⟩, ⟨0, by omega⟩) ∈ (Finset.univ : Finset (Bip dA dB)) := Finset.mem_univ _
    have hne : ((⟨0, by omega⟩, ⟨1, by omega⟩) : Bip dA dB) ≠ (⟨1, by omega⟩, ⟨0, by omega⟩) := by
      intro h; have := congr_arg (fun p : Bip dA dB => p.1.val) h; norm_num at this
    rw [← Finset.sum_subset (Finset.subset_univ ({(⟨0, by omega⟩, ⟨1, by omega⟩),
        (⟨1, by omega⟩, ⟨0, by omega⟩)} : Finset (Bip dA dB)))]
    · rw [Finset.sum_pair hne]
      simp [psiMinus, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · intro p _ hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [psiMinus, hp.1, hp.2]
  rw [hunit, Complex.ofReal_one, smul_eq_mul, mul_one]

/-- Exact quadratic form of `witnessBell0`: for every unit `w`,
`Re ⟨w, W_0 w⟩ ≥ -1`, with equality if and only if `projVec w = projVec bell0`. -/
lemma witnessBell0_quad_eq_neg_one_iff {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {w : Bip dA dB → ℂ} (hw : IsUnitVec w) :
    (star w ⬝ᵥ (witnessBell0 dA dB hA hB *ᵥ w)).re = -1 ↔
      projVec w = projVec (bell0 dA dB hA hB) := by
  let p00 : Bip dA dB := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p01 : Bip dA dB := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p10 : Bip dA dB := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let p11 : Bip dA dB := (⟨1, by omega⟩, ⟨1, by omega⟩)
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [← mul_inv, h]
  have hquad :
      (star w ⬝ᵥ (witnessBell0 dA dB hA hB *ᵥ w)).re =
        ‖w p01‖ ^ 2 + ‖w p10‖ ^ 2 - 2 * (star (w p00) * w p11).re := by
    -- Compute `witnessBell0 p q` directly!
    have hW_ent : ∀ p q : Bip dA dB, witnessBell0 dA dB hA hB p q =
        (if p = p01 ∧ q = p01 then 1 else 0) +
        (if p = p10 ∧ q = p10 then 1 else 0) +
        (if p = p00 ∧ q = p11 then -1 else 0) +
        (if p = p11 ∧ q = p00 then -1 else 0) := by
      intro ⟨a, b⟩ ⟨c, d⟩
      simp only [witnessBell0, Matrix.smul_apply, partialTranspose_apply, projVec_apply,
        smul_eq_mul, p00, p01, p10, p11, Prod.mk.injEq, Fin.ext_iff]
      by_cases ha0 : a.val = 0 <;> by_cases ha1 : a.val = 1 <;>
        by_cases hb0 : b.val = 0 <;> by_cases hb1 : b.val = 1 <;>
        by_cases hc0 : c.val = 0 <;> by_cases hc1 : c.val = 1 <;>
        by_cases hd0 : d.val = 0 <;> by_cases hd1 : d.val = 1 <;>
        try omega
      all_goals
        simp [psiMinus, Prod.mk.injEq, Fin.ext_iff, ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1,
          Complex.conj_ofReal]
      all_goals (rw [hs2]; norm_num)
    have hval : star w ⬝ᵥ (witnessBell0 dA dB hA hB *ᵥ w) =
        star (w p01) * w p01 + star (w p10) * w p10 -
        star (w p00) * w p11 - star (w p11) * w p00 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hW_ent, add_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      have hterm : ∀ (p1 p2 : Bip dA dB) (c : ℂ),
          (∑ p : Bip dA dB, ∑ q : Bip dA dB,
            star (w p) * ((if p = p1 ∧ q = p2 then c else 0) * w q)) =
          c * (star (w p1) * w p2) := fun p1 p2 c => by
        rw [Finset.sum_eq_single p1]
        · rw [Finset.sum_eq_single p2]
          · simp; ring
          · intro q _ hq; simp [hq]
          · simp
        · intro p _ hp; simp [hp]
        · simp
      rw [hterm p01 p01 1, hterm p10 p10 1, hterm p00 p11 (-1), hterm p11 p00 (-1)]
      ring
    rw [hval]
    have hre_sq : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hre_conj : (star (w p11) * w p00).re = (star (w p00) * w p11).re := by
      have : star (w p11) * w p00 = star (star (w p00) * w p11) := by
        simp [star_mul', mul_comm]
      rw [this, Complex.star_def, Complex.conj_re]
    simp only [Complex.sub_re, Complex.add_re, hre_sq, hre_conj]
    ring
  -- Key identity: `Re ⟨w, W_0 w⟩ + vecNormSq w = 2|w p01|² + 2|w p10|² + |w p00 - w p11|² + ∑_{p ∉ S4} |w p|²`
  let S4 : Finset (Bip dA dB) := {p00, p01, p10, p11}
  have hS4_sum : ∑ p ∈ S4, ‖w p‖ ^ 2 = ‖w p00‖ ^ 2 + ‖w p01‖ ^ 2 + ‖w p10‖ ^ 2 + ‖w p11‖ ^ 2 := by
    have h00_01 : p00 ≠ p01 := by intro h; have := congr_arg (fun p : Bip dA dB => p.2.val) h; norm_num [p00, p01] at this
    have h00_10 : p00 ≠ p10 := by intro h; have := congr_arg (fun p : Bip dA dB => p.1.val) h; norm_num [p00, p10] at this
    have h00_11 : p00 ≠ p11 := by intro h; have := congr_arg (fun p : Bip dA dB => p.1.val) h; norm_num [p00, p11] at this
    have h01_10 : p01 ≠ p10 := by intro h; have := congr_arg (fun p : Bip dA dB => p.1.val) h; norm_num [p01, p10] at this
    have h01_11 : p01 ≠ p11 := by intro h; have := congr_arg (fun p : Bip dA dB => p.1.val) h; norm_num [p01, p11] at this
    have h10_11 : p10 ≠ p11 := by intro h; have := congr_arg (fun p : Bip dA dB => p.2.val) h; norm_num [p10, p11] at this
    rw [Finset.sum_insert (by simp [h00_01, h00_10, h00_11]),
      Finset.sum_insert (by simp [h01_10, h01_11]),
      Finset.sum_insert (by simp [h10_11]), Finset.sum_singleton]
    ring
  have hnorm_split : vecNormSq w =
      ‖w p00‖ ^ 2 + ‖w p01‖ ^ 2 + ‖w p10‖ ^ 2 + ‖w p11‖ ^ 2 +
      ∑ p ∈ Finset.univ \ S4, ‖w p‖ ^ 2 := by
    unfold vecNormSq
    rw [← Finset.sum_sdiff (Finset.subset_univ S4), hS4_sum]
    ring
  have hdiff_sq : ‖w p00 - w p11‖ ^ 2 =
      ‖w p00‖ ^ 2 + ‖w p11‖ ^ 2 - 2 * (star (w p00) * w p11).re := by
    have h1 : ((‖w p00 - w p11‖ ^ 2 : ℝ) : ℂ) = star (w p00 - w p11) * (w p00 - w p11) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congr_arg Complex.re h1
    simp only [Complex.ofReal_re, star_sub, sub_mul, mul_sub, Complex.sub_re] at hre
    have hs1 : (star (w p00) * w p00).re = ‖w p00‖ ^ 2 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hs2' : (star (w p11) * w p11).re = ‖w p11‖ ^ 2 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hsc : (star (w p11) * w p00).re = (star (w p00) * w p11).re := by
      have : star (w p11) * w p00 = star (star (w p00) * w p11) := by simp [star_mul', mul_comm]
      rw [this, Complex.star_def, Complex.conj_re]
    linarith
  have hmaster :
      (star w ⬝ᵥ (witnessBell0 dA dB hA hB *ᵥ w)).re + 1 =
        2 * ‖w p01‖ ^ 2 + 2 * ‖w p10‖ ^ 2 + ‖w p00 - w p11‖ ^ 2 +
        ∑ p ∈ Finset.univ \ S4, ‖w p‖ ^ 2 := by
    have hv1 : vecNormSq w = 1 := hw
    linarith [hquad, hnorm_split, hdiff_sq, hv1]
  have hbell_unit : IsUnitVec (bell0 dA dB hA hB) := by
    unfold IsUnitVec vecNormSq
    have hne : p00 ≠ p11 := by intro h; have := congr_arg (fun p : Bip dA dB => p.1.val) h; norm_num [p00, p11] at this
    rw [← Finset.sum_subset (Finset.subset_univ ({p00, p11} : Finset (Bip dA dB)))]
    · rw [Finset.sum_pair hne]
      simp [bell0, p00, p11, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · intro p _ hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [bell0, p00, p11, hp.1, hp.2]
  constructor
  · intro heq
    have hsum0 :
        2 * ‖w p01‖ ^ 2 + 2 * ‖w p10‖ ^ 2 + ‖w p00 - w p11‖ ^ 2 +
        ∑ p ∈ Finset.univ \ S4, ‖w p‖ ^ 2 = 0 := by linarith [hmaster, heq]
    have htail_nn : 0 ≤ ∑ p ∈ Finset.univ \ S4, ‖w p‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hw01 : w p01 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖w p01‖, sq_nonneg ‖w p10‖, sq_nonneg ‖w p00 - w p11‖]))
    have hw10 : w p10 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖w p01‖, sq_nonneg ‖w p10‖, sq_nonneg ‖w p00 - w p11‖]))
    have hweq : w p00 = w p11 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖w p01‖, sq_nonneg ‖w p10‖, sq_nonneg ‖w p00 - w p11‖])))
    have htail0 : ∑ p ∈ Finset.univ \ S4, ‖w p‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w p01‖, sq_nonneg ‖w p10‖, sq_nonneg ‖w p00 - w p11‖]
    have hout0 : ∀ p, p ∉ S4 → w p = 0 := fun p hp => by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg ‖w q‖)).mp htail0 p
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have hscale : w = (((Real.sqrt 2 : ℝ) : ℂ) * w p00) • bell0 dA dB hA hB := by
      ext p
      simp only [Pi.smul_apply, smul_eq_mul, bell0]
      by_cases h00 : p = p00
      · subst h00
        simp only [p00, true_or, ↓reduceIte]
        have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
        field_simp [hne]
      · by_cases h11 : p = p11
        · subst h11
          simp only [p11, or_true, ↓reduceIte, ← hweq]
          have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
          field_simp [hne]
        · simp only [p00, p11, h00, h11, or_self, ↓reduceIte, mul_zero]
          by_cases h01 : p = p01
          · rw [h01, hw01]
          · by_cases h10 : p = p10
            · rw [h10, hw10]
            · exact hout0 p (by simp [S4, h00, h01, h10, h11])
    have hc_norm : ‖((Real.sqrt 2 : ℝ) : ℂ) * w p00‖ = 1 := by
      have hsq : ‖w p00‖ ^ 2 = 1 / 2 := by
        have h1 : vecNormSq w = 1 := hw
        rw [hnorm_split, hw01, hw10, htail0, ← hweq] at h1
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero] at h1
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      have hsq2 : (Real.sqrt 2 * ‖w p00‖) ^ 2 = 1 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), hsq]; norm_num
      have hnn : 0 ≤ Real.sqrt 2 * ‖w p00‖ := mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _)
      nlinarith
    exact ((projVec_eq_projVec_iff hbell_unit hw).mpr ⟨_, hc_norm, hscale⟩).symm
  · intro hproj
    rw [← trace_mul_projVec, hproj, trace_mul_projVec]
    have hval : star (bell0 dA dB hA hB) ⬝ᵥ (witnessBell0 dA dB hA hB *ᵥ bell0 dA dB hA hB) = -1 := by
      have h1 := hquad
      -- Compute directly for `bell0`: `w p01 = 0, w p10 = 0, w p00 = w p11 = 1/√2`!
      rw [← hermitian_re_dotProduct_eq (witnessBell0_isBlockPositive hA hB).1]
      have hre : (star (bell0 dA dB hA hB) ⬝ᵥ (witnessBell0 dA dB hA hB *ᵥ bell0 dA dB hA hB)).re = -1 := by
        -- Use `hmaster` for `w = bell0`: Wait, `hmaster` is for arbitrary `w`, so prove directly
        -- via `witnessBell0 * projVec bell0`!
        have htr : (witnessBell0 dA dB hA hB * projVec (bell0 dA dB hA hB)).trace = -1 := by
          unfold witnessBell0
          rw [Matrix.smul_mul, Matrix.trace_smul, trace_partialTranspose_mul, smul_eq_mul]
          have hpt_bell : partialTranspose (projVec (bell0 dA dB hA hB)) *ᵥ psiMinus dA dB hA hB =
              (-(1 / 2 : ℂ)) • psiMinus dA dB hA hB := by
            ext ⟨a, b⟩
            simp only [Matrix.mulVec, dotProduct, partialTranspose_apply, projVec_apply,
              Pi.smul_apply, smul_eq_mul]
            have h01_10 : p01 ≠ p10 := by
              intro h; have := congr_arg (fun p : Bip dA dB => p.1.val) h; norm_num [p01, p10] at this
            rw [← Finset.sum_subset (Finset.subset_univ ({p01, p10} : Finset (Bip dA dB)))]
            · rw [Finset.sum_pair h01_10]
              by_cases ha0 : a.val = 0 <;> by_cases ha1 : a.val = 1 <;>
                by_cases hb0 : b.val = 0 <;> by_cases hb1 : b.val = 1 <;>
                try omega
              all_goals
                simp [bell0, psiMinus, p01, p10, Prod.mk.injEq, Fin.ext_iff,
                  ha0, ha1, hb0, hb1, Complex.conj_ofReal, hs2]
            · intro p _ hp
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
              simp [psiMinus, p01, p10, hp.1, hp.2]
          rw [Matrix.trace_mul_comm, trace_mul_projVec, hpt_bell, dotProduct_smul,
            star_dotProduct_self]
          have hpsi_unit : vecNormSq (psiMinus dA dB hA hB) = 1 := by
            have ht := witnessBell0_trace hA hB
            unfold witnessBell0 at ht
            rw [Matrix.trace_smul, partialTranspose_trace, projVec_trace, smul_eq_mul] at ht
            have h1 : (vecNormSq (psiMinus dA dB hA hB) : ℂ) = 1 := by linear_combination ht / 2
            exact Complex.ofReal_eq_one.mp h1
          rw [hpsi_unit]
          norm_num
        rw [← trace_mul_projVec, htr]
        simp
      rw [hre]; simp
    rw [hval]; simp

/-- Explicit Hilbert-Schmidt Riesz representation on `HermOp dA dB`:
every real-linear functional `f : HermOp dA dB →ₗ[ℝ] ℝ` is represented by
`f X = (W * X.1).trace.re` for a Hermitian matrix `W : Op dA dB`. -/
theorem hermOp_riesz_repr {dA dB : ℕ} (f : HermOp dA dB →ₗ[ℝ] ℝ) :
    ∃ W : Op dA dB, W.IsHermitian ∧ ∀ X : HermOp dA dB, f X = (W * X.1).trace.re := by
  have hE_conj : ∀ (p q : Bip dA dB), (Matrix.single p q (1 : ℂ))ᴴ = Matrix.single q p (1 : ℂ) := by
    intro p q; ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h1 : p = j ∧ q = i
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · have h2 : ¬ (q = i ∧ p = j) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  let symE (p q : Bip dA dB) : HermOp dA dB :=
    ⟨Matrix.single p q (1 : ℂ) + Matrix.single q p (1 : ℂ), by
      change (Matrix.single p q (1 : ℂ) + Matrix.single q p (1 : ℂ))ᴴ = _
      rw [Matrix.conjTranspose_add, hE_conj, hE_conj, add_comm]⟩
  let skewE (p q : Bip dA dB) : HermOp dA dB :=
    ⟨Complex.I • (Matrix.single p q (1 : ℂ) - Matrix.single q p (1 : ℂ)), by
      change (Complex.I • (Matrix.single p q (1 : ℂ) - Matrix.single q p (1 : ℂ)))ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hE_conj, hE_conj,
        Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]⟩
  let W : Op dA dB := Matrix.of fun p q =>
    ((f (symE q p) / 2 : ℝ) : ℂ) - Complex.I * ((f (skewE q p) / 2 : ℝ) : ℂ)
  have hsym_comm : ∀ p q, symE p q = symE q p := fun p q => by
    apply Subtype.ext
    change Matrix.single p q (1 : ℂ) + Matrix.single q p (1 : ℂ) =
      Matrix.single q p (1 : ℂ) + Matrix.single p q (1 : ℂ)
    rw [add_comm]
  have hskew_anti : ∀ p q, skewE p q = -skewE q p := fun p q => by
    apply Subtype.ext
    change Complex.I • (Matrix.single p q (1 : ℂ) - Matrix.single q p (1 : ℂ)) =
      -(Complex.I • (Matrix.single q p (1 : ℂ) - Matrix.single p q (1 : ℂ)))
    rw [← smul_neg, neg_sub]
  have hW_herm : W.IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply, star_sub, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    rw [hsym_comm q p, hskew_anti p q, map_neg]
    push_cast
    ring
  refine ⟨W, hW_herm, fun X => ?_⟩
  -- Expand `X.1` in `symE` and `skewE`: `X.1 = ∑ p q, (X.1 p q).re / 2 • symE p q + (X.1 p q).im / 2 • skewE p q`!
  have hX_expand : X = ∑ p : Bip dA dB, ∑ q : Bip dA dB,
      (((X.1 p q).re / 2 : ℝ) • symE p q + ((X.1 p q).im / 2 : ℝ) • skewE p q) := by
    apply Subtype.ext
    ext a b
    have hX_ba : X.1 b a = star (X.1 a b) := by
      have h := congr_fun (congr_fun (Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2).eq b) a
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hsum_val :
        (∑ p : Bip dA dB, ∑ q : Bip dA dB,
          (((X.1 p q).re / 2 : ℝ) • symE p q + ((X.1 p q).im / 2 : ℝ) • skewE p q)).1 a b =
        ∑ p : Bip dA dB, ∑ q : Bip dA dB,
          ((((X.1 p q).re / 2 : ℝ) : ℂ) * ((Matrix.single p q (1 : ℂ) a b) + (Matrix.single q p (1 : ℂ) a b)) +
           (((X.1 p q).im / 2 : ℝ) : ℂ) * (Complex.I * ((Matrix.single p q (1 : ℂ) a b) - (Matrix.single q p (1 : ℂ) a b)))) := by
      have hcoe :
          ((∑ p : Bip dA dB, ∑ q : Bip dA dB,
            (((X.1 p q).re / 2 : ℝ) • symE p q + ((X.1 p q).im / 2 : ℝ) • skewE p q) : HermOp dA dB) : Op dA dB) =
          ∑ p : Bip dA dB, ∑ q : Bip dA dB,
            ((((X.1 p q).re / 2 : ℝ) • symE p q + ((X.1 p q).im / 2 : ℝ) • skewE p q : HermOp dA dB) : Op dA dB) := by
        change (AddSubgroup.subtype (selfAdjoint (Op dA dB)))
          (∑ p : Bip dA dB, ∑ q : Bip dA dB,
            (((X.1 p q).re / 2 : ℝ) • symE p q + ((X.1 p q).im / 2 : ℝ) • skewE p q)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun p _ =>
          map_sum (AddSubgroup.subtype (selfAdjoint (Op dA dB))) _ _
      rw [hcoe]
      simp only [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      change (((X.1 p q).re / 2 : ℝ) • (Matrix.single p q (1 : ℂ) + Matrix.single q p (1 : ℂ))) a b +
        (((X.1 p q).im / 2 : ℝ) • (Complex.I • (Matrix.single p q (1 : ℂ) - Matrix.single q p (1 : ℂ)))) a b = _
      rw [real_smul_op, real_smul_op]
      simp [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    rw [hsum_val]
    have hsplit : ∀ (c1 c2 : Bip dA dB → Bip dA dB → ℂ),
        (∑ p : Bip dA dB, ∑ q : Bip dA dB,
          (c1 p q * (Matrix.single p q (1 : ℂ) a b + Matrix.single q p (1 : ℂ) a b) +
           c2 p q * (Matrix.single p q (1 : ℂ) a b - Matrix.single q p (1 : ℂ) a b))) =
        (c1 a b + c1 b a) + (c2 a b - c2 b a) := fun c1 c2 => by
      have hs1 : ∀ (g : Bip dA dB → Bip dA dB → ℂ),
          (∑ p : Bip dA dB, ∑ q : Bip dA dB, g p q * Matrix.single p q (1 : ℂ) a b) = g a b := fun g => by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro q _ hq; simp [hq]
          · simp
        · intro p _ hp
          refine Finset.sum_eq_zero fun q _ => by simp [hp]
        · simp
      have hs2 : ∀ (g : Bip dA dB → Bip dA dB → ℂ),
          (∑ p : Bip dA dB, ∑ q : Bip dA dB, g p q * Matrix.single q p (1 : ℂ) a b) = g b a := fun g => by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro q _ hq; simp [hq]
          · simp
        · intro p _ hp
          refine Finset.sum_eq_zero fun q _ => by simp [hp]
        · simp
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs1, hs2]
    have h2 := hsplit
      (fun p q => (((X.1 p q).re / 2 : ℝ) : ℂ))
      (fun p q => (((X.1 p q).im / 2 : ℝ) : ℂ) * Complex.I)
    simp_rw [← mul_assoc] at h2 ⊢
    rw [h2]
    rw [hX_ba, Complex.star_def, Complex.conj_re, Complex.conj_im]
    apply Complex.ext
    · simp
    · simp; ring
  conv_lhs => rw [hX_expand]
  simp only [map_sum, map_add, map_smul, smul_eq_mul]
  -- Compare with `(W * X.1).trace.re`!
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, W, Matrix.of_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [sub_mul, mul_assoc, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, sub_zero, zero_sub, add_zero]
  ring

/-- Hahn-Banach supporting witness for any point of `SepCone \ interior SepCone`. -/
theorem exists_supporting_witness {dA dB : ℕ} (hA : 1 ≤ dA) (hB : 1 ≤ dB)
    {X : HermOp dA dB} (hXsep : X ∈ sepConeSet dA dB)
    (hXnot : X ∉ interior (sepConeSet dA dB)) :
    ∃ W : Op dA dB, IsBlockPositive W ∧ (W * (1 : Op dA dB)).trace.re > 0 ∧
      (W * X.1).trace.re = 0 := by
  -- Use `geometric_hahn_banach_open_point` on `interior (sepConeSet dA dB)` and `X`!
  obtain ⟨g, hg⟩ := geometric_hahn_banach_open_point
    (sepConeSet_convex dA dB).interior isOpen_interior hXnot
  -- Flip sign so `f = -g` satisfies `f X < f Y` for all `Y ∈ interior (sepConeSet dA dB)`.
  let f : HermOp dA dB →L[ℝ] ℝ := -g
  have hf_strict : ∀ Y ∈ interior (sepConeSet dA dB), f X < f Y := fun Y hY => by
    have := hg Y hY
    change -g X < -g Y
    linarith
  have h1int : (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB) ∈ interior (sepConeSet dA dB) :=
    one_mem_interior_sepConeSet hA hB
  -- By blending with `I_D`, `f X ≤ f Y` for EVERY `Y ∈ sepConeSet dA dB`!
  have hf_le : ∀ Y ∈ sepConeSet dA dB, f X ≤ f Y := by
    intro Y hY
    by_contra hlt
    push Not at hlt
    -- Pick `p ∈ (0, 1)` close enough to `1` that `f (p • Y + (1 - p) • 1) < f X`, contradicting `hf_strict`!
    set δ := f X - f Y
    have hδ : 0 < δ := by linarith
    set M := |f ⟨1, Matrix.isHermitian_one⟩ - f Y| + 1
    have hM : 0 < M := by positivity
    set ε := min (1 / 2 : ℝ) (δ / (2 * M))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hbl := blend_interior_sepCone hY h1int (p := 1 - ε) (by linarith) (by linarith)
    have hgt := hf_strict _ hbl
    simp only [map_add, map_smul, smul_eq_mul] at hgt
    have hbound : ε * (f ⟨1, Matrix.isHermitian_one⟩ - f Y) ≤ ε * M := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hε0)
      exact le_trans (le_abs_self _) (by linarith)
    have hεM : ε * M ≤ δ / 2 := by
      have hle : ε ≤ δ / (2 * M) := min_le_right _ _
      have := mul_le_mul_of_nonneg_right hle (le_of_lt hM)
      have hne : M ≠ 0 := ne_of_gt hM
      have hsimp : δ / (2 * M) * M = δ / 2 := by field_simp [hne]
      linarith
    have heq : (1 - ε) * f Y + (1 - (1 - ε)) * f ⟨1, Matrix.isHermitian_one⟩ =
        f Y + ε * (f ⟨1, Matrix.isHermitian_one⟩ - f Y) := by ring
    linarith
  -- Since `SepCone` is a cone (`0 ∈ SepCone` and `2 • X ∈ SepCone`), `f X = 0`!
  have h0_mem : (0 : HermOp dA dB) ∈ sepConeSet dA dB := isSeparableCone_zero
  have h2X_mem : (2 : ℝ) • X ∈ sepConeSet dA dB := by
    change IsSeparableCone ((2 : ℝ) • X.1)
    rw [real_smul_op]
    exact isSeparableCone_smul (by norm_num) hXsep
  have hfX_le0 : f X ≤ 0 := by
    have := hf_le 0 h0_mem
    simpa using this
  have hfX_ge0 : 0 ≤ f X := by
    have := hf_le ((2 : ℝ) • X) h2X_mem
    simp only [map_smul, smul_eq_mul] at this
    linarith
  have hfX_eq0 : f X = 0 := le_antisymm hfX_le0 hfX_ge0
  obtain ⟨W, hW_herm, hW_repr⟩ := hermOp_riesz_repr f.toLinearMap
  refine ⟨W, ⟨hW_herm, fun x y => ?_⟩, ?_, ?_⟩
  · have hmem : (⟨projVec (vecKron x y), projVec_isHermitian _⟩ : HermOp dA dB) ∈ sepConeSet dA dB :=
      isSeparableCone_projVec_kron x y
    have hle := hf_le _ hmem
    rw [hfX_eq0] at hle
    have hrepr := hW_repr ⟨projVec (vecKron x y), projVec_isHermitian _⟩
    change f _ = _ at hrepr
    rw [hrepr, trace_mul_projVec] at hle
    exact hle
  · have hgt := hf_strict _ h1int
    rw [hfX_eq0] at hgt
    have hrepr := hW_repr ⟨1, Matrix.isHermitian_one⟩
    change f _ = _ at hrepr
    rwa [← hrepr]
  · have hrepr := hW_repr X
    change f X = _ at hrepr
    rw [← hrepr, hfX_eq0]

/-- **Lemma 2 (Equality in the white-noise bound):**
For `dA, dB ≥ 2` and every density operator `ω` on `ℂ^{dA} ⊗ ℂ^{dB}`:
1. `whiteNoiseMix ω = (I_D + 2 ω) / (D + 2)` is a separable density operator.
2. `whiteNoiseMix ω` lies on the boundary of the separable states
   (`¬ IsInteriorSeparable (whiteNoiseMix ω)`) if and only if `ω ∈ M_2`. -/
theorem lemma_2_white_noise_boundary {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {ω : Op dA dB} (hω : IsDensityOp ω) :
    IsSeparable (whiteNoiseMix ω) ∧
      (¬ IsInteriorSeparable (whiteNoiseMix ω) ↔ IsM2 hA hB ω) := by
  have hsep := whiteNoiseMix_isSeparable hA hB hω
  refine ⟨hsep, ?_⟩
  have hD : (0 : ℝ) < (dA * dB + 2 : ℕ) := by
    exact_mod_cast (by positivity : 0 < dA * dB + 2)
  have hDc : ((dA * dB + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h12_H : ((1 : Op dA dB) + (2 : ℂ) • ω).IsHermitian :=
    Matrix.isHermitian_one.add (by
      change ((2 : ℂ) • ω)ᴴ = (2 : ℂ) • ω
      rw [Matrix.conjTranspose_smul, hω.1.isHermitian.eq]; simp)
  -- Equivalence: `IsInteriorSeparable (whiteNoiseMix ω) ↔ (1 + 2ω) ∈ interior (sepConeSet)`
  have hint_iff : IsInteriorSeparable (whiteNoiseMix ω) ↔
      (⟨(1 : Op dA dB) + (2 : ℂ) • ω, h12_H⟩ : HermOp dA dB) ∈ interior (sepConeSet dA dB) := by
    let c : ℝ := ((dA * dB + 2 : ℕ) : ℝ)
    have hc : 0 < c := hD
    have hscale : (⟨whiteNoiseMix ω, hsep.1.1.isHermitian⟩ : HermOp dA dB) =
        c⁻¹ • (⟨(1 : Op dA dB) + (2 : ℂ) • ω, h12_H⟩ : HermOp dA dB) := by
      apply Subtype.ext
      change whiteNoiseMix ω = c⁻¹ • ((1 : Op dA dB) + (2 : ℂ) • ω)
      unfold whiteNoiseMix
      simp only [Nat.cast_ofNat]
      rw [real_smul_op]
      congr 1
      simp [c]
    constructor
    · rintro ⟨hH, hT, hint⟩
      rw [mem_interior_sepStates_iff_mem_interior_sepCone] at hint
      have hint' : c⁻¹ • (⟨(1 : Op dA dB) + (2 : ℂ) • ω, h12_H⟩ : HermOp dA dB) ∈
          interior (sepConeSet dA dB) := by
        convert hint using 1
        exact hscale.symm
      rw [mem_interior] at hint' ⊢
      rcases hint' with ⟨O, hOsub, hOopen, hmem⟩
      refine ⟨(fun Y : HermOp dA dB => c⁻¹ • Y) ⁻¹' O, ?_,
        hOopen.preimage (continuous_const_smul _), hmem⟩
      intro Y hY
      have hsepY : IsSeparableCone (c⁻¹ • Y.1) := hOsub hY
      have hsc := isSeparableCone_smul (le_of_lt hc) hsepY
      have heq : (c : ℂ) • (c⁻¹ • Y.1) = Y.1 := by
        rw [real_smul_op, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hc),
          Complex.ofReal_one, one_smul]
      rwa [heq] at hsc
    · intro hint
      refine ⟨hsep.1.1.isHermitian, hsep.1.2, ?_⟩
      rw [mem_interior_sepStates_iff_mem_interior_sepCone]
      dsimp only
      rw [hscale]
      rw [mem_interior] at hint ⊢
      rcases hint with ⟨O, hOsub, hOopen, hmem⟩
      refine ⟨(fun Y : HermOp dA dB => c • Y) ⁻¹' O, ?_,
        hOopen.preimage (continuous_const_smul _), ?_⟩
      · intro Y hY
        have hsepY : IsSeparableCone (c • Y.1) := hOsub hY
        have hsc := isSeparableCone_smul (inv_nonneg.mpr (le_of_lt hc)) hsepY
        have heq : ((c⁻¹ : ℝ) : ℂ) • (c • Y.1) = Y.1 := by
          rw [real_smul_op, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hc),
            Complex.ofReal_one, one_smul]
        rwa [heq] at hsc
      · change c • (c⁻¹ • _) ∈ O
        rwa [smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul]
  rw [hint_iff]
  constructor
  · -- Forward: `(1 + 2ω) ∉ interior (sepConeSet) → ω ∈ M_2`
    intro hnotInt
    have h12_sep : (⟨(1 : Op dA dB) + (2 : ℂ) • ω, h12_H⟩ : HermOp dA dB) ∈ sepConeSet dA dB := by
      have hsc := isSeparableCone_smul (le_of_lt hD) hsep.2
      have heq : (((dA * dB + 2 : ℕ) : ℝ) : ℂ) • whiteNoiseMix ω = (1 : Op dA dB) + (2 : ℂ) • ω := by
        unfold whiteNoiseMix
        simp only [Nat.cast_ofNat]
        rw [smul_smul, Complex.ofReal_natCast, mul_inv_cancel₀ hDc, one_smul]
      rwa [heq] at hsc
    obtain ⟨W, hW_bp, hW_tr_pos, hW_zero⟩ :=
      exists_supporting_witness (by omega) (by omega) h12_sep hnotInt
    -- Spectral decomposition `ω = ∑ k, λ_k P_{v_k}`
    have hsum_ev : ∑ k : Bip dA dB, hω.1.1.eigenvalues k = 1 := by
      have htr := congr_arg Matrix.trace (psd_spectral_sum hω.1)
      conv_lhs at htr => rw [hω.2]
      rw [Matrix.trace_sum] at htr
      have hterm : ∀ k : Bip dA dB,
          (((hω.1.1.eigenvalues k : ℝ) : ℂ) • projVec (⇑(hω.1.1.eigenvectorBasis k))).trace =
            (hω.1.1.eigenvalues k : ℂ) := fun k => by
        rw [Matrix.trace_smul, projVec_trace, psd_eigenvector_unit hω.1.1 k, Complex.ofReal_one,
          smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl fun k _ => hterm k, ← Complex.ofReal_sum] at htr
      exact Complex.ofReal_eq_one.mp htr.symm
    have hW_sep_nn : ∀ M : Op dA dB, IsSeparableCone M → 0 ≤ (W * M).trace.re := by
      rintro M ⟨k, x, y, rfl⟩
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_nonneg fun r _ => ?_
      rw [trace_mul_projVec]
      exact hW_bp.2 (x r) (y r)
    -- Split `trace (W * (1 + 2 ω)) = ∑ k, λ_k * trace (W * (1 + 2 P_{v_k})) = 0`!
    have hsplit_zero :
        ∑ k : Bip dA dB, hω.1.1.eigenvalues k *
          (W * ((1 : Op dA dB) + (2 : ℂ) • projVec (⇑(hω.1.1.eigenvectorBasis k)))).trace.re = 0 := by
      have hexp : (1 : Op dA dB) + (2 : ℂ) • ω =
          ∑ k : Bip dA dB, ((hω.1.1.eigenvalues k : ℝ) : ℂ) •
            ((1 : Op dA dB) + (2 : ℂ) • projVec (⇑(hω.1.1.eigenvectorBasis k))) := by
        conv_lhs => arg 2; arg 2; rw [psd_spectral_sum hω.1]
        rw [Finset.smul_sum]
        simp_rw [smul_add, smul_smul, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum_ev, Complex.ofReal_one, one_smul]
        · refine Finset.sum_congr rfl fun k _ => by rw [mul_comm]
      change (W * ((1 : Op dA dB) + (2 : ℂ) • ω)).trace.re = 0 at hW_zero
      rw [hexp, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] at hW_zero
      rw [← hW_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    -- Every occupied eigenprojector has zero pairing with `W` and therefore lies in `M_2`!
    have hterm_zero : ∀ k : Bip dA dB, 0 < hω.1.1.eigenvalues k →
        (W * ((1 : Op dA dB) + (2 : ℂ) • projVec (⇑(hω.1.1.eigenvectorBasis k)))).trace.re = 0 := by
      intro k hk
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hω.1.eigenvalues_nonneg j)
          (hW_sep_nn _ (one_add_two_projVec_sep_and_interior hA hB (psd_eigenvector_unit hω.1.1 j)).1)).mp
        hsplit_zero k (Finset.mem_univ k)
      exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hk)
    -- Every occupied eigenprojector is in `M_2`: if it were interior, `W` could not vanish on it!
    have hW_pos_int : ∀ Y : HermOp dA dB, Y ∈ interior (sepConeSet dA dB) → 0 < (W * Y.1).trace.re := by
      intro Y hY
      rw [mem_interior] at hY
      rcases hY with ⟨O, hOsub, hOopen, hYO⟩
      have hcont : Continuous (fun t : ℝ => Y - t • (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB)) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      have h0 : Y - (0 : ℝ) • (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB) ∈ O := by simpa using hYO
      have hnhds : (fun t : ℝ => Y - t • (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB)) ⁻¹' O ∈ nhds (0 : ℝ) :=
        (hOopen.preimage hcont).mem_nhds h0
      rw [Metric.mem_nhds_iff] at hnhds
      rcases hnhds with ⟨ε, hε, hball⟩
      have hmem : Y - (ε / 2 : ℝ) • (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB) ∈ sepConeSet dA dB := by
        apply hOsub
        apply hball
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith)]
        linarith
      have hnn := hW_sep_nn _ hmem
      have hcalc : (W * (Y - (ε / 2 : ℝ) • (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB)).1).trace.re =
          (W * Y.1).trace.re - (ε / 2) * (W * (1 : Op dA dB)).trace.re := by
        change (W * (Y.1 - (ε / 2 : ℝ) • (1 : Op dA dB))).trace.re = _
        rw [real_smul_op, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      rw [hcalc] at hnn
      have : 0 < (ε / 2) * (W * (1 : Op dA dB)).trace.re := mul_pos (by linarith) hW_tr_pos
      linarith
    have hocc_M2 : ∀ k : Bip dA dB, 0 < hω.1.1.eigenvalues k →
        IsM2 hA hB (projVec (⇑(hω.1.1.eigenvectorBasis k))) := by
      intro k hk
      by_contra hnot
      have hint := (one_add_two_projVec_sep_and_interior hA hB (psd_eigenvector_unit hω.1.1 k)).2 hnot
      have hpos := hW_pos_int _ hint
      have hz := hterm_zero k hk
      linarith
    -- Pick one occupied index `k0` (exists since `∑ λ_k = 1`).
    have hex_occ : ∃ k0 : Bip dA dB, 0 < hω.1.1.eigenvalues k0 := by
      by_contra hall
      push Not at hall
      have hle0 : ∑ k : Bip dA dB, hω.1.1.eigenvalues k ≤ 0 :=
        Finset.sum_nonpos fun k _ => hall k
      linarith [hsum_ev]
    rcases hex_occ with ⟨k0, hk0⟩
    rcases hocc_M2 k0 hk0 with ⟨U, V, hk0_eq⟩
    -- Transform `W` back to standard `bell0` coordinates!
    let K := matKron U.1 V.1
    have hKK : K * Kᴴ = 1 := by
      simpa [K, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (matKron_mem_unitary U V)
    have hKstarK : Kᴴ * K = 1 := by
      simpa [K, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (matKron_mem_unitary U V)
    let W0 : Op dA dB := Kᴴ * W * K
    have hW0_bp : IsBlockPositive W0 := by
      refine ⟨?_, fun x y => ?_⟩
      · change (Kᴴ * W * K)ᴴ = Kᴴ * W * K
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hW_bp.1.eq, Matrix.mul_assoc]
      · have hq : star (vecKron x y) ⬝ᵥ (W0 *ᵥ vecKron x y) =
            star (vecKron (U.1 *ᵥ x) (V.1 *ᵥ y)) ⬝ᵥ (W *ᵥ vecKron (U.1 *ᵥ x) (V.1 *ᵥ y)) := by
          rw [← matKron_mulVec_vecKron]
          change star (vecKron x y) ⬝ᵥ ((Kᴴ * W * K) *ᵥ vecKron x y) =
            star (K *ᵥ vecKron x y) ⬝ᵥ (W *ᵥ (K *ᵥ vecKron x y))
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hq]; exact hW_bp.2 _ _
    have hW0_zero : (W0 * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB))).trace.re = 0 := by
      have htr : (W0 * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB))).trace =
          (W * ((1 : Op dA dB) + (2 : ℂ) • projVec (⇑(hω.1.1.eigenvectorBasis k0)))).trace := by
        rw [hk0_eq]
        change (Kᴴ * W * K * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB))).trace =
          (W * ((1 : Op dA dB) + (2 : ℂ) • (K * projVec (bell0 dA dB hA hB) * Kᴴ))).trace
        have h1 : (1 : Op dA dB) + (2 : ℂ) • (K * projVec (bell0 dA dB hA hB) * Kᴴ) =
            K * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB)) * Kᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hKK, Matrix.mul_smul, Matrix.smul_mul]
        rw [h1]
        calc (Kᴴ * W * K * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB))).trace
            = (Kᴴ * (W * (K * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB))))).trace := by
              simp only [Matrix.mul_assoc]
          _ = (W * (K * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB))) * Kᴴ).trace := by
              rw [Matrix.trace_mul_comm]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [htr]; exact hterm_zero k0 hk0
    obtain ⟨μ, hμ_nn, hW0_eq⟩ := supporting_ray_uniqueness_bell0 hA hB hW0_bp hW0_zero
    have hμ_pos : 0 < μ := by
      refine lt_of_le_of_ne hμ_nn fun h0 => ?_
      have htr0 : (W * (1 : Op dA dB)).trace.re = 0 := by
        have h1 : (W * (1 : Op dA dB)).trace = (W0 * (1 : Op dA dB)).trace := by
          simp only [Matrix.mul_one, W0]
          rw [Matrix.trace_mul_cycle, hKK, Matrix.one_mul]
        rw [h1, hW0_eq, ← h0, Complex.ofReal_zero, zero_smul, Matrix.zero_mul, Matrix.trace_zero,
          Complex.zero_re]
      linarith [hW_tr_pos]
    -- Every other occupied eigenvector must equal `projVec (eigenvectorBasis k0)`!
    have hall_eq : ∀ k : Bip dA dB, 0 < hω.1.1.eigenvalues k →
        projVec (⇑(hω.1.1.eigenvectorBasis k)) = projVec (⇑(hω.1.1.eigenvectorBasis k0)) := by
      intro k hk
      let w : Bip dA dB → ℂ := Kᴴ *ᵥ ⇑(hω.1.1.eigenvectorBasis k)
      have hw_unit : IsUnitVec w := by
        have hdot : star w ⬝ᵥ w = 1 := by
          simp only [w, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            Matrix.conjTranspose_conjTranspose, hKK, Matrix.one_mulVec, star_dotProduct_self]
          rw [show vecNormSq (⇑(hω.1.1.eigenvectorBasis k)) = 1 from psd_eigenvector_unit hω.1.1 k,
            Complex.ofReal_one]
        rw [star_dotProduct_self] at hdot
        exact Complex.ofReal_eq_one.mp hdot
      have hquad_eq : (star w ⬝ᵥ (witnessBell0 dA dB hA hB *ᵥ w)).re = -1 := by
        have hzk := hterm_zero k hk
        have hW_from_W0 : W = K * W0 * Kᴴ := by
          calc W = (K * Kᴴ) * W * (K * Kᴴ) := by rw [hKK, Matrix.one_mul, Matrix.mul_one]
            _ = K * (Kᴴ * W * K) * Kᴴ := by simp only [Matrix.mul_assoc]
        have htr : (W * ((1 : Op dA dB) + (2 : ℂ) • projVec (⇑(hω.1.1.eigenvectorBasis k)))).trace =
            (μ : ℂ) * (2 + 2 * (star w ⬝ᵥ (witnessBell0 dA dB hA hB *ᵥ w))) := by
          rw [hW_from_W0, hW0_eq]
          have h1 : (K * ((μ : ℂ) • witnessBell0 dA dB hA hB) * Kᴴ *
              ((1 : Op dA dB) + (2 : ℂ) • projVec (⇑(hω.1.1.eigenvectorBasis k)))).trace =
              (μ : ℂ) * ((witnessBell0 dA dB hA hB).trace +
                2 * (witnessBell0 dA dB hA hB * projVec w).trace) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
            congr 1
            rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_smul,
              smul_eq_mul]
            congr 1
            · rw [Matrix.trace_mul_cycle, hKstarK, Matrix.one_mul]
            · congr 1
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm K]
              have hreassoc : witnessBell0 dA dB hA hB *
                  (Kᴴ * projVec (⇑(hω.1.1.eigenvectorBasis k))) * K =
                  witnessBell0 dA dB hA hB * (Kᴴ * projVec (⇑(hω.1.1.eigenvectorBasis k)) * Kᴴᴴ) := by
                rw [Matrix.conjTranspose_conjTranspose]
                simp only [Matrix.mul_assoc]
              rw [hreassoc, mul_projVec_mul_conjTranspose]
          rw [h1, witnessBell0_trace hA hB, trace_mul_projVec]
        rw [htr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hzk
        have h0 : 2 + 2 * (star w ⬝ᵥ (witnessBell0 dA dB hA hB *ᵥ w)).re = 0 :=
          (mul_eq_zero.mp hzk).resolve_left (ne_of_gt hμ_pos)
        linarith
      have hpw := (witnessBell0_quad_eq_neg_one_iff hA hB hw_unit).mp hquad_eq
      rw [hk0_eq, ← hpw]
      calc projVec (⇑(hω.1.1.eigenvectorBasis k))
          = projVec ((K * Kᴴ) *ᵥ ⇑(hω.1.1.eigenvectorBasis k)) := by rw [hKK, Matrix.one_mulVec]
        _ = projVec (K *ᵥ w) := by rw [← Matrix.mulVec_mulVec]
        _ = K * projVec w * Kᴴ := (mul_projVec_mul_conjTranspose K w).symm
    -- Therefore `ω = projVec (eigenvectorBasis k0) ∈ M_2`!
    have hω_eq : ω = projVec (⇑(hω.1.1.eigenvectorBasis k0)) := by
      conv_lhs => rw [psd_spectral_sum hω.1]
      have hterm : ∀ k : Bip dA dB,
          ((hω.1.1.eigenvalues k : ℝ) : ℂ) • projVec (⇑(hω.1.1.eigenvectorBasis k)) =
          ((hω.1.1.eigenvalues k : ℝ) : ℂ) • projVec (⇑(hω.1.1.eigenvectorBasis k0)) := fun k => by
        by_cases hk : 0 < hω.1.1.eigenvalues k
        · rw [hall_eq k hk]
        · have h0 : hω.1.1.eigenvalues k = 0 :=
            le_antisymm (not_lt.mp hk) (hω.1.eigenvalues_nonneg k)
          simp [h0]
      simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, hsum_ev, Complex.ofReal_one, one_smul]
    rw [hω_eq]
    exact hocc_M2 k0 hk0
  · -- Converse: `ω ∈ M_2 → (1 + 2ω) ∉ interior (sepConeSet)`!
    rintro ⟨U, V, hω_eq⟩ hint
    let K := matKron U.1 V.1
    have hKK : K * Kᴴ = 1 := by
      simpa [K, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (matKron_mem_unitary U V)
    have hKstarK : Kᴴ * K = 1 := by
      simpa [K, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (matKron_mem_unitary U V)
    let W : Op dA dB := K * witnessBell0 dA dB hA hB * Kᴴ
    have hW_bp : IsBlockPositive W := by
      refine ⟨?_, fun x y => ?_⟩
      · change (K * witnessBell0 dA dB hA hB * Kᴴ)ᴴ = K * witnessBell0 dA dB hA hB * Kᴴ
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (witnessBell0_isBlockPositive hA hB).1.eq, Matrix.mul_assoc]
      · have hq : star (vecKron x y) ⬝ᵥ (W *ᵥ vecKron x y) =
            star (vecKron (U.1ᴴ *ᵥ x) (V.1ᴴ *ᵥ y)) ⬝ᵥ
              (witnessBell0 dA dB hA hB *ᵥ vecKron (U.1ᴴ *ᵥ x) (V.1ᴴ *ᵥ y)) := by
          rw [← matKron_mulVec_vecKron, ← matKron_conjTranspose]
          change star (vecKron x y) ⬝ᵥ ((K * witnessBell0 dA dB hA hB * Kᴴ) *ᵥ vecKron x y) =
            star (Kᴴ *ᵥ vecKron x y) ⬝ᵥ (witnessBell0 dA dB hA hB *ᵥ (Kᴴ *ᵥ vecKron x y))
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hq]; exact (witnessBell0_isBlockPositive hA hB).2 _ _
    have hW_sep_nn : ∀ M : Op dA dB, IsSeparableCone M → 0 ≤ (W * M).trace.re := by
      rintro M ⟨k, x, y, rfl⟩
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_nonneg fun r _ => ?_
      rw [trace_mul_projVec]; exact hW_bp.2 (x r) (y r)
    have hW_tr : (W * (1 : Op dA dB)).trace.re = 2 := by
      rw [Matrix.mul_one]
      change (K * witnessBell0 dA dB hA hB * Kᴴ).trace.re = 2
      rw [Matrix.trace_mul_cycle, hKstarK, Matrix.one_mul, witnessBell0_trace hA hB]
      norm_num
    have hW_zero : (W * ((1 : Op dA dB) + (2 : ℂ) • ω)).trace.re = 0 := by
      rw [hω_eq]
      have h1 : (1 : Op dA dB) + (2 : ℂ) • (K * projVec (bell0 dA dB hA hB) * Kᴴ) =
          K * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB)) * Kᴴ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hKK, Matrix.mul_smul, Matrix.smul_mul]
      rw [h1]
      have htr : (W * (K * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB)) * Kᴴ)).trace =
          (witnessBell0 dA dB hA hB * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB))).trace := by
        change (K * witnessBell0 dA dB hA hB * Kᴴ *
          (K * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB)) * Kᴴ)).trace = _
        have hstep : K * witnessBell0 dA dB hA hB * Kᴴ *
            (K * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB)) * Kᴴ) =
            K * (witnessBell0 dA dB hA hB * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB))) * Kᴴ := by
          calc K * witnessBell0 dA dB hA hB * Kᴴ *
                (K * ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB)) * Kᴴ)
              = K * witnessBell0 dA dB hA hB * (Kᴴ * K) *
                ((1 : Op dA dB) + (2 : ℂ) • projVec (bell0 dA dB hA hB)) * Kᴴ := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hKstarK, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [hstep, Matrix.trace_mul_cycle, hKstarK, Matrix.one_mul]
      rw [htr, Matrix.mul_add, Matrix.trace_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_smul,
        witnessBell0_trace hA hB, trace_mul_projVec, smul_eq_mul, Complex.add_re,
        Complex.re_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      have hbell_unit : IsUnitVec (bell0 dA dB hA hB) := by
        unfold IsUnitVec vecNormSq
        let p00 : Bip dA dB := (⟨0, by omega⟩, ⟨0, by omega⟩)
        let p11 : Bip dA dB := (⟨1, by omega⟩, ⟨1, by omega⟩)
        have hne : p00 ≠ p11 := by intro h; have := congr_arg (fun p : Bip dA dB => p.1.val) h; norm_num [p00, p11] at this
        rw [← Finset.sum_subset (Finset.subset_univ ({p00, p11} : Finset (Bip dA dB)))]
        · rw [Finset.sum_pair hne]
          simp [bell0, p00, p11, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        · intro p _ hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          simp [bell0, p00, p11, hp.1, hp.2]
      have hq := (witnessBell0_quad_eq_neg_one_iff hA hB hbell_unit).mpr rfl
      linarith
    -- Perturb along `-ε • 1` inside the open neighborhood of `1 + 2ω` to get `-2ε ≥ 0`, contradiction!
    rw [mem_interior] at hint
    rcases hint with ⟨O, hOsub, hOopen, hmem⟩
    let X : HermOp dA dB := ⟨(1 : Op dA dB) + (2 : ℂ) • ω, h12_H⟩
    have hcont : Continuous (fun t : ℝ => X - t • (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB)) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hnhds : (fun t : ℝ => X - t • (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB)) ⁻¹' O ∈ nhds (0 : ℝ) :=
      (hOopen.preimage hcont).mem_nhds (by simpa [X] using hmem)
    rw [Metric.mem_nhds_iff] at hnhds
    rcases hnhds with ⟨ε, hε, hball⟩
    have hsep_pert : IsSeparableCone (X - (ε / 2 : ℝ) • (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB)).1 := by
      apply hOsub
      apply hball
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith)]
      linarith
    have hnn := hW_sep_nn _ hsep_pert
    have hcalc : (W * (X - (ε / 2 : ℝ) • (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB)).1).trace.re =
        (W * X.1).trace.re - (ε / 2) * (W * (1 : Op dA dB)).trace.re := by
      change (W * (X.1 - (ε / 2 : ℝ) • (1 : Op dA dB))).trace.re = _
      rw [real_smul_op, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hcalc, hW_zero, hW_tr] at hnn
    linarith

end DrumondTerraCunha
