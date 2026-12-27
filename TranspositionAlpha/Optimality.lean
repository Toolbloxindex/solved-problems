module

public import Mathlib.Analysis.Convex.Cone.Extension
public import TranspositionAlpha.MatrixAnalysis
public import TranspositionAlpha.Bipartite
public import TranspositionAlpha.Reduction

@[expose] public section

/-!
# Section 4: Hahn-Banach Optimality and Marginal Identity

This module formalizes Section 4 of the paper:
* Existence of a normalized optimizer `X = P - Q` for `β(d)` (`d ≥ 2`).
* Real Hahn-Banach extension and trace-duality Riesz representation on Hermitian matrices.
* Proposition 4.1 (`prop:hb`): optimality decomposition `H = K + I ⊗ Λ` with `‖K‖_∞ = c d`,
  `K P = c d P`, `K Q = -c d Q`, the exact minimax formula (4.2), the partial-trace marginal
  identity `Tr_1 |X^Γ| = Tr_1(H X) = 2 c d R`, and the operator Cauchy-Schwarz inequality
  `4 c^2 d R^2 ≤ Tr_1(X^2) = Tr_1(P^2 + Q^2)` (4.3).
-/

namespace TranspositionAlpha

open scoped Matrix MatrixOrder ComplexOrder Kronecker
open Matrix

section OptimizerExistence

/-- A normalized Jordan optimizer `X = P - Q` for `β(d)` as in (2.1) and Section 4. -/
structure BetaOptimizer (d : ℕ) where
  X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
  P : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
  Q : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
  R : Matrix (Fin d) (Fin d) ℂ
  hP : P.PosSemidef
  hQ : Q.PosSemidef
  hPQ : P * Q = 0
  hX_eq : X = P - Q
  hP_tr : P.trace = 1
  hQ_tr : Q.trace = 1
  hPR : partialTrace₁ P = R
  hQR : partialTrace₁ Q = R
  hopt : traceNorm (partialTranspose X) = 2 * beta d * (d : ℝ)

namespace BetaOptimizer

variable {d : ℕ} (opt : BetaOptimizer d)

lemma hX : opt.X.IsHermitian := by
  rw [opt.hX_eq]
  exact opt.hP.isHermitian.sub opt.hQ.isHermitian

lemma hQP : opt.Q * opt.P = 0 := by
  have h := congrArg Matrix.conjTranspose opt.hPQ
  rw [Matrix.conjTranspose_mul, opt.hP.isHermitian.eq, opt.hQ.isHermitian.eq,
    Matrix.conjTranspose_zero] at h
  exact h

lemma hX_tr1 : partialTrace₁ opt.X = 0 := by
  rw [opt.hX_eq, partialTrace₁_sub, opt.hPR, opt.hQR, sub_self]

lemma hR : opt.R.PosSemidef := by
  rw [← opt.hPR]
  exact partialTrace₁_posSemidef opt.hP

lemma hR_tr : opt.R.trace = 1 := by
  rw [← opt.hPR, trace_partialTrace₁, opt.hP_tr]

lemma hX_sq : opt.X * opt.X = opt.P * opt.P + opt.Q * opt.Q := by
  rw [opt.hX_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, opt.hPQ, opt.hQP,
    sub_zero, zero_sub, sub_neg_eq_add]

lemma hX_abs : absMat opt.X = opt.P + opt.Q := by
  have hadd : (opt.P + opt.Q).PosSemidef := opt.hP.add opt.hQ
  have hsq : opt.Xᴴ * opt.X = (opt.P + opt.Q)ᴴ * (opt.P + opt.Q) := by
    rw [opt.hX.eq, hadd.isHermitian.eq, opt.hX_sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      opt.hPQ, opt.hQP, add_zero, zero_add]
  calc absMat opt.X = sqrtMat (opt.Xᴴ * opt.X) := rfl
    _ = sqrtMat ((opt.P + opt.Q)ᴴ * (opt.P + opt.Q)) := by rw [hsq]
    _ = absMat (opt.P + opt.Q) := rfl
    _ = opt.P + opt.Q := absMat_of_posSemidef hadd

lemma hX_tn : traceNorm opt.X = 2 := by
  rw [traceNorm, opt.hX_abs, Matrix.trace_add, opt.hP_tr, opt.hQ_tr]
  norm_num

lemma hX_ne : opt.X ≠ 0 := by
  intro h0
  have := opt.hX_tn
  rw [h0, traceNorm_zero] at this
  norm_num at this

lemma hX_pt_herm : (partialTranspose opt.X).IsHermitian :=
  partialTranspose_isHermitian opt.hX

end BetaOptimizer

/-- Continuity of `partialTranspose` on finite matrices. -/
lemma continuous_partialTranspose {m n : Type*} :
    Continuous (partialTranspose : Matrix (m × n) (m × n) ℂ → Matrix (m × n) (m × n) ℂ) :=
  continuous_pi fun ⟨a, b⟩ => continuous_pi fun ⟨c, e⟩ =>
    (continuous_apply (a, e)).comp (continuous_apply (c, b))

/-- Continuity of `partialTrace₁` on finite matrices. -/
lemma continuous_partialTrace₁ {m n : Type*} [Fintype m] [DecidableEq m] :
    Continuous (partialTrace₁ : Matrix (m × n) (m × n) ℂ → Matrix n n ℂ) := by
  refine continuous_pi fun j => continuous_pi fun l => ?_
  have h : ∀ s : Finset m, Continuous (fun X : Matrix (m × n) (m × n) ℂ =>
      ∑ i ∈ s, X (i, j) (i, l)) := fun s =>
    Finset.induction_on s (by simpa using continuous_const) fun a s ha ih => by
      have h1 : Continuous (fun X : Matrix (m × n) (m × n) ℂ =>
          X (a, j) (a, l) + ∑ i ∈ s, X (i, j) (i, l)) :=
        continuous_add.comp (((continuous_apply (a, l)).comp (continuous_apply (a, j))).prodMk ih)
      simpa [Finset.sum_insert ha] using h1
  exact h Finset.univ

/-- Every feasible nonzero Hermitian `X` with `Tr_1 X = 0` satisfies
`‖X^Γ‖_1 ≤ d · β(d) · ‖X‖_1`. -/
lemma traceNorm_partialTranspose_le_beta {d : ℕ} (hd : 2 ≤ d)
    {X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hX : X.IsHermitian) (htr1 : partialTrace₁ X = 0) :
    traceNorm (partialTranspose X) ≤ (d : ℝ) * beta d * traceNorm X := by
  by_cases hX0 : X = 0
  · subst hX0
    simp [partialTranspose_zero, traceNorm_zero]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have htn_pos : 0 < traceNorm X :=
      lt_of_le_of_ne (traceNorm_nonneg X) (Ne.symm (mt traceNorm_eq_zero.mp hX0))
    have hbdd : BddAbove {r : ℝ | ∃ Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
        Y.IsHermitian ∧ Y ≠ 0 ∧ partialTrace₁ Y = 0 ∧
        r = traceNorm (partialTranspose Y) / ((d : ℝ) * traceNorm Y)} := by
      refine ⟨1, ?_⟩
      rintro _ ⟨Y, _, hYne, _, rfl⟩
      have hYtn_pos : 0 < traceNorm Y :=
        lt_of_le_of_ne (traceNorm_nonneg Y) (Ne.symm (mt traceNorm_eq_zero.mp hYne))
      rw [div_le_one (mul_pos hd_pos hYtn_pos)]
      calc traceNorm (partialTranspose Y)
          ≤ Real.sqrt (Fintype.card (Fin d × Fin d) : ℝ) * hsNorm (partialTranspose Y) :=
            traceNorm_le_sqrt_card_mul_hsNorm _
        _ = (d : ℝ) * hsNorm Y := by
            rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Real.sqrt_mul_self hd_pos.le,
              hsNorm_partialTranspose]
        _ ≤ (d : ℝ) * traceNorm Y :=
            mul_le_mul_of_nonneg_left (hsNorm_le_traceNorm Y) hd_pos.le
    have hmem : traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X) ≤ beta d :=
      le_csSup hbdd ⟨X, hX, hX0, htr1, rfl⟩
    have h1 := (div_le_iff₀ (mul_pos hd_pos htn_pos)).mp hmem
    linarith

/-- Nonnegativity of `beta d` for `d ≥ 2`. -/
lemma beta_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ beta d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let X₀ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    diagonal fun p => if p = (i0, i0) then (1 : ℂ) else if p = (i1, i0) then -1 else 0
  have hX₀ : X₀.IsHermitian := by
    ext a b
    simp only [X₀, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : a = b
    · subst h; simp only [↓reduceIte]; split_ifs <;> simp
    · have h' : b ≠ a := Ne.symm h; simp [h, h']
  have hX₀_ne : X₀ ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 (i0, i0)) (i0, i0)
    simp [X₀] at h
  have hX₀_tr1 : partialTrace₁ X₀ = 0 := by
    ext j l
    simp only [partialTrace₁_apply, X₀, Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hjl : j = l
    · subst hjl
      by_cases hj : j = i0
      · subst hj
        have h1 : ∀ i : Fin d,
            (if (i, i0) = (i, i0) then
              if (i, i0) = (i0, i0) then (1 : ℂ) else if (i, i0) = (i1, i0) then -1 else 0
            else 0) = (if i = i0 then (1 : ℂ) else 0) + (if i = i1 then -1 else 0) := by
          intro i
          simp only [↓reduceIte, Prod.mk.injEq, and_true]
          by_cases hi0 : i = i0
          · subst hi0; simp [hne01]
          · by_cases hi1 : i = i1
            · subst hi1; simp [hi0]
            · simp [hi0, hi1]
        rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib]
        simp
      · refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : (i, j) ≠ (i0, i0) := fun h => hj (congrArg Prod.snd h)
        have h2 : (i, j) ≠ (i1, i0) := fun h => hj (congrArg Prod.snd h)
        simp [h1, h2]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have h1 : (i, j) ≠ (i, l) := fun h => hjl (congrArg Prod.snd h)
      simp [h1]
  have hle := traceNorm_partialTranspose_le_beta hd hX₀ hX₀_tr1
  have htn_pos : 0 < traceNorm X₀ :=
    lt_of_le_of_ne (traceNorm_nonneg _) (Ne.symm (mt traceNorm_eq_zero.mp hX₀_ne))
  have hpt_nn : 0 ≤ traceNorm (partialTranspose X₀) := traceNorm_nonneg _
  nlinarith [mul_pos hd_pos htn_pos]

/-- Existence of a normalized Jordan optimizer `X = P - Q` for `β(d)` in every dimension `d ≥ 2`. -/
theorem exists_beta_optimizer {d : ℕ} (hd : 2 ≤ d) : Nonempty (BetaOptimizer d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let S : Set (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
    {X | X.IsHermitian ∧ partialTrace₁ X = 0 ∧ traceNorm X = 2}
  -- S is nonempty via diagonal matrix |0,0⟩⟨0,0| - |1,0⟩⟨1,0|
  have hS_ne : S.Nonempty := by
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    let X₀ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      diagonal fun p => if p = (i0, i0) then (1 : ℂ) else if p = (i1, i0) then -1 else 0
    have hX₀ : X₀.IsHermitian := by
      ext a b
      simp only [X₀, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : a = b
      · subst h; simp only [↓reduceIte]; split_ifs <;> simp
      · have h' : b ≠ a := Ne.symm h; simp [h, h']
    have hX₀_tr1 : partialTrace₁ X₀ = 0 := by
      ext j l
      simp only [partialTrace₁_apply, X₀, Matrix.diagonal_apply, Matrix.zero_apply]
      by_cases hjl : j = l
      · subst hjl
        by_cases hj : j = i0
        · subst hj
          have h1 : ∀ i : Fin d,
              (if (i, i0) = (i, i0) then
                if (i, i0) = (i0, i0) then (1 : ℂ) else if (i, i0) = (i1, i0) then -1 else 0
              else 0) = (if i = i0 then (1 : ℂ) else 0) + (if i = i1 then -1 else 0) := by
            intro i
            simp only [↓reduceIte, Prod.mk.injEq, and_true]
            by_cases hi0 : i = i0
            · subst hi0; simp [hne01]
            · by_cases hi1 : i = i1
              · subst hi1; simp [hi0]
              · simp [hi0, hi1]
          rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib]
          simp
        · refine Finset.sum_eq_zero fun i _ => ?_
          have h1 : (i, j) ≠ (i0, i0) := fun h => hj (congrArg Prod.snd h)
          have h2 : (i, j) ≠ (i1, i0) := fun h => hj (congrArg Prod.snd h)
          simp [h1, h2]
      · refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : (i, j) ≠ (i, l) := fun h => hjl (congrArg Prod.snd h)
        simp [h1]
    have hX₀_tn : traceNorm X₀ = 2 := by
      have habs : absMat X₀ =
          diagonal fun p => if p = (i0, i0) then (1 : ℂ) else if p = (i1, i0) then 1 else 0 := by
        let A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
          diagonal fun p => if p = (i0, i0) then (1 : ℂ) else if p = (i1, i0) then 1 else 0
        have hA_psd : A.PosSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]
          intro p; split_ifs <;> norm_num
        have hA_sq : X₀ᴴ * X₀ = Aᴴ * A := by
          rw [hX₀.eq, hA_psd.isHermitian.eq]
          simp only [A, X₀, Matrix.diagonal_mul_diagonal]
          congr 1; ext p; split_ifs <;> norm_num
        calc absMat X₀ = sqrtMat (X₀ᴴ * X₀) := rfl
          _ = sqrtMat (Aᴴ * A) := by rw [hA_sq]
          _ = absMat A := rfl
          _ = A := absMat_of_posSemidef hA_psd
      rw [traceNorm, habs, Matrix.trace_diagonal]
      have hterm : ∀ p : Fin d × Fin d,
          (if p = (i0, i0) then (1 : ℂ) else if p = (i1, i0) then 1 else 0) =
          (if p = (i0, i0) then (1 : ℂ) else 0) + (if p = (i1, i0) then 1 else 0) := by
        intro p
        by_cases hp0 : p = (i0, i0)
        · subst hp0
          have hne : (i0, i0) ≠ (i1, i0) := fun h => hne01 (congrArg Prod.fst h)
          simp [hne]
        · by_cases hp1 : p = (i1, i0)
          · subst hp1; simp [hp0]
          · simp [hp0, hp1]
      rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.add_re, Complex.one_re]
      norm_num
    exact ⟨X₀, hX₀, hX₀_tr1, hX₀_tn⟩
  -- S is closed
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ | X.IsHermitian} := by
      have hct : Continuous (Matrix.conjTranspose :
          Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
        continuous_pi fun a => continuous_pi fun b =>
          continuous_star.comp ((continuous_apply a).comp (continuous_apply b))
      exact isClosed_eq hct continuous_id
    have h2 : IsClosed {X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ | partialTrace₁ X = 0} :=
      isClosed_eq continuous_partialTrace₁ continuous_const
    have h3 : IsClosed {X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ | traceNorm X = 2} :=
      isClosed_eq continuous_traceNorm continuous_const
    exact h1.inter (h2.inter h3)
  -- S is contained in a compact product of closed balls of radius 2
  have hS_sub : S ⊆ Set.pi Set.univ fun _ =>
      Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 2 := by
    rintro X ⟨_, _, htn⟩ a _ b _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hhs : hsNorm X ≤ 2 := by rw [← htn]; exact hsNorm_le_traceNorm X
    have hent : ‖X a b‖ ^ 2 ≤ hsNorm X ^ 2 := by
      rw [hsNorm_sq]
      calc ‖X a b‖ ^ 2 ≤ ∑ c, ‖X a c‖ ^ 2 :=
            Finset.single_le_sum (f := fun c => ‖X a c‖ ^ 2) (fun _ _ => sq_nonneg _)
              (Finset.mem_univ b)
        _ ≤ ∑ r, ∑ c, ‖X r c‖ ^ 2 :=
            Finset.single_le_sum (f := fun r => ∑ c, ‖X r c‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.mem_univ a)
    nlinarith [norm_nonneg (X a b), hsNorm_nonneg X]
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
      hS_closed hS_sub
  have hobj_cont : Continuous (fun X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ =>
      traceNorm (partialTranspose X)) :=
    continuous_traceNorm.comp continuous_partialTranspose
  obtain ⟨X, hX_mem, hX_max⟩ := hS_compact.exists_isMaxOn hS_ne hobj_cont.continuousOn
  rcases hX_mem with ⟨hX, hX_tr1, hX_tn⟩
  have hopt : traceNorm (partialTranspose X) = 2 * beta d * (d : ℝ) := by
    have hle : traceNorm (partialTranspose X) ≤ 2 * beta d * (d : ℝ) := by
      have h := traceNorm_partialTranspose_le_beta hd hX hX_tr1
      rw [hX_tn] at h; linarith
    have hge : 2 * beta d * (d : ℝ) ≤ traceNorm (partialTranspose X) := by
      have hbeta_le : beta d ≤ traceNorm (partialTranspose X) / (2 * (d : ℝ)) := by
        apply csSup_le
        · rcases hS_ne with ⟨Y, hYh, hYtr1, hYtn⟩
          have hYne : Y ≠ 0 := by intro h0; rw [h0, traceNorm_zero] at hYtn; norm_num at hYtn
          exact ⟨_, Y, hYh, hYne, hYtr1, rfl⟩
        · rintro _ ⟨Y, hYh, hYne, hYtr1, rfl⟩
          have hYtn_pos : 0 < traceNorm Y :=
            lt_of_le_of_ne (traceNorm_nonneg Y) (Ne.symm (mt traceNorm_eq_zero.mp hYne))
          let t : ℝ := 2 / traceNorm Y
          have ht_pos : 0 < t := div_pos zero_lt_two hYtn_pos
          let Y' : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := (t : ℂ) • Y
          have hY'_mem : Y' ∈ S := by
            refine ⟨?_, ?_, ?_⟩
            · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
                Complex.conj_ofReal, hYh.eq]
            · rw [partialTrace₁_smul, hYtr1, smul_zero]
            · rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
              simp only [t]; field_simp [hYtn_pos.ne']
          have hmax : traceNorm (partialTranspose Y') ≤ traceNorm (partialTranspose X) :=
            hX_max hY'_mem
          simp only [Y', partialTranspose_smul, traceNorm_smul, Complex.norm_real,
            Real.norm_of_nonneg ht_pos.le] at hmax
          rw [div_le_div_iff₀ (mul_pos hd_pos hYtn_pos) (by positivity)]
          simp only [t] at hmax
          have hmul : 2 * traceNorm (partialTranspose Y) ≤
              traceNorm (partialTranspose X) * traceNorm Y := by
            have := (div_mul_eq_mul_div 2 (traceNorm Y) (traceNorm (partialTranspose Y))).symm
            rw [← this, div_le_iff₀ hYtn_pos] at hmax
            linarith
          nlinarith
      have := (le_div_iff₀ (by positivity : 0 < 2 * (d : ℝ))).mp hbeta_le
      linarith
    exact le_antisymm hle hge
  -- Jordan decomposition X = P - Q
  let P := posPartMat X
  let Q := negPartMat X
  have hP : P.PosSemidef := posPartMat_posSemidef hX
  have hQ : Q.PosSemidef := negPartMat_posSemidef hX
  have hPQ : P * Q = 0 := posPartMat_mul_negPartMat hX
  have hX_eq : X = P - Q := (posPartMat_sub_negPartMat hX).symm
  have hPR_eq_QR : partialTrace₁ P = partialTrace₁ Q := by
    have h : partialTrace₁ P - partialTrace₁ Q = 0 := by
      rw [← partialTrace₁_sub, ← hX_eq, hX_tr1]
    exact sub_eq_zero.mp h
  have htr_im0 : ∀ {M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}, M.IsHermitian → M.trace.im = 0 := by
    intro M hM
    have h1 := congrArg (fun A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ => A.trace.im) hM.eq
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_im] at h1
    linarith
  have hP_tr_re : P.trace.re = 1 := by
    have hdiff : P.trace - Q.trace = 0 := by
      rw [← Matrix.trace_sub, ← hX_eq, ← trace_partialTrace₁, hX_tr1, Matrix.trace_zero]
    have hsum : P.trace + Q.trace = 2 := by
      rw [← Matrix.trace_add, posPartMat_add_negPartMat hX]
      have hre : (absMat X).trace.re = 2 := hX_tn
      have him : (absMat X).trace.im = 0 := htr_im0 (absMat_posSemidef X).isHermitian
      exact Complex.ext (by simpa using hre) (by simpa using him)
    have hre1 := congrArg Complex.re hdiff
    have hre2 := congrArg Complex.re hsum
    simp only [Complex.sub_re, Complex.add_re, Complex.zero_re, Complex.re_ofNat] at hre1 hre2
    linarith
  have hP_tr : P.trace = 1 :=
    Complex.ext (by simpa using hP_tr_re) (by simpa using htr_im0 hP.isHermitian)
  have hQ_tr : Q.trace = 1 := by
    have hdiff : P.trace - Q.trace = 0 := by
      rw [← Matrix.trace_sub, ← hX_eq, ← trace_partialTrace₁, hX_tr1, Matrix.trace_zero]
    have : Q.trace = P.trace := (sub_eq_zero.mp hdiff).symm
    rw [this, hP_tr]
  exact ⟨⟨X, P, Q, partialTrace₁ P, hP, hQ, hPQ, hX_eq, hP_tr, hQ_tr, rfl, hPR_eq_QR.symm, hopt⟩⟩

end OptimizerExistence

section HahnBanachDuality

/-- The real vector space of Hermitian `d^2 × d^2` matrices. -/
def HermSub (d : ℕ) : Submodule ℝ (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) where
  carrier := {Y | Y.IsHermitian}
  add_mem' ha hb := ha.add hb
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' c x hx := by
    change ((c : ℝ) • x)ᴴ = (c : ℝ) • x
    have hsm : (c : ℝ) • x = (c : ℂ) • x := by ext i j; simp [Complex.real_smul]
    rw [hsm, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hx.eq]

/-- Riesz representation on `HermSub d`: every `ℝ`-linear functional `g : HermSub d →ₗ[ℝ] ℝ`
is given by `Y ↦ Re Tr(K Y)` for a Hermitian matrix `K`. -/
lemma riesz_hermSub {d : ℕ} (g : HermSub d →ₗ[ℝ] ℝ) :
    ∃ K : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      K.IsHermitian ∧ ∀ Y : HermSub d, (K * Y.1).trace.re = g Y := by
  let E_re : (Fin d × Fin d) → (Fin d × Fin d) → HermSub d := fun q p =>
    ⟨((2 : ℂ)⁻¹) • (Matrix.single q p (1 : ℂ) + Matrix.single p q (1 : ℂ)), by
      change (((2 : ℂ)⁻¹) • (Matrix.single q p (1 : ℂ) + Matrix.single p q (1 : ℂ)))ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_single, Matrix.conjTranspose_single, star_one, add_comm]
      have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [star_inv₀, Complex.star_def, map_ofNat]
      rw [h2]⟩
  let E_im : (Fin d × Fin d) → (Fin d × Fin d) → HermSub d := fun q p =>
    ⟨(Complex.I / 2 : ℂ) • (Matrix.single q p (1 : ℂ) - Matrix.single p q (1 : ℂ)), by
      change ((Complex.I / 2 : ℂ) • (Matrix.single q p (1 : ℂ) - Matrix.single p q (1 : ℂ)))ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_single, Matrix.conjTranspose_single, star_one]
      have hI : star (Complex.I / 2 : ℂ) = -(Complex.I / 2 : ℂ) := by
        rw [star_div₀, Complex.star_def, Complex.conj_I, map_ofNat]; ring
      rw [hI, neg_smul, ← smul_neg, neg_sub]⟩
  have hE_re_symm : ∀ p q, E_re p q = E_re q p := fun p q => by
    apply Subtype.ext; simp only [E_re, add_comm]
  have hE_im_skew : ∀ p q, E_im p q = -E_im q p := fun p q => by
    apply Subtype.ext
    change (Complex.I / 2 : ℂ) • (Matrix.single p q (1 : ℂ) - Matrix.single q p (1 : ℂ)) =
      -((Complex.I / 2 : ℂ) • (Matrix.single q p (1 : ℂ) - Matrix.single p q (1 : ℂ)))
    rw [← smul_neg, neg_sub]
  let K : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    Matrix.of fun p q => (g (E_re q p) : ℂ) - Complex.I * (g (E_im q p) : ℂ)
  have hK : K.IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, K, Matrix.of_apply, Complex.star_def, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    rw [hE_re_symm p q, hE_im_skew p q, map_neg, Complex.ofReal_neg]
    ring
  refine ⟨K, hK, fun Y => ?_⟩
  -- Decompose Y in HermSub d over E_re and E_im
  have hY_decomp : Y = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      ((Y.1 q p).re • E_re q p + (Y.1 q p).im • E_im q p) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp_rw [Submodule.coe_sum, Submodule.coe_add, SetLike.val_smul]
    ext a b
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, E_re, E_im, Matrix.single_apply, smul_eq_mul, Matrix.sub_apply]
    have hYba : Y.1 b a = star (Y.1 a b) := by
      have h := congrFun (congrFun Y.2.eq b) a
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hre_ba : (Y.1 b a).re = (Y.1 a b).re := by rw [hYba, Complex.star_def, Complex.conj_re]
    have him_ba : (Y.1 b a).im = -(Y.1 a b).im := by rw [hYba, Complex.star_def, Complex.conj_im]
    -- Split into the two double sums and evaluate Kronecker deltas
    have hsplit : ∀ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
        (((Y.1 q p).re : ℂ) * ((2 : ℂ)⁻¹ *
          ((if q = a ∧ p = b then (1 : ℂ) else 0) + (if p = a ∧ q = b then 1 else 0))) +
        ((Y.1 q p).im : ℂ) * (Complex.I / 2 *
          ((if q = a ∧ p = b then (1 : ℂ) else 0) - (if p = a ∧ q = b then 1 else 0)))) =
        (if p = b then ((Y.1 a b).re : ℂ) * (2 : ℂ)⁻¹ + ((Y.1 a b).im : ℂ) * (Complex.I / 2) else 0) +
        (if p = a then ((Y.1 b a).re : ℂ) * (2 : ℂ)⁻¹ - ((Y.1 b a).im : ℂ) * (Complex.I / 2) else 0) := by
      intro p
      have hterm : ∀ q : Fin d × Fin d,
          (((Y.1 q p).re : ℂ) * ((2 : ℂ)⁻¹ *
            ((if q = a ∧ p = b then (1 : ℂ) else 0) + (if p = a ∧ q = b then 1 else 0))) +
          ((Y.1 q p).im : ℂ) * (Complex.I / 2 *
            ((if q = a ∧ p = b then (1 : ℂ) else 0) - (if p = a ∧ q = b then 1 else 0)))) =
          (if q = a then if p = b then ((Y.1 a b).re : ℂ) * (2 : ℂ)⁻¹ + ((Y.1 a b).im : ℂ) * (Complex.I / 2) else 0 else 0) +
          (if q = b then if p = a then ((Y.1 b a).re : ℂ) * (2 : ℂ)⁻¹ - ((Y.1 b a).im : ℂ) * (Complex.I / 2) else 0 else 0) := by
        intro q
        have h1 : ∀ (c₁ c₂ : ℂ),
            c₁ * ((2 : ℂ)⁻¹ * ((if q = a ∧ p = b then (1 : ℂ) else 0) + (if p = a ∧ q = b then 1 else 0))) +
            c₂ * (Complex.I / 2 * ((if q = a ∧ p = b then (1 : ℂ) else 0) - (if p = a ∧ q = b then 1 else 0))) =
            (if q = a ∧ p = b then c₁ * (2 : ℂ)⁻¹ + c₂ * (Complex.I / 2) else 0) +
            (if p = a ∧ q = b then c₁ * (2 : ℂ)⁻¹ - c₂ * (Complex.I / 2) else 0) := by
          intro c₁ c₂
          split_ifs <;> ring
        rw [h1]
        congr 1
        · by_cases hqa : q = a
          · subst hqa; by_cases hpb : p = b
            · subst hpb; simp
            · simp [hpb]
          · simp [hqa]
        · by_cases hqb : q = b
          · subst hqb; by_cases hpa : p = a
            · subst hpa; simp
            · simp [hpa]
          · simp [hqb]
      rw [Finset.sum_congr rfl fun q _ => hterm q, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      simp
    rw [Finset.sum_congr rfl fun p _ => hsplit p, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, hre_ba, him_ba, Complex.ofReal_neg]
    have hz : Y.1 a b = ((Y.1 a b).re : ℂ) + ((Y.1 a b).im : ℂ) * Complex.I :=
      (Complex.re_add_im (Y.1 a b)).symm
    conv_lhs => rw [hz]
    ring
  conv_rhs => rw [hY_decomp]
  simp only [map_sum, map_add, map_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, K, Matrix.of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub,
    mul_zero]
  ring

/-- Annihilator characterization: a Hermitian matrix `D` whose trace inner product vanishes
against every trace-1-annihilating Hermitian matrix has the form `I ⊗ Λ` with `Λ` Hermitian. -/
lemma eq_one_kronecker_of_orth_ker_partialTrace₁ {d : ℕ} (hd : 1 ≤ d)
    {D : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hD : D.IsHermitian)
    (horth : ∀ Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      Y.IsHermitian → partialTrace₁ Y = 0 → (D * Y).trace.re = 0) :
    ∃ Λ : Matrix (Fin d) (Fin d) ℂ,
      Λ.IsHermitian ∧ D = (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let Λ : Matrix (Fin d) (Fin d) ℂ := (((d : ℝ)⁻¹ : ℝ) : ℂ) • partialTrace₁ D
  have hΛ : Λ.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (partialTrace₁_isHermitian hD).eq]
  let M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := D - (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ
  have h1Λ_h : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hΛ.eq]
  have hM_h : M.IsHermitian := hD.sub h1Λ_h
  have hM_tr1 : partialTrace₁ M = 0 := by
    rw [partialTrace₁_sub, partialTrace₁_kronecker, Matrix.trace_one, Fintype.card_fin]
    simp only [Λ, smul_smul]
    have hfac : (d : ℂ) * (((d : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
      have h : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hd_pos.ne'
      exact_mod_cast h
    rw [hfac, one_smul, sub_self]
  have hDM : (D * M).trace.re = 0 := horth M hM_h hM_tr1
  have h1ΛM : (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ) * M).trace = 0 := by
    rw [← trace_partialTrace₁, partialTrace₁_kronecker_one_mul, hM_tr1, Matrix.mul_zero,
      Matrix.trace_zero]
  have hMM : (M * M).trace.re = 0 := by
    have h1 : M * M = D * M - ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ) * M := Matrix.sub_mul _ _ _
    rw [h1, Matrix.trace_sub, Complex.sub_re, hDM, h1ΛM, Complex.zero_re, sub_self]
  have hhs0 : hsNorm M ^ 2 = 0 := by
    have htr_hs : hsNorm M ^ 2 = (Mᴴ * M).trace.re := by
      rw [hsNorm_sq]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [htr_hs, hM_h.eq, hMM]
  have hM0 : M = 0 := hsNorm_eq_zero.mp (sq_eq_zero_iff.mp hhs0)
  exact ⟨Λ, hΛ, sub_eq_zero.mp hM0⟩

/-- **General Hahn-Banach separation lemma for Section 4**: if `H₀` is Hermitian and
`Re Tr(H₀ Y) ≤ M ‖Y‖_1` for all Hermitian `Y` with `Tr_1 Y = 0` (`M ≥ 0`), then there exist
Hermitian `K` and `Λ` with `‖K‖_∞ ≤ M` and `H₀ = K + I ⊗ Λ`. -/
theorem exists_hahn_banach_decomposition {d : ℕ} (hd : 1 ≤ d)
    {H₀ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hH₀ : H₀.IsHermitian)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      Y.IsHermitian → partialTrace₁ Y = 0 → (H₀ * Y).trace.re ≤ M * traceNorm Y) :
    ∃ (K : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (Λ : Matrix (Fin d) (Fin d) ℂ),
      K.IsHermitian ∧ Λ.IsHermitian ∧ opNorm K ≤ M ∧
      H₀ = K + (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ := by
  let V₀ : Submodule ℝ (HermSub d) :=
    { carrier := {Y | partialTrace₁ Y.1 = 0}
      add_mem' := fun ha hb => by change partialTrace₁ (_ + _) = 0; rw [partialTrace₁_add, ha, hb, add_zero]
      zero_mem' := by change partialTrace₁ 0 = 0; exact partialTrace₁_zero
      smul_mem' := fun c Y hY => by
        change partialTrace₁ ((c : ℝ) • Y.1) = 0
        have hsm : ((c : ℝ) • Y.1) = (c : ℂ) • Y.1 := by ext i j; simp [Complex.real_smul]
        rw [hsm, partialTrace₁_smul, hY, smul_zero] }
  let f : HermSub d →ₗ.[ℝ] ℝ :=
    { domain := V₀
      toFun :=
        { toFun := fun Y => (H₀ * Y.1.1).trace.re
          map_add' := fun X Y => by
            change (H₀ * (X.1.1 + Y.1.1)).trace.re = _
            rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
          map_smul' := fun c Y => by
            change (H₀ * ((c : ℝ) • Y.1.1)).trace.re = c * _
            have hsm : ((c : ℝ) • Y.1.1) = (c : ℂ) • Y.1.1 := by ext i j; simp [Complex.real_smul]
            rw [hsm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] } }
  let N : HermSub d → ℝ := fun Y => M * traceNorm Y.1
  have hN_hom : ∀ c : ℝ, 0 < c → ∀ Y : HermSub d, N (c • Y) = c * N Y := by
    intro c hc Y
    have hsm : ((c • Y).1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = (c : ℂ) • Y.1 := by
      ext i j; simp [Complex.real_smul]
    simp only [N, hsm, traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    ring
  have hN_add : ∀ X Y : HermSub d, N (X + Y) ≤ N X + N Y := by
    intro X Y
    simp only [N]
    calc M * traceNorm (X.1 + Y.1) ≤ M * (traceNorm X.1 + traceNorm Y.1) :=
          mul_le_mul_of_nonneg_left (traceNorm_add_le X.1 Y.1) hM
      _ = M * traceNorm X.1 + M * traceNorm Y.1 := by ring
  have hf_le : ∀ Y : f.domain, f Y ≤ N Y.1 := fun Y => hbound Y.1.1 Y.1.2 Y.2
  obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear f N hN_hom hN_add hf_le
  obtain ⟨K, hK, hK_rep⟩ := riesz_hermSub g
  -- Show opNorm K ≤ M by testing K on its own eigenprojectors ±|v_i⟩⟨v_i|
  have hK_op : opNorm K ≤ M := by
    rw [opNorm_of_isHermitian hK, pi_norm_le_iff_of_nonneg hM]
    intro i
    let v : Fin d × Fin d → ℂ := (hK.eigenvectorBasis i).ofLp
    have hv_norm : vecNorm v = 1 := hK.eigenvectorBasis.orthonormal.1 i
    have hKv : K *ᵥ v = (hK.eigenvalues i : ℂ) • v := by
      simpa [v] using hK.mulVec_eigenvectorBasis i
    have htr_pure : (K * pureState v).trace = (hK.eigenvalues i : ℂ) := by
      have h1 : (K * pureState v).trace = star v ⬝ᵥ (K *ᵥ v) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState, ketBra, vecMulVec_apply,
          dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1, hKv, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_vecNorm_sq, hv_norm,
        one_pow, Complex.ofReal_one, mul_one]
    have hle1 : hK.eigenvalues i ≤ M := by
      have h := hg_le ⟨pureState v, (pureState_posSemidef v).isHermitian⟩
      rw [← hK_rep] at h
      simp only [N, traceNorm_pureState, hv_norm, one_pow, mul_one, htr_pure, Complex.ofReal_re] at h
      exact h
    have hle2 : -hK.eigenvalues i ≤ M := by
      have h := hg_le ⟨-pureState v, (pureState_posSemidef v).isHermitian.neg⟩
      rw [← hK_rep] at h
      simp only [N, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, traceNorm_neg,
        traceNorm_pureState, hv_norm, one_pow, mul_one, htr_pure, Complex.ofReal_re] at h
      exact h
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, hle1⟩
  -- Show H₀ - K annihilates V₀, hence equals I ⊗ Λ for Hermitian Λ
  have horth : ∀ Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      Y.IsHermitian → partialTrace₁ Y = 0 → ((H₀ - K) * Y).trace.re = 0 := by
    intro Y hY hYtr1
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    have h1 := hg_ext ⟨⟨Y, hY⟩, hYtr1⟩
    rw [← hK_rep] at h1
    change (K * Y).trace.re = (H₀ * Y).trace.re at h1
    linarith
  obtain ⟨Λ, hΛ, hD_eq⟩ := eq_one_kronecker_of_orth_ker_partialTrace₁ hd (hH₀.sub hK) horth
  exact ⟨K, Λ, hK, hΛ, hK_op, eq_add_of_sub_eq' hD_eq⟩

end HahnBanachDuality

section Proposition41

/-- **Proposition 4.1 (`prop:hb`), part 1 (Eq. 4.1)**: At any optimizer `X = P - Q` of `β(d)`
with `W = sgn(X^Γ)` and `H = W^Γ`, there exist Hermitian `K` and `Λ` such that
`‖K‖_∞ = β(d) d`, `H = K + I ⊗ Λ`, `K P = (β(d) d) P`, and `K Q = -(β(d) d) Q`. -/
theorem hahn_banach_optimality {d : ℕ} (hd : 2 ≤ d) (opt : BetaOptimizer d) :
    let W := sgnMat (partialTranspose opt.X)
    let H := partialTranspose W
    ∃ (K : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (Λ : Matrix (Fin d) (Fin d) ℂ),
      K.IsHermitian ∧ Λ.IsHermitian ∧
      opNorm K = beta d * (d : ℝ) ∧
      H = K + (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ ∧
      K * opt.P = ((beta d * (d : ℝ) : ℝ) : ℂ) • opt.P ∧
      K * opt.Q = -(((beta d * (d : ℝ) : ℝ) : ℂ) • opt.Q) := by
  intro W H
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hbeta_nn : 0 ≤ beta d := beta_nonneg hd
  have hW_h : W.IsHermitian := sgnMat_isHermitian opt.hX_pt_herm
  have hW_op : opNorm W ≤ 1 := sgnMat_opNorm_le_one opt.hX_pt_herm
  have hH_h : H.IsHermitian := partialTranspose_isHermitian hW_h
  have hbound : ∀ Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      Y.IsHermitian → partialTrace₁ Y = 0 →
      (H * Y).trace.re ≤ (beta d * (d : ℝ)) * traceNorm Y := by
    intro Y hY hYtr1
    calc (H * Y).trace.re
        = (W * partialTranspose Y).trace.re := by rw [trace_partialTranspose_mul]
      _ ≤ ‖(W * partialTranspose Y).trace‖ := Complex.re_le_norm _
      _ ≤ opNorm W * traceNorm (partialTranspose Y) := norm_trace_mul_le _ _
      _ ≤ 1 * traceNorm (partialTranspose Y) :=
            mul_le_mul_of_nonneg_right hW_op (traceNorm_nonneg _)
      _ = traceNorm (partialTranspose Y) := one_mul _
      _ ≤ (d : ℝ) * beta d * traceNorm Y := traceNorm_partialTranspose_le_beta hd hY hYtr1
      _ = (beta d * (d : ℝ)) * traceNorm Y := by ring
  obtain ⟨K, Λ, hK, hΛ, hK_op_le, hH_eq⟩ :=
    exists_hahn_banach_decomposition hd1 hH_h (mul_nonneg hbeta_nn hd_pos.le) hbound
  -- Evaluate Tr(K (P - Q)) = Tr(H X) = Tr(W X^Γ) = 2 β(d) d
  have hKX_tr : (K * opt.X).trace.re = 2 * beta d * (d : ℝ) := by
    have h1ΛX : (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ) * opt.X).trace = 0 := by
      rw [← trace_partialTrace₁, partialTrace₁_kronecker_one_mul, opt.hX_tr1, Matrix.mul_zero,
        Matrix.trace_zero]
    have hHX : (H * opt.X).trace.re = 2 * beta d * (d : ℝ) := by
      rw [trace_partialTranspose_mul]
      change (sgnMat (partialTranspose opt.X) * partialTranspose opt.X).trace.re = _
      rw [sgnMat_mul_self_eq_absMat opt.hX_pt_herm]
      exact opt.hopt
    rw [hH_eq, Matrix.add_mul, Matrix.trace_add, Complex.add_re, h1ΛX, Complex.zero_re,
      add_zero] at hHX
    exact hHX
  have hP_tn : traceNorm opt.P = 1 := by
    rw [traceNorm_of_posSemidef opt.hP, opt.hP_tr, Complex.one_re]
  have hQ_tn : traceNorm opt.Q = 1 := by
    rw [traceNorm_of_posSemidef opt.hQ, opt.hQ_tr, Complex.one_re]
  have hKP_le : (K * opt.P).trace.re ≤ beta d * (d : ℝ) := by
    calc (K * opt.P).trace.re ≤ ‖(K * opt.P).trace‖ := Complex.re_le_norm _
      _ ≤ opNorm K * traceNorm opt.P := norm_trace_mul_le _ _
      _ = opNorm K := by rw [hP_tn, mul_one]
      _ ≤ beta d * (d : ℝ) := hK_op_le
  have hKQ_ge : -(beta d * (d : ℝ)) ≤ (K * opt.Q).trace.re := by
    have h : -(K * opt.Q).trace.re ≤ beta d * (d : ℝ) := by
      calc -(K * opt.Q).trace.re = (-(K * opt.Q).trace).re := rfl
        _ ≤ ‖-(K * opt.Q).trace‖ := Complex.re_le_norm _
        _ = ‖(K * opt.Q).trace‖ := norm_neg _
        _ ≤ opNorm K * traceNorm opt.Q := norm_trace_mul_le _ _
        _ = opNorm K := by rw [hQ_tn, mul_one]
        _ ≤ beta d * (d : ℝ) := hK_op_le
    linarith
  have hKP_sub_KQ : (K * opt.P).trace.re - (K * opt.Q).trace.re = 2 * beta d * (d : ℝ) := by
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, ← opt.hX_eq, hKX_tr]
  have hKP_tr : (K * opt.P).trace.re = beta d * (d : ℝ) := by linarith
  have hKQ_tr : (K * opt.Q).trace.re = -(beta d * (d : ℝ)) := by linarith
  have hK_op_eq : opNorm K = beta d * (d : ℝ) := by
    refine le_antisymm hK_op_le ?_
    calc beta d * (d : ℝ) = (K * opt.P).trace.re := hKP_tr.symm
      _ ≤ ‖(K * opt.P).trace‖ := Complex.re_le_norm _
      _ ≤ opNorm K * traceNorm opt.P := norm_trace_mul_le _ _
      _ = opNorm K := by rw [hP_tn, mul_one]
  -- Deduce K P = (c d) P and K Q = -(c d) Q via PSD vanishing
  have hK_bounds := (opNorm_le_iff_of_isHermitian hK (mul_nonneg hbeta_nn hd_pos.le)).mp hK_op_le
  have hA_psd : (((beta d * (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - K).PosSemidef :=
    Matrix.le_iff.mp hK_bounds.2
  have hB_psd : (((beta d * (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + K).PosSemidef := by
    have h := Matrix.le_iff.mp hK_bounds.1
    rw [sub_neg_eq_add, add_comm] at h
    exact h
  have hAP0 : ((((beta d * (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - K) * opt.P) = 0 := by
    refine posSemidef_mul_eq_zero_of_trace_re_eq_zero hA_psd opt.hP ?_
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, opt.hP_tr, mul_one, Complex.sub_re, Complex.ofReal_re, hKP_tr, sub_self]
  have hBQ0 : ((((beta d * (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + K) * opt.Q) = 0 := by
    refine posSemidef_mul_eq_zero_of_trace_re_eq_zero hB_psd opt.hQ ?_
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, opt.hQ_tr, mul_one, Complex.add_re, Complex.ofReal_re, hKQ_tr, add_neg_cancel]
  have hKP : K * opt.P = ((beta d * (d : ℝ) : ℝ) : ℂ) • opt.P := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at hAP0
    exact hAP0.symm
  have hKQ : K * opt.Q = -(((beta d * (d : ℝ) : ℝ) : ℂ) • opt.Q) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, add_eq_zero_iff_eq_neg'] at hBQ0
    exact hBQ0
  exact ⟨K, Λ, hK, hΛ, hK_op_eq, hH_eq, hKP, hKQ⟩

/-- **Proposition 4.1 (`prop:hb`), part 2 (Eq. 4.2, Minimax Identity)**:
`β(d) = d⁻¹ max_{W' = (W')*, ‖W'‖_∞ ≤ 1} min_{Λ' = (Λ')*} ‖(W')^Γ - I ⊗ Λ'‖_∞`
with both the outer maximum and inner minimum attained. -/
theorem beta_minimax_identity {d : ℕ} (hd : 2 ≤ d) :
    let innerMin : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ → ℝ := fun W' =>
      sInf {u : ℝ | ∃ Λ' : Matrix (Fin d) (Fin d) ℂ,
        Λ'.IsHermitian ∧ u = opNorm (partialTranspose W' - (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ')}
    beta d = (d : ℝ)⁻¹ * sSup {v : ℝ | ∃ W' : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      W'.IsHermitian ∧ opNorm W' ≤ 1 ∧ v = innerMin W'} ∧
    (∃ W : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      W.IsHermitian ∧ opNorm W ≤ 1 ∧ innerMin W = beta d * (d : ℝ) ∧
      ∃ Λ : Matrix (Fin d) (Fin d) ℂ,
        Λ.IsHermitian ∧ opNorm (partialTranspose W - (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ) =
          beta d * (d : ℝ)) := by
  intro innerMin
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hbeta_nn : 0 ≤ beta d := beta_nonneg hd
  obtain ⟨opt⟩ := exists_beta_optimizer hd
  -- Step 1: For every Hermitian contraction W', innerMin W' ≤ β(d) * d
  have hinner_le : ∀ W' : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      W'.IsHermitian → opNorm W' ≤ 1 → innerMin W' ≤ beta d * (d : ℝ) := by
    intro W' hW' hW'_op
    have hH'_h : (partialTranspose W').IsHermitian := partialTranspose_isHermitian hW'
    have hbound : ∀ Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
        Y.IsHermitian → partialTrace₁ Y = 0 →
        (partialTranspose W' * Y).trace.re ≤ (beta d * (d : ℝ)) * traceNorm Y := by
      intro Y hY hYtr1
      calc (partialTranspose W' * Y).trace.re
          = (W' * partialTranspose Y).trace.re := by rw [trace_partialTranspose_mul]
        _ ≤ ‖(W' * partialTranspose Y).trace‖ := Complex.re_le_norm _
        _ ≤ opNorm W' * traceNorm (partialTranspose Y) := norm_trace_mul_le _ _
        _ ≤ 1 * traceNorm (partialTranspose Y) :=
              mul_le_mul_of_nonneg_right hW'_op (traceNorm_nonneg _)
        _ = traceNorm (partialTranspose Y) := one_mul _
        _ ≤ (d : ℝ) * beta d * traceNorm Y := traceNorm_partialTranspose_le_beta hd hY hYtr1
        _ = (beta d * (d : ℝ)) * traceNorm Y := by ring
    obtain ⟨K', Λ', _, hΛ', hK'_op, hEq⟩ :=
      exists_hahn_banach_decomposition hd1 hH'_h (mul_nonneg hbeta_nn hd_pos.le) hbound
    have hsub_eq : partialTranspose W' - (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ' = K' :=
      sub_eq_of_eq_add hEq
    have hbdd : BddBelow {u : ℝ | ∃ Λ' : Matrix (Fin d) (Fin d) ℂ,
        Λ'.IsHermitian ∧ u = opNorm (partialTranspose W' - (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ')} :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact opNorm_nonneg _⟩
    calc innerMin W'
        ≤ opNorm (partialTranspose W' - (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ') :=
          csInf_le hbdd ⟨Λ', hΛ', rfl⟩
      _ = opNorm K' := by rw [hsub_eq]
      _ ≤ beta d * (d : ℝ) := hK'_op
  -- Step 2: At W = sgn(X^Γ), innerMin W = β(d) * d and Λ attains it
  let W := sgnMat (partialTranspose opt.X)
  have hW_h : W.IsHermitian := sgnMat_isHermitian opt.hX_pt_herm
  have hW_op : opNorm W ≤ 1 := sgnMat_opNorm_le_one opt.hX_pt_herm
  obtain ⟨K, Λ, _, hΛ, hK_op, hH_eq, _, _⟩ := hahn_banach_optimality hd opt
  have hW_att : opNorm (partialTranspose W - (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ) =
      beta d * (d : ℝ) := by
    rw [sub_eq_of_eq_add hH_eq, hK_op]
  have hW_ge : beta d * (d : ℝ) ≤ innerMin W := by
    apply le_csInf
    · exact ⟨_, Λ, hΛ, rfl⟩
    · rintro _ ⟨Λ', _, rfl⟩
      have h1Λ'X : (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ') * opt.X).trace = 0 := by
        rw [← trace_partialTrace₁, partialTrace₁_kronecker_one_mul, opt.hX_tr1, Matrix.mul_zero,
          Matrix.trace_zero]
      have htr : ((partialTranspose W - (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ') * opt.X).trace.re =
          2 * beta d * (d : ℝ) := by
        rw [Matrix.sub_mul, Matrix.trace_sub, h1Λ'X, sub_zero, trace_partialTranspose_mul]
        change (sgnMat (partialTranspose opt.X) * partialTranspose opt.X).trace.re = _
        rw [sgnMat_mul_self_eq_absMat opt.hX_pt_herm]
        exact opt.hopt
      have hle : 2 * beta d * (d : ℝ) ≤
          opNorm (partialTranspose W - (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ') * 2 := by
        rw [← htr, ← opt.hX_tn]
        exact (Complex.re_le_norm _).trans (norm_trace_mul_le _ _)
      linarith
  have hW_inner : innerMin W = beta d * (d : ℝ) :=
    le_antisymm (hinner_le W hW_h hW_op) hW_ge
  have hsSup_eq : sSup {v : ℝ | ∃ W' : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      W'.IsHermitian ∧ opNorm W' ≤ 1 ∧ v = innerMin W'} = beta d * (d : ℝ) := by
    refine le_antisymm ?_ ?_
    · apply csSup_le
      · exact ⟨_, W, hW_h, hW_op, rfl⟩
      · rintro _ ⟨W', hW', hW'_op, rfl⟩
        exact hinner_le W' hW' hW'_op
    · rw [← hW_inner]
      refine le_csSup ⟨beta d * (d : ℝ), ?_⟩ ⟨W, hW_h, hW_op, rfl⟩
      rintro _ ⟨W', hW', hW'_op, rfl⟩
      exact hinner_le W' hW' hW'_op
  refine ⟨?_, ⟨W, hW_h, hW_op, hW_inner, Λ, hΛ, hW_att⟩⟩
  rw [hsSup_eq]
  field_simp [hd_pos.ne']

/-- **Proposition 4.1 (`prop:hb`), part 3 (Eq. 4.3, Marginal Identity and Operator Cauchy-Schwarz)**:
At any optimizer `X = P - Q` of `β(d)` with `R = Tr_1 P = Tr_1 Q`, `W = sgn(X^Γ)`, and `H = W^Γ`:
1. `Tr_1 |X^Γ| = Tr_1(H X) = (2 β(d) d) R`,
2. `(4 β(d)^2 d) R^2 ≤ Tr_1(X^2) = Tr_1(P^2 + Q^2)`. -/
theorem marginal_identity_and_cauchy_schwarz {d : ℕ} (hd : 2 ≤ d) (opt : BetaOptimizer d) :
    let W := sgnMat (partialTranspose opt.X)
    let H := partialTranspose W
    partialTrace₁ (absMat (partialTranspose opt.X)) = partialTrace₁ (H * opt.X) ∧
    partialTrace₁ (H * opt.X) = ((2 * beta d * (d : ℝ) : ℝ) : ℂ) • opt.R ∧
    ((4 * beta d ^ 2 * (d : ℝ) : ℝ) : ℂ) • (opt.R * opt.R) ≤ partialTrace₁ (opt.X * opt.X) ∧
    partialTrace₁ (opt.X * opt.X) = partialTrace₁ (opt.P * opt.P + opt.Q * opt.Q) := by
  intro W H
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨K, Λ, _, _, _, hH_eq, hKP, hKQ⟩ := hahn_banach_optimality hd opt
  have h1 : partialTrace₁ (absMat (partialTranspose opt.X)) = partialTrace₁ (H * opt.X) := by
    rw [← sgnMat_mul_self_eq_absMat opt.hX_pt_herm]
    exact (partialTrace₁_partialTranspose_mul W opt.X).symm
  have h2 : partialTrace₁ (H * opt.X) = ((2 * beta d * (d : ℝ) : ℝ) : ℂ) • opt.R := by
    have h1ΛX : partialTrace₁ (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ) * opt.X) = 0 := by
      rw [partialTrace₁_kronecker_one_mul, opt.hX_tr1, Matrix.mul_zero]
    have hKX : K * opt.X = ((beta d * (d : ℝ) : ℝ) : ℂ) • (opt.P + opt.Q) := by
      rw [opt.hX_eq, Matrix.mul_sub, hKP, hKQ, sub_neg_eq_add, smul_add]
    change partialTrace₁ (partialTranspose W * opt.X) = _
    rw [hH_eq, Matrix.add_mul, partialTrace₁_add, h1ΛX, add_zero, hKX, partialTrace₁_smul,
      partialTrace₁_add, opt.hPR, opt.hQR, ← two_smul ℂ opt.R, smul_smul]
    congr 1; push_cast; ring
  have h3 : ((4 * beta d ^ 2 * (d : ℝ) : ℝ) : ℂ) • (opt.R * opt.R) ≤
      partialTrace₁ (opt.X * opt.X) := by
    let Y := absMat (partialTranspose opt.X)
    have hY_h : Y.IsHermitian := (absMat_posSemidef _).isHermitian
    have hcs := partialTrace₁_sq_le_card_smul_partialTrace₁_mul_self hY_h
    rw [Fintype.card_fin] at hcs
    have hY_tr1 : partialTrace₁ Y = ((2 * beta d * (d : ℝ) : ℝ) : ℂ) • opt.R := by
      rw [h1, h2]
    have hY_sq : partialTrace₁ (Y * Y) = partialTrace₁ (opt.X * opt.X) := by
      have hYY : Y * Y = partialTranspose opt.X * partialTranspose opt.X := by
        simp only [Y]
        rw [absMat_mul_self, opt.hX_pt_herm.eq]
      rw [hYY, partialTrace₁_partialTranspose_sq]
    rw [hY_tr1, hY_sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hcs
    -- Divide the Loewner inequality by d > 0
    have hpsd := Matrix.le_iff.mp hcs
    have hd_inv_nn : (0 : ℂ) ≤ (((d : ℝ)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast inv_nonneg.mpr hd_pos.le
    have hscaled := hpsd.smul hd_inv_nn
    rw [smul_sub, smul_smul, smul_smul] at hscaled
    have hfac1 : (((d : ℝ)⁻¹ : ℝ) : ℂ) * ((d : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hd_pos.ne', Complex.ofReal_one]
    have hfac2 : (((d : ℝ)⁻¹ : ℝ) : ℂ) *
        (((2 * beta d * (d : ℝ) : ℝ) : ℂ) * ((2 * beta d * (d : ℝ) : ℝ) : ℂ)) =
        ((4 * beta d ^ 2 * (d : ℝ) : ℝ) : ℂ) := by
      push_cast; field_simp [show (d : ℂ) ≠ 0 by exact_mod_cast hd_pos.ne']; ring
    rw [hfac1, one_smul, hfac2] at hscaled
    exact Matrix.le_iff.mpr hscaled
  have h4 : partialTrace₁ (opt.X * opt.X) = partialTrace₁ (opt.P * opt.P + opt.Q * opt.Q) := by
    rw [opt.hX_sq]
  exact ⟨h1, h2, h3, h4⟩

end Proposition41

end TranspositionAlpha
