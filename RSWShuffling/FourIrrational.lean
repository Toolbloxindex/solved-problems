module

public import RSWShuffling.FourAltDisc
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# Theorem 4: Symmetric-Pair Discriminant, Divisor Criterion, and Density-One Irrationality

This file proves Theorem 4 (`thm:density`) of Reiner-Saliola-Welker for the size-four family
`lambda = (4, 2^k, 1^m)` (`k >= 1`, `m >= 0`, `n = 4 + 2k + m`):
1. Reversal-odd projector `projRevOddU` on `U ⊂ V^+`, four-edge contrast criterion
   `projU_eq_zero_of_contrast4_zero`, and pair-space gap monomials `pM3`.
2. Rank-two Gram-weight reduction in `(X_sym, Y_sym)` on reversal-odd `U`, yielding the
   symmetric discriminant `F_fourSym n k = (15(n - 4) + 10k(n - 3))^2 + 96 k^2 (n + 3)(n - 2)`
   (`eq:S1`) and proving that integral spectrum forces `IsSquare (F_fourSym n k)`.
3. Exact divisor-pair parametrization `four_sym_divisor_criterion_iff` (`eq:S3`) with
   `C_four n = 5400 (n - 4)^2 (n + 3) (n - 2)`.
4. Explicit elementary `O(N (1 + log N)^15)` upper bound
   `((fourIntegralPairs N).card : ℝ) <= 48 * (N + 3) * (1 + log (N + 3))^15`
   and density-one irrationality limit `theorem_4_four_density_one`.
-/

namespace RSWShuffling

open scoped BigOperators

/-! ## Section 1: Reversal-Odd Projector on `U ⊂ V^+`, Four-Edge Contrast Criterion, and `pM3` -/

section PairOddTools

/-- Reversal operator on the symmetric pair space `V^+`. -/
noncomputable def revPair (n : ℕ) : PairVec n →ₗ[ℝ] PairVec n :=
  rhoPair n 1 (by norm_num) (revPerm n)

lemma revPair_apply {n : ℕ} (f : PairVec n) (p : PairIdx n) :
    revPair n f p = f ⟨(revPerm n p.1.2, revPerm n p.1.1), (revPerm_lt_iff _ _).mpr p.2⟩ := by
  change pairExt 1 f ((revPerm n)⁻¹ p.1.1) ((revPerm n)⁻¹ p.1.2) = _
  rw [revPerm_inv, pairExt_gt 1 f ((revPerm_lt_iff _ _).mpr p.2), one_mul]

lemma revPair_involutive {n : ℕ} (f : PairVec n) : revPair n (revPair n f) = f := by
  have h : revPair n (revPair n f) = (rhoPair n 1 (by norm_num) (revPerm n * revPerm n)) f := by
    rw [map_mul]; rfl
  rw [h, revPerm_mul_self, map_one]; rfl

lemma revPair_symm {n : ℕ} (u v : PairVec n) :
    vecDot (revPair n u) v = vecDot u (revPair n v) := by
  change pairDot (rhoPair n 1 (by norm_num) (revPerm n) u) v =
    pairDot u (rhoPair n 1 (by norm_num) (revPerm n) v)
  rw [pairDot_rhoPair_adj, revPerm_inv]

/-- Reversal-odd symmetrization `(1/2)(I - R)` on `V^+`. -/
noncomputable def revOddPair (n : ℕ) : PairVec n →ₗ[ℝ] PairVec n :=
  (1 / 2 : ℝ) • (LinearMap.id - revPair n)

lemma revOddPair_apply {n : ℕ} (f : PairVec n) (p : PairIdx n) :
    revOddPair n f p =
      (1 / 2 : ℝ) * (f p - f ⟨(revPerm n p.1.2, revPerm n p.1.1), (revPerm_lt_iff _ _).mpr p.2⟩) := by
  simp only [revOddPair, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, revPair_apply]

lemma revOddPair_symm {n : ℕ} (u v : PairVec n) :
    vecDot (revOddPair n u) v = vecDot u (revOddPair n v) := by
  simp only [revOddPair, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    vecDot_smul_left, vecDot_smul_right, vecDot_sub_left, vecDot_sub_right, revPair_symm]

lemma revOddPair_idem {n : ℕ} (f : PairVec n) : revOddPair n (revOddPair n f) = revOddPair n f := by
  simp only [revOddPair, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_sub, revPair_involutive]
  funext p; simp; ring

lemma revOddPair_comm_projU {n : ℕ} (hn : 3 ≤ n) (f : PairVec n) :
    projU n (revOddPair n f) = revOddPair n (projU n f) := by
  simp only [revOddPair, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_sub, revPair, projU_comm_rhoPair hn]

/-- Orthogonal projector onto the reversal-odd subspace of `U ⊂ V^+`. -/
noncomputable def projRevOddU (n : ℕ) : PairVec n →ₗ[ℝ] PairVec n :=
  (projU n).comp (revOddPair n)

lemma projRevOddU_symm {n : ℕ} (hn : 3 ≤ n) (u v : PairVec n) :
    vecDot (projRevOddU n u) v = vecDot u (projRevOddU n v) := by
  change pairDot (projU n (revOddPair n u)) v = pairDot u (projU n (revOddPair n v))
  rw [pairDot_projU_left hn]
  change vecDot (revOddPair n u) (projU n v) = vecDot u (projU n (revOddPair n v))
  rw [revOddPair_symm, ← revOddPair_comm_projU hn]

lemma projRevOddU_idem {n : ℕ} (hn : 3 ≤ n) (f : PairVec n) :
    projRevOddU n (projRevOddU n f) = projRevOddU n f := by
  simp only [projRevOddU, LinearMap.comp_apply]
  rw [← revOddPair_comm_projU hn, projU_idempotent hn, revOddPair_idem]

lemma projRevOddU_comm_evalRep_nu {n : ℕ} (hn : 3 ≤ n) (lam : Nat.Partition n) (f : PairVec n) :
    projRevOddU n (evalRep (rhoPair n 1 (by norm_num)) (nu ℝ lam) f) =
      evalRep (rhoPair n 1 (by norm_num)) (nu ℝ lam) (projRevOddU n f) := by
  have hrev_comm : revPair n (evalRep (rhoPair n 1 (by norm_num)) (nu ℝ lam) f) =
      evalRep (rhoPair n 1 (by norm_num)) (nu ℝ lam) (revPair n f) := by
    have h1 := congrArg (fun x => evalRep (rhoPair n 1 (by norm_num)) x f) (nu_comm_revPerm lam)
    simp only [evalRep_mul, evalRep_single, one_smul, mul_apply_eq_comp] at h1
    exact h1
  have hodd_comm : revOddPair n (evalRep (rhoPair n 1 (by norm_num)) (nu ℝ lam) f) =
      evalRep (rhoPair n 1 (by norm_num)) (nu ℝ lam) (revOddPair n f) := by
    simp only [revOddPair, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_smul, map_sub, hrev_comm]
  simp only [projRevOddU, LinearMap.comp_apply, hodd_comm, projU_comm_evalRep hn]

/-- **Four-Edge Contrast Criterion on `U ⊂ V^+`**: if `f : PairVec n` (`4 <= n`) satisfies both
four-position equalities `f ij + f hl = f ih + f jl` and `f ij + f hl = f il + f jh` for every
sorted quadruple `i < j < h < l`, then `f` is additive (`f_{xy} = b_x + b_y`) and `projU n f = 0`. -/
lemma projU_eq_zero_of_contrast4_zero {n : ℕ} (hn : 4 ≤ n) (f : PairVec n)
    (hcontr : ∀ (i j h l : Fin n) (hij : i < j) (hjh : j < h) (hhl : h < l),
      f ⟨(i, j), hij⟩ + f ⟨(h, l), hhl⟩ =
        f ⟨(i, h), lt_trans hij hjh⟩ + f ⟨(j, l), lt_trans hjh hhl⟩ ∧
      f ⟨(i, j), hij⟩ + f ⟨(h, l), hhl⟩ =
        f ⟨(i, l), lt_trans (lt_trans hij hjh) hhl⟩ + f ⟨(j, h), hjh⟩) :
    projU n f = 0 := by
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  let p2 : Fin n := ⟨2, by omega⟩
  have h01 : p0 < p1 := by change (0 : ℕ) < 1; omega
  have h02 : p0 < p2 := by change (0 : ℕ) < 2; omega
  have h12 : p1 < p2 := by change (1 : ℕ) < 2; omega
  let b0 : ℝ := (f ⟨(p0, p1), h01⟩ + f ⟨(p0, p2), h02⟩ - f ⟨(p1, p2), h12⟩) / 2
  let b1 : ℝ := (f ⟨(p0, p1), h01⟩ - f ⟨(p0, p2), h02⟩ + f ⟨(p1, p2), h12⟩) / 2
  let b : Fin n → ℝ := fun k =>
    if k.val = 0 then b0
    else if k.val = 1 then b1
    else if hk : p0 < k then f ⟨(p0, k), hk⟩ - b0
    else 0
  have hb0 : b p0 = b0 := by simp [b, p0]
  have hb1 : b p1 = b1 := by simp [b, p1]
  have hbge2 : ∀ (k : Fin n) (hk : 2 ≤ k.val), b k = f ⟨(p0, k), by change 0 < k.val; omega⟩ - b0 := by
    intro k hk
    have h0k : p0 < k := by change 0 < k.val; omega
    dsimp only [b]; rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left h0k]
  have hf_add : f = fun p : PairIdx n => b p.1.1 + b p.1.2 := by
    funext ⟨⟨x, y⟩, hxy⟩
    have hxyv : x.val < y.val := hxy
    by_cases hx0 : x.val = 0
    · have hxp0 : x = p0 := Fin.ext hx0
      subst hxp0
      by_cases hy1 : y.val = 1
      · have hyp1 : y = p1 := Fin.ext hy1
        subst hyp1
        rw [hb0, hb1]; dsimp only [b0, b1]; ring
      · rw [hb0, hbge2 y (by omega)]; ring
    · by_cases hx1 : x.val = 1
      · have hxp1 : x = p1 := Fin.ext hx1
        subst hxp1
        by_cases hy2 : y.val = 2
        · have hyp2 : y = p2 := Fin.ext hy2
          subst hyp2
          rw [hb1, hbge2 p2 (by dsimp only [p2]; omega)]; dsimp only [b0, b1]; ring
        · have h2y : p2 < y := by change 2 < y.val; omega
          have hc := hcontr p0 p1 p2 y h01 h12 h2y
          rw [hb1, hbge2 y (by omega)]; dsimp only [b0, b1]; linarith
      · have h1x : p1 < x := by change 1 < x.val; omega
        have h2y : p2 < y := by change 2 < y.val; omega
        have hc := hcontr p0 p1 x y h01 h1x hxy
        have h1y_eq : f ⟨(p1, y), lt_trans h1x hxy⟩ = b1 + (f ⟨(p0, y), lt_trans h01 (lt_trans h1x hxy)⟩ - b0) := by
          have hc2 := hcontr p0 p1 p2 y h01 h12 h2y
          dsimp only [b0, b1]; linarith
        rw [hbge2 x (by omega), hbge2 y (by omega)]
        have h01_eq : f ⟨(p0, p1), h01⟩ = b0 + b1 := by dsimp only [b0, b1]; ring
        linarith
  rw [hf_add]
  exact projU_eq_zero_of_additive (by omega) b

/-- Pair-space gap monomial `C(i, a) * C(j - i - 1, b) * C(n - 1 - j, c)` on `PairVec n`. -/
def pM3 (n a b c : ℕ) : PairVec n :=
  fun p => (p.1.1.val.choose a : ℝ) * ((p.1.2.val - p.1.1.val - 1).choose b : ℝ) *
    ((n - 1 - p.1.2.val).choose c : ℝ)

lemma revPair_pM3 {n : ℕ} (a b c : ℕ) :
    revPair n (pM3 n a b c) = pM3 n c b a := by
  funext p
  rw [revPair_apply]
  simp only [pM3, revPerm_val]
  have h1 : p.1.1.val < p.1.2.val := p.2
  have h2 : p.1.2.val < n := p.1.2.isLt
  have heq1 : (n - 1 - p.1.1.val) - (n - 1 - p.1.2.val) - 1 = p.1.2.val - p.1.1.val - 1 := by omega
  have heq2 : n - 1 - (n - 1 - p.1.1.val) = p.1.1.val := by omega
  rw [heq1, heq2]; ring

lemma vecDot_pM3 {n : ℕ} (hn : 2 ≤ n) (a b c a' b' c' : ℕ) :
    vecDot (pM3 n a b c) (pM3 n a' b' c') =
      ∑ r0 ∈ Finset.range (min a a' + 1),
      ∑ r1 ∈ Finset.range (min b b' + 1),
      ∑ r2 ∈ Finset.range (min c c' + 1),
        (((a + a' - r0).choose a * a.choose r0 *
          ((b + b' - r1).choose b * b.choose r1) *
          ((c + c' - r2).choose c * c.choose r2) : ℕ) : ℝ) *
        (n.choose (2 + (a + a' - r0) + (b + b' - r1) + (c + c' - r2)) : ℝ) := by
  rw [← vecDot_gM3 hn a b c a' b' c']
  unfold vecDot
  refine Fintype.sum_equiv (pairIdxEquivAltIdx2 n) _ _ fun p => ?_
  have hS : pairIdxEquivAltIdx2 n p = ⟨{p.1.1, p.1.2}, Finset.card_pair (ne_of_lt p.2)⟩ := rfl
  rw [hS]
  rcases gapVec_pair p.2 with ⟨g0, g1, g2⟩
  simp only [pM3, gM3_apply, g0, g1, g2]

/-- Chu-Vandermonde / hockey-stick identity `∑_{u=0}^M C(u, b) C(M - u, c) = C(M + 1, b + c + 1)`. -/
lemma sum_choose_mul_choose_eq (M b c : ℕ) :
    (∑ u ∈ Finset.range (M + 1), u.choose b * (M - u).choose c) =
      (M + 1).choose (b + c + 1) := by
  induction M generalizing c with
  | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self]
      cases b with
      | zero =>
          cases c with
          | zero => rfl
          | succ c =>
              simp only [Nat.choose_zero_right, Nat.choose_zero_succ, mul_zero, Nat.zero_add]
              exact (Nat.choose_eq_zero_of_lt (by omega)).symm
      | succ b =>
          simp only [Nat.choose_zero_succ, zero_mul]
          have hgt : 1 < b + 1 + c + 1 := by omega
          exact (Nat.choose_eq_zero_of_lt hgt).symm
  | succ M ih =>
      cases c with
      | zero =>
          rw [Finset.sum_range_succ, Nat.add_zero]
          simp only [Nat.choose_zero_right, mul_one]
          have h0 := ih 0
          simp only [Nat.choose_zero_right, mul_one, Nat.add_zero] at h0
          rw [h0, Nat.choose_succ_succ (M + 1) b, add_comm]
      | succ c =>
          rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
          have hstep : ∀ u ∈ Finset.range (M + 1),
              u.choose b * (M + 1 - u).choose (c + 1) =
                u.choose b * (M - u).choose (c + 1) + u.choose b * (M - u).choose c := by
            intro u hu
            have hle : u ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
            have hsub : M + 1 - u = (M - u) + 1 := by omega
            rw [hsub, Nat.choose_succ_succ, mul_add, add_comm]
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih (c + 1), ih c,
            show b + (c + 1) + 1 = (b + c + 1) + 1 by omega, add_comm, ← Nat.choose_succ_succ]

/-- Single-vertex gap monomial `C(i, u) * C(n - 1 - i, v)` on `Fin n → ℝ`. -/
def vM2 (n u v : ℕ) (i : Fin n) : ℝ :=
  (i.val.choose u : ℝ) * ((n - 1 - i.val).choose v : ℝ)

lemma vertexSum_pM3 {n : ℕ} (a b c : ℕ) (i : Fin n) :
    vertexSum 1 (pM3 n a b c) i = vM2 n a (b + c + 1) i + vM2 n (a + b + 1) c i := by
  unfold vertexSum
  have hsplit : (∑ j : Fin n, pairExt 1 (pM3 n a b c) i j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (i.val.choose a : ℝ) * ((j.val - i.val - 1).choose b : ℝ) * ((n - 1 - j.val).choose c : ℝ)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i),
        (j.val.choose a : ℝ) * ((i.val - j.val - 1).choose b : ℝ) * ((n - 1 - i.val).choose c : ℝ)) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [pairExt_lt 1 _ hij, ite_eq_left hij, ite_eq_right (not_lt_of_gt hij), add_zero]; rfl
    · simp [pairExt_self]
    · rw [pairExt_gt 1 _ hji, one_mul, ite_eq_right (not_lt_of_gt hji), ite_eq_left hji, zero_add]; rfl
  rw [hsplit]
  congr 1
  · -- `j > i` sum
    rcases hR : n - 1 - i.val with _ | M
    · have hemp : Finset.univ.filter (fun j : Fin n => i < j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j _; have hj := j.isLt; change ¬ (i.val < j.val); omega
      rw [hemp, Finset.sum_empty]; unfold vM2; rw [hR, Nat.choose_zero_succ]; simp
    · have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (i.val.choose a : ℝ) * ((j.val - i.val - 1).choose b : ℝ) * ((n - 1 - j.val).choose c : ℝ)) =
          ∑ u ∈ Finset.range (M + 1),
            (i.val.choose a : ℝ) * ((u.choose b : ℝ) * ((M - u).choose c : ℝ)) := by
        refine Finset.sum_bij (fun j _ => j.val - i.val - 1) ?_ ?_ ?_ ?_
        · intro j hj; have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
          have hjlt := j.isLt; exact Finset.mem_range.mpr (by omega)
        · intro j₁ h1 j₂ h2 heq
          have l1 : i.val < j₁.val := (Finset.mem_filter.mp h1).2
          have l2 : i.val < j₂.val := (Finset.mem_filter.mp h2).2
          exact Fin.ext (by omega)
        · intro u hu
          have hult : u < M + 1 := Finset.mem_range.mp hu
          refine ⟨⟨i.val + 1 + u, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.val < i.val + 1 + u; omega⟩, ?_⟩
          dsimp; omega
        · intro j hj
          have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
          have hjlt := j.isLt
          have hsub : n - 1 - j.val = M - (j.val - i.val - 1) := by omega
          rw [hsub, mul_assoc]
      rw [hbij, ← Finset.mul_sum]
      have hsum : (∑ u ∈ Finset.range (M + 1), (u.choose b : ℝ) * ((M - u).choose c : ℝ)) =
          ((M + 1).choose (b + c + 1) : ℝ) := by
        have h := congrArg (Nat.cast (R := ℝ)) (sum_choose_mul_choose_eq M b c)
        simpa [Nat.cast_sum, Nat.cast_mul] using h
      rw [hsum]; unfold vM2; rw [hR]
  · -- `j < i` sum
    rcases hL : i.val with _ | M
    · have hemp : Finset.univ.filter (fun j : Fin n => j < i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j _; change ¬ (j.val < i.val); omega
      rw [hemp, Finset.sum_empty]; unfold vM2; rw [hL, Nat.choose_zero_succ]; simp
    · have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i),
          (j.val.choose a : ℝ) * ((i.val - j.val - 1).choose b : ℝ) * ((n - 1 - i.val).choose c : ℝ)) =
          ∑ u ∈ Finset.range (M + 1),
            ((u.choose a : ℝ) * ((M - u).choose b : ℝ)) * ((n - 1 - i.val).choose c : ℝ) := by
        refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
        · intro j hj; have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
          exact Finset.mem_range.mpr (by omega)
        · intro _ _ _ _ h; exact Fin.ext h
        · intro u hu
          have hult : u < M + 1 := Finset.mem_range.mp hu
          refine ⟨⟨u, by have := i.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change u < i.val; omega⟩, rfl⟩
        · intro j hj
          have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
          have hsub : i.val - j.val - 1 = M - j.val := by omega
          rw [hsub]
      rw [← hL, hbij, ← Finset.sum_mul]
      have hsum : (∑ u ∈ Finset.range (M + 1), (u.choose a : ℝ) * ((M - u).choose b : ℝ)) =
          ((M + 1).choose (a + b + 1) : ℝ) := by
        have h := congrArg (Nat.cast (R := ℝ)) (sum_choose_mul_choose_eq M a b)
        simpa [Nat.cast_sum, Nat.cast_mul] using h
      rw [hsum]; unfold vM2; rw [hL]

lemma sum_vM2_dot {n : ℕ} (hn : 1 ≤ n) (u v u' v' : ℕ) :
    (∑ i : Fin n, vM2 n u v i * vM2 n u' v' i) =
      ∑ r0 ∈ Finset.range (min u u' + 1),
      ∑ r1 ∈ Finset.range (min v v' + 1),
        (((u + u' - r0).choose u * u.choose r0 *
          ((v + v' - r1).choose v * v.choose r1) : ℕ) : ℝ) *
        (n.choose (1 + (u + u' - r0) + (v + v' - r1)) : ℝ) := by
  rw [← vecDot_gM2 hn u v u' v']
  unfold vecDot
  let e : Fin n ≃ AltIdx n 1 :=
    { toFun := fun i => ⟨{i}, Finset.card_singleton i⟩
      invFun := fun S => S.1.orderEmbOfFin S.2 0
      left_inv := fun i => Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {i} (Finset.card_singleton i) 0)
      right_inv := fun S => by
        apply Subtype.ext
        have hcard := S.2
        rcases Finset.card_eq_one.mp hcard with ⟨x, hx⟩
        have hm : S.1.orderEmbOfFin S.2 0 = x :=
          Finset.mem_singleton.mp (hx ▸ Finset.orderEmbOfFin_mem S.1 S.2 0)
        dsimp only; rw [hm, hx] }
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hg0 : gapVec (e i) 0 = i.val := by
    have hm : ({i} : Finset (Fin n)).orderEmbOfFin (Finset.card_singleton i) 0 = i :=
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {i} (Finset.card_singleton i) 0)
    unfold gapVec; rw [dite_eq_right (by decide), dite_eq_left (by decide)]; exact congrArg Fin.val hm
  have hg1 : gapVec (e i) 1 = n - 1 - i.val := by
    have hm : ({i} : Finset (Fin n)).orderEmbOfFin (Finset.card_singleton i) 0 = i :=
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {i} (Finset.card_singleton i) 0)
    unfold gapVec; rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left (by decide)]
    exact congrArg (fun x => n - 1 - x) (congrArg Fin.val hm)
  simp only [vM2, gM2_apply, hg0, hg1]

lemma sum_pair_eq_zero_of_revOdd {n : ℕ} {f : PairVec n} (hodd : revPair n f = -f) :
    ∑ p : PairIdx n, f p = 0 := by
  let e : PairIdx n ≃ PairIdx n :=
    { toFun := fun p => ⟨(revPerm n p.1.2, revPerm n p.1.1), (revPerm_lt_iff _ _).mpr p.2⟩
      invFun := fun p => ⟨(revPerm n p.1.2, revPerm n p.1.1), (revPerm_lt_iff _ _).mpr p.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext (revPerm_involutive n _) (revPerm_involutive n _))
      right_inv := fun p => Subtype.ext (Prod.ext (revPerm_involutive n _) (revPerm_involutive n _)) }
  have hsum : (∑ p : PairIdx n, f p) = ∑ p : PairIdx n, f (e p) :=
    (Fintype.sum_equiv e (fun p => f (e p)) (fun p => f p) (fun _ => rfl)).symm
  have hneg : (∑ p : PairIdx n, f (e p)) = -(∑ p : PairIdx n, f p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp := congrFun hodd p
    rw [revPair_apply, Pi.neg_apply] at hp; exact hp
  linarith

lemma vecDot_projU_projU_of_revOdd {n : ℕ} (hn : 3 ≤ n) {f h : PairVec n}
    (hf : revPair n f = -f) :
    vecDot (projU n f) (projU n h) =
      vecDot f h - (∑ i : Fin n, vertexSum 1 f i * vertexSum 1 h i) / ((n : ℝ) - 2) := by
  have hdot : vecDot (projU n f) (projU n h) = pairDot (projU n f) h := by
    change pairDot (projU n f) (projU n h) = pairDot (projU n f) h
    rw [pairDot_projU_left hn, projU_idempotent hn]
    exact (pairDot_projU_left hn f h).symm
  rw [hdot]
  have htot : ∑ q : PairIdx n, f q = 0 := sum_pair_eq_zero_of_revOdd hf
  have hsum_add : (∑ p : PairIdx n, (vertexSum 1 f p.1.1 + vertexSum 1 f p.1.2) * h p) =
      ∑ i : Fin n, vertexSum 1 f i * vertexSum 1 h i := by
    have h1 : ∀ a : Fin n → ℝ, (∑ p : PairIdx n, (a p.1.1 + a p.1.2) * h p) =
        ∑ i : Fin n, a i * vertexSum 1 h i := by
      intro a
      simp_rw [vertexSum, Finset.mul_sum]
      -- Split `∑ i, ∑ j, a i * pairExt 1 h i j` into `i < j` and `j < i`
      have hswap : (∑ i : Fin n, ∑ j : Fin n, a i * pairExt 1 h i j) =
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), a i * pairExt 1 h i j) +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j < i), a i * pairExt 1 h i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, not_lt_of_gt hij]
        · simp [pairExt_self]
        · simp [hji, not_lt_of_gt hji]
      rw [hswap]
      have hA : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), a i * pairExt 1 h i j) =
          ∑ p : PairIdx n, a p.1.1 * h p := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun x hx => ⟨(x.1, x.2), (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
          have := congrArg Subtype.val heq
          exact Sigma.ext (congrArg Prod.fst this) (heq_of_eq (congrArg Prod.snd this))
        · intro p _
          exact ⟨⟨p.1.1, p.1.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩, rfl⟩
        · intro ⟨i, j⟩ hx
          have hij : i < j := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
          rw [pairExt_lt 1 h hij]
      have hB : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j < i), a i * pairExt 1 h i j) =
          ∑ p : PairIdx n, a p.1.2 * h p := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun x hx => ⟨(x.2, x.1), (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
          have := congrArg Subtype.val heq
          exact Sigma.ext (congrArg Prod.snd this) (heq_of_eq (congrArg Prod.fst this))
        · intro p _
          exact ⟨⟨p.1.2, p.1.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩, rfl⟩
        · intro ⟨i, j⟩ hx
          have hji : j < i := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
          rw [pairExt_gt 1 h hji, one_mul]
      rw [hA, hB, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    exact h1 (vertexSum 1 f)
  unfold pairDot vecDot
  have hexp : ∀ p : PairIdx n, projU n f p * h p =
      f p * h p - ((vertexSum 1 f p.1.1 + vertexSum 1 f p.1.2) * h p) / ((n : ℝ) - 2) := fun p => by
    change (f p - (vertexSum 1 f p.1.1 + vertexSum 1 f p.1.2) / ((n : ℝ) - 2) +
      (2 * ∑ q : PairIdx n, f q) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) * h p = _
    rw [htot]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.sum_div, hsum_add]

end PairOddTools

/-! ## Section 2: Basis `(X_sym, Y_sym)`, Exact Gram Matrix, Columns, and Symmetric Discriminant `eq:S1` -/

section FourSymGramWeight

/-- Unprojected reversal-odd vector `A_sym` on `V^+`. -/
noncomputable def A_sym_raw (n : ℕ) : PairVec n :=
  (1 / 2 : ℝ) • (pM3 n 0 0 2 - pM3 n 2 0 0)

/-- Unprojected reversal-odd vector `Y_sym` on `V^+`. -/
noncomputable def Y_sym_raw (n : ℕ) : PairVec n :=
  (4 : ℝ) • pM3 n 0 0 4 + (2 : ℝ) • pM3 n 0 1 3 + pM3 n 0 2 2 + (1 / 2 : ℝ) • pM3 n 0 3 1 -
    (1 / 2 : ℝ) • pM3 n 1 3 0 - pM3 n 2 2 0 - (2 : ℝ) • pM3 n 3 1 0 - (4 : ℝ) • pM3 n 4 0 0

/-- Projected basis vector `X_sym = ((n - 5) / 2) * P(A_sym)` on reversal-odd `U`. -/
noncomputable def X_sym (n : ℕ) : PairVec n :=
  (((n : ℝ) - 5) / 2) • projU n (A_sym_raw n)

/-- Projected basis vector `Y_sym = P(Y_sym_raw)` on reversal-odd `U`. -/
noncomputable def Y_sym (n : ℕ) : PairVec n :=
  projU n (Y_sym_raw n)

lemma revPair_A_sym_raw (n : ℕ) : revPair n (A_sym_raw n) = -(A_sym_raw n) := by
  unfold A_sym_raw; simp only [map_smul, map_sub, revPair_pM3]; funext p; simp; ring

lemma revPair_Y_sym_raw (n : ℕ) : revPair n (Y_sym_raw n) = -(Y_sym_raw n) := by
  unfold Y_sym_raw; simp only [map_sub, map_add, map_smul, revPair_pM3]; funext p; simp; ring

lemma projRevOddU_X_sym {n : ℕ} (hn : 3 ≤ n) : projRevOddU n (X_sym n) = X_sym n := by
  have h1 : revOddPair n (A_sym_raw n) = A_sym_raw n := by
    simp only [revOddPair, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      revPair_A_sym_raw]
    funext p; simp; ring
  unfold X_sym projRevOddU
  rw [map_smul, LinearMap.comp_apply, ← revOddPair_comm_projU hn, h1, projU_idempotent hn]

lemma projRevOddU_Y_sym {n : ℕ} (hn : 3 ≤ n) : projRevOddU n (Y_sym n) = Y_sym n := by
  have h1 : revOddPair n (Y_sym_raw n) = Y_sym_raw n := by
    simp only [revOddPair, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      revPair_Y_sym_raw]
    funext p; simp; ring
  unfold Y_sym projRevOddU
  rw [LinearMap.comp_apply, ← revOddPair_comm_projU hn, h1, projU_idempotent hn]

lemma vertexSum_sub_one {n : ℕ} (f g : PairVec n) (i : Fin n) :
    vertexSum 1 (f - g) i = vertexSum 1 f i - vertexSum 1 g i := by
  have h := vertexSum_add 1 (f - g) g i; rw [sub_add_cancel] at h; linarith

lemma vertexSum_A_sym_raw (n : ℕ) (i : Fin n) :
    vertexSum 1 (A_sym_raw n) i =
      (1 / 2 : ℝ) * (vM2 n 0 3 i + vM2 n 1 2 i - vM2 n 2 1 i - vM2 n 3 0 i) := by
  unfold A_sym_raw
  rw [vertexSum_smul, vertexSum_sub_one, vertexSum_pM3, vertexSum_pM3]
  ring

lemma vertexSum_Y_sym_raw (n : ℕ) (i : Fin n) :
    vertexSum 1 (Y_sym_raw n) i =
      (15 / 2 : ℝ) * vM2 n 0 5 i + (7 / 2 : ℝ) * vM2 n 1 4 i + vM2 n 2 3 i -
      vM2 n 3 2 i - (7 / 2 : ℝ) * vM2 n 4 1 i - (15 / 2 : ℝ) * vM2 n 5 0 i := by
  unfold Y_sym_raw
  simp only [vertexSum_sub_one, vertexSum_add, vertexSum_smul, vertexSum_pM3]
  ring

lemma four_sym_rawAA {n : ℕ} (hn2 : 2 ≤ n) :
    vecDot (A_sym_raw n) (A_sym_raw n) =
      (1 / 2 : ℝ) * (n.choose 4 : ℝ) + 3 * (n.choose 5 : ℝ) + (5 / 2 : ℝ) * (n.choose 6 : ℝ) := by
  unfold A_sym_raw
  simp only [vecDot_smul_left, vecDot_smul_right, vecDot_sub_left, vecDot_sub_right, vecDot_pM3 hn2]
  norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]; ring

lemma four_sym_vtxAA {n : ℕ} (hn1 : 1 ≤ n) :
    (∑ i : Fin n, vertexSum 1 (A_sym_raw n) i * vertexSum 1 (A_sym_raw n) i) =
      (n.choose 4 : ℝ) + 11 * (n.choose 5 : ℝ) + 27 * (n.choose 6 : ℝ) + 17 * (n.choose 7 : ℝ) := by
  simp_rw [vertexSum_A_sym_raw]
  have hexp : ∀ i : Fin n,
      ((1 / 2 : ℝ) * (vM2 n 0 3 i + vM2 n 1 2 i - vM2 n 2 1 i - vM2 n 3 0 i)) *
      ((1 / 2 : ℝ) * (vM2 n 0 3 i + vM2 n 1 2 i - vM2 n 2 1 i - vM2 n 3 0 i)) =
      (1 / 4 : ℝ) * (vM2 n 0 3 i * vM2 n 0 3 i + vM2 n 1 2 i * vM2 n 1 2 i +
        vM2 n 2 1 i * vM2 n 2 1 i + vM2 n 3 0 i * vM2 n 3 0 i +
        2 * (vM2 n 0 3 i * vM2 n 1 2 i) - 2 * (vM2 n 0 3 i * vM2 n 2 1 i) -
        2 * (vM2 n 0 3 i * vM2 n 3 0 i) - 2 * (vM2 n 1 2 i * vM2 n 2 1 i) -
        2 * (vM2 n 1 2 i * vM2 n 3 0 i) + 2 * (vM2 n 2 1 i * vM2 n 3 0 i)) := fun i => by ring
  simp only [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_vM2_dot hn1]
  norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]; ring

lemma four_sym_rawAY {n : ℕ} (hn2 : 2 ≤ n) :
    vecDot (A_sym_raw n) (Y_sym_raw n) =
      31 * (n.choose 6 : ℝ) + 111 * (n.choose 7 : ℝ) + 80 * (n.choose 8 : ℝ) := by
  unfold A_sym_raw Y_sym_raw
  simp only [vecDot_smul_left, vecDot_smul_right, vecDot_sub_left, vecDot_sub_right,
    vecDot_add_right, vecDot_pM3 hn2]
  norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]; ring

lemma four_sym_vtxAY {n : ℕ} (hn1 : 1 ≤ n) :
    (∑ i : Fin n, vertexSum 1 (A_sym_raw n) i * vertexSum 1 (Y_sym_raw n) i) =
      114 * (n.choose 6 : ℝ) + 734 * (n.choose 7 : ℝ) + 1322 * (n.choose 8 : ℝ) + 702 * (n.choose 9 : ℝ) := by
  simp_rw [vertexSum_A_sym_raw, vertexSum_Y_sym_raw]
  have hexp : ∀ i : Fin n,
      ((1 / 2 : ℝ) * (vM2 n 0 3 i + vM2 n 1 2 i - vM2 n 2 1 i - vM2 n 3 0 i)) *
      ((15 / 2 : ℝ) * vM2 n 0 5 i + (7 / 2 : ℝ) * vM2 n 1 4 i + vM2 n 2 3 i -
        vM2 n 3 2 i - (7 / 2 : ℝ) * vM2 n 4 1 i - (15 / 2 : ℝ) * vM2 n 5 0 i) =
      (1 / 4 : ℝ) * (
        15 * (vM2 n 0 3 i * vM2 n 0 5 i) + 7 * (vM2 n 0 3 i * vM2 n 1 4 i) + 2 * (vM2 n 0 3 i * vM2 n 2 3 i) -
        2 * (vM2 n 0 3 i * vM2 n 3 2 i) - 7 * (vM2 n 0 3 i * vM2 n 4 1 i) - 15 * (vM2 n 0 3 i * vM2 n 5 0 i) +
        15 * (vM2 n 1 2 i * vM2 n 0 5 i) + 7 * (vM2 n 1 2 i * vM2 n 1 4 i) + 2 * (vM2 n 1 2 i * vM2 n 2 3 i) -
        2 * (vM2 n 1 2 i * vM2 n 3 2 i) - 7 * (vM2 n 1 2 i * vM2 n 4 1 i) - 15 * (vM2 n 1 2 i * vM2 n 5 0 i) -
        15 * (vM2 n 2 1 i * vM2 n 0 5 i) - 7 * (vM2 n 2 1 i * vM2 n 1 4 i) - 2 * (vM2 n 2 1 i * vM2 n 2 3 i) +
        2 * (vM2 n 2 1 i * vM2 n 3 2 i) + 7 * (vM2 n 2 1 i * vM2 n 4 1 i) + 15 * (vM2 n 2 1 i * vM2 n 5 0 i) -
        15 * (vM2 n 3 0 i * vM2 n 0 5 i) - 7 * (vM2 n 3 0 i * vM2 n 1 4 i) - 2 * (vM2 n 3 0 i * vM2 n 2 3 i) +
        2 * (vM2 n 3 0 i * vM2 n 3 2 i) + 7 * (vM2 n 3 0 i * vM2 n 4 1 i) + 15 * (vM2 n 3 0 i * vM2 n 5 0 i)) :=
    fun i => by ring
  simp only [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_vM2_dot hn1]
  norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]; ring

lemma four_sym_rawYY {n : ℕ} (hn2 : 2 ≤ n) :
    vecDot (Y_sym_raw n) (Y_sym_raw n) =
      (85 / 2 : ℝ) * (n.choose 6 : ℝ) + (1941 / 2 : ℝ) * (n.choose 7 : ℝ) +
      4843 * (n.choose 8 : ℝ) + 8145 * (n.choose 9 : ℝ) + 4230 * (n.choose 10 : ℝ) := by
  let Yp : PairVec n := (4 : ℝ) • pM3 n 0 0 4 + (2 : ℝ) • pM3 n 0 1 3 + pM3 n 0 2 2 + (1 / 2 : ℝ) • pM3 n 0 3 1
  have hY : Y_sym_raw n = Yp - revPair n Yp := by
    dsimp only [Yp, Y_sym_raw]; simp only [map_add, map_smul, revPair_pM3]; funext p; simp; ring
  have hYp_self : vecDot Yp Yp =
      (85 / 4 : ℝ) * (n.choose 6 : ℝ) + (971 / 2 : ℝ) * (n.choose 7 : ℝ) +
      (4857 / 2 : ℝ) * (n.choose 8 : ℝ) + 4116 * (n.choose 9 : ℝ) + 2208 * (n.choose 10 : ℝ) := by
    dsimp only [Yp]
    simp only [vecDot_add_left, vecDot_add_right, vecDot_smul_left, vecDot_smul_right, vecDot_pM3 hn2]
    norm_num
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]; ring
  have hYp_rev : vecDot Yp (revPair n Yp) =
      (1 / 4 : ℝ) * (n.choose 7 : ℝ) + 7 * (n.choose 8 : ℝ) +
      (87 / 2 : ℝ) * (n.choose 9 : ℝ) + 93 * (n.choose 10 : ℝ) := by
    dsimp only [Yp]
    simp only [map_add, map_smul, revPair_pM3,
      vecDot_add_left, vecDot_add_right, vecDot_smul_left, vecDot_smul_right, vecDot_pM3 hn2]
    norm_num
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]; ring
  have hrev_self : vecDot (revPair n Yp) (revPair n Yp) = vecDot Yp Yp := by
    rw [revPair_symm, revPair_involutive]
  rw [hY, vecDot_sub_left, vecDot_sub_right, vecDot_sub_right, hrev_self,
    vecDot_comm (revPair n Yp) Yp, hYp_self, hYp_rev]
  ring

lemma four_sym_vtxYY {n : ℕ} (hn1 : 1 ≤ n) :
    (∑ i : Fin n, vertexSum 1 (Y_sym_raw n) i * vertexSum 1 (Y_sym_raw n) i) =
      139 * (n.choose 6 : ℝ) + 4569 * (n.choose 7 : ℝ) + 34238 * (n.choose 8 : ℝ) +
      95898 * (n.choose 9 : ℝ) + 111465 * (n.choose 10 : ℝ) + 45375 * (n.choose 11 : ℝ) := by
  let vp : Fin n → ℝ := fun i => (15 / 2 : ℝ) * vM2 n 0 5 i + (7 / 2 : ℝ) * vM2 n 1 4 i + vM2 n 2 3 i
  let vn : Fin n → ℝ := fun i => (15 / 2 : ℝ) * vM2 n 5 0 i + (7 / 2 : ℝ) * vM2 n 4 1 i + vM2 n 3 2 i
  have hsym : (∑ i : Fin n, vn i * vn i) = ∑ i : Fin n, vp i * vp i := by
    refine Fintype.sum_equiv (revPerm n) _ _ fun i => ?_
    have hv : ∀ a b : ℕ, vM2 n a b (revPerm n i) = vM2 n b a i := fun a b => by
      simp only [vM2, revPerm_val]
      have hi : i.val < n := i.isLt
      rw [show n - 1 - (n - 1 - i.val) = i.val by omega]; ring
    dsimp only [vp, vn]; rw [hv 0 5, hv 1 4, hv 2 3]
  have hsplit : (∑ i : Fin n, vertexSum 1 (Y_sym_raw n) i * vertexSum 1 (Y_sym_raw n) i) =
      2 * (∑ i : Fin n, vp i * vp i) - 2 * (∑ i : Fin n, vp i * vn i) := by
    have h1 : ∀ i : Fin n, vertexSum 1 (Y_sym_raw n) i * vertexSum 1 (Y_sym_raw n) i =
        vp i * vp i + vn i * vn i - 2 * (vp i * vn i) := fun i => by
      rw [vertexSum_Y_sym_raw]; dsimp only [vp, vn]; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsym]; ring
  have hpp : (∑ i : Fin n, vp i * vp i) =
      (139 / 2 : ℝ) * (n.choose 6 : ℝ) + (4587 / 2 : ℝ) * (n.choose 7 : ℝ) +
      17317 * (n.choose 8 : ℝ) + 49087 * (n.choose 9 : ℝ) +
      58050 * (n.choose 10 : ℝ) + 24200 * (n.choose 11 : ℝ) := by
    have hexp : ∀ i : Fin n, vp i * vp i =
        (225 / 4 : ℝ) * (vM2 n 0 5 i * vM2 n 0 5 i) + (49 / 4 : ℝ) * (vM2 n 1 4 i * vM2 n 1 4 i) +
        vM2 n 2 3 i * vM2 n 2 3 i + (105 / 2 : ℝ) * (vM2 n 0 5 i * vM2 n 1 4 i) +
        15 * (vM2 n 0 5 i * vM2 n 2 3 i) + 7 * (vM2 n 1 4 i * vM2 n 2 3 i) := fun i => by dsimp only [vp]; ring
    simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_vM2_dot hn1]
    norm_num
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]; ring
  have hpn : (∑ i : Fin n, vp i * vn i) =
      9 * (n.choose 7 : ℝ) + 198 * (n.choose 8 : ℝ) + 1138 * (n.choose 9 : ℝ) +
      (4635 / 2 : ℝ) * (n.choose 10 : ℝ) + (3025 / 2 : ℝ) * (n.choose 11 : ℝ) := by
    have hexp : ∀ i : Fin n, vp i * vn i =
        (225 / 4 : ℝ) * (vM2 n 0 5 i * vM2 n 5 0 i) + (105 / 4 : ℝ) * (vM2 n 0 5 i * vM2 n 4 1 i) +
        (15 / 2 : ℝ) * (vM2 n 0 5 i * vM2 n 3 2 i) + (105 / 4 : ℝ) * (vM2 n 1 4 i * vM2 n 5 0 i) +
        (49 / 4 : ℝ) * (vM2 n 1 4 i * vM2 n 4 1 i) + (7 / 2 : ℝ) * (vM2 n 1 4 i * vM2 n 3 2 i) +
        (15 / 2 : ℝ) * (vM2 n 2 3 i * vM2 n 5 0 i) + (7 / 2 : ℝ) * (vM2 n 2 3 i * vM2 n 4 1 i) +
        vM2 n 2 3 i * vM2 n 3 2 i := fun i => by dsimp only [vp, vn]; ring
    simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_vM2_dot hn1]
    norm_num
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]; ring
  rw [hsplit, hpp, hpn]; ring

/-- Exact `2 x 2` Gram matrix of `(X_sym n, Y_sym n)` from `paper.tex` Section 6.5. -/
def G_fourSym_mat (n : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let nq : ℚ := n
  let g : ℚ := (nq - 5) ^ 2 * (nq + 2) * (nq + 1) * nq * (nq - 1) * (nq - 2) * (nq - 3) * (nq - 4) /
    (8 * 5040 * (nq - 2))
  let j : ℚ := (nq + 3) * (nq - 2) / 6
  !![g, (nq - 1) * g;
     (nq - 1) * g, ((nq - 1) ^ 2 + j) * g]

/-- Exact `2 x 2` weight matrix `W` on reversal-odd `U` from `paper.tex` Section 6.5. -/
def W_fourSym_mat (k n : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![10 * ((n : ℚ) - 4) * ((n : ℚ) - 2) + 8 * (k : ℚ), -(8 * (k : ℚ));
     -(8 * (k : ℚ)), 8 * (k : ℚ)]

lemma G_fourSym_mat_det_pos {n : ℕ} (hn : 6 ≤ n) :
    (0 : ℚ) < G_fourSym_mat n 0 0 * G_fourSym_mat n 1 1 -
      G_fourSym_mat n 0 1 * G_fourSym_mat n 1 0 := by
  have hn' : (6 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  have h2 : (0 : ℚ) < (n : ℚ) - 2 := by linarith
  have h3 : (0 : ℚ) < (n : ℚ) - 3 := by linarith
  have h4 : (0 : ℚ) < (n : ℚ) - 4 := by linarith
  have h5 : (0 : ℚ) < (n : ℚ) - 5 := by linarith
  have hne2 : (n : ℚ) - 2 ≠ 0 := ne_of_gt h2
  simp only [G_fourSym_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  have hEq :
      (((n : ℚ) - 5) ^ 2 * ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
        ((n : ℚ) - 3) * ((n : ℚ) - 4) / (8 * 5040 * ((n : ℚ) - 2))) *
      ((((n : ℚ) - 1) ^ 2 + ((n : ℚ) + 3) * ((n : ℚ) - 2) / 6) *
        (((n : ℚ) - 5) ^ 2 * ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
          ((n : ℚ) - 3) * ((n : ℚ) - 4) / (8 * 5040 * ((n : ℚ) - 2)))) -
      (((n : ℚ) - 1) * (((n : ℚ) - 5) ^ 2 * ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) *
        ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) / (8 * 5040 * ((n : ℚ) - 2)))) *
      (((n : ℚ) - 1) * (((n : ℚ) - 5) ^ 2 * ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) *
        ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) / (8 * 5040 * ((n : ℚ) - 2)))) =
      ((n : ℚ) - 5) ^ 4 * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 1) ^ 2 * (n : ℚ) ^ 2 * ((n : ℚ) - 1) ^ 2 *
        ((n : ℚ) - 3) ^ 2 * ((n : ℚ) - 4) ^ 2 * ((n : ℚ) + 3) * ((n : ℚ) - 2) / (6 * (8 * 5040) ^ 2) := by
    field_simp [hne2]; ring
  rw [hEq]; positivity

lemma four_sym_gram {n : ℕ} (hn : 6 ≤ n) (a b : Fin 2) :
    vecDot (![X_sym n, Y_sym n] a) (![X_sym n, Y_sym n] b) = (G_fourSym_mat n a b : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn6R : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne2 : (n : ℝ) - 2 ≠ 0 := by linarith
  fin_cases a <;> fin_cases b
  · change vecDot (X_sym n) (X_sym n) = _
    unfold X_sym
    rw [vecDot_smul_left, vecDot_smul_right, vecDot_projU_projU_of_revOdd hn3 (revPair_A_sym_raw n),
      four_sym_rawAA hn2, four_sym_vtxAA hn1,
      choose_cast_4 (by omega), choose_cast_5 (by omega), choose_cast_6 (by omega), choose_cast_7 (by omega)]
    simp only [G_fourSym_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; field_simp [hne2]; ring
  · change vecDot (X_sym n) (Y_sym n) = _
    unfold X_sym Y_sym
    rw [vecDot_smul_left, vecDot_projU_projU_of_revOdd hn3 (revPair_A_sym_raw n),
      four_sym_rawAY hn2, four_sym_vtxAY hn1,
      choose_cast_6 (by omega), choose_cast_7 (by omega), choose_cast_8 (by omega), choose_cast_9 (by omega)]
    simp only [G_fourSym_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; field_simp [hne2]; ring
  · change vecDot (Y_sym n) (X_sym n) = _
    rw [vecDot_comm]
    unfold X_sym Y_sym
    rw [vecDot_smul_left, vecDot_projU_projU_of_revOdd hn3 (revPair_A_sym_raw n),
      four_sym_rawAY hn2, four_sym_vtxAY hn1,
      choose_cast_6 (by omega), choose_cast_7 (by omega), choose_cast_8 (by omega), choose_cast_9 (by omega)]
    simp only [G_fourSym_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; field_simp [hne2]; ring
  · change vecDot (Y_sym n) (Y_sym n) = _
    unfold Y_sym
    rw [vecDot_projU_projU_of_revOdd hn3 (revPair_Y_sym_raw n),
      four_sym_rawYY hn2, four_sym_vtxYY hn1,
      choose_cast_6 (by omega), choose_cast_7 (by omega), choose_cast_8 (by omega),
      choose_cast_9 (by omega), choose_cast_10 hn, choose_cast_11 hn]
    simp only [G_fourSym_mat, Matrix.of_apply, Matrix.cons_val']
    push_cast; field_simp [hne2]; ring

/-! ### Exact Action of `K_elem` on `pairBasis` and All 26 Symmetric-Pair Columns -/

lemma evalRep_rhoPair1_K_pairBasis {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    {a₁ a₂ i j : Fin n} (ha : a₁ < a₂) (hij : i < j) :
    evalRep (rhoPair n 1 (by norm_num)) (K_elem ℝ L hsum) (pairBasis ⟨(a₁, a₂), ha⟩) ⟨(i, j), hij⟩ =
      (Fintype.card { u : LabeledWord L hsum // u.1 a₁ = i ∧ u.1 a₂ = j } : ℝ) +
      (Fintype.card { u : LabeledWord L hsum // u.1 a₁ = j ∧ u.1 a₂ = i } : ℝ) := by
  classical
  unfold K_elem
  rw [evalRep_sum]
  simp only [LinearMap.sum_apply, Finset.sum_apply, evalRep_single, one_smul]
  have hterm : ∀ u : LabeledWord L hsum,
      rhoPair n 1 (by norm_num) u.1 (pairBasis ⟨(a₁, a₂), ha⟩) ⟨(i, j), hij⟩ =
        (if u.1 a₁ = i ∧ u.1 a₂ = j then (1 : ℝ) else 0) +
        (if u.1 a₁ = j ∧ u.1 a₂ = i then (1 : ℝ) else 0) := by
    intro u
    change pairExt 1 (pairBasis ⟨(a₁, a₂), ha⟩) (u.1⁻¹ i) (u.1⁻¹ j) = _
    have h1 : (u.1⁻¹ i = a₁ ∧ u.1⁻¹ j = a₂) ↔ (u.1 a₁ = i ∧ u.1 a₂ = j) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩
    have h2 : (u.1⁻¹ i = a₂ ∧ u.1⁻¹ j = a₁) ↔ (u.1 a₁ = j ∧ u.1 a₂ = i) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rw [← h2]; simp, by rw [← h1]; simp⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rw [← h2]; simp, by rw [← h1]; simp⟩
    have hne : u.1⁻¹ i ≠ u.1⁻¹ j := fun h => (ne_of_lt hij) (u.1⁻¹.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [pairExt_lt 1 _ hlt]
      unfold pairBasis
      have hnot2 : ¬ (u.1 a₁ = j ∧ u.1 a₂ = i) := by
        rw [← h2]; rintro ⟨e1, e2⟩; rw [e1, e2] at hlt; exact not_lt_of_gt ha hlt
      rw [ite_eq_right hnot2, add_zero]
      have hiff : (⟨(u.1⁻¹ i, u.1⁻¹ j), hlt⟩ : PairIdx n) = ⟨(a₁, a₂), ha⟩ ↔ (u.1 a₁ = i ∧ u.1 a₂ = j) := by
        rw [← h1]; simp [Subtype.ext_iff, Prod.ext_iff]
      by_cases hc : u.1 a₁ = i ∧ u.1 a₂ = j
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
    · rw [pairExt_gt 1 _ hgt, one_mul]
      unfold pairBasis
      have hnot1 : ¬ (u.1 a₁ = i ∧ u.1 a₂ = j) := by
        rw [← h1]; rintro ⟨e1, e2⟩; rw [e1, e2] at hgt; exact not_lt_of_gt ha hgt
      rw [ite_eq_right hnot1, zero_add]
      have hiff : (⟨(u.1⁻¹ j, u.1⁻¹ i), hgt⟩ : PairIdx n) = ⟨(a₁, a₂), ha⟩ ↔ (u.1 a₁ = j ∧ u.1 a₂ = i) := by
        rw [← h2]; simp [Subtype.ext_iff, Prod.ext_iff, and_comm]
      by_cases hc : u.1 a₁ = j ∧ u.1 a₂ = i
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole, Fintype.card_subtype]

/-- Normalized column coefficient `(cX, cY)` in `(X_sym, Y_sym)` for `p : PairIdx (4 + 2k + m)`. -/
noncomputable def fourSymCoeff (k m : ℕ) (p : PairIdx (4 + 2 * k + m)) : ℝ × ℝ :=
  let n := 4 + 2 * k + m
  let b1 := fourBlkIdx k p.1.1.val
  let b2 := fourBlkIdx k p.1.2.val
  let r1 := fourRnkIdx k p.1.1.val
  let r2 := fourRnkIdx k p.1.2.val
  if b1 = 0 ∧ b2 = 0 then
    if r1 = 0 ∧ r2 = 1 then ((n : ℝ) - 4, 0)
    else if r1 = 0 ∧ r2 = 2 then (-2 * ((n : ℝ) - 4), 0)
    else if r1 = 1 ∧ r2 = 3 then (2 * ((n : ℝ) - 4), 0)
    else if r1 = 2 ∧ r2 = 3 then (-((n : ℝ) - 4), 0)
    else (0, 0)
  else if b1 = 0 ∧ 1 ≤ b2 ∧ b2 ≤ k then
    if r2 = 0 then
      if r1 = 0 then (0, 1)
      else if r1 = 1 then (-2, -1)
      else if r1 = 2 then (4, -1)
      else (-2, 1)
    else
      if r1 = 0 then (2, -1)
      else if r1 = 1 then (-4, 1)
      else if r1 = 2 then (2, 1)
      else (0, -1)
  else if b1 = 0 ∧ k < b2 then
    if r1 = 0 then (1, 0)
    else if r1 = 1 then (-3, 0)
    else if r1 = 2 then (3, 0)
    else (-1, 0)
  else (0, 0)

lemma four_sym_coeff_sums (k m : ℕ) :
    let n := 4 + 2 * k + m
    (∑ p : PairIdx n, (fourSymCoeff k m p).1 * (fourSymCoeff k m p).1) = (W_fourSym_mat k n 0 0 : ℝ) ∧
    (∑ p : PairIdx n, (fourSymCoeff k m p).1 * (fourSymCoeff k m p).2) = (W_fourSym_mat k n 0 1 : ℝ) ∧
    (∑ p : PairIdx n, (fourSymCoeff k m p).2 * (fourSymCoeff k m p).2) = (W_fourSym_mat k n 1 1 : ℝ) := by
  intro n
  let P_44 := Finset.univ.filter (fun p : PairIdx n => p.1.1.val < 4 ∧ p.1.2.val < 4)
  let P_4d := Finset.univ.filter (fun p : PairIdx n => p.1.1.val < 4 ∧ 4 ≤ p.1.2.val ∧ p.1.2.val < 4 + 2 * k)
  let P_4s := Finset.univ.filter (fun p : PairIdx n => p.1.1.val < 4 ∧ 4 + 2 * k ≤ p.1.2.val)
  let P_rest := Finset.univ.filter (fun p : PairIdx n => 4 ≤ p.1.1.val)
  have hsum_class : ∀ g : ℝ × ℝ → ℝ, g (0, 0) = 0 →
      (∑ p : PairIdx n, g (fourSymCoeff k m p)) =
        (g ((n : ℝ) - 4, 0) + g (-2 * ((n : ℝ) - 4), 0) + g (2 * ((n : ℝ) - 4), 0) + g (-((n : ℝ) - 4), 0)) +
        (k : ℝ) * (g (0, 1) + g (-2, -1) + g (4, -1) + g (-2, 1) +
          g (2, -1) + g (-4, 1) + g (2, 1) + g (0, -1)) +
        (m : ℝ) * (g (1, 0) + g (-3, 0) + g (3, 0) + g (-1, 0)) := by
    intro g hg0
    have hun : (Finset.univ : Finset (PairIdx n)) = P_44 ∪ P_4d ∪ P_4s ∪ P_rest := by
      ext p; simp only [P_44, P_4d, P_4s, P_rest, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]; omega
    have hd1 : Disjoint P_44 P_4d := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [P_44, P_4d, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (P_44 ∪ P_4d) P_4s := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [P_44, P_4d, P_4s, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd3 : Disjoint (P_44 ∪ P_4d ∪ P_4s) P_rest := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [P_44, P_4d, P_4s, P_rest, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    rw [hun, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    have h1 : (∑ p ∈ P_44, g (fourSymCoeff k m p)) =
        g ((n : ℝ) - 4, 0) + g (-2 * ((n : ℝ) - 4), 0) + g (2 * ((n : ℝ) - 4), 0) + g (-((n : ℝ) - 4), 0) := by
      have hbij : (∑ p ∈ P_44, g (fourSymCoeff k m p)) =
          ∑ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun q => q.1 < q.2),
            if hq : q.1 < q.2 then g (fourSymCoeff k m ⟨(⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩), hq⟩) else 0 := by
        refine Finset.sum_bij (fun p hp =>
            (⟨p.1.1.val, (Finset.mem_filter.mp hp).2.1⟩, ⟨p.1.2.val, (Finset.mem_filter.mp hp).2.2⟩))
          ?_ ?_ ?_ ?_
        · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
        · intro p₁ _ p₂ _ h
          exact Subtype.ext (Prod.ext (Fin.ext (congrArg (fun x : Fin 4 × Fin 4 => x.1.val) h))
            (Fin.ext (congrArg (fun x : Fin 4 × Fin 4 => x.2.val) h)))
        · intro ⟨i, j⟩ hij
          have hlt : i < j := (Finset.mem_filter.mp hij).2
          exact ⟨⟨(⟨i.val, by omega⟩, ⟨j.val, by omega⟩), hlt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt, j.isLt⟩, rfl⟩
        · intro p _; dsimp only; rw [dite_eq_left (show (⟨p.1.1.val, _⟩ : Fin 4) < ⟨p.1.2.val, _⟩ from p.2)]
      rw [hbij]
      have hset6 : (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun q => q.1 < q.2) =
          {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      rw [hset6, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by decide),
          dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by decide)]
      have hev : ∀ (i j : Fin 4) (hij : i < j),
          fourSymCoeff k m ⟨(⟨i.val, by omega⟩, ⟨j.val, by omega⟩), hij⟩ =
          if i.val = 0 ∧ j.val = 1 then ((n : ℝ) - 4, 0)
          else if i.val = 0 ∧ j.val = 2 then (-2 * ((n : ℝ) - 4), 0)
          else if i.val = 1 ∧ j.val = 3 then (2 * ((n : ℝ) - 4), 0)
          else if i.val = 2 ∧ j.val = 3 then (-((n : ℝ) - 4), 0)
          else (0, 0) := fun i j hij => by
        dsimp only [fourSymCoeff]
        have hi := i.isLt; have hj := j.isLt
        simp only [fourBlkIdx, fourRnkIdx, hi, hj, ↓reduceIte, and_self]; rfl
      rw [hev 0 1 (by decide), hev 0 2 (by decide), hev 0 3 (by decide),
          hev 1 2 (by decide), hev 1 3 (by decide), hev 2 3 (by decide)]
      simp [hg0]; ring
    have h2 : (∑ p ∈ P_4d, g (fourSymCoeff k m p)) =
        (k : ℝ) * (g (0, 1) + g (-2, -1) + g (4, -1) + g (-2, 1) +
          g (2, -1) + g (-4, 1) + g (2, 1) + g (0, -1)) := by
      have hbij : (∑ p ∈ P_4d, g (fourSymCoeff k m p)) =
          ∑ d : Fin k, ∑ r2 : Fin 2, ∑ r1 : Fin 4,
            g (fourSymCoeff k m ⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * d.val + r2.val, by omega⟩),
              by change r1.val < 4 + 2 * d.val + r2.val; omega⟩) := by
        rw [← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_bij (fun p hp =>
            ((⟨(p.1.2.val - 4) / 2, by have := (Finset.mem_filter.mp hp).2; omega⟩,
              ⟨(p.1.2.val - 4) % 2, Nat.mod_lt _ (by omega)⟩),
             ⟨p.1.1.val, (Finset.mem_filter.mp hp).2.1⟩)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ h1 p₂ h2 heq
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          have c1 := congrArg (fun x => x.1.1.val) heq
          have c2 := congrArg (fun x => x.1.2.val) heq
          have c3 := congrArg (fun x => x.2.val) heq
          dsimp only at c1 c2 c3
          exact Subtype.ext (Prod.ext (Fin.ext c3) (Fin.ext (by omega)))
        · intro ⟨⟨d, r2⟩, r1⟩ _
          refine ⟨⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * d.val + r2.val, by omega⟩),
            by change r1.val < 4 + 2 * d.val + r2.val; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, r1.isLt, by dsimp; omega, by dsimp; omega⟩,
            Prod.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))) (Fin.ext rfl)⟩
        · intro p hp
          have e := (Finset.mem_filter.mp hp).2
          congr 2; exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)))
      rw [hbij]
      have hinner : ∀ d : Fin k,
          (∑ r2 : Fin 2, ∑ r1 : Fin 4,
            g (fourSymCoeff k m ⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * d.val + r2.val, by omega⟩),
              by change r1.val < 4 + 2 * d.val + r2.val; omega⟩)) =
          g (0, 1) + g (-2, -1) + g (4, -1) + g (-2, 1) +
            g (2, -1) + g (-4, 1) + g (2, 1) + g (0, -1) := by
        intro d; have hd := d.isLt
        have hev : ∀ (r2 : Fin 2) (r1 : Fin 4),
            fourSymCoeff k m ⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * d.val + r2.val, by omega⟩),
              by change r1.val < 4 + 2 * d.val + r2.val; omega⟩ =
            if r2.val = 0 then
              if r1.val = 0 then (0, 1) else if r1.val = 1 then (-2, -1) else if r1.val = 2 then (4, -1) else (-2, 1)
            else
              if r1.val = 0 then (2, -1) else if r1.val = 1 then (-4, 1) else if r1.val = 2 then (2, 1) else (0, -1) := by
          intro r2 r1; dsimp only [fourSymCoeff]
          have hb1 : fourBlkIdx k r1.val = 0 := by unfold fourBlkIdx; rw [ite_eq_left r1.isLt]
          have hb2 : fourBlkIdx k (4 + 2 * d.val + r2.val) = 1 + d.val := by
            unfold fourBlkIdx; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          have hr1 : fourRnkIdx k r1.val = r1.val := by unfold fourRnkIdx; rw [ite_eq_left r1.isLt]
          have hr2 : fourRnkIdx k (4 + 2 * d.val + r2.val) = r2.val := by
            unfold fourRnkIdx; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          rw [hb1, hb2, hr1, hr2, ite_eq_right (by omega), ite_eq_left (by omega)]
        simp_rw [hev, Fin.sum_univ_two, Fin.sum_univ_four]; simp; ring
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (∑ p ∈ P_4s, g (fourSymCoeff k m p)) =
        (m : ℝ) * (g (1, 0) + g (-3, 0) + g (3, 0) + g (-1, 0)) := by
      have hbij : (∑ p ∈ P_4s, g (fourSymCoeff k m p)) =
          ∑ s : Fin m, ∑ r1 : Fin 4,
            g (fourSymCoeff k m ⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * k + s.val, by omega⟩),
              by change r1.val < 4 + 2 * k + s.val; omega⟩) := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p hp =>
            (⟨p.1.2.val - (4 + 2 * k), by have := (Finset.mem_filter.mp hp).2; omega⟩,
             ⟨p.1.1.val, (Finset.mem_filter.mp hp).2.1⟩)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ h1 p₂ h2 heq
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          have c1 := congrArg (fun x => x.1.val) heq; have c2 := congrArg (fun x => x.2.val) heq
          dsimp only at c1 c2
          exact Subtype.ext (Prod.ext (Fin.ext c2) (Fin.ext (by omega)))
        · intro ⟨s, r1⟩ _
          exact ⟨⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * k + s.val, by omega⟩),
            by change r1.val < 4 + 2 * k + s.val; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, r1.isLt, by dsimp; omega⟩,
            Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl)⟩
        · intro p hp; have e := (Finset.mem_filter.mp hp).2
          congr 2; exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)))
      rw [hbij]
      have hinner : ∀ s : Fin m,
          (∑ r1 : Fin 4, g (fourSymCoeff k m ⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * k + s.val, by omega⟩),
            by change r1.val < 4 + 2 * k + s.val; omega⟩)) =
          g (1, 0) + g (-3, 0) + g (3, 0) + g (-1, 0) := by
        intro s
        have hev : ∀ r1 : Fin 4,
            fourSymCoeff k m ⟨(⟨r1.val, by omega⟩, ⟨4 + 2 * k + s.val, by omega⟩),
              by change r1.val < 4 + 2 * k + s.val; omega⟩ =
            if r1.val = 0 then (1, 0) else if r1.val = 1 then (-3, 0) else if r1.val = 2 then (3, 0) else (-1, 0) := by
          intro r1; dsimp only [fourSymCoeff]
          have hb1 : fourBlkIdx k r1.val = 0 := by unfold fourBlkIdx; rw [ite_eq_left r1.isLt]
          have hb2 : fourBlkIdx k (4 + 2 * k + s.val) = 1 + k + s.val := by
            unfold fourBlkIdx; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
          have hr1 : fourRnkIdx k r1.val = r1.val := by unfold fourRnkIdx; rw [ite_eq_left r1.isLt]
          rw [hb1, hb2, hr1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        simp_rw [hev, Fin.sum_univ_four]; simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 : (∑ p ∈ P_rest, g (fourSymCoeff k m p)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have h1 : 4 ≤ p.1.1.val := (Finset.mem_filter.mp hp).2
      have hb1 : fourBlkIdx k p.1.1.val ≠ 0 := by unfold fourBlkIdx; split_ifs <;> omega
      have hc0 : fourSymCoeff k m p = (0, 0) := by
        dsimp only [fourSymCoeff]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hc0, hg0]
    rw [h1, h2, h3, h4, add_zero]
  have hn_cast : (n : ℝ) = 4 + 2 * (k : ℝ) + (m : ℝ) := by dsimp only [n]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum_class (fun x => x.1 * x.1) (by norm_num)]
    simp only [W_fourSym_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    push_cast; rw [hn_cast]; ring
  · rw [hsum_class (fun x => x.1 * x.2) (by norm_num)]
    simp only [W_fourSym_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  · rw [hsum_class (fun x => x.2 * x.2) (by norm_num)]
    simp only [W_fourSym_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one]
    push_cast; ring

lemma four_sym_hcontr_proj {n : ℕ} (hn : 4 ≤ n) (S_sc : ℝ) (f : PairVec n) (cX cY : ℝ)
    (hcontr : ∀ (i j h l : Fin n) (hij : i < j) (hjh : j < h) (hhl : h < l),
      let g : PairVec n := f - (cX * (((n : ℝ) - 5) / 2)) • A_sym_raw n - cY • Y_sym_raw n
      g ⟨(i, j), hij⟩ + g ⟨(h, l), hhl⟩ =
        g ⟨(i, h), lt_trans hij hjh⟩ + g ⟨(j, l), lt_trans hjh hhl⟩ ∧
      g ⟨(i, j), hij⟩ + g ⟨(h, l), hhl⟩ =
        g ⟨(i, l), lt_trans (lt_trans hij hjh) hhl⟩ + g ⟨(j, h), hjh⟩) :
    projU n (S_sc • f) = S_sc • (cX • X_sym n + cY • Y_sym n) := by
  have h0 := projU_eq_zero_of_contrast4_zero hn
    (f - (cX * (((n : ℝ) - 5) / 2)) • A_sym_raw n - cY • Y_sym_raw n) hcontr
  simp only [map_sub, map_smul] at h0
  have h1 : projU n f = cX • X_sym n + cY • Y_sym n := by
    unfold X_sym Y_sym
    funext p
    have hp := congrFun h0 p
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hp ⊢
    linarith
  rw [map_smul, h1]

def P42_sym_poly (q1 q2 x y z : ℕ) : ℝ :=
  ((∑ p1 ∈ Finset.range (4 - q1), ∑ q' ∈ Finset.range (q2 + 1),
    (x.choose (q1 + q') * (q1 + q').choose q1) *
    (y.choose (p1 + (q2 - q')) * (p1 + (q2 - q')).choose p1) *
    (z.choose ((3 - q1 - p1) + (1 - q2)) * ((3 - q1 - p1) + (1 - q2)).choose (3 - q1 - p1)) : ℕ) : ℝ) +
  ((∑ p1 ∈ Finset.range (2 - q2), ∑ q' ∈ Finset.range (q1 + 1),
    (x.choose (q2 + q') * (q2 + q').choose q2) *
    (y.choose (p1 + (q1 - q')) * (p1 + (q1 - q')).choose p1) *
    (z.choose ((1 - q2 - p1) + (3 - q1)) * ((1 - q2 - p1) + (3 - q1)).choose (1 - q2 - p1)) : ℕ) : ℝ)

def P41_sym_poly (q1 x y z : ℕ) : ℝ :=
  ((∑ p1 ∈ Finset.range (4 - q1), x.choose q1 * y.choose p1 * z.choose (3 - q1 - p1) : ℕ) : ℝ) +
  ((∑ q' ∈ Finset.range (q1 + 1), x.choose q' * y.choose (q1 - q') * z.choose (3 - q1) : ℕ) : ℝ)

lemma four_sym_contr_44 {n : ℕ} (hn : 4 ≤ n) (S_sc : ℝ) (r₁ r₂ : ℕ)
    (hr12 : r₁ < r₂) (hr2lt : r₂ < 4) :
    let c : ℝ × ℝ :=
      if r₁ = 0 ∧ r₂ = 1 then ((n : ℝ) - 4, 0)
      else if r₁ = 0 ∧ r₂ = 2 then (-2 * ((n : ℝ) - 4), 0)
      else if r₁ = 1 ∧ r₂ = 3 then (2 * ((n : ℝ) - 4), 0)
      else if r₁ = 2 ∧ r₂ = 3 then (-((n : ℝ) - 4), 0)
      else (0, 0)
    projU n (S_sc • (((((n : ℝ) - 4) * ((n : ℝ) - 5)) / 4) •
        (pM3 n r₁ (r₂ - r₁ - 1) (3 - r₂) - pM3 n (3 - r₂) (r₂ - r₁ - 1) r₁))) =
      S_sc • (c.1 • X_sym n + c.2 • Y_sym n) := by
  intro c
  have h6 : (r₁ = 0 ∧ r₂ = 1) ∨ (r₁ = 0 ∧ r₂ = 2) ∨ (r₁ = 0 ∧ r₂ = 3) ∨
      (r₁ = 1 ∧ r₂ = 2) ∨ (r₁ = 1 ∧ r₂ = 3) ∨ (r₁ = 2 ∧ r₂ = 3) := by omega
  rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    dsimp only [c]
    simp only [Nat.reduceEqDiff]
    simp only [true_and]
    simp only [false_and]
    simp only [↓reduceIte]
    apply four_sym_hcontr_proj hn
    intro i j h l hij hjh hhl
    dsimp only [A_sym_raw, Y_sym_raw]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pM3]
    norm_num
  all_goals
    simp only [nat_choose_two_real]
    try (constructor <;> ring1)
  all_goals
    have hni : i.val < j.val := hij; have hnj : j.val < h.val := hjh
    have hnh : h.val < l.val := hhl; have hnl : l.val < n := l.isLt
    have hs1 : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs2 : ((h.val - i.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs3 : ((l.val - i.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs4 : ((h.val - j.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (j.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs5 : ((l.val - j.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (j.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs6 : ((l.val - h.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (h.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs7 : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs8 : ((n - 1 - h.val : ℕ) : ℝ) = (n : ℝ) - 1 - (h.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs9 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]; constructor <;> ring

lemma four_sym_contr_4d_0_0 {n : ℕ} (hn : 4 ≤ n) (S_sc : ℝ) :
    projU n (S_sc • (fun p : PairIdx n =>
      (1 / 2 : ℝ) * (P42_sym_poly 0 0 p.1.1.val (p.1.2.val - p.1.1.val - 1) (n - 1 - p.1.2.val) -
        P42_sym_poly 0 0 (n - 1 - p.1.2.val) (p.1.2.val - p.1.1.val - 1) p.1.1.val))) =
      S_sc • ((0 : ℝ) • X_sym n + (1 : ℝ) • Y_sym n) := by
  apply four_sym_hcontr_proj hn
  intro i j h l hij hjh hhl
  dsimp only [P42_sym_poly, A_sym_raw, Y_sym_raw]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pM3,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_add, Nat.cast_mul]
  norm_num
  simp only [nat_choose_two_real, nat_choose_three_real, nat_choose_four_real]
  have hni : i.val < j.val := hij; have hnj : j.val < h.val := hjh
  have hnh : h.val < l.val := hhl; have hnl : l.val < n := l.isLt
  have hs1 : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs2 : ((h.val - i.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs3 : ((l.val - i.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs4 : ((h.val - j.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs5 : ((l.val - j.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs6 : ((l.val - h.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (h.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs7 : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs8 : ((n - 1 - h.val : ℕ) : ℝ) = (n : ℝ) - 1 - (h.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs9 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]; constructor <;> ring

lemma four_sym_contr_4d_0_1 {n : ℕ} (hn : 4 ≤ n) (S_sc : ℝ) :
    projU n (S_sc • (fun p : PairIdx n =>
      (1 / 2 : ℝ) * (P42_sym_poly 1 0 p.1.1.val (p.1.2.val - p.1.1.val - 1) (n - 1 - p.1.2.val) -
        P42_sym_poly 1 0 (n - 1 - p.1.2.val) (p.1.2.val - p.1.1.val - 1) p.1.1.val))) =
      S_sc • ((-2 : ℝ) • X_sym n + (-1 : ℝ) • Y_sym n) := by
  apply four_sym_hcontr_proj hn
  intro i j h l hij hjh hhl
  dsimp only [P42_sym_poly, A_sym_raw, Y_sym_raw]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pM3,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_add, Nat.cast_mul]
  norm_num
  simp only [nat_choose_two_real, nat_choose_three_real, nat_choose_four_real]
  have hni : i.val < j.val := hij; have hnj : j.val < h.val := hjh
  have hnh : h.val < l.val := hhl; have hnl : l.val < n := l.isLt
  have hs1 : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs2 : ((h.val - i.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs3 : ((l.val - i.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs4 : ((h.val - j.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs5 : ((l.val - j.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs6 : ((l.val - h.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (h.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs7 : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs8 : ((n - 1 - h.val : ℕ) : ℝ) = (n : ℝ) - 1 - (h.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs9 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]; constructor <;> ring

lemma four_sym_contr_4d_0_2 {n : ℕ} (hn : 4 ≤ n) (S_sc : ℝ) :
    projU n (S_sc • (fun p : PairIdx n =>
      (1 / 2 : ℝ) * (P42_sym_poly 2 0 p.1.1.val (p.1.2.val - p.1.1.val - 1) (n - 1 - p.1.2.val) -
        P42_sym_poly 2 0 (n - 1 - p.1.2.val) (p.1.2.val - p.1.1.val - 1) p.1.1.val))) =
      S_sc • ((4 : ℝ) • X_sym n + (-1 : ℝ) • Y_sym n) := by
  apply four_sym_hcontr_proj hn
  intro i j h l hij hjh hhl
  dsimp only [P42_sym_poly, A_sym_raw, Y_sym_raw]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pM3,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_add, Nat.cast_mul]
  norm_num
  simp only [nat_choose_two_real, nat_choose_three_real, nat_choose_four_real]
  have hni : i.val < j.val := hij; have hnj : j.val < h.val := hjh
  have hnh : h.val < l.val := hhl; have hnl : l.val < n := l.isLt
  have hs1 : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs2 : ((h.val - i.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs3 : ((l.val - i.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs4 : ((h.val - j.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs5 : ((l.val - j.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs6 : ((l.val - h.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (h.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs7 : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs8 : ((n - 1 - h.val : ℕ) : ℝ) = (n : ℝ) - 1 - (h.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs9 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]; constructor <;> ring

lemma four_sym_contr_4d_0_3 {n : ℕ} (hn : 4 ≤ n) (S_sc : ℝ) :
    projU n (S_sc • (fun p : PairIdx n =>
      (1 / 2 : ℝ) * (P42_sym_poly 3 0 p.1.1.val (p.1.2.val - p.1.1.val - 1) (n - 1 - p.1.2.val) -
        P42_sym_poly 3 0 (n - 1 - p.1.2.val) (p.1.2.val - p.1.1.val - 1) p.1.1.val))) =
      S_sc • ((-2 : ℝ) • X_sym n + (1 : ℝ) • Y_sym n) := by
  apply four_sym_hcontr_proj hn
  intro i j h l hij hjh hhl
  dsimp only [P42_sym_poly, A_sym_raw, Y_sym_raw]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pM3,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_add, Nat.cast_mul]
  norm_num
  simp only [nat_choose_two_real, nat_choose_three_real, nat_choose_four_real]
  have hni : i.val < j.val := hij; have hnj : j.val < h.val := hjh
  have hnh : h.val < l.val := hhl; have hnl : l.val < n := l.isLt
  have hs1 : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs2 : ((h.val - i.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs3 : ((l.val - i.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs4 : ((h.val - j.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs5 : ((l.val - j.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs6 : ((l.val - h.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (h.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs7 : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs8 : ((n - 1 - h.val : ℕ) : ℝ) = (n : ℝ) - 1 - (h.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs9 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]; constructor <;> ring

lemma four_sym_contr_4d_0 {n : ℕ} (hn : 4 ≤ n) (S_sc : ℝ) (r₁ : ℕ) (hr1 : r₁ < 4) :
    let raw : PairVec n := fun p =>
      (1 / 2 : ℝ) * (P42_sym_poly r₁ 0 p.1.1.val (p.1.2.val - p.1.1.val - 1) (n - 1 - p.1.2.val) -
        P42_sym_poly r₁ 0 (n - 1 - p.1.2.val) (p.1.2.val - p.1.1.val - 1) p.1.1.val)
    let c : ℝ × ℝ :=
      if r₁ = 0 then (0, 1) else if r₁ = 1 then (-2, -1) else if r₁ = 2 then (4, -1) else (-2, 1)
    projU n (S_sc • raw) = S_sc • (c.1 • X_sym n + c.2 • Y_sym n) := by
  intro raw c
  rcases (by omega : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3) with rfl | rfl | rfl | rfl
  · exact four_sym_contr_4d_0_0 hn S_sc
  · exact four_sym_contr_4d_0_1 hn S_sc
  · exact four_sym_contr_4d_0_2 hn S_sc
  · exact four_sym_contr_4d_0_3 hn S_sc

lemma four_sym_contr_4d_1_0 {n : ℕ} (hn : 4 ≤ n) (S_sc : ℝ) :
    projU n (S_sc • (fun p : PairIdx n =>
      (1 / 2 : ℝ) * (P42_sym_poly 0 1 p.1.1.val (p.1.2.val - p.1.1.val - 1) (n - 1 - p.1.2.val) -
        P42_sym_poly 0 1 (n - 1 - p.1.2.val) (p.1.2.val - p.1.1.val - 1) p.1.1.val))) =
      S_sc • ((2 : ℝ) • X_sym n + (-1 : ℝ) • Y_sym n) := by
  apply four_sym_hcontr_proj hn
  intro i j h l hij hjh hhl
  dsimp only [P42_sym_poly, A_sym_raw, Y_sym_raw]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pM3,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_add, Nat.cast_mul]
  norm_num
  simp only [nat_choose_two_real, nat_choose_three_real, nat_choose_four_real]
  have hni : i.val < j.val := hij; have hnj : j.val < h.val := hjh
  have hnh : h.val < l.val := hhl; have hnl : l.val < n := l.isLt
  have hs1 : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs2 : ((h.val - i.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs3 : ((l.val - i.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs4 : ((h.val - j.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs5 : ((l.val - j.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs6 : ((l.val - h.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (h.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs7 : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs8 : ((n - 1 - h.val : ℕ) : ℝ) = (n : ℝ) - 1 - (h.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs9 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]; constructor <;> ring

lemma four_sym_contr_4d_1_1 {n : ℕ} (hn : 4 ≤ n) (S_sc : ℝ) :
    projU n (S_sc • (fun p : PairIdx n =>
      (1 / 2 : ℝ) * (P42_sym_poly 1 1 p.1.1.val (p.1.2.val - p.1.1.val - 1) (n - 1 - p.1.2.val) -
        P42_sym_poly 1 1 (n - 1 - p.1.2.val) (p.1.2.val - p.1.1.val - 1) p.1.1.val))) =
      S_sc • ((-4 : ℝ) • X_sym n + (1 : ℝ) • Y_sym n) := by
  apply four_sym_hcontr_proj hn
  intro i j h l hij hjh hhl
  dsimp only [P42_sym_poly, A_sym_raw, Y_sym_raw]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pM3,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_add, Nat.cast_mul]
  norm_num
  simp only [nat_choose_two_real, nat_choose_three_real, nat_choose_four_real]
  have hni : i.val < j.val := hij; have hnj : j.val < h.val := hjh
  have hnh : h.val < l.val := hhl; have hnl : l.val < n := l.isLt
  have hs1 : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs2 : ((h.val - i.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs3 : ((l.val - i.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs4 : ((h.val - j.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs5 : ((l.val - j.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs6 : ((l.val - h.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (h.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs7 : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs8 : ((n - 1 - h.val : ℕ) : ℝ) = (n : ℝ) - 1 - (h.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs9 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]; constructor <;> ring

lemma four_sym_contr_4d_1_2 {n : ℕ} (hn : 4 ≤ n) (S_sc : ℝ) :
    projU n (S_sc • (fun p : PairIdx n =>
      (1 / 2 : ℝ) * (P42_sym_poly 2 1 p.1.1.val (p.1.2.val - p.1.1.val - 1) (n - 1 - p.1.2.val) -
        P42_sym_poly 2 1 (n - 1 - p.1.2.val) (p.1.2.val - p.1.1.val - 1) p.1.1.val))) =
      S_sc • ((2 : ℝ) • X_sym n + (1 : ℝ) • Y_sym n) := by
  apply four_sym_hcontr_proj hn
  intro i j h l hij hjh hhl
  dsimp only [P42_sym_poly, A_sym_raw, Y_sym_raw]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pM3,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_add, Nat.cast_mul]
  norm_num
  simp only [nat_choose_two_real, nat_choose_three_real, nat_choose_four_real]
  have hni : i.val < j.val := hij; have hnj : j.val < h.val := hjh
  have hnh : h.val < l.val := hhl; have hnl : l.val < n := l.isLt
  have hs1 : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs2 : ((h.val - i.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs3 : ((l.val - i.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs4 : ((h.val - j.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs5 : ((l.val - j.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs6 : ((l.val - h.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (h.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs7 : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs8 : ((n - 1 - h.val : ℕ) : ℝ) = (n : ℝ) - 1 - (h.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs9 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]; constructor <;> ring

lemma four_sym_contr_4d_1_3 {n : ℕ} (hn : 4 ≤ n) (S_sc : ℝ) :
    projU n (S_sc • (fun p : PairIdx n =>
      (1 / 2 : ℝ) * (P42_sym_poly 3 1 p.1.1.val (p.1.2.val - p.1.1.val - 1) (n - 1 - p.1.2.val) -
        P42_sym_poly 3 1 (n - 1 - p.1.2.val) (p.1.2.val - p.1.1.val - 1) p.1.1.val))) =
      S_sc • ((0 : ℝ) • X_sym n + (-1 : ℝ) • Y_sym n) := by
  apply four_sym_hcontr_proj hn
  intro i j h l hij hjh hhl
  dsimp only [P42_sym_poly, A_sym_raw, Y_sym_raw]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pM3,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_add, Nat.cast_mul]
  norm_num
  simp only [nat_choose_two_real, nat_choose_three_real, nat_choose_four_real]
  have hni : i.val < j.val := hij; have hnj : j.val < h.val := hjh
  have hnh : h.val < l.val := hhl; have hnl : l.val < n := l.isLt
  have hs1 : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs2 : ((h.val - i.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs3 : ((l.val - i.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs4 : ((h.val - j.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs5 : ((l.val - j.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs6 : ((l.val - h.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (h.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs7 : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs8 : ((n - 1 - h.val : ℕ) : ℝ) = (n : ℝ) - 1 - (h.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs9 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]; constructor <;> ring

lemma four_sym_contr_4d_1 {n : ℕ} (hn : 4 ≤ n) (S_sc : ℝ) (r₁ : ℕ) (hr1 : r₁ < 4) :
    let raw : PairVec n := fun p =>
      (1 / 2 : ℝ) * (P42_sym_poly r₁ 1 p.1.1.val (p.1.2.val - p.1.1.val - 1) (n - 1 - p.1.2.val) -
        P42_sym_poly r₁ 1 (n - 1 - p.1.2.val) (p.1.2.val - p.1.1.val - 1) p.1.1.val)
    let c : ℝ × ℝ :=
      if r₁ = 0 then (2, -1) else if r₁ = 1 then (-4, 1) else if r₁ = 2 then (2, 1) else (0, -1)
    projU n (S_sc • raw) = S_sc • (c.1 • X_sym n + c.2 • Y_sym n) := by
  intro raw c
  rcases (by omega : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3) with rfl | rfl | rfl | rfl
  · exact four_sym_contr_4d_1_0 hn S_sc
  · exact four_sym_contr_4d_1_1 hn S_sc
  · exact four_sym_contr_4d_1_2 hn S_sc
  · exact four_sym_contr_4d_1_3 hn S_sc

lemma four_sym_contr_4s {n : ℕ} (hn : 4 ≤ n) (S_sc : ℝ) (r₁ : ℕ) (hr1 : r₁ < 4) :
    let raw : PairVec n := fun p =>
      (((n : ℝ) - 5) / 4) * (P41_sym_poly r₁ p.1.1.val (p.1.2.val - p.1.1.val - 1) (n - 1 - p.1.2.val) -
        P41_sym_poly r₁ (n - 1 - p.1.2.val) (p.1.2.val - p.1.1.val - 1) p.1.1.val)
    let c : ℝ × ℝ :=
      if r₁ = 0 then (1, 0) else if r₁ = 1 then (-3, 0) else if r₁ = 2 then (3, 0) else (-1, 0)
    projU n (S_sc • raw) = S_sc • (c.1 • X_sym n + c.2 • Y_sym n) := by
  intro raw c
  rcases (by omega : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3) with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [c]
    simp only [Nat.reduceEqDiff]
    simp only [↓reduceIte]
    apply four_sym_hcontr_proj hn
    intro i j h l hij hjh hhl
    dsimp only [raw, P41_sym_poly, A_sym_raw, Y_sym_raw]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pM3,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.cast_add, Nat.cast_mul]
    norm_num
  all_goals
    simp only [nat_choose_two_real]
    (try simp only [nat_choose_three_real])
    have hni : i.val < j.val := hij; have hnj : j.val < h.val := hjh
    have hnh : h.val < l.val := hhl; have hnl : l.val < n := l.isLt
    have hs1 : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs2 : ((h.val - i.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs3 : ((l.val - i.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs4 : ((h.val - j.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (j.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs5 : ((l.val - j.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (j.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs6 : ((l.val - h.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (h.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs7 : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs8 : ((n - 1 - h.val : ℕ) : ℝ) = (n : ℝ) - 1 - (h.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hs9 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]; constructor <;> ring

def Psmall_sym_poly (L1 r1 L2 r2 x y z : ℕ) : ℝ :=
  ((∑ p1 ∈ Finset.range (L1 - r1), ∑ q' ∈ Finset.range (r2 + 1),
    (x.choose (r1 + q') * (r1 + q').choose r1) *
    (y.choose (p1 + (r2 - q')) * (p1 + (r2 - q')).choose p1) *
    (z.choose ((L1 - 1 - r1 - p1) + (L2 - 1 - r2)) *
      ((L1 - 1 - r1 - p1) + (L2 - 1 - r2)).choose (L1 - 1 - r1 - p1)) : ℕ) : ℝ) +
  ((∑ p1 ∈ Finset.range (L2 - r2), ∑ q' ∈ Finset.range (r1 + 1),
    (x.choose (r2 + q') * (r2 + q').choose r2) *
    (y.choose (p1 + (r1 - q')) * (p1 + (r1 - q')).choose p1) *
    (z.choose ((L2 - 1 - r2 - p1) + (L1 - 1 - r1)) *
      ((L2 - 1 - r2 - p1) + (L1 - 1 - r1)).choose (L2 - 1 - r2 - p1)) : ℕ) : ℝ)

lemma four_sym_contr_small {n : ℕ} (hn : 4 ≤ n) (L1 L2 r1 r2 : ℕ)
    (hL1 : L1 = 2 ∨ L1 = 1) (hL2 : L2 = 2 ∨ L2 = 1) (hr1 : r1 < L1) (hr2 : r2 < L2) :
    projU n (fun p : PairIdx n =>
      Psmall_sym_poly L1 r1 L2 r2 p.1.1.val (p.1.2.val - p.1.1.val - 1) (n - 1 - p.1.2.val) -
      Psmall_sym_poly L1 r1 L2 r2 (n - 1 - p.1.2.val) (p.1.2.val - p.1.1.val - 1) p.1.1.val) = 0 := by
  apply projU_eq_zero_of_contrast4_zero hn
  intro i j h l hij hjh hhl
  have hni : i.val < j.val := hij; have hnj : j.val < h.val := hjh
  have hnh : h.val < l.val := hhl; have hnl : l.val < n := l.isLt
  have hs1 : ((j.val - i.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs2 : ((h.val - i.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs3 : ((l.val - i.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (i.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs4 : ((h.val - j.val - 1 : ℕ) : ℝ) = (h.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs5 : ((l.val - j.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (j.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs6 : ((l.val - h.val - 1 : ℕ) : ℝ) = (l.val : ℝ) - (h.val : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs7 : ((n - 1 - j.val : ℕ) : ℝ) = (n : ℝ) - 1 - (j.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs8 : ((n - 1 - h.val : ℕ) : ℝ) = (n : ℝ) - 1 - (h.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hs9 : ((n - 1 - l.val : ℕ) : ℝ) = (n : ℝ) - 1 - (l.val : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rcases hL1 with rfl | rfl <;> rcases hL2 with rfl | rfl
  all_goals
    rcases (by omega : r1 = 0 ∨ r1 = 1) with rfl | rfl <;> rcases (by omega : r2 = 0 ∨ r2 = 1) with rfl | rfl
    all_goals try omega
  all_goals
    dsimp only [Psmall_sym_poly]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.cast_add, Nat.cast_mul]
    norm_num
  all_goals
    (try simp only [nat_choose_two_real])
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]; constructor <;> ring

lemma four_sym_col_rest_same {k m : ℕ}
    (hsum0 : (4 :: (List.replicate k 2 ++ List.replicate m 1)).sum = 4 + 2 * k + m)
    (p : PairIdx (4 + 2 * k + m))
    (h1pos : 1 ≤ fourBlkIdx k p.1.1.val)
    (hbEq : blockOf (4 :: (List.replicate k 2 ++ List.replicate m 1)) hsum0 p.1.1 =
      blockOf (4 :: (List.replicate k 2 ++ List.replicate m 1)) hsum0 p.1.2) :
    let n := 4 + 2 * k + m
    let L0 := 4 :: (List.replicate k 2 ++ List.replicate m 1)
    projU n (revOddPair n (evalRep (rhoPair n 1 (by norm_num)) (K_elem ℝ L0 hsum0) (pairBasis p))) = 0 := by
  intro n L0
  set a₁ := p.1.1
  set a₂ := p.1.2
  have ha12 : a₁ < a₂ := p.2
  have hp_eq : p = ⟨(a₁, a₂), ha12⟩ := Subtype.ext rfl
  set b₁ := blockOf L0 hsum0 a₁
  set b₂ := blockOf L0 hsum0 a₂
  set r₁ := fourRnkIdx k a₁.val
  set r₂ := fourRnkIdx k a₂.val
  rcases four_blockElem_eq k m hsum0 a₁ with ⟨hr₁, he₁⟩
  rcases four_blockElem_eq k m hsum0 a₂ with ⟨hr₂, he₂⟩
  have hb1_val : b₁.val = fourBlkIdx k a₁.val := four_blockOf_val k m hsum0 a₁
  have hb2_val : b₂.val = fourBlkIdx k a₂.val := four_blockOf_val k m hsum0 a₂
  have hb1_pos : 1 ≤ b₁.val := by rw [hb1_val]; exact h1pos
  have hLget : ∀ b : Fin L0.length, L0[b.val] = if b.val = 0 then 4 else if b.val ≤ k then 2 else 1 := by
    intro ⟨v, hv⟩; cases v with
    | zero => rfl
    | succ u =>
        simp only [L0, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hu : u < k
        · rw [List.getElem_append_left (by simp [hu]), List.getElem_replicate, ite_eq_left (by omega)]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate, ite_eq_right (by omega)]
  have hK_pair : ∀ (i j : Fin n) (hij : i < j),
      evalRep (rhoPair n 1 (by norm_num)) (K_elem ℝ L0 hsum0) (pairBasis p) ⟨(i, j), hij⟩ =
        (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = i ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = j } : ℝ) +
        (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = j ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = i } : ℝ) := fun i j hij => by
    conv_lhs => rw [hp_eq]
    rw [evalRep_rhoPair1_K_pairBasis L0 hsum0 ha12 hij, he₁, he₂]
  have hL1_le2 : L0[b₁.val] = 2 ∨ L0[b₁.val] = 1 := by rw [hLget, ite_eq_right (by omega)]; split_ifs <;> tauto
  suffices h0 : revOddPair n (evalRep (rhoPair n 1 (by norm_num)) (K_elem ℝ L0 hsum0) (pairBasis p)) = 0 by
    rw [h0, map_zero]
  have hL1 : L0[b₁.val] = 2 := by
    rcases hL1_le2 with h | h
    · exact h
    · exfalso; have hlt : a₁.val < a₂.val := ha12
      have : b₁.val = b₂.val := congrArg Fin.val hbEq
      rw [hLget, ite_eq_right (by omega)] at h; split_ifs at h with hle
      · omega
      · rw [hb1_val] at hle; rw [hb1_val, hb2_val] at this; unfold fourBlkIdx at hle this; split_ifs at hle this <;> omega
  have hL1_2 : L0[b₂.val] = 2 := by
    rw [hLget, ← congrArg Fin.val hbEq]; rw [hLget] at hL1; exact hL1
  have hr12 : r₁ < r₂ := by
    have hr1_2 : r₁ < 2 := by have := hr₁; rw [hL1] at this; exact this
    have hr2_2 : r₂ < 2 := by have := hr₂; rw [hL1_2] at this; exact this
    have h1 : 4 ≤ a₁.val ∧ a₁.val < 4 + 2 * k := by
      rw [hLget, ite_eq_right (by omega)] at hL1; split_ifs at hL1 with hle
      · rw [hb1_val] at hb1_pos hle; unfold fourBlkIdx at hb1_pos hle; split_ifs at hb1_pos hle <;> omega
      · omega
    have h2 : 4 ≤ a₂.val ∧ a₂.val < 4 + 2 * k := by
      have := congrArg Fin.val hbEq; rw [hb1_val, hb2_val] at this; unfold fourBlkIdx at this; split_ifs at this <;> omega
    have hlt : a₁.val < a₂.val := ha12
    have hdiv : (a₁.val - 4) / 2 = (a₂.val - 4) / 2 := by
      have := congrArg Fin.val hbEq; rw [hb1_val, hb2_val] at this; unfold fourBlkIdx at this; split_ifs at this <;> omega
    dsimp only [r₁, r₂, fourRnkIdx]; rw [ite_eq_right (by omega), ite_eq_left h1.2, ite_eq_right (by omega), ite_eq_left h2.2]; omega
  funext q
  rcases q with ⟨⟨i, j⟩, hij⟩
  rw [revOddPair_apply, hK_pair i j hij,
      hK_pair (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij), Pi.zero_apply]
  have hzero_rev : ∀ x y : Fin n, x < y →
      Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = y ∧
        u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = x } = 0 := fun x y hxy => by
    rw [Fintype.card_eq_zero_iff]; refine ⟨fun ⟨u, hu1, hu2⟩ => ?_⟩
    dsimp only [b₁, b₂, r₁, r₂] at hu1 hu2
    rw [he₁] at hu1; rw [he₂] at hu2
    have hlt := u.2 a₁ a₂ hbEq ha12; rw [hu1, hu2] at hlt; exact lt_asymm hxy hlt
  rw [hzero_rev i j hij, hzero_rev (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
  have hEq_f : Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = i ∧
      u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = j } =
      Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = revPerm n j ∧
        u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = revPerm n i } := by
    have hcast : ∀ (b' : Fin L0.length) (hb' : b' = b₁) (h : r₂ < L0[b'.val]),
        blockElem L0 hsum0 b' r₂ h = blockElem L0 hsum0 b₁ r₂ (hb' ▸ h) := by intro b' hb' h; subst hb'; rfl
    have h1 := card_labeledWord_pair_same_block L0 hsum0 b₁ hr₁ (hbEq ▸ hr₂) hr12 hij
    have h2 := card_labeledWord_pair_same_block L0 hsum0 b₁ hr₁ (hbEq ▸ hr₂) hr12 ((revPerm_lt_iff j i).mpr hij)
    have hr10 : r₁ = 0 := by have t1 := hr₁; have t2 := hr₂; rw [hL1] at t1; rw [hL1_2] at t2; omega
    have hr21 : r₂ = 1 := by have t1 := hr₁; have t2 := hr₂; rw [hL1] at t1; rw [hL1_2] at t2; omega
    have hrhs1 : i.val.choose (fourRnkIdx k a₁.val) * (j.val - i.val - 1).choose (r₂ - fourRnkIdx k a₁.val - 1) *
        (n - 1 - j.val).choose (L0[b₁.val] - 1 - r₂) = 1 := by
      rw [hL1, show fourRnkIdx k a₁.val = 0 from hr10, hr21]; simp
    have hrhs2 : (revPerm n j).val.choose (fourRnkIdx k a₁.val) *
        ((revPerm n i).val - (revPerm n j).val - 1).choose (r₂ - fourRnkIdx k a₁.val - 1) *
        (n - 1 - (revPerm n i).val).choose (L0[b₁.val] - 1 - r₂) = 1 := by
      rw [hL1, show fourRnkIdx k a₁.val = 0 from hr10, hr21]; simp
    rw [hrhs1, one_mul] at h1
    rw [hrhs2, one_mul] at h2
    have hpos : 0 < prodFactCompl L0 {b₁} := prodFactCompl_pos L0 {b₁}
    have hE1 : Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = i ∧
        u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = j } =
        Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = i ∧
          u.1 (blockElem L0 hsum0 b₁ r₂ (hbEq ▸ hr₂)) = j } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by rw [hcast b₂ hbEq.symm hr₂])
    have hE2 : Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = revPerm n j ∧
        u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = revPerm n i } =
        Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = revPerm n j ∧
          u.1 (blockElem L0 hsum0 b₁ r₂ (hbEq ▸ hr₂)) = revPerm n i } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by rw [hcast b₂ hbEq.symm hr₂])
    rw [hE1, hE2]; exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
  rw [hEq_f]; ring

lemma four_sym_col_rest_diff {k m : ℕ}
    (hsum0 : (4 :: (List.replicate k 2 ++ List.replicate m 1)).sum = 4 + 2 * k + m)
    (p : PairIdx (4 + 2 * k + m))
    (h1pos : 1 ≤ fourBlkIdx k p.1.1.val)
    (hbne : blockOf (4 :: (List.replicate k 2 ++ List.replicate m 1)) hsum0 p.1.1 ≠
      blockOf (4 :: (List.replicate k 2 ++ List.replicate m 1)) hsum0 p.1.2) :
    let n := 4 + 2 * k + m
    let L0 := 4 :: (List.replicate k 2 ++ List.replicate m 1)
    projU n (revOddPair n (evalRep (rhoPair n 1 (by norm_num)) (K_elem ℝ L0 hsum0) (pairBasis p))) = 0 := by
  intro n L0
  set a₁ := p.1.1
  set a₂ := p.1.2
  have ha12 : a₁ < a₂ := p.2
  have hp_eq : p = ⟨(a₁, a₂), ha12⟩ := Subtype.ext rfl
  set b₁ := blockOf L0 hsum0 a₁
  set b₂ := blockOf L0 hsum0 a₂
  set r₁ := fourRnkIdx k a₁.val
  set r₂ := fourRnkIdx k a₂.val
  rcases four_blockElem_eq k m hsum0 a₁ with ⟨hr₁, he₁⟩
  rcases four_blockElem_eq k m hsum0 a₂ with ⟨hr₂, he₂⟩
  have hb1_val : b₁.val = fourBlkIdx k a₁.val := four_blockOf_val k m hsum0 a₁
  have hb2_val : b₂.val = fourBlkIdx k a₂.val := four_blockOf_val k m hsum0 a₂
  have hb1_pos : 1 ≤ b₁.val := by rw [hb1_val]; exact h1pos
  have hLget : ∀ b : Fin L0.length, L0[b.val] = if b.val = 0 then 4 else if b.val ≤ k then 2 else 1 := by
    intro ⟨v, hv⟩; cases v with
    | zero => rfl
    | succ u =>
        simp only [L0, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hu : u < k
        · rw [List.getElem_append_left (by simp [hu]), List.getElem_replicate, ite_eq_left (by omega)]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate, ite_eq_right (by omega)]
  have hK_pair : ∀ (i j : Fin n) (hij : i < j),
      evalRep (rhoPair n 1 (by norm_num)) (K_elem ℝ L0 hsum0) (pairBasis p) ⟨(i, j), hij⟩ =
        (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = i ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = j } : ℝ) +
        (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = j ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = i } : ℝ) := fun i j hij => by
    conv_lhs => rw [hp_eq]
    rw [evalRep_rhoPair1_K_pairBasis L0 hsum0 ha12 hij, he₁, he₂]
  have hL1_le2 : L0[b₁.val] = 2 ∨ L0[b₁.val] = 1 := by rw [hLget, ite_eq_right (by omega)]; split_ifs <;> tauto
  have hL2_le2 : L0[b₂.val] = 2 ∨ L0[b₂.val] = 1 := by
    have : b₁.val ≤ b₂.val := by rw [hb1_val, hb2_val]; unfold fourBlkIdx; have : a₁.val < a₂.val := ha12; split_ifs <;> omega
    rw [hLget, ite_eq_right (by omega)]; split_ifs <;> tauto
  let cfac : ℝ := ((n - (L0[b₁.val] + L0[b₂.val])).factorial : ℝ) / (2 * (prodFactCompl L0 {b₁, b₂} : ℝ))
  have hp_ne : (prodFactCompl L0 {b₁, b₂} : ℝ) ≠ 0 := by exact_mod_cast (prodFactCompl_pos L0 {b₁, b₂}).ne'
  have hval : ∀ x y : Fin n, x < y →
      (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = x ∧
          u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = y } : ℝ) +
      (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = y ∧
          u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = x } : ℝ) =
      2 * cfac * Psmall_sym_poly L0[b₁.val] r₁ L0[b₂.val] r₂ x.val (y.val - x.val - 1) (n - 1 - y.val) := by
    intro x y hxy
    have hf1 := card_labeledWord_pair_diff_block L0 hsum0 hbne hr₁ hr₂ hxy
    have hf2 := card_labeledWord_pair_diff_block L0 hsum0 (Ne.symm hbne) hr₂ hr₁ hxy
    have hsw : Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = y ∧
        u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = x } =
        Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = x ∧
          u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = y } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)
    have hprod2 : prodFactCompl L0 {b₂, b₁} = prodFactCompl L0 {b₁, b₂} := by rw [Finset.pair_comm]
    rw [hsw]; rw [hprod2] at hf2
    have h1R := congrArg (Nat.cast (R := ℝ)) hf1
    rw [Nat.cast_mul, Nat.cast_mul] at h1R
    have h2R := congrArg (Nat.cast (R := ℝ)) hf2
    rw [Nat.cast_mul, Nat.cast_mul, add_comm L0[b₂.val] L0[b₁.val]] at h2R
    dsimp only [cfac, Psmall_sym_poly, r₁, r₂]; field_simp [hp_ne] at h1R h2R ⊢; linarith
  have hrev_eq : revOddPair n (evalRep (rhoPair n 1 (by norm_num)) (K_elem ℝ L0 hsum0) (pairBasis p)) =
      cfac • (fun q : PairIdx n =>
        Psmall_sym_poly L0[b₁.val] r₁ L0[b₂.val] r₂ q.1.1.val (q.1.2.val - q.1.1.val - 1) (n - 1 - q.1.2.val) -
        Psmall_sym_poly L0[b₁.val] r₁ L0[b₂.val] r₂ (n - 1 - q.1.2.val) (q.1.2.val - q.1.1.val - 1) q.1.1.val) := by
    funext q
    rcases q with ⟨⟨i, j⟩, hij⟩
    rw [revOddPair_apply, hK_pair i j hij,
        hK_pair (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij),
        hval i j hij, hval (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
    have rg1 : (revPerm n j).val = n - 1 - j.val := revPerm_val n j
    have rg2 : (revPerm n i).val - (revPerm n j).val - 1 = j.val - i.val - 1 := by
      have h1 := revPerm_val n i; have hlt : i.val < j.val := hij; have hj : j.val < n := j.isLt; omega
    have rg3 : n - 1 - (revPerm n i).val = i.val := by
      have h1 := revPerm_val n i; have hi : i.val < n := i.isLt; omega
    rw [rg2, rg1, rg3]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hrev_eq, map_smul, four_sym_contr_small (by omega) L0[b₁.val] L0[b₂.val] r₁ r₂ hL1_le2 hL2_le2 hr₁ hr₂,
    smul_zero]

lemma four_sym_col_rest {k m : ℕ}
    (hsum0 : (4 :: (List.replicate k 2 ++ List.replicate m 1)).sum = 4 + 2 * k + m)
    (p : PairIdx (4 + 2 * k + m))
    (h1pos : 1 ≤ fourBlkIdx k p.1.1.val) :
    let n := 4 + 2 * k + m
    let L0 := 4 :: (List.replicate k 2 ++ List.replicate m 1)
    projU n (revOddPair n (evalRep (rhoPair n 1 (by norm_num)) (K_elem ℝ L0 hsum0) (pairBasis p))) = 0 := by
  by_cases hbEq : blockOf (4 :: (List.replicate k 2 ++ List.replicate m 1)) hsum0 p.1.1 =
      blockOf (4 :: (List.replicate k 2 ++ List.replicate m 1)) hsum0 p.1.2
  · exact four_sym_col_rest_same hsum0 p h1pos hbEq
  · exact four_sym_col_rest_diff hsum0 p h1pos hbEq

/-- Exact column projection formula for EVERY `p : PairIdx (4 + 2k + m)` on reversal-odd `U ⊂ V^+`! -/
lemma four_sym_col_proj {k m : ℕ} (hk : 1 ≤ k) (p : PairIdx (4 + 2 * k + m)) :
    let n := 4 + 2 * k + m
    let S_sc : ℝ := ((n - 6).factorial : ℝ) / ((2 : ℝ) ^ (k - 1))
    projRevOddU n (evalRep (rhoPair n 1 (by norm_num))
      (K_elem ℝ (sortedParts (fourFamilyPartition k m)) (sortedParts_sum (fourFamilyPartition k m)))
      (pairBasis p)) =
      S_sc • ((fourSymCoeff k m p).1 • X_sym n + (fourSymCoeff k m p).2 • Y_sym n) := by
  intro n S_sc
  have hn6 : 6 ≤ n := by omega
  let L0 := 4 :: (List.replicate k 2 ++ List.replicate m 1)
  have hL_eq : sortedParts (fourFamilyPartition k m) = L0 := sortedParts_fourFamily k m
  have hsum0 : L0.sum = n := by rw [← hL_eq]; exact sortedParts_sum (fourFamilyPartition k m)
  have hK_eq : K_elem ℝ (sortedParts (fourFamilyPartition k m)) (sortedParts_sum (fourFamilyPartition k m)) =
      K_elem ℝ L0 hsum0 := by
    have htr : ∀ (L₁ L₂ : List ℕ) (h1 : L₁.sum = n) (h2 : L₂.sum = n), L₁ = L₂ →
        K_elem ℝ L₁ h1 = K_elem ℝ L₂ h2 := by rintro _ _ _ _ rfl; rfl
    exact htr _ _ _ _ hL_eq
  rw [hK_eq, projRevOddU, LinearMap.comp_apply]
  set a₁ := p.1.1
  set a₂ := p.1.2
  have ha12 : a₁ < a₂ := p.2
  have hp_eq : p = ⟨(a₁, a₂), ha12⟩ := Subtype.ext rfl
  set b₁ := blockOf L0 hsum0 a₁
  set b₂ := blockOf L0 hsum0 a₂
  set r₁ := fourRnkIdx k a₁.val
  set r₂ := fourRnkIdx k a₂.val
  rcases four_blockElem_eq k m hsum0 a₁ with ⟨hr₁, he₁⟩
  rcases four_blockElem_eq k m hsum0 a₂ with ⟨hr₂, he₂⟩
  have hb1_val : b₁.val = fourBlkIdx k a₁.val := four_blockOf_val k m hsum0 a₁
  have hb2_val : b₂.val = fourBlkIdx k a₂.val := four_blockOf_val k m hsum0 a₂
  have hLget : ∀ b : Fin L0.length, L0[b.val] = if b.val = 0 then 4 else if b.val ≤ k then 2 else 1 := by
    intro ⟨v, hv⟩; cases v with
    | zero => rfl
    | succ u =>
        simp only [L0, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hu : u < k
        · rw [List.getElem_append_left (by simp [hu]), List.getElem_replicate, ite_eq_left (by omega)]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate, ite_eq_right (by omega)]
  have hK_pair : ∀ (i j : Fin n) (hij : i < j),
      evalRep (rhoPair n 1 (by norm_num)) (K_elem ℝ L0 hsum0) (pairBasis p) ⟨(i, j), hij⟩ =
        (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = i ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = j } : ℝ) +
        (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = j ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = i } : ℝ) := fun i j hij => by
    conv_lhs => rw [hp_eq]
    rw [evalRep_rhoPair1_K_pairBasis L0 hsum0 ha12 hij, he₁, he₂]
  have hrev_gaps : ∀ (i j : Fin n) (hij : i < j),
      (revPerm n j).val = n - 1 - j.val ∧
      (revPerm n i).val - (revPerm n j).val - 1 = j.val - i.val - 1 ∧
      n - 1 - (revPerm n i).val = i.val := fun i j hij => by
    have h1 : (revPerm n j).val = n - 1 - j.val := revPerm_val n j
    have h2 : (revPerm n i).val = n - 1 - i.val := revPerm_val n i
    have hlt : i.val < j.val := hij; have hj : j.val < n := j.isLt
    exact ⟨h1, by omega, by omega⟩
  have h2km1_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ]
    ring
  have hfac4 : ((n - 4).factorial : ℝ) = ((n : ℝ) - 4) * ((n : ℝ) - 5) * ((n - 6).factorial : ℝ) := by
    have h1 : n - 4 = (n - 5) + 1 := by omega
    have h2 : n - 5 = (n - 6) + 1 := by omega
    rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
    have hc2 : ((n - 6 : ℕ) : ℝ) = (n : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [hc2]; ring
  have hfac5 : ((n - 5).factorial : ℝ) = ((n : ℝ) - 5) * ((n - 6).factorial : ℝ) := by
    have h2 : n - 5 = (n - 6) + 1 := by omega
    rw [h2, Nat.factorial_succ]
    have hc2 : ((n - 6 : ℕ) : ℝ) = (n : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [hc2]; ring
  by_cases h44 : b₁.val = 0 ∧ b₂.val = 0
  · -- CLASS 1: Both in 4-block (`0 <= r₁ < r₂ < 4`)
    have hbEq : b₁ = b₂ := Fin.ext (h44.1.trans h44.2.symm)
    have hL4 : L0[b₁.val] = 4 := by rw [hLget, ite_eq_left h44.1]
    have hL4_2 : L0[b₂.val] = 4 := by rw [hLget, ite_eq_left h44.2]
    have hr12 : r₁ < r₂ := by
      have h1 : a₁.val < 4 := by unfold fourBlkIdx at hb1_val; split_ifs at hb1_val <;> omega
      have h2 : a₂.val < 4 := by unfold fourBlkIdx at hb2_val; split_ifs at hb2_val <;> omega
      have hlt : a₁.val < a₂.val := ha12
      dsimp only [r₁, r₂, fourRnkIdx]; rw [ite_eq_left h1, ite_eq_left h2]; exact hlt
    have hr2lt : r₂ < 4 := by rw [← hL4_2]; exact hr₂
    have hprod : (prodFactCompl L0 {b₁} : ℝ) = (2 : ℝ) ^ k := by
      have hp := four_prodFactCompl k m {b₁}; dsimp only at hp
      have h0in : (⟨0, by simp [L0]⟩ : Fin L0.length) ∈ ({b₁} : Finset (Fin L0.length)) :=
        Finset.mem_singleton.mpr (Fin.ext h44.1.symm)
      have hnd : (({b₁} : Finset (Fin L0.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro b hb; rw [Finset.mem_singleton.mp hb]; omega
      rw [ite_eq_left h0in, hnd, pow_zero, one_mul, Nat.sub_zero] at hp; exact_mod_cast hp
    have hrev_eq : revOddPair n (evalRep (rhoPair n 1 (by norm_num)) (K_elem ℝ L0 hsum0) (pairBasis p)) =
        S_sc • (((((n : ℝ) - 4) * ((n : ℝ) - 5)) / 4) •
          (pM3 n r₁ (r₂ - r₁ - 1) (3 - r₂) - pM3 n (3 - r₂) (r₂ - r₁ - 1) r₁)) := by
      funext q
      rcases q with ⟨⟨i, j⟩, hij⟩
      rw [revOddPair_apply, hK_pair i j hij,
          hK_pair (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
      have hcard_zero : ∀ x y : Fin n, x < y →
          Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = y ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = x } = 0 := fun x y hxy => by
        rw [Fintype.card_eq_zero_iff]; refine ⟨fun ⟨u, hu1, hu2⟩ => ?_⟩
        dsimp only [b₁, b₂, r₁, r₂] at hu1 hu2
        rw [he₁] at hu1; rw [he₂] at hu2
        have hlt := u.2 a₁ a₂ hbEq ha12; rw [hu1, hu2] at hlt; exact lt_asymm hxy hlt
      rw [hcard_zero i j hij, hcard_zero (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
      simp only [Nat.cast_zero, add_zero]
      have hcard_same : ∀ x y : Fin n, x < y →
          (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = x ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = y } : ℝ) =
          S_sc * (((n : ℝ) - 4) * ((n : ℝ) - 5) / 2) *
            ((x.val.choose r₁ : ℝ) * ((y.val - x.val - 1).choose (r₂ - r₁ - 1) : ℝ) *
              ((n - 1 - y.val).choose (3 - r₂) : ℝ)) := by
        intro x y hxy
        have hc := card_labeledWord_pair_same_block L0 hsum0 b₁ hr₁ (hbEq ▸ hr₂) hr12 hxy
        have hcast : ∀ (b' : Fin L0.length) (hb' : b' = b₁) (h : r₂ < L0[b'.val]),
            blockElem L0 hsum0 b' r₂ h = blockElem L0 hsum0 b₁ r₂ (hb' ▸ h) := by intro b' hb' h; subst hb'; rfl
        have hEq_card : Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = x ∧
            u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = y } =
            Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = x ∧
              u.1 (blockElem L0 hsum0 b₁ r₂ (hbEq ▸ hr₂)) = y } :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by rw [hcast b₂ hbEq.symm hr₂])
        rw [hEq_card]
        have hcR : (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = x ∧
            u.1 (blockElem L0 hsum0 b₁ r₂ (hbEq ▸ hr₂)) = y } : ℝ) * (prodFactCompl L0 {b₁} : ℝ) =
            ((x.val.choose r₁ : ℝ) * ((y.val - x.val - 1).choose (r₂ - r₁ - 1) : ℝ) *
              ((n - 1 - y.val).choose (L0[b₁.val] - 1 - r₂) : ℝ)) * ((n - L0[b₁.val]).factorial : ℝ) := by
          exact_mod_cast hc
        rw [hprod, hL4, show 4 - 1 - r₂ = 3 - r₂ by omega, hfac4, h2pow] at hcR
        dsimp only [S_sc]; field_simp [h2km1_ne] at hcR ⊢; linarith
      rw [hcard_same i j hij, hcard_same (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
      rcases hrev_gaps i j hij with ⟨rg1, rg2, rg3⟩
      rw [rg2, rg1, rg3]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pM3]; ring
    rw [hrev_eq]
    have hcoeff_eq : fourSymCoeff k m p =
        if r₁ = 0 ∧ r₂ = 1 then ((n : ℝ) - 4, 0)
        else if r₁ = 0 ∧ r₂ = 2 then (-2 * ((n : ℝ) - 4), 0)
        else if r₁ = 1 ∧ r₂ = 3 then (2 * ((n : ℝ) - 4), 0)
        else if r₁ = 2 ∧ r₂ = 3 then (-((n : ℝ) - 4), 0)
        else (0, 0) := by
      dsimp only [fourSymCoeff]; rw [← hb1_val, ← hb2_val, ite_eq_left h44]
    rw [hcoeff_eq]
    exact four_sym_contr_44 (by omega) S_sc r₁ r₂ hr12 hr2lt
  · have h4d_or : (b₁.val = 0 ∧ 1 ≤ b₂.val ∧ b₂.val ≤ k) ∨ (b₁.val = 0 ∧ k < b₂.val) ∨ (1 ≤ b₁.val) := by
      have : b₁.val ≤ b₂.val := by
        rw [hb1_val, hb2_val]; unfold fourBlkIdx; have : a₁.val < a₂.val := ha12; split_ifs <;> omega
      omega
    rcases h4d_or with ⟨hb10, hb2_1, hb2_k⟩ | ⟨hb10, hb2_s⟩ | hb1_pos
    · -- CLASS 2: 4-block + double
      have hbne : b₁ ≠ b₂ := fun h => by have := congrArg Fin.val h; omega
      have hL1 : L0[b₁.val] = 4 := by rw [hLget, ite_eq_left hb10]
      have hL2 : L0[b₂.val] = 2 := by rw [hLget, ite_eq_right (by omega), ite_eq_left hb2_k]
      have hr1_lt : r₁ < 4 := by rw [← hL1]; exact hr₁
      have hr2_lt : r₂ < 2 := by rw [← hL2]; exact hr₂
      have hprod : (prodFactCompl L0 {b₁, b₂} : ℝ) = (2 : ℝ) ^ (k - 1) := by
        have hp := four_prodFactCompl k m {b₁, b₂}; dsimp only at hp
        have h0in' : (⟨0, by simp [L0]⟩ : Fin L0.length) ∈ ({b₁, b₂} : Finset (Fin L0.length)) :=
          Finset.mem_insert.mpr (Or.inl (Fin.ext hb10.symm))
        have hnd : (({b₁, b₂} : Finset (Fin L0.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)).card = 1 := by
          have hEq : ({b₁, b₂} : Finset (Fin L0.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k) = {b₂} := by
            ext b; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h1, _⟩; · omega
              rfl
            · rintro rfl; exact ⟨Or.inr rfl, hb2_1, hb2_k⟩
          rw [hEq, Finset.card_singleton]
        rw [ite_eq_left h0in', hnd, pow_zero, one_mul] at hp; exact_mod_cast hp
      let raw42 : PairVec n := fun q =>
        (1 / 2 : ℝ) * (P42_sym_poly r₁ r₂ q.1.1.val (q.1.2.val - q.1.1.val - 1) (n - 1 - q.1.2.val) -
          P42_sym_poly r₁ r₂ (n - 1 - q.1.2.val) (q.1.2.val - q.1.1.val - 1) q.1.1.val)
      have hrev_eq : revOddPair n (evalRep (rhoPair n 1 (by norm_num)) (K_elem ℝ L0 hsum0) (pairBasis p)) =
          S_sc • raw42 := by
        funext q
        rcases q with ⟨⟨i, j⟩, hij⟩
        rw [revOddPair_apply, hK_pair i j hij,
            hK_pair (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
        have hsum_eval : ∀ x y : Fin n, x < y →
            (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = x ∧
                u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = y } : ℝ) +
            (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = y ∧
                u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = x } : ℝ) =
            S_sc * P42_sym_poly r₁ r₂ x.val (y.val - x.val - 1) (n - 1 - y.val) := by
          intro x y hxy
          have hf1 := card_labeledWord_pair_diff_block L0 hsum0 hbne hr₁ hr₂ hxy
          have hf2 := card_labeledWord_pair_diff_block L0 hsum0 hbne.symm hr₂ hr₁ hxy
          have hswap_card : Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = y ∧
              u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = x } =
              Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = x ∧
                u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = y } :=
            Fintype.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)
          have hprod2 : prodFactCompl L0 {b₂, b₁} = prodFactCompl L0 {b₁, b₂} := by rw [Finset.pair_comm]
          rw [hswap_card]; rw [hprod2] at hf2
          have hf1R : (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = x ∧
              u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = y } : ℝ) * (prodFactCompl L0 {b₁, b₂} : ℝ) =
              ((∑ p1 ∈ Finset.range (4 - r₁), ∑ q' ∈ Finset.range (r₂ + 1),
                (x.val.choose (r₁ + q') * (r₁ + q').choose r₁) *
                ((y.val - x.val - 1).choose (p1 + (r₂ - q')) * (p1 + (r₂ - q')).choose p1) *
                ((n - 1 - y.val).choose ((3 - r₁ - p1) + (1 - r₂)) * ((3 - r₁ - p1) + (1 - r₂)).choose (3 - r₁ - p1)) : ℕ) : ℝ) *
              ((n - 6).factorial : ℝ) := by
            rw [hL1, hL2] at hf1; exact_mod_cast hf1
          have hf2R : (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = x ∧
              u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = y } : ℝ) * (prodFactCompl L0 {b₁, b₂} : ℝ) =
              ((∑ p1 ∈ Finset.range (2 - r₂), ∑ q' ∈ Finset.range (r₁ + 1),
                (x.val.choose (r₂ + q') * (r₂ + q').choose r₂) *
                ((y.val - x.val - 1).choose (p1 + (r₁ - q')) * (p1 + (r₁ - q')).choose p1) *
                ((n - 1 - y.val).choose ((1 - r₂ - p1) + (3 - r₁)) * ((1 - r₂ - p1) + (3 - r₁)).choose (1 - r₂ - p1)) : ℕ) : ℝ) *
              ((n - 6).factorial : ℝ) := by
            rw [hL1, hL2, show 2 + 4 = 6 by decide] at hf2; exact_mod_cast hf2
          rw [hprod] at hf1R hf2R
          dsimp only [S_sc, P42_sym_poly]; field_simp [h2km1_ne] at hf1R hf2R ⊢; linarith
        rw [hsum_eval i j hij, hsum_eval (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
        rcases hrev_gaps i j hij with ⟨rg1, rg2, rg3⟩
        rw [rg2, rg1, rg3]
        simp only [Pi.smul_apply, smul_eq_mul, raw42]; ring
      rw [hrev_eq]
      have hcoeff_eq : fourSymCoeff k m p =
          if r₂ = 0 then
            if r₁ = 0 then (0, 1) else if r₁ = 1 then (-2, -1) else if r₁ = 2 then (4, -1) else (-2, 1)
          else
            if r₁ = 0 then (2, -1) else if r₁ = 1 then (-4, 1) else if r₁ = 2 then (2, 1) else (0, -1) := by
        dsimp only [fourSymCoeff]; rw [← hb1_val, ← hb2_val, ite_eq_right h44, ite_eq_left ⟨hb10, hb2_1, hb2_k⟩]
      rw [hcoeff_eq]
      rcases (by omega : r₂ = 0 ∨ r₂ = 1) with hr2_0 | hr2_1
      · dsimp only [raw42]; rw [hr2_0]; simp only [↓reduceIte]
        exact four_sym_contr_4d_0 (by omega) S_sc r₁ hr1_lt
      · dsimp only [raw42]; rw [hr2_1]; simp only [Nat.one_ne_zero, ↓reduceIte]
        exact four_sym_contr_4d_1 (by omega) S_sc r₁ hr1_lt
    · -- CLASS 3: 4-block + singleton
      have hbne : b₁ ≠ b₂ := fun h => by have := congrArg Fin.val h; omega
      have hL1 : L0[b₁.val] = 4 := by rw [hLget, ite_eq_left hb10]
      have hL2 : L0[b₂.val] = 1 := by rw [hLget, ite_eq_right (by omega), ite_eq_right (by omega)]
      have hr1_lt : r₁ < 4 := by have := hr₁; rw [hL1] at this; exact this
      have hr2_0 : r₂ = 0 := by have := hr₂; rw [hL2] at this; omega
      have hprod : (prodFactCompl L0 {b₁, b₂} : ℝ) = (2 : ℝ) ^ k := by
        have hp := four_prodFactCompl k m {b₁, b₂}; dsimp only at hp
        have h0in' : (⟨0, by simp [L0]⟩ : Fin L0.length) ∈ ({b₁, b₂} : Finset (Fin L0.length)) :=
          Finset.mem_insert.mpr (Or.inl (Fin.ext hb10.symm))
        have hnd : (({b₁, b₂} : Finset (Fin L0.length)).filter (fun b => 1 ≤ b.val ∧ b.val ≤ k)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro b hb; rcases Finset.mem_insert.mp hb with rfl | hb2
          · omega
          · rw [Finset.mem_singleton.mp hb2]; omega
        rw [ite_eq_left h0in', hnd, pow_zero, one_mul, Nat.sub_zero] at hp; exact_mod_cast hp
      let raw41 : PairVec n := fun q =>
        (((n : ℝ) - 5) / 4) * (P41_sym_poly r₁ q.1.1.val (q.1.2.val - q.1.1.val - 1) (n - 1 - q.1.2.val) -
          P41_sym_poly r₁ (n - 1 - q.1.2.val) (q.1.2.val - q.1.1.val - 1) q.1.1.val)
      have hrev_eq : revOddPair n (evalRep (rhoPair n 1 (by norm_num)) (K_elem ℝ L0 hsum0) (pairBasis p)) =
          S_sc • raw41 := by
        funext q
        rcases q with ⟨⟨i, j⟩, hij⟩
        rw [revOddPair_apply, hK_pair i j hij,
            hK_pair (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
        have hsum_eval : ∀ x y : Fin n, x < y →
            (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = x ∧
                u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = y } : ℝ) +
            (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = y ∧
                u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = x } : ℝ) =
            S_sc * (((n : ℝ) - 5) / 2) * P41_sym_poly r₁ x.val (y.val - x.val - 1) (n - 1 - y.val) := by
          intro x y hxy
          have hf1 := card_labeledWord_pair_diff_block L0 hsum0 hbne hr₁ hr₂ hxy
          have hf2 := card_labeledWord_pair_diff_block L0 hsum0 hbne.symm hr₂ hr₁ hxy
          have hswap_card : Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = y ∧
              u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = x } =
              Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = x ∧
                u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = y } :=
            Fintype.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)
          have hprod2 : prodFactCompl L0 {b₂, b₁} = prodFactCompl L0 {b₁, b₂} := by rw [Finset.pair_comm]
          rw [hswap_card]; rw [hprod2] at hf2
          have hf1R : (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = x ∧
              u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = y } : ℝ) * (prodFactCompl L0 {b₁, b₂} : ℝ) =
              ((∑ p1 ∈ Finset.range (4 - r₁), x.val.choose r₁ * (y.val - x.val - 1).choose p1 *
                (n - 1 - y.val).choose (3 - r₁ - p1) : ℕ) : ℝ) * ((n - 5).factorial : ℝ) := by
            have hr2' : fourRnkIdx k a₂.val = 0 := hr2_0
            rw [hL1, hL2] at hf1
            have hsum_eq : (∑ p1 ∈ Finset.range (4 - fourRnkIdx k a₁.val), ∑ q' ∈ Finset.range (fourRnkIdx k a₂.val + 1),
                (x.val.choose (fourRnkIdx k a₁.val + q') * (fourRnkIdx k a₁.val + q').choose (fourRnkIdx k a₁.val)) *
                ((y.val - x.val - 1).choose (p1 + (fourRnkIdx k a₂.val - q')) * (p1 + (fourRnkIdx k a₂.val - q')).choose p1) *
                ((n - 1 - y.val).choose ((4 - 1 - fourRnkIdx k a₁.val - p1) + (1 - 1 - fourRnkIdx k a₂.val)) *
                  ((4 - 1 - fourRnkIdx k a₁.val - p1) + (1 - 1 - fourRnkIdx k a₂.val)).choose (4 - 1 - fourRnkIdx k a₁.val - p1))) =
                ∑ p1 ∈ Finset.range (4 - r₁), x.val.choose r₁ * (y.val - x.val - 1).choose p1 *
                  (n - 1 - y.val).choose (3 - r₁ - p1) := by
              rw [hr2']; dsimp only [r₁]; simp
            rw [hsum_eq] at hf1; exact_mod_cast hf1
          have hf2R : (Fintype.card { u : LabeledWord L0 hsum0 // u.1 (blockElem L0 hsum0 b₂ r₂ hr₂) = x ∧
              u.1 (blockElem L0 hsum0 b₁ r₁ hr₁) = y } : ℝ) * (prodFactCompl L0 {b₁, b₂} : ℝ) =
              ((∑ q' ∈ Finset.range (r₁ + 1), x.val.choose q' * (y.val - x.val - 1).choose (r₁ - q') *
                (n - 1 - y.val).choose (3 - r₁) : ℕ) : ℝ) * ((n - 5).factorial : ℝ) := by
            have hr2' : fourRnkIdx k a₂.val = 0 := hr2_0
            rw [hL1, hL2, show 1 + 4 = 5 by decide] at hf2
            have hsum_eq : (∑ p1 ∈ Finset.range (1 - fourRnkIdx k a₂.val), ∑ q' ∈ Finset.range (fourRnkIdx k a₁.val + 1),
                (x.val.choose (fourRnkIdx k a₂.val + q') * (fourRnkIdx k a₂.val + q').choose (fourRnkIdx k a₂.val)) *
                ((y.val - x.val - 1).choose (p1 + (fourRnkIdx k a₁.val - q')) * (p1 + (fourRnkIdx k a₁.val - q')).choose p1) *
                ((n - 1 - y.val).choose ((1 - 1 - fourRnkIdx k a₂.val - p1) + (4 - 1 - fourRnkIdx k a₁.val)) *
                  ((1 - 1 - fourRnkIdx k a₂.val - p1) + (4 - 1 - fourRnkIdx k a₁.val)).choose (1 - 1 - fourRnkIdx k a₂.val - p1))) =
                ∑ q' ∈ Finset.range (r₁ + 1), x.val.choose q' * (y.val - x.val - 1).choose (r₁ - q') *
                  (n - 1 - y.val).choose (3 - r₁) := by
              rw [hr2']; dsimp only [r₁]; simp
            rw [hsum_eq] at hf2; exact_mod_cast hf2
          rw [hprod, h2pow, hfac5] at hf1R hf2R
          dsimp only [S_sc, P41_sym_poly]; field_simp [h2km1_ne] at hf1R hf2R ⊢; linarith
        rw [hsum_eval i j hij, hsum_eval (revPerm n j) (revPerm n i) ((revPerm_lt_iff j i).mpr hij)]
        rcases hrev_gaps i j hij with ⟨rg1, rg2, rg3⟩
        rw [rg2, rg1, rg3]
        simp only [Pi.smul_apply, smul_eq_mul, raw41]; ring
      rw [hrev_eq]
      have hcoeff_eq : fourSymCoeff k m p =
          if r₁ = 0 then (1, 0) else if r₁ = 1 then (-3, 0) else if r₁ = 2 then (3, 0) else (-1, 0) := by
        dsimp only [fourSymCoeff]; rw [← hb1_val, ← hb2_val, ite_eq_right h44, ite_eq_right (by omega), ite_eq_left ⟨hb10, hb2_s⟩]
      rw [hcoeff_eq]
      exact four_sym_contr_4s (by omega) S_sc r₁ hr1_lt
    · -- CLASS 4: Neither token in 4-block (`1 <= b₁.val <= b₂.val`) -> projection onto `U` is 0!
      have hcoeff_eq : fourSymCoeff k m p = (0, 0) := by
        dsimp only [fourSymCoeff]; rw [← hb1_val, ← hb2_val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hcoeff_eq, zero_smul, zero_smul, add_zero, smul_zero]
      exact four_sym_col_rest hsum0 p (by rw [← hb1_val]; exact hb1_pos)

/-- Symmetric-pair discriminant integer `F(n, k)` from `paper.tex` `eq:S1`. -/
def F_fourSym (n k : ℕ) : ℕ :=
  (15 * (n - 4) + 10 * k * (n - 3)) ^ 2 + 96 * k ^ 2 * (n + 3) * (n - 2)

/-- **Master Symmetric Discriminant Criterion (`eq:S1`)**:
if `1 <= k` and `F_fourSym (4 + 2 * k + m) k` is NOT a perfect square, then
`HasIrrationalEigenvalue (fourFamilyPartition k m)` holds! -/
theorem four_sym_irrational_of_nonsquare {k m : ℕ} (hk : 1 ≤ k)
    (hnsq : ¬ IsSquare (F_fourSym (4 + 2 * k + m) k)) :
    HasIrrationalEigenvalue (fourFamilyPartition k m) := by
  set n := 4 + 2 * k + m
  have hn6 : 6 ≤ n := by omega
  let S_q : ℚ := ((n - 6).factorial : ℚ) / ((2 : ℚ) ^ (k - 1))
  have hS_pos : (0 : ℚ) < S_q := div_pos (by exact_mod_cast Nat.factorial_pos _) (by positivity)
  let c_scale : ℚ := (D_factor (fourFamilyPartition k m) : ℚ) / S_q ^ 2
  have hc_pos : (0 : ℚ) < c_scale := div_pos (by exact_mod_cast D_factor_pos _) (sq_pos_of_pos hS_pos)
  let v : Fin 2 → PairVec n := ![X_sym n, Y_sym n]
  have hvQ : ∀ a : Fin 2, projRevOddU n (v a) = v a := fun a => by
    fin_cases a
    · exact projRevOddU_X_sym (by omega)
    · exact projRevOddU_Y_sym (by omega)
  have hGram : ∀ u w : PairVec n,
      (c_scale : ℝ) * vecDot u (evalRep (rhoPair n 1 (by norm_num)) (nu ℝ (fourFamilyPartition k m)) (projRevOddU n w)) =
        ∑ a : Fin 2, ∑ b : Fin 2, (W_fourSym_mat k n a b : ℝ) * vecDot (v a) u * vecDot (v b) w := by
    intro u w
    have hcols := vecDot_evalRep_nu_gram (rhoPair n 1 (by norm_num))
      (fun g x y => pairDot_rhoPair (by norm_num) g x y)
      (fourFamilyPartition k m) (projRevOddU n) (projRevOddU_symm (by omega))
      (projRevOddU_idem (by omega)) (projRevOddU_comm_evalRep_nu (by omega) _) u w
    have hS_cast : (S_q : ℝ) = ((n - 6).factorial : ℝ) / ((2 : ℝ) ^ (k - 1)) := by
      dsimp only [S_q]; push_cast; rfl
    have hS2_ne : (S_q : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast ne_of_gt hS_pos)
    have hstd_eq : ∀ p : PairIdx n, stdBasis p = pairBasis p := fun _ => rfl
    have hterm : ∀ p : PairIdx n,
        vecDot (projRevOddU n (evalRep (rhoPair n 1 (by norm_num))
          (K_elem ℝ (sortedParts (fourFamilyPartition k m)) (sortedParts_sum (fourFamilyPartition k m)))
          (stdBasis p))) u *
        vecDot (projRevOddU n (evalRep (rhoPair n 1 (by norm_num))
          (K_elem ℝ (sortedParts (fourFamilyPartition k m)) (sortedParts_sum (fourFamilyPartition k m)))
          (stdBasis p))) w =
        (S_q : ℝ) ^ 2 *
          (((fourSymCoeff k m p).1 * (fourSymCoeff k m p).1) * (vecDot (v 0) u * vecDot (v 0) w) +
           ((fourSymCoeff k m p).1 * (fourSymCoeff k m p).2) * (vecDot (v 0) u * vecDot (v 1) w) +
           ((fourSymCoeff k m p).1 * (fourSymCoeff k m p).2) * (vecDot (v 1) u * vecDot (v 0) w) +
           ((fourSymCoeff k m p).2 * (fourSymCoeff k m p).2) * (vecDot (v 1) u * vecDot (v 1) w)) := by
      intro p
      rw [hstd_eq p, four_sym_col_proj hk p, ← hS_cast, vecDot_smul_left, vecDot_smul_left, vecDot_add_left,
        vecDot_add_left, vecDot_smul_left, vecDot_smul_left, vecDot_smul_left, vecDot_smul_left]
      dsimp only [v]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [Finset.sum_congr rfl fun p _ => hterm p, ← Finset.mul_sum] at hcols
    rcases four_sym_coeff_sums k m with ⟨h00, h01, h11⟩
    have hsum_exp :
        (∑ p : PairIdx n,
          (((fourSymCoeff k m p).1 * (fourSymCoeff k m p).1) * (vecDot (v 0) u * vecDot (v 0) w) +
           ((fourSymCoeff k m p).1 * (fourSymCoeff k m p).2) * (vecDot (v 0) u * vecDot (v 1) w) +
           ((fourSymCoeff k m p).1 * (fourSymCoeff k m p).2) * (vecDot (v 1) u * vecDot (v 0) w) +
           ((fourSymCoeff k m p).2 * (fourSymCoeff k m p).2) * (vecDot (v 1) u * vecDot (v 1) w))) =
        (W_fourSym_mat k n 0 0 : ℝ) * (vecDot (v 0) u * vecDot (v 0) w) +
        (W_fourSym_mat k n 0 1 : ℝ) * (vecDot (v 0) u * vecDot (v 1) w) +
        (W_fourSym_mat k n 0 1 : ℝ) * (vecDot (v 1) u * vecDot (v 0) w) +
        (W_fourSym_mat k n 1 1 : ℝ) * (vecDot (v 1) u * vecDot (v 1) w) := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [h00, h01, h11]
    rw [hsum_exp] at hcols
    have hc_cast : (c_scale : ℝ) = (D_factor (fourFamilyPartition k m) : ℝ) / (S_q : ℝ) ^ 2 := by
      dsimp only [c_scale]; push_cast; rfl
    rw [hc_cast, div_mul_eq_mul_div, hcols, mul_div_cancel_left₀ _ hS2_ne]
    simp only [Fin.sum_univ_two, W_fourSym_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  let g_q : ℚ := ((n : ℚ) - 5) ^ 2 * ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) *
    ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) / (8 * 5040 * ((n : ℚ) - 2))
  let q : ℚ := 2 * g_q * ((n : ℚ) - 2) / 3
  have hq_pos : (0 : ℚ) < q := by
    have hn' : (6 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn6
    have : (0 : ℚ) < (n : ℚ) - 1 := by linarith
    have : (0 : ℚ) < (n : ℚ) - 2 := by linarith
    have : (0 : ℚ) < (n : ℚ) - 3 := by linarith
    have : (0 : ℚ) < (n : ℚ) - 4 := by linarith
    have : (0 : ℚ) < (n : ℚ) - 5 := by linarith
    dsimp only [q, g_q]; positivity
  have hF_cast : (F_fourSym n k : ℚ) =
      (15 * ((n : ℚ) - 4) + 10 * (k : ℚ) * ((n : ℚ) - 3)) ^ 2 +
        96 * (k : ℚ) ^ 2 * ((n : ℚ) + 3) * ((n : ℚ) - 2) := by
    unfold F_fourSym
    have h4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
    have h3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [h4, h3, h2]
  have hΔ_eq :
      let M := W_fourSym_mat k n * G_fourSym_mat n
      (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) =
        q ^ 2 * (F_fourSym n k : ℚ) := by
    rw [hF_cast]
    simp only [W_fourSym_mat, G_fourSym_mat, q, g_q, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hn' : (6 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn6
    have hne2 : (n : ℚ) - 2 ≠ 0 := by linarith
    field_simp [hne2]; ring
  have hF_pos : 0 < F_fourSym n k := by
    unfold F_fourSym
    have h2 : 0 < n - 2 := by omega
    have : 0 < 96 * k ^ 2 * (n + 3) * (n - 2) := by positivity
    omega
  have hΔpos :
      let M := W_fourSym_mat k n * G_fourSym_mat n
      (0 : ℚ) < (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    dsimp only at hΔ_eq ⊢; rw [hΔ_eq]
    exact mul_pos (sq_pos_of_pos hq_pos) (by exact_mod_cast hF_pos)
  have hnsqZ : ¬ IsSquare (F_fourSym n k : ℤ) := by
    rintro ⟨y, hy⟩
    apply hnsq
    refine ⟨y.natAbs, ?_⟩
    exact Nat.cast_injective (R := ℤ) (by push_cast; rw [← sq, sq_abs, sq, ← hy])
  have hΔnsq :
      let M := W_fourSym_mat k n * G_fourSym_mat n
      ¬ IsSquare ((M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)) := by
    dsimp only at hΔ_eq ⊢; rw [hΔ_eq]
    apply not_isSquare_of_mul_sq (r := q⁻¹)
    have hqne : q ≠ 0 := ne_of_gt hq_pos
    have hsimp : (q⁻¹) ^ 2 * (q ^ 2 * (F_fourSym n k : ℚ)) = (F_fourSym n k : ℚ) := by field_simp [hqne]
    rw [hsimp]
    exact not_isSquare_rat_of_int hnsqZ
  exact (exists_two_irrational_eigs_of_gram_weight (rhoPair n 1 (by norm_num)) (fourFamilyPartition k m)
    (projRevOddU n) v hvQ (W_fourSym_mat k n) (G_fourSym_mat n) (four_sym_gram hn6)
    (G_fourSym_mat_det_pos hn6) c_scale hc_pos hGram hΔpos hΔnsq).2

/-- Contrapositive: having an integral spectrum for `(4, 2^k, 1^m)` forces `F_fourSym n k` to be a square. -/
theorem four_integral_implies_F_square {k m : ℕ} (hk : 1 ≤ k)
    (hint : HasIntegralSpectrum (fourFamilyPartition k m)) :
    IsSquare (F_fourSym (4 + 2 * k + m) k) := by
  by_contra hnsq
  exact not_hasIntegralSpectrum_of_irrational (four_sym_irrational_of_nonsquare hk hnsq) hint

end FourSymGramWeight

/-! ## Section 3: Divisor Criterion, Elementary `O(N (1 + log N)^15)` Bound, and Density-One Theorem -/

section DivisorDensity

/-- Leading linear factor `a_0(n) = 7n - 9` in completing the square (`eq:S3`). -/
def a0_four (n : ℕ) : ℕ := 7 * n - 9

/-- Linear shift `b_0(n) = 75(n - 4)(n - 3)` in completing the square (`eq:S3`). -/
def b0_four (n : ℕ) : ℕ := 75 * (n - 4) * (n - 3)

/-- Constant divisor target `C(n) = 5400(n - 4)^2(n + 3)(n - 2)` in `eq:S3`. -/
def C_four (n : ℕ) : ℕ := 5400 * (n - 4) ^ 2 * (n + 3) * (n - 2)

lemma completing_square_fourSym {n k : ℕ} (hn : 6 ≤ n) :
    (a0_four n) ^ 2 * F_fourSym n k = (2 * (a0_four n) ^ 2 * k + b0_four n) ^ 2 + C_four n := by
  refine Nat.cast_injective (R := ℤ) ?_
  unfold a0_four b0_four C_four F_fourSym
  have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have h3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
  have h4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
  have h9 : ((7 * n - 9 : ℕ) : ℤ) = 7 * (n : ℤ) - 9 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  push_cast; rw [h2, h3, h4, h9]; ring

/-- **Exact Divisor-Pair Parametrization (`eq:S3` in `paper.tex` Section 6.6)**:
for `n >= 6` and `k >= 1`, `F_fourSym n k` is a perfect square if and only if there is a positive
divisor pair `u * v = C_four n` (`u < v`) recovering `k` and `y = (u + v) / (2 * a0_four n)`. -/
theorem four_sym_divisor_criterion_iff {n k : ℕ} (hn : 6 ≤ n) (hk : 1 ≤ k) :
    IsSquare (F_fourSym n k) ↔
      ∃ u v : ℕ, 0 < u ∧ u < v ∧ u * v = C_four n ∧
        4 * (a0_four n) ^ 2 * k + 2 * b0_four n + u = v ∧
        (2 * a0_four n) ∣ (u + v) := by
  have ha0 : 0 < a0_four n := by unfold a0_four; omega
  have hCpos : 0 < C_four n := by
    unfold C_four
    have h4 : 0 < n - 4 := by omega
    have h2 : 0 < n - 2 := by omega
    positivity
  have hcs := completing_square_fourSym (k := k) hn
  constructor
  · rintro ⟨y, hy⟩
    set M := 2 * (a0_four n) ^ 2 * k + b0_four n
    have hMpos : 0 < M := by dsimp only [M]; positivity
    have hsq : (a0_four n * y) ^ 2 = M ^ 2 + C_four n := by
      calc (a0_four n * y) ^ 2 = (a0_four n) ^ 2 * (y * y) := by ring
        _ = (a0_four n) ^ 2 * F_fourSym n k := by rw [← hy]
        _ = M ^ 2 + C_four n := hcs
    have hlt : M < a0_four n * y := by
      by_contra h
      push Not at h
      have hle : (a0_four n * y) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left h 2
      omega
    have h2M : 2 * M = 4 * (a0_four n) ^ 2 * k + 2 * b0_four n := by dsimp only [M]; ring
    refine ⟨a0_four n * y - M, a0_four n * y + M, by omega, by omega, ?_, by omega, ?_⟩
    · refine Nat.cast_injective (R := ℤ) ?_
      have hsub : ((a0_four n * y - M : ℕ) : ℤ) = (a0_four n * y : ℤ) - (M : ℤ) := by
        rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; ring
      have hsqZ : ((a0_four n * y : ℤ)) ^ 2 = (M : ℤ) ^ 2 + (C_four n : ℤ) := by exact_mod_cast hsq
      push_cast; rw [hsub]; linarith
    · refine ⟨y, ?_⟩
      have h2y : 2 * (a0_four n * y) = 2 * a0_four n * y := by ring
      omega
  · rintro ⟨u, v, _, huv, huvC, hdiff, ⟨y, hy⟩⟩
    refine ⟨y, ?_⟩
    have h1 : 4 * (a0_four n) ^ 2 * (y * y) = (u + v) ^ 2 := by rw [hy]; ring
    have h2 : (u + v) ^ 2 = (4 * (a0_four n) ^ 2 * k + 2 * b0_four n) ^ 2 + 4 * (u * v) := by
      have hv : v = 4 * (a0_four n) ^ 2 * k + 2 * b0_four n + u := hdiff.symm
      rw [hv]; ring
    have h3 : 4 * (a0_four n) ^ 2 * (y * y) = 4 * (a0_four n) ^ 2 * F_fourSym n k := by
      rw [h1, h2, huvC]
      calc (4 * (a0_four n) ^ 2 * k + 2 * b0_four n) ^ 2 + 4 * C_four n
          = 4 * ((2 * (a0_four n) ^ 2 * k + b0_four n) ^ 2 + C_four n) := by ring
        _ = 4 * ((a0_four n) ^ 2 * F_fourSym n k) := by rw [← hcs]
        _ = 4 * (a0_four n) ^ 2 * F_fourSym n k := by ring
    exact (Nat.mul_left_cancel (by positivity : 0 < 4 * (a0_four n) ^ 2) h3).symm

/-- Submultiplicativity of the divisor count `τ(a * b) <= τ(a) * τ(b)`. -/
lemma card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hap : 0 < a := Nat.pos_of_ne_zero ha
  have hbp : 0 < b := Nat.pos_of_ne_zero hb
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun d => (Nat.gcd d a, d / Nat.gcd d a)) ?_ ?_
  · intro d hd
    rw [Finset.mem_coe, Nat.mem_divisors] at hd
    rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨⟨Nat.gcd_dvd_right d a, ha⟩, ?_, hb⟩
    set g := Nat.gcd d a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d hap
    have hgd : g ∣ d := Nat.gcd_dvd_left d a
    have hga : g ∣ a := Nat.gcd_dvd_right d a
    have hcop : Nat.Coprime (d / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hdvd : d / g ∣ (a / g) * b := by
      rcases hd.1 with ⟨c, hc⟩
      have h1 : g * (d / g) * c = g * ((a / g) * b) := by
        rw [Nat.mul_div_cancel' hgd, ← hc, ← mul_assoc, Nat.mul_div_cancel' hga]
      have h2 : (d / g) * c = (a / g) * b := Nat.mul_left_cancel hg_pos (by linarith)
      exact ⟨c, h2.symm⟩
    exact hcop.dvd_of_dvd_mul_left hdvd
  · intro d₁ h1 d₂ h2 heq
    have h1d : Nat.gcd d₁ a ∣ d₁ := Nat.gcd_dvd_left d₁ a
    have h2d : Nat.gcd d₂ a ∣ d₂ := Nat.gcd_dvd_left d₂ a
    have c1 := congrArg Prod.fst heq
    have c2 := congrArg Prod.snd heq
    dsimp only at c1 c2
    calc d₁ = Nat.gcd d₁ a * (d₁ / Nat.gcd d₁ a) := (Nat.mul_div_cancel' h1d).symm
      _ = Nat.gcd d₂ a * (d₂ / Nat.gcd d₂ a) := by rw [c2, c1]
      _ = d₂ := Nat.mul_div_cancel' h2d

lemma tau_5400_le : (5400 : ℕ).divisors.card ≤ 48 := by
  have h8 : (8 : ℕ).divisors.card = 4 := by decide
  have h27 : (27 : ℕ).divisors.card = 4 := by decide
  have h25 : (25 : ℕ).divisors.card = 3 := by decide
  calc (5400 : ℕ).divisors.card = (8 * (27 * 25)).divisors.card := by norm_num
    _ ≤ (8 : ℕ).divisors.card * (27 * 25).divisors.card := card_divisors_mul_le 8 (27 * 25)
    _ ≤ (8 : ℕ).divisors.card * ((27 : ℕ).divisors.card * (25 : ℕ).divisors.card) :=
        Nat.mul_le_mul_left _ (card_divisors_mul_le 27 25)
    _ = 48 := by rw [h8, h27, h25]

/-- `k`-fold divisor function `d_k(n)` counting ordered `k`-tuples with product `n`. -/
def dPow : ℕ → ℕ → ℕ
  | 0, d => if d = 1 then 1 else 0
  | k + 1, d => ∑ a ∈ d.divisors, dPow k a

lemma dPow_one_eq (d : ℕ) (hd : 0 < d) : dPow 1 d = 1 := by
  simp only [dPow]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Nat.mem_divisors.mpr ⟨one_dvd d, hd.ne'⟩) h

lemma dPow_mul_of_coprime (k : ℕ) :
    ∀ a b : ℕ, Nat.Coprime a b → dPow k (a * b) = dPow k a * dPow k b := by
  induction k with
  | zero =>
      intro a b _
      simp only [dPow]
      by_cases ha : a = 1 <;> by_cases hb : b = 1
      · subst ha; subst hb; simp
      · subst ha; simp [hb]
      · subst hb; simp [ha]
      · have hne : a * b ≠ 1 := fun h => ha (Nat.eq_one_of_mul_eq_one_right h)
        simp [ha, hb, hne]
  | succ k ih =>
      intro a b hcop
      by_cases ha0 : a = 0
      · subst ha0; simp [dPow]
      by_cases hb0 : b = 0
      · subst hb0; simp [dPow]
      simp only [dPow]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine (Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_).symm
      · intro ⟨x, y⟩ hxy
        rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        rw [Nat.mem_divisors] at hx hy ⊢
        exact ⟨mul_dvd_mul hx.1 hy.1, mul_ne_zero ha0 hb0⟩
      · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
        rcases Finset.mem_product.mp h1 with ⟨hx1, hy1⟩
        rcases Finset.mem_product.mp h2 with ⟨hx2, hy2⟩
        rw [Nat.mem_divisors] at hx1 hy1 hx2 hy2
        have h12 : Nat.Coprime x₁ y₂ := hcop.coprime_dvd_left hx1.1 |>.coprime_dvd_right hy2.1
        have h21 : Nat.Coprime x₂ y₁ := hcop.coprime_dvd_left hx2.1 |>.coprime_dvd_right hy1.1
        have dx1 : x₁ ∣ x₂ := h12.dvd_of_dvd_mul_right ⟨y₁, heq.symm⟩
        have dx2 : x₂ ∣ x₁ := h21.dvd_of_dvd_mul_right ⟨y₂, heq⟩
        have hx : x₁ = x₂ := Nat.dvd_antisymm dx1 dx2
        have hxpos : 0 < x₁ := Nat.pos_of_dvd_of_pos hx1.1 (Nat.pos_of_ne_zero ha0)
        have hxy : x₁ * y₁ = x₁ * y₂ := by dsimp only at heq; rwa [← hx] at heq
        have hy : y₁ = y₂ := Nat.mul_left_cancel hxpos hxy
        exact Prod.ext hx hy
      · intro d hd
        rw [Nat.mem_divisors] at hd
        refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha0⟩,
           Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb0⟩⟩, ?_⟩
        rw [← hcop.gcd_mul d, Nat.gcd_eq_left hd.1]
      · intro ⟨x, y⟩ hxy
        rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        rw [Nat.mem_divisors] at hx hy
        exact (ih x y ((hcop.coprime_dvd_left hx.1).coprime_dvd_right hy.1)).symm

lemma sum_choose_hockey (e k : ℕ) :
    (∑ j ∈ Finset.range (e + 1), (j + k).choose k) = (e + k + 1).choose (k + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Finset.sum_range_succ, ih, show e + 1 + k + 1 = (e + k + 1) + 1 by omega,
        show e + 1 + k = e + k + 1 by omega, add_comm, ← Nat.choose_succ_succ]

lemma dPow_prime_pow (k p e : ℕ) (hp : p.Prime) :
    dPow (k + 1) (p ^ e) = (e + k).choose k := by
  induction k generalizing e with
  | zero =>
      rw [dPow_one_eq (p ^ e) (pow_pos hp.pos e)]; simp
  | succ k ih =>
      change (∑ a ∈ (p ^ e).divisors, dPow (k + 1) a) = _
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, ih]
      rw [sum_choose_hockey e k, show e + (k + 1) = e + k + 1 by omega]

lemma pow_four_le_choose_15 (e : ℕ) : (e + 1) ^ 4 ≤ (e + 15).choose 15 := by
  induction e with
  | zero => decide
  | succ e ih =>
      have habs : (e + 16) * (e + 15).choose 15 = (e + 1) * (e + 16).choose 15 := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show 15 ≤ e + 15 by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show 15 ≤ e + 16 by omega)
        rw [show e + 15 - 15 = e by omega] at h1
        rw [show e + 16 - 15 = e + 1 by omega, Nat.factorial_succ (e + 15), Nat.factorial_succ e] at h2
        have hpos : 0 < (15 : ℕ).factorial * e.factorial := by positivity
        refine Nat.mul_right_cancel hpos ?_
        have h1' : (e + 16) * (e + 15).choose 15 * ((15 : ℕ).factorial * e.factorial) =
            (e + 16) * (e + 15).factorial := by
          calc (e + 16) * (e + 15).choose 15 * ((15 : ℕ).factorial * e.factorial)
              = (e + 16) * ((e + 15).choose 15 * (15 : ℕ).factorial * e.factorial) := by ring
            _ = (e + 16) * (e + 15).factorial := by rw [h1]
        have h2' : (e + 1) * (e + 16).choose 15 * ((15 : ℕ).factorial * e.factorial) =
            (e + 16) * (e + 15).factorial := by
          calc (e + 1) * (e + 16).choose 15 * ((15 : ℕ).factorial * e.factorial)
              = (e + 16).choose 15 * (15 : ℕ).factorial * ((e + 1) * e.factorial) := by ring
            _ = (e + 16) * (e + 15).factorial := h2
        exact h1'.trans h2'.symm
      have hstep : (e + 1) * (e + 2) ^ 4 ≤ (e + 16) * (e + 1) ^ 4 := by
        have hid : (e + 1) * (e + 2) ^ 4 + (e + 1) * (11 * e ^ 3 + 27 * e ^ 2 + 17 * e) =
            (e + 16) * (e + 1) ^ 4 := by ring
        omega
      have hmul : (e + 1) * (e + 2) ^ 4 ≤ (e + 1) * (e + 16).choose 15 := by
        calc (e + 1) * (e + 2) ^ 4 ≤ (e + 16) * (e + 1) ^ 4 := hstep
          _ ≤ (e + 16) * (e + 15).choose 15 := Nat.mul_le_mul_left _ ih
          _ = (e + 1) * (e + 16).choose 15 := habs
      exact Nat.le_of_mul_le_mul_left hmul (by omega)

lemma dPow_one (k : ℕ) : dPow k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dPow, ih]

lemma tau_pow_four_le_dPow16 (d : ℕ) (hd : 0 < d) :
    d.divisors.card ^ 4 ≤ dPow 16 d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      by_cases hd1 : d = 1
      · subst hd1; rw [dPow_one]; norm_num
      · set p := d.minFac
        have hp : p.Prime := Nat.minFac_prime hd1
        have hpd : p ∣ d := Nat.minFac_dvd d
        set e := d.factorization p
        set r := d / p ^ e
        have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp hd.ne' hpd
        have hpe_dvd : p ^ e ∣ d := Nat.ordProj_dvd d p
        have hd_eq : p ^ e * r = d := Nat.mul_div_cancel' hpe_dvd
        have hcop : Nat.Coprime (p ^ e) r := by
          have hc := Nat.coprime_ordCompl hp hd.ne'
          exact hc.pow_left e
        have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hd_eq; omega
        have hr_lt : r < d := by
          have hp2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow he_pos.ne' p)
          nlinarith
        have htau_pe : (p ^ e).divisors.card = e + 1 := by
          rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
        have h1 : (p ^ e).divisors.card ^ 4 ≤ dPow 16 (p ^ e) := by
          rw [htau_pe, dPow_prime_pow 15 p e hp]; exact pow_four_le_choose_15 e
        have h2 : r.divisors.card ^ 4 ≤ dPow 16 r := ih r hr_lt hr_pos
        rw [← hd_eq, dPow_mul_of_coprime 16 (p ^ e) r hcop]
        calc (p ^ e * r).divisors.card ^ 4
            ≤ ((p ^ e).divisors.card * r.divisors.card) ^ 4 := Nat.pow_le_pow_left (card_divisors_mul_le _ _) 4
          _ = (p ^ e).divisors.card ^ 4 * r.divisors.card ^ 4 := by ring
          _ ≤ dPow 16 (p ^ e) * dPow 16 r := Nat.mul_le_mul h1 h2

lemma sum_dPow_le (k : ℕ) :
    ∀ X : ℕ, (∑ d ∈ Finset.Icc 1 X, (dPow (k + 1) d : ℝ)) ≤
      (X : ℝ) * (∑ b ∈ Finset.Icc 1 X, (1 / (b : ℝ))) ^ k := by
  induction k with
  | zero =>
      intro X
      have h1 : ∀ d ∈ Finset.Icc 1 X, (dPow 1 d : ℝ) = 1 := fun d hd => by
        rw [dPow_one_eq d (Finset.mem_Icc.mp hd).1]; norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, pow_zero, mul_one, nsmul_eq_mul, mul_one]
      have : X + 1 - 1 = X := by omega
      rw [this]
  | succ k ih =>
      intro X
      -- Swap sums: `∑_{d=1}^X ∑_{a | d} dPow (k+1) a = ∑_{b=1}^X ∑_{a=1}^{X / b} dPow (k+1) a`!
      have hswap : (∑ d ∈ Finset.Icc 1 X, (dPow (k + 2) d : ℝ)) =
          ∑ b ∈ Finset.Icc 1 X, ∑ a ∈ Finset.Icc 1 (X / b), (dPow (k + 1) a : ℝ) := by
        have hd2 : ∀ d : ℕ, (dPow (k + 2) d : ℝ) = ∑ a ∈ d.divisors, (dPow (k + 1) a : ℝ) := fun d => by
          change ((∑ a ∈ d.divisors, dPow (k + 1) a : ℕ) : ℝ) = _; rw [Nat.cast_sum]
        simp_rw [hd2]
        rw [← Finset.sum_sigma (s := Finset.Icc 1 X) (t := Nat.divisors) (f := fun p => (dPow (k + 1) p.2 : ℝ)),
          ← Finset.sum_sigma (s := Finset.Icc 1 X) (t := fun b => Finset.Icc 1 (X / b)) (f := fun p => (dPow (k + 1) p.2 : ℝ))]
        refine Finset.sum_bij (fun x _ => ⟨x.1 / x.2, x.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨d, a⟩ hx
          rcases Finset.mem_sigma.mp hx with ⟨hd, ha⟩
          have hd' := Finset.mem_Icc.mp hd
          have ha' := Nat.mem_divisors.mp ha
          dsimp only at hd' ha'
          have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha'.1 (by omega)
          have hqpos : 1 ≤ d / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha'.1) hapos
          have hqle : d / a ≤ X := le_trans (Nat.div_le_self d a) hd'.2
          have hale : a ≤ X / (d / a) := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            calc a * (d / a) = d := Nat.mul_div_cancel' ha'.1
              _ ≤ X := hd'.2
          exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hqpos, hqle⟩, Finset.mem_Icc.mpr ⟨hapos, hale⟩⟩
        · intro ⟨d₁, a₁⟩ h1 ⟨d₂, a₂⟩ h2 heq
          have ha1 := (Nat.mem_divisors.mp (Finset.mem_sigma.mp h1).2).1
          have ha2 := (Nat.mem_divisors.mp (Finset.mem_sigma.mp h2).2).1
          have c1 : d₁ / a₁ = d₂ / a₂ := congrArg Sigma.fst heq
          have c2 : a₁ = a₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          have hd : d₁ = d₂ := by
            calc d₁ = a₁ * (d₁ / a₁) := (Nat.mul_div_cancel' ha1).symm
              _ = a₂ * (d₂ / a₂) := by rw [c1, c2]
              _ = d₂ := Nat.mul_div_cancel' ha2
          exact Sigma.ext hd (heq_of_eq c2)
        · intro ⟨b, a⟩ hba
          rcases Finset.mem_sigma.mp hba with ⟨hb, ha⟩
          have hb' := Finset.mem_Icc.mp hb; have ha' := Finset.mem_Icc.mp ha
          dsimp only at hb' ha'
          have hprod_le : b * a ≤ X := by
            have := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mp ha'.2
            linarith
          have hprod_pos : 1 ≤ b * a := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
          refine ⟨⟨b * a, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hprod_pos, hprod_le⟩,
            Nat.mem_divisors.mpr ⟨dvd_mul_left a b, by dsimp only; omega⟩⟩, ?_⟩
          exact Sigma.ext (Nat.mul_div_cancel b (by omega)) HEq.rfl
        · intro _ _; rfl
      rw [hswap]
      have hH_nn : 0 ≤ ∑ c ∈ Finset.Icc 1 X, (1 / (c : ℝ)) :=
        Finset.sum_nonneg fun c _ => by positivity
      calc (∑ b ∈ Finset.Icc 1 X, ∑ a ∈ Finset.Icc 1 (X / b), (dPow (k + 1) a : ℝ))
          ≤ ∑ b ∈ Finset.Icc 1 X, ((X / b : ℕ) : ℝ) * (∑ c ∈ Finset.Icc 1 (X / b), (1 / (c : ℝ))) ^ k :=
            Finset.sum_le_sum fun b _ => ih (X / b)
        _ ≤ ∑ b ∈ Finset.Icc 1 X, ((X : ℝ) / (b : ℝ)) * (∑ c ∈ Finset.Icc 1 X, (1 / (c : ℝ))) ^ k := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hb).1
            have hdiv : ((X / b : ℕ) : ℝ) ≤ (X : ℝ) / (b : ℝ) := by
              rw [le_div_iff₀ hbpos]
              exact_mod_cast Nat.div_mul_le_self X b
            have hsub : (∑ c ∈ Finset.Icc 1 (X / b), (1 / (c : ℝ))) ≤ ∑ c ∈ Finset.Icc 1 X, (1 / (c : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self X b))
                (fun c _ _ => by positivity)
            have hsub_nn : 0 ≤ ∑ c ∈ Finset.Icc 1 (X / b), (1 / (c : ℝ)) :=
              Finset.sum_nonneg fun c _ => by positivity
            exact mul_le_mul hdiv (pow_le_pow_left₀ hsub_nn hsub k) (pow_nonneg hsub_nn k) (by positivity)
        _ = (X : ℝ) * (∑ b ∈ Finset.Icc 1 X, (1 / (b : ℝ))) ^ (k + 1) := by
            rw [← Finset.sum_mul, pow_succ, mul_comm _ (∑ b ∈ Finset.Icc 1 X, (1 / (b : ℝ))), ← mul_assoc]
            congr 1
            simp_rw [div_eq_mul_inv, ← Finset.mul_sum, one_mul]

lemma harmonic_le_one_add_log (X : ℕ) (hX : 1 ≤ X) :
    (∑ b ∈ Finset.Icc 1 X, (1 / (b : ℝ))) ≤ 1 + Real.log (X : ℝ) := by
  induction X with
  | zero => omega
  | succ m ih =>
      rcases m with _ | m
      · simp
      · have hm1 : 1 ≤ m + 1 := by omega
        have hstep : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hstep, Finset.sum_insert (by simp)]
        have hih := ih hm1
        have hlog : 1 / ((m + 2 : ℕ) : ℝ) ≤ Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
          have hp1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hp2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
          have h1 := Real.log_le_sub_one_of_pos (div_pos hp1 hp2)
          rw [Real.log_div hp1.ne' hp2.ne'] at h1
          have h2 : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 = -(1 / ((m + 2 : ℕ) : ℝ)) := by
            push_cast; field_simp [hp2.ne']; ring
          linarith
        linarith

/-- Admissible pairs `(k, m)` (`1 <= k`, `4 + 2k + m <= N`) in the `(4, 2^k, 1^m)` family. -/
def fourAdmissiblePairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
    (fun p => 1 ≤ p.1 ∧ 4 + 2 * p.1 + p.2 ≤ N)

/-- Admissible pairs `(k, m)` (`4 + 2k + m <= N`) whose symmetric discriminant `F_fourSym` is a square. -/
def fourSquarePairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (fourAdmissiblePairs N).filter (fun p => IsSquare (F_fourSym (4 + 2 * p.1 + p.2) p.1))

/-- Admissible pairs `(k, m)` (`4 + 2k + m <= N`) with integral spectrum (`HasIntegralSpectrum`). -/
noncomputable def fourIntegralPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  letI := Classical.decPred (fun p : ℕ × ℕ => HasIntegralSpectrum (fourFamilyPartition p.1 p.2))
  (fourAdmissiblePairs N).filter (fun p => HasIntegralSpectrum (fourFamilyPartition p.1 p.2))

/-- Admissible pairs `(k, m)` (`4 + 2k + m <= N`) with an irrational eigenvalue (`HasIrrationalEigenvalue`). -/
noncomputable def fourIrrationalPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  letI := Classical.decPred (fun p : ℕ × ℕ => HasIrrationalEigenvalue (fourFamilyPartition p.1 p.2))
  (fourAdmissiblePairs N).filter (fun p => HasIrrationalEigenvalue (fourFamilyPartition p.1 p.2))

/-- Explicit `O(N (1 + log N)^15)` upper bound on pairs where `F_fourSym` is a square. -/
theorem four_square_count_le (N : ℕ) :
    ((fourSquarePairs N).card : ℝ) ≤ 48 * ((N : ℝ) + 3) * (1 + Real.log ((N : ℝ) + 3)) ^ 15 := by
  -- Step 1: Fiber by deck size `n = 4 + 2k + m ∈ Icc 6 N`!
  have hmaps : ∀ p ∈ fourSquarePairs N, 4 + 2 * p.1 + p.2 ∈ Finset.Icc 6 N := fun p hp => by
    have h1 := Finset.mem_filter.mp hp
    have h2 := (Finset.mem_filter.mp h1.1).2
    exact Finset.mem_Icc.mpr ⟨by omega, h2.2⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  -- Step 2: Each fiber at fixed `n ∈ Icc 6 N` injects into `(C_four n).divisors`!
  have hfiber_le : ∀ n ∈ Finset.Icc 6 N,
      ((fourSquarePairs N).filter (fun p => 4 + 2 * p.1 + p.2 = n)).card ≤ (C_four n).divisors.card := by
    intro n hn
    have hn6 : 6 ≤ n := (Finset.mem_Icc.mp hn).1
    have hCpos : 0 < C_four n := by
      unfold C_four
      have h4 : 0 < n - 4 := by omega
      have h2 : 0 < n - 2 := by omega
      positivity
    have hmem_ex : ∀ p ∈ (fourSquarePairs N).filter (fun p => 4 + 2 * p.1 + p.2 = n),
        ∃ u v : ℕ, 0 < u ∧ u < v ∧ u * v = C_four n ∧
          4 * (a0_four n) ^ 2 * p.1 + 2 * b0_four n + u = v := by
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_filter.mp h1.1
      have h3 := (Finset.mem_filter.mp h2.1).2
      have hsq : IsSquare (F_fourSym n p.1) := by rw [← h1.2]; exact h2.2
      rcases (four_sym_divisor_criterion_iff hn6 h3.1).mp hsq with ⟨u, v, hu, huv, hC, hdiff, _⟩
      exact ⟨u, v, hu, huv, hC, hdiff⟩
    let pickU : ℕ × ℕ → ℕ := fun p =>
      if h : p ∈ (fourSquarePairs N).filter (fun p => 4 + 2 * p.1 + p.2 = n) then
        (hmem_ex p h).choose
      else 0
    refine Finset.card_le_card_of_injOn pickU ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      dsimp only [pickU]; rw [dite_eq_left hp]
      rcases (hmem_ex p hp).choose_spec with ⟨v, _, _, huvC, _⟩
      exact Nat.mem_divisors.mpr ⟨⟨v, huvC.symm⟩, hCpos.ne'⟩
    · intro p₁ h1 p₂ h2 heq
      rw [Finset.mem_coe] at h1 h2
      dsimp only [pickU] at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
      set u₁ := (hmem_ex p₁ h1).choose
      set u₂ := (hmem_ex p₂ h2).choose
      rcases (hmem_ex p₁ h1).choose_spec with ⟨v₁, hu1, _, hC1, hd1⟩
      rcases (hmem_ex p₂ h2).choose_spec with ⟨v₂, hu2, _, hC2, hd2⟩
      have hmul : u₁ * v₁ = u₁ * v₂ := by rw [hC1, ← hC2, heq]
      have hv : v₁ = v₂ := Nat.mul_left_cancel hu1 hmul
      have hk1 : 4 * (a0_four n) ^ 2 * p₁.1 = 4 * (a0_four n) ^ 2 * p₂.1 := by omega
      have ha0 : 0 < a0_four n := by unfold a0_four; omega
      have hk : p₁.1 = p₂.1 := Nat.mul_left_cancel (by positivity : 0 < 4 * (a0_four n) ^ 2) hk1
      have hn1 := (Finset.mem_filter.mp h1).2
      have hn2 := (Finset.mem_filter.mp h2).2
      exact Prod.ext hk (by omega)
  -- Step 3: `τ(C_four n) <= 48 * τ(n - 4)^2 * τ(n + 3) * τ(n - 2)`!
  have htau_C : ∀ n : ℕ, (C_four n).divisors.card ≤
      48 * (n - 4).divisors.card ^ 2 * (n + 3).divisors.card * (n - 2).divisors.card := by
    intro n
    unfold C_four
    calc (5400 * (n - 4) ^ 2 * (n + 3) * (n - 2)).divisors.card
        ≤ (5400 * (n - 4) ^ 2 * (n + 3)).divisors.card * (n - 2).divisors.card := card_divisors_mul_le _ _
      _ ≤ ((5400 * (n - 4) ^ 2).divisors.card * (n + 3).divisors.card) * (n - 2).divisors.card :=
          Nat.mul_le_mul_right _ (card_divisors_mul_le _ _)
      _ ≤ (((5400 : ℕ).divisors.card * ((n - 4) ^ 2).divisors.card) * (n + 3).divisors.card) * (n - 2).divisors.card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_divisors_mul_le _ _))
      _ ≤ (48 * ((n - 4).divisors.card * (n - 4).divisors.card)) * (n + 3).divisors.card * (n - 2).divisors.card := by
          rw [sq]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul tau_5400_le (card_divisors_mul_le _ _)))
      _ = 48 * (n - 4).divisors.card ^ 2 * (n + 3).divisors.card * (n - 2).divisors.card := by ring
  -- Step 4: AM-GM `4 * x^2 * y * z <= 2 * x^4 + y^4 + z^4` -> `<= 48 * ∑_{d=1}^{N+3} τ(d)^4`!
  have hamgm : ∀ x y z : ℕ, 4 * (x ^ 2 * y * z) ≤ 2 * x ^ 4 + y ^ 4 + z ^ 4 := fun x y z => by
    have h1 : (2 * ((x : ℤ) ^ 2 - (y : ℤ) * (z : ℤ)) ^ 2 + ((y : ℤ) ^ 2 - (z : ℤ) ^ 2) ^ 2) ≥ 0 := by positivity
    zify; linarith
  have hsum_tau4 : (∑ n ∈ Finset.Icc 6 N,
      (n - 4).divisors.card ^ 2 * (n + 3).divisors.card * (n - 2).divisors.card) ≤
      ∑ d ∈ Finset.Icc 1 (N + 3), d.divisors.card ^ 4 := by
    have h4 : 4 * (∑ n ∈ Finset.Icc 6 N,
        (n - 4).divisors.card ^ 2 * (n + 3).divisors.card * (n - 2).divisors.card) ≤
        4 * (∑ d ∈ Finset.Icc 1 (N + 3), d.divisors.card ^ 4) := by
      rw [Finset.mul_sum]
      calc (∑ n ∈ Finset.Icc 6 N, 4 * ((n - 4).divisors.card ^ 2 * (n + 3).divisors.card * (n - 2).divisors.card))
          ≤ ∑ n ∈ Finset.Icc 6 N, (2 * (n - 4).divisors.card ^ 4 + (n + 3).divisors.card ^ 4 + (n - 2).divisors.card ^ 4) :=
            Finset.sum_le_sum fun n _ => hamgm _ _ _
        _ = 2 * (∑ n ∈ Finset.Icc 6 N, (n - 4).divisors.card ^ 4) +
            (∑ n ∈ Finset.Icc 6 N, (n + 3).divisors.card ^ 4) +
            (∑ n ∈ Finset.Icc 6 N, (n - 2).divisors.card ^ 4) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 2 * (∑ d ∈ Finset.Icc 1 (N + 3), d.divisors.card ^ 4) +
            (∑ d ∈ Finset.Icc 1 (N + 3), d.divisors.card ^ 4) +
            (∑ d ∈ Finset.Icc 1 (N + 3), d.divisors.card ^ 4) := by
            have hsh : ∀ (f : ℕ → ℕ), (∀ n ∈ Finset.Icc 6 N, f n ∈ Finset.Icc 1 (N + 3)) →
                Set.InjOn f (Finset.Icc 6 N) →
                (∑ n ∈ Finset.Icc 6 N, (f n).divisors.card ^ 4) ≤
                  ∑ d ∈ Finset.Icc 1 (N + 3), d.divisors.card ^ 4 := fun f hmap hinj => by
              rw [← Finset.sum_image (f := fun d => d.divisors.card ^ 4) (fun a ha b hb h => hinj ha hb h)]
              exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmap)
            have hs1 := hsh (fun n => n - 4) (fun n hn => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hn; omega))
              (fun a ha b hb h => by dsimp only at h; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
            have hs2 := hsh (fun n => n + 3) (fun n hn => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hn; omega))
              (fun a _ b _ h => by dsimp only at h; omega)
            have hs3 := hsh (fun n => n - 2) (fun n hn => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hn; omega))
              (fun a ha b hb h => by dsimp only at h; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
            omega
        _ = 4 * (∑ d ∈ Finset.Icc 1 (N + 3), d.divisors.card ^ 4) := by ring
    omega
  -- Step 5: Combine `τ(d)^4 <= dPow 16 d` and `sum_dPow_le 15 (N + 3)` and `harmonic_le_one_add_log`!
  have hnat_bound : (fourSquarePairs N).card ≤ 48 * ∑ d ∈ Finset.Icc 1 (N + 3), dPow 16 d := by
    rw [hfib]
    calc (∑ n ∈ Finset.Icc 6 N, ((fourSquarePairs N).filter (fun p => 4 + 2 * p.1 + p.2 = n)).card)
        ≤ ∑ n ∈ Finset.Icc 6 N, (C_four n).divisors.card := Finset.sum_le_sum hfiber_le
      _ ≤ ∑ n ∈ Finset.Icc 6 N, 48 * ((n - 4).divisors.card ^ 2 * (n + 3).divisors.card * (n - 2).divisors.card) :=
          Finset.sum_le_sum fun n _ => by have := htau_C n; linarith
      _ = 48 * ∑ n ∈ Finset.Icc 6 N, (n - 4).divisors.card ^ 2 * (n + 3).divisors.card * (n - 2).divisors.card := by
          rw [← Finset.mul_sum]
      _ ≤ 48 * ∑ d ∈ Finset.Icc 1 (N + 3), d.divisors.card ^ 4 := Nat.mul_le_mul_left 48 hsum_tau4
      _ ≤ 48 * ∑ d ∈ Finset.Icc 1 (N + 3), dPow 16 d :=
          Nat.mul_le_mul_left 48 (Finset.sum_le_sum fun d hd => tau_pow_four_le_dPow16 d (Finset.mem_Icc.mp hd).1)
  have hcast : ((fourSquarePairs N).card : ℝ) ≤ 48 * ∑ d ∈ Finset.Icc 1 (N + 3), (dPow 16 d : ℝ) := by
    exact_mod_cast hnat_bound
  have hX : 1 ≤ N + 3 := by omega
  have hd16 := sum_dPow_le 15 (N + 3)
  have hlog := harmonic_le_one_add_log (N + 3) hX
  have hH_nn : 0 ≤ ∑ b ∈ Finset.Icc 1 (N + 3), (1 / (b : ℝ)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hpow : (∑ b ∈ Finset.Icc 1 (N + 3), (1 / (b : ℝ))) ^ 15 ≤ (1 + Real.log ((N + 3 : ℕ) : ℝ)) ^ 15 :=
    pow_le_pow_left₀ hH_nn hlog 15
  have hXcast : ((N + 3 : ℕ) : ℝ) = (N : ℝ) + 3 := by push_cast; ring
  calc ((fourSquarePairs N).card : ℝ)
      ≤ 48 * ∑ d ∈ Finset.Icc 1 (N + 3), (dPow 16 d : ℝ) := hcast
    _ ≤ 48 * (((N + 3 : ℕ) : ℝ) * (∑ b ∈ Finset.Icc 1 (N + 3), (1 / (b : ℝ))) ^ 15) :=
        mul_le_mul_of_nonneg_left hd16 (by norm_num)
    _ ≤ 48 * (((N + 3 : ℕ) : ℝ) * (1 + Real.log ((N + 3 : ℕ) : ℝ)) ^ 15) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by norm_num)
    _ = 48 * ((N : ℝ) + 3) * (1 + Real.log ((N : ℝ) + 3)) ^ 15 := by rw [hXcast]; ring

/-- Explicit `O(N (1 + log N)^15)` upper bound on integral-spectrum pairs in `(4, 2^k, 1^m)`. -/
theorem four_integral_count_le (N : ℕ) :
    ((fourIntegralPairs N).card : ℝ) ≤ 48 * ((N : ℝ) + 3) * (1 + Real.log ((N : ℝ) + 3)) ^ 15 := by
  have hsub : fourIntegralPairs N ⊆ fourSquarePairs N := by
    intro p hp
    simp only [fourIntegralPairs, fourSquarePairs, Finset.mem_filter] at hp ⊢
    have h1 := (Finset.mem_filter.mp hp.1).2
    exact ⟨hp.1, four_integral_implies_F_square h1.1 hp.2⟩
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (four_square_count_le N)

/-- Quadratic lower bound on the total number of admissible pairs `(k, m)` (`4 + 2k + m <= N`). -/
lemma four_admissible_count_ge (N : ℕ) (hN : 10 ≤ N) :
    ((N : ℝ) - 8) ^ 2 / 8 ≤ ((fourAdmissiblePairs N).card : ℝ) := by
  let K := (N - 4) / 4
  let M := (N - 4) / 2
  have hrect : (Finset.Icc 1 K) ×ˢ (Finset.range (M + 1)) ⊆ fourAdmissiblePairs N := by
    intro ⟨k, m⟩ hkm
    rcases Finset.mem_product.mp hkm with ⟨hk, hm⟩
    have hk' := Finset.mem_Icc.mp hk
    have hm' := Finset.mem_range.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, hk'.1, by omega⟩
  have hcard : K * (M + 1) ≤ (fourAdmissiblePairs N).card := by
    have h1 := Finset.card_le_card hrect
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range, show K + 1 - 1 = K by omega] at h1
    exact h1
  have hK : (N : ℝ) - 8 ≤ 4 * (K : ℝ) := by
    have : N - 4 < 4 * (K + 1) := by dsimp only [K]; omega
    have : (N : ℝ) - 4 < 4 * ((K : ℝ) + 1) := by
      have hcast : ((N - 4 : ℕ) : ℝ) = (N : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
      have h' : ((N - 4 : ℕ) : ℝ) < ((4 * (K + 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'; linarith
    linarith
  have hM : (N : ℝ) - 8 ≤ 2 * ((M : ℝ) + 1) := by
    have : N - 4 < 2 * (M + 1) := by dsimp only [M]; omega
    have hcast : ((N - 4 : ℕ) : ℝ) = (N : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
    have h' : ((N - 4 : ℕ) : ℝ) < ((2 * (M + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'; linarith
  have hN8 : 0 ≤ (N : ℝ) - 8 := by
    have h10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hprod : ((N : ℝ) - 8) ^ 2 ≤ 8 * ((K : ℝ) * ((M : ℝ) + 1)) := by nlinarith
  have hcardR : (K : ℝ) * ((M : ℝ) + 1) ≤ ((fourAdmissiblePairs N).card : ℝ) := by exact_mod_cast hcard
  linarith

/-- Elementary log-power bound `(1 + log t)^15 <= 33^15 * sqrt t` for `t >= 1` via 5 nested square roots. -/
lemma one_add_log_pow15_le (t : ℝ) (ht : 1 ≤ t) :
    (1 + Real.log t) ^ 15 ≤ (33 : ℝ) ^ 15 * Real.sqrt t := by
  let s1 := Real.sqrt t
  let s2 := Real.sqrt s1
  let s3 := Real.sqrt s2
  let s4 := Real.sqrt s3
  let u := Real.sqrt s4
  have hs1 : 1 ≤ s1 := by rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  have hs2 : 1 ≤ s2 := by rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  have hs3 : 1 ≤ s3 := by rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  have hs4 : 1 ≤ s4 := by rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  have hu1 : 1 ≤ u := by rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  have hu16 : u ^ 16 = s1 := by
    have e4 : u ^ 2 = s4 := Real.sq_sqrt (by linarith)
    have e3 : s4 ^ 2 = s3 := Real.sq_sqrt (by linarith)
    have e2 : s3 ^ 2 = s2 := Real.sq_sqrt (by linarith)
    have e1 : s2 ^ 2 = s1 := Real.sq_sqrt (by linarith)
    calc u ^ 16 = (((u ^ 2) ^ 2) ^ 2) ^ 2 := by ring
      _ = s1 := by rw [e4, e3, e2, e1]
  have hu32 : u ^ 32 = t := by
    have e0 : s1 ^ 2 = t := Real.sq_sqrt (by linarith)
    calc u ^ 32 = (u ^ 16) ^ 2 := by ring
      _ = t := by rw [hu16, e0]
  have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog_t : Real.log t ≤ 32 * u := by
    rw [← hu32, Real.log_pow]; push_cast; linarith
  have hbase : 1 + Real.log t ≤ 33 * u := by linarith
  have hbase_nn : 0 ≤ 1 + Real.log t := by
    have : 0 ≤ Real.log t := Real.log_nonneg ht; linarith
  have hu15_le : u ^ 15 ≤ u ^ 16 := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : 0 ≤ u) 15]
  calc (1 + Real.log t) ^ 15 ≤ (33 * u) ^ 15 := pow_le_pow_left₀ hbase_nn hbase 15
    _ = (33 : ℝ) ^ 15 * u ^ 15 := by ring
    _ ≤ (33 : ℝ) ^ 15 * u ^ 16 := mul_le_mul_of_nonneg_left hu15_le (by positivity)
    _ = (33 : ℝ) ^ 15 * Real.sqrt t := by rw [hu16]

/-- The ratio of square-discriminant pairs to all admissible pairs tends to `0`. -/
lemma four_square_density_zero :
    Filter.Tendsto
      (fun N : ℕ => ((fourSquarePairs N).card : ℝ) / ((fourAdmissiblePairs N).card : ℝ))
      Filter.atTop (nhds 0) := by
  let C : ℝ := 48 * 33 ^ 15 * 64
  have hbound : ∀ᶠ N : ℕ in Filter.atTop,
      ((fourSquarePairs N).card : ℝ) / ((fourAdmissiblePairs N).card : ℝ) ≤ C / Real.sqrt (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 20] with N hN
    have hNR : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hnum := four_square_count_le N
    have hden := four_admissible_count_ge N (by omega)
    have hden_pos : (0 : ℝ) < ((fourAdmissiblePairs N).card : ℝ) := by
      have hpos8 : (0 : ℝ) < (N : ℝ) - 8 := by linarith
      have : (0 : ℝ) < ((N : ℝ) - 8) ^ 2 / 8 := by positivity
      linarith
    have hlog := one_add_log_pow15_le ((N : ℝ) + 3) (by linarith)
    have hsqrt_le : Real.sqrt ((N : ℝ) + 3) ≤ 2 * Real.sqrt (N : ℝ) := by
      rw [show (2 : ℝ) * Real.sqrt (N : ℝ) = Real.sqrt (4 * (N : ℝ)) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hnum_le : ((fourSquarePairs N).card : ℝ) ≤ 48 * 33 ^ 15 * (4 * (N : ℝ) * Real.sqrt (N : ℝ)) := by
      have hN3 : (N : ℝ) + 3 ≤ 2 * (N : ℝ) := by linarith
      have h1 : ((N : ℝ) + 3) * (1 + Real.log ((N : ℝ) + 3)) ^ 15 ≤
          (2 * (N : ℝ)) * (33 ^ 15 * (2 * Real.sqrt (N : ℝ))) := by
        exact mul_le_mul hN3 (le_trans hlog (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)))
          (pow_nonneg (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (N : ℝ) + 3); linarith) 15) (by positivity)
      linarith
    have hden_ge : (N : ℝ) ^ 2 / 32 ≤ ((fourAdmissiblePairs N).card : ℝ) := by
      have : (N : ℝ) / 2 ≤ (N : ℝ) - 8 := by linarith
      have : ((N : ℝ) / 2) ^ 2 ≤ ((N : ℝ) - 8) ^ 2 := by nlinarith
      linarith
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (by linarith)
    have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith)
    rw [div_le_div_iff₀ hden_pos hsN_pos]
    dsimp only [C]
    have hmul : (48 * 33 ^ 15 * (4 * (N : ℝ) * Real.sqrt (N : ℝ))) * Real.sqrt (N : ℝ) =
        48 * 33 ^ 15 * 4 * (N : ℝ) ^ 2 := by
      calc (48 * 33 ^ 15 * (4 * (N : ℝ) * Real.sqrt (N : ℝ))) * Real.sqrt (N : ℝ)
          = 48 * 33 ^ 15 * 4 * (N : ℝ) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = 48 * 33 ^ 15 * 4 * (N : ℝ) ^ 2 := by rw [hsqN]; ring
    have hstep1 : ((fourSquarePairs N).card : ℝ) * Real.sqrt (N : ℝ) ≤
        48 * 33 ^ 15 * 4 * (N : ℝ) ^ 2 := by
      rw [← hmul]; exact mul_le_mul_of_nonneg_right hnum_le (le_of_lt hsN_pos)
    nlinarith [show (0 : ℝ) < 48 * 33 ^ 15 * 64 by positivity]
  have hlim_zero : Filter.Tendsto (fun N : ℕ => C / Real.sqrt (N : ℝ)) Filter.atTop (nhds 0) := by
    have hsqrt_atTop : Filter.Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨Nat.ceil (max b 0) ^ 2 + 1, fun N hN => ?_⟩
      have h1 : max b 0 ≤ (Nat.ceil (max b 0) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (max b 0) : ℝ) ^ 2 ≤ (N : ℝ) := by
        have : Nat.ceil (max b 0) ^ 2 ≤ N := by omega
        exact_mod_cast this
      have h3 : (Nat.ceil (max b 0) : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; exact h2
      linarith [le_max_left b 0]
    exact tendsto_const_nhds.div_atTop hsqrt_atTop
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) hbound hlim_zero

/-- The asymptotic density of integral-spectrum types in `(4, 2^k, 1^m)` equals `0`. -/
theorem four_integral_density_zero :
    Filter.Tendsto
      (fun N : ℕ => ((fourIntegralPairs N).card : ℝ) / ((fourAdmissiblePairs N).card : ℝ))
      Filter.atTop (nhds 0) := by
  have hle : ∀ N : ℕ, ((fourIntegralPairs N).card : ℝ) / ((fourAdmissiblePairs N).card : ℝ) ≤
      ((fourSquarePairs N).card : ℝ) / ((fourAdmissiblePairs N).card : ℝ) := fun N => by
    have hsub : fourIntegralPairs N ⊆ fourSquarePairs N := by
      intro p hp
      simp only [fourIntegralPairs, fourSquarePairs, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, four_integral_implies_F_square (Finset.mem_filter.mp hp.1).2.1 hp.2⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  exact squeeze_zero (fun _ => by positivity) hle four_square_density_zero

/-- The asymptotic density of irrational-spectrum types in `(4, 2^k, 1^m)` equals `1`. -/
theorem four_irrational_density_one :
    Filter.Tendsto
      (fun N : ℕ => ((fourIrrationalPairs N).card : ℝ) / ((fourAdmissiblePairs N).card : ℝ))
      Filter.atTop (nhds 1) := by
  have hlo : ∀ᶠ N : ℕ in Filter.atTop,
      1 - ((fourSquarePairs N).card : ℝ) / ((fourAdmissiblePairs N).card : ℝ) ≤
        ((fourIrrationalPairs N).card : ℝ) / ((fourAdmissiblePairs N).card : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 10] with N hN
    have hden_pos : (0 : ℝ) < ((fourAdmissiblePairs N).card : ℝ) := by
      have h1 := four_admissible_count_ge N hN
      have hN10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hpos8 : (0 : ℝ) < (N : ℝ) - 8 := by linarith
      have : (0 : ℝ) < ((N : ℝ) - 8) ^ 2 / 8 := by positivity
      linarith
    have hcompl : fourAdmissiblePairs N \ fourSquarePairs N ⊆ fourIrrationalPairs N := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      simp only [fourIrrationalPairs, fourSquarePairs, Finset.mem_filter] at hp ⊢
      refine ⟨hp.1, four_sym_irrational_of_nonsquare (Finset.mem_filter.mp hp.1).2.1 ?_⟩
      intro hsq; exact hp.2 ⟨hp.1, hsq⟩
    have hsub : fourSquarePairs N ⊆ fourAdmissiblePairs N := Finset.filter_subset _ _
    have hcard : (fourAdmissiblePairs N).card - (fourSquarePairs N).card ≤ (fourIrrationalPairs N).card := by
      rw [← Finset.card_sdiff_of_subset hsub]; exact Finset.card_le_card hcompl
    have hle_card : (fourSquarePairs N).card ≤ (fourAdmissiblePairs N).card := Finset.card_le_card hsub
    have hcardR : ((fourAdmissiblePairs N).card : ℝ) - ((fourSquarePairs N).card : ℝ) ≤
        ((fourIrrationalPairs N).card : ℝ) := by
      have : (((fourAdmissiblePairs N).card - (fourSquarePairs N).card : ℕ) : ℝ) ≤
          ((fourIrrationalPairs N).card : ℝ) := by exact_mod_cast hcard
      rwa [Nat.cast_sub hle_card] at this
    rw [show (1 : ℝ) - ((fourSquarePairs N).card : ℝ) / ((fourAdmissiblePairs N).card : ℝ) =
      (((fourAdmissiblePairs N).card : ℝ) - ((fourSquarePairs N).card : ℝ)) / ((fourAdmissiblePairs N).card : ℝ)
      by field_simp [hden_pos.ne']]
    exact div_le_div_of_nonneg_right hcardR (le_of_lt hden_pos)
  have hhi : ∀ᶠ N : ℕ in Filter.atTop,
      ((fourIrrationalPairs N).card : ℝ) / ((fourAdmissiblePairs N).card : ℝ) ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop 10] with N hN
    have hsub : fourIrrationalPairs N ⊆ fourAdmissiblePairs N := by
      intro p hp
      simp only [fourIrrationalPairs, Finset.mem_filter] at hp
      exact hp.1
    have hle : ((fourIrrationalPairs N).card : ℝ) ≤ ((fourAdmissiblePairs N).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact div_le_one_of_le₀ hle (by positivity)
  have hlim_lo : Filter.Tendsto
      (fun N : ℕ => 1 - ((fourSquarePairs N).card : ℝ) / ((fourAdmissiblePairs N).card : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub four_square_density_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlo hhi

/-- **Theorem 4 (`paper.tex` Theorem `thm:density`)**:
In the size-four family `nu_{(4, 2^k, 1^m)}` (`k >= 1`, `m >= 0`, `n = 4 + 2k + m`):
1. Having an integral spectrum forces `F_fourSym (4 + 2k + m) k` (`eq:S1`) to be a perfect square.
2. For each fixed `n >= 6` and `k >= 1`, `F_fourSym n k` is a square iff there is a positive
   divisor pair `u * v = 5400(n - 4)^2(n + 3)(n - 2)` (`u < v`) satisfying the integrality
   conditions of `eq:S3`.
3. For every `N`, at most `48 * (N + 3) * (1 + log (N + 3))^15` admissible pairs `(k, m)` with
   `4 + 2k + m <= N` have integral spectrum (`O(N (1 + log N)^15)`).
4. Types with irrational spectrum have asymptotic density `1` in the family `(4, 2^k, 1^m)`. -/
theorem theorem_4_four_density_one :
    (∀ k m : ℕ, 1 ≤ k → HasIntegralSpectrum (fourFamilyPartition k m) →
      IsSquare (F_fourSym (4 + 2 * k + m) k)) ∧
    (∀ n k : ℕ, 6 ≤ n → 1 ≤ k →
      (IsSquare (F_fourSym n k) ↔
        ∃ u v : ℕ, 0 < u ∧ u < v ∧ u * v = C_four n ∧
          4 * (a0_four n) ^ 2 * k + 2 * b0_four n + u = v ∧
          (2 * a0_four n) ∣ (u + v))) ∧
    (∀ N : ℕ, ((fourIntegralPairs N).card : ℝ) ≤
      48 * ((N : ℝ) + 3) * (1 + Real.log ((N : ℝ) + 3)) ^ 15) ∧
    Filter.Tendsto
      (fun N : ℕ => ((fourIrrationalPairs N).card : ℝ) / ((fourAdmissiblePairs N).card : ℝ))
      Filter.atTop (nhds 1) :=
  ⟨fun _ _ hk hint => four_integral_implies_F_square hk hint,
   fun _ _ hn hk => four_sym_divisor_criterion_iff hn hk,
   four_integral_count_le,
   four_irrational_density_one⟩

end DivisorDensity

end RSWShuffling
