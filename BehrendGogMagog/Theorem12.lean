module

public import BehrendGogMagog.ZeilbergerActVPart2

@[expose] public section

namespace BehrendGogMagog

open MvPolynomial

/-!
# Proof of Theorem 1.2 (Polynomial Determinant Identity `Δ * H_f = D_f * H_0`)

This module proves Section 4 of `paper.tex` completely from first principles:
1. Polynomial basis span over `ℤ` for Case 2 (`polyQ_basis_span`).
2. Row-span determinant vanishing (`det_updateRow_last_eq_zero_of_row_span`).
3. Last-variable expansion of `F_{k+1, l+1}` (`polyFkl_succ_expansion`, eq. (4.4)).
4. Submatrix cofactor identification (`matrixDf_submatrix_last_det`).
5. **Theorem 1.2 (`theorem_1_2_determinant_identity`):** For every `k >= 1` and `0 <= l <= k`,
   `Δ * H_f = D_f * H_0` in `ℤ[x_1, ..., x_k]`.
-/

/-- Signed alternant `F_{k, l} = (-1)^k * H_f` from Section 4 of `paper.tex`. -/
noncomputable def polyFkl (k l : ℕ) : MvPolynomial (Fin k) ℤ :=
  ((-1 : ℤ) ^ k) • polyHf k (cutoffVec k l)

lemma polyFkl_zero_cutoff (k : ℕ) : polyFkl k 0 = polyPhi k := by
  unfold polyFkl polyPhi polyH0
  congr 2
  funext i
  exact cutoffVec_zero k i

lemma cutoffVec_succ_castSucc {k l : ℕ} (hl : l ≤ k) (i : Fin k) :
    cutoffVec (k + 1) (l + 1) i.castSucc = cutoffVec k l i := by
  have h := cutoffVec_prefix (k := k + 1) (l := l + 1) (by omega) (by omega) i
  exact h

lemma cutoffVec_succ_last {k l : ℕ} (hl : l ≤ k) :
    cutoffVec (k + 1) (l + 1) (Fin.last k) = l + 2 := by
  have h := cutoffVec_last (k := k + 1) (l := l + 1) (by omega) (by omega) (by omega)
  simpa [Fin.last] using h

/-! ## Case 2 Univariate Polynomial Basis Decomposition over `ℤ` -/

/-- Every integer polynomial `p` of degree at most `k` whose coefficients below `l + 1` vanish
is an integer linear combination of `{X^(k - i) * Q_{2i+1}(X) | 0 <= i < k - l}`. -/
lemma polyQ_basis_span {k l : ℕ} (hl : l ≤ k) (p : Polynomial ℤ)
    (hdeg : p.natDegree ≤ k) (hlow : ∀ t : ℕ, t < l + 1 → p.coeff t = 0) :
    ∃ c : Fin (k - l) → ℤ,
      p = ∑ i : Fin (k - l),
        Polynomial.C (c i) * (Polynomial.X ^ (k - i.val) * polyQ (2 * i.val + 1)) := by
  suffices hgen : ∀ (n : ℕ) (r : ℕ), l + 1 ≤ r → r + n = k + 1 →
      ∀ (q : Polynomial ℤ), q.natDegree ≤ k → (∀ t : ℕ, t < r → q.coeff t = 0) →
      ∃ c : Fin (k - l) → ℤ,
        q = ∑ i : Fin (k - l),
          Polynomial.C (c i) * (Polynomial.X ^ (k - i.val) * polyQ (2 * i.val + 1)) by
    exact hgen (k - l) (l + 1) le_rfl (by omega) p hdeg hlow
  intro n
  induction n with
  | zero =>
    intro r _ hr q hqdeg hqlow
    refine ⟨fun _ => 0, ?_⟩
    simp only [map_zero, zero_mul, Finset.sum_const_zero]
    ext t
    simp only [Polynomial.coeff_zero]
    by_cases ht : t < r
    · exact hqlow t ht
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  | succ n ih =>
    intro r hr_lo hr_sum q hqdeg hqlow
    have hr_le : r ≤ k := by omega
    let i0 : Fin (k - l) := ⟨k - r, by omega⟩
    let b : Polynomial ℤ := Polynomial.X ^ (k - i0.val) * polyQ (2 * i0.val + 1)
    have hki0 : k - i0.val = r := by simp [i0]; omega
    have hb_deg : b.natDegree ≤ k := by
      have hqd := polyQ_natDegree_le (2 * i0.val + 1) (by omega)
      calc b.natDegree
          ≤ (Polynomial.X ^ (k - i0.val) : Polynomial ℤ).natDegree + (polyQ (2 * i0.val + 1)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (k - i0.val) + (2 * i0.val + 1 - 1) / 2 := by
            rw [Polynomial.natDegree_X_pow]; exact Nat.add_le_add_left hqd _
        _ ≤ k := by have := i0.isLt; omega
    have hb_low : ∀ t : ℕ, t < r → b.coeff t = 0 := by
      intro t ht
      simp only [b, hki0, Polynomial.coeff_X_pow_mul']
      simp [Nat.not_le.mpr ht]
    have hb_r : b.coeff r = 1 := by
      simp only [b, hki0, Polynomial.coeff_X_pow_mul', le_rfl, ↓reduceIte, Nat.sub_self]
      exact polyQ_coeff_zero (2 * i0.val + 1) (by omega)
    let a : ℤ := q.coeff r
    let q' : Polynomial ℤ := q - Polynomial.C a * b
    have hq'_deg : q'.natDegree ≤ k := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hqdeg ?_)
      calc (Polynomial.C a * b).natDegree
          ≤ (Polynomial.C a).natDegree + b.natDegree := Polynomial.natDegree_mul_le
        _ ≤ k := by rw [Polynomial.natDegree_C, zero_add]; exact hb_deg
    have hq'_low : ∀ t : ℕ, t < r + 1 → q'.coeff t = 0 := by
      intro t ht
      simp only [q', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases htr : t < r
      · rw [hqlow t htr, hb_low t htr, mul_zero, sub_zero]
      · have heq : t = r := by omega
        subst heq
        rw [hb_r, mul_one, sub_self]
    rcases ih (r + 1) (by omega) (by omega) q' hq'_deg hq'_low with ⟨c', hc'⟩
    refine ⟨fun i => c' i + if i = i0 then a else 0, ?_⟩
    have hsum :
        (∑ i : Fin (k - l),
          Polynomial.C (c' i + if i = i0 then a else 0) *
            (Polynomial.X ^ (k - i.val) * polyQ (2 * i.val + 1))) =
        (∑ i : Fin (k - l),
          Polynomial.C (c' i) * (Polynomial.X ^ (k - i.val) * polyQ (2 * i.val + 1))) +
        Polynomial.C a * b := by
      have hsplit : ∀ i : Fin (k - l),
          Polynomial.C (c' i + if i = i0 then a else 0) *
            (Polynomial.X ^ (k - i.val) * polyQ (2 * i.val + 1)) =
          Polynomial.C (c' i) * (Polynomial.X ^ (k - i.val) * polyQ (2 * i.val + 1)) +
          (if i = i0 then Polynomial.C a * b else 0) := by
        intro i
        rw [map_add, add_mul]
        congr 1
        by_cases hi : i = i0
        · subst hi; simp [b]
        · simp [hi]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp
    rw [hsum, ← hc']
    simp [q']

/-- Replacing the last row of a `(k + 1) x (k + 1)` matrix by a linear combination of rows `< s <= k`
yields determinant zero. -/
lemma det_updateRow_last_eq_zero_of_row_span {R : Type*} [CommRing R] {k s : ℕ} (hs : s ≤ k)
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (c : Fin s → R)
    (v : Fin (k + 1) → R)
    (hv : ∀ j : Fin (k + 1), v j = ∑ i : Fin s, c i * A ⟨i.val, by omega⟩ j) :
    (A.updateRow (Fin.last k) v).det = 0 := by
  let c' : Fin (k + 1) → R := fun i => if h : i.val < s then c ⟨i.val, h⟩ else 0
  have hv_eq : v = ∑ i : Fin (k + 1), c' i • A i := by
    ext j
    rw [hv j, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, c']
    have hsplit : (∑ i : Fin (k + 1), (if h : i.val < s then c ⟨i.val, h⟩ else 0) * A i j) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i.val < s),
          (if h : i.val < s then c ⟨i.val, h⟩ else 0) * A i j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hsplit]
    refine Finset.sum_bij (fun i _ => ⟨i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro i _; simp [i.isLt]
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi
      have hilt : i.val < s := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.val, hilt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _; simp [i.isLt]
  rw [hv_eq, Matrix.det_updateRow_sum]
  have hlast : c' (Fin.last k) = 0 := by simp [c']; omega
  rw [hlast, zero_smul]

/-! ## Lifting `WB k` to `WB (k + 1)` and Last-Variable Expansion of `F_{k+1, l+1}` -/

/-- Inverse of `j.succAbove : Fin k → Fin (k + 1)` on elements `x ≠ j`. -/
def finRemove {k : ℕ} (j x : Fin (k + 1)) (h : x ≠ j) : Fin k :=
  if hlt : x.val < j.val then ⟨x.val, by have := j.isLt; omega⟩
  else ⟨x.val - 1, by
    have hx := x.isLt
    have hne : x.val ≠ j.val := fun heq => h (Fin.ext heq)
    omega⟩

lemma finRemove_succAbove {k : ℕ} (j : Fin (k + 1)) (i : Fin k) :
    finRemove j (j.succAbove i) (Fin.succAbove_ne j i) = i := by
  unfold finRemove
  by_cases hlt : i.castSucc < j
  · have heq : j.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt j i hlt
    have hval : (j.succAbove i).val < j.val := by rw [heq]; exact hlt
    rw [dite_eq_left hval]
    exact Fin.ext (by simp [heq])
  · have hle : j ≤ i.castSucc := not_lt.mp hlt
    have heq : j.succAbove i = i.succ := Fin.succAbove_of_le_castSucc j i hle
    have hnot : ¬ (j.succAbove i).val < j.val := by
      rw [heq]; simp [Fin.le_def] at hle ⊢; omega
    rw [dite_eq_right hnot]
    exact Fin.ext (by simp [heq])

lemma succAbove_finRemove {k : ℕ} (j x : Fin (k + 1)) (h : x ≠ j) :
    j.succAbove (finRemove j x h) = x := by
  unfold finRemove
  by_cases hlt : x.val < j.val
  · simp only [hlt, ↓reduceDIte]
    rw [Fin.succAbove_of_castSucc_lt j ⟨x.val, _⟩ hlt]
    exact Fin.ext rfl
  · simp only [hlt, ↓reduceDIte]
    have hne : x.val ≠ j.val := fun heq => h (Fin.ext heq)
    rw [Fin.succAbove_of_le_castSucc j ⟨x.val - 1, _⟩ (by simp [Fin.le_def]; omega)]
    exact Fin.ext (by simp; omega)

/-- Lift a permutation `π : Perm (Fin k)` to `Perm (Fin (k + 1))` sending `Fin.last k ↦ j`
and `i.castSucc ↦ j.succAbove (π i)`. -/
def permLiftLast {k : ℕ} (j : Fin (k + 1)) (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.lastCases j (fun i => j.succAbove (π i))
  invFun := fun x =>
    if h : x = j then Fin.last k
    else (π.symm (finRemove j x h)).castSucc
  left_inv := by
    intro x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp
    · simp only [Fin.lastCases_castSucc]
      have hne : j.succAbove (π i) ≠ j := Fin.succAbove_ne j (π i)
      simp only [hne, ↓reduceDIte, finRemove_succAbove, Equiv.symm_apply_apply]
  right_inv := by
    intro x
    by_cases h : x = j
    · subst h; simp
    · simp only [h, ↓reduceDIte, Fin.lastCases_castSucc, Equiv.apply_symm_apply]
      exact succAbove_finRemove j x h

/-- Sign of `permLiftLast j π` is `(-1)^(k - j) * sign π = (-1)^(k + j) * sign π`. -/
lemma sign_permLiftLast {k : ℕ} (j : Fin (k + 1)) (π : Equiv.Perm (Fin k)) :
    (Equiv.Perm.sign (permLiftLast j π) : ℤ) = (-1 : ℤ) ^ (k + j.val) * (Equiv.Perm.sign π : ℤ) := by
  let permExt (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
    { toFun := Fin.lastCases (Fin.last k) (fun i => (σ i).castSucc)
      invFun := Fin.lastCases (Fin.last k) (fun i => (σ.symm i).castSucc)
      left_inv := fun x => Fin.lastCases (by simp) (fun i => by simp) x
      right_inv := fun x => Fin.lastCases (by simp) (fun i => by simp) x }
  have hcomp : permLiftLast j π = permLiftLast j 1 * permExt π := by
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [permLiftLast, permExt]
    · simp [permLiftLast, permExt]
  rw [hcomp, map_mul, Units.val_mul]
  have hsignExt : (Equiv.Perm.sign (permExt π) : ℤ) = (Equiv.Perm.sign π : ℤ) := by
    let φ : Equiv.Perm (Fin k) →* Equiv.Perm (Fin (k + 1)) :=
      { toFun := permExt
        map_one' := by ext x; refine Fin.lastCases (by simp [permExt]) (fun i => by simp [permExt]) x
        map_mul' := fun a b => by
          ext x; refine Fin.lastCases (by simp [permExt]) (fun i => by simp [permExt]) x }
    have hswap : ∀ a b : Fin k, φ (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
      intro a b; ext x
      refine Fin.lastCases ?_ (fun i => ?_) x
      · simp [φ, permExt, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm
          (Fin.castSucc_ne_last b).symm]
      · by_cases h1 : i = a
        · subst h1; simp [φ, permExt]
        · by_cases h2 : i = b
          · subst h2; simp [φ, permExt]
          · simp [φ, permExt, Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_of_ne_of_ne (fun h => h1 (Fin.castSucc_inj.mp h))
                (fun h => h2 (Fin.castSucc_inj.mp h))]
    suffices hs : Equiv.Perm.sign (φ π) = Equiv.Perm.sign π by exact congrArg Units.val hs
    refine Equiv.Perm.swap_induction_on π (by simp) ?_
    intro f x y hxy ih
    rw [map_mul, map_mul, map_mul, hswap, ih, Equiv.Perm.sign_swap hxy,
      Equiv.Perm.sign_swap (fun h => hxy (Fin.castSucc_inj.mp h))]
  -- Prove `sign (permLiftLast j 1) = (-1)^(k - j.val)` by downward induction on `j.val` from `k`!
  have hsignId : ∀ (d : ℕ) (j : Fin (k + 1)), j.val + d = k →
      (Equiv.Perm.sign (permLiftLast j 1) : ℤ) = (-1 : ℤ) ^ d := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hj_eq : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      subst hj_eq
      have h1 : permLiftLast (Fin.last k) (1 : Equiv.Perm (Fin k)) = 1 := by
        ext x
        refine Fin.lastCases (by simp [permLiftLast]) (fun i => by simp [permLiftLast]) x
      rw [h1]; simp
    | succ d ih =>
      intro j hj
      let j' : Fin (k + 1) := ⟨j.val + 1, by omega⟩
      have hne : j ≠ j' := by intro h; have := congrArg Fin.val h; simp [j'] at this
      have hstep : permLiftLast j 1 = Equiv.swap j j' * permLiftLast j' 1 := by
        ext x
        refine Fin.lastCases ?_ (fun i => ?_) x
        · simp [permLiftLast]
        · simp only [permLiftLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Equiv.Perm.one_apply,
            Equiv.Perm.mul_apply]
          by_cases hi1 : i.val < j.val
          · have h1 : j.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt j i (by simpa [Fin.lt_def] using hi1)
            have h2 : j'.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt j' i (by simp [Fin.lt_def, j']; omega)
            rw [h1, h2, Equiv.swap_apply_of_ne_of_ne]
            · intro h; have := congrArg Fin.val h; simp at this; omega
            · intro h; have := congrArg Fin.val h; simp [j'] at this; omega
          · by_cases hi2 : i.val = j.val
            · have h1 : j.succAbove i = i.succ := Fin.succAbove_of_le_castSucc j i (by simp [Fin.le_def]; omega)
              have h2 : j'.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt j' i (by simp [Fin.lt_def, j']; omega)
              have hic : i.castSucc = j := Fin.ext (by simpa using hi2)
              have his : i.succ = j' := Fin.ext (by simp [j']; omega)
              rw [h1, h2, hic, his, Equiv.swap_apply_left]
            · have h1 : j.succAbove i = i.succ := Fin.succAbove_of_le_castSucc j i (by simp [Fin.le_def]; omega)
              have h2 : j'.succAbove i = i.succ := Fin.succAbove_of_le_castSucc j' i (by simp [Fin.le_def, j']; omega)
              rw [h1, h2, Equiv.swap_apply_of_ne_of_ne]
              · intro h; have := congrArg Fin.val h; simp at this; omega
              · intro h; have := congrArg Fin.val h; simp [j'] at this; omega
      rw [hstep, map_mul, Units.val_mul, Equiv.Perm.sign_swap hne, ih j' (by simp [j']; omega)]
      simp [pow_succ, mul_comm]
  rw [hsignExt, hsignId (k - j.val) j (by have := j.isLt; omega)]
  have hpar : (-1 : ℤ) ^ (k - j.val) = (-1 : ℤ) ^ (k + j.val) := by
    have heq : k + j.val = (k - j.val) + 2 * j.val := by have := j.isLt; omega
    rw [heq, pow_add, pow_mul]; norm_num
  rw [hpar]

/-- **Equation (4.4) of `paper.tex`:** Last-variable expansion of `F_{k+1, l+1}` in `ℤ[x_0, ..., x_k]`. -/
lemma polyFkl_succ_expansion (k l : ℕ) (hl : l ≤ k) :
    polyFkl (k + 1) (l + 1) =
      ∑ j : Fin (k + 1),
        ((-1 : ℤ) ^ (k + j.val) : MvPolynomial (Fin (k + 1)) ℤ) *
        (MvPolynomial.rename j.succAbove (polyFkl k l)) *
        (∏ i : Fin k, zVar (j.succAbove i)) *
        ((1 - X j) ^ (k + l + 3) *
            (∏ i : Fin k, (1 - X (j.succAbove i) * X j) * (1 - (1 - X (j.succAbove i)) * X j)) -
         X j ^ (k + l + 3) *
            (∏ i : Fin k, (1 - X (j.succAbove i) * (1 - X j)) * (1 - (1 - X (j.succAbove i)) * (1 - X j)))) := by
  let f := cutoffVec (k + 1) (l + 1)
  let f' := cutoffVec k l
  have hf_cast : ∀ i : Fin k, f i.castSucc = f' i := fun i => cutoffVec_succ_castSucc hl i
  have hf_last : f (Fin.last k) = l + 2 := cutoffVec_succ_last hl
  -- Bijection `(Fin (k + 1) × Bool) × WB k ≃ WB (k + 1)`
  let liftWB : (Fin (k + 1) × Bool) × WB k → WB (k + 1) :=
    fun ⟨⟨j, b⟩, h⟩ => (permLiftLast j h.1, Fin.snoc (α := fun _ => Bool) h.2 b)
  let eWB : (Fin (k + 1) × Bool) × WB k ≃ WB (k + 1) :=
    { toFun := liftWB
      invFun := fun g =>
        let j := g.1 (Fin.last k)
        let b := g.2 (Fin.last k)
        let π : Equiv.Perm (Fin k) :=
          { toFun := fun i => finRemove j (g.1 i.castSucc) (fun heq =>
              Fin.castSucc_ne_last i (g.1.injective heq))
            invFun := fun r => (g.1.symm (j.succAbove r)).castPred (by
              intro heq
              have h1 : g.1 (Fin.last k) = j.succAbove r := by rw [← heq, Equiv.apply_symm_apply]
              exact Fin.succAbove_ne j r h1.symm)
            left_inv := fun i => by
              have hne : g.1 i.castSucc ≠ j := fun heq =>
                Fin.castSucc_ne_last i (g.1.injective heq)
              have hs : j.succAbove (finRemove j (g.1 i.castSucc) hne) = g.1 i.castSucc :=
                succAbove_finRemove j (g.1 i.castSucc) hne
              apply Fin.castSucc_injective
              rw [Fin.castSucc_castPred, hs, Equiv.symm_apply_apply]
            right_inv := fun r => by
              simp only [Fin.castSucc_castPred, Equiv.apply_symm_apply, finRemove_succAbove] }
        ((j, b), (π, fun i => g.2 i.castSucc))
      left_inv := by
        rintro ⟨⟨j, b⟩, ⟨π, ε⟩⟩
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · simp [liftWB, permLiftLast]
        · simp [liftWB]
        · ext i
          simp [liftWB, permLiftLast, finRemove_succAbove]
        · ext i
          simp [liftWB]
      right_inv := by
        intro g
        refine Prod.ext ?_ ?_
        · ext x
          refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [liftWB, permLiftLast]
          · simp only [liftWB, permLiftLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
            exact congrArg Fin.val (succAbove_finRemove (g.1 (Fin.last k)) (g.1 i.castSucc) _)
        · ext x
          refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [liftWB]
          · simp [liftWB] }
  -- Sign of `liftWB ((j, b), h)`
  have hsign : ∀ (j : Fin (k + 1)) (b : Bool) (h : WB k),
      ((-1 : ℤ) ^ (k + 1)) * wbSign (liftWB ((j, b), h)) =
        (-1 : ℤ) ^ (k + j.val) * (if b then 1 else -1) * (((-1 : ℤ) ^ k) * wbSign h) := by
    intro j b h
    unfold wbSign liftWB flipCount
    rw [sign_permLiftLast]
    have hcard : (Finset.univ.filter (fun i : Fin (k + 1) =>
        Fin.snoc (α := fun _ => Bool) h.2 b i = true)).card =
        (Finset.univ.filter (fun i : Fin k => h.2 i = true)).card + (if b then 1 else 0) := by
      by_cases hb : b = true
      · subst hb
        have hmem : Fin.last k ∈ Finset.univ.filter (fun i : Fin (k + 1) =>
            Fin.snoc (α := fun _ => Bool) h.2 true i = true) := by simp
        rw [← Finset.card_erase_add_one hmem]
        simp only [↓reduceIte]
        congr 1
        refine Finset.card_bij (fun i hi => i.castPred (Finset.mem_erase.mp hi).1) ?_ ?_ ?_
        · intro i hi
          have hne := (Finset.mem_erase.mp hi).1
          have htr := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
          have hi_eq : i = (i.castPred hne).castSucc := (Fin.castSucc_castPred i hne).symm
          rw [hi_eq, Fin.snoc_castSucc] at htr
          simp [htr]
        · intro a _ b _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine ⟨r.castSucc, ?_, by simp⟩
          simp [Fin.castSucc_ne_last, hr]
      · have hbf : b = false := Bool.eq_false_iff.mpr hb
        subst hbf
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        refine Finset.card_bij (fun i hi => i.castPred (by
            intro heq; subst heq; simp at hi)) ?_ ?_ ?_
        · intro i hi
          have hne : i ≠ Fin.last k := fun heq => by subst heq; simp at hi
          have htr := (Finset.mem_filter.mp hi).2
          have hi_eq : i = (i.castPred hne).castSucc := (Fin.castSucc_castPred i hne).symm
          rw [hi_eq, Fin.snoc_castSucc] at htr
          simp [htr]
        · intro a _ b _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine ⟨r.castSucc, ?_, by simp⟩
          simp [hr]
    rw [hcard]
    cases b <;> simp [pow_succ] <;> ring
  -- Evaluation of `wbAction (liftWB ((j, b), h))` on `polyU (k + 1) * ∏ i, X i ^ f i`
  have hterm : ∀ (j : Fin (k + 1)) (b : Bool) (h : WB k),
      wbAction (liftWB ((j, b), h)) (polyU (k + 1) * ∏ i : Fin (k + 1), X i ^ f i) =
        (MvPolynomial.rename j.succAbove (wbAction h (polyU k * ∏ i : Fin k, X i ^ f' i))) *
        (∏ i : Fin k, zVar (j.succAbove i)) *
        ((flipExpr b (X j)) ^ (k + l + 3) *
          ∏ i : Fin k, (1 - X (j.succAbove i) * (1 - flipExpr b (X j))) *
            (1 - (1 - X (j.succAbove i)) * (1 - flipExpr b (X j)))) := by
    intro j b h
    have hX_cast : ∀ i : Fin k,
        wbAction (liftWB ((j, b), h)) (X i.castSucc : MvPolynomial (Fin (k + 1)) ℤ) =
          MvPolynomial.rename j.succAbove (wbAction h (X i)) := by
      intro i
      simp only [wbAction_X, liftWB, permLiftLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc,
        Fin.snoc_castSucc]
      cases h.2 i <;> simp [flipExpr]
    have hX_last :
        wbAction (liftWB ((j, b), h)) (X (Fin.last k) : MvPolynomial (Fin (k + 1)) ℤ) =
          flipExpr b (X j) := by
      simp [wbAction_X, liftWB, permLiftLast]
    unfold polyU
    simp only [map_mul, map_prod, Fin.prod_univ_castSucc]
    -- Last single-variable factor
    have hlast_single :
        wbAction (liftWB ((j, b), h)) (X (Fin.last k) ^ (k + 1) * (1 - X (Fin.last k)) ^ (k + 1 - 1 - (Fin.last k).val)) *
        wbAction (liftWB ((j, b), h)) (X (Fin.last k) ^ f (Fin.last k)) =
        (flipExpr b (X j : MvPolynomial (Fin (k + 1)) ℤ)) ^ (k + l + 3) := by
      simp only [map_pow, hX_last, Fin.val_last, hf_last,
        Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, ← pow_add]
      congr 1; omega
    -- Last pair product (empty because nothing > Fin.last k)
    have hlast_pair :
        wbAction (liftWB ((j, b), h))
          (∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) => Fin.last k < r),
            (1 - (X (Fin.last k) : MvPolynomial (Fin (k + 1)) ℤ) * (1 - X r)) *
              (1 - (1 - X (Fin.last k)) * (1 - X r))) = 1 := by
      have hfilt : Finset.univ.filter (fun r : Fin (k + 1) => Fin.last k < r) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact not_lt.mpr (Fin.le_last r)
      rw [hfilt, Finset.prod_empty, map_one]
    -- Prefix single-variable product
    have hpref_single :
        (∏ i : Fin k, wbAction (liftWB ((j, b), h))
          (X i.castSucc ^ (k + 1) * (1 - X i.castSucc) ^ (k + 1 - 1 - i.castSucc.val))) *
        (∏ i : Fin k, wbAction (liftWB ((j, b), h)) (X i.castSucc ^ f i.castSucc)) =
        (∏ i : Fin k, zVar (j.succAbove i)) *
        ((∏ i : Fin k, MvPolynomial.rename j.succAbove
            (wbAction h ((X i : MvPolynomial (Fin k) ℤ) ^ k * (1 - X i) ^ (k - 1 - i.val)))) *
         (∏ i : Fin k, MvPolynomial.rename j.succAbove
            (wbAction h ((X i : MvPolynomial (Fin k) ℤ) ^ f' i)))) := by
      have hz_perm : (∏ i : Fin k, (zVar (j.succAbove i) : MvPolynomial (Fin (k + 1)) ℤ)) =
          ∏ i : Fin k, MvPolynomial.rename j.succAbove (wbAction h (zVar i : MvPolynomial (Fin k) ℤ)) := by
        have h1 : ∀ i : Fin k,
            MvPolynomial.rename j.succAbove (wbAction h (zVar i : MvPolynomial (Fin k) ℤ)) =
              zVar (j.succAbove (h.1 i)) := by
          intro i; rw [wbAction_zVar]; simp [zVar]
        simp_rw [h1]
        exact (Fintype.prod_equiv h.1 _ _ fun _ => rfl).symm
      rw [hz_perm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [map_mul, map_pow, map_sub, map_one, hX_cast i, hf_cast i, zVar, Fin.val_castSucc]
      have hexp : k + 1 - 1 - i.val = (k - 1 - i.val) + 1 := by have := i.isLt; omega
      rw [hexp, pow_succ, pow_succ]
      ring
    -- Prefix pair products: split each `i.castSucc < r` into `r = Fin.last k` and `r = s.castSucc`
    have hpref_pair :
        (∏ i : Fin k, wbAction (liftWB ((j, b), h))
          (∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) => i.castSucc < r),
            (1 - (X i.castSucc : MvPolynomial (Fin (k + 1)) ℤ) * (1 - X r)) *
              (1 - (1 - X i.castSucc) * (1 - X r)))) =
        (∏ i : Fin k, (1 - (X (j.succAbove i) : MvPolynomial (Fin (k + 1)) ℤ) * (1 - flipExpr b (X j))) *
          (1 - (1 - X (j.succAbove i)) * (1 - flipExpr b (X j)))) *
        (∏ i : Fin k, MvPolynomial.rename j.succAbove (wbAction h
          (∏ s ∈ Finset.univ.filter (fun s : Fin k => i < s),
            (1 - (X i : MvPolynomial (Fin k) ℤ) * (1 - X s)) *
              (1 - (1 - X i) * (1 - X s))))) := by
      have hsplit : ∀ i : Fin k,
          wbAction (liftWB ((j, b), h))
            (∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) => i.castSucc < r),
              (1 - (X i.castSucc : MvPolynomial (Fin (k + 1)) ℤ) * (1 - X r)) *
                (1 - (1 - X i.castSucc) * (1 - X r))) =
          ((1 - (X (j.succAbove (h.1 i)) : MvPolynomial (Fin (k + 1)) ℤ) * (1 - flipExpr b (X j))) *
            (1 - (1 - X (j.succAbove (h.1 i))) * (1 - flipExpr b (X j)))) *
          MvPolynomial.rename j.succAbove (wbAction h
            (∏ s ∈ Finset.univ.filter (fun s : Fin k => i < s),
              (1 - (X i : MvPolynomial (Fin k) ℤ) * (1 - X s)) *
                (1 - (1 - X i) * (1 - X s)))) := by
        intro i
        have hmem : Fin.last k ∈ Finset.univ.filter (fun r : Fin (k + 1) => i.castSucc < r) := by
          simp [Fin.castSucc_lt_last]
        rw [← Finset.mul_prod_erase _ _ hmem, map_mul]
        refine congrArg₂ (· * ·) ?_ ?_
        · simp only [map_mul, map_sub, map_one, hX_cast i, hX_last, wbAction_X]
          cases h.2 i
          · simp [flipExpr]
          · simp [flipExpr]; ring
        · rw [map_prod, map_prod, map_prod]
          refine Finset.prod_bij (fun r hr => r.castPred (Finset.mem_erase.mp hr).1) ?_ ?_ ?_ ?_
          · intro r hr
            have hlt : i.castSucc < r := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
            exact hlt
          · intro a _ b _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
            refine ⟨s.castSucc, ?_, by simp⟩
            simp [Fin.castSucc_ne_last, hs]
          · intro r hr
            have hne := (Finset.mem_erase.mp hr).1
            have hr_eq : r = (r.castPred hne).castSucc := (Fin.castSucc_castPred r hne).symm
            conv_lhs => rw [hr_eq]
            simp only [map_mul, map_sub, map_one, hX_cast]
      rw [Finset.prod_congr rfl fun i _ => hsplit i, Finset.prod_mul_distrib]
      exact congrArg₂ (· * ·) (Fintype.prod_equiv h.1 _ _ fun _ => rfl) rfl
    simp only [map_mul, map_prod] at hlast_single hlast_pair hpref_single hpref_pair
    rw [hlast_pair, mul_one]
    have hmul_rearr : ∀ a b c d e : MvPolynomial (Fin (k + 1)) ℤ,
        (a * b) * c * (d * e) = (a * d) * (b * e) * c := fun _ _ _ _ _ => by ring
    rw [hmul_rearr, hpref_single, hlast_single, hpref_pair]
    ring
  -- Assemble the full sum using `eWB`!
  unfold polyFkl polyHf antisym
  rw [Finset.smul_sum]
  simp only [Int.cast_id]
  rw [← Fintype.sum_equiv eWB
      (fun p => ((-1 : ℤ) ^ (k + 1)) • (wbSign (eWB p) •
        wbAction (eWB p) (polyU (k + 1) * ∏ i : Fin (k + 1), X i ^ f i)))
      (fun g => ((-1 : ℤ) ^ (k + 1)) • (wbSign g •
        wbAction g (polyU (k + 1) * ∏ i : Fin (k + 1), X i ^ f i)))
      (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  have hpart : ∀ b : Bool,
      (∑ h : WB k, ((-1 : ℤ) ^ (k + 1)) • (wbSign (eWB ((j, b), h)) •
        wbAction (eWB ((j, b), h)) (polyU (k + 1) * ∏ i : Fin (k + 1), X i ^ f i))) =
      ((-1 : ℤ) ^ (k + j.val) : MvPolynomial (Fin (k + 1)) ℤ) *
      (if b then (1 : MvPolynomial (Fin (k + 1)) ℤ) else -1) *
      (MvPolynomial.rename j.succAbove (((-1 : ℤ) ^ k) •
        ∑ h : WB k, wbSign h • wbAction h (polyU k * ∏ i : Fin k, X i ^ f' i))) *
      (∏ i : Fin k, zVar (j.succAbove i)) *
      ((flipExpr b (X j)) ^ (k + l + 3) *
        ∏ i : Fin k, (1 - X (j.succAbove i) * (1 - flipExpr b (X j))) *
          (1 - (1 - X (j.succAbove i)) * (1 - flipExpr b (X j)))) := by
    intro b
    simp only [eWB, Equiv.coe_fn_mk, smul_smul, hsign j b, hterm j b]
    rw [map_smul, map_sum, Finset.smul_sum]
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Finset.mul_sum, Finset.sum_mul, map_mul, map_intCast]
    refine Finset.sum_congr rfl fun h _ => ?_
    cases b <;> simp <;> ring
  rw [hpart true, hpart false]
  simp only [↓reduceIte, Bool.false_eq_true, flipExpr, sub_sub_cancel]
  ring

/-! ## Submatrix Cofactor Identification for `D_f` -/

/-- Deleting row `Fin.last k` and column `j` of `matrixDf (k + 1) f` gives
`(∏_{i : Fin k} zVar (j.succAbove i)) * rename j.succAbove (polyDf k f')`. -/
lemma matrixDf_submatrix_last_det (k l : ℕ) (hl : l ≤ k) (j : Fin (k + 1)) :
    ((matrixDf (k + 1) (cutoffVec (k + 1) (l + 1))).submatrix
        (Fin.last k).succAbove j.succAbove).det =
      (∏ i : Fin k, zVar (j.succAbove i)) *
        MvPolynomial.rename j.succAbove (polyDf k (cutoffVec k l)) := by
  have hmat :
      (matrixDf (k + 1) (cutoffVec (k + 1) (l + 1))).submatrix
        (Fin.last k).succAbove j.succAbove =
      ((MvPolynomial.rename j.succAbove).mapMatrix (matrixDf k (cutoffVec k l))) *
        Matrix.diagonal (fun r : Fin k => (zVar (j.succAbove r) : MvPolynomial (Fin (k + 1)) ℤ)) := by
    ext i r
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.mul_diagonal,
      AlgHom.mapMatrix_apply, Matrix.map_apply, matrixDf, Matrix.of_apply,
      map_sub, map_mul, map_pow, map_one, rename_X, zVar, Fin.val_castSucc,
      cutoffVec_succ_castSucc hl i]
    have h1 : k + 1 - 1 - i.val = (k - 1 - i.val) + 1 := by have := i.isLt; omega
    have h2 : k + 1 + i.val + cutoffVec k l i = (k + i.val + cutoffVec k l i) + 1 := by omega
    rw [h1, h2]
    ring_nf
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  congr 1
  exact (RingHom.map_det (MvPolynomial.rename j.succAbove).toRingHom (matrixDf k (cutoffVec k l))).symm

/-! ## Proof of Theorem 1.2 (`F_{k,l} = Ω_k[Z] * D_f` and `Δ * H_f = D_f * H_0`) -/

/-- Equivalent Section 4 form of Theorem 1.2: `F_{k,l} = Ω_k[Z] * D_f` for all `l <= k`. -/
theorem polyFkl_eq_omega_mul_Df (k l : ℕ) (hl : l ≤ k) :
    polyFkl k l = evalZ (polyOmega k) * polyDf k (cutoffVec k l) := by
  induction k generalizing l with
  | zero =>
    have hl0 : l = 0 := by omega
    subst hl0
    rw [polyFkl_zero_cutoff, polyPhi_eq_delta_mul_omega 0, polyOmega_zero, map_one,
      mul_one, one_mul]
    have hf : cutoffVec 0 0 = fun _ => 0 := by ext i; exact Fin.elim0 i
    rw [hf, polyDf_zero_eq_delta 0]
  | succ k ih =>
    cases l with
    | zero =>
      rw [polyFkl_zero_cutoff, polyPhi_eq_delta_mul_omega (k + 1)]
      have hf : cutoffVec (k + 1) 0 = fun _ => 0 := by ext i; exact cutoffVec_zero (k + 1) i
      rw [hf, polyDf_zero_eq_delta (k + 1), mul_comm]
    | succ l =>
      have hlk : l ≤ k := by omega
      -- Work in `K = FractionRing (MvPolynomial (Fin (k + 1)) ℤ)`!
      let K := FractionRing (MvPolynomial (Fin (k + 1)) ℤ)
      let x : Fin (k + 1) → K := fun i => algebraMap (MvPolynomial (Fin (k + 1)) ℤ) K (X i)
      let alg := algebraMap (MvPolynomial (Fin (k + 1)) ℤ) K
      have hinj : Function.Injective alg := IsFractionRing.injective _ _
      have hmv_nz : ∀ p : MvPolynomial (Fin (k + 1)) ℤ, p ≠ 0 → alg p ≠ 0 :=
        fun p hp h0 => hp (hinj (by rw [h0, map_zero]))
      have hx_nz : ∀ j : Fin (k + 1), x j ≠ 0 := fun j =>
        hmv_nz (X j) (fun h => by have := congrArg (MvPolynomial.eval (fun _ => (1 : ℤ))) h; simp at this)
      have hx_bar_nz : ∀ j : Fin (k + 1), 1 - x j ≠ 0 := fun j => by
        have h1 : alg (1 - X j) = 1 - x j := by simp [alg, x]
        rw [← h1]
        exact hmv_nz (1 - X j) (fun h => by have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h; simp at this)
      have halg_eq_eval : ∀ p : MvPolynomial (Fin (k + 1)) ℤ,
          alg p = MvPolynomial.eval₂ (Int.castRingHom K) x p := by
        intro p
        have h : alg = MvPolynomial.eval₂Hom (Int.castRingHom K) x := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [alg]
          · intro i; simp [alg, x]
        exact RingHom.congr_fun h p
      -- Expand `polyOmega (k + 2)` in variable `0` using `finSuccEquiv ℤ (k + 1)`!
      let Ωpoly : Polynomial (MvPolynomial (Fin (k + 1)) ℤ) :=
        MvPolynomial.finSuccEquiv ℤ (k + 1) (polyOmega (k + 2))
      have hΩ_deg : Ωpoly.natDegree ≤ (k + 1) / 2 := by
        rw [MvPolynomial.natDegree_finSuccEquiv]
        exact lemma_4_1_omega_deg (k + 1) 0
      have hΩ_c0 : Ωpoly.coeff 0 = polyOmega (k + 1) := by
        -- Evaluating `Ωpoly` at `0` gives `evalZAt (Fin.cons 0 v)` which equals `evalZAt v (polyOmega (k+1))`!
        let σ : Equiv.Perm (Fin (k + 2)) :=
          { toFun := Fin.cases (Fin.last (k + 1)) (fun i => i.castSucc)
            invFun := Fin.lastCases 0 (fun i => i.succ)
            left_inv := fun i => Fin.cases (by simp) (fun _ => by simp) i
            right_inv := fun i => Fin.lastCases (by simp) (fun _ => by simp) i }
        have hsym := polyOmega_isSymmetric (k + 2) σ
        have hzero := polyOmega_eval_zero (k + 1)
        -- `Ωpoly.coeff 0 = eval₀ (polyOmega (k + 2)) = evalLastZero (rename σ (polyOmega (k + 2)))`!
        have hcoeff0 : Ωpoly.coeff 0 = (evalLastZero (k + 1)) (MvPolynomial.rename σ (polyOmega (k + 2))) := by
          have hcomp :
              (Polynomial.evalRingHom (0 : MvPolynomial (Fin (k + 1)) ℤ)).comp
                (MvPolynomial.finSuccEquiv ℤ (k + 1)).toRingHom =
              (evalLastZero (k + 1)).toRingHom.comp (MvPolynomial.rename σ).toRingHom := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [evalLastZero]
            · intro i
              refine Fin.cases ?_ (fun r => ?_) i
              · simp [σ, evalLastZero, MvPolynomial.finSuccEquiv_X_zero]
              · simp [σ, evalLastZero, MvPolynomial.finSuccEquiv_X_succ]
          have h1 := RingHom.congr_fun hcomp (polyOmega (k + 2))
          simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            AlgHom.toRingHom_eq_coe, Polynomial.coe_evalRingHom] at h1
          rw [← Polynomial.coeff_zero_eq_eval_zero] at h1
          exact h1
        rw [hcoeff0, hsym, hzero]
      -- Evaluation of `evalZAt (Fin.cons t x) (polyOmega (k + 2))` as a polynomial sum in `t * (1 - t)`!
      let cd : ℕ → K := fun d => evalZAt x (Ωpoly.coeff d)
      have hΩ_expand : ∀ t : K,
          evalZAt (Fin.cons t x) (polyOmega (k + 2)) =
            ∑ d ∈ Finset.range ((k + 1) / 2 + 1), cd d * (t * (1 - t)) ^ d := by
        intro t
        have h1 : evalZAt (Fin.cons t x) (polyOmega (k + 2)) =
            (Ωpoly.map (MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => x i * (1 - x i)))).eval
              (t * (1 - t)) := by
          have hcomp :
              (Polynomial.evalRingHom (t * (1 - t))).comp
                ((Polynomial.mapRingHom
                  (MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => x i * (1 - x i)))).comp
                  (MvPolynomial.finSuccEquiv ℤ (k + 1)).toRingHom) =
              MvPolynomial.eval₂Hom (Int.castRingHom K)
                (fun i : Fin (k + 2) => Fin.cons (α := fun _ => K) t x i * (1 - Fin.cons (α := fun _ => K) t x i)) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp
            · intro i
              refine Fin.cases ?_ (fun r => ?_) i
              · simp [MvPolynomial.finSuccEquiv_X_zero]
              · simp [MvPolynomial.finSuccEquiv_X_succ]
          exact (RingHom.congr_fun hcomp (polyOmega (k + 2))).symm
        rw [h1, Polynomial.eval_eq_sum_range' (n := (k + 1) / 2 + 1) (by
          have := Polynomial.natDegree_map_le (p := Ωpoly)
            (f := MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => x i * (1 - x i)))
          omega)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Polynomial.coeff_map]
        rfl
      -- Relate `evalZAt (Fin.cons t (Fin.cons (x j) (x ∘ j.succAbove)))` to `evalZAt (Fin.cons t x)`!
      have hΩ_perm_j : ∀ (j : Fin (k + 1)) (t : K),
          evalZAt (Fin.cons t (Fin.cons (x j) (x ∘ j.succAbove))) (polyOmega (k + 2)) =
            evalZAt (Fin.cons t x) (polyOmega (k + 2)) := by
        intro j t
        let σ0 : Equiv.Perm (Fin (k + 1)) :=
          { toFun := Fin.cases j (fun i => j.succAbove i)
            invFun := fun r => if h : r = j then 0 else (finRemove j r h).succ
            left_inv := fun r => Fin.cases (by simp) (fun i => by
              simp [Fin.succAbove_ne, finRemove_succAbove]) r
            right_inv := fun r => by
              by_cases h : r = j
              · subst h; simp
              · simp [h, succAbove_finRemove] }
        let σ : Equiv.Perm (Fin (k + 2)) :=
          { toFun := Fin.cases 0 (fun r => (σ0 r).succ)
            invFun := Fin.cases 0 (fun r => (σ0.symm r).succ)
            left_inv := fun r => Fin.cases (by simp) (fun i => by simp) r
            right_inv := fun r => Fin.cases (by simp) (fun i => by simp) r }
        have hvec : Fin.cons t (Fin.cons (x j) (x ∘ j.succAbove)) = (Fin.cons t x) ∘ σ := by
          ext r
          refine Fin.cases (by simp [σ]) (fun i => Fin.cases ?_ (fun u => by simp [σ, σ0]) i) r
          simp only [Function.comp_apply, Fin.cons_succ, Fin.cons_zero, σ, σ0, Equiv.coe_fn_mk,
            Fin.cases_succ, Fin.cases_zero]
        rw [hvec, evalZAt_perm _ σ (polyOmega_isSymmetric (k + 2))]
      -- Define matrix `A` in `K` = `alg.mapMatrix (matrixDf (k + 1) f)` and cofactors `Cj`
      let A : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
        alg.mapMatrix (matrixDf (k + 1) (cutoffVec (k + 1) (l + 1)))
      let Cj : Fin (k + 1) → K := fun j =>
        (-1 : K) ^ (k + j.val) * (A.submatrix (Fin.last k).succAbove j.succAbove).det
      -- Now evaluate `polyFkl (k + 1) (l + 1)` in `K` via `polyFkl_succ_expansion` and IH!
      apply hinj
      have hLHS : alg (polyFkl (k + 1) (l + 1)) =
          ∑ d ∈ Finset.range ((k + 1) / 2 + 1),
            cd d * (-1 : K) ^ d *
            ∑ j : Fin (k + 1), Cj j *
              ((x j * (1 - x j)) ^ d *
                ((1 - x j) ^ (2 * k + l + 3 - 3 * d) - x j ^ (2 * k + l + 3 - 3 * d))) := by
        rw [polyFkl_succ_expansion k l hlk, map_sum]
        -- Rewrite each `j`-th summand using IH + `matrixDf_submatrix_last_det` + `polyOmega_eval_*_inv_pair_universal`!
        have hj_eq : ∀ j : Fin (k + 1),
            alg (((-1 : ℤ) ^ (k + j.val) : MvPolynomial (Fin (k + 1)) ℤ) *
              (MvPolynomial.rename j.succAbove (polyFkl k l)) *
              (∏ i : Fin k, zVar (j.succAbove i)) *
              ((1 - X j) ^ (k + l + 3) *
                  (∏ i : Fin k, (1 - X (j.succAbove i) * X j) * (1 - (1 - X (j.succAbove i)) * X j)) -
               X j ^ (k + l + 3) *
                  (∏ i : Fin k, (1 - X (j.succAbove i) * (1 - X j)) * (1 - (1 - X (j.succAbove i)) * (1 - X j))))) =
            ∑ d ∈ Finset.range ((k + 1) / 2 + 1),
              cd d * (-1 : K) ^ d *
              (Cj j * ((x j * (1 - x j)) ^ d *
                ((1 - x j) ^ (2 * k + l + 3 - 3 * d) - x j ^ (2 * k + l + 3 - 3 * d)))) := by
          intro j
          rw [ih l hlk, map_mul]
          -- Relate `Cj j` to `(-1)^(k+j) * (∏ z) * alg (rename j.succAbove (polyDf k f'))`
          have hCj_eq : Cj j =
              (-1 : K) ^ (k + j.val) * (∏ i : Fin k, x (j.succAbove i) * (1 - x (j.succAbove i))) *
                alg (MvPolynomial.rename j.succAbove (polyDf k (cutoffVec k l))) := by
            have hdet := congrArg alg (matrixDf_submatrix_last_det k l hlk j)
            rw [RingHom.map_det] at hdet
            have hsub : alg.mapMatrix ((matrixDf (k + 1) (cutoffVec (k + 1) (l + 1))).submatrix
                (Fin.last k).succAbove j.succAbove) =
                A.submatrix (Fin.last k).succAbove j.succAbove := by
              ext r c; rfl
            rw [hsub] at hdet
            simp only [Cj, hdet, map_mul, map_prod, zVar, map_sub, map_one]
            simp only [alg, x]
            ring
          -- Relate `alg (rename j.succAbove (evalZ (polyOmega k)))` to `evalZAt (x ∘ j.succAbove) (polyOmega k)`
          have hOmk_eq : alg (MvPolynomial.rename j.succAbove (evalZ (polyOmega k))) =
              evalZAt (x ∘ j.succAbove) (polyOmega k) := by
            rw [halg_eq_eval, eval₂_rename]
            have hcomp :
                (MvPolynomial.eval₂Hom (Int.castRingHom K) (x ∘ j.succAbove)).comp
                  (evalZ (R := ℤ) (k := k)).toRingHom =
                MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => (x ∘ j.succAbove) i * (1 - (x ∘ j.succAbove) i)) := by
              apply MvPolynomial.ringHom_ext
              · intro c; simp [evalZ]
              · intro i; simp [evalZ, zVar]
            exact RingHom.congr_fun hcomp (polyOmega k)
          -- Apply Subsublemma 1.5.2 (universal) at `x j` and `1 - x j`!
          have hspec_bar := polyOmega_eval_bar_inv_pair_universal (x ∘ j.succAbove) (hx_bar_nz j)
          have hspec_pos := polyOmega_eval_inv_pair_universal (x ∘ j.succAbove) (hx_nz j)
          rw [hΩ_perm_j j (1 - x j)⁻¹, hΩ_expand] at hspec_bar
          rw [hΩ_perm_j j (x j)⁻¹, hΩ_expand] at hspec_pos
          -- Evaluate the bracketed expression in `alg`!
          have halg_brack :
              alg ((1 - X j) ^ (k + l + 3) *
                    (∏ i : Fin k, (1 - X (j.succAbove i) * X j) * (1 - (1 - X (j.succAbove i)) * X j)) -
                  X j ^ (k + l + 3) *
                    (∏ i : Fin k, (1 - X (j.succAbove i) * (1 - X j)) * (1 - (1 - X (j.succAbove i)) * (1 - X j)))) =
              (1 - x j) ^ (k + l + 3) *
                (∏ i : Fin k, (1 - x j * (x ∘ j.succAbove) i) * (1 - x j * (1 - (x ∘ j.succAbove) i))) -
              x j ^ (k + l + 3) *
                (∏ i : Fin k, (1 - (1 - x j) * (x ∘ j.succAbove) i) * (1 - (1 - x j) * (1 - (x ∘ j.succAbove) i))) := by
            simp only [map_sub, map_mul, map_pow, map_one, map_prod, alg, x, Function.comp_apply]
            congr 1 <;> (congr 1; refine Finset.prod_congr rfl fun i _ => by ring)
          have hexp_m : 2 * k + l + 3 = (k + l + 3) + k := by omega
          have hstep1 :
              evalZAt (x ∘ j.succAbove) (polyOmega k) *
                ((1 - x j) ^ (k + l + 3) *
                  (∏ i : Fin k, (1 - x j * (x ∘ j.succAbove) i) * (1 - x j * (1 - (x ∘ j.succAbove) i))) -
                x j ^ (k + l + 3) *
                  (∏ i : Fin k, (1 - (1 - x j) * (x ∘ j.succAbove) i) * (1 - (1 - x j) * (1 - (x ∘ j.succAbove) i)))) =
              ∑ d ∈ Finset.range ((k + 1) / 2 + 1),
                cd d * (-1 : K) ^ d *
                ((x j * (1 - x j)) ^ d *
                  ((1 - x j) ^ (2 * k + l + 3 - 3 * d) - x j ^ (2 * k + l + 3 - 3 * d))) := by
            calc evalZAt (x ∘ j.succAbove) (polyOmega k) * _
                = (1 - x j) ^ (k + l + 3) *
                    (evalZAt (x ∘ j.succAbove) (polyOmega k) *
                      ∏ i : Fin k, (1 - x j * (x ∘ j.succAbove) i) * (1 - x j * (1 - (x ∘ j.succAbove) i))) -
                  x j ^ (k + l + 3) *
                    (evalZAt (x ∘ j.succAbove) (polyOmega k) *
                      ∏ i : Fin k, (1 - (1 - x j) * (x ∘ j.succAbove) i) * (1 - (1 - x j) * (1 - (x ∘ j.succAbove) i))) := by ring
              _ = (1 - x j) ^ (k + l + 3) * ((1 - x j) ^ k *
                    ∑ d ∈ Finset.range ((k + 1) / 2 + 1), cd d * ((1 - x j)⁻¹ * (1 - (1 - x j)⁻¹)) ^ d) -
                  x j ^ (k + l + 3) * (x j ^ k *
                    ∑ d ∈ Finset.range ((k + 1) / 2 + 1), cd d * ((x j)⁻¹ * (1 - (x j)⁻¹)) ^ d) := by
                  rw [← hspec_bar, ← hspec_pos]
              _ = ∑ d ∈ Finset.range ((k + 1) / 2 + 1),
                    cd d * ((1 - x j) ^ (2 * k + l + 3) * ((1 - x j)⁻¹ * (1 - (1 - x j)⁻¹)) ^ d -
                            x j ^ (2 * k + l + 3) * ((x j)⁻¹ * (1 - (x j)⁻¹)) ^ d) := by
                  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← hexp_m,
                    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun d _ => by ring
              _ = _ := by
                  refine Finset.sum_congr rfl fun d hd => ?_
                  have hd_le : d ≤ (k + 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
                  have hm_ge : 3 * d ≤ 2 * k + l + 3 := by omega
                  -- Simplify `(1 - x j)^m * z(1/(1 - x j))^d` and `x j^m * z(1/x j)^d`!
                  have hz1 : (1 - x j) ^ (2 * k + l + 3) * ((1 - x j)⁻¹ * (1 - (1 - x j)⁻¹)) ^ d =
                      (-1 : K) ^ d * x j ^ d * (1 - x j) ^ (2 * k + l + 3 - 2 * d) := by
                    have hsplit : 2 * k + l + 3 = (2 * k + l + 3 - 2 * d) + 2 * d := by omega
                    have hbase : (1 - x j) ^ 2 * ((1 - x j)⁻¹ * (1 - (1 - x j)⁻¹)) = -(x j) := by
                      have hinv := mul_inv_cancel₀ (hx_bar_nz j)
                      calc (1 - x j) ^ 2 * ((1 - x j)⁻¹ * (1 - (1 - x j)⁻¹))
                          = ((1 - x j) * (1 - x j)⁻¹) * (1 - x j) -
                            ((1 - x j) * (1 - x j)⁻¹) * ((1 - x j) * (1 - x j)⁻¹) := by ring
                        _ = -(x j) := by rw [hinv]; ring
                    conv_lhs => rw [hsplit]
                    rw [pow_add, mul_assoc, pow_mul, ← mul_pow, hbase, neg_eq_neg_one_mul, mul_pow]
                    ring
                  have hz2 : x j ^ (2 * k + l + 3) * ((x j)⁻¹ * (1 - (x j)⁻¹)) ^ d =
                      (-1 : K) ^ d * (1 - x j) ^ d * x j ^ (2 * k + l + 3 - 2 * d) := by
                    have hsplit : 2 * k + l + 3 = (2 * k + l + 3 - 2 * d) + 2 * d := by omega
                    have hbase : x j ^ 2 * ((x j)⁻¹ * (1 - (x j)⁻¹)) = -(1 - x j) := by
                      have hinv := mul_inv_cancel₀ (hx_nz j)
                      calc x j ^ 2 * ((x j)⁻¹ * (1 - (x j)⁻¹))
                          = (x j * (x j)⁻¹) * x j - (x j * (x j)⁻¹) * (x j * (x j)⁻¹) := by ring
                        _ = -(1 - x j) := by rw [hinv]; ring
                    conv_lhs => rw [hsplit]
                    rw [pow_add, mul_assoc, pow_mul, ← mul_pow, hbase, neg_eq_neg_one_mul, mul_pow]
                    ring
                  have hsplit3 : 2 * k + l + 3 - 2 * d = d + (2 * k + l + 3 - 3 * d) := by omega
                  rw [hz1, hz2, hsplit3, pow_add, pow_add, mul_pow]
                  ring
          -- Combine everything for column `j`
          simp only [map_mul, map_pow, map_one, map_intCast, map_prod, zVar, map_sub]
          rw [hOmk_eq]
          let brack : K :=
            (1 - x j) ^ (k + l + 3) *
              (∏ i : Fin k, (1 - x j * (x ∘ j.succAbove) i) * (1 - x j * (1 - (x ∘ j.succAbove) i))) -
            x j ^ (k + l + 3) *
              (∏ i : Fin k, (1 - (1 - x j) * (x ∘ j.succAbove) i) * (1 - (1 - x j) * (1 - (x ∘ j.succAbove) i)))
          have halg_brack' :
              ((1 - alg (X j)) ^ (k + l + 3) *
                  ∏ i : Fin k, (1 - alg (X (j.succAbove i)) * alg (X j)) *
                    (1 - (1 - alg (X (j.succAbove i))) * alg (X j)) -
               alg (X j) ^ (k + l + 3) *
                  ∏ i : Fin k, (1 - alg (X (j.succAbove i)) * (1 - alg (X j))) *
                    (1 - (1 - alg (X (j.succAbove i))) * (1 - alg (X j)))) = brack := by
            simpa only [map_sub, map_mul, map_pow, map_one, map_prod] using halg_brack
          rw [halg_brack']
          simp only [Int.cast_neg, Int.cast_one]
          calc ((-1 : K) ^ (k + j.val) *
                  (evalZAt (x ∘ j.succAbove) (polyOmega k) * alg (MvPolynomial.rename j.succAbove (polyDf k (cutoffVec k l)))) *
                  ∏ i : Fin k, alg (X (j.succAbove i)) * (1 - alg (X (j.succAbove i)))) * brack
              = Cj j * (evalZAt (x ∘ j.succAbove) (polyOmega k) * brack) := by
                  rw [hCj_eq]; simp only [alg, x]; ring
            _ = Cj j * ∑ d ∈ Finset.range ((k + 1) / 2 + 1),
                  cd d * (-1 : K) ^ d *
                  ((x j * (1 - x j)) ^ d *
                    ((1 - x j) ^ (2 * k + l + 3 - 3 * d) - x j ^ (2 * k + l + 3 - 3 * d))) := by
                  rw [hstep1]
            _ = ∑ d ∈ Finset.range ((k + 1) / 2 + 1),
                  cd d * (-1 : K) ^ d *
                    (Cj j * ((x j * (1 - x j)) ^ d *
                      ((1 - x j) ^ (2 * k + l + 3 - 3 * d) - x j ^ (2 * k + l + 3 - 3 * d)))) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun d _ => by ring
        simp_rw [hj_eq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
      rw [hLHS]
      -- Split `d = 0` from `1 <= d <= (k + 1) / 2`!
      rw [Finset.sum_range_succ']
      -- Show every `d + 1` term (`1 <= d + 1 <= (k + 1) / 2`) vanishes!
      have hvanish : ∀ d ∈ Finset.range ((k + 1) / 2),
          cd (d + 1) * (-1 : K) ^ (d + 1) *
            ∑ j : Fin (k + 1), Cj j *
              ((x j * (1 - x j)) ^ (d + 1) *
                ((1 - x j) ^ (2 * k + l + 3 - 3 * (d + 1)) - x j ^ (2 * k + l + 3 - 3 * (d + 1)))) = 0 := by
        intro d hd
        set D := d + 1
        have hD_pos : 1 ≤ D := by omega
        have hD_le : D ≤ (k + 1) / 2 := by
          have := Finset.mem_range.mp hd; omega
        let vD : Fin (k + 1) → K := fun j =>
          (x j * (1 - x j)) ^ D *
            ((1 - x j) ^ (2 * k + l + 3 - 3 * D) - x j ^ (2 * k + l + 3 - 3 * D))
        -- Identify the sum with `(A.updateRow (Fin.last k) vD).det` by Laplace expansion!
        have hsum_det : (∑ j : Fin (k + 1), Cj j * vD j) = (A.updateRow (Fin.last k) vD).det := by
          rw [Matrix.det_succ_row (A.updateRow (Fin.last k) vD) (Fin.last k)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsub : (A.updateRow (Fin.last k) vD).submatrix (Fin.last k).succAbove j.succAbove =
              A.submatrix (Fin.last k).succAbove j.succAbove := by
            ext r c
            simp only [Matrix.submatrix_apply, Fin.succAbove_last]
            exact congrFun (Matrix.updateRow_ne (Fin.castSucc_ne_last r)) (j.succAbove c)
          rw [hsub, Matrix.updateRow_self]
          simp only [Cj, Fin.val_last]
          ring
        rw [show (∑ j : Fin (k + 1), Cj j *
              ((x j * (1 - x j)) ^ D *
                ((1 - x j) ^ (2 * k + l + 3 - 3 * D) - x j ^ (2 * k + l + 3 - 3 * D)))) =
            (A.updateRow (Fin.last k) vD).det from hsum_det]
        suffices hdet0 : (A.updateRow (Fin.last k) vD).det = 0 by rw [hdet0, mul_zero]
        by_cases hcase : D < l + 1
        · -- Case 1: `1 <= D < l + 1` -> `vD` equals row `k - D` of `A`!
          have hi_lt : k - D < k + 1 := by omega
          let i0 : Fin (k + 1) := ⟨k - D, hi_lt⟩
          have hi0_ne : i0 ≠ Fin.last k := by
            intro h; have := congrArg Fin.val h; simp [i0] at this; omega
          have hrow_eq : vD = A i0 := by
            ext j
            simp only [vD, A, i0, RingHom.mapMatrix_apply, Matrix.map_apply, matrixDf,
              Matrix.of_apply, map_sub, map_mul, map_pow, map_one, alg, x]
            have hf_i0 : cutoffVec (k + 1) (l + 1) ⟨k - D, hi_lt⟩ = l + 2 - D := by
              rw [cutoffVec_eq_pos (by simp; omega)]; simp; omega
            rw [hf_i0]
            have he1 : k + 1 - 1 - (k - D) = D := by omega
            have he2 : k + 1 + (k - D) + (l + 2 - D) = D + (2 * k + l + 3 - 3 * D) := by omega
            rw [he1, he2, pow_add, pow_add, mul_pow]
            ring
          rw [hrow_eq]
          exact Matrix.det_zero_of_row_eq hi0_ne (by rw [Matrix.updateRow_ne hi0_ne, Matrix.updateRow_self])
        · -- Case 2: `l + 1 <= D <= (k + 1) / 2` -> `vD` lies in the `ℤ`-span of rows `0, ..., k - l - 1` of `A`!
          have hDl : l + 1 ≤ D := by omega
          have hr_pos : 1 ≤ 2 * k + l + 3 - 3 * D := by omega
          let qD : Polynomial ℤ := Polynomial.X ^ D * polyQ (2 * k + l + 3 - 3 * D)
          have hqD_deg : qD.natDegree ≤ k := by
            have hqd := polyQ_natDegree_le (2 * k + l + 3 - 3 * D) hr_pos
            calc qD.natDegree
                ≤ (Polynomial.X ^ D : Polynomial ℤ).natDegree +
                  (polyQ (2 * k + l + 3 - 3 * D)).natDegree := Polynomial.natDegree_mul_le
              _ ≤ D + (2 * k + l + 3 - 3 * D - 1) / 2 := by
                  rw [Polynomial.natDegree_X_pow]; exact Nat.add_le_add_left hqd _
              _ ≤ k := by omega
          have hqD_low : ∀ t : ℕ, t < l + 1 → qD.coeff t = 0 := by
            intro t ht
            simp only [qD, Polynomial.coeff_X_pow_mul']
            simp [show ¬ D ≤ t by omega]
          rcases polyQ_basis_span hlk qD hqD_deg hqD_low with ⟨c, hc⟩
          refine det_updateRow_last_eq_zero_of_row_span (s := k - l) (by omega) A (fun i => (c i : K)) vD ?_
          intro j
          -- Evaluate `hc` at `z_j = x j * (1 - x j)` and multiply by `(1 - 2 * x j)`!
          have hev := congrArg (fun p : Polynomial ℤ => (1 - 2 * x j) * Polynomial.aeval (x j * (1 - x j)) p) hc
          have hpolyQ_K : ∀ r : ℕ,
              (1 - 2 * x j) * Polynomial.aeval (x j * (1 - x j)) (polyQ r) =
                (1 - x j) ^ r - x j ^ r := fun r => by
            have hq := polyQ_eval_z r (x j)
            simp only [Polynomial.aeval_def] at hq ⊢
            have halg : (@algebraMap ℤ K _ _ OreLocalization.instAlgebra) =
                (@algebraMap ℤ K _ _ (Ring.toIntAlgebra K)) := RingHom.ext_int _ _
            rw [halg]
            exact hq
          have hLHS_ev : (1 - 2 * x j) * Polynomial.aeval (x j * (1 - x j)) qD = vD j := by
            simp only [qD, vD, map_mul, map_pow, Polynomial.aeval_X]
            rw [mul_left_comm, hpolyQ_K]
          have hRHS_ev :
              (1 - 2 * x j) * Polynomial.aeval (x j * (1 - x j))
                (∑ i : Fin (k - l), Polynomial.C (c i) * (Polynomial.X ^ (k - i.val) * polyQ (2 * i.val + 1))) =
              ∑ i : Fin (k - l), (c i : K) * A ⟨i.val, by omega⟩ j := by
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [map_mul, map_pow, Polynomial.aeval_X]
            have hA_i : A ⟨i.val, by omega⟩ j =
                (x j * (1 - x j)) ^ (k - i.val) * ((1 - x j) ^ (2 * i.val + 1) - x j ^ (2 * i.val + 1)) := by
              simp only [A, RingHom.mapMatrix_apply, Matrix.map_apply, matrixDf, Matrix.of_apply,
                map_sub, map_mul, map_pow, map_one, alg, x]
              have hf0 : cutoffVec (k + 1) (l + 1) ⟨i.val, by omega⟩ = 0 :=
                cutoffVec_eq_zero (by have := i.isLt; dsimp; omega)
              rw [hf0, add_zero]
              have he1 : k + 1 - 1 - i.val = k - i.val := by omega
              have he2 : k + 1 + i.val = (k - i.val) + (2 * i.val + 1) := by have := i.isLt; omega
              rw [he1, he2, pow_add, pow_add, mul_pow]
              ring
            rw [hA_i, ← hpolyQ_K (2 * i.val + 1)]
            have hC_int : Polynomial.aeval (x j * (1 - x j)) (Polynomial.C (c i)) = (c i : K) := by
              simp
            rw [hC_int]
            ring
          rw [hLHS_ev, hRHS_ev] at hev
          exact hev
      rw [Finset.sum_eq_zero hvanish, zero_add]
      -- Now evaluate the `d = 0` term: `cd 0 * ∑ j, Cj j * ((1 - x j)^(2k+l+3) - x j^(2k+l+3)) = evalZAt x (polyOmega (k+1)) * A.det`!
      have hc0_eq : cd 0 = alg (evalZ (polyOmega (k + 1))) := by
        simp only [cd, hΩ_c0, halg_eq_eval, eval₂_evalZ]
      have hdet_eq :
          (∑ j : Fin (k + 1), Cj j *
            ((x j * (1 - x j)) ^ 0 *
              ((1 - x j) ^ (2 * k + l + 3 - 3 * 0) - x j ^ (2 * k + l + 3 - 3 * 0)))) =
          alg (polyDf (k + 1) (cutoffVec (k + 1) (l + 1))) := by
        rw [polyDf, RingHom.map_det]
        change _ = A.det
        rw [Matrix.det_succ_row A (Fin.last k)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlast_entry : A (Fin.last k) j = (1 - x j) ^ (2 * k + l + 3) - x j ^ (2 * k + l + 3) := by
          simp only [A, RingHom.mapMatrix_apply, Matrix.map_apply, matrixDf, Matrix.of_apply,
            map_sub, map_mul, map_pow, map_one, alg, x, Fin.val_last, cutoffVec_succ_last hlk]
          have h1 : k + 1 - 1 - k = 0 := by omega
          have h2 : k + 1 + k + (l + 2) = 2 * k + l + 3 := by omega
          rw [h1, h2, pow_zero, pow_zero, one_mul, one_mul]
        simp only [Cj, hlast_entry, pow_zero, one_mul, mul_zero, Nat.sub_zero, Fin.val_last]
        ring
      rw [pow_zero, mul_one, hc0_eq, hdet_eq, map_mul]

/-- **Theorem 1.2 (`paper.tex`, eq. (1.3)):**
For every integer `k >= 1` and every integer `0 <= l <= k`, the polynomial identity
`Δ * H_f = D_f * H_0` holds in `ℤ[x_1, ..., x_k]` for the cutoff vector `f`. -/
theorem theorem_1_2_determinant_identity (k l : ℕ) (_hk : 1 ≤ k) (hl : l ≤ k) :
    polyDelta k * polyHf k (cutoffVec k l) = polyDf k (cutoffVec k l) * polyH0 k := by
  have hF := polyFkl_eq_omega_mul_Df k l hl
  have h1 := congrArg (fun p => ((-1 : ℤ) ^ k) • (polyDelta k * p)) hF
  have hsign : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hLHS : ((-1 : ℤ) ^ k) • (polyDelta k * polyFkl k l) = polyDelta k * polyHf k (cutoffVec k l) := by
    unfold polyFkl
    rw [mul_smul_comm, smul_smul, hsign, one_smul]
  have hRHS : ((-1 : ℤ) ^ k) • (polyDelta k * (evalZ (polyOmega k) * polyDf k (cutoffVec k l))) =
      polyDf k (cutoffVec k l) * polyH0 k := by
    rw [← mul_assoc, ← polyPhi_eq_delta_mul_omega k]
    unfold polyPhi
    rw [smul_mul_assoc, smul_smul, hsign, one_smul, mul_comm]
  rw [hLHS, hRHS] at h1
  exact h1

end BehrendGogMagog
