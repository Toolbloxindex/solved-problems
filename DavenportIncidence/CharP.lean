module

public import DavenportIncidence.Prelim
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Characteristic-p Exactness, Iterated Transfer, and Non-Homocyclic Lower Bounds

This module formalizes Section 3 (**Theorem 1**, `thm:charp`) of
*Coding-Theoretic Zero-Sum Incidence Identities, Characteristic-p Exactness,
and Exact Thresholds for Elementary Abelian 2-Groups*:

1. **Iterated `p`-characteristic transfer**:
   `kappa_s(Q × H; F_p) ≤ kappa_{s + D(H) - 1}(Q; F_p)` for every finite abelian group `Q`
   and finite abelian `p`-group `H`.
2. **Exact threshold for `p`-groups in characteristic `p`**:
   `kappa_t(H; F_p) = D(H) + t` (and `kappa_t(H; K) = D(H) + t` whenever `CharP K p`).
3. **Universal lower bound**:
   `D(G) + t ≤ kappa_t(G; K)` for every finite abelian group `G` and every field `K`.
4. **Non-homocyclic sharpness**:
   `m_r * t + D^*(Q) ≤ kappa_t(Q; K)` whenever `Q ≃+ C_{m_1} × ... × C_{m_r}` with
   `1 < m_1 ∣ ... ∣ m_r` and `char(K) = 0 ∨ ¬ char(K) ∣ m_r`, together with the exact
   integer determinant `det (choose (m * k) j) = m ^ (t * (t + 1) / 2)`.

We also export the general unitriangular polynomial change-of-basis lemma and elementary
symmetric polynomial evaluation API for reuse in `SimplexDet.lean` and `Hamming.lean`.
-/

@[expose] public section

namespace DavenportIncidence

open Finset MvPolynomial Matrix

section ElementarySymmetric

/-- The `j`-th elementary symmetric polynomial in the variables `{X_i : i ∈ S}`. -/
noncomputable def elemSymmPoly (R : Type*) [CommRing R] {N : ℕ} (S : Finset (Fin N)) (j : ℕ) :
    MvPolynomial (Fin N) R :=
  ∑ A ∈ S.powersetCard j, ∏ i ∈ A, MvPolynomial.X i

theorem totalDegree_elemSymmPoly_le (R : Type*) [CommRing R] {N : ℕ}
    (S : Finset (Fin N)) (j : ℕ) :
    (elemSymmPoly R S j).totalDegree ≤ j := by
  unfold elemSymmPoly
  refine MvPolynomial.totalDegree_finsetSum_le fun A hA => ?_
  have hcard : A.card = j := (Finset.mem_powersetCard.mp hA).2
  exact (totalDegree_prod_X_le R A).trans hcard.le

theorem eval_elemSymmPoly_indVec (R : Type*) [CommRing R] {N : ℕ}
    (S E : Finset (Fin N)) (j : ℕ) :
    MvPolynomial.eval (indVec R E) (elemSymmPoly R S j) = (((E ∩ S).card.choose j : ℕ) : R) := by
  classical
  unfold elemSymmPoly
  rw [map_sum]
  simp_rw [eval_prod_X_indVec]
  rw [Finset.sum_boole]
  congr 1
  have hfilt : (S.powersetCard j).filter (fun A => A ⊆ E) = (E ∩ S).powersetCard j := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    tauto
  rw [hfilt, Finset.card_powersetCard]

theorem eval_elemSymmPoly_zero (R : Type*) [CommRing R] {N : ℕ}
    (S : Finset (Fin N)) (j : ℕ) :
    MvPolynomial.eval (0 : Fin N → R) (elemSymmPoly R S j) = if j = 0 then 1 else 0 := by
  have h0 : (0 : Fin N → R) = indVec R (∅ : Finset (Fin N)) := by
    funext i; simp [indVec]
  rw [h0, eval_elemSymmPoly_indVec]
  simp only [Finset.empty_inter, Finset.card_empty]
  cases j with
  | zero => simp
  | succ j => simp

end ElementarySymmetric

section UnitriangularPolyBasis

open Polynomial

/-- The rational binomial polynomial `C (1/j!) * ∏_{u < j} (X - u) ∈ ℚ[X]`. -/
noncomputable def binomPolyQ (j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((j.factorial : ℚ)⁻¹) * ∏ u ∈ Finset.range j, (Polynomial.X - Polynomial.C (u : ℚ))

/-- The scaled rational binomial polynomial `m^j * choose(X/m, j) = (1/j!) * ∏_{u < j} (X - m*u) ∈ ℚ[X]`. -/
noncomputable def scaledBinomPolyQ (m j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((j.factorial : ℚ)⁻¹) *
    ∏ u ∈ Finset.range j, (Polynomial.X - Polynomial.C ((m * u : ℕ) : ℚ))

lemma prod_linear_monic (s : Finset ℕ) (f : ℕ → ℚ) :
    (∏ u ∈ s, (Polynomial.X - Polynomial.C (f u))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun u _ => Polynomial.monic_X_sub_C (f u)

lemma prod_linear_natDegree (s : Finset ℕ) (f : ℕ → ℚ) :
    (∏ u ∈ s, (Polynomial.X - Polynomial.C (f u))).natDegree = s.card := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun u _ => Polynomial.monic_X_sub_C (f u)]
  simp

lemma binomPolyQ_natDegree (j : ℕ) : (binomPolyQ j).natDegree = j := by
  unfold binomPolyQ
  have hc : ((j.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  rw [Polynomial.natDegree_C_mul hc, prod_linear_natDegree, Finset.card_range]

lemma binomPolyQ_leadingCoeff (j : ℕ) : (binomPolyQ j).leadingCoeff = (j.factorial : ℚ)⁻¹ := by
  unfold binomPolyQ
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      (prod_linear_monic _ _).leadingCoeff, mul_one]

lemma scaledBinomPolyQ_natDegree (m j : ℕ) : (scaledBinomPolyQ m j).natDegree = j := by
  unfold scaledBinomPolyQ
  have hc : ((j.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  rw [Polynomial.natDegree_C_mul hc, prod_linear_natDegree, Finset.card_range]

lemma scaledBinomPolyQ_leadingCoeff (m j : ℕ) :
    (scaledBinomPolyQ m j).leadingCoeff = (j.factorial : ℚ)⁻¹ := by
  unfold scaledBinomPolyQ
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      (prod_linear_monic _ _).leadingCoeff, mul_one]

lemma eval_prod_X_sub_range_nat (n j : ℕ) :
    Polynomial.eval (n : ℚ) (∏ u ∈ Finset.range j, (Polynomial.X - Polynomial.C (u : ℚ))) =
      (n.descFactorial j : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, Polynomial.eval_mul, ih, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Nat.descFactorial_succ]
    by_cases h : j ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub h]; ring
    · have h0 : n.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have h0' : n - j = 0 := by omega
      simp [h0, h0']

theorem eval_binomPolyQ_nat (n j : ℕ) :
    Polynomial.eval (n : ℚ) (binomPolyQ j) = (n.choose j : ℚ) := by
  unfold binomPolyQ
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_prod_X_sub_range_nat,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp

theorem eval_scaledBinomPolyQ_mul (m k j : ℕ) :
    Polynomial.eval ((m * k : ℕ) : ℚ) (scaledBinomPolyQ m j) =
      (m : ℚ) ^ j * (k.choose j : ℚ) := by
  unfold scaledBinomPolyQ
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hfac :
      ∏ u ∈ Finset.range j, Polynomial.eval ((m * k : ℕ) : ℚ) (Polynomial.X - Polynomial.C ((m * u : ℕ) : ℚ)) =
      (m : ℚ) ^ j * ∏ u ∈ Finset.range j, Polynomial.eval (k : ℚ) (Polynomial.X - Polynomial.C (u : ℚ)) := by
    have hterm : ∀ u ∈ Finset.range j,
        Polynomial.eval ((m * k : ℕ) : ℚ) (Polynomial.X - Polynomial.C ((m * u : ℕ) : ℚ)) =
        (m : ℚ) * Polynomial.eval (k : ℚ) (Polynomial.X - Polynomial.C (u : ℚ)) := by
      intro u _
      simp [Nat.cast_mul]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hfac, ← Polynomial.eval_prod, eval_prod_X_sub_range_nat,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp

/-- Any polynomial of degree `< n` over `ℚ` is a `ℚ`-linear combination of a degree-indexed
polynomial family `p 0, ..., p (n - 1)` with `(p i).natDegree = i` and `(p i).leadingCoeff ≠ 0`. -/
lemma poly_eq_sum_of_degree_lt (p : ℕ → Polynomial ℚ)
    (hdeg : ∀ i, (p i).natDegree = i) (hlc : ∀ i, (p i).leadingCoeff ≠ 0) :
    ∀ (n : ℕ) (f : Polynomial ℚ), f.degree < (n : WithBot ℕ) →
      ∃ c : Fin n → ℚ, f = ∑ i : Fin n, Polynomial.C (c i) * p i.val := by
  intro n
  induction n with
  | zero =>
    intro f hf
    have hf0 : f = 0 := by
      by_contra hne
      have h0 : (0 : WithBot ℕ) ≤ f.degree := by
        rw [Polynomial.degree_eq_natDegree hne]
        exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
      exact not_lt_of_ge h0 hf
    exact ⟨Fin.elim0, by simp [hf0]⟩
  | succ n ih =>
    intro f hf
    let α : ℚ := f.coeff n / (p n).leadingCoeff
    let g : Polynomial ℚ := f - Polynomial.C α * p n
    have hg_deg : g.degree < (n : WithBot ℕ) := by
      by_cases hg0 : g = 0
      · rw [hg0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
      · rw [Polynomial.degree_eq_natDegree hg0, Nat.cast_lt]
        have hf_nat : f.natDegree ≤ n := by
          by_cases hf0 : f = 0
          · simp [hf0]
          · rw [Polynomial.degree_eq_natDegree hf0] at hf
            have hlt : f.natDegree < n + 1 := Nat.cast_lt.mp hf
            omega
        have hg_le : g.natDegree ≤ n := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le hf_nat ?_)
          exact (Polynomial.natDegree_C_mul_le α (p n)).trans (hdeg n).le
        have hg_coeff : g.coeff n = 0 := by
          simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hpn : (p n).coeff n = (p n).leadingCoeff := by
            rw [Polynomial.leadingCoeff, hdeg n]
          rw [hpn]
          have hne := hlc n
          simp only [α]
          field_simp
          ring
        by_contra hge
        have heq : g.natDegree = n := by omega
        have hlc0 : g.leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, heq, hg_coeff]
        exact hg0 (Polynomial.leadingCoeff_eq_zero.mp hlc0)
    obtain ⟨c', hc'⟩ := ih g hg_deg
    refine ⟨Fin.snoc c' α, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [← hc']
    simp [g]

/-- General unitriangular change-of-basis matrix between two polynomial bases `p` and `q`
of exact degree `j` and matching nonzero leading coefficients. -/
theorem exists_unitriangular_poly_basis (p q : ℕ → Polynomial ℚ)
    (hdegP : ∀ j, (p j).natDegree = j) (hdegQ : ∀ j, (q j).natDegree = j)
    (hlc : ∀ j, (p j).leadingCoeff = (q j).leadingCoeff)
    (hlc_ne : ∀ j, (p j).leadingCoeff ≠ 0) (d : ℕ) :
    ∃ U : Matrix (Fin d) (Fin d) ℚ,
      (∀ i j : Fin d, j < i → U i j = 0) ∧
      (∀ j : Fin d, U j j = 1) ∧
      U.det = 1 ∧
      ∀ (x : ℚ) (j : Fin d), ∑ i : Fin d, Polynomial.eval x (p i.val) * U i j =
        Polynomial.eval x (q j.val) := by
  have hex : ∀ j : Fin d, ∃ c : Fin j.val → ℚ,
      q j.val = p j.val + ∑ i : Fin j.val, Polynomial.C (c i) * p i.val := by
    intro j
    let diff := q j.val - p j.val
    have hdiff_deg : diff.degree < (j.val : WithBot ℕ) := by
      by_cases hd0 : diff = 0
      · rw [hd0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe j.val
      · rw [Polynomial.degree_eq_natDegree hd0, Nat.cast_lt]
        have hle : diff.natDegree ≤ j.val :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le (hdegQ j.val).le (hdegP j.val).le)
        have hcoeff : diff.coeff j.val = 0 := by
          simp only [diff, Polynomial.coeff_sub]
          have h1 : (q j.val).coeff j.val = (q j.val).leadingCoeff := by
            rw [Polynomial.leadingCoeff, hdegQ j.val]
          have h2 : (p j.val).coeff j.val = (p j.val).leadingCoeff := by
            rw [Polynomial.leadingCoeff, hdegP j.val]
          rw [h1, h2, hlc j.val, sub_self]
        by_contra hge
        have heq : diff.natDegree = j.val := by omega
        exact hd0 (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, heq, hcoeff]))
    obtain ⟨c, hc⟩ := poly_eq_sum_of_degree_lt p hdegP hlc_ne j.val diff hdiff_deg
    refine ⟨c, ?_⟩
    have hsub : q j.val - p j.val = ∑ i : Fin j.val, Polynomial.C (c i) * p i.val := hc
    exact eq_add_of_sub_eq' (by simpa [add_comm] using hsub)
  choose c hc using hex
  let U : Matrix (Fin d) (Fin d) ℚ := fun i j =>
    if i = j then 1
    else if h : i.val < j.val then c j ⟨i.val, h⟩
    else 0
  have htri : ∀ i j : Fin d, j < i → U i j = 0 := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hnot : ¬ i.val < j.val := not_lt.mpr (le_of_lt hij)
    simp only [U, hne, hnot, ↓reduceIte, ↓reduceDIte]
  have hdiag : ∀ j : Fin d, U j j = 1 := fun j => by simp [U]
  have hdet : U.det = 1 := by
    have hbt : U.BlockTriangular id := fun i j hij => htri i j hij
    rw [Matrix.det_of_isUpperTriangular hbt]
    simp [hdiag]
  refine ⟨U, htri, hdiag, hdet, ?_⟩
  intro x j
  have hpoly := congrArg (Polynomial.eval x) (hc j)
  rw [Polynomial.eval_add, show Polynomial.eval x (∑ i : Fin j.val, Polynomial.C (c j i) * p i.val) =
      ∑ i : Fin j.val, c j i * Polynomial.eval x (p i.val) from by
    change (Polynomial.evalRingHom x) (∑ i : Fin j.val, Polynomial.C (c j i) * p i.val) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by simp] at hpoly
  rw [hpoly]
  -- Split `∑ i : Fin d` into `i = j` and `i < j` (the rest are 0).
  have hsplit : ∑ i : Fin d, Polynomial.eval x (p i.val) * U i j =
      Polynomial.eval x (p j.val) * U j j +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val),
          Polynomial.eval x (p i.val) * U i j := by
    have hsub : insert j (Finset.univ.filter (fun i : Fin d => i.val < j.val)) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp)]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
      have hgt : j < i := lt_of_le_of_ne (not_lt.mp hi.2) (Ne.symm hi.1)
      rw [htri i j hgt, mul_zero]
  rw [hsplit, hdiag j, mul_one]
  congr 1
  refine Finset.sum_bij (fun (i : Fin d) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j.val))
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (by
      have := congrArg Fin.val h
      exact this))
    (fun k _ => ⟨⟨k.val, lt_trans k.isLt j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩,
      Fin.ext rfl⟩)
    (fun i hi => ?_)
  have hlt : i.val < j.val := (Finset.mem_filter.mp hi).2
  have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
  simp only [U, hne, hlt, ↓reduceIte, ↓reduceDIte]
  ring

/-- **Exact binomial determinant (Theorem 1(4))**:
`det (choose (m * k) j)_{0 ≤ k, j ≤ t} = m ^ (t * (t + 1) / 2)` over `ℤ`. -/
theorem det_binomial_scaled (m t : ℕ) :
    (Matrix.of (fun k j : Fin (t + 1) => ((m * k.val).choose j.val : ℤ))).det =
      (m : ℤ) ^ (t * (t + 1) / 2) := by
  let B : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ :=
    Matrix.of fun k j => ((m * k.val).choose j.val : ℤ)
  have hcast : ((B.det : ℤ) : ℚ) = ((m : ℤ) ^ (t * (t + 1) / 2) : ℤ) := by
    change (Int.castRingHom ℚ) B.det = _
    rw [RingHom.map_det]
    obtain ⟨U, _, _, hUdet, hUeq⟩ := exists_unitriangular_poly_basis binomPolyQ (scaledBinomPolyQ m)
      binomPolyQ_natDegree (scaledBinomPolyQ_natDegree m)
      (fun j => by rw [binomPolyQ_leadingCoeff, scaledBinomPolyQ_leadingCoeff])
      (fun j => by
        rw [binomPolyQ_leadingCoeff]
        exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
      (t + 1)
    let BQ : Matrix (Fin (t + 1)) (Fin (t + 1)) ℚ := B.map (Int.castRingHom ℚ)
    let L : Matrix (Fin (t + 1)) (Fin (t + 1)) ℚ :=
      Matrix.of fun k j => (m : ℚ) ^ j.val * (k.val.choose j.val : ℚ)
    have hmul : BQ * U = L := by
      ext k j
      simp only [BQ, L, B, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
        Int.coe_castRingHom, Int.cast_natCast]
      have h1 : ∑ x : Fin (t + 1), (((m * k.val).choose x.val : ℕ) : ℚ) * U x j =
          ∑ x : Fin (t + 1), Polynomial.eval ((m * k.val : ℕ) : ℚ) (binomPolyQ x.val) * U x j :=
        Finset.sum_congr rfl fun x _ => by rw [eval_binomPolyQ_nat]
      rw [h1, hUeq ((m * k.val : ℕ) : ℚ) j, eval_scaledBinomPolyQ_mul]
    have hLtri : L.BlockTriangular OrderDual.toDual := by
      intro k j hkj
      change k < j at hkj
      simp only [L, Matrix.of_apply, Nat.choose_eq_zero_of_lt hkj, Nat.cast_zero, mul_zero]
    have hdetBQ : BQ.det = L.det := by
      calc BQ.det = BQ.det * U.det := by rw [hUdet, mul_one]
        _ = (BQ * U).det := (Matrix.det_mul BQ U).symm
        _ = L.det := by rw [hmul]
    change BQ.det = _
    rw [hdetBQ, Matrix.det_of_isLowerTriangular L hLtri]
    simp only [L, Matrix.of_apply, Nat.choose_self, Nat.cast_one, mul_one]
    rw [Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ i : Fin (t + 1), i.val = t * (t + 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun x => x) (t + 1), Finset.sum_range_id]
      simp [mul_comm]
    rw [hsum]
    norm_cast
  exact Int.cast_injective hcast

end UnitriangularPolyBasis

section TheoremCharP

/-- **Theorem 1(1) (`thm:charp`)**: Iterated characteristic-`p` transfer:
`kappa_s(Q × H; F_p) ≤ kappa_{s + D(H) - 1}(Q; F_p)` for every finite abelian group `Q`
and every finite abelian `p`-group `H`. -/
theorem kappa_prod_pgroup_le (p s : ℕ) [Fact p.Prime]
    (Q H : Type*) [AddCommGroup Q] [Fintype Q] [AddCommGroup H] [Fintype H]
    (hH : IsPGroup p (Multiplicative H)) :
    kappa (Q × H) (ZMod p) s ≤ kappa Q (ZMod p) (s + davenportConst H - 1) := by
  have hD : 1 ≤ davenportConst H := davenportConst_pos H
  have heq : s + davenportConst H - 1 = s + (davenportConst H - 1) := by omega
  rw [heq]
  apply kappa_le_of_forall (kappa_pos Q (ZMod p) (s + (davenportConst H - 1)))
  intro U
  exact hasIncidenceIdentity_prod_pgroup hH U
    (kappa_spec Q (ZMod p) (s + (davenportConst H - 1)) (Prod.fst ∘ U))

/-- **Theorem 1(3) (`thm:charp`)**: Universal lower bound `D(G) + t ≤ kappa_t(G; K)` for every
finite abelian group `G`, field `K`, and degree `t ≥ 0`. -/
theorem davenportConst_add_le_kappa (G : Type*) [AddCommGroup G] [Fintype G]
    (K : Type*) [Field K] (t : ℕ) :
    davenportConst G + t ≤ kappa G K t := by
  have hD : 1 ≤ davenportConst G := davenportConst_pos G
  let M := davenportConst G - 1
  obtain ⟨W, hW⟩ := exists_zeroSumFree_of_lt_davenportConst (G := G) (by omega : M < davenportConst G)
  let N := t + M
  let U : Fin N → G := fun i =>
    if h : i.val < t then 0 else W ⟨i.val - t, by omega⟩
  have htN : t ≤ N := by omega
  let P : MvPolynomial (Fin N) K :=
    ∏ j : Fin t, (1 - MvPolynomial.X (Fin.castLE htN j))
  have hdeg_factor : ∀ j : Fin t,
      ((1 : MvPolynomial (Fin N) K) - MvPolynomial.X (Fin.castLE htN j)).totalDegree ≤ 1 := by
    intro j
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1
    · exact totalDegree_X_le_one K _
  have hdeg : P.totalDegree ≤ t := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ
      (fun j : Fin t => (1 : MvPolynomial (Fin N) K) -
        MvPolynomial.X (Fin.castLE htN j))).trans ?_
    have hle : ∑ j : Fin t, ((1 : MvPolynomial (Fin N) K) -
            MvPolynomial.X (Fin.castLE htN j)).totalDegree ≤ ∑ _j : Fin t, (1 : ℕ) :=
      Finset.sum_le_sum fun j _ => hdeg_factor j
    exact hle.trans (by simp)
  have heval0 : MvPolynomial.eval (0 : Fin N → K) P = 1 := by
    simp only [P, map_prod, map_sub, map_one, MvPolynomial.eval_X, Pi.zero_apply, sub_zero,
      Finset.prod_const_one]
  have hevalZ : ∀ E ∈ zeroSets U, MvPolynomial.eval (indVec K E) P = 0 := by
    intro E hE
    rw [mem_zeroSets] at hE
    have hex : ∃ j : Fin t, Fin.castLE htN j ∈ E := by
      by_contra hnone
      push Not at hnone
      let E' : Finset (Fin M) := Finset.univ.filter (fun k : Fin M => (⟨t + k.val, by omega⟩ : Fin N) ∈ E)
      have hE'ne : E'.Nonempty := by
        obtain ⟨x, hx⟩ := hE.1
        have hge : t ≤ x.val := by
          by_contra hlt
          push Not at hlt
          exact hnone ⟨x.val, hlt⟩ hx
        refine ⟨⟨x.val - t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        convert hx using 1
        ext; dsimp; omega
      have hE'sum : ∑ k ∈ E', W k = 0 := by
        have hbij : ∑ k ∈ E', W k = ∑ x ∈ E, U x := by
          refine Finset.sum_bij (fun k _ => ⟨t + k.val, by omega⟩)
            (fun k hk => (Finset.mem_filter.mp hk).2)
            (fun a _ b _ h => Fin.ext (by
              have := congrArg Fin.val h; dsimp at this; omega))
            (fun x hx => by
              have hge : t ≤ x.val := by
                by_contra hlt
                push Not at hlt
                exact hnone ⟨x.val, hlt⟩ hx
              refine ⟨⟨x.val - t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · convert hx using 1; ext; dsimp; omega
              · ext; dsimp; omega)
            (fun k _ => by
              have hnot : ¬ t + k.val < t := by omega
              simp only [U, hnot, ↓reduceDIte]
              congr 1; ext; dsimp; omega)
        rw [hbij, hE.2]
      have hmem : E' ∈ zeroSets W := (mem_zeroSets W E').mpr ⟨hE'ne, hE'sum⟩
      rw [hW] at hmem
      exact Finset.notMem_empty E' hmem
    obtain ⟨j₀, hj₀⟩ := hex
    simp only [P, map_prod, map_sub, map_one, MvPolynomial.eval_X, indVec]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  have hlt : N < kappa G K t := lt_kappa_of_hasSeparator ⟨⟨P, hdeg, heval0, hevalZ⟩⟩
  omega

/-- Over the trivial group `PUnit`, `kappa_k(PUnit; K) ≤ k + 1`. -/
lemma kappa_punit_le (K : Type*) [CommRing K] (k : ℕ) :
    kappa PUnit.{1} K k ≤ k + 1 := by
  apply kappa_le_of_forall (Nat.succ_pos k)
  intro U
  refine (disjoint_blocks_identity (U := U) (fun j : Fin (k + 1) => {j}) ?_ ?_).ofInt
  · intro j
    rw [mem_zeroSets]
    exact ⟨Finset.singleton_nonempty j, by simp⟩
  · intro a b hab
    exact Finset.disjoint_singleton.mpr hab

/-- **Theorem 1(2) (`thm:charp`)**: Exact threshold for every finite abelian `p`-group `H`
in characteristic `p`: `kappa_t(H; F_p) = D(H) + t`. -/
theorem kappa_pgroup_zmod_eq (p t : ℕ) [Fact p.Prime]
    (H : Type*) [AddCommGroup H] [Fintype H] (hH : IsPGroup p (Multiplicative H)) :
    kappa H (ZMod p) t = davenportConst H + t := by
  apply le_antisymm
  · have hiso : H ≃+ PUnit.{1} × H :=
      { toFun := fun h => (PUnit.unit, h)
        invFun := Prod.snd
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_add' := fun _ _ => rfl }
    rw [kappa_eq_of_addEquiv hiso]
    calc kappa (PUnit.{1} × H) (ZMod p) t
        ≤ kappa PUnit.{1} (ZMod p) (t + davenportConst H - 1) :=
          kappa_prod_pgroup_le p t PUnit.{1} H hH
      _ ≤ (t + davenportConst H - 1) + 1 := kappa_punit_le (ZMod p) _
      _ = davenportConst H + t := by
          have := davenportConst_pos H
          omega
  · exact davenportConst_add_le_kappa H (ZMod p) t

/-- Characteristic-`p` exactness over ANY field `K` of characteristic `p`:
`kappa_t(H; K) = D(H) + t` whenever `CharP K p`. -/
theorem kappa_pgroup_charP_eq (p t : ℕ) [Fact p.Prime]
    (H : Type*) [AddCommGroup H] [Fintype H] (hH : IsPGroup p (Multiplicative H))
    (K : Type*) [Field K] [CharP K p] :
    kappa H K t = davenportConst H + t := by
  rw [kappa_eq_zmod_of_charP H K p t, kappa_pgroup_zmod_eq p t H hH]

/-- Characterization of `(m : K) ≠ 0` in terms of `ringChar K`: holds iff
`ringChar K = 0 ∨ ¬ ringChar K ∣ m` (for `m ≠ 0`). -/
theorem natCast_ne_zero_iff_ringChar {K : Type*} [Field K] {m : ℕ} (hm : m ≠ 0) :
    (m : K) ≠ 0 ↔ ringChar K = 0 ∨ ¬ ringChar K ∣ m := by
  rw [ne_eq, ringChar.spec K m]
  by_cases h0 : ringChar K = 0
  · simp [h0, hm]
  · simp [h0]

/-- **Theorem 1(4) (`thm:charp`)**: Non-homocyclic sharpness lower bound:
for `Q ≃+ ∀ i : Fin r, ZMod (m i)` with `r ≥ 1`, `1 < m 0`, `m 0 ∣ ... ∣ m (r-1)`,
and any field `K` with `ringChar K = 0 ∨ ¬ ringChar K ∣ m (r-1)`,
we have `m (r-1) * t + D^*(Q) ≤ kappa_t(Q; K)`. -/
theorem non_homocyclic_lower_bound {Q : Type*} [AddCommGroup Q] [Fintype Q]
    {r : ℕ} (hr : 1 ≤ r) (m : Fin r → ℕ)
    (h1lt : ∀ i, 1 < m i) (hdvd : ∀ i j : Fin r, i ≤ j → m i ∣ m j)
    (iso : Q ≃+ ∀ i : Fin r, ZMod (m i))
    (K : Type*) [Field K]
    (hchar : ringChar K = 0 ∨ ¬ ringChar K ∣ m ⟨r - 1, by omega⟩) (t : ℕ) :
    m ⟨r - 1, by omega⟩ * t + davenportStar Q ≤ kappa Q K t := by
  have : ∀ i, NeZero (m i) := fun i => ⟨by have := h1lt i; omega⟩
  let mr := m ⟨r - 1, by omega⟩
  have hmr_gt1 : 1 < mr := h1lt ⟨r - 1, by omega⟩
  have hmr_K : (mr : K) ≠ 0 := (natCast_ne_zero_iff_ringChar (by omega)).mpr hchar
  rw [davenportStar_eq_of_divChain m (fun i => by have := h1lt i; omega) hdvd iso,
      kappa_eq_of_addEquiv iso]
  -- Index the sequence `U = e_0^{m_0 - 1} ... e_{r-2}^{m_{r-2} - 1} e_{r-1}^{mr*(t+1) - 1}`.
  let lastIdx : Fin r := ⟨r - 1, by omega⟩
  let mult : Fin r → ℕ := fun i => if i = lastIdx then mr * (t + 1) - 1 else m i - 1
  let ι := Σ i : Fin r, Fin (mult i)
  let N := Fintype.card ι
  have hN_eq : N = mr * t + ∑ i : Fin r, (m i - 1) := by
    have hcard : N = ∑ i : Fin r, mult i := by simp [N, ι]
    rw [hcard]
    have hsplit : ∑ i : Fin r, mult i =
        mult lastIdx + ∑ i ∈ Finset.univ.erase lastIdx, mult i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
    have hsplit2 : ∑ i : Fin r, (m i - 1) =
        (m lastIdx - 1) + ∑ i ∈ Finset.univ.erase lastIdx, (m i - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
    have hrest : ∑ i ∈ Finset.univ.erase lastIdx, mult i =
        ∑ i ∈ Finset.univ.erase lastIdx, (m i - 1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [mult, (Finset.mem_erase.mp hi).1]
    rw [hsplit, hsplit2, hrest]
    have hlast : mult lastIdx = mr * (t + 1) - 1 := by simp [mult]
    have hmlast : m lastIdx = mr := rfl
    rw [hlast, hmlast]
    have : mr * (t + 1) = mr * t + mr := by ring
    omega
  let eIdx : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let U : Fin N → (∀ i : Fin r, ZMod (m i)) := fun k i =>
    if (eIdx k).1 = i then (1 : ZMod (m i)) else 0
  let S : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => (eIdx k).1 = lastIdx)
  -- Invert the `(t + 1) × (t + 1)` binomial matrix `B` over `K`.
  let B_int : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ :=
    Matrix.of fun k j => ((mr * k.val).choose j.val : ℤ)
  let B_K : Matrix (Fin (t + 1)) (Fin (t + 1)) K := B_int.map (Int.castRingHom K)
  have hdet_ne : B_K.det ≠ 0 := by
    have hdet : B_K.det = (Int.castRingHom K) B_int.det :=
      (RingHom.map_det (Int.castRingHom K) B_int).symm
    rw [hdet, det_binomial_scaled mr t]
    simp only [map_pow, Int.coe_castRingHom, Int.cast_natCast]
    exact pow_ne_zero _ hmr_K
  have hisUnit : IsUnit B_K.det := isUnit_iff_ne_zero.mpr hdet_ne
  let e0 : Fin (t + 1) → K := fun k => if k.val = 0 then 1 else 0
  let θ : Fin (t + 1) → K := B_K⁻¹.mulVec e0
  have hBθ : B_K.mulVec θ = e0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B_K hisUnit, Matrix.one_mulVec]
  let P : MvPolynomial (Fin N) K :=
    ∑ j : Fin (t + 1), MvPolynomial.C (θ j) * elemSymmPoly K S j.val
  have hdeg : P.totalDegree ≤ t := by
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    calc (MvPolynomial.C (θ j) * elemSymmPoly K S j.val).totalDegree
        ≤ (MvPolynomial.C (θ j)).totalDegree + (elemSymmPoly K S j.val).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + j.val := by
          rw [MvPolynomial.totalDegree_C]
          exact Nat.add_le_add_left (totalDegree_elemSymmPoly_le K S j.val) 0
      _ ≤ t := by omega
  have heval_formula : ∀ E : Finset (Fin N),
      MvPolynomial.eval (indVec K E) P =
        ∑ j : Fin (t + 1), θ j * (((E ∩ S).card.choose j.val : ℕ) : K) := by
    intro E
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, eval_elemSymmPoly_indVec]
  have heval0 : MvPolynomial.eval (0 : Fin N → K) P = 1 := by
    have h0 : (0 : Fin N → K) = indVec K (∅ : Finset (Fin N)) := by funext x; simp [indVec]
    rw [h0, heval_formula]
    have hrow0 := congrFun hBθ ⟨0, Nat.succ_pos t⟩
    simp only [Matrix.mulVec, dotProduct, B_K, B_int, Matrix.map_apply, Matrix.of_apply,
      Int.coe_castRingHom, Int.cast_natCast, e0, ↓reduceIte] at hrow0
    rw [← hrow0]
    refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  have hevalZ : ∀ E ∈ zeroSets U, MvPolynomial.eval (indVec K E) P = 0 := by
    intro E hE
    rw [mem_zeroSets] at hE
    -- For every `i ≠ lastIdx`, no element of `E` has coordinate `i`.
    have hno_other : ∀ k ∈ E, (eIdx k).1 = lastIdx := by
      intro k hk
      by_contra hne
      let i₀ := (eIdx k).1
      have hi₀_ne : i₀ ≠ lastIdx := hne
      have hcoord : (∑ x ∈ E, U x) i₀ = 0 := congrFun hE.2 i₀
      rw [Finset.sum_apply] at hcoord
      let E_i := E.filter (fun x => (eIdx x).1 = i₀)
      have hsum_i : ∑ x ∈ E, U x i₀ = (E_i.card : ZMod (m i₀)) := by
        simp only [U, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero,
          add_zero, E_i]
      rw [hsum_i, ZMod.natCast_eq_zero_iff] at hcoord
      have hpos_i : 0 < E_i.card := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
      have hle_i : E_i.card ≤ mult i₀ := by
        let f : E_i → Fin (mult i₀) := fun x =>
          cast (by rw [(Finset.mem_filter.mp x.2).2]) (eIdx x.1).2
        have hf : Function.Injective f := by
          intro a b hab
          apply Subtype.ext; apply eIdx.injective; apply Sigma.ext
          · rw [(Finset.mem_filter.mp a.2).2, (Finset.mem_filter.mp b.2).2]
          · have h1 : HEq (f a) (eIdx a.1).2 := cast_heq _ _
            have h2 : HEq (f b) (eIdx b.1).2 := cast_heq _ _
            rw [hab] at h1
            exact h1.symm.trans h2
        simpa using Fintype.card_le_of_injective f hf
      have hmult_eq : mult i₀ = m i₀ - 1 := by simp [mult, hi₀_ne]
      have hge := Nat.le_of_dvd hpos_i hcoord
      have := h1lt i₀
      omega
    -- Hence `E ⊆ S`, so `E ∩ S = E`, and `mr ∣ E.card` with `1 ≤ E.card ≤ mr * (t + 1) - 1`.
    have hEsubS : E ⊆ S := fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno_other k hk⟩
    have hinter : E ∩ S = E := Finset.inter_eq_left.mpr hEsubS
    have hcoord_last : (∑ x ∈ E, U x) lastIdx = 0 := congrFun hE.2 lastIdx
    rw [Finset.sum_apply] at hcoord_last
    have hsum_last : ∑ x ∈ E, U x lastIdx = (E.card : ZMod mr) := by
      have hall : ∀ x ∈ E, U x lastIdx = (1 : ZMod mr) := fun x hx => by
        simp [U, hno_other x hx]
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_last, ZMod.natCast_eq_zero_iff] at hcoord_last
    have hEpos : 0 < E.card := Finset.card_pos.mpr hE.1
    have hEle : E.card ≤ mr * (t + 1) - 1 := by
      let f : E → Fin (mult lastIdx) := fun x =>
        cast (by rw [hno_other x.1 x.2]) (eIdx x.1).2
      have hf : Function.Injective f := by
        intro a b hab
        apply Subtype.ext; apply eIdx.injective; apply Sigma.ext
        · rw [hno_other a.1 a.2, hno_other b.1 b.2]
        · have h1 : HEq (f a) (eIdx a.1).2 := cast_heq _ _
          have h2 : HEq (f b) (eIdx b.1).2 := cast_heq _ _
          rw [hab] at h1
          exact h1.symm.trans h2
      have h1 := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_coe, Fintype.card_fin, mult, ↓reduceIte] at h1
      exact h1
    obtain ⟨k, hk⟩ := hcoord_last
    have hk_pos : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    have hk_le : k ≤ t := by
      by_contra hgt
      have hge : t + 1 ≤ k := by omega
      have hmul : mr * (t + 1) ≤ mr * k := Nat.mul_le_mul_left mr hge
      omega
    rw [heval_formula, hinter, hk]
    have hrowk := congrFun hBθ ⟨k, by omega⟩
    simp only [Matrix.mulVec, dotProduct, B_K, B_int, Matrix.map_apply, Matrix.of_apply,
      Int.coe_castRingHom, Int.cast_natCast, e0] at hrowk
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte] at hrowk
    rw [← hrowk]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hlt : N < kappa (∀ i : Fin r, ZMod (m i)) K t :=
    lt_kappa_of_hasSeparator ⟨⟨P, hdeg, heval0, hevalZ⟩⟩
  change mr * t + (1 + ∑ i : Fin r, (m i - 1)) ≤ kappa (∀ i : Fin r, ZMod (m i)) K t
  omega

end TheoremCharP

end DavenportIncidence
