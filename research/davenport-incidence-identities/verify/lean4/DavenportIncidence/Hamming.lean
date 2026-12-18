module

public import DavenportIncidence.Fourier
public import DavenportIncidence.SimplexDet
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Universal Hamming-Simplex Lower Bound and Exact Degree-One Thresholds (Theorem 3)

This module formalizes Section 5 (**Theorem 3**, `thm:hamming`) of
*Coding-Theoretic Zero-Sum Incidence Identities, Characteristic-p Exactness,
and Exact Thresholds for Elementary Abelian 2-Groups*:

1. **Universal Hamming-simplex lower bound**: for every `m ≥ 3`, `r ≥ 2^m - 1 - m`, `t ≥ 1`,
   and every field `K` with `char(K) ≠ 2`,
   `2 * t + r + m - 1 ≤ kappa_t(C_2^r; K)`.
2. **Exact degree-one threshold for all ranks**: for every `r ≥ 1`, letting `m(r) ≥ 2` be the
   unique integer with `2^m - m - 1 ≤ r ≤ 2^(m+1) - m - 3`, and every field `K` with
   `char(K) ≠ 2`,
   `kappa_1(C_2^r; K) = min { N ≥ 1 : 2^r (N + 1) < 2^N } = r + m(r) + 1`,
   and every sequence of length `r + m(r) + 1` over `C_2^r` admits an integral `I_1`-identity
   with weights in `{+1, -1}`.
-/

@[expose] public section

namespace DavenportIncidence

open Finset MvPolynomial Matrix

section HammingSimplexCode

/-- The `b`-th standard basis vector of `F_2^m`. -/
def stdBasisTwo (m : ℕ) (b : Fin m) : Fin m → ZMod 2 := Pi.single b 1

/-- The finset of nonzero vectors of `F_2^m`. -/
def nonzeroVecsTwo (m : ℕ) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter (fun v : Fin m → ZMod 2 => v ≠ 0)

/-- The `m` standard basis (pivot) vectors of `F_2^m`. -/
def pivotVecsTwo (m : ℕ) : Finset (Fin m → ZMod 2) :=
  Finset.univ.image (stdBasisTwo m)

/-- The `2^m - 1 - m` non-pivot nonzero vectors of `F_2^m`. -/
def nonPivotVecsTwo (m : ℕ) : Finset (Fin m → ZMod 2) :=
  nonzeroVecsTwo m \ pivotVecsTwo m

lemma stdBasisTwo_ne_zero {m : ℕ} (b : Fin m) : stdBasisTwo m b ≠ 0 := by
  intro h
  have := congrFun h b
  simp [stdBasisTwo] at this

lemma stdBasisTwo_injective (m : ℕ) : Function.Injective (stdBasisTwo m) := by
  intro a b hab
  by_contra hne
  have := congrFun hab a
  simp [stdBasisTwo, Pi.single_eq_of_ne hne] at this

lemma card_nonzeroVecsTwo (m : ℕ) : (nonzeroVecsTwo m).card = 2 ^ m - 1 := by
  have hdisj : Disjoint (nonzeroVecsTwo m) {(0 : Fin m → ZMod 2)} := by
    rw [Finset.disjoint_singleton_right]
    simp [nonzeroVecsTwo]
  have hunion : nonzeroVecsTwo m ∪ {(0 : Fin m → ZMod 2)} = Finset.univ := by
    ext v
    simp only [nonzeroVecsTwo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_singleton, true_and, iff_true]
    exact ne_or_eq v 0
  have htot : (nonzeroVecsTwo m).card + 1 = 2 ^ m := by
    rw [← Finset.card_singleton (0 : Fin m → ZMod 2), ← Finset.card_union_of_disjoint hdisj,
        hunion, Finset.card_univ, Fintype.card_pi]
    simp [ZMod.card]
  omega

lemma pivotVecsTwo_subset_nonzero (m : ℕ) : pivotVecsTwo m ⊆ nonzeroVecsTwo m := by
  intro v hv
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, stdBasisTwo_ne_zero b⟩

lemma card_pivotVecsTwo (m : ℕ) : (pivotVecsTwo m).card = m := by
  rw [pivotVecsTwo, Finset.card_image_of_injective _ (stdBasisTwo_injective m),
      Finset.card_univ, Fintype.card_fin]

lemma card_nonPivotVecsTwo (m : ℕ) : (nonPivotVecsTwo m).card = 2 ^ m - 1 - m := by
  rw [nonPivotVecsTwo, Finset.card_sdiff, Finset.inter_eq_left.mpr (pivotVecsTwo_subset_nonzero m),
      card_nonzeroVecsTwo, card_pivotVecsTwo]

/-- Explicit columns of the generator matrix `G_m` of the `[2^m - 1, 2^m - 1 - m, 3]` binary
Hamming code, indexed directly by `h ∈ F_2^m` (used for `h ≠ 0`) and valued in `nonPivotVecsTwo m → ZMod 2`. -/
def hammingCol (m : ℕ) (h : Fin m → ZMod 2) : nonPivotVecsTwo m → ZMod 2 := fun u =>
  if h ∈ nonPivotVecsTwo m then
    if h = u.1 then 1 else 0
  else
    -- `h = e_b` for a unique `b`; evaluate `u.1 b` (using `∑ b, (if h = e_b then u.1 b else 0)`).
    ∑ b : Fin m, if h = stdBasisTwo m b then u.1 b else 0

lemma hammingCol_nonPivot {m : ℕ} {h : Fin m → ZMod 2} (hh : h ∈ nonPivotVecsTwo m)
    (u : nonPivotVecsTwo m) :
    hammingCol m h u = if h = u.1 then 1 else 0 := by
  simp [hammingCol, hh]

lemma hammingCol_stdBasis {m : ℕ} (b : Fin m) (u : nonPivotVecsTwo m) :
    hammingCol m (stdBasisTwo m b) u = u.1 b := by
  have hnot : stdBasisTwo m b ∉ nonPivotVecsTwo m := by
    simp only [nonPivotVecsTwo, Finset.mem_sdiff, not_and, not_not]
    intro _
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
  simp only [hammingCol, hnot, ↓reduceIte]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hne
    have : stdBasisTwo m b ≠ stdBasisTwo m b' := fun h => hne (stdBasisTwo_injective m h).symm
    simp [this]
  · intro h; exact (h (Finset.mem_univ b)).elim

/-- Exact Hamming-simplex duality: for any binary weight vector `x : (Fin m → ZMod 2) → ZMod 2`,
`∑_{h ≠ 0} x(h) • hammingCol m h = 0` iff `x` agrees on `nonzeroVecsTwo m` with a simplex
codeword `h ↦ ∑ b, ℓ b * h b` for some `ℓ : Fin m → ZMod 2`. -/
theorem sum_hammingCol_eq_zero_iff (m : ℕ) (x : (Fin m → ZMod 2) → ZMod 2) :
    (∑ h ∈ nonzeroVecsTwo m, x h • hammingCol m h = 0) ↔
      ∃ ℓ : Fin m → ZMod 2, ∀ h ∈ nonzeroVecsTwo m, x h = ∑ b : Fin m, ℓ b * h b := by
  have hsplit : nonzeroVecsTwo m = nonPivotVecsTwo m ∪ pivotVecsTwo m := by
    rw [nonPivotVecsTwo, Finset.sdiff_union_of_subset (pivotVecsTwo_subset_nonzero m)]
  have hdisj : Disjoint (nonPivotVecsTwo m) (pivotVecsTwo m) := Finset.sdiff_disjoint
  have hcoord : ∀ u : nonPivotVecsTwo m,
      (∑ h ∈ nonzeroVecsTwo m, x h • hammingCol m h) u =
        x u.1 + ∑ b : Fin m, x (stdBasisTwo m b) * u.1 b := by
    intro u
    rw [hsplit, Finset.sum_union hdisj, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    congr 1
    · rw [Finset.sum_eq_single u.1]
      · simp [Pi.smul_apply, smul_eq_mul, hammingCol_nonPivot u.2]
      · intro h hh hne
        simp [Pi.smul_apply, smul_eq_mul, hammingCol_nonPivot hh, hne]
      · intro h; exact (h u.2).elim
    · rw [pivotVecsTwo, Finset.sum_image (fun a _ b _ h => stdBasisTwo_injective m h)]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Pi.smul_apply, smul_eq_mul, hammingCol_stdBasis b u]
  constructor
  · intro hsum
    refine ⟨fun b => x (stdBasisTwo m b), fun h hh => ?_⟩
    by_cases hnp : h ∈ nonPivotVecsTwo m
    · have hu := congrFun hsum ⟨h, hnp⟩
      rw [hcoord ⟨h, hnp⟩] at hu
      simp only [Pi.zero_apply] at hu
      -- In `ZMod 2`, `a + b = 0 → a = b`.
      have hself : ∀ a : ZMod 2, a + a = 0 := fun a => by
        rcases zmod2_eq_zero_or_one a with rfl | rfl
        · simp
        · exact ZMod.val_injective 2 rfl
      calc x h = x h + (∑ b : Fin m, x (stdBasisTwo m b) * h b +
              ∑ b : Fin m, x (stdBasisTwo m b) * h b) := by rw [hself, add_zero]
        _ = (x h + ∑ b : Fin m, x (stdBasisTwo m b) * h b) +
              ∑ b : Fin m, x (stdBasisTwo m b) * h b := by ring
        _ = 0 + ∑ b : Fin m, x (stdBasisTwo m b) * h b := by rw [hu]
        _ = ∑ b : Fin m, x (stdBasisTwo m b) * h b := zero_add _
    · have hpiv : h ∈ pivotVecsTwo m := by
        rw [hsplit] at hh
        exact (Finset.mem_union.mp hh).resolve_left hnp
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hpiv
      rw [Finset.sum_eq_single b]
      · simp [stdBasisTwo]
      · intro b' _ hne; simp [stdBasisTwo, Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ b)).elim
  · rintro ⟨ℓ, hℓ⟩
    funext u
    rw [hcoord u]
    have hℓ_piv : ∀ b : Fin m, x (stdBasisTwo m b) = ℓ b := by
      intro b
      rw [hℓ (stdBasisTwo m b) (pivotVecsTwo_subset_nonzero m (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩))]
      rw [Finset.sum_eq_single b]
      · simp [stdBasisTwo]
      · intro b' _ hne; simp [stdBasisTwo, Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ b)).elim
    simp_rw [hℓ_piv]
    rw [hℓ u.1 (Finset.mem_sdiff.mp u.2).1]
    rcases zmod2_eq_zero_or_one (∑ b : Fin m, ℓ b * u.1 b) with h0 | h1
    · rw [h0, add_zero]; rfl
    · rw [h1]; exact ZMod.val_injective 2 rfl

/-- Four-state weight partition of the binary simplex code `S_m` for `m ≥ 3`. -/
lemma simplex_four_states {m : ℕ} (hm : 3 ≤ m) (ℓ : Fin m → ZMod 2) :
    let e0 := stdBasisTwo m ⟨0, by omega⟩
    let e1 := stdBasisTwo m ⟨1, by omega⟩
    let e01 := e0 + e1
    let rest := nonzeroVecsTwo m \ {e0, e1, e01}
    let x1 := (∑ b : Fin m, ℓ b * e0 b).val
    let a := (∑ b : Fin m, ℓ b * e1 b).val + (∑ b : Fin m, ℓ b * e01 b).val
    let w := (rest.filter (fun h => ∑ b : Fin m, ℓ b * h b = 1)).card
    let q := 2 ^ (m - 2)
    (x1 = 0 ∧ a = 0 ∧ w = 0) ∨
    (x1 = 1 ∧ a = 1 ∧ w = 2 * q - 2) ∨
    (x1 = 0 ∧ a = 2 ∧ w = 2 * q - 2) ∨
    (x1 = 0 ∧ a = 0 ∧ w = 2 * q) := by
  intro e0 e1 e01 rest x1 a w q
  have hdot_e0 : ∑ b : Fin m, ℓ b * e0 b = ℓ ⟨0, by omega⟩ := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
    · simp [e0, stdBasisTwo]
    · intro b _ hne; simp [e0, stdBasisTwo, Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdot_e1 : ∑ b : Fin m, ℓ b * e1 b = ℓ ⟨1, by omega⟩ := by
    rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin m)]
    · simp [e1, stdBasisTwo]
    · intro b _ hne; simp [e1, stdBasisTwo, Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdot_e01 : ∑ b : Fin m, ℓ b * e01 b = ℓ ⟨0, by omega⟩ + ℓ ⟨1, by omega⟩ := by
    simp only [e01, Pi.add_apply, mul_add, Finset.sum_add_distrib, hdot_e0, hdot_e1]
  have he0_ne_e1 : e0 ≠ e1 := fun h => by
    have := congrFun h ⟨0, by omega⟩
    simp [e0, e1, stdBasisTwo] at this
  have he0_ne_e01 : e0 ≠ e01 := fun h => by
    have := congrFun h ⟨1, by omega⟩
    simp [e0, e1, e01, stdBasisTwo] at this
  have he1_ne_e01 : e1 ≠ e01 := fun h => by
    have := congrFun h ⟨0, by omega⟩
    simp [e0, e1, e01, stdBasisTwo] at this
  have hsub3 : ({e0, e1, e01} : Finset (Fin m → ZMod 2)) ⊆ nonzeroVecsTwo m := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hv with rfl | rfl | rfl
    · exact stdBasisTwo_ne_zero _
    · exact stdBasisTwo_ne_zero _
    · intro h
      have := congrFun h ⟨0, by omega⟩
      simp [e0, e1, e01, stdBasisTwo] at this
  -- Total weight of `ℓ` on all of `F_2^m` equals `x1 + a + w`.
  have htot_eq :
      (Finset.univ.filter (fun h : Fin m → ZMod 2 => ∑ b : Fin m, ℓ b * h b = 1)).card =
        x1 + a + w := by
    have hfilt_nz :
        Finset.univ.filter (fun h : Fin m → ZMod 2 => ∑ b : Fin m, ℓ b * h b = 1) =
        (nonzeroVecsTwo m).filter (fun h => ∑ b : Fin m, ℓ b * h b = 1) := by
      ext h
      simp only [nonzeroVecsTwo, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h1
        refine ⟨?_, h1⟩
        intro h0; subst h0; simp at h1
      · exact And.right
    rw [hfilt_nz]
    have hpart : nonzeroVecsTwo m = {e0, e1, e01} ∪ rest :=
      (Finset.union_sdiff_of_subset hsub3).symm
    have hdisj : Disjoint ({e0, e1, e01} : Finset (Fin m → ZMod 2)) rest :=
      Finset.disjoint_sdiff
    rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1
    have h3 : (({e0, e1, e01} : Finset (Fin m → ZMod 2)).filter
        (fun h => ∑ b : Fin m, ℓ b * h b = 1)).card = x1 + a := by
      have hcard_one : ∀ u : Fin m → ZMod 2,
          (({u} : Finset (Fin m → ZMod 2)).filter (fun h => ∑ b : Fin m, ℓ b * h b = 1)).card =
            (∑ b : Fin m, ℓ b * u b).val := by
        intro u
        rcases zmod2_eq_zero_or_one (∑ b : Fin m, ℓ b * u b) with h0 | h1
        · simp [h0]
        · simp only [Finset.filter_singleton, h1, ↓reduceIte, Finset.card_singleton]; rfl
      have hd1 : Disjoint ({e0} : Finset _) ({e1} ∪ {e01}) := by
        simp [he0_ne_e1, he0_ne_e01]
      have hd2 : Disjoint ({e1} : Finset _) {e01} := by
        simp [he1_ne_e01]
      have hu : ({e0, e1, e01} : Finset _) = {e0} ∪ ({e1} ∪ {e01}) := by
        ext x; simp; tauto
      rw [hu, Finset.filter_union, Finset.card_union_of_disjoint
            (hd1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          Finset.filter_union, Finset.card_union_of_disjoint
            (hd2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          hcard_one e0, hcard_one e1, hcard_one e01]
    exact h3
  have h2q : 2 ^ (m - 1) = 2 * q := by
    have : m - 1 = (m - 2) + 1 := by omega
    rw [this, pow_succ']
  by_cases hℓ0 : ℓ = 0
  · left
    subst hℓ0
    have h0 : (Finset.univ.filter (fun h : Fin m → ZMod 2 => ∑ b : Fin m, (0 : Fin m → ZMod 2) b * h b = 1)).card = 0 := by
      simp
    rw [h0] at htot_eq
    omega
  · have hwt : x1 + a + w = 2 * q := by
      rw [← htot_eq, card_affine_hyperplane_elemTwo ℓ hℓ0, h2q]
    have hval1 : (1 : ZMod 2).val = 1 := rfl
    have hval0 : (0 : ZMod 2).val = 0 := rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := ZMod.val_injective 2 rfl
    rcases zmod2_eq_zero_or_one (ℓ ⟨0, by omega⟩) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (ℓ ⟨1, by omega⟩) with h1 | h1
    · -- `ℓ 0 = 0, ℓ 1 = 0, ℓ ≠ 0`: `(0, 0, 2q)`.
      right; right; right
      have hx1 : x1 = 0 := by simp [x1, hdot_e0, h0]
      have ha : a = 0 := by simp [a, hdot_e1, hdot_e01, h0, h1]
      omega
    · -- `ℓ 0 = 0, ℓ 1 = 1`: `(0, 2, 2q - 2)`.
      right; right; left
      have hx1 : x1 = 0 := by simp [x1, hdot_e0, h0]
      have ha : a = 2 := by simp [a, hdot_e1, hdot_e01, h0, h1, hval1]
      omega
    · -- `ℓ 0 = 1, ℓ 1 = 0`: `(1, 1, 2q - 2)`.
      right; left
      have hx1 : x1 = 1 := by simp [x1, hdot_e0, h0, hval1]
      have ha : a = 1 := by simp [a, hdot_e1, hdot_e01, h0, h1, hval0, hval1]
      omega
    · -- `ℓ 0 = 1, ℓ 1 = 1`: `(1, 1, 2q - 2)`.
      right; left
      have hx1 : x1 = 1 := by simp [x1, hdot_e0, h0, hval1]
      have ha : a = 1 := by simp [a, hdot_e1, hdot_e01, h0, h1, h11, hval0, hval1]
      omega

end HammingSimplexCode

section TheoremHamming

/-- **Theorem 3(1) (`thm:hamming`) (Universal Hamming-simplex lower bound)**:
For every `m ≥ 3`, `r ≥ 2^m - 1 - m`, `t ≥ 1`, and every field `K` with `char(K) ≠ 2`,
`2 * t + r + m - 1 ≤ kappa_t(C_2^r; K)`. -/
theorem hamming_simplex_lower_bound {m r t : ℕ} (hm : 3 ≤ m) (hr : 2 ^ m - 1 - m ≤ r)
    (ht : 1 ≤ t) (K : Type*) [Field K] (hchar : ringChar K ≠ 2) :
    2 * t + r + m - 1 ≤ kappa (Fin r → ZMod 2) K t := by
  classical
  have h2K : (2 : K) ≠ 0 := by
    change ((2 : ℕ) : K) ≠ 0
    rw [natCast_ne_zero_iff_ringChar (by omega)]
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
    · right
      intro hdvd
      have h2 := (Nat.dvd_prime Nat.prime_two).mp hdvd
      rcases h2 with h1 | h2
      · exact hp.ne_one h1
      · exact hchar h2
    · exact Or.inl h0
  let nm := 2 ^ m - 1
  let km := 2 ^ m - 1 - m
  have h2m_ge : 8 ≤ 2 ^ m := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hm_lt : m < 2 ^ m - 1 := by
    have : ∀ k, k + 1 < 2 ^ k ∨ k < 3 := by
      intro k
      induction k with
      | zero => right; omega
      | succ k ih =>
        rcases ih with h | h
        · left; rw [pow_succ']; omega
        · by_cases hk : k = 2
          · subst hk; left; norm_num
          · right; omega
    rcases this m with h | h <;> omega
  let e0 := stdBasisTwo m ⟨0, by omega⟩
  let e1 := stdBasisTwo m ⟨1, by omega⟩
  let e01 := e0 + e1
  let rest := nonzeroVecsTwo m \ {e0, e1, e01}
  have he0_ne_e1 : e0 ≠ e1 := fun h => by
    have := congrFun h ⟨0, by omega⟩; simp [e0, e1, stdBasisTwo] at this
  have he0_ne_e01 : e0 ≠ e01 := fun h => by
    have := congrFun h ⟨1, by omega⟩; simp [e0, e1, e01, stdBasisTwo] at this
  have he1_ne_e01 : e1 ≠ e01 := fun h => by
    have := congrFun h ⟨0, by omega⟩; simp [e0, e1, e01, stdBasisTwo] at this
  have hsub3 : ({e0, e1, e01} : Finset (Fin m → ZMod 2)) ⊆ nonzeroVecsTwo m := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hv with rfl | rfl | rfl
    · exact stdBasisTwo_ne_zero _
    · exact stdBasisTwo_ne_zero _
    · intro h; have := congrFun h ⟨0, by omega⟩; simp [e0, e1, e01, stdBasisTwo] at this
  have hcard3 : ({e0, e1, e01} : Finset (Fin m → ZMod 2)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [he0_ne_e1, he0_ne_e01]),
        Finset.card_insert_of_notMem (by simp [he1_ne_e01]), Finset.card_singleton]
  have hcard_rest : rest.card = nm - 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub3, card_nonzeroVecsTwo, hcard3]
  -- Embed `nonPivotVecsTwo m → ZMod 2` into the first `km` coordinates of `Fin r → ZMod 2`.
  let eNP : Fin km ≃ nonPivotVecsTwo m :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_nonPivotVecsTwo])).symm
  let embed : (nonPivotVecsTwo m → ZMod 2) → (Fin r → ZMod 2) := fun v j =>
    if h : j.val < km then v (eNP ⟨j.val, h⟩) else 0
  have hembed_zero : embed 0 = 0 := by funext j; simp [embed]
  have hembed_add : ∀ v₁ v₂, embed (v₁ + v₂) = embed v₁ + embed v₂ := by
    intro v₁ v₂; funext j; by_cases h : j.val < km <;> simp [embed, h]
  have hembed_sum : ∀ (s : Finset (Fin m → ZMod 2))
      (f : (Fin m → ZMod 2) → nonPivotVecsTwo m → ZMod 2),
      embed (∑ x ∈ s, f x) = ∑ x ∈ s, embed (f x) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [hembed_zero]
    | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hembed_add, ih]
  -- Build the index type `Idx = (Fin (2*t - 1) ⊕ Fin 2) ⊕ (rest ⊕ Fin (r - km))`.
  let Idx := (Fin (2 * t - 1) ⊕ Fin 2) ⊕ (rest ⊕ Fin (r - km))
  let N := 2 * t + r + m - 2
  have hcard_Idx : Fintype.card Idx = N := by
    simp only [Idx, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hcard_rest]
    omega
  let eIdx : Fin N ≃ Idx := (Fintype.equivFinOfCardEq hcard_Idx).symm
  let U_idx : Idx → (Fin r → ZMod 2) :=
    Sum.elim
      (Sum.elim
        (fun _ => embed (hammingCol m e0))
        (fun i => if i.val = 0 then embed (hammingCol m e1) else embed (hammingCol m e01)))
      (Sum.elim
        (fun h => embed (hammingCol m h.1))
        (fun u => stdBasisTwo r ⟨km + u.val, by omega⟩))
  let U : Fin N → (Fin r → ZMod 2) := U_idx ∘ eIdx
  -- Identify the coordinate sets `S_y`, `i2`, `i3`, `S_w` inside `Fin N`.
  let S_y : Finset (Fin N) :=
    Finset.univ.image (fun j : Fin (2 * t - 1) => eIdx.symm (Sum.inl (Sum.inl j)))
  let i2 : Fin N := eIdx.symm (Sum.inl (Sum.inr ⟨0, by omega⟩))
  let i3 : Fin N := eIdx.symm (Sum.inl (Sum.inr ⟨1, by omega⟩))
  let S_w : Finset (Fin N) :=
    Finset.univ.image (fun h : rest => eIdx.symm (Sum.inr (Sum.inl h)))
  have hi2_ne_i3 : i2 ≠ i3 := by
    intro h
    have h01 : (⟨0, by omega⟩ : Fin 2) = ⟨1, by omega⟩ :=
      Sum.inr.inj (Sum.inl.inj (eIdx.symm.injective h))
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h01
    exact Nat.zero_ne_one hv
  -- Invert `M_{m, t}` over `K` using Lemma 4.1 (`abs_det_simplexMatrix`).
  let M_K : Matrix (Fin (4 * t)) (Fin (4 * t)) K := (simplexMatrix m t).map (Int.castRingHom K)
  have hdet_ne : M_K.det ≠ 0 := by
    have hdet : M_K.det = (Int.castRingHom K) (simplexMatrix m t).det :=
      (RingHom.map_det (Int.castRingHom K) (simplexMatrix m t)).symm
    rw [hdet]
    have habs := abs_det_simplexMatrix hm ht
    rcases abs_eq (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) _ ) |>.mp habs with hpos | hneg
    · rw [hpos]; simp [pow_ne_zero _ h2K]
    · rw [hneg]; simp [pow_ne_zero _ h2K]
  have hisUnit : IsUnit M_K.det := isUnit_iff_ne_zero.mpr hdet_ne
  let eZero : Fin (4 * t) → K := fun r => if r.val = 0 then 1 else 0
  let θ : Fin (4 * t) → K := M_K⁻¹.mulVec eZero
  have hMθ : M_K.mulVec θ = eZero := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M_K hisUnit, Matrix.one_mulVec]
  -- Define the `4t` multilinear basis polynomials of degree `≤ t`.
  let colPoly (c : Fin (4 * t)) : MvPolynomial (Fin N) K :=
    if c.val < t + 1 then
      elemSymmPoly K S_y c.val
    else if c.val < 2 * t + 1 then
      (MvPolynomial.X i2 + MvPolynomial.X i3) * elemSymmPoly K S_y (c.val - (t + 1))
    else if c.val < 3 * t + 1 then
      (∑ i ∈ S_w, MvPolynomial.X i) * elemSymmPoly K S_y (c.val - (2 * t + 1))
    else
      (MvPolynomial.X i2 * MvPolynomial.X i3) * elemSymmPoly K S_y (c.val - (3 * t + 1))
  have hcol_deg : ∀ c : Fin (4 * t), (colPoly c).totalDegree ≤ t := by
    intro c
    unfold colPoly
    split_ifs with h1 h2 h3
    · exact (totalDegree_elemSymmPoly_le K S_y c.val).trans (by omega)
    · calc ((MvPolynomial.X i2 + MvPolynomial.X i3) * elemSymmPoly K S_y (c.val - (t + 1))).totalDegree
          ≤ (MvPolynomial.X i2 + MvPolynomial.X i3 : MvPolynomial (Fin N) K).totalDegree +
              (elemSymmPoly K S_y (c.val - (t + 1))).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 + (c.val - (t + 1)) := by
            have hsum1 : (MvPolynomial.X i2 + MvPolynomial.X i3 : MvPolynomial (Fin N) K).totalDegree ≤ 1 :=
              (MvPolynomial.totalDegree_add _ _).trans
                (max_le (totalDegree_X_le_one K i2) (totalDegree_X_le_one K i3))
            exact Nat.add_le_add hsum1 (totalDegree_elemSymmPoly_le K S_y _)
        _ ≤ t := by omega
    · calc ((∑ i ∈ S_w, MvPolynomial.X i) * elemSymmPoly K S_y (c.val - (2 * t + 1))).totalDegree
          ≤ (∑ i ∈ S_w, (MvPolynomial.X i : MvPolynomial (Fin N) K)).totalDegree +
              (elemSymmPoly K S_y (c.val - (2 * t + 1))).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 + (c.val - (2 * t + 1)) := by
            have hsum1 : (∑ i ∈ S_w, (MvPolynomial.X i : MvPolynomial (Fin N) K)).totalDegree ≤ 1 :=
              MvPolynomial.totalDegree_finsetSum_le fun i _ => totalDegree_X_le_one K i
            exact Nat.add_le_add hsum1 (totalDegree_elemSymmPoly_le K S_y _)
        _ ≤ t := by omega
    · calc ((MvPolynomial.X i2 * MvPolynomial.X i3) * elemSymmPoly K S_y (c.val - (3 * t + 1))).totalDegree
          ≤ (MvPolynomial.X i2 * MvPolynomial.X i3 : MvPolynomial (Fin N) K).totalDegree +
              (elemSymmPoly K S_y (c.val - (3 * t + 1))).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 2 + (c.val - (3 * t + 1)) := by
            have hprod2 : (MvPolynomial.X i2 * MvPolynomial.X i3 : MvPolynomial (Fin N) K).totalDegree ≤ 2 :=
              (MvPolynomial.totalDegree_mul _ _).trans
                (Nat.add_le_add (totalDegree_X_le_one K i2) (totalDegree_X_le_one K i3))
            exact Nat.add_le_add hprod2 (totalDegree_elemSymmPoly_le K S_y _)
        _ ≤ t := by omega
  have hcol_eval : ∀ (E : Finset (Fin N)) (c : Fin (4 * t)),
      MvPolynomial.eval (indVec K E) (colPoly c) =
        (simplexColEval t c (E ∩ {i2, i3}).card (E ∩ S_w).card (E ∩ S_y).card : K) := by
    intro E c
    have ha_val : (MvPolynomial.eval (indVec K E) (MvPolynomial.X i2 + MvPolynomial.X i3)) =
        ((E ∩ {i2, i3}).card : K) := by
      simp only [map_add, MvPolynomial.eval_X, indVec]
      by_cases h2 : i2 ∈ E <;> by_cases h3 : i3 ∈ E
      · have heq : E ∩ {i2, i3} = {i2, i3} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact And.right
          · rintro (rfl | rfl) <;> simp [h2, h3]
        rw [heq, Finset.card_insert_of_notMem (by simp [hi2_ne_i3]), Finset.card_singleton]
        simp [h2, h3]; norm_num
      · have heq : E ∩ {i2, i3} = {i2} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩
            · rfl
            · exact (h3 hx).elim
          · rintro rfl; exact ⟨h2, Or.inl rfl⟩
        rw [heq, Finset.card_singleton]; simp [h2, h3]
      · have heq : E ∩ {i2, i3} = {i3} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩
            · exact (h2 hx).elim
            · rfl
          · rintro rfl; exact ⟨h3, Or.inr rfl⟩
        rw [heq, Finset.card_singleton]; simp [h2, h3]
      · have heq : E ∩ {i2, i3} = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro hx (rfl | rfl); exact h2 hx; exact h3 hx
        rw [heq, Finset.card_empty]; simp [h2, h3]
    have ha2_val : MvPolynomial.eval (indVec K E) (MvPolynomial.X i2 * MvPolynomial.X i3) =
        (((E ∩ {i2, i3}).card.choose 2 : ℕ) : K) := by
      simp only [map_mul, MvPolynomial.eval_X, indVec]
      by_cases h2 : i2 ∈ E <;> by_cases h3 : i3 ∈ E
      · have heq : E ∩ {i2, i3} = {i2, i3} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact And.right
          · rintro (rfl | rfl) <;> simp [h2, h3]
        rw [heq, Finset.card_insert_of_notMem (by simp [hi2_ne_i3]), Finset.card_singleton]
        simp [h2, h3]
      · have heq : E ∩ {i2, i3} = {i2} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩
            · rfl
            · exact (h3 hx).elim
          · rintro rfl; exact ⟨h2, Or.inl rfl⟩
        rw [heq, Finset.card_singleton]; simp [h2, h3]
      · have heq : E ∩ {i2, i3} = {i3} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩
            · exact (h2 hx).elim
            · rfl
          · rintro rfl; exact ⟨h3, Or.inr rfl⟩
        rw [heq, Finset.card_singleton]; simp [h2, h3]
      · have heq : E ∩ {i2, i3} = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro hx (rfl | rfl); exact h2 hx; exact h3 hx
        rw [heq, Finset.card_empty]; simp [h2, h3]
    have hw_val : MvPolynomial.eval (indVec K E) (∑ i ∈ S_w, MvPolynomial.X i) =
        ((E ∩ S_w).card : K) := by
      simp only [map_sum, MvPolynomial.eval_X, indVec, Finset.sum_boole]
      congr 1; congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_inter]
      tauto
    unfold colPoly simplexColEval
    split_ifs with h1 h2 h3
    · rw [eval_elemSymmPoly_indVec]; norm_cast
    · rw [map_mul, ha_val, eval_elemSymmPoly_indVec]; push_cast; rfl
    · rw [map_mul, hw_val, eval_elemSymmPoly_indVec]; push_cast; rfl
    · rw [map_mul, ha2_val, eval_elemSymmPoly_indVec]; push_cast; rfl
  -- Define separator `P = ∑ c, θ c * colPoly c`.
  let P : MvPolynomial (Fin N) K := ∑ c : Fin (4 * t), MvPolynomial.C (θ c) * colPoly c
  have hP_deg : P.totalDegree ≤ t := by
    refine MvPolynomial.totalDegree_finsetSum_le fun c _ => ?_
    calc (MvPolynomial.C (θ c) * colPoly c).totalDegree
        ≤ (MvPolynomial.C (θ c)).totalDegree + (colPoly c).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + t := by rw [MvPolynomial.totalDegree_C]; exact Nat.add_le_add_left (hcol_deg c) 0
      _ = t := zero_add t
  have hP_eval : ∀ E : Finset (Fin N),
      MvPolynomial.eval (indVec K E) P =
        ∑ c : Fin (4 * t), θ c *
          (simplexColEval t c (E ∩ {i2, i3}).card (E ∩ S_w).card (E ∩ S_y).card : K) := by
    intro E
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, hcol_eval]
  have hP_eval_row : ∀ (E : Finset (Fin N)) (r0 : Fin (4 * t)),
      ((E ∩ {i2, i3}).card, (E ∩ S_w).card, (E ∩ S_y).card) = simplexRowTriple m t r0 →
      MvPolynomial.eval (indVec K E) P = eZero r0 := by
    intro E r0 htriple
    rw [hP_eval]
    have hrow := congrFun hMθ r0
    simp only [Matrix.mulVec, dotProduct, M_K, simplexMatrix, Matrix.map_apply, Matrix.of_apply,
      Int.coe_castRingHom] at hrow
    rw [← hrow]
    refine Finset.sum_congr rfl fun c _ => ?_
    have ha : (simplexRowTriple m t r0).1 = (E ∩ {i2, i3}).card := congrArg Prod.fst htriple.symm
    have hw : (simplexRowTriple m t r0).2.1 = (E ∩ S_w).card :=
      congrArg (fun p => p.2.1) htriple.symm
    have hy : (simplexRowTriple m t r0).2.2 = (E ∩ S_y).card :=
      congrArg (fun p => p.2.2) htriple.symm
    rw [ha, hw, hy, mul_comm]
  have hP_zero : MvPolynomial.eval (0 : Fin N → K) P = 1 := by
    have h0 : (0 : Fin N → K) = indVec K (∅ : Finset (Fin N)) := by funext i; simp [indVec]
    rw [h0]
    have ht0 : (((∅ : Finset (Fin N)) ∩ {i2, i3}).card,
        ((∅ : Finset (Fin N)) ∩ S_w).card,
        ((∅ : Finset (Fin N)) ∩ S_y).card) = simplexRowTriple m t ⟨0, by omega⟩ := by
      have ht_pos : 0 < t := by omega
      simp [simplexRowTriple, ht_pos]
    rw [hP_eval_row ∅ ⟨0, by omega⟩ ht0]
    simp [eZero]
  have hP_zeroSets : ∀ E ∈ zeroSets U, MvPolynomial.eval (indVec K E) P = 0 := by
    intro E hE
    rw [mem_zeroSets] at hE
    -- Step A: `E` uses none of the complementary basis vectors `f_u`.
    have hno_extra : ∀ u : Fin (r - km), eIdx.symm (Sum.inr (Sum.inr u)) ∉ E := by
      intro u hmem
      have hcoord := congrFun hE.2 ⟨km + u.val, by omega⟩
      rw [Finset.sum_apply] at hcoord
      have hsum_u : ∑ j ∈ E, U j ⟨km + u.val, by omega⟩ = 1 := by
        rw [Finset.sum_eq_single (eIdx.symm (Sum.inr (Sum.inr u)))]
        · simp [U, U_idx, stdBasisTwo]
        · intro j _ hne
          simp only [U, Function.comp_apply]
          cases hcase : eIdx j with
          | inl ab =>
            cases ab with
            | inl _ => simp [U_idx, embed]
            | inr i =>
              simp only [U_idx, Sum.elim_inl, Sum.elim_inr]
              split_ifs <;> simp [embed]
          | inr cd =>
            cases cd with
            | inl _ => simp [U_idx, embed]
            | inr u' =>
              have hu' : u' ≠ u := by
                intro heq; subst heq
                exact hne (eIdx.injective (by simp [hcase]))
              have hne_fin : (⟨km + u.val, by omega⟩ : Fin r) ≠ ⟨km + u'.val, by omega⟩ := by
                intro heq
                exact hu' (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
              simp [U_idx, stdBasisTwo, Pi.single_eq_of_ne hne_fin]
        · intro h; exact (h hmem).elim
      rw [hsum_u] at hcoord
      exact one_ne_zero hcoord
    -- Step B: Define binary multiplicity vector `x : (Fin m → ZMod 2) → ZMod 2` on `nonzeroVecsTwo m`.
    let yVal := (E ∩ S_y).card
    let aVal := (E ∩ {i2, i3}).card
    let wVal := (E ∩ S_w).card
    let x : (Fin m → ZMod 2) → ZMod 2 := fun h =>
      if h = e0 then (yVal : ZMod 2)
      else if h = e1 then (if i2 ∈ E then 1 else 0)
      else if h = e01 then (if i3 ∈ E then 1 else 0)
      else if hmem : h ∈ rest then (if eIdx.symm (Sum.inr (Sum.inl ⟨h, hmem⟩)) ∈ E then 1 else 0)
      else 0
    -- Verify `∑_{h ∈ nonzeroVecsTwo m} x h • hammingCol m h = 0`.
    have hham_sum : ∑ h ∈ nonzeroVecsTwo m, x h • hammingCol m h = 0 := by
      -- Show `embed (∑ h ∈ nonzeroVecsTwo m, x h • hammingCol m h) = ∑ j ∈ E, U j = 0`.
      have htot_embed : embed (∑ h ∈ nonzeroVecsTwo m, x h • hammingCol m h) = ∑ j ∈ E, U j := by
        -- Partition `E` into `E ∩ S_y`, `E ∩ {i2}`, `E ∩ {i3}`, `E ∩ S_w`.
        have hdisj_ya : Disjoint S_y {i2, i3} := by
          rw [Finset.disjoint_left]
          intro j hjS hj23
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hjS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj23
          rcases hj23 with h | h <;> exact Sum.inl_ne_inr (Sum.inl.inj (eIdx.symm.injective h))
        have hdisj_yw : Disjoint S_y S_w := by
          rw [Finset.disjoint_left]
          intro j hjS hjW
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hjS
          obtain ⟨h, _, heq⟩ := Finset.mem_image.mp hjW
          exact Sum.inl_ne_inr (eIdx.symm.injective heq.symm)
        have hdisj_aw : Disjoint ({i2, i3} : Finset (Fin N)) S_w := by
          rw [Finset.disjoint_left]
          intro j hj23 hjW
          obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hjW
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj23
          rcases hj23 with h | h <;> exact Sum.inl_ne_inr (eIdx.symm.injective h.symm)
        have hEsub : E ⊆ S_y ∪ {i2, i3} ∪ S_w := by
          intro j hj
          cases hcase : eIdx j with
          | inl ab =>
            cases ab with
            | inl k =>
              refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
              exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, eIdx.injective (by simp [hcase])⟩
            | inr i =>
              refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
                have h01 : i.val = 0 ∨ i.val = 1 := by omega
                rcases h01 with h0 | h1
                · left; exact Fin.ext h0
                · right; exact Fin.ext h1
              rcases hi with rfl | rfl
              · have hj_eq : j = i2 := eIdx.injective (by rw [hcase]; simp [i2])
                rw [hj_eq]; exact Finset.mem_insert_self _ _
              · have hj_eq : j = i3 := eIdx.injective (by rw [hcase]; simp [i3])
                rw [hj_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          | inr cd =>
            cases cd with
            | inl h =>
              refine Finset.mem_union_right _ ?_
              exact Finset.mem_image.mpr ⟨h, Finset.mem_univ _, eIdx.injective (by simp [hcase])⟩
            | inr u =>
              exfalso
              have hj_eq : j = eIdx.symm (Sum.inr (Sum.inr u)) :=
                eIdx.injective (by rw [hcase]; simp)
              rw [hj_eq] at hj
              exact hno_extra u hj
        have hE_part : E = (E ∩ S_y) ∪ (E ∩ {i2, i3}) ∪ (E ∩ S_w) := by
          rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
              Finset.inter_eq_left.mpr hEsub]
        have hsumE : ∑ j ∈ E, U j =
            (∑ j ∈ E ∩ S_y, U j) + (∑ j ∈ E ∩ {i2, i3}, U j) + (∑ j ∈ E ∩ S_w, U j) := by
          conv_lhs => rw [hE_part]
          rw [Finset.sum_union ((Finset.disjoint_union_left.mpr ⟨hdisj_yw, hdisj_aw⟩).mono
                (Finset.union_subset_union Finset.inter_subset_right Finset.inter_subset_right)
                Finset.inter_subset_right),
              Finset.sum_union (hdisj_ya.mono Finset.inter_subset_right Finset.inter_subset_right)]
        -- Evaluate each of the 3 pieces of `∑ j ∈ E, U j`.
        have hpiece_y : ∑ j ∈ E ∩ S_y, U j = embed (x e0 • hammingCol m e0) := by
          have hall : ∀ j ∈ E ∩ S_y, U j = embed (hammingCol m e0) := by
            intro j hj
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hj).2
            simp [U, U_idx]
          rw [Finset.sum_congr rfl hall, Finset.sum_const]
          funext c
          simp only [Pi.smul_apply, embed, x, ↓reduceIte, yVal]
          by_cases hc : c.val < km
          · simp only [hc, ↓reduceDIte, nsmul_eq_mul, smul_eq_mul]
          · simp [hc]
        have hpiece_a : ∑ j ∈ E ∩ {i2, i3}, U j =
            embed (x e1 • hammingCol m e1) + embed (x e01 • hammingCol m e01) := by
          have h23 : E ∩ {i2, i3} = (E ∩ {i2}) ∪ (E ∩ {i3}) := by
            ext j; simp [Finset.mem_inter, and_or_left]
          have hd23 : Disjoint (E ∩ {i2}) (E ∩ {i3}) :=
            (Finset.disjoint_singleton.mpr hi2_ne_i3).mono Finset.inter_subset_right
              Finset.inter_subset_right
          rw [h23, Finset.sum_union hd23]
          congr 1
          · by_cases h2 : i2 ∈ E
            · have heq : E ∩ {i2} = {i2} := by ext j; simp [h2]
              rw [heq, Finset.sum_singleton]
              simp only [x, he0_ne_e1.symm, h2, ↓reduceIte, one_smul]
              simp [U, U_idx, i2]
            · have heq : E ∩ {i2} = ∅ := by ext j; simp [h2]
              rw [heq, Finset.sum_empty]
              simp only [x, he0_ne_e1.symm, h2, ↓reduceIte, zero_smul, hembed_zero]
          · by_cases h3 : i3 ∈ E
            · have heq : E ∩ {i3} = {i3} := by ext j; simp [h3]
              rw [heq, Finset.sum_singleton]
              simp only [x, he0_ne_e01.symm, he1_ne_e01.symm, h3, ↓reduceIte, one_smul]
              simp [U, U_idx, i3]
            · have heq : E ∩ {i3} = ∅ := by ext j; simp [h3]
              rw [heq, Finset.sum_empty]
              simp only [x, he0_ne_e01.symm, he1_ne_e01.symm, h3, ↓reduceIte, zero_smul, hembed_zero]
        have hpiece_w : ∑ j ∈ E ∩ S_w, U j =
            ∑ h ∈ rest, embed (x h • hammingCol m h) := by
          -- Reindex `∑ h ∈ rest` via `S_w = univ.image (h ↦ eIdx.symm (inr (inl h)))`.
          have hsum_rest : ∑ h ∈ rest, embed (x h • hammingCol m h) =
              ∑ h : rest, if eIdx.symm (Sum.inr (Sum.inl h)) ∈ E then
                embed (hammingCol m h.1) else 0 := by
            rw [← Finset.sum_coe_sort rest]
            refine Finset.sum_congr rfl fun h _ => ?_
            have hne0 : h.1 ≠ e0 := fun heq => (Finset.mem_sdiff.mp h.2).2 (by simp [heq])
            have hne1 : h.1 ≠ e1 := fun heq => (Finset.mem_sdiff.mp h.2).2 (by simp [heq])
            have hne01 : h.1 ≠ e01 := fun heq => (Finset.mem_sdiff.mp h.2).2 (by simp [heq])
            simp only [x, hne0, hne1, hne01, h.2, ↓reduceIte, ↓reduceDIte]
            split_ifs
            · simp
            · simp [hembed_zero]
          rw [hsum_rest, Finset.sum_ite, Finset.sum_const_zero, add_zero]
          symm
          refine Finset.sum_bij (fun (h : rest) _ => eIdx.symm (Sum.inr (Sum.inl h)))
            (fun h hh => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hh).2,
              Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩⟩)
            (fun a _ b _ hab => Sum.inl.inj (Sum.inr.inj (eIdx.symm.injective hab)))
            (fun j hj => by
              obtain ⟨hjE, hjW⟩ := Finset.mem_inter.mp hj
              obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hjW
              exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjE⟩, rfl⟩)
            (fun h _ => by simp [U, U_idx])
        -- Combine the 4 pieces on `nonzeroVecsTwo m = {e0, e1, e01} ∪ rest`.
        have hpart : nonzeroVecsTwo m = {e0, e1, e01} ∪ rest :=
          (Finset.union_sdiff_of_subset hsub3).symm
        have hdisj3 : Disjoint ({e0, e1, e01} : Finset _) rest := Finset.disjoint_sdiff
        rw [hpart, Finset.sum_union hdisj3, hembed_add, hembed_sum, hembed_sum,
            Finset.sum_insert (by simp [he0_ne_e1, he0_ne_e01]),
            Finset.sum_insert (by simp [he1_ne_e01]), Finset.sum_singleton,
            hsumE, hpiece_y, hpiece_a, hpiece_w]
      rw [hE.2] at htot_embed
      funext u
      have hcoord := congrFun htot_embed ⟨(eNP.symm u).val, by have := (eNP.symm u).isLt; omega⟩
      simp only [embed, (eNP.symm u).isLt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply,
        Pi.zero_apply] at hcoord
      exact hcoord
    -- Step C: Apply Hamming-simplex duality + 4-state classification!
    obtain ⟨ℓ, hℓ⟩ := (sum_hammingCol_eq_zero_iff m x).mp hham_sum
    have h4 := simplex_four_states hm ℓ
    -- Relate `yVal`, `aVal`, `wVal` to `(x1, a, w)` of `simplex_four_states`.
    have hy_mod : yVal % 2 = (∑ b : Fin m, ℓ b * e0 b).val := by
      have hx0 := hℓ e0 (hsub3 (Finset.mem_insert_self _ _))
      simp only [x, ↓reduceIte] at hx0
      have hv := congrArg ZMod.val hx0
      simpa [ZMod.val_natCast] using hv
    have hy_lt : yVal ≤ 2 * t - 1 := by
      calc yVal ≤ S_y.card := Finset.card_le_card Finset.inter_subset_right
        _ = 2 * t - 1 := by
            rw [Finset.card_image_of_injective _ (fun a b hab =>
              Sum.inl.inj (Sum.inl.inj (eIdx.symm.injective hab)))]
            simp
    have ha_eq : aVal = (∑ b : Fin m, ℓ b * e1 b).val + (∑ b : Fin m, ℓ b * e01 b).val := by
      have hx1 := hℓ e1 (hsub3 (by simp))
      have hx01 := hℓ e01 (hsub3 (by simp))
      simp only [x, he0_ne_e1.symm, he0_ne_e01.symm, he1_ne_e01.symm, ↓reduceIte] at hx1 hx01
      have h2_val : (if i2 ∈ E then (1 : ℕ) else 0) = (∑ b : Fin m, ℓ b * e1 b).val := by
        rw [← hx1]; split_ifs <;> rfl
      have h3_val : (if i3 ∈ E then (1 : ℕ) else 0) = (∑ b : Fin m, ℓ b * e01 b).val := by
        rw [← hx01]; split_ifs <;> rfl
      have ha_split : aVal = (if i2 ∈ E then 1 else 0) + (if i3 ∈ E then 1 else 0) := by
        have h23 : E ∩ {i2, i3} = (E ∩ {i2}) ∪ (E ∩ {i3}) := by
          ext j; simp [Finset.mem_inter, and_or_left]
        have hd23 : Disjoint (E ∩ {i2}) (E ∩ {i3}) :=
          (Finset.disjoint_singleton.mpr hi2_ne_i3).mono Finset.inter_subset_right
            Finset.inter_subset_right
        change (E ∩ {i2, i3}).card = _
        rw [h23, Finset.card_union_of_disjoint hd23]
        congr 1
        · by_cases h2 : i2 ∈ E <;> simp [h2]
        · by_cases h3 : i3 ∈ E <;> simp [h3]
      rw [ha_split, h2_val, h3_val]
    have hw_eq : wVal = (rest.filter (fun h => ∑ b : Fin m, ℓ b * h b = 1)).card := by
      change (E ∩ S_w).card = _
      refine Finset.card_bij
        (fun j hj => (eIdx j |> fun y => match y with | Sum.inr (Sum.inl h) => h.1 | _ => 0))
        (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ heq => ?_) (fun h hh => ?_)
      · obtain ⟨hjE, hjW⟩ := Finset.mem_inter.mp hj
        obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hjW
        simp only [Equiv.apply_symm_apply]
        refine Finset.mem_filter.mpr ⟨h.2, ?_⟩
        have hxh := hℓ h.1 (Finset.mem_sdiff.mp h.2).1
        have hne0 : h.1 ≠ e0 := fun heq => (Finset.mem_sdiff.mp h.2).2 (by simp [heq])
        have hne1 : h.1 ≠ e1 := fun heq => (Finset.mem_sdiff.mp h.2).2 (by simp [heq])
        have hne01 : h.1 ≠ e01 := fun heq => (Finset.mem_sdiff.mp h.2).2 (by simp [heq])
        simp only [x, hne0, hne1, hne01, h.2, hjE, ↓reduceIte, ↓reduceDIte] at hxh
        exact hxh.symm
      · obtain ⟨_, hjW₁⟩ := Finset.mem_inter.mp hj₁
        obtain ⟨_, hjW₂⟩ := Finset.mem_inter.mp hj₂
        obtain ⟨h₁, _, rfl⟩ := Finset.mem_image.mp hjW₁
        obtain ⟨h₂, _, rfl⟩ := Finset.mem_image.mp hjW₂
        simp only [Equiv.apply_symm_apply] at heq
        congr 1; congr 1; congr 1; exact Subtype.ext heq
      · obtain ⟨hrest, hdot1⟩ := Finset.mem_filter.mp hh
        have hxh := hℓ h (Finset.mem_sdiff.mp hrest).1
        have hne0 : h ≠ e0 := fun heq => (Finset.mem_sdiff.mp hrest).2 (by simp [heq])
        have hne1 : h ≠ e1 := fun heq => (Finset.mem_sdiff.mp hrest).2 (by simp [heq])
        have hne01 : h ≠ e01 := fun heq => (Finset.mem_sdiff.mp hrest).2 (by simp [heq])
        simp only [x, hne0, hne1, hne01, hrest, ↓reduceIte, ↓reduceDIte] at hxh
        have hmemE : eIdx.symm (Sum.inr (Sum.inl ⟨h, hrest⟩)) ∈ E := by
          by_contra hnot
          simp only [hnot, ↓reduceIte] at hxh
          rw [hdot1] at hxh
          exact zero_ne_one hxh
        exact ⟨eIdx.symm (Sum.inr (Sum.inl ⟨h, hrest⟩)),
          Finset.mem_inter.mpr ⟨hmemE, Finset.mem_image.mpr ⟨⟨h, hrest⟩, Finset.mem_univ _, rfl⟩⟩,
          by simp⟩
    -- Match `(aVal, wVal, yVal)` with a NONZERO row `r0 : Fin (4 * t)` of `M_{m, t}`!
    rcases h4 with ⟨hx0, ha0, hw0⟩ | ⟨hx1, ha1, hw1⟩ | ⟨hx0, ha2, hw2⟩ | ⟨hx0, ha0, hw3⟩
    · -- Case (i): `aVal = 0, wVal = 0, yVal = 2k` with `1 ≤ k ≤ t - 1` (since `E` is nonempty!).
      have hy_even : yVal % 2 = 0 := hy_mod.trans hx0
      let k := yVal / 2
      have hk_lt : k < t := by omega
      have hy_eq : yVal = 2 * k := by omega
      have ha_0 : aVal = 0 := ha_eq.trans ha0
      have hw_0 : wVal = 0 := hw_eq.trans hw0
      have hk_ne0 : k ≠ 0 := by
        intro hk0
        have hy0 : yVal = 0 := by omega
        -- Then `E ∩ S_y = ∅`, `E ∩ {i2, i3} = ∅`, `E ∩ S_w = ∅`, and `E` uses no `f_u`, so `E = ∅`!
        obtain ⟨j₀, hj₀⟩ := hE.1
        cases hcase : eIdx j₀ with
        | inl ab =>
          cases ab with
          | inl idx_y =>
            have : j₀ ∈ E ∩ S_y := Finset.mem_inter.mpr ⟨hj₀,
              Finset.mem_image.mpr ⟨idx_y, Finset.mem_univ _, eIdx.injective (by simp [hcase])⟩⟩
            have := Finset.card_pos.mpr ⟨j₀, this⟩
            omega
          | inr idx_a =>
            have hi : idx_a = ⟨0, by omega⟩ ∨ idx_a = ⟨1, by omega⟩ := by
              have h01 : idx_a.val = 0 ∨ idx_a.val = 1 := by omega
              rcases h01 with h0 | h1
              · left; exact Fin.ext h0
              · right; exact Fin.ext h1
            have hmem : j₀ ∈ E ∩ {i2, i3} := by
              refine Finset.mem_inter.mpr ⟨hj₀, ?_⟩
              rcases hi with rfl | rfl
              · have hj_eq : j₀ = i2 := eIdx.injective (by rw [hcase]; simp [i2])
                rw [hj_eq]; exact Finset.mem_insert_self _ _
              · have hj_eq : j₀ = i3 := eIdx.injective (by rw [hcase]; simp [i3])
                rw [hj_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have := Finset.card_pos.mpr ⟨j₀, hmem⟩
            omega
        | inr cd =>
          cases cd with
          | inl idx_w =>
            have : j₀ ∈ E ∩ S_w := Finset.mem_inter.mpr ⟨hj₀,
              Finset.mem_image.mpr ⟨idx_w, Finset.mem_univ _, eIdx.injective (by simp [hcase])⟩⟩
            have := Finset.card_pos.mpr ⟨j₀, this⟩
            omega
          | inr u =>
            have hj_eq : j₀ = eIdx.symm (Sum.inr (Sum.inr u)) :=
              eIdx.injective (by rw [hcase]; simp)
            rw [hj_eq] at hj₀
            exact hno_extra u hj₀
      let r0 : Fin (4 * t) := ⟨k, by omega⟩
      have htr : (aVal, wVal, yVal) = simplexRowTriple m t r0 := by
        simp [r0, simplexRowTriple, hk_lt, ha_0, hw_0, hy_eq]
      rw [hP_eval_row E r0 htr]
      simp only [eZero, r0, hk_ne0, ↓reduceIte]
    · -- Case (ii): `aVal = 1, wVal = 2q - 2, yVal = 2k + 1` (`r0 = t + k`).
      have hy_odd : yVal % 2 = 1 := hy_mod.trans hx1
      let k := yVal / 2
      have hk_lt : k < t := by omega
      have hy_eq : yVal = 2 * k + 1 := by omega
      let r0 : Fin (4 * t) := ⟨t + k, by omega⟩
      have htr : (aVal, wVal, yVal) = simplexRowTriple m t r0 := by
        have h1 : ¬ t + k < t := by omega
        have h2 : t + k < 2 * t := by omega
        have hsub : t + k - t = k := by omega
        simp [r0, simplexRowTriple, h1, h2, hsub, ha_eq.trans ha1, hw_eq.trans hw1, hy_eq]
      rw [hP_eval_row E r0 htr]
      have hne0 : t + k ≠ 0 := by omega
      simp only [eZero, r0, hne0, ↓reduceIte]
    · -- Case (iii): `aVal = 2, wVal = 2q - 2, yVal = 2k` (`r0 = 2t + k`).
      have hy_even : yVal % 2 = 0 := hy_mod.trans hx0
      let k := yVal / 2
      have hk_lt : k < t := by omega
      have hy_eq : yVal = 2 * k := by omega
      let r0 : Fin (4 * t) := ⟨2 * t + k, by omega⟩
      have htr : (aVal, wVal, yVal) = simplexRowTriple m t r0 := by
        have h1 : ¬ 2 * t + k < t := by omega
        have h2 : ¬ 2 * t + k < 2 * t := by omega
        have h3 : 2 * t + k < 3 * t := by omega
        have hsub : 2 * t + k - 2 * t = k := by omega
        simp [r0, simplexRowTriple, h1, h2, h3, hsub, ha_eq.trans ha2, hw_eq.trans hw2, hy_eq]
      rw [hP_eval_row E r0 htr]
      have hne0 : 2 * t + k ≠ 0 := by omega
      simp only [eZero, r0, hne0, ↓reduceIte]
    · -- Case (iv): `aVal = 0, wVal = 2q, yVal = 2k` (`r0 = 3t + k`).
      have hy_even : yVal % 2 = 0 := hy_mod.trans hx0
      let k := yVal / 2
      have hk_lt : k < t := by omega
      have hy_eq : yVal = 2 * k := by omega
      let r0 : Fin (4 * t) := ⟨3 * t + k, by omega⟩
      have htr : (aVal, wVal, yVal) = simplexRowTriple m t r0 := by
        have h1 : ¬ 3 * t + k < t := by omega
        have h2 : ¬ 3 * t + k < 2 * t := by omega
        have h3 : ¬ 3 * t + k < 3 * t := by omega
        have hsub : 3 * t + k - 3 * t = k := by omega
        simp [r0, simplexRowTriple, h1, h2, h3, hsub, ha_eq.trans ha0, hw_eq.trans hw3, hy_eq]
      rw [hP_eval_row E r0 htr]
      have hne0 : 3 * t + k ≠ 0 := by omega
      simp only [eZero, r0, hne0, ↓reduceIte]
  have hlt : N < kappa (Fin r → ZMod 2) K t :=
    lt_kappa_of_hasSeparator ⟨⟨P, hP_deg, hP_zero, hP_zeroSets⟩⟩
  omega

/-- Auxiliary: `2 ^ (k + 1) - k - 3` grows arbitrarily large. -/
lemma exists_mOf_upper (r : ℕ) : ∃ m : ℕ, 2 ≤ m ∧ r ≤ 2 ^ (m + 1) - m - 3 := by
  refine ⟨r + 2, by omega, ?_⟩
  have hpow : ∀ n : ℕ, 2 * n + 5 ≤ 2 ^ (n + 3) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 3 = (n + 3) + 1 by omega, pow_succ']
      omega
  have h1 := hpow r
  have h2 : r + 2 + 1 = r + 3 := by omega
  rw [h2]
  omega

/-- The unique integer `m(r) ≥ 2` satisfying `2^m - m - 1 ≤ r ≤ 2^(m+1) - m - 3` for `r ≥ 1`. -/
def mOf (r : ℕ) : ℕ := Nat.find (exists_mOf_upper r)

theorem two_le_mOf (r : ℕ) : 2 ≤ mOf r :=
  (Nat.find_spec (exists_mOf_upper r)).1

theorem mOf_upper (r : ℕ) : r ≤ 2 ^ (mOf r + 1) - mOf r - 3 :=
  (Nat.find_spec (exists_mOf_upper r)).2

theorem mOf_lower {r : ℕ} (hr : 1 ≤ r) : 2 ^ (mOf r) - mOf r - 1 ≤ r := by
  by_cases hm2 : mOf r = 2
  · rw [hm2]; norm_num; omega
  · have hge3 : 3 ≤ mOf r := by have := two_le_mOf r; omega
    have hprev_lt : mOf r - 1 < mOf r := by omega
    have hnot := Nat.find_min (exists_mOf_upper r) hprev_lt
    have hge2 : 2 ≤ mOf r - 1 := by omega
    have hnot_le : ¬ r ≤ 2 ^ (mOf r - 1 + 1) - (mOf r - 1) - 3 := fun h => hnot ⟨hge2, h⟩
    have hpow : mOf r - 1 + 1 = mOf r := by omega
    rw [hpow] at hnot_le
    have h2m : mOf r + 2 ≤ 2 ^ mOf r := by
      have : ∀ k, 3 ≤ k → k + 2 ≤ 2 ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk3 : k = 2
          · subst hk3; norm_num
          · have := ih (by omega); rw [pow_succ']; omega
      exact this (mOf r) hge3
    omega

theorem mOf_unique {r m : ℕ} (hm : 2 ≤ m) (hlo : 2 ^ m - m - 1 ≤ r)
    (hhi : r ≤ 2 ^ (m + 1) - m - 3) : m = mOf r := by
  have hr : 1 ≤ r := by
    have : ∀ k, 2 ≤ k → k + 2 ≤ 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk2 : k = 1
        · subst hk2; norm_num
        · have := ih (by omega); rw [pow_succ']; omega
    have := this m hm
    omega
  have hlo' := mOf_lower hr
  have hhi' := mOf_upper r
  have h2ge : ∀ k, 2 ≤ k → k + 2 ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk2 : k = 1
      · subst hk2; norm_num
      · have := ih (by omega); rw [pow_succ']; omega
  have hmono_sub : ∀ a b : ℕ, a ≤ b → 2 ^ a - a ≤ 2 ^ b - b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k hk ih =>
      rw [pow_succ']
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm1 := hmono_sub (m + 1) (mOf r) hlt
    have h1 := h2ge (m + 1) (by omega)
    have h2 := h2ge (mOf r) (two_le_mOf r)
    omega
  · have hm1 := hmono_sub (mOf r + 1) m hgt
    have h1 := h2ge (mOf r + 1) (by omega)
    have h2 := h2ge m hm
    omega

theorem exists_kappa1_sphere (r : ℕ) : ∃ N : ℕ, 1 ≤ N ∧ 2 ^ r * (N + 1) < 2 ^ N := by
  refine ⟨r + mOf r + 1, by omega, ?_⟩
  have hhi := mOf_upper r
  have hm2 := two_le_mOf r
  have hpow : 2 ^ (r + mOf r + 1) = 2 ^ r * 2 ^ (mOf r + 1) := by
    rw [show r + mOf r + 1 = r + (mOf r + 1) by omega, pow_add]
  rw [hpow]
  have h2m : mOf r + 3 ≤ 2 ^ (mOf r + 1) := by
    have : ∀ k, 2 ≤ k → k + 3 ≤ 2 ^ (k + 1) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk2 : k = 1
        · subst hk2; norm_num
        · have := ih (by omega); rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ']; omega
    exact this (mOf r) hm2
  have hlt : r + mOf r + 1 + 1 < 2 ^ (mOf r + 1) := by omega
  exact Nat.mul_lt_mul_of_pos_left hlt (pow_pos (by omega) r)

/-- Minimum `N ≥ 1` satisfying the degree-1 sphere-packing inequality `2^r (N + 1) < 2^N`. -/
def kappa1SphereMin (r : ℕ) : ℕ := Nat.find (exists_kappa1_sphere r)

theorem kappa1SphereMin_eq {r : ℕ} (hr : 1 ≤ r) : kappa1SphereMin r = r + mOf r + 1 := by
  unfold kappa1SphereMin
  apply le_antisymm
  · refine Nat.find_min' (exists_kappa1_sphere r) ⟨by omega, ?_⟩
    have hhi := mOf_upper r
    have hm2 := two_le_mOf r
    have hpow : 2 ^ (r + mOf r + 1) = 2 ^ r * 2 ^ (mOf r + 1) := by
      rw [show r + mOf r + 1 = r + (mOf r + 1) by omega, pow_add]
    rw [hpow]
    have h2m : mOf r + 3 ≤ 2 ^ (mOf r + 1) := by
      have : ∀ k, 2 ≤ k → k + 3 ≤ 2 ^ (k + 1) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk2 : k = 1
          · subst hk2; norm_num
          · have := ih (by omega); rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ']; omega
      exact this (mOf r) hm2
    exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) r)
  · by_contra hlt
    push Not at hlt
    have hspec := (Nat.find_spec (exists_kappa1_sphere r)).2
    set N := Nat.find (exists_kappa1_sphere r)
    have hle : N ≤ r + mOf r := by omega
    by_cases hNr : N ≤ r
    · have hpow : 2 ^ N ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hNr
      have hge : 2 ^ r * 1 ≤ 2 ^ r * (N + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    · have hgt : r < N := by omega
      have hpow : 2 ^ N = 2 ^ r * 2 ^ (N - r) := by
        rw [← pow_add, Nat.add_sub_of_le hgt.le]
      rw [hpow] at hspec
      have hlt2 := Nat.lt_of_mul_lt_mul_left hspec
      -- Monotonicity of `N ↦ 2 ^ (N - r) - (N + 1)` on `N ≥ r`: at `N ≤ r + mOf r`, `2^(N-r) ≤ N + 1`.
      have hmono : ∀ d : ℕ, d ≤ mOf r → 2 ^ d ≤ r + d + 1 := by
        intro d hd
        have hlo := mOf_lower hr
        have h2m : mOf r + 1 ≤ 2 ^ mOf r := by
          have : ∀ k, 2 ≤ k → k + 1 ≤ 2 ^ k := by
            intro k hk
            induction k with
            | zero => omega
            | succ k ih =>
              by_cases hk2 : k = 1
              · subst hk2; norm_num
              · have := ih (by omega); rw [pow_succ']; omega
          exact this (mOf r) (two_le_mOf r)
        -- Proof by downward induction from `d = mOf r`: if `2^(d+1) ≤ r + d + 2` then `2^d ≤ r + d + 1`.
        have hstep : ∀ k : ℕ, 2 ^ (mOf r - k) ≤ r + (mOf r - k) + 1 := by
          intro k
          induction k with
          | zero => simp only [Nat.sub_zero]; omega
          | succ k ih =>
            by_cases hk : mOf r - k = 0
            · have : mOf r - (k + 1) = 0 := by omega
              rw [this]; simp
            · have hsucc : mOf r - k = (mOf r - (k + 1)) + 1 := by omega
              rw [hsucc, pow_succ'] at ih
              have hpos : 1 ≤ 2 ^ (mOf r - (k + 1)) := Nat.one_le_pow _ _ (by omega)
              omega
        have hsub : mOf r - (mOf r - d) = d := by omega
        simpa [hsub] using hstep (mOf r - d)
      have hbound := hmono (N - r) (by omega)
      omega

/-- **Theorem 3(2) (`thm:hamming`) (Exact degree-one threshold for every rank `r ≥ 1`)**:
For every `r ≥ 1` and every field `K` with `char(K) ≠ 2`:
1. Every sequence of length `r + m(r) + 1` over `C_2^r` admits an integral `I_1`-identity
   with weights in `{+1, -1}`.
2. `kappa_1(C_2^r; K) = kappa1SphereMin r = r + m(r) + 1`. -/
theorem exact_kappa_one_elemTwo_pm_one {r : ℕ} (hr : 1 ≤ r)
    (U : Fin (r + mOf r + 1) → (Fin r → ZMod 2)) :
    ∃ c : IncidenceIdentity ℤ U 1, ∀ E ∈ zeroSets U, c.coeff E = 1 ∨ c.coeff E = -1 := by
  apply sphere_packing_binary_pm_one
  have hspec := (Nat.find_spec (exists_kappa1_sphere r)).2
  change 2 ^ r * (kappa1SphereMin r + 1) < 2 ^ (kappa1SphereMin r) at hspec
  rw [kappa1SphereMin_eq hr] at hspec
  have hsum : ∑ k ∈ Finset.range 2, (r + mOf r + 1).choose k = (r + mOf r + 1) + 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [add_comm]
  rw [hsum]
  exact hspec

theorem exact_kappa_one_elemTwo {r : ℕ} (hr : 1 ≤ r) (K : Type*) [Field K]
    (hchar : ringChar K ≠ 2) :
    kappa (Fin r → ZMod 2) K 1 = kappa1SphereMin r ∧
      kappa (Fin r → ZMod 2) K 1 = r + mOf r + 1 := by
  have heq_min : kappa1SphereMin r = r + mOf r + 1 := kappa1SphereMin_eq hr
  suffices h : kappa (Fin r → ZMod 2) K 1 = r + mOf r + 1 by
    exact ⟨h.trans heq_min.symm, h⟩
  apply le_antisymm
  · apply kappa_le_of_forall (by omega)
    intro U
    obtain ⟨c, _⟩ := exact_kappa_one_elemTwo_pm_one hr U
    exact HasIncidenceIdentity.ofInt ⟨c⟩
  · by_cases hr4 : 4 ≤ r
    · have hm3 : 3 ≤ mOf r := by
        by_contra hlt
        have hm2 : mOf r = 2 := by have := two_le_mOf r; omega
        have hhi := mOf_upper r
        rw [hm2] at hhi
        norm_num at hhi
        omega
      have hlo : 2 ^ (mOf r) - 1 - mOf r ≤ r := by
        have := mOf_lower hr
        omega
      have hlb := hamming_simplex_lower_bound hm3 hlo (by omega : 1 ≤ 1) K hchar
      omega
    · -- `1 ≤ r ≤ 3`: `m(r) = 2`, apply Theorem 1(4) (`non_homocyclic_lower_bound`).
      have hm2 : mOf r = 2 := (mOf_unique (by omega) (by norm_num; omega) (by norm_num; omega)).symm
      rw [hm2]
      have hchar2 : ringChar K = 0 ∨ ¬ ringChar K ∣ (fun _ : Fin r => 2) ⟨r - 1, by omega⟩ := by
        rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
        · right
          intro hdvd
          rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
          · exact hp.ne_one h1
          · exact hchar h2
        · exact Or.inl h0
      have hlb := non_homocyclic_lower_bound hr (fun _ : Fin r => 2)
        (fun _ => by omega) (fun _ _ _ => dvd_rfl) (AddEquiv.refl _) K hchar2 1
      rw [davenportStar_elemAbelian r 2] at hlb
      dsimp at hlb
      omega

end TheoremHamming

end DavenportIncidence
