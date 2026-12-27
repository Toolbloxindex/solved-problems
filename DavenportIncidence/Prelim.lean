module

public import DavenportIncidence.Defs
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Preliminaries: Polynomial Duality, Olson Indicator Polynomial, and PRT Transfer

This module formalizes Section 2 of *Coding-Theoretic Zero-Sum Incidence Identities,
Characteristic-p Exactness, and Exact Thresholds for Elementary Abelian 2-Groups*:

- **Lemma 2.1 (`lem:prelim`)**:
  1. Polynomial evaluation characterization of `I_t`-identities over any commutative ring `R`,
     and separator duality over any field `K` (`HasIncidenceIdentity K U t ↔ ¬ HasSeparator K U t`).
  2. Short-zero lifting (`short_zero_lifting`).
  3. Disjoint blocks (`disjoint_blocks_identity`).
  4. Sequence-length monotonicity (`subsequence_identity`, `forall_hasIncidenceIdentity_of_le`).
- **Prime-subfield invariance** of `kappa_t(G; K)` (`kappa_eq_zmod_of_charP`, `kappa_eq_rat_of_charZero`).
- **Olson's Theorem** (`davenportConst_eq_davenportStar_of_isPGroup`) and
  **Lemma 2.2 (`lem:indicator`)** (`indicatorPoly` of degree `≤ D(H) - 1` representing the
  Boolean zero-sum indicator on `{0, 1}^N` for every finite abelian `p`-group `H`).
- **Pop-Rad-Turcas Transfer Principle** (`prt_transfer_davenport_le`, `prt_transfer_int_davenport_le`).
-/

@[expose] public section

namespace DavenportIncidence

open Finset MvPolynomial

section LemmaPrelim

lemma totalDegree_X_le_one (R : Type*) [CommRing R] {N : ℕ} (a : Fin N) :
    (MvPolynomial.X a : MvPolynomial (Fin N) R).totalDegree ≤ 1 := by
  by_cases h : Nontrivial R
  · rw [MvPolynomial.totalDegree_X]
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp h
    rw [Subsingleton.elim (MvPolynomial.X a : MvPolynomial (Fin N) R) 0]
    simp

/-- Evaluation of a squarefree monomial `∏ j ∈ J, X j` on `indVec R E` is `1` iff `J ⊆ E`. -/
lemma eval_prod_X_indVec (R : Type*) [CommRing R] {N : ℕ}
    (J E : Finset (Fin N)) :
    MvPolynomial.eval (indVec R E) (∏ j ∈ J, (MvPolynomial.X j : MvPolynomial (Fin N) R)) =
      if J ⊆ E then 1 else 0 := by
  rw [map_prod]
  simp only [MvPolynomial.eval_X, indVec]
  by_cases hJE : J ⊆ E
  · simp only [hJE, ↓reduceIte]
    exact Finset.prod_eq_one fun j hj => by simp [hJE hj]
  · simp only [hJE, ↓reduceIte]
    rw [Finset.not_subset] at hJE
    obtain ⟨j₀, hj₀J, hj₀E⟩ := hJE
    exact Finset.prod_eq_zero hj₀J (by simp [hj₀E])

/-- Evaluation of a squarefree monomial `∏ j ∈ J, X j` at `0` is `1` iff `J = ∅`. -/
lemma eval_prod_X_zero (R : Type*) [CommRing R] {N : ℕ} (J : Finset (Fin N)) :
    MvPolynomial.eval (0 : Fin N → R) (∏ j ∈ J, (MvPolynomial.X j : MvPolynomial (Fin N) R)) =
      if J = ∅ then 1 else 0 := by
  rw [map_prod]
  simp only [MvPolynomial.eval_X, Pi.zero_apply]
  by_cases hJ : J = ∅
  · subst hJ; simp
  · simp only [hJ, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ := Finset.ne_empty_iff_nonempty.mp hJ
    exact Finset.prod_eq_zero hj₀ rfl

/-- Total degree of a squarefree monomial `∏ j ∈ J, X j` is at most `J.card`. -/
lemma totalDegree_prod_X_le (R : Type*) [CommRing R] {N : ℕ} (J : Finset (Fin N)) :
    (∏ j ∈ J, (MvPolynomial.X j : MvPolynomial (Fin N) R)).totalDegree ≤ J.card := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc (MvPolynomial.X a * ∏ j ∈ s, MvPolynomial.X j).totalDegree
        ≤ (MvPolynomial.X a : MvPolynomial (Fin N) R).totalDegree +
            (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin N) R)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + s.card := by
          have h1 := totalDegree_X_le_one R a
          omega
      _ = s.card + 1 := by omega

/-- On `{0, 1}^N`, any monomial `monomial d 1` agrees with the squarefree monomial on `d.support`. -/
lemma eval_monomial_indVec (R : Type*) [CommRing R] {N : ℕ}
    (d : Fin N →₀ ℕ) (E : Finset (Fin N)) :
    MvPolynomial.eval (indVec R E) (MvPolynomial.monomial d (1 : R)) =
      if d.support ⊆ E then 1 else 0 := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  by_cases hsub : d.support ⊆ E
  · simp only [hsub, ↓reduceIte]
    apply Finset.prod_eq_one
    intro j hj
    simp [indVec, hsub hj]
  · simp only [hsub, ↓reduceIte]
    rw [Finset.not_subset] at hsub
    obtain ⟨j₀, hj₀s, hj₀E⟩ := hsub
    have hpos : d j₀ ≠ 0 := Finsupp.mem_support_iff.mp hj₀s
    exact Finset.prod_eq_zero hj₀s (by simp [indVec, hj₀E, zero_pow hpos])

lemma eval_monomial_zero (R : Type*) [CommRing R] {N : ℕ} (d : Fin N →₀ ℕ) :
    MvPolynomial.eval (0 : Fin N → R) (MvPolynomial.monomial d (1 : R)) =
      if d.support = ∅ then 1 else 0 := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  by_cases h0 : d.support = ∅
  · simp only [h0, ↓reduceIte, Finset.prod_empty]
  · simp only [h0, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ := Finset.ne_empty_iff_nonempty.mp h0
    have hpos : d j₀ ≠ 0 := Finsupp.mem_support_iff.mp hj₀
    exact Finset.prod_eq_zero hj₀ (by simp [zero_pow hpos])

/-- **Lemma 2.1(1a) (`lem:prelim`)**: Polynomial evaluation characterization of `I_t`-identities
over any commutative ring `R`. -/
theorem incidenceIdentity_iff_eval_poly {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    {N t : ℕ} (U : Fin N → G) (c : Finset (Fin N) → R) :
    (∑ E ∈ zeroSets U, c E = 1 ∧
      ∀ J : Finset (Fin N), 1 ≤ J.card → J.card ≤ t →
        ∑ E ∈ (zeroSets U).filter (fun E => J ⊆ E), c E = 0) ↔
    (∀ P : MvPolynomial (Fin N) R, P.totalDegree ≤ t →
      ∑ E ∈ zeroSets U, c E * MvPolynomial.eval (indVec R E) P = MvPolynomial.eval 0 P) := by
  classical
  constructor
  · rintro ⟨h1, hmom⟩ P hdeg
    have hP : P = ∑ d ∈ P.support, MvPolynomial.C (P.coeff d) * MvPolynomial.monomial d 1 := by
      conv_lhs => rw [P.as_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hP]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_le : d.support.card ≤ t := by
      have hsum_le : d.sum (fun _ k => k) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
      have hcard_le : d.support.card ≤ d.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        calc d.support.card = ∑ _j ∈ d.support, 1 := by simp
          _ ≤ ∑ j ∈ d.support, d j := Finset.sum_le_sum fun j hj =>
              Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      omega
    have hfactor : ∑ E ∈ zeroSets U, c E * (P.coeff d * MvPolynomial.eval (indVec R E) (MvPolynomial.monomial d 1)) =
        P.coeff d * ∑ E ∈ zeroSets U, c E * MvPolynomial.eval (indVec R E) (MvPolynomial.monomial d 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun E _ => by ring
    rw [hfactor]
    congr 1
    simp only [eval_monomial_indVec, eval_monomial_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite, Finset.sum_const_zero, add_zero]
    by_cases h0 : d.support = ∅
    · simp only [h0, ↓reduceIte, Finset.empty_subset, Finset.filter_true, h1]
    · simp only [h0, ↓reduceIte]
      have hcard_pos : 1 ≤ d.support.card :=
        Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h0)
      exact hmom d.support hcard_pos hd_le
  · intro hpoly
    constructor
    · have h := hpoly 1 (by simp)
      simpa using h
    · intro J hJ1 hJt
      have h := hpoly (∏ j ∈ J, MvPolynomial.X j) ((totalDegree_prod_X_le R J).trans hJt)
      simp only [eval_prod_X_indVec, eval_prod_X_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite, Finset.sum_const_zero, add_zero] at h
      have hJne : J ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
      simpa [hJne] using h

theorem IncidenceIdentity.eval_poly {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    {N t : ℕ} {U : Fin N → G} (c : IncidenceIdentity R U t)
    (P : MvPolynomial (Fin N) R) (hdeg : P.totalDegree ≤ t) :
    ∑ E ∈ zeroSets U, c.coeff E * MvPolynomial.eval (indVec R E) P = MvPolynomial.eval 0 P :=
  ((incidenceIdentity_iff_eval_poly U c.coeff).mp ⟨c.sum_eq_one, c.moment_eq_zero⟩) P hdeg

/-- No sequence admits both an `I_t`-identity and a degree-`t` separator over a nontrivial ring `R`. -/
theorem not_hasSeparator_of_hasIncidenceIdentity {R : Type*} [CommRing R] [Nontrivial R]
    {G : Type*} [AddCommGroup G] {N t : ℕ} {U : Fin N → G}
    (h : HasIncidenceIdentity R U t) : ¬ HasSeparator R U t := by
  rintro ⟨S⟩
  obtain ⟨c⟩ := h
  have h1 := c.eval_poly S.poly S.degree_le
  rw [S.eval_zero] at h1
  have h0 : ∑ E ∈ zeroSets U, c.coeff E * MvPolynomial.eval (indVec R E) S.poly = 0 :=
    Finset.sum_eq_zero fun E hE => by rw [S.eval_zeroSets E hE, mul_zero]
  rw [h0] at h1
  exact zero_ne_one h1

/-- **Lemma 2.1(1b) (`lem:prelim`)**: Over a field `K`, `U` admits an `I_t`-identity if and only
if `U` has no degree-`t` separator over `K`. -/
theorem hasIncidenceIdentity_iff_not_hasSeparator {K : Type*} [Field K]
    {G : Type*} [AddCommGroup G] {N t : ℕ} (U : Fin N → G) :
    HasIncidenceIdentity K U t ↔ ¬ HasSeparator K U t := by
  classical
  constructor
  · exact not_hasSeparator_of_hasIncidenceIdentity
  · intro hnoSep
    by_contra hnoId
    let I := { J : Finset (Fin N) // J.card ≤ t }
    let v : Finset (Fin N) → (I → K) := fun E J => if J.1 ⊆ E then 1 else 0
    let e0 : I → K := fun J => if J.1 = ∅ then 1 else 0
    let W : Submodule K (I → K) := Submodule.span K (v '' (zeroSets U : Set (Finset (Fin N))))
    have he0_notMem : e0 ∉ W := by
      intro hmem
      rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
      obtain ⟨l, hl_supp, hl_eq⟩ := hmem
      apply hnoId
      refine ⟨{
        coeff := fun E => l E
        sum_eq_one := ?_
        moment_eq_zero := ?_ }⟩
      · have h0 := congrFun hl_eq ⟨∅, Nat.zero_le t⟩
        simp only [e0, ↓reduceIte, Finsupp.linearCombination_apply, Finsupp.sum,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Finset.empty_subset, mul_one] at h0
        have hsub : l.support ⊆ zeroSets U := fun E hE => hl_supp hE
        rw [← Finset.sum_subset hsub (fun E _ hE => Finsupp.notMem_support_iff.mp hE)]
        exact h0
      · intro J hJ1 hJt
        have hJ := congrFun hl_eq ⟨J, hJt⟩
        have hJne : J ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
        simp only [e0, hJne, ↓reduceIte, Finsupp.linearCombination_apply, Finsupp.sum,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, mul_ite, mul_one, mul_zero] at hJ
        have hsub : l.support ⊆ zeroSets U := fun E hE => hl_supp hE
        have hsum_eq : ∑ E ∈ (zeroSets U).filter (fun E => J ⊆ E), l E =
            ∑ E ∈ l.support, if J ⊆ E then l E else 0 := by
          rw [← Finset.sum_filter]
          symm
          apply Finset.sum_subset (Finset.filter_subset_filter _ hsub)
          intro E hE hnot
          have hnotS : E ∉ l.support := fun h => hnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hE).2⟩)
          exact Finsupp.notMem_support_iff.mp hnotS
        rw [hsum_eq]
        exact hJ
    obtain ⟨f, hfp, hfe0⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[K] K) he0_notMem (1 : K)
    let P : MvPolynomial (Fin N) K :=
      ∑ J : I, MvPolynomial.C (f (Pi.single J 1)) * ∏ j ∈ J.1, MvPolynomial.X j
    have hdeg : P.totalDegree ≤ t := by
      refine MvPolynomial.totalDegree_finsetSum_le fun J _ => ?_
      calc (MvPolynomial.C (f (Pi.single J 1)) * ∏ j ∈ J.1, MvPolynomial.X j).totalDegree
          ≤ (MvPolynomial.C (f (Pi.single J 1))).totalDegree +
              (∏ j ∈ J.1, (MvPolynomial.X j : MvPolynomial (Fin N) K)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + J.1.card := by
            rw [MvPolynomial.totalDegree_C]
            exact Nat.add_le_add_left (totalDegree_prod_X_le K J.1) 0
        _ ≤ t := by simpa using J.2
    have he0_single : e0 = Pi.single (⟨∅, Nat.zero_le t⟩ : I) (1 : K) := by
      funext J
      by_cases h : J = ⟨∅, Nat.zero_le t⟩
      · subst h; simp [e0]
      · have hne : J.1 ≠ ∅ := fun h1 => h (Subtype.ext h1)
        simp [e0, h, hne]
    have heval0 : MvPolynomial.eval (0 : Fin N → K) P = 1 := by
      simp only [P, map_sum, map_mul, MvPolynomial.eval_C, eval_prod_X_zero,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (⟨∅, Nat.zero_le t⟩ : I)]
      · simp only [↓reduceIte, ← he0_single, hfe0]
      · intro J _ hJne
        have h1 : J.1 ≠ ∅ := fun h => hJne (Subtype.ext h)
        simp [h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hevalZ : ∀ E ∈ zeroSets U, MvPolynomial.eval (indVec K E) P = 0 := by
      intro E hE
      have hv_decomp : v E = ∑ J : I, (if J.1 ⊆ E then (1 : K) else 0) • Pi.single J (1 : K) := by
        funext J
        simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_single J]
        · simp
        · intro J' _ hne; simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hfv : f (v E) = 0 := by
        have hvW : v E ∈ W := Submodule.subset_span ⟨E, hE, rfl⟩
        have := congrArg (fun g : W →ₗ[K] K => g ⟨v E, hvW⟩) hfp
        simpa using this
      calc MvPolynomial.eval (indVec K E) P
          = ∑ J : I, f (Pi.single J 1) * (if J.1 ⊆ E then (1 : K) else 0) := by
              simp only [P, map_sum, map_mul, MvPolynomial.eval_C, eval_prod_X_indVec]
        _ = ∑ J : I, (if J.1 ⊆ E then (1 : K) else 0) * f (Pi.single J 1) := by
              refine Finset.sum_congr rfl fun J _ => mul_comm _ _
        _ = f (∑ J : I, (if J.1 ⊆ E then (1 : K) else 0) • Pi.single J (1 : K)) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun J _ => by rw [map_smul, smul_eq_mul]
        _ = f (v E) := by rw [← hv_decomp]
        _ = 0 := hfv
    exact hnoSep ⟨⟨P, hdeg, heval0, hevalZ⟩⟩

theorem lt_kappa_of_hasSeparator {K : Type*} [Field K] {G : Type*} [AddCommGroup G] [Fintype G]
    {N t : ℕ} {U : Fin N → G} (hS : HasSeparator K U t) :
    N < kappa G K t :=
  lt_kappa_of_not_hasIncidenceIdentity U
    (not_hasSeparator_of_hasIncidenceIdentity (R := K) · hS)

/-- **Lemma 2.1(2) (`lem:prelim`)**: Short-zero lifting alias over `ℤ`. -/
theorem short_zero_lifting {G : Type*} [AddCommGroup G]
    {M N t : ℕ} {U : Fin N → G} {B : Finset (Fin N)} (ht : 1 ≤ t)
    (hB : B ∈ zeroSets U) (ι : Fin M ↪ Fin N) (hdisj : ∀ i : Fin M, ι i ∉ B)
    (h : HasIncidenceIdentity ℤ (U ∘ ι) (t - 1)) :
    HasIncidenceIdentity ℤ U t :=
  hasIncidenceIdentity_lift ht hB ι hdisj h

/-- **Lemma 2.1(3) (`lem:prelim`)**: Disjoint blocks alias over `ℤ`. -/
theorem disjoint_blocks_identity {G : Type*} [AddCommGroup G]
    {N t : ℕ} {U : Fin N → G} (B : Fin (t + 1) → Finset (Fin N))
    (hB : ∀ k, B k ∈ zeroSets U)
    (hdisj : Pairwise fun k₁ k₂ => Disjoint (B k₁) (B k₂)) :
    HasIncidenceIdentity ℤ U t :=
  hasIncidenceIdentity_of_disjoint_blocks B hB hdisj

/-- **Lemma 2.1(4) (`lem:prelim`)**: Length monotonicity of existence of `I_t`-identities. -/
theorem forall_hasIncidenceIdentity_of_le {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    {L N t : ℕ} (hLN : L ≤ N) (hL : ∀ U : Fin L → G, HasIncidenceIdentity R U t) :
    ∀ U : Fin N → G, HasIncidenceIdentity R U t :=
  fun U => hasIncidenceIdentity_of_emb (Fin.castLEEmb hLN) (hL (U ∘ Fin.castLE hLN))

end LemmaPrelim

section PrimeSubfieldInvariance

/-- If `K` is an `F`-algebra over a field `F` with `Nontrivial K`, then any `I_t`-identity
over `K` retracts to an `I_t`-identity over `F`. -/
theorem hasIncidenceIdentity_of_field_extension {F K : Type*} [Field F] [CommRing K]
    [Nontrivial K] [Algebra F K] {G : Type*} [AddCommGroup G] {N t : ℕ} {U : Fin N → G}
    (h : HasIncidenceIdentity K U t) :
    HasIncidenceIdentity F U t := by
  have h1_notMem : (1 : K) ∉ (⊥ : Submodule F K) := by simp
  obtain ⟨φ, _, hφ1⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule F K) →ₗ[F] F) h1_notMem 1
  obtain ⟨c⟩ := h
  refine ⟨{
    coeff := fun E => φ (c.coeff E)
    sum_eq_one := by rw [← map_sum, c.sum_eq_one, hφ1]
    moment_eq_zero := fun J h1 h2 => by rw [← map_sum, c.moment_eq_zero J h1 h2, map_zero] }⟩

/-- Prime-subfield invariance: `kappa_t(G; K) = kappa_t(G; F_p)` whenever `CharP K p`. -/
theorem kappa_eq_zmod_of_charP (G : Type*) [AddCommGroup G] [Fintype G]
    (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (t : ℕ) :
    kappa G K t = kappa G (ZMod p) t := by
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  apply le_antisymm
  · exact kappa_le_of_ringHom (algebraMap (ZMod p) K) t
  · exact kappa_le_of_forall (kappa_pos G K t)
      (fun U => hasIncidenceIdentity_of_field_extension (F := ZMod p) (K := K) (kappa_spec G K t U))

/-- Prime-subfield invariance: `kappa_t(G; K) = kappa_t(G; Q)` whenever `CharZero K`. -/
theorem kappa_eq_rat_of_charZero (G : Type*) [AddCommGroup G] [Fintype G]
    (K : Type*) [Field K] [CharZero K] (t : ℕ) :
    kappa G K t = kappa G ℚ t := by
  apply le_antisymm
  · exact kappa_le_of_ringHom (algebraMap ℚ K) t
  · exact kappa_le_of_forall (kappa_pos G K t)
      (fun U => hasIncidenceIdentity_of_field_extension (F := ℚ) (K := K) (kappa_spec G K t U))

end PrimeSubfieldInvariance

section OlsonIndicator

/-!
### Group-Ring Nilpotency, Olson's Theorem, and Lemma 2.2 (`lem:indicator`)
-/

/-- Helper: coefficient of a finite sum in `AddMonoidAlgebra` distributes over the sum. -/
lemma addMonoidAlgebra_coeff_sum {R H ι : Type*} [CommRing R] [AddCommGroup H]
    (s : Finset ι) (f : ι → AddMonoidAlgebra R H) (h : H) :
    (∑ i ∈ s, f i).coeff h = ∑ i ∈ s, (f i).coeff h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]

/-- Helper: `∏ j ∈ A, AddMonoidAlgebra.single (v j) 1 = AddMonoidAlgebra.single (∑ j ∈ A, v j) 1`. -/
lemma prod_single_one {R H ι : Type*} [CommRing R] [AddCommGroup H]
    (A : Finset ι) (v : ι → H) :
    ∏ j ∈ A, (AddMonoidAlgebra.single (v j) (1 : R)) =
      AddMonoidAlgebra.single (∑ j ∈ A, v j) (1 : R) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact AddMonoidAlgebra.one_def.symm
  | @insert j A hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, AddMonoidAlgebra.single_mul_single, one_mul]

/-- Helper: `(AddMonoidAlgebra.single g (1 : R)) ^ m = AddMonoidAlgebra.single (m • g) 1`. -/
lemma single_one_pow {R H : Type*} [CommRing R] [AddCommGroup H] (g : H) (m : ℕ) :
    (AddMonoidAlgebra.single g (1 : R)) ^ m = AddMonoidAlgebra.single (m • g) (1 : R) := by
  induction m with
  | zero => rw [pow_zero, zero_nsmul]; exact AddMonoidAlgebra.one_def.symm
  | succ m ih =>
    rw [pow_succ, ih, succ_nsmul, AddMonoidAlgebra.single_mul_single, one_mul]

/-- Every finite abelian `p`-group is isomorphic to a finite product `∀ i : Fin s, ZMod (p ^ a i)`
with `1 ≤ a 0 ≤ a 1 ≤ ... ≤ a (s - 1)`. -/
theorem exists_equiv_pi_zmod_primePow {p : ℕ} [Fact p.Prime]
    (H : Type*) [AddCommGroup H] [Fintype H] (hH : IsPGroup p (Multiplicative H)) :
    ∃ (s : ℕ) (a : Fin s → ℕ), (∀ i, 1 ≤ a i) ∧ (∀ i j : Fin s, i ≤ j → a i ≤ a j) ∧
      Nonempty (H ≃+ ∀ i : Fin s, ZMod (p ^ a i)) := by
  obtain ⟨s, n, h1lt, hdvd, ⟨iso⟩⟩ := exists_invariantFactors H
  have : ∀ i, NeZero (n i) := fun i => ⟨by have := h1lt i; omega⟩
  have hpp : ∀ i : Fin s, ∃ a : ℕ, 1 ≤ a ∧ n i = p ^ a := by
    intro i
    let x : ∀ j : Fin s, ZMod (n j) := Pi.single i 1
    obtain ⟨k, hk⟩ := hH (Multiplicative.ofAdd (iso.symm x))
    have hk_add : (p ^ k) • (iso.symm x) = 0 := hk
    have hkx : (p ^ k) • x = 0 := by
      have := congrArg iso hk_add
      simpa [map_nsmul] using this
    have hcoord : (p ^ k) • (1 : ZMod (n i)) = 0 := by
      have := congrFun hkx i
      simpa [x] using this
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hcoord
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Fact.out).mp hcoord
    have ha1 : 1 ≤ a := by
      by_contra h0
      have : a = 0 := by omega
      rw [this, pow_zero] at ha
      have := h1lt i
      omega
    exact ⟨a, ha1, ha⟩
  choose a ha1 ha_eq using hpp
  have hamono : ∀ i j : Fin s, i ≤ j → a i ≤ a j := by
    intro i j hij
    have h := hdvd i j hij
    rw [ha_eq i, ha_eq j] at h
    exact (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp h
  have hpi : (∀ i : Fin s, ZMod (n i)) ≃+ (∀ i : Fin s, ZMod (p ^ a i)) :=
    AddEquiv.piCongrRight fun i => (ZMod.ringEquivCongr (ha_eq i)).toAddEquiv
  exact ⟨s, a, ha1, hamono, ⟨iso.trans hpi⟩⟩

/-- In the group algebra `AddMonoidAlgebra (ZMod p) (∀ i : Fin s, ZMod (p ^ a i))`,
every `X^v - 1` lies in the linear span of `{X^{e_i} - 1}`. -/
lemma single_sub_one_eq_sum_gen {p s : ℕ} [Fact p.Prime] (a : Fin s → ℕ)
    (v : ∀ i : Fin s, ZMod (p ^ a i)) :
    ∃ c : Fin s → AddMonoidAlgebra (ZMod p) (∀ i : Fin s, ZMod (p ^ a i)),
      AddMonoidAlgebra.single v (1 : ZMod p) - 1 =
        ∑ i : Fin s, c i * (AddMonoidAlgebra.single (Pi.single i 1) (1 : ZMod p) - 1) := by
  classical
  have : ∀ i, NeZero (p ^ a i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  let A := AddMonoidAlgebra (ZMod p) (∀ i : Fin s, ZMod (p ^ a i))
  let T : Fin s → A := fun i => AddMonoidAlgebra.single (Pi.single i 1) (1 : ZMod p) - 1
  have hv_sum : v = ∑ i : Fin s, (v i).val • (Pi.single i (1 : ZMod (p ^ a i))) := by
    funext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp [nsmul_eq_mul]
    · intro i _ hij
      rw [Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_zero]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hXv_prod : AddMonoidAlgebra.single v (1 : ZMod p) =
      ∏ i : Fin s, (AddMonoidAlgebra.single (Pi.single i 1) (1 : ZMod p)) ^ (v i).val := by
    conv_lhs => rw [hv_sum]
    rw [← prod_single_one Finset.univ (fun i => (v i).val • (Pi.single i (1 : ZMod (p ^ a i))))]
    exact Finset.prod_congr rfl fun i _ => (single_one_pow _ _).symm
  have hgen_pow : ∀ (i : Fin s) (k : ℕ),
      ∃ q : A, (AddMonoidAlgebra.single (Pi.single i 1) (1 : ZMod p)) ^ k - 1 = q * T i := by
    intro i k
    have hx : AddMonoidAlgebra.single (Pi.single i 1) (1 : ZMod p) = T i + 1 := by simp [T]
    rw [hx]
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨(T i + 1) ^ k + q, ?_⟩
      calc (T i + 1) ^ (k + 1) - 1
          = (T i + 1) ^ k * T i + ((T i + 1) ^ k - 1) := by ring
        _ = (T i + 1) ^ k * T i + q * T i := by rw [hq]
        _ = ((T i + 1) ^ k + q) * T i := by ring
  have hprod_sub : ∀ (S : Finset (Fin s)),
      ∃ c : Fin s → A,
        (∏ i ∈ S, (AddMonoidAlgebra.single (Pi.single i 1) (1 : ZMod p)) ^ (v i).val) - 1 =
          ∑ i : Fin s, c i * T i := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert i₀ S hi₀ ih =>
      obtain ⟨cS, hcS⟩ := ih
      obtain ⟨q, hq⟩ := hgen_pow i₀ (v i₀).val
      let P_S : A := ∏ i ∈ S, (AddMonoidAlgebra.single (Pi.single i 1) (1 : ZMod p)) ^ (v i).val
      refine ⟨fun i => (if i = i₀ then q * P_S else 0) + cS i, ?_⟩
      rw [Finset.prod_insert hi₀]
      calc (AddMonoidAlgebra.single (Pi.single i₀ 1) (1 : ZMod p)) ^ (v i₀).val * P_S - 1
          = ((AddMonoidAlgebra.single (Pi.single i₀ 1) (1 : ZMod p)) ^ (v i₀).val - 1) * P_S +
              (P_S - 1) := by ring
        _ = (q * T i₀) * P_S + ∑ i : Fin s, cS i * T i := by rw [hq, hcS]
        _ = (q * P_S) * T i₀ + ∑ i : Fin s, cS i * T i := by ring
        _ = (∑ i : Fin s, (if i = i₀ then q * P_S else 0) * T i) + ∑ i : Fin s, cS i * T i := by
              simp [ite_mul, zero_mul]
        _ = ∑ i : Fin s, ((if i = i₀ then q * P_S else 0) + cS i) * T i := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
  rw [hXv_prod]
  exact hprod_sub Finset.univ

/-- `AddMonoidAlgebra (ZMod p) G` has characteristic `p`. -/
lemma charP_addMonoidAlgebra_zmod (p : ℕ) (G : Type*) [AddCommGroup G] :
    CharP (AddMonoidAlgebra (ZMod p) G) p := by
  refine ⟨fun x => ?_⟩
  have hcast : (x : AddMonoidAlgebra (ZMod p) G) = AddMonoidAlgebra.single 0 (x : ZMod p) := by
    change (x : AddMonoidAlgebra (ZMod p) G) = AddMonoidAlgebra.singleZeroRingHom (x : ZMod p)
    rw [map_natCast]
  rw [hcast]
  constructor
  · intro h0
    have hc := congrArg (fun f : AddMonoidAlgebra (ZMod p) G => f.coeff 0) h0
    simp only [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero, Finsupp.single_eq_same,
      Finsupp.coe_zero, Pi.zero_apply] at hc
    exact (ZMod.natCast_eq_zero_iff x p).mp hc
  · intro hdvd
    rw [(ZMod.natCast_eq_zero_iff x p).mpr hdvd, AddMonoidAlgebra.single_zero]

/-- Olson's nilpotency lemma in `AddMonoidAlgebra (ZMod p) (∀ i : Fin s, ZMod (p ^ a i))`:
any product of more than `∑ i, (p ^ a i - 1)` elements of the form `X^{v_j} - 1` vanishes. -/
theorem groupRing_prod_sub_one_eq_zero_pi {p s : ℕ} [Fact p.Prime] (a : Fin s → ℕ)
    {k : ℕ} (w : Fin k → (∀ i : Fin s, ZMod (p ^ a i)))
    (hk : ∑ i : Fin s, (p ^ a i - 1) < k) :
    ∏ j : Fin k, (AddMonoidAlgebra.single (w j) (1 : ZMod p) - 1) = 0 := by
  classical
  have : ∀ i, NeZero (p ^ a i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  let A := AddMonoidAlgebra (ZMod p) (∀ i : Fin s, ZMod (p ^ a i))
  have : CharP A p := charP_addMonoidAlgebra_zmod p _
  let T : Fin s → A := fun i => AddMonoidAlgebra.single (Pi.single i 1) (1 : ZMod p) - 1
  have hT_nilp : ∀ i : Fin s, (T i) ^ (p ^ a i) = 0 := by
    intro i
    change (AddMonoidAlgebra.single (Pi.single i 1) (1 : ZMod p) - 1) ^ (p ^ a i) = 0
    rw [sub_pow_char_pow, single_one_pow, one_pow]
    have h0 : (p ^ a i) • (Pi.single i (1 : ZMod (p ^ a i)) : ∀ j : Fin s, ZMod (p ^ a j)) = 0 := by
      funext j
      by_cases h : j = i
      · subst h
        simp [nsmul_eq_mul]
      · simp [Pi.single_eq_of_ne h]
    rw [h0, ← AddMonoidAlgebra.one_def, sub_self]
  choose c hc using fun j : Fin k => single_sub_one_eq_sum_gen a (w j)
  have hprod : ∏ j : Fin k, (AddMonoidAlgebra.single (w j) (1 : ZMod p) - 1) =
      ∏ j : Fin k, ∑ i : Fin s, c j i * T i :=
    Finset.prod_congr rfl fun j _ => hc j
  rw [hprod, Fintype.prod_sum]
  apply Finset.sum_eq_zero
  intro f _
  rw [Finset.prod_mul_distrib]
  have hsum_fibers : ∑ i : Fin s, (Finset.univ.filter (fun j : Fin k => f j = i)).card = k := by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun j _ => Finset.mem_univ (f j))
    simpa using this.symm
  have hlt_sum : ∑ i : Fin s, (p ^ a i - 1) <
      ∑ i : Fin s, (Finset.univ.filter (fun j : Fin k => f j = i)).card := by omega
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_lt_of_sum_lt hlt_sum
  have hge : p ^ a i₀ ≤ (Finset.univ.filter (fun j : Fin k => f j = i₀)).card := by
    have hpos : 1 ≤ p ^ a i₀ := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    omega
  have hTprod : ∏ j : Fin k, T (f j) =
      ∏ i : Fin s, (T i) ^ (Finset.univ.filter (fun j : Fin k => f j = i)).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun j _ => Finset.mem_univ (f j))]
    refine Finset.prod_congr rfl fun i _ => ?_
    calc ∏ j ∈ Finset.univ.filter (fun j : Fin k => f j = i), T (f j)
        = ∏ _j ∈ Finset.univ.filter (fun j : Fin k => f j = i), T i :=
          Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      _ = (T i) ^ (Finset.univ.filter (fun j : Fin k => f j = i)).card := Finset.prod_const _
  rw [hTprod]
  have hzero_fac : (T i₀) ^ (Finset.univ.filter (fun j : Fin k => f j = i₀)).card = 0 := by
    have hsplit : (Finset.univ.filter (fun j : Fin k => f j = i₀)).card =
        p ^ a i₀ + ((Finset.univ.filter (fun j : Fin k => f j = i₀)).card - p ^ a i₀) := by omega
    rw [hsplit, pow_add, hT_nilp i₀, zero_mul]
  rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_fac, mul_zero]

/-- **Olson's Theorem (1969)**: For every finite abelian `p`-group `H`, `D(H) = D^*(H)`. -/
theorem davenportConst_eq_davenportStar_of_isPGroup {p : ℕ} [Fact p.Prime]
    (H : Type*) [AddCommGroup H] [Fintype H] (hH : IsPGroup p (Multiplicative H)) :
    davenportConst H = davenportStar H := by
  obtain ⟨s, a, _, hamono, ⟨iso⟩⟩ := exists_equiv_pi_zmod_primePow H hH
  have hpos : ∀ i : Fin s, 0 < p ^ a i := fun i => pow_pos (Fact.out : p.Prime).pos _
  have hdvd : ∀ i j : Fin s, i ≤ j → p ^ a i ∣ p ^ a j := fun i j hij =>
    Nat.pow_dvd_pow p (hamono i j hij)
  have hDstar : davenportStar H = 1 + ∑ i : Fin s, (p ^ a i - 1) :=
    davenportStar_eq_of_divChain (fun i => p ^ a i) hpos hdvd iso
  apply le_antisymm
  · rw [davenportConst_eq_of_addEquiv iso, hDstar]
    let M := ∑ i : Fin s, (p ^ a i - 1)
    apply davenportConst_le_of_hasZeroSumSeq (by omega)
    intro U
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty] at hno
    have hprod0 := groupRing_prod_sub_one_eq_zero_pi a U (by omega : M < 1 + M)
    let A := AddMonoidAlgebra (ZMod p) (∀ i : Fin s, ZMod (p ^ a i))
    have hpow_neg1 : ∀ m : ℕ, (-1 : A) ^ m = AddMonoidAlgebra.single 0 ((-1 : ZMod p) ^ m) := by
      intro m
      induction m with
      | zero => rw [pow_zero, pow_zero]; exact AddMonoidAlgebra.one_def.symm
      | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        have hneg1 : (-1 : A) = AddMonoidAlgebra.single 0 (-1 : ZMod p) := by
          rw [AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_neg]
        rw [hneg1, AddMonoidAlgebra.single_mul_single, add_zero]
    have hexp :
        ∏ j : Fin (1 + M), (AddMonoidAlgebra.single (U j) (1 : ZMod p) - 1) =
        ∑ E : Finset (Fin (1 + M)),
          AddMonoidAlgebra.single (∑ j ∈ E, U j) ((-1 : ZMod p) ^ (1 + M - E.card)) := by
      have hsub_add : ∀ j : Fin (1 + M),
          (AddMonoidAlgebra.single (U j) (1 : ZMod p) - 1 : A) =
          AddMonoidAlgebra.single (U j) (1 : ZMod p) + (-1) := fun j => sub_eq_add_neg _ _
      simp_rw [hsub_add]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun E _ => ?_
      have hcard_sdiff : (Finset.univ \ E).card = 1 + M - E.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_const, hcard_sdiff, prod_single_one, hpow_neg1,
          AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
    rw [hexp] at hprod0
    have hcoeff0 := congrArg (fun f : A => f.coeff 0) hprod0
    rw [addMonoidAlgebra_coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply] at hcoeff0
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hcoeff0
    rw [Finset.sum_eq_single (∅ : Finset (Fin (1 + M)))] at hcoeff0
    · simp only [Finset.sum_empty, ↓reduceIte, Finset.card_empty, Nat.sub_zero] at hcoeff0
      exact pow_ne_zero (1 + M) (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) hcoeff0
    · intro E _ hEne
      have hnz : ∑ j ∈ E, U j ≠ 0 := by
        intro hsum0
        have hmem : E ∈ zeroSets U := (mem_zeroSets U E).mpr
          ⟨Finset.ne_empty_iff_nonempty.mp hEne, hsum0⟩
        rw [hno] at hmem
        exact Finset.notMem_empty E hmem
      simp [hnz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · exact davenportStar_le_davenportConst H

/-- Exact Olson formula for `C_2^r`: `D(C_2^r) = r + 1`. -/
theorem davenportConst_elemAbelian_two (r : ℕ) :
    davenportConst (Fin r → ZMod 2) = r + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpg : IsPGroup 2 (Multiplicative (Fin r → ZMod 2)) := by
    intro x
    refine ⟨1, ?_⟩
    change (2 ^ 1) • (Multiplicative.toAdd x) = 0
    funext i
    rw [pow_one, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  rw [davenportConst_eq_davenportStar_of_isPGroup (p := 2) _ hpg,
      davenportStar_elemAbelian r 2]
  omega

/-- Abstract group-ring nilpotency transferred to ANY finite abelian `p`-group `H`:
any product of `D(H)` elements of the form `X^{v_j} - 1` vanishes in `F_p[H]`. -/
theorem groupRing_prod_sub_one_eq_zero {p : ℕ} [Fact p.Prime]
    {H : Type*} [AddCommGroup H] [Fintype H] (hH : IsPGroup p (Multiplicative H))
    {k : ℕ} (v : Fin k → H) (hk : davenportConst H - 1 < k) :
    ∏ j : Fin k, (AddMonoidAlgebra.single (v j) (1 : ZMod p) - 1) = 0 := by
  obtain ⟨s, a, _, hamono, ⟨iso⟩⟩ := exists_equiv_pi_zmod_primePow H hH
  have hpos : ∀ i : Fin s, 0 < p ^ a i := fun i => pow_pos (Fact.out : p.Prime).pos _
  have hdvd : ∀ i j : Fin s, i ≤ j → p ^ a i ∣ p ^ a j := fun i j hij =>
    Nat.pow_dvd_pow p (hamono i j hij)
  have hDH : davenportConst H = 1 + ∑ i : Fin s, (p ^ a i - 1) := by
    rw [davenportConst_eq_davenportStar_of_isPGroup H hH,
        davenportStar_eq_of_divChain (fun i => p ^ a i) hpos hdvd iso]
  have hlt : ∑ i : Fin s, (p ^ a i - 1) < k := by omega
  let mapIso : AddMonoidAlgebra (ZMod p) H →+*
      AddMonoidAlgebra (ZMod p) (∀ i : Fin s, ZMod (p ^ a i)) :=
    AddMonoidAlgebra.mapDomainRingHom (ZMod p) iso.toAddMonoidHom
  have hmap_inj : Function.Injective mapIso :=
    AddMonoidAlgebra.mapDomain_injective iso.injective
  apply hmap_inj
  rw [map_zero, map_prod]
  have hterm : ∀ j : Fin k, mapIso (AddMonoidAlgebra.single (v j) (1 : ZMod p) - 1) =
      AddMonoidAlgebra.single (iso (v j)) (1 : ZMod p) - 1 := by
    intro j
    rw [map_sub, map_one]
    simp [mapIso, AddMonoidAlgebra.mapDomainRingHom_apply]
  simp_rw [hterm]
  exact groupRing_prod_sub_one_eq_zero_pi a (iso ∘ v) hlt

/-- The Olson/PRT zero-sum indicator polynomial `F_H(z) = [X^0] ∏_{j=1}^N (1 + z_j (X^{v_j} - 1))`
expanded in the multilinear basis of `F_p[z_1, ..., z_N]`. -/
noncomputable def indicatorPoly (p : ℕ) {H : Type*} [AddCommGroup H] {N : ℕ} (v : Fin N → H) :
    MvPolynomial (Fin N) (ZMod p) :=
  ∑ E : Finset (Fin N),
    MvPolynomial.C ((∏ j ∈ E, (AddMonoidAlgebra.single (v j) (1 : ZMod p) - 1)).coeff (0 : H)) *
      ∏ j ∈ E, MvPolynomial.X j

/-- **Lemma 2.2 (`lem:indicator`)**: For every finite abelian `p`-group `H` and every indexed
sequence `v : Fin N → H`, `indicatorPoly p v` has total degree at most `D(H) - 1`, evaluates to
`1` at `0`, and represents the Boolean zero-sum indicator `1[∑_{j ∈ A} v_j = 0]` on `{0, 1}^N`. -/
theorem indicatorPoly_degree_le {p : ℕ} [Fact p.Prime]
    {H : Type*} [AddCommGroup H] [Fintype H] (hH : IsPGroup p (Multiplicative H))
    {N : ℕ} (v : Fin N → H) :
    (indicatorPoly p v).totalDegree ≤ davenportConst H - 1 := by
  classical
  unfold indicatorPoly
  refine MvPolynomial.totalDegree_finsetSum_le fun E _ => ?_
  by_cases hE : E.card ≤ davenportConst H - 1
  · calc (MvPolynomial.C ((∏ j ∈ E, (AddMonoidAlgebra.single (v j) (1 : ZMod p) - 1)).coeff 0) *
            ∏ j ∈ E, MvPolynomial.X j).totalDegree
        ≤ (MvPolynomial.C _).totalDegree +
            (∏ j ∈ E, (MvPolynomial.X j : MvPolynomial (Fin N) (ZMod p))).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + E.card := by
          rw [MvPolynomial.totalDegree_C]
          exact Nat.add_le_add_left (totalDegree_prod_X_le (ZMod p) E) 0
      _ ≤ davenportConst H - 1 := by omega
  · have hlt : davenportConst H - 1 < E.card := by omega
    let eE : Fin E.card ≃ {j : Fin N // j ∈ E} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
    have hprod_eq : ∏ j ∈ E, (AddMonoidAlgebra.single (v j) (1 : ZMod p) - 1) =
        ∏ i : Fin E.card, (AddMonoidAlgebra.single (v (eE i).1) (1 : ZMod p) - 1) := by
      rw [← Finset.prod_coe_sort E]
      exact (Fintype.prod_equiv eE _ _ (fun _ => rfl)).symm
    rw [hprod_eq, groupRing_prod_sub_one_eq_zero hH (fun i => v (eE i).1) hlt]
    simp

theorem indicatorPoly_eval_indVec (p : ℕ) {H : Type*} [AddCommGroup H]
    {N : ℕ} (v : Fin N → H) (A : Finset (Fin N)) :
    MvPolynomial.eval (indVec (ZMod p) A) (indicatorPoly p v) =
      by classical exact if ∑ j ∈ A, v j = 0 then 1 else 0 := by
  classical
  unfold indicatorPoly
  simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_prod_X_indVec, mul_ite, mul_one, mul_zero]
  have hsum_pow :
      (∑ E : Finset (Fin N), if E ⊆ A then
        (∏ j ∈ E, (AddMonoidAlgebra.single (v j) (1 : ZMod p) - 1)).coeff (0 : H) else 0) =
      (∑ E ∈ A.powerset, ∏ j ∈ E, (AddMonoidAlgebra.single (v j) (1 : ZMod p) - 1)).coeff (0 : H) := by
    rw [addMonoidAlgebra_coeff_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext E
    simp [Finset.mem_powerset]
  rw [hsum_pow]
  have hbin : ∑ E ∈ A.powerset, ∏ j ∈ E, (AddMonoidAlgebra.single (v j) (1 : ZMod p) - 1) =
      ∏ j ∈ A, AddMonoidAlgebra.single (v j) (1 : ZMod p) := by
    have h := Finset.prod_add (f := fun j => (AddMonoidAlgebra.single (v j) (1 : ZMod p) - 1 :
        AddMonoidAlgebra (ZMod p) H)) (g := fun _ => (1 : AddMonoidAlgebra (ZMod p) H)) A
    simp only [sub_add_cancel, Finset.prod_const_one, mul_one] at h
    exact h.symm
  rw [hbin, prod_single_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem indicatorPoly_eval_zero (p : ℕ) {H : Type*} [AddCommGroup H]
    {N : ℕ} (v : Fin N → H) :
    MvPolynomial.eval (0 : Fin N → ZMod p) (indicatorPoly p v) = 1 := by
  have h0 : (0 : Fin N → ZMod p) = indVec (ZMod p) (∅ : Finset (Fin N)) := by
    funext j; simp [indVec]
  rw [h0, indicatorPoly_eval_indVec]
  simp

end OlsonIndicator

section PRTTransfer

/-- **Pop-Rad-Turcas Transfer Principle** (for a single sequence): if the `Q`-projection of
`U : Fin N → Q × H` admits an `I_{s + D(H) - 1}`-identity over `F_p`, then `U` admits an
`I_s`-identity over `F_p`. -/
theorem hasIncidenceIdentity_prod_pgroup {p s : ℕ} [Fact p.Prime]
    {Q H : Type*} [AddCommGroup Q] [AddCommGroup H] [Fintype H]
    (hH : IsPGroup p (Multiplicative H)) {N : ℕ} (U : Fin N → Q × H)
    (hQ : HasIncidenceIdentity (ZMod p) (Prod.fst ∘ U) (s + (davenportConst H - 1))) :
    HasIncidenceIdentity (ZMod p) U s := by
  classical
  obtain ⟨c⟩ := hQ
  let F := indicatorPoly p (Prod.snd ∘ U)
  have hFdeg : F.totalDegree ≤ davenportConst H - 1 := indicatorPoly_degree_le hH (Prod.snd ∘ U)
  have hzero_prod : ∀ E : Finset (Fin N),
      E ∈ zeroSets U ↔ E ∈ zeroSets (Prod.fst ∘ U) ∧ ∑ j ∈ E, (U j).2 = 0 := by
    intro E
    simp only [mem_zeroSets, Function.comp_apply]
    constructor
    · rintro ⟨hne, hsum⟩
      have h1 : (∑ j ∈ E, U j).1 = 0 := by rw [hsum]; rfl
      have h2 : (∑ j ∈ E, U j).2 = 0 := by rw [hsum]; rfl
      rw [Prod.fst_sum] at h1
      rw [Prod.snd_sum] at h2
      exact ⟨⟨hne, h1⟩, h2⟩
    · rintro ⟨⟨hne, h1⟩, h2⟩
      refine ⟨hne, Prod.ext ?_ ?_⟩
      · rw [Prod.fst_sum]; exact h1
      · rw [Prod.snd_sum]; exact h2
  have hpoly : ∀ P : MvPolynomial (Fin N) (ZMod p), P.totalDegree ≤ s →
      ∑ E ∈ zeroSets U, c.coeff E * MvPolynomial.eval (indVec (ZMod p) E) P =
        MvPolynomial.eval 0 P := by
    intro P hPdeg
    have hFPdeg : (F * P).totalDegree ≤ s + (davenportConst H - 1) := by
      calc (F * P).totalDegree ≤ F.totalDegree + P.totalDegree := MvPolynomial.totalDegree_mul F P
        _ ≤ (davenportConst H - 1) + s := Nat.add_le_add hFdeg hPdeg
        _ = s + (davenportConst H - 1) := by omega
    have heval := c.eval_poly (F * P) hFPdeg
    rw [map_mul, indicatorPoly_eval_zero, one_mul] at heval
    rw [← heval]
    have hsum_eq :
        ∑ E ∈ zeroSets (Prod.fst ∘ U),
          c.coeff E * MvPolynomial.eval (indVec (ZMod p) E) (F * P) =
        ∑ E ∈ (zeroSets (Prod.fst ∘ U)).filter (fun E => ∑ j ∈ E, (U j).2 = 0),
          c.coeff E * MvPolynomial.eval (indVec (ZMod p) E) P := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun E _ => ?_
      rw [map_mul]
      change c.coeff E * (MvPolynomial.eval (indVec (ZMod p) E) (indicatorPoly p (Prod.snd ∘ U)) *
        MvPolynomial.eval (indVec (ZMod p) E) P) = _
      rw [indicatorPoly_eval_indVec]
      simp only [Function.comp_apply]
      split_ifs <;> ring
    rw [hsum_eq]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext E
    simp only [Finset.mem_filter, hzero_prod]
  have hpair := (incidenceIdentity_iff_eval_poly U c.coeff).mpr hpoly
  exact ⟨⟨c.coeff, hpair.1, hpair.2⟩⟩

/-- **Pop-Rad-Turcas Theorem A** over `F_p`: if every `L`-term sequence over `Q` admits an
`I_{D(H) - 1}`-identity over `F_p`, then `D(Q × H) ≤ L`. -/
theorem prt_transfer_davenport_le {p : ℕ} [Fact p.Prime]
    {Q H : Type*} [AddCommGroup Q] [Fintype Q] [AddCommGroup H] [Fintype H]
    (hH : IsPGroup p (Multiplicative H)) {L : ℕ} (hL : 1 ≤ L)
    (hQ : ∀ u : Fin L → Q, HasIncidenceIdentity (ZMod p) u (davenportConst H - 1)) :
    davenportConst (Q × H) ≤ L := by
  apply davenportConst_le_of_hasZeroSumSeq hL
  intro U
  have h0 : HasIncidenceIdentity (ZMod p) U 0 :=
    hasIncidenceIdentity_prod_pgroup (s := 0) hH U (by simpa using hQ (Prod.fst ∘ U))
  obtain ⟨c⟩ := h0
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h1 := c.sum_eq_one
  rw [hne, Finset.sum_empty] at h1
  exact zero_ne_one h1

/-- **Pop-Rad-Turcas Theorem A (integral version)**: if every `L`-term sequence over `Q` admits an
integral `I_{D(H) - 1}`-identity, then `D(Q × H) ≤ L` for every prime `p` and every finite
abelian `p`-group `H`. -/
theorem prt_transfer_int_davenport_le {p : ℕ} [Fact p.Prime]
    {Q H : Type*} [AddCommGroup Q] [Fintype Q] [AddCommGroup H] [Fintype H]
    (hH : IsPGroup p (Multiplicative H)) {L : ℕ} (hL : 1 ≤ L)
    (hQ : ∀ u : Fin L → Q, HasIncidenceIdentity ℤ u (davenportConst H - 1)) :
    davenportConst (Q × H) ≤ L :=
  prt_transfer_davenport_le hH hL fun u => (hQ u).ofInt

end PRTTransfer

end DavenportIncidence
