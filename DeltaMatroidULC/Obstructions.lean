module

public import DeltaMatroidULC.TheoremMain
public import DeltaMatroidULC.Examples
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace DeltaMatroidULC

open MvPolynomial Finsupp Matrix Finset

/-!
# Obstructions for Alternative Variable Placements (Theorem 2)

This module proves both parts of Theorem 2 (`thm:obstructions`):
1. Part (a) (`signedPoly_lorentzian_iff_cubeFace`): For `n ≥ 2`, the fully signed degree-`n`
   independent-set polynomial `F_D(z, w)` is Lorentzian (equivalently, its Hessian at every
   strictly positive point has exactly one positive eigenvalue) if and only if `D.feasible` is
   a face of the Boolean cube `{0, 1}^n`, plus the explicit `n = 2` witness `F = {∅, {0, 1}}`.
2. Part (b) (`obstruction10_theorem`): Explicit 10-element binary vector matroid over `ZMod 2`
   with columns `(1, 2, 4, 5, 8, 9, 14, 14, 15, 15)` whose independent sets form an enveloped
   delta-matroid `delta10` with `(a_0, ..., a_10) = (1, 20, 178, 922, 3044, 6602, 9470, 8878,
   5227, 1754, 256)`, exact trace counts `(111, 156, 182, 256)` on `A = {2..9}`, order-8
   derivative Hessian determinant `-12288 < 0` (failing Lorentzianity of `P_D`), and
   undifferentiated Hessian at `(1, 1, 1, 10^4, ..., 10^4)` failing `AtMostOnePosEig` via exact
   kernel certification of `2 h r - p d = -420765180347936221075035648659601431481738588632691699306474237408`.
-/

/-! ## Part (a): Exact Boolean Cube-Face Characterization of `F_D` -/

section SignedForm

variable {n : ℕ}

/-- Fully signed degree-`n` independent-set polynomial
`F_D(z, w) = ∑_{S indep} z^{n - |S|} ∏_{s ∈ S} w_s` on `Option (SignedElem n)`. -/
noncomputable def signedPoly (D : DeltaMatroid n) : MvPolynomial (Option (SignedElem n)) ℝ :=
  ∑ S ∈ (admissibleSets n).filter D.IsIndep,
    X (none : Option (SignedElem n)) ^ (n - S.card) * ∏ s ∈ S, X (some s)

/-- Monomial exponent corresponding to `z^{n - |S|} ∏_{s ∈ S} w_s` for an admissible set `S`. -/
noncomputable def signedExp (S : Finset (SignedElem n)) : Option (SignedElem n) →₀ ℕ :=
  Finsupp.single none (n - S.card) + ∑ s ∈ S, Finsupp.single (some s) 1

lemma signedExp_none (S : Finset (SignedElem n)) : signedExp (n := n) S none = n - S.card := by
  unfold signedExp
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, finsupp_sum_apply]
  have h0 : ∑ s ∈ S, (Finsupp.single (Option.some s) (1 : ℕ)) none = 0 := by
    refine Finset.sum_eq_zero fun s _ => by simp [Finsupp.single_eq_of_ne]
  rw [h0, add_zero]

lemma signedExp_some (S : Finset (SignedElem n)) (s : SignedElem n) :
    signedExp (n := n) S (some s) = if s ∈ S then 1 else 0 := by
  unfold signedExp
  simp only [Finsupp.add_apply,
    Finsupp.single_eq_of_ne (by simp : (Option.some s : Option (SignedElem n)) ≠ none),
    zero_add, finsupp_sum_apply, Finsupp.single_apply]
  by_cases hs : s ∈ S
  · rw [ite_eq_left_iff.mpr (fun h => absurd hs h), Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts]
    · intro h; exact absurd hs h
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hs)]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hts : t ≠ s := fun h => hs (h ▸ ht)
    simp [hts]

lemma signedExp_injective : Function.Injective (@signedExp n) := by
  intro S₁ S₂ h
  ext s
  have hs := congrFun (congrArg DFunLike.coe h) (some s)
  rw [signedExp_some, signedExp_some] at hs
  by_cases h1 : s ∈ S₁ <;> by_cases h2 : s ∈ S₂ <;> simp_all

lemma signedExp_monomial (S : Finset (SignedElem n)) :
    (X (none : Option (SignedElem n)) ^ (n - S.card) *
      ∏ s ∈ S, (X (some s) : MvPolynomial (Option (SignedElem n)) ℝ)) =
    monomial (signedExp (n := n) S) 1 := by
  have h1 : (X (none : Option (SignedElem n)) ^ (n - S.card) :
      MvPolynomial (Option (SignedElem n)) ℝ) = monomial (Finsupp.single none (n - S.card)) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have h2 : (∏ s ∈ S, (X (some s) : MvPolynomial (Option (SignedElem n)) ℝ)) =
      monomial (∑ s ∈ S, Finsupp.single (some s) 1) 1 := by
    refine Finset.induction_on S (by simp [MvPolynomial.monomial_zero']) fun s t hs ih => ?_
    rw [Finset.prod_insert hs, Finset.sum_insert hs, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]
  rw [h1, h2, MvPolynomial.monomial_mul_monomial, mul_one]
  rfl

lemma signedPoly_coeff_signedExp (D : DeltaMatroid n) {S : Finset (SignedElem n)} :
    (signedPoly D).coeff (signedExp (n := n) S) = if D.IsIndep S then 1 else 0 := by
  unfold signedPoly
  rw [MvPolynomial.coeff_sum]
  by_cases hS : D.IsIndep S
  · have hmem : S ∈ (admissibleSets n).filter D.IsIndep :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS.1⟩, hS⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hS h), Finset.sum_eq_single S]
    · rw [signedExp_monomial, MvPolynomial.coeff_monomial]; simp
    · intro T _ hTS
      rw [signedExp_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr (fun h => absurd (signedExp_injective h) hTS)]
    · intro h; exact absurd hmem h
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hS)]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTS : T ≠ S := fun h => hS (h ▸ (Finset.mem_filter.mp hT).2)
    rw [signedExp_monomial, MvPolynomial.coeff_monomial,
      ite_eq_right_iff.mpr (fun h => absurd (signedExp_injective h) hTS)]

lemma signedPoly_isHomogeneous (D : DeltaMatroid n) : (signedPoly D).IsHomogeneous n := by
  unfold signedPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun S hS => ?_
  rw [signedExp_monomial]
  refine MvPolynomial.isHomogeneous_monomial 1 ?_
  have hSadm : IsAdmissible S := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
  have hScard_le : S.card ≤ n := by
    rw [← card_pi_of_isAdmissible hSadm]
    simpa using Finset.card_le_univ (pi S)
  rw [degree_eq_sum, Fintype.sum_option, signedExp_none]
  simp_rw [signedExp_some]
  have hsum : (∑ s : SignedElem n, if s ∈ S then (1 : ℕ) else 0) = S.card := by simp
  rw [hsum]; omega

/-- A family `F ⊆ 2^{Fin n}` is a **face of the Boolean cube `{0, 1}^n`** if there exist
disjoint sets `posFix, negFix ⊆ Fin n` such that `F = {X | posFix ⊆ X ∧ Disjoint negFix X}`. -/
def IsCubeFace (F : Finset (Finset (Fin n))) : Prop :=
  ∃ posFix negFix : Finset (Fin n), Disjoint posFix negFix ∧
    F = Finset.univ.filter (fun X : Finset (Fin n) => posFix ⊆ X ∧ Disjoint negFix X)

/-- Allowed sign predicate `allow D s` iff `{s}` is independent in `D`. -/
def allowSign (D : DeltaMatroid n) (s : SignedElem n) : Prop :=
  ∃ X ∈ D.feasible, s ∈ fullTransversal X

instance (D : DeltaMatroid n) : DecidablePred (allowSign D) :=
  fun s => inferInstanceAs (Decidable (∃ X ∈ D.feasible, s ∈ fullTransversal X))

lemma isCubeFace_iff_indep_product (D : DeltaMatroid n) :
    IsCubeFace D.feasible ↔
      ∀ S : Finset (SignedElem n), IsAdmissible S → (∀ s ∈ S, allowSign D s) → D.IsIndep S := by
  constructor
  · rintro ⟨P, N, hPN, hF⟩ S hSadm hSallow
    -- Construct `X := P ∪ {i | (i, true) ∈ S}`.
    let X : Finset (Fin n) := P ∪ (S.filter (fun s => s.2 = true)).image Prod.fst
    have hX_feas : X ∈ D.feasible := by
      rw [hF, Finset.mem_filter]
      refine ⟨Finset.mem_univ X, Finset.subset_union_left, ?_⟩
      rw [Finset.disjoint_left]
      intro i hiN hiX
      rcases Finset.mem_union.mp hiX with hiP | hiS
      · exact Finset.disjoint_left.mp hPN hiP hiN
      · rcases Finset.mem_image.mp hiS with ⟨s, hs, rfl⟩
        rcases Finset.mem_filter.mp hs with ⟨hsS, hst⟩
        rcases hSallow s hsS with ⟨Y, hYF, hsY⟩
        rw [hF, Finset.mem_filter] at hYF
        have hmem := mem_fullTransversal.mp hsY
        have hs1Y : s.1 ∈ Y := by simpa [hst] using hmem
        exact Finset.disjoint_left.mp hYF.2.2 hiN hs1Y
    refine (D.isIndep_iff_exists_feasible S).mpr ⟨X, hX_feas, fun s hs => ?_⟩
    rw [mem_fullTransversal]
    rcases s with ⟨i, b⟩
    cases b
    · simp only [Bool.false_eq, decide_eq_false_iff_not, X, Finset.mem_union, not_or]
      constructor
      · intro hiP
        rcases hSallow (i, false) hs with ⟨Y, hYF, hY⟩
        rw [hF, Finset.mem_filter] at hYF
        have hiY : i ∈ Y := hYF.2.1 hiP
        have hmem := mem_fullTransversal.mp hY
        simp [hiY] at hmem
      · intro hiS
        rcases Finset.mem_image.mp hiS with ⟨⟨j, bj⟩, hjb, hji⟩
        dsimp only at hji; subst hji
        rcases Finset.mem_filter.mp hjb with ⟨hjbS, rfl⟩
        exact hSadm j ⟨hjbS, hs⟩
    · simp only [Bool.true_eq, decide_eq_true_eq, X, Finset.mem_union]
      exact Or.inr (Finset.mem_image.mpr ⟨(i, true), Finset.mem_filter.mpr ⟨hs, rfl⟩, rfl⟩)
  · intro hall
    let P : Finset (Fin n) := Finset.univ.filter (fun i => ¬ allowSign D (i, false))
    let N : Finset (Fin n) := Finset.univ.filter (fun i => ¬ allowSign D (i, true))
    refine ⟨P, N, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro i hiP hiN
      rcases D.nonempty with ⟨X, hX⟩
      by_cases hiX : i ∈ X
      · exact (Finset.mem_filter.mp hiN).2 ⟨X, hX, mem_fullTransversal.mpr (by simp [hiX])⟩
      · exact (Finset.mem_filter.mp hiP).2 ⟨X, hX, mem_fullTransversal.mpr (by simp [hiX])⟩
    · ext X
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hX
        refine ⟨fun i hiP => ?_, Finset.disjoint_left.mpr fun i hiN hiX => ?_⟩
        · by_contra hiX
          exact (Finset.mem_filter.mp hiP).2 ⟨X, hX, mem_fullTransversal.mpr (by simp [hiX])⟩
        · exact (Finset.mem_filter.mp hiN).2 ⟨X, hX, mem_fullTransversal.mpr (by simp [hiX])⟩
      · rintro ⟨hPX, hNX⟩
        have hallFT : ∀ s ∈ fullTransversal X, allowSign D s := by
          intro ⟨i, b⟩ hs
          rw [mem_fullTransversal] at hs
          dsimp only at hs
          by_cases hiX : i ∈ X
          · have hb : b = true := by simpa [hiX] using hs
            subst hb
            by_contra hnot
            exact Finset.disjoint_left.mp hNX (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩) hiX
          · have hb : b = false := by simpa [hiX] using hs
            subst hb
            by_contra hnot
            exact hiX (hPX (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩))
        have hind := hall (fullTransversal X) (isAdmissible_fullTransversal X) hallFT
        rcases (D.isIndep_iff_exists_feasible _).mp hind with ⟨Y, hY, hsub⟩
        have hXY : X = Y := by
          ext i
          have h1 : (i, decide (i ∈ X)) ∈ fullTransversal X := mem_fullTransversal.mpr rfl
          have h2 := mem_fullTransversal.mp (hsub h1)
          simpa using h2
        rwa [hXY]

/-- Linear factor `L_i = z + (if allow (i, true) then x_i else 0) + (if allow (i, false) then y_i else 0)`. -/
noncomputable def faceFactor (D : DeltaMatroid n) (i : Fin n) :
    MvPolynomial (Option (SignedElem n)) ℝ :=
  X none +
    (if allowSign D (i, true) then X (some (i, true)) else 0) +
    (if allowSign D (i, false) then X (some (i, false)) else 0)

lemma faceFactor_isHomogeneous (D : DeltaMatroid n) (i : Fin n) :
    (faceFactor D i).IsHomogeneous 1 := by
  unfold faceFactor
  refine ((MvPolynomial.isHomogeneous_X ℝ _).add ?_).add ?_
  · split_ifs
    · exact MvPolynomial.isHomogeneous_X ℝ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  · split_ifs
    · exact MvPolynomial.isHomogeneous_X ℝ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _

lemma signedPoly_eq_prod_of_isCubeFace {D : DeltaMatroid n} (hface : IsCubeFace D.feasible) :
    signedPoly D = ∏ i : Fin n, faceFactor D i := by
  have hall := (isCubeFace_iff_indep_product D).mp hface
  -- Expand `∏ i ∈ s, faceFactor D i` by induction on `s : Finset (Fin n)`!
  have hprod : ∀ s : Finset (Fin n),
      ∏ i ∈ s, faceFactor D i =
      ∑ S ∈ (admissibleSets n).filter (fun S => pi S ⊆ s ∧ ∀ a ∈ S, allowSign D a),
        X (none : Option (SignedElem n)) ^ (s.card - S.card) * ∏ a ∈ S, X (some a) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hfil : (admissibleSets n).filter
          (fun S => pi S ⊆ (∅ : Finset (Fin n)) ∧ ∀ a ∈ S, allowSign D a) = {∅} := by
        ext S
        simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.subset_empty, pi, Finset.image_eq_empty, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl, _⟩; rfl
        · rintro rfl; exact ⟨fun _ h => by simp at h, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
      rw [Finset.prod_empty, hfil, Finset.sum_singleton]
      simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, ih, Finset.card_insert_of_notMem hi]
      let Aset := (admissibleSets n).filter (fun S => pi S ⊆ s ∧ ∀ a ∈ S, allowSign D a)
      let Bset := (admissibleSets n).filter (fun S => pi S ⊆ insert i s ∧ ∀ a ∈ S, allowSign D a)
      -- Partition `Bset` into 3 disjoint parts depending on `S ∩ {(i, true), (i, false)}`:
      -- empty (`S ∈ Aset`), `{(i, true)}` (if allowed), `{(i, false)}` (if allowed).
      have hterm_none : (X (none : Option (SignedElem n)) : MvPolynomial (Option (SignedElem n)) ℝ) *
          (∑ S ∈ Aset, X none ^ (s.card - S.card) * ∏ a ∈ S, X (some a)) =
          ∑ S ∈ Bset.filter (fun S => i ∉ pi S), X none ^ (s.card + 1 - S.card) * ∏ a ∈ S, X (some a) := by
        rw [Finset.mul_sum]
        have hEq : Bset.filter (fun S => i ∉ pi S) = Aset := by
          ext S
          simp only [Aset, Bset, Finset.mem_filter]
          constructor
          · rintro ⟨⟨h1, h2, h3⟩, hni⟩
            refine ⟨h1, fun j hj => (Finset.mem_insert.mp (h2 hj)).resolve_left (fun h => hni (h ▸ hj)), h3⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨⟨h1, h2.trans (Finset.subset_insert i s), h3⟩, fun h => hi (h2 h)⟩
        rw [hEq]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hSadm : IsAdmissible S := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
        have hScard : S.card ≤ s.card := by
          rw [← card_pi_of_isAdmissible hSadm]
          exact Finset.card_le_card (Finset.mem_filter.mp hS).2.1
        have hsub : s.card + 1 - S.card = (s.card - S.card) + 1 := by omega
        rw [hsub, pow_succ']; ring
      have hterm_sign : ∀ (b : Bool),
          (if allowSign D (i, b) then X (some (i, b)) else (0 : MvPolynomial (Option (SignedElem n)) ℝ)) *
            (∑ S ∈ Aset, X none ^ (s.card - S.card) * ∏ a ∈ S, X (some a)) =
          ∑ S ∈ Bset.filter (fun S => (i, b) ∈ S), X none ^ (s.card + 1 - S.card) * ∏ a ∈ S, X (some a) := by
        intro b
        by_cases hall_b : allowSign D (i, b)
        · rw [ite_eq_left_iff.mpr (fun h => absurd hall_b h), Finset.mul_sum]
          refine Finset.sum_bij (fun S _ => insert (i, b) S) ?_ ?_ ?_ ?_
          · intro S hS
            rcases Finset.mem_filter.mp hS with ⟨hSadm, hSpi, hSall⟩
            have hadm : IsAdmissible S := (Finset.mem_filter.mp hSadm).2
            have hiS : i ∉ pi S := fun h => hi (hSpi h)
            have hadm' : IsAdmissible (insert (i, b) S) := by
              intro j ⟨ht, hf⟩
              rcases Finset.mem_insert.mp ht with h1 | htS
              · rcases Finset.mem_insert.mp hf with h2 | hfS
                · have := h1.trans h2.symm; simp at this
                · have hji : j = i := by simpa using congrArg Prod.fst h1
                  exact hiS (hji ▸ Finset.mem_image.mpr ⟨(j, false), hfS, rfl⟩)
              · rcases Finset.mem_insert.mp hf with h2 | hfS
                · have hji : j = i := by simpa using congrArg Prod.fst h2
                  exact hiS (hji ▸ Finset.mem_image.mpr ⟨(j, true), htS, rfl⟩)
                · exact hadm j ⟨htS, hfS⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadm'⟩, ?_, ?_⟩, Finset.mem_insert_self _ _⟩
            · rw [pi, Finset.image_insert]; exact Finset.insert_subset_insert i hSpi
            · intro a ha
              rcases Finset.mem_insert.mp ha with rfl | haS
              · exact hall_b
              · exact hSall a haS
          · intro S₁ hS₁ S₂ hS₂ heq
            have h1 : (i, b) ∉ S₁ := fun h => hi ((Finset.mem_filter.mp hS₁).2.1 (Finset.mem_image.mpr ⟨(i, b), h, rfl⟩))
            have h2 : (i, b) ∉ S₂ := fun h => hi ((Finset.mem_filter.mp hS₂).2.1 (Finset.mem_image.mpr ⟨(i, b), h, rfl⟩))
            have := congrArg (fun U => U.erase (i, b)) heq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
          · intro T hT
            rcases Finset.mem_filter.mp hT with ⟨hTB, hibT⟩
            rcases Finset.mem_filter.mp hTB with ⟨hTadm, hTpi, hTall⟩
            have hadm : IsAdmissible T := (Finset.mem_filter.mp hTadm).2
            let S := T.erase (i, b)
            have hSadm : IsAdmissible S := fun j ⟨ht, hf⟩ =>
              hadm j ⟨(Finset.mem_erase.mp ht).2, (Finset.mem_erase.mp hf).2⟩
            have hSpi : pi S ⊆ s := by
              intro j hj
              rcases Finset.mem_image.mp hj with ⟨a, haS, rfl⟩
              rcases Finset.mem_erase.mp haS with ⟨hab, haT⟩
              have hne : a.1 ≠ i := fun h => hab ((isAdmissible_iff_inj T).mp hadm a haT (i, b) hibT h)
              exact (Finset.mem_insert.mp (hTpi (Finset.mem_image.mpr ⟨a, haT, rfl⟩))).resolve_left hne
            refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSadm⟩,
              hSpi, fun a ha => hTall a (Finset.mem_erase.mp ha).2⟩, Finset.insert_erase hibT⟩
          · intro S hS
            have hnot : (i, b) ∉ S := fun h => hi ((Finset.mem_filter.mp hS).2.1 (Finset.mem_image.mpr ⟨(i, b), h, rfl⟩))
            rw [Finset.card_insert_of_notMem hnot, Finset.prod_insert hnot]
            have hsub : s.card + 1 - (S.card + 1) = s.card - S.card := by omega
            rw [hsub]; ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hall_b), zero_mul]
          symm
          refine Finset.sum_eq_zero fun S hS => ?_
          exfalso
          rcases Finset.mem_filter.mp hS with ⟨hSB, hibS⟩
          exact hall_b ((Finset.mem_filter.mp hSB).2.2 (i, b) hibS)
      -- Combine the three disjoint pieces!
      have hBpart : Bset = Bset.filter (fun S => i ∉ pi S) ∪
          Bset.filter (fun S => (i, true) ∈ S) ∪ Bset.filter (fun S => (i, false) ∈ S) := by
        ext S
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hS
          by_cases h1 : i ∈ pi S
          · rcases Finset.mem_image.mp h1 with ⟨⟨j, bj⟩, hjb, rfl⟩
            cases bj
            · exact Or.inr ⟨hS, hjb⟩
            · exact Or.inl (Or.inr ⟨hS, hjb⟩)
          · exact Or.inl (Or.inl ⟨hS, h1⟩)
        · rintro ((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
      have hd1 : Disjoint (Bset.filter (fun S => i ∉ pi S)) (Bset.filter (fun S => (i, true) ∈ S)) := by
        rw [Finset.disjoint_left]; intro S h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_image.mpr ⟨(i, true), (Finset.mem_filter.mp h2).2, rfl⟩)
      have hd2 : Disjoint (Bset.filter (fun S => i ∉ pi S) ∪ Bset.filter (fun S => (i, true) ∈ S))
          (Bset.filter (fun S => (i, false) ∈ S)) := by
        rw [Finset.disjoint_left]; intro S h1 h2
        rcases Finset.mem_union.mp h1 with h1a | h1b
        · exact (Finset.mem_filter.mp h1a).2 (Finset.mem_image.mpr ⟨(i, false), (Finset.mem_filter.mp h2).2, rfl⟩)
        · have hadm : IsAdmissible S := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1b).1).1).2
          exact hadm i ⟨(Finset.mem_filter.mp h1b).2, (Finset.mem_filter.mp h2).2⟩
      unfold faceFactor
      rw [add_mul, add_mul, hterm_none, hterm_sign true, hterm_sign false]
      rw [← Finset.sum_union hd1, ← Finset.sum_union hd2, ← hBpart]
  have hfinal := hprod Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hfinal
  rw [hfinal]
  unfold signedPoly
  congr 1
  ext S
  simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_univ]
  constructor
  · rintro ⟨hSadm, hSind⟩
    refine ⟨hSadm, fun s hs => ?_⟩
    rcases (D.isIndep_iff_exists_feasible S).mp hSind with ⟨X, hX, hsub⟩
    exact ⟨X, hX, hsub hs⟩
  · rintro ⟨hSadm, hSall⟩
    exact ⟨hSadm, hall S hSadm hSall⟩

/-- Self-contained proof that for a cube face `D`, `signedPoly D` is Lorentzian and its
undifferentiated Hessian at every `v > 0` has exactly one positive eigenvalue (for `n ≥ 2`). -/
theorem signedPoly_lorentzian_of_isCubeFace {D : DeltaMatroid n} (hface : IsCubeFace D.feasible) :
    IsLorentzian n (signedPoly D) ∧
    (2 ≤ n → ∀ v : Option (SignedElem n) → ℝ, (∀ a, 0 < v a) →
      ExactlyOnePosEig (hessianAt (signedPoly D) v)) := by
  have hall := (isCubeFace_iff_indep_product D).mp hface
  have hprod_eq := signedPoly_eq_prod_of_isCubeFace hface
  -- Helper: `pderiv` of `faceFactor D i`.
  have hpderiv_factor_none : ∀ i : Fin n, MvPolynomial.pderiv none (faceFactor D i) = 1 := by
    intro i; unfold faceFactor
    simp only [map_add, MvPolynomial.pderiv_X_self]
    split_ifs <;> simp
  have hpderiv_factor_some : ∀ (i : Fin n) (s : SignedElem n),
      MvPolynomial.pderiv (some s) (faceFactor D i) =
        if s.1 = i ∧ allowSign D s then 1 else 0 := by
    intro i ⟨j, b⟩
    unfold faceFactor
    simp only [map_add, MvPolynomial.pderiv_X_of_ne (by simp : (none : Option (SignedElem n)) ≠ some (j, b)),
      zero_add]
    by_cases hji : j = i
    · subst hji
      cases b
      · split_ifs with h1 h2 <;> simp_all
      · split_ifs with h1 h2 <;> simp_all
    · split_ifs with h1 h2 <;> simp_all [Ne.symm hji]
  -- Helper: Leibniz rule for `dirDeriv w (∏ i ∈ s, faceFactor D i)`.
  have hdir_factor : ∀ (w : Option (SignedElem n) → ℝ) (i : Fin n),
      dirDeriv w (faceFactor D i) = C (MvPolynomial.eval w (faceFactor D i)) := by
    intro w i
    unfold faceFactor dirDeriv
    have hX : ∀ a : Option (SignedElem n),
        ∑ idx : Option (SignedElem n), C (w idx) * MvPolynomial.pderiv idx (X a) = C (w a) := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro idx _ hne; rw [MvPolynomial.pderiv_X_of_ne hne.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hsplit : ∀ (p q : MvPolynomial (Option (SignedElem n)) ℝ),
        ∑ idx : Option (SignedElem n), C (w idx) * MvPolynomial.pderiv idx (p + q) =
        (∑ idx, C (w idx) * MvPolynomial.pderiv idx p) + (∑ idx, C (w idx) * MvPolynomial.pderiv idx q) := by
      intro p q; simp_rw [map_add, mul_add, Finset.sum_add_distrib]
    rw [hsplit, hsplit, hX none]
    simp only [map_add, eval_X]
    split_ifs
    · rw [hX, hX, eval_X, eval_X]
    · simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero, hX, eval_X]
    · simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero, hX, eval_X]
    · simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero]
  have hdir_prod : ∀ (w : Option (SignedElem n) → ℝ) (s : Finset (Fin n)),
      dirDeriv w (∏ i ∈ s, faceFactor D i) =
        ∑ i ∈ s, C (MvPolynomial.eval w (faceFactor D i)) * ∏ j ∈ s.erase i, faceFactor D j := by
    intro w s
    induction s using Finset.induction_on with
    | empty => simp [dirDeriv]
    | @insert a t ha ih =>
      have hleib : ∀ f g : MvPolynomial (Option (SignedElem n)) ℝ,
          dirDeriv w (f * g) = dirDeriv w f * g + f * dirDeriv w g := by
        intro f g
        simp only [dirDeriv, MvPolynomial.pderiv_mul, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [Finset.prod_insert ha, hleib, hdir_factor, ih, Finset.sum_insert ha,
        Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (fun h => ha (Finset.mem_erase.mp h).2)]
      ring
  have hdir2_prod : ∀ (w : Option (SignedElem n) → ℝ) (s : Finset (Fin n)),
      dirDeriv w (dirDeriv w (∏ i ∈ s, faceFactor D i)) =
        ∑ i ∈ s, ∑ j ∈ s.erase i,
          C (MvPolynomial.eval w (faceFactor D i) * MvPolynomial.eval w (faceFactor D j)) *
            ∏ k ∈ (s.erase i).erase j, faceFactor D k := by
    intro w s
    rw [hdir_prod]
    have hsum_dir : ∀ (t : Finset (Fin n)) (g : Fin n → MvPolynomial (Option (SignedElem n)) ℝ),
        dirDeriv w (∑ i ∈ t, g i) = ∑ i ∈ t, dirDeriv w (g i) := by
      intro t g
      induction t using Finset.induction_on with
      | empty => simp [dirDeriv_zero]
      | @insert a r ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dirDeriv_add, ih]
    rw [hsum_dir]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dirDeriv_C_mul, hdir_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring
  -- Part 1: M-convexity of `(signedPoly D).support`.
  have hMconv : MConvex (signedPoly D).support := by
    have hmem : ∀ α : Option (SignedElem n) →₀ ℕ,
        α ∈ (signedPoly D).support ↔ ∃ S : Finset (SignedElem n), α = signedExp (n := n) S ∧ D.IsIndep S := by
      intro α
      rw [MvPolynomial.mem_support_iff]
      constructor
      · intro hne
        -- Every term in `signedPoly D` is `monomial (signedExp S) 1` for an independent `S`.
        unfold signedPoly at hne
        rw [MvPolynomial.coeff_sum] at hne
        have hex : ∃ S ∈ (admissibleSets n).filter D.IsIndep,
            ((X (none : Option (SignedElem n)) ^ (n - S.card) *
              ∏ s ∈ S, X (some s) : MvPolynomial (Option (SignedElem n)) ℝ)).coeff α ≠ 0 := by
          by_contra hnone
          push Not at hnone
          exact hne (Finset.sum_eq_zero hnone)
        rcases hex with ⟨S, hS, hScoeff⟩
        rw [signedExp_monomial, MvPolynomial.coeff_monomial] at hScoeff
        have hEq : signedExp (n := n) S = α := by
          by_contra hne'; simp [hne'] at hScoeff
        exact ⟨S, hEq.symm, (Finset.mem_filter.mp hS).2⟩
      · rintro ⟨S, rfl, hSind⟩
        rw [signedPoly_coeff_signedExp, ite_eq_left_iff.mpr (fun h => absurd hSind h)]
        norm_num
    intro α hα β hβ u hu
    rcases (hmem α).mp hα with ⟨S, rfl, hSind⟩
    rcases (hmem β).mp hβ with ⟨T, rfl, hTind⟩
    have hSadm := hSind.1
    have hTadm := hTind.1
    have hSall : ∀ s ∈ S, allowSign D s := fun s hs => by
      rcases (D.isIndep_iff_exists_feasible S).mp hSind with ⟨X, hX, hsub⟩; exact ⟨X, hX, hsub hs⟩
    have hTall : ∀ t ∈ T, allowSign D t := fun t ht => by
      rcases (D.isIndep_iff_exists_feasible T).mp hTind with ⟨X, hX, hsub⟩; exact ⟨X, hX, hsub ht⟩
    have hScard_le : S.card ≤ n := by
      rw [← card_pi_of_isAdmissible hSadm]; simpa using Finset.card_le_univ (pi S)
    have hTcard_le : T.card ≤ n := by
      rw [← card_pi_of_isAdmissible hTadm]; simpa using Finset.card_le_univ (pi T)
    cases u with
    | none =>
      -- `n - T.card < n - S.card`, i.e., `S.card < T.card`, so `∃ t ∈ T` with `t.1 ∉ pi S`!
      rw [signedExp_none, signedExp_none] at hu
      have hlt : (pi S).card < (pi T).card := by
        rw [card_pi_of_isAdmissible hSadm, card_pi_of_isAdmissible hTadm]; omega
      have hne : (pi T \ pi S).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have := Finset.card_le_card hempty; omega
      rcases hne with ⟨i, hi⟩
      have hiT : i ∈ pi T := (Finset.mem_sdiff.mp hi).1
      have hiS : i ∉ pi S := (Finset.mem_sdiff.mp hi).2
      rcases Finset.mem_image.mp hiT with ⟨t, htT, rfl⟩
      have htS : t ∉ S := fun h => hiS (Finset.mem_image.mpr ⟨t, h, rfl⟩)
      have hSt_adm : IsAdmissible (insert t S) := by
        rw [isAdmissible_iff_inj] at hSadm ⊢
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · rcases Finset.mem_insert.mp hy with rfl | hyS
          · rfl
          · exact absurd (Finset.mem_image.mpr ⟨y, hyS, hxy.symm⟩) hiS
        · rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact absurd (Finset.mem_image.mpr ⟨x, hxS, hxy⟩) hiS
          · exact hSadm x hxS y hyS hxy
      have hSt_ind : D.IsIndep (insert t S) := hall _ hSt_adm fun a ha => by
        rcases Finset.mem_insert.mp ha with rfl | haS; exact hTall a htT; exact hSall a haS
      refine ⟨some t, by rw [signedExp_some, signedExp_some]; simp [htS, htT], (hmem _).mpr ?_⟩
      refine ⟨insert t S, ?_, hSt_ind⟩
      ext a
      cases a with
      | none =>
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, signedExp_none, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by simp : (none : Option (SignedElem n)) ≠ some t), add_zero,
          Finset.card_insert_of_notMem htS]
        omega
      | some s =>
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, signedExp_some,
          Finsupp.single_eq_of_ne (by simp : (some s : Option (SignedElem n)) ≠ none), tsub_zero]
        by_cases hst : s = t
        · subst hst; simp [htS]
        · simp [hst]
    | some s =>
      -- `s ∈ S \ T`!
      rw [signedExp_some, signedExp_some] at hu
      have hsS : s ∈ S := by by_contra h; simp [h] at hu
      have hsT : s ∉ T := by by_contra h; simp [hsS, h] at hu
      by_cases hflipT : s.flip ∈ T
      · -- `T` has `s.flip`, so swapping `s` for `s.flip` in `S` gives `insert s.flip (S.erase s)`!
        have hflipS : s.flip ∉ S := fun h =>
          hSadm s.1 (by
            rcases s with ⟨i, b⟩
            cases b
            · exact ⟨by simpa [SignedElem.flip] using h, hsS⟩
            · exact ⟨hsS, by simpa [SignedElem.flip] using h⟩)
        have hS'_adm : IsAdmissible (insert s.flip (S.erase s)) := by
          rw [isAdmissible_iff_inj] at hSadm ⊢
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · rcases Finset.mem_insert.mp hy with rfl | hyS
            · rfl
            · rcases Finset.mem_erase.mp hyS with ⟨hys, hyS'⟩
              exact absurd (hSadm y hyS' s hsS hxy.symm) hys
          · rcases Finset.mem_insert.mp hy with rfl | hyS
            · rcases Finset.mem_erase.mp hxS with ⟨hxs, hxS'⟩
              exact absurd (hSadm x hxS' s hsS hxy) hxs
            · exact hSadm x (Finset.mem_erase.mp hxS).2 y (Finset.mem_erase.mp hyS).2 hxy
        have hS'_ind : D.IsIndep (insert s.flip (S.erase s)) := hall _ hS'_adm fun a ha => by
          rcases Finset.mem_insert.mp ha with rfl | haS
          · exact hTall s.flip hflipT
          · exact hSall a (Finset.mem_erase.mp haS).2
        refine ⟨some s.flip, by rw [signedExp_some, signedExp_some]; simp [hflipS, hflipT], (hmem _).mpr ?_⟩
        refine ⟨insert s.flip (S.erase s), ?_, hS'_ind⟩
        ext a
        cases a with
        | none =>
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, signedExp_none,
            Finsupp.single_eq_of_ne (by simp : (none : Option (SignedElem n)) ≠ some s),
            Finsupp.single_eq_of_ne (by simp : (none : Option (SignedElem n)) ≠ some s.flip),
            tsub_zero, add_zero, Finset.card_insert_of_notMem (fun h => hflipS (Finset.mem_erase.mp h).2),
            Finset.card_erase_add_one hsS]
        | some r =>
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, signedExp_some]
          by_cases hrs : r = s
          · subst hrs; simp [hsS, SignedElem.flip_ne r |>.symm]
          · by_cases hrf : r = s.flip
            · subst hrf; simp [hflipS, hrs]
            · simp [hrs, hrf, Finset.mem_erase]
      · -- `s.1 ∉ pi T`! Either `n - S.card < n - T.card` (swap `some s` with `none`),
        -- OR `T.card ≥ S.card` so `∃ i ∈ pi T \ pi S` and we swap `some s` with `some t`!
        by_cases hcard : T.card < S.card
        · -- Swap `some s` with `none` (gives `S.erase s`)!
          have hS'_adm : IsAdmissible (S.erase s) := fun j ⟨h1, h2⟩ =>
            hSadm j ⟨(Finset.mem_erase.mp h1).2, (Finset.mem_erase.mp h2).2⟩
          have hS'_ind : D.IsIndep (S.erase s) := hall _ hS'_adm fun a ha =>
            hSall a (Finset.mem_erase.mp ha).2
          refine ⟨none, by rw [signedExp_none, signedExp_none]; omega, (hmem _).mpr ?_⟩
          refine ⟨S.erase s, ?_, hS'_ind⟩
          ext a
          cases a with
          | none =>
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, signedExp_none,
              Finsupp.single_eq_of_ne (by simp : (none : Option (SignedElem n)) ≠ some s),
              Finsupp.single_eq_same, tsub_zero, Finset.card_erase_of_mem hsS]
            have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨s, hsS⟩
            omega
          | some r =>
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, signedExp_some,
              Finsupp.single_eq_of_ne (by simp : (some r : Option (SignedElem n)) ≠ none), add_zero]
            by_cases hrs : r = s
            · subst hrs; simp [hsS]
            · simp [hrs, Finset.mem_erase]
        · -- `S.card ≤ T.card` and `s.1 ∈ pi S \ pi T`, so `pi T \ pi S` is nonempty!
          have hs1_notT : s.1 ∉ pi T := by
            intro h
            rcases Finset.mem_image.mp h with ⟨t, htT, ht1⟩
            rcases s with ⟨i, bs⟩
            rcases t with ⟨j, bt⟩
            dsimp only at ht1; subst ht1
            cases bs <;> cases bt
            · exact hsT htT
            · exact hflipT htT
            · exact hflipT htT
            · exact hsT htT
          have hne : (pi T \ pi S).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
            have hsub : insert s.1 (pi T) ⊆ pi S := Finset.insert_subset_iff.mpr
              ⟨Finset.mem_image.mpr ⟨s, hsS, rfl⟩, hempty⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hs1_notT, card_pi_of_isAdmissible hSadm,
              card_pi_of_isAdmissible hTadm] at hc
            omega
          rcases hne with ⟨j, hj⟩
          have hjT : j ∈ pi T := (Finset.mem_sdiff.mp hj).1
          have hjS : j ∉ pi S := (Finset.mem_sdiff.mp hj).2
          rcases Finset.mem_image.mp hjT with ⟨t, htT, rfl⟩
          have htS : t ∉ S := fun h => hjS (Finset.mem_image.mpr ⟨t, h, rfl⟩)
          have hts : t ≠ s := fun h => htS (h ▸ hsS)
          have hS'_adm : IsAdmissible (insert t (S.erase s)) := by
            rw [isAdmissible_iff_inj] at hSadm ⊢
            intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hxS
            · rcases Finset.mem_insert.mp hy with rfl | hyS
              · rfl
              · exact absurd (Finset.mem_image.mpr ⟨y, (Finset.mem_erase.mp hyS).2, hxy.symm⟩) hjS
            · rcases Finset.mem_insert.mp hy with rfl | hyS
              · exact absurd (Finset.mem_image.mpr ⟨x, (Finset.mem_erase.mp hxS).2, hxy⟩) hjS
              · exact hSadm x (Finset.mem_erase.mp hxS).2 y (Finset.mem_erase.mp hyS).2 hxy
          have hS'_ind : D.IsIndep (insert t (S.erase s)) := hall _ hS'_adm fun a ha => by
            rcases Finset.mem_insert.mp ha with rfl | haS
            · exact hTall a htT
            · exact hSall a (Finset.mem_erase.mp haS).2
          refine ⟨some t, by rw [signedExp_some, signedExp_some]; simp [htS, htT], (hmem _).mpr ?_⟩
          refine ⟨insert t (S.erase s), ?_, hS'_ind⟩
          ext a
          cases a with
          | none =>
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, signedExp_none,
              Finsupp.single_eq_of_ne (by simp : (none : Option (SignedElem n)) ≠ some s),
              Finsupp.single_eq_of_ne (by simp : (none : Option (SignedElem n)) ≠ some t),
              tsub_zero, add_zero, Finset.card_insert_of_notMem (fun h => htS (Finset.mem_erase.mp h).2),
              Finset.card_erase_add_one hsS]
          | some r =>
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, signedExp_some]
            by_cases hrs : r = s
            · subst hrs; simp [hsS, hts.symm]
            · by_cases hrt : r = t
              · subst hrt; simp [htS, hrs]
              · simp [hrs, hrt, Finset.mem_erase]
  -- Part 2: Every order-`(n - 2)` coordinate derivative of `∏ i, faceFactor D i` is either `0`
  -- or `(m - 2)! / 2 * ((∑_{i ∈ T} L_i)² - ∑_{i ∈ T} L_i²)`!
  have hpderiv_some_prod : ∀ (s : Finset (Fin n)) (a : SignedElem n),
      MvPolynomial.pderiv (some a) (∏ i ∈ s, faceFactor D i) =
        if a.1 ∈ s ∧ allowSign D a then ∏ j ∈ s.erase a.1, faceFactor D j else 0 := by
    intro s a
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, MvPolynomial.pderiv_mul, hpderiv_factor_some, ih]
      by_cases hai : a.1 = i
      · subst hai
        have hnot : a.1 ∉ t := hi
        by_cases hall_a : allowSign D a
        · simp [hnot, hall_a, Finset.erase_insert hi]
        · simp [hnot, hall_a]
      · by_cases hat : a.1 ∈ t
        · by_cases hall_a : allowSign D a
          · simp [hai, hat, hall_a, Finset.erase_insert_of_ne (Ne.symm hai),
              Finset.prod_insert (fun h => hi (Finset.mem_erase.mp h).2)]
          · simp [hai, hat, hall_a]
        · simp [hai, hat]
  have hpderiv_none_prod : ∀ (s : Finset (Fin n)),
      MvPolynomial.pderiv none (∏ i ∈ s, faceFactor D i) =
        ∑ i ∈ s, ∏ j ∈ s.erase i, faceFactor D j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, MvPolynomial.pderiv_mul, hpderiv_factor_none, one_mul, ih,
        Finset.sum_insert hi, Finset.erase_insert hi, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [Finset.erase_insert_of_ne hji.symm, Finset.prod_insert (fun h => hi (Finset.mem_erase.mp h).2)]
  -- Helper: `(pderiv none)^[k] (∏ i ∈ s, L_i)` equals a constant multiple of `e_{s.card - k}(L_i)`.
  -- Specifically for `k = s.card - 2` (`2 ≤ s.card`), it equals `(k! / 2) * ((∑ L_i)² - ∑ L_i²)`?
  -- Even simpler: prove by induction on `k` that for EVERY `s` with `k + 2 ≤ s.card`,
  -- `(pderivLin none ^ k) (∏ i ∈ s, faceFactor D i) =
  --   C (k.factorial : ℝ) * ∑ U ∈ s.powersetCard (s.card - k), ∏ i ∈ U, faceFactor D i`!
  have hpderiv_none_pow_prod : ∀ (k : ℕ) (s : Finset (Fin n)), k ≤ s.card →
      ((pderivLin (none : Option (SignedElem n))) ^ k) (∏ i ∈ s, faceFactor D i) =
        C (k.factorial : ℝ) * ∑ U ∈ s.powersetCard (s.card - k), ∏ i ∈ U, faceFactor D i := by
    intro k
    induction k with
    | zero =>
      intro s _
      have hpow : s.powersetCard s.card = {s} := by
        ext U; simp only [Finset.mem_powersetCard, Finset.mem_singleton]
        exact ⟨fun ⟨hUs, hUc⟩ => Finset.eq_of_subset_of_card_le hUs hUc.ge,
          fun h => by subst h; exact ⟨Finset.Subset.refl _, rfl⟩⟩
      simp [hpow]
    | succ k ih =>
      intro s hk
      have hpow : (pderivLin (none : Option (SignedElem n))) ^ (k + 1) =
          pderivLin none * (pderivLin none) ^ k := pow_succ' _ k
      rw [hpow, mul_apply_eq_comp, ih s (by omega), pderivLin_apply, MvPolynomial.pderiv_C_mul,
        map_sum]
      simp_rw [hpderiv_none_prod]
      -- Double-count pairs `(U, i)` with `U ∈ powersetCard (s.card - k) s`, `i ∈ U`:
      -- each `V = U.erase i ∈ powersetCard (s.card - (k + 1)) s` appears `|s \ V| = k + 1` times!
      have hdouble :
          ∑ U ∈ s.powersetCard (s.card - k), ∑ i ∈ U, ∏ j ∈ U.erase i, faceFactor D j =
          C ((k + 1 : ℕ) : ℝ) *
            ∑ V ∈ s.powersetCard (s.card - (k + 1)), ∏ j ∈ V, faceFactor D j := by
        have hstep : ∀ V ∈ s.powersetCard (s.card - (k + 1)),
            ∑ i ∈ s \ V, (∏ j ∈ V, faceFactor D j) =
              C ((k + 1 : ℕ) : ℝ) * (∏ j ∈ V, faceFactor D j) := by
          intro V hV
          rcases Finset.mem_powersetCard.mp hV with ⟨hVs, hVc⟩
          have hcard : (s \ V).card = k + 1 := by
            have := Finset.card_sdiff_add_card_eq_card hVs; omega
          rw [Finset.sum_const, hcard, nsmul_eq_mul, map_natCast]
        rw [Finset.mul_sum, ← Finset.sum_congr rfl hstep]
        -- Bijection between `{(U, i) | U ∈ powersetCard (|s|-k) s, i ∈ U}` and `{(V, i) | V ∈ powersetCard (|s|-k-1) s, i ∈ s \ V}`!
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨U, i⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
          rcases hp with ⟨⟨hUs, hUc⟩, hiU⟩
          refine ⟨⟨(Finset.erase_subset i U).trans hUs, ?_⟩, hUs hiU, Finset.notMem_erase i U⟩
          rw [Finset.card_erase_of_mem hiU, hUc]; omega
        · intro ⟨U₁, i₁⟩ hp₁ ⟨U₂, i₂⟩ hp₂ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨hU, rfl⟩
          have hi1 : i₁ ∈ U₁ := (Finset.mem_sigma.mp hp₁).2
          have hi2 : i₁ ∈ U₂ := (Finset.mem_sigma.mp hp₂).2
          have h12 : U₁ = U₂ := by rw [← Finset.insert_erase hi1, hU, Finset.insert_erase hi2]
          subst h12; rfl
        · intro ⟨V, i⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp
          rcases hp with ⟨⟨hVs, hVc⟩, his, hiV⟩
          refine ⟨⟨insert i V, i⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
            refine ⟨⟨Finset.insert_subset_iff.mpr ⟨his, hVs⟩, ?_⟩, Finset.mem_insert_self i V⟩
            rw [Finset.card_insert_of_notMem hiV, hVc]; omega
          · simp [Finset.erase_insert hiV]
        · intro ⟨U, i⟩ _; rfl
      rw [hdouble, ← mul_assoc, ← map_mul, Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ)]
  -- Deduce `AtMostOnePosEig` of `quadHessian (∑ U ∈ T.powersetCard 2, ∏ i ∈ U, faceFactor D i)`!
  have hquad_e2 : ∀ (T : Finset (Fin n)),
      AtMostOnePosEig (quadHessian (∑ U ∈ T.powersetCard 2, ∏ i ∈ U, faceFactor D i)) := by
    intro T
    let Q := ∑ U ∈ T.powersetCard 2, ∏ i ∈ U, faceFactor D i
    have hQ_hom : Q.IsHomogeneous 2 := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun U hU => ?_
      have hUc := (Finset.mem_powersetCard.mp hU).2
      have hprod_hom : ∀ (S : Finset (Fin n)), (∏ i ∈ S, faceFactor D i).IsHomogeneous S.card := by
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using MvPolynomial.isHomogeneous_C (Option (SignedElem n)) (1 : ℝ)
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
          exact (faceFactor_isHomogeneous D a).mul ih
      exact hUc ▸ hprod_hom U
    -- Algebraic identity: `2 * eval v Q = (∑ i ∈ T, eval v (L i))² - ∑ i ∈ T, (eval v (L i))²`!
    have h2Q : ∀ v : Option (SignedElem n) → ℝ,
        2 * MvPolynomial.eval v Q =
          (∑ i ∈ T, MvPolynomial.eval v (faceFactor D i)) ^ 2 -
          ∑ i ∈ T, (MvPolynomial.eval v (faceFactor D i)) ^ 2 := by
      intro v
      let f : Fin n → ℝ := fun i => MvPolynomial.eval v (faceFactor D i)
      have hsq : (∑ i ∈ T, f i) ^ 2 - ∑ i ∈ T, (f i) ^ 2 =
          ∑ i ∈ T, ∑ j ∈ T.erase i, f i * f j := by
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.add_sum_erase T (fun j => f i * f j) hi]
        ring
      rw [hsq]
      have hQval : MvPolynomial.eval v Q = ∑ U ∈ T.powersetCard 2, ∏ i ∈ U, f i := by
        simp [Q, f, map_sum, map_prod]
      rw [hQval]
      -- Each unordered pair `{i, j} ∈ T.powersetCard 2` corresponds to the two ordered pairs `(i, j)` and `(j, i)`.
      have hpair : ∑ i ∈ T, ∑ j ∈ T.erase i, f i * f j =
          2 * ∑ U ∈ T.powersetCard 2, ∏ i ∈ U, f i := by
        have hstep : ∀ U ∈ T.powersetCard 2,
            2 * ∏ i ∈ U, f i = ∑ i ∈ U, ∑ j ∈ U.erase i, f i * f j := by
          intro U hU
          rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hU).2 with ⟨a, b, hab, rfl⟩
          rw [Finset.prod_pair hab, Finset.sum_pair hab]
          have h1 : ({a, b} : Finset (Fin n)).erase a = {b} := by
            ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hxa, rfl | rfl⟩; exact absurd rfl hxa; rfl
            · rintro rfl; exact ⟨hab.symm, Or.inr rfl⟩
          have h2 : ({a, b} : Finset (Fin n)).erase b = {a} := by
            ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hxb, rfl | rfl⟩; rfl; exact absurd rfl hxb
            · rintro rfl; exact ⟨hab, Or.inl rfl⟩
          rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton]
          ring
        rw [Finset.mul_sum, Finset.sum_congr rfl hstep]
        -- Bijection between `{(i, j) | i ∈ T, j ∈ T.erase i}` and `{(U, (i, j)) | U ∈ T.powersetCard 2, i ∈ U, j ∈ U.erase i}`!
        rw [Finset.sum_sigma']
        have hRHS : (∑ U ∈ T.powersetCard 2, ∑ i ∈ U, ∑ j ∈ U.erase i, f i * f j) =
            ∑ q ∈ (T.powersetCard 2).sigma (fun U => U.sigma (fun i => U.erase i)), f q.2.1 * f q.2.2 := by
          simp_rw [Finset.sum_sigma']
        rw [hRHS]
        refine Finset.sum_bij (fun p _ => ⟨({p.1, p.2} : Finset (Fin n)), ⟨p.1, p.2⟩⟩) ?_ ?_ ?_ ?_
        · intro ⟨i, j⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_erase] at hp
          rcases hp with ⟨hiT, hji, hjT⟩
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_erase]
          refine ⟨⟨?_, Finset.card_pair hji.symm⟩, Finset.mem_insert_self _ _, hji,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hiT
          · rw [Finset.mem_singleton.mp hx']; exact hjT
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
          have h2 := (Sigma.mk.inj_iff.mp heq).2
          rw [heq_eq_eq] at h2
          exact h2
        · intro ⟨U, ⟨i, j⟩⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_erase] at hp
          rcases hp with ⟨⟨hUT, hUc⟩, hiU, hji, hjU⟩
          have hUeq : ({i, j} : Finset (Fin n)) = U := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hiU
              · rw [Finset.mem_singleton.mp hx']; exact hjU
            · rw [Finset.card_pair hji.symm, hUc]
          refine ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hUT hiU, Finset.mem_erase.mpr ⟨hji, hUT hjU⟩⟩, ?_⟩
          simp [hUeq]
        · intro _ _; rfl
      exact hpair.symm
    -- Now apply `atMostOnePosEig_iff_hyperplane` with `r` = coefficient vector of `∑ i ∈ T, faceFactor D i`!
    rw [atMostOnePosEig_iff_hyperplane]
    let r : Option (SignedElem n) → ℝ := fun a => (∑ i ∈ T, faceFactor D i).coeff (Finsupp.single a 1)
    have hr_dot : ∀ v : Option (SignedElem n) → ℝ,
        dotProduct r v = ∑ i ∈ T, MvPolynomial.eval v (faceFactor D i) := by
      intro v
      have hlin : ∀ (i : Fin n),
          MvPolynomial.eval v (faceFactor D i) =
          ∑ a : Option (SignedElem n), (faceFactor D i).coeff (Finsupp.single a 1) * v a := by
        intro i
        have hcoeff_add : ∀ (p q : MvPolynomial (Option (SignedElem n)) ℝ) (m : Option (SignedElem n) →₀ ℕ),
            (p + q).coeff m = p.coeff m + q.coeff m := fun p q m => by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        unfold faceFactor
        simp only [map_add, MvPolynomial.eval_X, hcoeff_add, add_mul, Finset.sum_add_distrib,
          MvPolynomial.coeff_X]
        have hsingle : ∀ b : Option (SignedElem n),
            ∑ a : Option (SignedElem n), (if Finsupp.single b 1 = Finsupp.single a 1 then (1 : ℝ) else 0) * v a = v b := by
          intro b
          rw [Finset.sum_eq_single b]
          · simp
          · intro a _ hab
            have hne : Finsupp.single b (1 : ℕ) ≠ Finsupp.single a 1 := fun h =>
              hab ((Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h).symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ b) h
        rw [hsingle none]
        refine congrArg₂ (· + ·) (congrArg (v none + ·) ?_) ?_
        · split_ifs
          · rw [MvPolynomial.eval_X]; simp only [MvPolynomial.coeff_X]; exact (hsingle _).symm
          · simp
        · split_ifs
          · rw [MvPolynomial.eval_X]; simp only [MvPolynomial.coeff_X]; exact (hsingle _).symm
          · simp
      simp_rw [hlin]
      rw [Finset.sum_comm]
      simp only [dotProduct, r, MvPolynomial.coeff_sum, Finset.sum_mul]
    refine ⟨quadHessian_isHermitian Q, r, fun v hv => ?_⟩
    rw [quadForm_quadHessian_self hQ_hom v, h2Q v, ← hr_dot v, hv]
    have hnn : 0 ≤ ∑ i ∈ T, (MvPolynomial.eval v (faceFactor D i)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  -- Assemble Part 1 (`IsLorentzian`) and Part 2 (`ExactlyOnePosEig` of `hessianAt`)!
  constructor
  · refine ⟨signedPoly_isHomogeneous D, ?_, hMconv, ?_⟩
    · intro α
      unfold signedPoly
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_nonneg fun S _ => ?_
      rw [signedExp_monomial, MvPolynomial.coeff_monomial]
      split_ifs <;> norm_num
    · intro hn2 γ hγ
      rw [hprod_eq]
      -- Separate `γ` into `none` part (`γ none`) and `some` part (`γ' := γ - single none (γ none)`).
      let γ_some : Option (SignedElem n) →₀ ℕ := γ - Finsupp.single none (γ none)
      have hγ_split : γ = Finsupp.single none (γ none) + γ_some := by
        ext a; cases a <;> simp [γ_some]
      rw [hγ_split, pderivMulti_add]
      -- Compute `pderivMulti γ_some (∏ i, faceFactor D i)`: either `0`, or `∏ i ∈ T, faceFactor D i`
      -- where `T.card = n - γ_some.degree`!
      have hsome_res : ∀ (δ : Option (SignedElem n) →₀ ℕ) (s : Finset (Fin n)),
          δ none = 0 →
          pderivMulti δ (∏ i ∈ s, faceFactor D i) = 0 ∨
          ∃ T ⊆ s, T.card + δ.degree = s.card ∧
            pderivMulti δ (∏ i ∈ s, faceFactor D i) = ∏ i ∈ T, faceFactor D i := by
        intro δ
        induction δ using Finsupp.induction with
        | zero =>
          intro s _; right; exact ⟨s, Finset.Subset.refl s, by simp, pderivMulti_zero _⟩
        | @single_add a k δ ha hk ih =>
          intro s hnone
          have ha_not_none : a ≠ none := by
            intro h; subst h; simp [Finsupp.notMem_support_iff.mp ha] at hnone; exact hk hnone
          rcases Option.ne_none_iff_exists'.mp ha_not_none with ⟨sa, rfl⟩
          have hδnone : δ none = 0 := by
            have := hnone; simp [Finsupp.single_eq_of_ne (by simp : (none : Option (SignedElem n)) ≠ some sa)] at this; exact this
          rw [pderivMulti_add]
          rcases ih s hδnone with h0 | ⟨T, hTs, hTc, hTeq⟩
          · left; rw [h0, pderivMulti_zero_poly]
          · rw [hTeq, pderivMulti, pderivMultiOp_single]
            by_cases hk1 : k = 1
            · subst hk1
              rw [pow_one, pderivLin_apply, hpderiv_some_prod]
              split_ifs with hcond
              · right
                refine ⟨T.erase sa.1, (Finset.erase_subset _ T).trans hTs, ?_, rfl⟩
                rw [degree_add', Finsupp.degree_single, Finset.card_erase_of_mem hcond.1]
                have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨sa.1, hcond.1⟩
                omega
              · left; rfl
            · -- `k ≥ 2`: differentiating twice by `some sa` gives `0`!
              left
              have hk2 : k = (k - 2) + 1 + 1 := by omega
              rw [hk2, pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp,
                pderivLin_apply, pderivLin_apply, hpderiv_some_prod]
              split_ifs with hcond
              · rw [hpderiv_some_prod]
                have hnot : sa.1 ∉ T.erase sa.1 := Finset.notMem_erase _ _
                simp [hnot]
              · simp
      have hγsome_none : γ_some none = 0 := by simp [γ_some]
      rcases hsome_res γ_some Finset.univ hγsome_none with h0 | ⟨T, _, hTc, hTeq⟩
      · rw [h0, pderivMulti_zero_poly, quadHessian_zero]
        exact atMostOnePosEig_zero
      · rw [hTeq, pderivMulti, pderivMultiOp_single]
        have hγ_deg : γ.degree = γ none + γ_some.degree := by
          conv_lhs => rw [hγ_split, degree_add', Finsupp.degree_single]
        have hTc' : T.card - γ none = 2 := by
          simp only [Finset.card_univ, Fintype.card_fin] at hTc; omega
        rw [hpderiv_none_pow_prod (γ none) T (by omega), hTc', quadHessian_C_mul]
        exact atMostOnePosEig_smul (hquad_e2 T) (Nat.cast_nonneg _)
  · -- Part 2: For `n ≥ 2` and `v > 0`, `ExactlyOnePosEig (hessianAt (signedPoly D) v)`!
    intro hn2 v hv
    rw [hprod_eq]
    have hL_pos : ∀ i : Fin n, 0 < MvPolynomial.eval v (faceFactor D i) := by
      intro i
      unfold faceFactor
      simp only [map_add, MvPolynomial.eval_X]
      have h1 : 0 ≤ MvPolynomial.eval v (if allowSign D (i, true) then X (some (i, true)) else 0) := by
        split_ifs
        · rw [MvPolynomial.eval_X]; exact (hv _).le
        · simp
      have h2 : 0 ≤ MvPolynomial.eval v (if allowSign D (i, false) then X (some (i, false)) else 0) := by
        split_ifs
        · rw [MvPolynomial.eval_X]; exact (hv _).le
        · simp
      linarith [hv none]
    have hF_pos : 0 < MvPolynomial.eval v (∏ i : Fin n, faceFactor D i) := by
      rw [map_prod]; exact Finset.prod_pos fun i _ => hL_pos i
    have hatMost : AtMostOnePosEig (hessianAt (∏ i : Fin n, faceFactor D i) v) := by
      rw [atMostOnePosEig_iff_hyperplane]
      let r : Option (SignedElem n) → ℝ := fun a =>
        ∑ i : Fin n, (MvPolynomial.eval v (faceFactor D i))⁻¹ *
          (faceFactor D i).coeff (Finsupp.single a 1)
      have hr_dot : ∀ w : Option (SignedElem n) → ℝ,
          dotProduct r w = ∑ i : Fin n, MvPolynomial.eval w (faceFactor D i) /
            MvPolynomial.eval v (faceFactor D i) := by
        intro w
        have hlin : ∀ i : Fin n, MvPolynomial.eval w (faceFactor D i) =
            ∑ a : Option (SignedElem n), (faceFactor D i).coeff (Finsupp.single a 1) * w a := by
          intro i
          have hcoeff_add : ∀ (p q : MvPolynomial (Option (SignedElem n)) ℝ) (m : Option (SignedElem n) →₀ ℕ),
              (p + q).coeff m = p.coeff m + q.coeff m := fun p q m => by
            rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          unfold faceFactor
          simp only [map_add, MvPolynomial.eval_X, hcoeff_add, add_mul, Finset.sum_add_distrib,
            MvPolynomial.coeff_X]
          have hsingle : ∀ b : Option (SignedElem n),
              ∑ a : Option (SignedElem n), (if Finsupp.single b 1 = Finsupp.single a 1 then (1 : ℝ) else 0) * w a = w b := by
            intro b
            rw [Finset.sum_eq_single b]
            · simp
            · intro a _ hab
              have hne : Finsupp.single b (1 : ℕ) ≠ Finsupp.single a 1 := fun h =>
                hab ((Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h).symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ b) h
          rw [hsingle none]
          refine congrArg₂ (· + ·) (congrArg (w none + ·) ?_) ?_
          · split_ifs
            · rw [MvPolynomial.eval_X]; simp only [MvPolynomial.coeff_X]; exact (hsingle _).symm
            · simp
          · split_ifs
            · rw [MvPolynomial.eval_X]; simp only [MvPolynomial.coeff_X]; exact (hsingle _).symm
            · simp
        simp_rw [div_eq_inv_mul, hlin, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [dotProduct, r, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
      refine ⟨hessianAt_isHermitian _ v, r, fun w hw => ?_⟩
      -- `wᵀ (hessianAt F v) w = eval v (dirDeriv w (dirDeriv w F))`!
      have hq_dir : dotProduct w ((hessianAt (∏ i : Fin n, faceFactor D i) v).mulVec w) =
          MvPolynomial.eval v (dirDeriv w (dirDeriv w (∏ i : Fin n, faceFactor D i))) := by
        simp only [dotProduct, Matrix.mulVec, hessianAt, Matrix.of_apply, dirDeriv,
          map_sum, map_mul, eval_C, MvPolynomial.pderiv_C_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hq_dir, hdir2_prod, map_sum]
      simp_rw [map_sum, map_mul, eval_C, map_prod]
      -- Factor out `F(v) = ∏ k, eval v (faceFactor D k)`!
      have hfact : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)).erase i,
          MvPolynomial.eval w (faceFactor D i) * MvPolynomial.eval w (faceFactor D j) *
            ∏ k ∈ (Finset.univ.erase i).erase j, MvPolynomial.eval v (faceFactor D k) =
          (∏ k : Fin n, MvPolynomial.eval v (faceFactor D k)) *
            ((MvPolynomial.eval w (faceFactor D i) / MvPolynomial.eval v (faceFactor D i)) *
              (MvPolynomial.eval w (faceFactor D j) / MvPolynomial.eval v (faceFactor D j))) := by
        intro i _ j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hp1 : ∏ k : Fin n, MvPolynomial.eval v (faceFactor D k) =
            MvPolynomial.eval v (faceFactor D i) *
              (MvPolynomial.eval v (faceFactor D j) *
                ∏ k ∈ (Finset.univ.erase i).erase j, MvPolynomial.eval v (faceFactor D k)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj]
        rw [hp1]
        have hi_ne : MvPolynomial.eval v (faceFactor D i) ≠ 0 := (hL_pos i).ne'
        have hj_ne : MvPolynomial.eval v (faceFactor D j) ≠ 0 := (hL_pos j).ne'
        field_simp [hi_ne, hj_ne]
      have hsum_eq :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            MvPolynomial.eval w (faceFactor D i) * MvPolynomial.eval w (faceFactor D j) *
              ∏ k ∈ (Finset.univ.erase i).erase j, MvPolynomial.eval v (faceFactor D k) =
          (∏ k : Fin n, MvPolynomial.eval v (faceFactor D k)) *
            ((∑ i : Fin n, MvPolynomial.eval w (faceFactor D i) / MvPolynomial.eval v (faceFactor D i)) ^ 2 -
              ∑ i : Fin n, (MvPolynomial.eval w (faceFactor D i) / MvPolynomial.eval v (faceFactor D i)) ^ 2) := by
        have hsq : ∀ g : Fin n → ℝ,
            (∑ i : Fin n, g i) ^ 2 - ∑ i : Fin n, (g i) ^ 2 =
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i * g j := by
          intro g
          rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.add_sum_erase Finset.univ (fun j => g i * g j) (Finset.mem_univ i)]
          ring
        rw [hsq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj => hfact i hi j hj
      rw [hsum_eq, ← hr_dot w, hw]
      have hprod_pos : 0 < ∏ k : Fin n, MvPolynomial.eval v (faceFactor D k) :=
        Finset.prod_pos fun i _ => hL_pos i
      have hsq_nn : 0 ≤ ∑ i : Fin n, (MvPolynomial.eval w (faceFactor D i) / MvPolynomial.eval v (faceFactor D i)) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith
    have hq_pos : 0 < dotProduct v ((hessianAt (∏ i : Fin n, faceFactor D i) v).mulVec v) := by
      have hhom : (∏ i : Fin n, faceFactor D i).IsHomogeneous n := hprod_eq ▸ signedPoly_isHomogeneous D
      rw [quadForm_hessianAt_self hhom hn2 v]
      have h1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h2 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      exact mul_pos (mul_pos h1 h2) hF_pos
    exact exactlyOnePosEig_of_atMostOne_of_pos hatMost hq_pos

/-- Converse direction of Theorem 2(a): if `D.feasible` is NOT a cube face, then `signedPoly D`
fails `IsLorentzian` AND there exists a strictly positive point `v > 0` where
`hessianAt (signedPoly D) v` fails `AtMostOnePosEig` (hence fails `ExactlyOnePosEig`). -/
theorem signedPoly_not_lorentzian_of_not_isCubeFace {D : DeltaMatroid n} (hnot : ¬ IsCubeFace D.feasible) :
    ¬ IsLorentzian n (signedPoly D) ∧
    ∃ v : Option (SignedElem n) → ℝ, (∀ a, 0 < v a) ∧ ¬ AtMostOnePosEig (hessianAt (signedPoly D) v) := by
  -- Find a minimal-cardinality non-independent admissible set `S` whose elements are all allowed!
  have hex_bad : ∃ S : Finset (SignedElem n), IsAdmissible S ∧ (∀ s ∈ S, allowSign D s) ∧ ¬ D.IsIndep S := by
    by_contra hnone
    push Not at hnone
    exact hnot ((isCubeFace_iff_indep_product D).mpr hnone)
  let badSets := (admissibleSets n).filter (fun S => (∀ s ∈ S, allowSign D s) ∧ ¬ D.IsIndep S)
  have hbad_ne : badSets.Nonempty := by
    rcases hex_bad with ⟨S, h1, h2, h3⟩
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ S, h1⟩, h2, h3⟩⟩
  have hmin := Finset.min'_mem (badSets.image Finset.card) (hbad_ne.image _)
  rcases Finset.mem_image.mp hmin with ⟨S, hSbad, hSmin⟩
  rcases Finset.mem_filter.mp hSbad with ⟨hSadm_m, hSall, hSnotInd⟩
  have hSadm : IsAdmissible S := (Finset.mem_filter.mp hSadm_m).2
  have hSmin_prop : ∀ S' ⊂ S, D.IsIndep S' := by
    intro S' hS'S
    by_contra hnot'
    have hS'adm : IsAdmissible S' := fun i ⟨h1, h2⟩ => hSadm i ⟨hS'S.1 h1, hS'S.1 h2⟩
    have hS'bad : S' ∈ badSets := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ S', hS'adm⟩, fun s hs => hSall s (hS'S.1 hs), hnot'⟩
    have hle := Finset.min'_le (badSets.image Finset.card) S'.card (Finset.mem_image.mpr ⟨S', hS'bad, rfl⟩)
    have hlt := Finset.card_lt_card hS'S
    omega
  -- `|S| ≥ 2` since `∅` and every allowed singleton `{s}` are independent!
  have hScard2 : 2 ≤ S.card := by
    by_contra hlt2
    have hcases : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcases with h0 | h1
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
      subst hS0
      rcases D.nonempty with ⟨X, hX⟩
      exact hSnotInd ((D.isIndep_iff_exists_feasible ∅).mpr ⟨X, hX, Finset.empty_subset _⟩)
    · rcases Finset.card_eq_one.mp h1 with ⟨s, rfl⟩
      rcases hSall s (Finset.mem_singleton_self s) with ⟨X, hX, hsX⟩
      exact hSnotInd ((D.isIndep_iff_exists_feasible {s}).mpr ⟨X, hX, Finset.singleton_subset_iff.mpr hsX⟩)
  rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨s, hsS, t, htS, hst_ne⟩
  let R : Finset (SignedElem n) := (S.erase s).erase t
  have hst_coord : s.1 ≠ t.1 := fun h => hst_ne ((isAdmissible_iff_inj S).mp hSadm s hsS t htS h)
  have hsR : s ∉ R := fun h => Finset.notMem_erase s S (Finset.mem_erase.mp h).2
  have htR : t ∉ R := Finset.notMem_erase t _
  have hfsR : s.flip ∉ R := fun h =>
    hSadm s.1 (by
      have hmem : s.flip ∈ S := Finset.erase_subset _ _ (Finset.erase_subset _ _ h)
      rcases s with ⟨i, b⟩
      cases b
      · exact ⟨hmem, hsS⟩
      · exact ⟨hsS, hmem⟩)
  have hftR : t.flip ∉ R := fun h =>
    hSadm t.1 (by
      have hmem : t.flip ∈ S := Finset.erase_subset _ _ (Finset.erase_subset _ _ h)
      rcases t with ⟨i, b⟩
      cases b
      · exact ⟨hmem, htS⟩
      · exact ⟨htS, hmem⟩)
  have hR_sub : R ⊆ S := (Finset.erase_subset t _).trans (Finset.erase_subset s S)
  have hRs_ind : D.IsIndep (insert s R) := by
    refine hSmin_prop (insert s R) ⟨Finset.insert_subset_iff.mpr ⟨hsS, hR_sub⟩, ?_⟩
    intro hsub; exact htR ((Finset.mem_insert.mp (hsub htS)).resolve_left hst_ne.symm)
  have hRt_ind : D.IsIndep (insert t R) := by
    refine hSmin_prop (insert t R) ⟨Finset.insert_subset_iff.mpr ⟨htS, hR_sub⟩, ?_⟩
    intro hsub; exact hsR ((Finset.mem_insert.mp (hsub hsS)).resolve_left hst_ne)
  have hS_eq : insert s (insert t R) = S := by
    ext x; simp only [R, Finset.mem_insert, Finset.mem_erase]
    by_cases hxs : x = s <;> by_cases hxt : x = t <;> simp [hxs, hxt, hsS, htS]
  -- Deduce `insert s (insert t.flip R)` and `insert s.flip (insert t R)` ARE independent!
  have hRs_ft_ind : D.IsIndep (insert s (insert t.flip R)) := by
    rcases (D.isIndep_iff_exists_feasible _).mp hRs_ind with ⟨X, hX, hsub⟩
    refine (D.isIndep_iff_exists_feasible _).mpr ⟨X, hX, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hsub (Finset.mem_insert_self x R)
    · rcases Finset.mem_insert.mp hx1 with rfl | hxR
      · by_contra hnot_ft
        have htX : t ∈ fullTransversal X := by
          rcases t with ⟨j, bt⟩; rw [mem_fullTransversal] at hnot_ft ⊢
          cases bt <;> cases h : decide (j ∈ X) <;> simp_all [SignedElem.flip]
        have hSX : S ⊆ fullTransversal X := by
          rw [← hS_eq]
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy1
          · exact hsub (Finset.mem_insert_self y R)
          · rcases Finset.mem_insert.mp hy1 with rfl | hyR
            · exact htX
            · exact hsub (Finset.mem_insert_of_mem hyR)
        exact hSnotInd ((D.isIndep_iff_exists_feasible S).mpr ⟨X, hX, hSX⟩)
      · exact hsub (Finset.mem_insert_of_mem hxR)
  have hRfs_t_ind : D.IsIndep (insert s.flip (insert t R)) := by
    rcases (D.isIndep_iff_exists_feasible _).mp hRt_ind with ⟨X, hX, hsub⟩
    refine (D.isIndep_iff_exists_feasible _).mpr ⟨X, hX, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · by_contra hnot_fs
      have hsX : s ∈ fullTransversal X := by
        rcases s with ⟨i, bs⟩; rw [mem_fullTransversal] at hnot_fs ⊢
        cases bs <;> cases h : decide (i ∈ X) <;> simp_all [SignedElem.flip]
      have hSX : S ⊆ fullTransversal X := by
        rw [← hS_eq]
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy1
        · exact hsX
        · exact hsub hy1
      exact hSnotInd ((D.isIndep_iff_exists_feasible S).mpr ⟨X, hX, hSX⟩)
    · exact hsub hx1
  -- Four distinct variables `f4 : Fin 4 → Option (SignedElem n) := ![some s, some s.flip, some t, some t.flip]`.
  let f4 : Fin 4 → Option (SignedElem n) := ![some s, some s.flip, some t, some t.flip]
  have hScard_le : S.card ≤ n := by
    rw [← card_pi_of_isAdmissible hSadm]; simpa using Finset.card_le_univ (pi S)
  have hRcard : R.card + 2 = S.card := by
    have h1 : (S.erase s).card + 1 = S.card := Finset.card_erase_add_one hsS
    have h2 : R.card + 1 = (S.erase s).card :=
      Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hst_ne.symm, htS⟩)
    omega
  constructor
  · -- Part 1: `¬ IsLorentzian n (signedPoly D)` via `γ = single none (n - 2 - R.card) + ∑ r ∈ R, single (some r) 1`!
    intro hLor
    let γ : Option (SignedElem n) →₀ ℕ :=
      Finsupp.single none (n - 2 - R.card) + ∑ r ∈ R, Finsupp.single (some r) 1
    have hγ_deg : γ.degree = n - 2 := by
      rw [degree_eq_sum, Fintype.sum_option]
      have h0 : γ none = n - 2 - R.card := by
        simp only [γ, Finsupp.add_apply, Finsupp.single_eq_same, finsupp_sum_apply]
        have : ∑ r ∈ R, (Finsupp.single (Option.some r) (1 : ℕ)) none = 0 :=
          Finset.sum_eq_zero fun r _ => by simp [Finsupp.single_eq_of_ne]
        rw [this, add_zero]
      have h1 : ∀ u : SignedElem n, γ (some u) = if u ∈ R then 1 else 0 := by
        intro u
        simp only [γ, Finsupp.add_apply,
          Finsupp.single_eq_of_ne (by simp : (Option.some u : Option (SignedElem n)) ≠ none),
          zero_add, finsupp_sum_apply, Finsupp.single_apply]
        by_cases hu : u ∈ R
        · rw [ite_eq_left_iff.mpr (fun h => absurd hu h), Finset.sum_eq_single u]
          · simp
          · intro r _ hru; simp [hru]
          · intro h; exact absurd hu h
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hu)]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hru : r ≠ u := fun h => hu (h ▸ hr)
          simp [hru]
      rw [h0]
      simp_rw [h1]
      have hsum : (∑ u : SignedElem n, if u ∈ R then (1 : ℕ) else 0) = R.card := by simp
      rw [hsum]; omega
    have hatMost := atMostOnePosEig_submatrix (hLor.2.2.2 (by omega) γ hγ_deg) f4
    -- Helper: compute entries of `quadHessian (pderivMulti γ (signedPoly D))` on pairs of distinct `{s, s.flip, t, t.flip}`!
    have hentry_same : ∀ u : SignedElem n, u ∉ R →
        quadHessian (pderivMulti γ (signedPoly D)) (some u) (some u) = 0 := by
      intro u huR
      rw [quadHessian_apply, ite_eq_left_iff.mpr (fun h => absurd rfl h), coeff_pderivMulti]
      -- Exponent at `some u` is `2`, which cannot equal any `signedExp U`!
      have hc0 : (signedPoly D).coeff (Finsupp.single (some u) 2 + γ) = 0 := by
        unfold signedPoly; rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun U _ => ?_
        rw [signedExp_monomial, MvPolynomial.coeff_monomial]
        have hne : signedExp (n := n) U ≠ Finsupp.single (some u) 2 + γ := by
          intro heq
          have hu := congrFun (congrArg DFunLike.coe heq) (some u)
          rw [signedExp_some] at hu
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hu
          split_ifs at hu <;> omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      rw [hc0, zero_mul, mul_zero]
    have hentry_pair : ∀ u v : SignedElem n, u ≠ v → u ∉ R → v ∉ R →
        quadHessian (pderivMulti γ (signedPoly D)) (some u) (some v) =
          if D.IsIndep (insert u (insert v R)) then ((n - 2 - R.card).factorial : ℝ) else 0 := by
      intro u v huv huR hvR
      rw [quadHessian_apply, ite_eq_right_iff.mpr (fun h => absurd (Option.some.inj h) huv),
        coeff_pderivMulti]
      have hcard_uv : (insert u (insert v R)).card = R.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, huR]), Finset.card_insert_of_notMem hvR]
      have hexp : Finsupp.single (some u) 1 + Finsupp.single (some v) 1 + γ =
          signedExp (n := n) (insert u (insert v R)) := by
        ext a
        cases a with
        | none =>
          rw [signedExp_none, hcard_uv]
          simp only [γ, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by simp : (none : Option (SignedElem n)) ≠ some u),
            Finsupp.single_eq_of_ne (by simp : (none : Option (SignedElem n)) ≠ some v),
            zero_add, finsupp_sum_apply]
          have : ∑ r ∈ R, (Finsupp.single (Option.some r) (1 : ℕ)) none = 0 :=
            Finset.sum_eq_zero fun r _ => by simp [Finsupp.single_eq_of_ne]
          rw [this, add_zero]; omega
        | some w =>
          rw [signedExp_some]
          simp only [γ, Finsupp.add_apply,
            Finsupp.single_eq_of_ne (by simp : (Option.some w : Option (SignedElem n)) ≠ none),
            zero_add, finsupp_sum_apply, Finsupp.single_apply, Finset.mem_insert]
          have hsumR : (∑ r ∈ R, if Option.some r = Option.some w then (1 : ℕ) else 0) = if w ∈ R then 1 else 0 := by
            by_cases hw : w ∈ R
            · rw [ite_eq_left_iff.mpr (fun h => absurd hw h), Finset.sum_eq_single w]
              · simp
              · intro r _ hrw; simp [hrw]
              · intro h; exact absurd hw h
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hw)]
              refine Finset.sum_eq_zero fun r hr => ?_
              have hrw : r ≠ w := fun h => hw (h ▸ hr)
              simp [hrw]
          rw [hsumR]
          by_cases hwu : w = u
          · subst hwu; simp [huv, huv.symm, huR]
          · by_cases hwv : w = v
            · subst hwv; simp [huv, huv.symm, hvR]
            · simp [hwu, hwv, Ne.symm hwu, Ne.symm hwv]
      rw [hexp, signedPoly_coeff_signedExp]
      have hprod : ∏ a : Option (SignedElem n),
          (Nat.descFactorial
            (((Finsupp.single (Option.some u) 1 + Finsupp.single (Option.some v) 1 : Option (SignedElem n) →₀ ℕ) a) + γ a) (γ a) : ℝ) =
          ((n - 2 - R.card).factorial : ℝ) := by
        rw [Fintype.prod_option]
        have hrest : ∏ w : SignedElem n, (Nat.descFactorial
            (((Finsupp.single (Option.some u) 1 + Finsupp.single (Option.some v) 1 : Option (SignedElem n) →₀ ℕ) (some w)) + γ (some w))
            (γ (some w)) : ℝ) = 1 := by
          refine Finset.prod_eq_one fun w _ => ?_
          have hγw : γ (some w) = if w ∈ R then 1 else 0 := by
            simp only [γ, Finsupp.add_apply,
              Finsupp.single_eq_of_ne (by simp : (Option.some w : Option (SignedElem n)) ≠ none),
              zero_add, finsupp_sum_apply, Finsupp.single_apply]
            by_cases hw : w ∈ R
            · rw [ite_eq_left_iff.mpr (fun h => absurd hw h), Finset.sum_eq_single w]
              · simp
              · intro r _ hrw; simp [hrw]
              · intro h; exact absurd hw h
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hw)]
              refine Finset.sum_eq_zero fun r hr => ?_
              have hrw : r ≠ w := fun h => hw (h ▸ hr)
              simp [hrw]
          rw [hγw]
          by_cases hw : w ∈ R
          · have hwu : w ≠ u := fun h => huR (h ▸ hw)
            have hwv : w ≠ v := fun h => hvR (h ▸ hw)
            simp [hw, hwu, hwv]
          · simp [hw]
        rw [hrest, mul_one]
        have hγ0 : γ none = n - 2 - R.card := by
          simp only [γ, Finsupp.add_apply, Finsupp.single_eq_same, finsupp_sum_apply]
          have : ∑ r ∈ R, (Finsupp.single (Option.some r) (1 : ℕ)) none = 0 :=
            Finset.sum_eq_zero fun r _ => by simp [Finsupp.single_eq_of_ne]
          rw [this, add_zero]
        simp [hγ0, Nat.descFactorial_self]
      rw [hprod]
      split_ifs <;> simp
    have hnot_s_fs : ¬ D.IsIndep (insert s (insert s.flip R)) := fun h =>
      h.1 s.1 (by rcases s with ⟨i, b⟩; cases b <;> simp [SignedElem.flip])
    have hnot_t_ft : ¬ D.IsIndep (insert t (insert t.flip R)) := fun h =>
      h.1 t.1 (by rcases t with ⟨j, b⟩; cases b <;> simp [SignedElem.flip])
    have hs_ft_ne : s ≠ t.flip := fun h => hst_coord (by simpa using congrArg Prod.fst h)
    have hfs_t_ne : s.flip ≠ t := fun h => hst_coord (by simpa using congrArg Prod.fst h)
    have hfs_ft_ne : s.flip ≠ t.flip := fun h => hst_coord (by simpa using congrArg Prod.fst h)
    let M4 := (quadHessian (pderivMulti γ (signedPoly D))).submatrix f4 f4
    let fac : ℝ := ((n - 2 - R.card).factorial : ℝ)
    have hfac_pos : 0 < fac := by dsimp only [fac]; exact_mod_cast Nat.factorial_pos _
    have hM4_sym : ∀ i j : Fin 4, M4 j i = M4 i j := fun i j => by
      have hT : (quadHessian (pderivMulti γ (signedPoly D)))ᵀ = quadHessian (pderivMulti γ (signedPoly D)) :=
        (isHermitian_iff_transpose_eq _).mp (quadHessian_isHermitian _)
      exact congrFun (congrFun hT (f4 i)) (f4 j)
    have h00 : M4 0 0 = 0 := hentry_same s hsR
    have h01 : M4 0 1 = 0 := by
      change quadHessian (pderivMulti γ (signedPoly D)) (some s) (some s.flip) = 0
      rw [hentry_pair s s.flip (SignedElem.flip_ne s).symm hsR hfsR,
        ite_eq_right_iff.mpr (fun h => absurd h hnot_s_fs)]
    have h02 : M4 0 2 = 0 := by
      change quadHessian (pderivMulti γ (signedPoly D)) (some s) (some t) = 0
      rw [hentry_pair s t hst_ne hsR htR, hS_eq, ite_eq_right_iff.mpr (fun h => absurd h hSnotInd)]
    have h03 : M4 0 3 = fac := by
      change quadHessian (pderivMulti γ (signedPoly D)) (some s) (some t.flip) = fac
      rw [hentry_pair s t.flip hs_ft_ne hsR hftR, ite_eq_left_iff.mpr (fun h => absurd hRs_ft_ind h)]
    have h11 : M4 1 1 = 0 := hentry_same s.flip hfsR
    have h12 : M4 1 2 = fac := by
      change quadHessian (pderivMulti γ (signedPoly D)) (some s.flip) (some t) = fac
      rw [hentry_pair s.flip t hfs_t_ne hfsR htR, ite_eq_left_iff.mpr (fun h => absurd hRfs_t_ind h)]
    have h22 : M4 2 2 = 0 := hentry_same t htR
    have h23 : M4 2 3 = 0 := by
      change quadHessian (pderivMulti γ (signedPoly D)) (some t) (some t.flip) = 0
      rw [hentry_pair t t.flip (SignedElem.flip_ne t).symm htR hftR,
        ite_eq_right_iff.mpr (fun h => absurd h hnot_t_ft)]
    have h33 : M4 3 3 = 0 := hentry_same t.flip hftR
    exact not_atMostOnePosEig_four_by_four_block (H := M4)
      (ε := 0) (a := fac) (b := fac) (c := M4 1 3)
      h00 h01 h02 h03 ((hM4_sym 0 1).trans h01) h11 h12 rfl
      ((hM4_sym 0 2).trans h02) ((hM4_sym 1 2).trans h12) h22 h23
      ((hM4_sym 0 3).trans h03) (hM4_sym 1 3) ((hM4_sym 2 3).trans h23) h33
      hfac_pos (by simpa using mul_pos hfac_pos hfac_pos) hatMost
  · -- Part 2: Explicit strictly positive point `vL` with `L = 9^n + 1` where `hessianAt (signedPoly D) vL`
    -- fails `AtMostOnePosEig`!
    let L : ℝ := (9 : ℝ) ^ n + 1
    have hL_ge1 : 1 ≤ L := by dsimp only [L]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9) n]
    have hL_pos : 0 < L := by linarith
    let vL : Option (SignedElem n) → ℝ := fun a =>
      match a with
      | none => 1
      | Option.some u => if u ∈ R then L else 1
    have hvL_pos : ∀ a, 0 < vL a := by
      intro a; cases a with
      | none => norm_num [vL]
      | some u => dsimp only [vL]; split_ifs <;> linarith
    refine ⟨vL, hvL_pos, fun hat => ?_⟩
    have hat4 := atMostOnePosEig_submatrix hat f4
    -- Exact formula for `hessianAt (signedPoly D) vL (some u) (some w)` when `u, w ∉ R`!
    have hH_some : ∀ u w : SignedElem n, u ∉ R → w ∉ R →
        hessianAt (signedPoly D) vL (some u) (some w) =
          if u = w then 0 else
            ∑ U ∈ ((admissibleSets n).filter D.IsIndep).filter (fun U => u ∈ U ∧ w ∈ U),
              L ^ ((U ∩ R).card) := by
      intro u w huR hwR
      simp only [hessianAt, Matrix.of_apply, signedPoly, map_sum]
      have hterm : ∀ U ∈ (admissibleSets n).filter D.IsIndep,
          MvPolynomial.eval vL (MvPolynomial.pderiv (some u) (MvPolynomial.pderiv (some w)
            (X (none : Option (SignedElem n)) ^ (n - U.card) * ∏ a ∈ U, X (some a)))) =
          if u = w then 0 else if u ∈ U ∧ w ∈ U then L ^ ((U ∩ R).card) else 0 := by
        intro U _
        rw [signedExp_monomial, MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial,
          MvPolynomial.eval_monomial]
        by_cases huw : u = w
        · subst huw
          rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
          have h0 : ((signedExp (n := n) U - Finsupp.single (Option.some u) 1 : Option (SignedElem n) →₀ ℕ) (some u)) = 0 := by
            simp [signedExp_some]; split_ifs <;> omega
          simp [h0]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h huw)]
          by_cases hmem : u ∈ U ∧ w ∈ U
          · rw [ite_eq_left_iff.mpr (fun h => absurd hmem h)]
            have h1 : signedExp (n := n) U (some w) = 1 := by simp [signedExp_some, hmem.2]
            have h2 : ((signedExp (n := n) U - Finsupp.single (Option.some w) 1 : Option (SignedElem n) →₀ ℕ) (some u)) = 1 := by
              simp [signedExp_some, hmem.1, huw]
            rw [h1, h2]; simp only [Nat.cast_one, mul_one, one_mul]
            let β : Option (SignedElem n) →₀ ℕ :=
              signedExp (n := n) U - Finsupp.single (Option.some w) 1 - Finsupp.single (Option.some u) 1
            change (β.prod fun a k => vL a ^ k) = L ^ (U ∩ R).card
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
            have hnone1 : vL none ^ β none = 1 := by simp [vL]
            rw [hnone1, one_mul]
            have hfac : ∀ x : SignedElem n,
                vL (some x) ^ β (some x) = if x ∈ U ∩ R then L else 1 := by
              intro x
              by_cases hxR : x ∈ R
              · have hxu : x ≠ u := fun h => huR (h ▸ hxR)
                have hxw : x ≠ w := fun h => hwR (h ▸ hxR)
                have hβx : β (some x) = if x ∈ U then 1 else 0 := by
                  simp [β, signedExp_some, hxu, hxw]
                rw [hβx]
                by_cases hxU : x ∈ U
                · simp [vL, hxR, hxU]
                · simp [vL, hxR, hxU]
              · simp [vL, hxR]
            simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            have hfil : Finset.univ.filter (fun x : SignedElem n => x ∈ U ∩ R) = U ∩ R := by
              ext x; simp
            rw [hfil]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hmem)]
            by_cases hwU : w ∈ U
            · have huU : u ∉ U := fun h => hmem ⟨h, hwU⟩
              have h2 : ((signedExp (n := n) U - Finsupp.single (Option.some w) 1 : Option (SignedElem n) →₀ ℕ) (some u)) = 0 := by
                simp [signedExp_some, huU]
              simp [h2]
            · have h1 : signedExp (n := n) U (some w) = 0 := by simp [signedExp_some, hwU]
              simp [h1]
      rw [Finset.sum_congr rfl hterm]
      by_cases huw : u = w
      · simp [huw]
      · simp [huw, Finset.sum_filter]
    -- Bound `(admissibleSets n).card ≤ 3^n` by injection into `Fin n → Fin 3`.
    have hadm_card_le : (admissibleSets n).card ≤ 3 ^ n := by
      let enc : Finset (SignedElem n) → (Fin n → Fin 3) := fun U i =>
        if (i, true) ∈ U then 0 else if (i, false) ∈ U then 1 else 2
      have henc_inj : Set.InjOn enc (admissibleSets n : Set (Finset (SignedElem n))) := by
        intro U₁ hU₁ U₂ hU₂ heq
        have h1 : IsAdmissible U₁ := (Finset.mem_filter.mp hU₁).2
        have h2 : IsAdmissible U₂ := (Finset.mem_filter.mp hU₂).2
        ext ⟨i, b⟩
        have hi := congrFun heq i
        dsimp only [enc] at hi
        by_cases ht1 : (i, true) ∈ U₁ <;> by_cases hf1 : (i, false) ∈ U₁ <;>
          by_cases ht2 : (i, true) ∈ U₂ <;> by_cases hf2 : (i, false) ∈ U₂
        · exact absurd ⟨ht1, hf1⟩ (h1 i)
        · exact absurd ⟨ht1, hf1⟩ (h1 i)
        · exact absurd ⟨ht1, hf1⟩ (h1 i)
        · exact absurd ⟨ht1, hf1⟩ (h1 i)
        · exact absurd ⟨ht2, hf2⟩ (h2 i)
        · cases b <;> simp [ht1, hf1, ht2, hf2]
        · simp [ht1, ht2, hf2] at hi
        · simp [ht1, ht2, hf2] at hi
        · exact absurd ⟨ht2, hf2⟩ (h2 i)
        · simp [ht1, hf1, ht2] at hi
        · cases b <;> simp [ht1, hf1, ht2, hf2]
        · simp [ht1, hf1, ht2, hf2] at hi
        · exact absurd ⟨ht2, hf2⟩ (h2 i)
        · simp [ht1, hf1, ht2] at hi
        · simp [ht1, hf1, ht2, hf2] at hi
        · cases b <;> simp [ht1, hf1, ht2, hf2]
      have hcard := Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) henc_inj
      simpa using hcard
    -- Inspect entries of `M4 := (hessianAt (signedPoly D) vL).submatrix f4 f4`.
    let M4 := (hessianAt (signedPoly D) vL).submatrix f4 f4
    have hM4_sym : ∀ i j : Fin 4, M4 j i = M4 i j := fun i j => by
      have hT : (hessianAt (signedPoly D) vL)ᵀ = hessianAt (signedPoly D) vL :=
        (isHermitian_iff_transpose_eq _).mp (hessianAt_isHermitian _ _)
      exact congrFun (congrFun hT (f4 i)) (f4 j)
    have h00 : M4 0 0 = 0 := by change hessianAt _ _ (some s) (some s) = 0; rw [hH_some s s hsR hsR, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have h11 : M4 1 1 = 0 := by change hessianAt _ _ (some s.flip) (some s.flip) = 0; rw [hH_some _ _ hfsR hfsR, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have h22 : M4 2 2 = 0 := by change hessianAt _ _ (some t) (some t) = 0; rw [hH_some t t htR htR, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have h33 : M4 3 3 = 0 := by change hessianAt _ _ (some t.flip) (some t.flip) = 0; rw [hH_some _ _ hftR hftR, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have h01 : M4 0 1 = 0 := by
      change hessianAt _ _ (some s) (some s.flip) = 0
      rw [hH_some s s.flip hsR hfsR, ite_eq_right_iff.mpr (fun h => absurd h (SignedElem.flip_ne s).symm)]
      refine Finset.sum_eq_zero fun U hU => ?_
      exfalso
      rcases Finset.mem_filter.mp hU with ⟨hU1, hsU, hfsU⟩
      have hadm : IsAdmissible U := (Finset.mem_filter.mp (Finset.mem_filter.mp hU1).1).2
      rcases s with ⟨i, bs⟩
      cases bs <;> exact hadm i (by simp_all [SignedElem.flip])
    have h23 : M4 2 3 = 0 := by
      change hessianAt _ _ (some t) (some t.flip) = 0
      rw [hH_some t t.flip htR hftR, ite_eq_right_iff.mpr (fun h => absurd h (SignedElem.flip_ne t).symm)]
      refine Finset.sum_eq_zero fun U hU => ?_
      exfalso
      rcases Finset.mem_filter.mp hU with ⟨hU1, htU, hftU⟩
      have hadm : IsAdmissible U := (Finset.mem_filter.mp (Finset.mem_filter.mp hU1).1).2
      rcases t with ⟨j, bt⟩
      cases bt <;> exact hadm j (by simp_all [SignedElem.flip])
    have hs_ft_ne : s ≠ t.flip := fun h => hst_coord (by simpa using congrArg Prod.fst h)
    have hfs_t_ne : s.flip ≠ t := fun h => hst_coord (by simpa using congrArg Prod.fst h)
    have hfs_ft_ne : s.flip ≠ t.flip := fun h => hst_coord (by simpa using congrArg Prod.fst h)
    have h03_ge : L ^ R.card ≤ M4 0 3 := by
      change L ^ R.card ≤ hessianAt _ _ (some s) (some t.flip)
      rw [hH_some s t.flip hsR hftR, ite_eq_right_iff.mpr (fun h => absurd h hs_ft_ne)]
      let U0 := insert s (insert t.flip R)
      have hU0_mem : U0 ∈ ((admissibleSets n).filter D.IsIndep).filter (fun U => s ∈ U ∧ t.flip ∈ U) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRs_ft_ind.1⟩,
          hRs_ft_ind⟩, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      have hU0_inter : U0 ∩ R = R := Finset.inter_eq_right.mpr
        (Finset.subset_insert t.flip R |>.trans (Finset.subset_insert s _))
      calc L ^ R.card = L ^ (U0 ∩ R).card := by rw [hU0_inter]
        _ ≤ _ := Finset.single_le_sum (f := fun U : Finset (SignedElem n) => L ^ (U ∩ R).card)
          (fun U _ => pow_nonneg hL_pos.le _) hU0_mem
    have h12_ge : L ^ R.card ≤ M4 1 2 := by
      change L ^ R.card ≤ hessianAt _ _ (some s.flip) (some t)
      rw [hH_some s.flip t hfsR htR, ite_eq_right_iff.mpr (fun h => absurd h hfs_t_ne)]
      let U0 := insert s.flip (insert t R)
      have hU0_mem : U0 ∈ ((admissibleSets n).filter D.IsIndep).filter (fun U => s.flip ∈ U ∧ t ∈ U) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRfs_t_ind.1⟩,
          hRfs_t_ind⟩, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      have hU0_inter : U0 ∩ R = R := Finset.inter_eq_right.mpr
        (Finset.subset_insert t R |>.trans (Finset.subset_insert s.flip _))
      calc L ^ R.card = L ^ (U0 ∩ R).card := by rw [hU0_inter]
        _ ≤ _ := Finset.single_le_sum (f := fun U : Finset (SignedElem n) => L ^ (U ∩ R).card)
          (fun U _ => pow_nonneg hL_pos.le _) hU0_mem
    have h13_le : M4 1 3 ≤ (3 : ℝ) ^ n * L ^ R.card := by
      change hessianAt _ _ (some s.flip) (some t.flip) ≤ _
      rw [hH_some s.flip t.flip hfsR hftR, ite_eq_right_iff.mpr (fun h => absurd h hfs_ft_ne)]
      have hterm_le : ∀ U ∈ ((admissibleSets n).filter D.IsIndep).filter (fun U => s.flip ∈ U ∧ t.flip ∈ U),
          L ^ (U ∩ R).card ≤ L ^ R.card := fun U _ =>
        pow_le_pow_right₀ hL_ge1 (Finset.card_le_card Finset.inter_subset_right)
      have hcard_le : (((admissibleSets n).filter D.IsIndep).filter (fun U => s.flip ∈ U ∧ t.flip ∈ U)).card ≤ 3 ^ n :=
        (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans hadm_card_le)
      calc ∑ U ∈ ((admissibleSets n).filter D.IsIndep).filter (fun U => s.flip ∈ U ∧ t.flip ∈ U), L ^ (U ∩ R).card
          ≤ ∑ _U ∈ ((admissibleSets n).filter D.IsIndep).filter (fun U => s.flip ∈ U ∧ t.flip ∈ U), L ^ R.card :=
            Finset.sum_le_sum hterm_le
        _ = ((((admissibleSets n).filter D.IsIndep).filter (fun U => s.flip ∈ U ∧ t.flip ∈ U)).card : ℝ) * L ^ R.card := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 : ℝ) ^ n * L ^ R.card := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL_pos.le _)
            exact_mod_cast hcard_le
    have h13_nn : 0 ≤ M4 1 3 := by
      change 0 ≤ hessianAt _ _ (some s.flip) (some t.flip)
      rw [hH_some s.flip t.flip hfsR hftR, ite_eq_right_iff.mpr (fun h => absurd h hfs_ft_ne)]
      exact Finset.sum_nonneg fun _ _ => pow_nonneg hL_pos.le _
    have h02_nn : 0 ≤ M4 0 2 := by
      change 0 ≤ hessianAt _ _ (some s) (some t)
      rw [hH_some s t hsR htR, ite_eq_right_iff.mpr (fun h => absurd h hst_ne)]
      exact Finset.sum_nonneg fun _ _ => pow_nonneg hL_pos.le _
    have h02_lt : M4 0 2 * M4 1 3 < M4 0 3 * M4 1 2 := by
      have h03_pos : 0 < L ^ R.card := pow_pos hL_pos _
      have hab_ge : L ^ (2 * R.card) ≤ M4 0 3 * M4 1 2 := by
        calc L ^ (2 * R.card) = L ^ R.card * L ^ R.card := by rw [two_mul, pow_add]
          _ ≤ M4 0 3 * M4 1 2 := mul_le_mul h03_ge h12_ge h03_pos.le (h03_pos.le.trans h03_ge)
      by_cases hR0 : R.card = 0
      · have h02_zero : M4 0 2 = 0 := by
          change hessianAt _ _ (some s) (some t) = 0
          rw [hH_some s t hsR htR, ite_eq_right_iff.mpr (fun h => absurd h hst_ne)]
          refine Finset.sum_eq_zero fun U hU => ?_
          exfalso
          rcases Finset.mem_filter.mp hU with ⟨hU1, hsU, htU⟩
          have hUind : D.IsIndep U := (Finset.mem_filter.mp hU1).2
          have hR_empty : R = ∅ := Finset.card_eq_zero.mp hR0
          have hSU : S ⊆ U := by
            rw [← hS_eq, hR_empty]
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact hsU
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · exact htU
              · exact absurd hx2 (Finset.notMem_empty _)
          exact hSnotInd (by
            rcases (D.isIndep_iff_exists_feasible U).mp hUind with ⟨X, hX, hUX⟩
            exact (D.isIndep_iff_exists_feasible S).mpr ⟨X, hX, hSU.trans hUX⟩)
        rw [h02_zero, zero_mul]
        exact (pow_pos hL_pos _).trans_le hab_ge
      · have hRpos : 1 ≤ R.card := Nat.pos_of_ne_zero hR0
        have h02_le : M4 0 2 ≤ (3 : ℝ) ^ n * L ^ (R.card - 1) := by
          change hessianAt _ _ (some s) (some t) ≤ _
          rw [hH_some s t hsR htR, ite_eq_right_iff.mpr (fun h => absurd h hst_ne)]
          have hterm_le : ∀ U ∈ ((admissibleSets n).filter D.IsIndep).filter (fun U => s ∈ U ∧ t ∈ U),
              L ^ (U ∩ R).card ≤ L ^ (R.card - 1) := by
            intro U hU
            rcases Finset.mem_filter.mp hU with ⟨hU1, hsU, htU⟩
            have hUind : D.IsIndep U := (Finset.mem_filter.mp hU1).2
            have hlt : (U ∩ R).card < R.card := by
              by_contra hge
              have hEq : U ∩ R = R := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
              have hRU : R ⊆ U := by rw [← hEq]; exact Finset.inter_subset_left
              have hSU : S ⊆ U := by
                rw [← hS_eq]
                exact Finset.insert_subset_iff.mpr ⟨hsU, Finset.insert_subset_iff.mpr ⟨htU, hRU⟩⟩
              exact hSnotInd (by
            rcases (D.isIndep_iff_exists_feasible U).mp hUind with ⟨X, hX, hUX⟩
            exact (D.isIndep_iff_exists_feasible S).mpr ⟨X, hX, hSU.trans hUX⟩)
            exact pow_le_pow_right₀ hL_ge1 (by omega)
          have hcard_le : (((admissibleSets n).filter D.IsIndep).filter (fun U => s ∈ U ∧ t ∈ U)).card ≤ 3 ^ n :=
            (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans hadm_card_le)
          calc ∑ U ∈ ((admissibleSets n).filter D.IsIndep).filter (fun U => s ∈ U ∧ t ∈ U), L ^ (U ∩ R).card
              ≤ ∑ _U ∈ ((admissibleSets n).filter D.IsIndep).filter (fun U => s ∈ U ∧ t ∈ U), L ^ (R.card - 1) :=
                Finset.sum_le_sum hterm_le
            _ = ((((admissibleSets n).filter D.IsIndep).filter (fun U => s ∈ U ∧ t ∈ U)).card : ℝ) * L ^ (R.card - 1) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (3 : ℝ) ^ n * L ^ (R.card - 1) := by
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL_pos.le _)
                exact_mod_cast hcard_le
        have h9_lt : (9 : ℝ) ^ n < L := by dsimp only [L]; linarith
        have hprod_le : M4 0 2 * M4 1 3 ≤ (9 : ℝ) ^ n * L ^ (2 * R.card - 1) := by
          have h1 := mul_le_mul h02_le h13_le h13_nn (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hL_pos.le _))
          have heq : (3 : ℝ) ^ n * L ^ (R.card - 1) * ((3 : ℝ) ^ n * L ^ R.card) =
              (9 : ℝ) ^ n * L ^ (2 * R.card - 1) := by
            have h39 : (3 : ℝ) ^ n * (3 : ℝ) ^ n = (9 : ℝ) ^ n := by
              rw [← mul_pow]; norm_num
            have hLpow : L ^ (R.card - 1) * L ^ R.card = L ^ (2 * R.card - 1) := by
              rw [← pow_add]; congr 1; omega
            calc (3 : ℝ) ^ n * L ^ (R.card - 1) * ((3 : ℝ) ^ n * L ^ R.card)
                = ((3 : ℝ) ^ n * (3 : ℝ) ^ n) * (L ^ (R.card - 1) * L ^ R.card) := by ring
              _ = (9 : ℝ) ^ n * L ^ (2 * R.card - 1) := by rw [h39, hLpow]
          rwa [heq] at h1
        have hstrict : (9 : ℝ) ^ n * L ^ (2 * R.card - 1) < L ^ (2 * R.card) := by
          have hLsplit : L ^ (2 * R.card) = L * L ^ (2 * R.card - 1) := by
            conv_lhs => rw [show 2 * R.card = (2 * R.card - 1) + 1 by omega, pow_succ']
          rw [hLsplit]
          exact mul_lt_mul_of_pos_right h9_lt (pow_pos hL_pos _)
        exact hprod_le.trans_lt (hstrict.trans_le hab_ge)
    exact not_atMostOnePosEig_four_by_four_block (H := M4)
      (ε := M4 0 2) (a := M4 0 3) (b := M4 1 2) (c := M4 1 3)
      h00 h01 rfl rfl ((hM4_sym 0 1).trans h01) h11 rfl rfl
      (hM4_sym 0 2) (hM4_sym 1 2) h22 h23
      (hM4_sym 0 3) (hM4_sym 1 3) ((hM4_sym 2 3).trans h23) h33
      ((pow_pos hL_pos _).trans_le h03_ge) h02_lt hat4

/-- **Theorem 2(a) (`thm:obstructions` part 1):** For every `n ≥ 2` and every delta-matroid `D` on
`Fin n`, the fully signed independent-set polynomial `F_D` is Lorentzian if and only if
`D.feasible` is a face of the Boolean cube `{0, 1}^n`; equivalently, its Hessian at every strictly
positive point has exactly one positive eigenvalue. -/
theorem signedPoly_lorentzian_iff_cubeFace {n : ℕ} (hn : 2 ≤ n) (D : DeltaMatroid n) :
    (IsLorentzian n (signedPoly D) ↔ IsCubeFace D.feasible) ∧
    ((∀ v : Option (SignedElem n) → ℝ, (∀ a, 0 < v a) →
      ExactlyOnePosEig (hessianAt (signedPoly D) v)) ↔ IsCubeFace D.feasible) := by
  constructor
  · constructor
    · intro hLor; by_contra hnot; exact (signedPoly_not_lorentzian_of_not_isCubeFace hnot).1 hLor
    · intro hface; exact (signedPoly_lorentzian_of_isCubeFace hface).1
  · constructor
    · intro hall
      by_contra hnot
      rcases (signedPoly_not_lorentzian_of_not_isCubeFace hnot).2 with ⟨v, hv, hnotAtMost⟩
      let ⟨hH, hc⟩ := hall v hv
      exact hnotAtMost ⟨hH, hc.le⟩
    · intro hface; exact (signedPoly_lorentzian_of_isCubeFace hface).2 hn

/-- Explicit `n = 2` minimal witness `F = {∅, {0, 1}}` from Section 4.1: not a cube face, hence
`signedPoly` fails `IsLorentzian` and fails `AtMostOnePosEig` at a strictly positive point (in fact
at EVERY point, with Gram matrix `2 I_2` on `{e_{x_0} + e_{x_1}, e_{y_0} + e_{y_1}}`). -/
def evenPair2 : DeltaMatroid 2 where
  feasible := {∅, {0, 1}}
  nonempty := ⟨∅, by decide⟩
  symm_exchange := by decide

theorem evenPair2_not_cubeFace : ¬ IsCubeFace evenPair2.feasible := by
  rintro ⟨P, N, _, hF⟩
  have h0 : (∅ : Finset (Fin 2)) ∈ evenPair2.feasible := by decide
  have h12 : ({0, 1} : Finset (Fin 2)) ∈ evenPair2.feasible := by decide
  rw [hF] at h0 h12
  have hP0 : P = ∅ := Finset.subset_empty.mp (Finset.mem_filter.mp h0).2.1
  have hN0 : N = ∅ := by
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hiN
    have hdisj := (Finset.mem_filter.mp h12).2.2
    exact Finset.disjoint_left.mp hdisj hiN (by fin_cases i <;> decide)
  have h1mem : ({0} : Finset (Fin 2)) ∈ evenPair2.feasible := by
    rw [hF, hP0, hN0]; simp
  exact absurd h1mem (by decide)

theorem evenPair2_signedPoly_obstruction :
    ¬ IsLorentzian 2 (signedPoly evenPair2) ∧
    (∃ v : Option (SignedElem 2) → ℝ, (∀ a, 0 < v a) ∧
      ¬ AtMostOnePosEig (hessianAt (signedPoly evenPair2) v)) :=
  signedPoly_not_lorentzian_of_not_isCubeFace evenPair2_not_cubeFace

end SignedForm

/-! ## Part (b): Ten-Element Enveloped Binary Matroid Obstruction for `P_D` -/

section SelectedForm

/-- Selected-pair degree-`n` polynomial `P_D(z, w) = ∑_{S ⊆ Fin n} b_S z^{n - |S|} ∏_{i ∈ S} w_i`. -/
noncomputable def selectedPoly {n : ℕ} (D : DeltaMatroid n) : MvPolynomial (Option (Fin n)) ℝ :=
  ∑ S : Finset (Fin n),
    C (D.traceCount S : ℝ) * (X (none : Option (Fin n)) ^ (n - S.card) * ∏ i ∈ S, X (Option.some i))

/-- Monomial exponent `z^{n - |S|} ∏_{i ∈ S} w_i` on `Option (Fin n)`. -/
noncomputable def selectedExp {n : ℕ} (S : Finset (Fin n)) : Option (Fin n) →₀ ℕ :=
  Finsupp.single none (n - S.card) + ∑ i ∈ S, Finsupp.single (Option.some i) 1

lemma selectedExp_none {n : ℕ} (S : Finset (Fin n)) : selectedExp (n := n) S none = n - S.card := by
  unfold selectedExp
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, finsupp_sum_apply]
  have h0 : ∑ i ∈ S, (Finsupp.single (Option.some i) (1 : ℕ)) none = 0 :=
    Finset.sum_eq_zero fun _ _ => by simp [Finsupp.single_eq_of_ne]
  rw [h0, add_zero]

lemma selectedExp_some {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    selectedExp (n := n) S (Option.some i) = if i ∈ S then 1 else 0 := by
  unfold selectedExp
  simp only [Finsupp.add_apply,
    Finsupp.single_eq_of_ne (by simp : (Option.some i : Option (Fin n)) ≠ none),
    zero_add, finsupp_sum_apply, Finsupp.single_apply]
  by_cases hi : i ∈ S
  · rw [ite_eq_left_iff.mpr (fun h => absurd hi h), Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd hi h
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [hji]

lemma selectedExp_injective {n : ℕ} : Function.Injective (@selectedExp n) := by
  intro S₁ S₂ h
  ext i
  have hi := congrFun (congrArg DFunLike.coe h) (Option.some i)
  rw [selectedExp_some, selectedExp_some] at hi
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all

lemma selectedExp_monomial {n : ℕ} (S : Finset (Fin n)) :
    (X (none : Option (Fin n)) ^ (n - S.card) *
      ∏ i ∈ S, (X (Option.some i) : MvPolynomial (Option (Fin n)) ℝ)) =
    monomial (selectedExp (n := n) S) 1 := by
  have h1 : (X (none : Option (Fin n)) ^ (n - S.card) :
      MvPolynomial (Option (Fin n)) ℝ) = monomial (Finsupp.single none (n - S.card)) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have h2 : (∏ i ∈ S, (X (Option.some i) : MvPolynomial (Option (Fin n)) ℝ)) =
      monomial (∑ i ∈ S, Finsupp.single (Option.some i) 1) 1 := by
    refine Finset.induction_on S (by simp [MvPolynomial.monomial_zero']) fun i t hi ih => ?_
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]
  rw [h1, h2, MvPolynomial.monomial_mul_monomial, mul_one]
  rfl

lemma selectedPoly_coeff_selectedExp {n : ℕ} (D : DeltaMatroid n) (S : Finset (Fin n)) :
    (selectedPoly D).coeff (selectedExp (n := n) S) = (D.traceCount S : ℝ) := by
  unfold selectedPoly
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single S]
  · rw [MvPolynomial.coeff_C_mul, selectedExp_monomial]; simp
  · intro T _ hTS
    rw [MvPolynomial.coeff_C_mul, selectedExp_monomial, MvPolynomial.coeff_monomial,
      ite_eq_right_iff.mpr (fun h => absurd (selectedExp_injective h) hTS), mul_zero]
  · intro h; exact absurd (Finset.mem_univ S) h

lemma matroidIndepDeltaMatroid_traceCount {n : ℕ} (M : FinMatroid (Fin n)) (S : Finset (Fin n)) :
    (matroidIndepDeltaMatroid M).traceCount S =
      ((Finset.univ : Finset (Finset (Fin n))).filter (fun I => M.Indep I ∧ I ⊆ S)).card := by
  unfold DeltaMatroid.traceCount matroidIndepDeltaMatroid
  dsimp only
  congr 1
  ext I
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨M.indep_subset hX Finset.inter_subset_left, Finset.inter_subset_right⟩
  · rintro ⟨hI, hIS⟩
    exact ⟨I, hI, Finset.inter_eq_left.mpr hIS⟩

/-- Exact expansion `P_D(z, w) = ∑_{I indep} (∏_{j ∈ I} w_j) ∏_{j ∉ I} (z + w_j)` for a
matroid-independence delta-matroid `D = matroidIndepDeltaMatroid M`. -/
lemma selectedPoly_of_matroidIndep {n : ℕ} (M : FinMatroid (Fin n)) :
    selectedPoly (matroidIndepDeltaMatroid M) =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter M.Indep,
        (∏ j ∈ I, (X (Option.some j) : MvPolynomial (Option (Fin n)) ℝ)) *
          ∏ j ∈ Finset.univ \ I, (X (none : Option (Fin n)) + X (Option.some j)) := by
  have hexpand : ∀ I : Finset (Fin n),
      (∏ j ∈ I, (X (Option.some j) : MvPolynomial (Option (Fin n)) ℝ)) *
        ∏ j ∈ Finset.univ \ I, (X (none : Option (Fin n)) + X (Option.some j)) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => I ⊆ S),
        (X (none : Option (Fin n)) ^ (n - S.card) * ∏ j ∈ S, X (Option.some j)) := by
    intro I
    rw [Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_bij (fun R _ => I ∪ (Finset.univ \ I) \ R) ?_ ?_ ?_ ?_
    · intro R _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
    · intro R₁ hR₁ R₂ hR₂ heq
      have h1 : R₁ ⊆ Finset.univ \ I := Finset.mem_powerset.mp hR₁
      have h2 : R₂ ⊆ Finset.univ \ I := Finset.mem_powerset.mp hR₂
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
      by_cases hxI : x ∈ I
      · constructor <;> intro hxR <;> exfalso
        · exact (Finset.mem_sdiff.mp (h1 hxR)).2 hxI
        · exact (Finset.mem_sdiff.mp (h2 hxR)).2 hxI
      · simp [hxI] at hx
        exact not_iff_not.mp hx
    · intro S hS
      have hIS : I ⊆ S := (Finset.mem_filter.mp hS).2
      refine ⟨Finset.univ \ S, Finset.mem_powerset.mpr ?_, ?_⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxI => (Finset.mem_sdiff.mp hx).2 (hIS hxI)⟩
      · ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
        by_cases hxI : x ∈ I
        · simp [hxI, hIS hxI]
        · simp [hxI]
    · intro R hR
      have hRsub : R ⊆ Finset.univ \ I := Finset.mem_powerset.mp hR
      have hdisj : Disjoint I ((Finset.univ \ I) \ R) :=
        Finset.disjoint_left.mpr fun x hxI hx2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx2).1).2 hxI
      have hcard_eq : n - (I ∪ (Finset.univ \ I) \ R).card = R.card := by
        rw [Finset.card_union_of_disjoint hdisj]
        have hc1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
        have hc2 := Finset.card_sdiff_add_card_eq_card hRsub
        simp only [Finset.card_univ, Fintype.card_fin] at hc1
        omega
      rw [Finset.prod_const, hcard_eq, Finset.prod_union hdisj]
      ring
  simp_rw [hexpand]
  rw [Finset.sum_sigma', selectedPoly]
  have hrhs :
      ∑ S : Finset (Fin n),
        C ((matroidIndepDeltaMatroid M).traceCount S : ℝ) *
          (X (none : Option (Fin n)) ^ (n - S.card) * ∏ j ∈ S, X (Option.some j)) =
      ∑ S : Finset (Fin n),
        ∑ _I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I => M.Indep I ∧ I ⊆ S),
          (X (none : Option (Fin n)) ^ (n - S.card) * ∏ j ∈ S, X (Option.some j)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [matroidIndepDeltaMatroid_traceCount, Finset.sum_const, nsmul_eq_mul, map_natCast]
  rw [hrhs, Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨I, S⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, hp.2⟩
  · intro ⟨I₁, S₁⟩ _ ⟨I₂, S₂⟩ _ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, rfl⟩; rfl
  · intro ⟨S, I⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨⟨I, S⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩⟩, rfl⟩
  · intro _ _; rfl

/-- Exact independent-set count formula for `matroidIndepDeltaMatroid M` by independent set sizes. -/
lemma matroidIndepDeltaMatroid_indepCount {n : ℕ} (M : FinMatroid (Fin n)) (k : ℕ) :
    (matroidIndepDeltaMatroid M).indepCount k =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter M.Indep,
        if I.card ≤ k then Nat.choose (n - I.card) (k - I.card) else 0 := by
  rw [DeltaMatroid.indepCount_eq_sum_traceCount]
  simp_rw [matroidIndepDeltaMatroid_traceCount]
  have h1 : ∀ S : Finset (Fin n),
      ((Finset.univ : Finset (Finset (Fin n))).filter (fun I => M.Indep I ∧ I ⊆ S)).card =
      ∑ _I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I => M.Indep I ∧ I ⊆ S), 1 := by
    intro S; simp
  simp_rw [h1]
  rw [Finset.sum_sigma']
  have h2 : ∀ I : Finset (Fin n),
      (if I.card ≤ k then Nat.choose (n - I.card) (k - I.card) else 0) =
      ∑ _S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k ∧ I ⊆ S), 1 := by
    intro I
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    by_cases hle : I.card ≤ k
    · rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
      have hcard_sdiff : (Finset.univ \ I).card = n - I.card := by
        have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
        simp only [Finset.card_univ, Fintype.card_fin] at hc; omega
      rw [← hcard_sdiff, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun R _ => I ∪ R) ?_ ?_ ?_
      · intro R hR
        rcases Finset.mem_powersetCard.mp hR with ⟨hRsub, hRc⟩
        have hdisj : Disjoint I R :=
          Finset.disjoint_left.mpr fun x hxI hxR => (Finset.mem_sdiff.mp (hRsub hxR)).2 hxI
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, hRc]; omega
      · intro R₁ hR₁ R₂ hR₂ heq
        have h1 : Disjoint I R₁ :=
          Finset.disjoint_left.mpr fun x hxI hxR => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hR₁).1 hxR)).2 hxI
        have h2 : Disjoint I R₂ :=
          Finset.disjoint_left.mpr fun x hxI hxR => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hR₂).1 hxR)).2 hxI
        ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [Finset.mem_union] at hx
        by_cases hxI : x ∈ I
        · constructor <;> intro hxR <;> exfalso
          · exact Finset.disjoint_left.mp h1 hxI hxR
          · exact Finset.disjoint_left.mp h2 hxI hxR
        · simpa [hxI] using hx
      · intro S hS
        rcases (Finset.mem_filter.mp hS).2 with ⟨hSc, hIS⟩
        refine ⟨S \ I, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hIS⟩
        · intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
        · have hc := Finset.card_sdiff_add_card_eq_card hIS; omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hle)]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S _ ⟨hSc, hIS⟩
      have := Finset.card_le_card hIS; omega
  simp_rw [h2]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨S, I⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2⟩
  · intro ⟨S₁, I₁⟩ _ ⟨S₂, I₂⟩ _ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, rfl⟩; rfl
  · intro ⟨I, S⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨⟨S, I⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, hp.2.2⟩⟩, rfl⟩
  · intro _ _; rfl

/-- Vector matroid over `ZMod 2` defined by `v : α → Fin m → ZMod 2`. -/
noncomputable def vectorMatroid {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (v : α → Fin m → ZMod 2) : FinMatroid α where
  rk S := Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (v '' (S : Set α)))
  rk_empty := by simp
  rk_mono := fun _ _ hsub =>
    Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub)))
  rk_insert_le := fun S x => by
    have himg : v '' ((insert x S : Finset α) : Set α) = insert (v x) (v '' (S : Set α)) := by
      simp [Set.image_insert_eq]
    rw [himg, Set.insert_eq, Submodule.span_union]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span (ZMod 2) {v x}) (Submodule.span (ZMod 2) (v '' (S : Set α)))
    have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({v x} : Set (Fin m → ZMod 2))) ≤ 1 := by
      have := finrank_span_le_card (R := ZMod 2) ({v x} : Set (Fin m → ZMod 2))
      simpa using this
    omega
  rk_submod := fun S T => by
    have hU : v '' ((S ∪ T : Finset α) : Set α) = v '' (S : Set α) ∪ v '' (T : Set α) := by
      simp [Finset.coe_union, Set.image_union]
    have hI : Submodule.span (ZMod 2) (v '' ((S ∩ T : Finset α) : Set α)) ≤
        Submodule.span (ZMod 2) (v '' (S : Set α)) ⊓ Submodule.span (ZMod 2) (v '' (T : Set α)) := by
      refine le_inf (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
        (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
    rw [hU, Submodule.span_union]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span (ZMod 2) (v '' (S : Set α))) (Submodule.span (ZMod 2) (v '' (T : Set α)))
    have hle := Submodule.finrank_mono hI
    omega

lemma vectorMatroid_rk_le {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (v : α → Fin m → ZMod 2) (S : Finset α) : (vectorMatroid v).rk S ≤ m := by
  have h1 := Submodule.finrank_le (Submodule.span (ZMod 2) (v '' (S : Set α)))
  simpa [vectorMatroid, Module.finrank_fin_fun] using h1

lemma vectorMatroid_indep_iff {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (v : α → Fin m → ZMod 2) (S : Finset α) :
    (vectorMatroid v).Indep S ↔ ∀ T ⊆ S, T.Nonempty → (∑ i ∈ T, v i) ≠ 0 := by
  let L : (S → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun c => ∑ i : S, c i • v i.1
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  have hrange : LinearMap.range L = Submodule.span (ZMod 2) (v '' (S : Set α)) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨i.1, i.2, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨fun i => if i.1 = a then 1 else 0, ?_⟩
      change ∑ i : S, (if i.1 = a then (1 : ZMod 2) else 0) • v i.1 = v a
      rw [Finset.sum_eq_single (⟨a, ha⟩ : S)]
      · simp
      · intro i _ hne
        have hne' : i.1 ≠ a := fun h => hne (Subtype.ext h)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
  have hrk_null := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrk_null
  have hind_iff : (vectorMatroid v).Indep S ↔ LinearMap.ker L = ⊥ := by
    unfold FinMatroid.Indep vectorMatroid
    dsimp only
    rw [← Submodule.finrank_eq_zero]
    omega
  rw [hind_iff]
  constructor
  · intro hker T hTS hTne hsum
    let c : S → ZMod 2 := fun i => if i.1 ∈ T then 1 else 0
    have hLc : L c = 0 := by
      change ∑ i : S, (if i.1 ∈ T then (1 : ZMod 2) else 0) • v i.1 = 0
      have hsub_sum : ∑ i : S, (if i.1 ∈ T then (1 : ZMod 2) else 0) • v i.1 =
          ∑ a ∈ S, (if a ∈ T then (1 : ZMod 2) else 0) • v a := by
        exact (Finset.sum_coe_sort S (fun a => (if a ∈ T then (1 : ZMod 2) else 0) • v a))
      rw [hsub_sum]
      have hfil : ∑ a ∈ S, (if a ∈ T then (1 : ZMod 2) else 0) • v a = ∑ a ∈ T, v a := by
        have hpt : ∀ a ∈ S, (if a ∈ T then (1 : ZMod 2) else 0) • v a = if a ∈ T then v a else 0 := by
          intro a _; split_ifs <;> simp
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hTS]
      rw [hfil, hsum]
    have hc0 : c = 0 := by
      have hmem : c ∈ LinearMap.ker L := hLc
      rw [hker, Submodule.mem_bot] at hmem
      exact hmem
    rcases hTne with ⟨a, haT⟩
    have hca : c ⟨a, hTS haT⟩ = 0 := congrFun hc0 ⟨a, hTS haT⟩
    simp [c, haT] at hca
  · intro hall
    rw [Submodule.eq_bot_iff]
    intro c hc
    by_contra hcne
    let T : Finset α := S.attach.filter (fun i => c i ≠ 0) |>.image Subtype.val
    have hTS : T ⊆ S := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact i.2
    have hTne : T.Nonempty := by
      have hex : ∃ i : S, c i ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hcne (funext hnone)
      rcases hex with ⟨i, hi⟩
      exact ⟨i.1, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hi⟩, rfl⟩⟩
    have hsum : ∑ a ∈ T, v a = 0 := by
      have hLc : ∑ i : S, c i • v i.1 = 0 := hc
      rw [← hLc]
      have h1 : ∀ i : S, c i • v i.1 = if c i ≠ 0 then v i.1 else 0 := by
        intro i
        have h2 : c i = 0 ∨ c i = 1 := by
          generalize c i = x
          fin_cases x
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases h2 with h0 | h1
        · simp [h0]
        · simp [h1]
      simp_rw [h1, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩
      · intro i₁ _ i₂ _ heq; exact Subtype.ext heq
      · intro a ha
        rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩, rfl⟩
      · intro _ _; rfl
    exact hall T hTS hTne hsum

/-- The 10 columns in `𝔽_2^4` (Section 4.2): `(1, 2, 4, 5, 8, 9, 14, 14, 15, 15)`. -/
def cols10 : Fin 10 → ℕ := ![1, 2, 4, 5, 8, 9, 14, 14, 15, 15]

/-- Bitvector map `ℕ → (Fin 4 → ZMod 2)` (bit `k` is `(x >>> k) % 2`). -/
def natToVec4 (x : ℕ) : Fin 4 → ZMod 2 := fun k => if x.testBit k.val then 1 else 0

lemma natToVec4_zero : natToVec4 0 = 0 := by
  ext k; simp [natToVec4]

lemma natToVec4_xor (a b : ℕ) : natToVec4 (a ^^^ b) = natToVec4 a + natToVec4 b := by
  ext k
  simp only [natToVec4, Pi.add_apply, Nat.testBit_xor]
  cases a.testBit k.val <;> cases b.testBit k.val <;> decide

lemma natToVec4_eq_zero_iff (a : ℕ) (ha : a < 16) : natToVec4 a = 0 ↔ a = 0 := by
  have hall : ∀ x : Fin 16, natToVec4 x.val = 0 ↔ x.val = 0 := by decide
  exact hall ⟨a, ha⟩

lemma xor_lt_16 {a b : ℕ} (ha : a < 16) (hb : b < 16) : a ^^^ b < 16 := by
  have hall : ∀ x y : Fin 16, x.val ^^^ y.val < 16 := by decide
  exact hall ⟨a, ha⟩ ⟨b, hb⟩

lemma cols10_lt_16 (i : Fin 10) : cols10 i < 16 := by
  fin_cases i <;> decide

/-- Explicit vector columns `vec10 : Fin 10 → (Fin 4 → ZMod 2)`. -/
def vec10 (i : Fin 10) : Fin 4 → ZMod 2 := natToVec4 (cols10 i)

/-- The 10-element rank-4 binary vector matroid `M` of Section 4.2. -/
noncomputable def matroid10 : FinMatroid (Fin 10) := vectorMatroid vec10

/-- The 10-element enveloped delta-matroid `D = (E, I(M))` of Section 4.2. -/
noncomputable def delta10 : DeltaMatroid 10 := matroidIndepDeltaMatroid matroid10

lemma delta10_enveloped : ∃ M : FinMatroid (SignedElem 10), IsEnvelopingMatroid delta10 M :=
  matroidIndepDeltaMatroid_enveloped matroid10

/-- Pure-kernel XOR fold over a list of indices in `Fin 10`. -/
def xorCols (l : List (Fin 10)) : ℕ := l.foldr (fun i acc => cols10 i ^^^ acc) 0

lemma xorCols_lt_16 (l : List (Fin 10)) : xorCols l < 16 := by
  induction l with
  | nil => decide
  | cons a t ih => exact xor_lt_16 (cols10_lt_16 a) ih

lemma natToVec4_xorCols (l : List (Fin 10)) (hl : l.Nodup) :
    natToVec4 (xorCols l) = ∑ i ∈ l.toFinset, vec10 i := by
  induction l with
  | nil => simp [xorCols, natToVec4_zero]
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    have hnot : a ∉ t.toFinset := by simpa using hl.1
    simp only [xorCols, List.foldr_cons, List.toFinset_cons, Finset.sum_insert hnot]
    rw [natToVec4_xor]
    exact congrArg (vec10 a + ·) (ih hl.2)

/-- Pure-kernel boolean independence test on a duplicate-free list `l : List (Fin 10)`. -/
def listIndep (l : List (Fin 10)) : Bool :=
  l.sublists.all (fun sub => sub.isEmpty || (xorCols sub != 0))

lemma listIndep_iff_matroid10_indep (l : List (Fin 10)) (hl : l.Nodup) :
    listIndep l = true ↔ matroid10.Indep l.toFinset := by
  rw [matroid10, vectorMatroid_indep_iff]
  simp only [listIndep, List.all_eq_true, Bool.or_eq_true, List.isEmpty_iff, bne_iff_ne, ne_eq,
    List.mem_sublists]
  constructor
  · intro hall T hTl hTne hsum
    let sub := l.filter (fun i => decide (i ∈ T))
    have hsub_le : sub.Sublist l := List.filter_sublist
    have hsub_nodup : sub.Nodup := hl.sublist hsub_le
    have hsub_fin : sub.toFinset = T := by
      ext i
      simp only [sub, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun hi => ⟨List.mem_toFinset.mp (hTl hi), hi⟩⟩
    have hsub_ne : sub ≠ [] := by
      intro h0
      rw [h0, List.toFinset_nil] at hsub_fin
      exact hTne.ne_empty hsub_fin.symm
    have hxor0 : xorCols sub = 0 := by
      rw [← natToVec4_eq_zero_iff (xorCols sub) (xorCols_lt_16 sub),
        natToVec4_xorCols sub hsub_nodup, hsub_fin]
      exact hsum
    rcases hall sub hsub_le with hnil | hne0
    · exact hsub_ne hnil
    · exact hne0 hxor0
  · intro hall sub hsub
    by_cases hnil : sub = []
    · exact Or.inl hnil
    · right
      have hsub_nodup : sub.Nodup := hl.sublist hsub
      have hsub_fin : sub.toFinset ⊆ l.toFinset := by
        intro i hi; exact List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hi))
      have hsub_ne : sub.toFinset.Nonempty := by
        cases sub with
        | nil => exact absurd rfl hnil
        | cons a t => exact ⟨a, by simp⟩
      intro hxor0
      have hsum0 : ∑ i ∈ sub.toFinset, vec10 i = 0 := by
        rw [← natToVec4_xorCols sub hsub_nodup, hxor0, natToVec4_zero]
      exact hall sub.toFinset hsub_fin hsub_ne hsum0

/-- Recursive `k`-element sublist generator for pure-kernel enumeration. -/
def chooseList : ℕ → List (Fin 10) → List (List (Fin 10))
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (chooseList k xs).map (x :: ·) ++ chooseList (k + 1) xs

lemma chooseList_spec (k : ℕ) (xs : List (Fin 10)) (hxs : xs.Nodup) :
    (∀ l ∈ chooseList k xs, l.Nodup ∧ l.length = k ∧ l.toFinset ⊆ xs.toFinset) ∧
    ((chooseList k xs).map List.toFinset).Nodup ∧
    (∀ S : Finset (Fin 10), S ⊆ xs.toFinset → S.card = k →
      ∃ l ∈ chooseList k xs, l.toFinset = S) := by
  induction k generalizing xs with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro l hl; simp [chooseList] at hl; subst hl; simp
    · simp [chooseList]
    · intro S _ hSc
      exact ⟨[], by simp [chooseList], (Finset.card_eq_zero.mp hSc).symm⟩
  | succ k ihk =>
    induction xs with
    | nil =>
      refine ⟨by simp [chooseList], by simp [chooseList], ?_⟩
      intro S hS hSc
      have h0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
      subst h0; simp at hSc
    | cons x xs ihxs =>
      rw [List.nodup_cons] at hxs
      rcases ihk xs hxs.2 with ⟨h1_mem, h1_nodup, h1_surj⟩
      rcases ihxs hxs.2 with ⟨h2_mem, h2_nodup, h2_surj⟩
      refine ⟨?_, ?_, ?_⟩
      · intro l hl
        simp only [chooseList, List.mem_append, List.mem_map] at hl
        rcases hl with ⟨l', hl', rfl⟩ | hl
        · rcases h1_mem l' hl' with ⟨hn, hlen, hsub⟩
          have hxnot : x ∉ l' := fun hx => hxs.1 (List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hx)))
          refine ⟨List.nodup_cons.mpr ⟨hxnot, hn⟩, by simp [hlen], ?_⟩
          intro y hy
          simp only [List.toFinset_cons, Finset.mem_insert] at hy ⊢
          rcases hy with rfl | hy'
          · exact Or.inl rfl
          · exact Or.inr (hsub hy')
        · rcases h2_mem l hl with ⟨hn, hlen, hsub⟩
          exact ⟨hn, hlen, hsub.trans (by simp)⟩
      · simp only [chooseList, List.map_append, List.map_map, List.nodup_append]
        refine ⟨?_, h2_nodup, ?_⟩
        · -- Prove `(chooseList k xs).map (fun l => insert x l.toFinset)` is Nodup directly:
          rw [show (List.toFinset ∘ fun l => x :: l) = (fun S => insert x S) ∘ List.toFinset by
            funext l; simp]
          rw [← List.map_map]
          refine List.Nodup.map_on ?_ h1_nodup
          intro S₁ hS₁ S₂ hS₂ heq
          rcases List.mem_map.mp hS₁ with ⟨l₁, hl₁, rfl⟩
          rcases List.mem_map.mp hS₂ with ⟨l₂, hl₂, rfl⟩
          have hx1 : x ∉ l₁.toFinset := fun h => hxs.1 (List.mem_toFinset.mp ((h1_mem l₁ hl₁).2.2 h))
          have hx2 : x ∉ l₂.toFinset := fun h => hxs.1 (List.mem_toFinset.mp ((h1_mem l₂ hl₂).2.2 h))
          have := congrArg (fun U => U.erase x) heq
          simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
        · intro S hS1 T hT2 hST
          subst hST
          rcases List.mem_map.mp hS1 with ⟨l₁, hl₁, rfl⟩
          rcases List.mem_map.mp hT2 with ⟨l₂, hl₂, hEq⟩
          have hx_in : x ∈ (x :: l₁).toFinset := by simp
          dsimp only [Function.comp_apply] at hEq
          rw [← hEq] at hx_in
          exact hxs.1 (List.mem_toFinset.mp ((h2_mem l₂ hl₂).2.2 hx_in))
      · intro S hS hSc
        by_cases hxS : x ∈ S
        · have hsub : S.erase x ⊆ xs.toFinset := by
            intro y hy
            rcases Finset.mem_erase.mp hy with ⟨hyx, hyS⟩
            have := hS hyS
            simp only [List.toFinset_cons, Finset.mem_insert] at this
            exact this.resolve_left hyx
          have hcard : (S.erase x).card = k := by
            rw [Finset.card_erase_of_mem hxS, hSc]; simp
          rcases h1_surj (S.erase x) hsub hcard with ⟨l, hl, hle⟩
          exact ⟨x :: l, List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩), by
            rw [List.toFinset_cons, hle, Finset.insert_erase hxS]⟩
        · have hsub : S ⊆ xs.toFinset := by
            intro y hy
            have := hS hy
            simp only [List.toFinset_cons, Finset.mem_insert] at this
            exact this.resolve_left (fun h => hxS (h ▸ hy))
          rcases h2_surj S hsub hSc with ⟨l, hl, hle⟩
          exact ⟨l, List.mem_append_right _ hl, hle⟩

/-- The tail coordinates `{2, 3, 4, 5, 6, 7, 8, 9}` as a list and as a finset. -/
def tail8 : List (Fin 10) := [2, 3, 4, 5, 6, 7, 8, 9]
def tail8Set : Finset (Fin 10) := {2, 3, 4, 5, 6, 7, 8, 9}

lemma tail8_nodup : tail8.Nodup := by decide
lemma tail8_toFinset : tail8.toFinset = tail8Set := by decide

/-- Pure-kernel bucket count `N_{u, k}` of independent sets `I` with `I ∩ {0, 1} = u` and
`|I ∩ {2..9}| = k`. -/
def bucketCount (u : List (Fin 10)) (k : ℕ) : ℕ :=
  ((chooseList k tail8).filter (fun l => listIndep (u ++ l))).length

/-- Exact correspondence between `bucketCount u k` and the Finset count of independent sets
in `matroid10` with `I ∩ {0, 1} = u.toFinset` and `(I ∩ tail8Set).card = k`. -/
lemma bucketCount_eq_card (u : List (Fin 10)) (hu_nodup : u.Nodup)
    (hu_sub : u.toFinset ⊆ ({0, 1} : Finset (Fin 10))) (k : ℕ) :
    bucketCount u k =
      ((Finset.univ : Finset (Finset (Fin 10))).filter
        (fun I => matroid10.Indep I ∧ I ∩ ({0, 1} : Finset (Fin 10)) = u.toFinset ∧
          (I ∩ tail8Set).card = k)).card := by
  have hdisj_u_tail : Disjoint u.toFinset tail8Set := by
    refine Finset.disjoint_left.mpr fun x hxu hxt => ?_
    have h01 := hu_sub hxu
    have hdisj01 : Disjoint ({0, 1} : Finset (Fin 10)) tail8Set := by decide
    exact Finset.disjoint_left.mp hdisj01 h01 hxt
  have hpart : ({0, 1} : Finset (Fin 10)) ∪ tail8Set = Finset.univ := by decide
  rcases chooseList_spec k tail8 tail8_nodup with ⟨hcl_mem, hcl_nodup, hcl_surj⟩
  rw [tail8_toFinset] at hcl_mem hcl_surj
  let fl := (chooseList k tail8).filter (fun l => listIndep (u ++ l))
  have hfl_nodup_fin : (fl.map (fun l => u.toFinset ∪ l.toFinset)).Nodup := by
    have h1 : (fl.map List.toFinset).Nodup := hcl_nodup.sublist (List.filter_sublist.map _)
    rw [show (fun l : List (Fin 10) => u.toFinset ∪ l.toFinset) =
      (fun S => u.toFinset ∪ S) ∘ List.toFinset from rfl, ← List.map_map]
    refine List.Nodup.map_on ?_ h1
    intro S₁ hS₁ S₂ hS₂ heq
    rcases List.mem_map.mp hS₁ with ⟨l₁, hl₁, rfl⟩
    rcases List.mem_map.mp hS₂ with ⟨l₂, hl₂, rfl⟩
    have hl₁' : l₁ ∈ chooseList k tail8 := (List.mem_filter.mp hl₁).1
    have hl₂' : l₂ ∈ chooseList k tail8 := (List.mem_filter.mp hl₂).1
    have hd1 : Disjoint u.toFinset l₁.toFinset :=
      Finset.disjoint_of_subset_right (hcl_mem l₁ hl₁').2.2 hdisj_u_tail
    have hd2 : Disjoint u.toFinset l₂.toFinset :=
      Finset.disjoint_of_subset_right (hcl_mem l₂ hl₂').2.2 hdisj_u_tail
    ext x
    have hx := Finset.ext_iff.mp heq x
    simp only [Finset.mem_union] at hx
    by_cases hxu : x ∈ u.toFinset
    · constructor <;> intro hxl <;> exfalso
      · exact Finset.disjoint_left.mp hd1 hxu hxl
      · exact Finset.disjoint_left.mp hd2 hxu hxl
    · simpa [hxu] using hx
  have hfl_eq : (fl.map (fun l => u.toFinset ∪ l.toFinset)).toFinset =
      (Finset.univ : Finset (Finset (Fin 10))).filter
        (fun I => matroid10.Indep I ∧ I ∩ ({0, 1} : Finset (Fin 10)) = u.toFinset ∧
          (I ∩ tail8Set).card = k) := by
    ext I
    simp only [List.mem_toFinset, List.mem_map, fl, List.mem_filter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l, ⟨hl_cl, hl_ind⟩, rfl⟩
      rcases hcl_mem l hl_cl with ⟨hl_nodup, hl_len, hl_sub⟩
      have hdisj_ul : List.Disjoint u l := fun x hxu hxl =>
        Finset.disjoint_left.mp hdisj_u_tail (List.mem_toFinset.mpr hxu) (hl_sub (List.mem_toFinset.mpr hxl))
      have hul_nodup : (u ++ l).Nodup :=
        List.nodup_append.mpr ⟨hu_nodup, hl_nodup, fun a ha b hb hab => hdisj_ul ha (hab ▸ hb)⟩
      have hind : matroid10.Indep (u.toFinset ∪ l.toFinset) := by
        rw [← List.toFinset_append]
        exact (listIndep_iff_matroid10_indep (u ++ l) hul_nodup).mp hl_ind
      have hinter01 : (u.toFinset ∪ l.toFinset) ∩ ({0, 1} : Finset (Fin 10)) = u.toFinset := by
        have hd_l01 : Disjoint l.toFinset ({0, 1} : Finset (Fin 10)) := by
          have hdisj01 : Disjoint ({0, 1} : Finset (Fin 10)) tail8Set := by decide
          exact (Finset.disjoint_of_subset_right hl_sub hdisj01).symm
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hu_sub,
          Finset.disjoint_iff_inter_eq_empty.mp hd_l01, Finset.union_empty]
      have hinter8 : (u.toFinset ∪ l.toFinset) ∩ tail8Set = l.toFinset := by
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj_u_tail,
          Finset.empty_union, Finset.inter_eq_left.mpr hl_sub]
      refine ⟨hind, hinter01, ?_⟩
      rw [hinter8, List.toFinset_card_of_nodup hl_nodup, hl_len]
    · rintro ⟨hIind, hI01, hI8c⟩
      rcases hcl_surj (I ∩ tail8Set) Finset.inter_subset_right hI8c with ⟨l, hl_cl, hleq⟩
      rcases hcl_mem l hl_cl with ⟨hl_nodup, _, hl_sub⟩
      have hIeq : u.toFinset ∪ l.toFinset = I := by
        rw [hleq, ← hI01, ← Finset.inter_union_distrib_left, hpart, Finset.inter_univ]
      have hdisj_ul : List.Disjoint u l := fun x hxu hxl =>
        Finset.disjoint_left.mp hdisj_u_tail (List.mem_toFinset.mpr hxu) (hl_sub (List.mem_toFinset.mpr hxl))
      have hul_nodup : (u ++ l).Nodup :=
        List.nodup_append.mpr ⟨hu_nodup, hl_nodup, fun a ha b hb hab => hdisj_ul ha (hab ▸ hb)⟩
      have hl_ind : listIndep (u ++ l) = true := by
        rw [listIndep_iff_matroid10_indep (u ++ l) hul_nodup, List.toFinset_append, hIeq]
        exact hIind
      exact ⟨l, ⟨hl_cl, hl_ind⟩, hIeq⟩
  rw [← hfl_eq, List.toFinset_card_of_nodup hfl_nodup_fin, List.length_map]; rfl

/-- Pure-kernel certification of all 20 bucket counts `N_{u, k}` of `matroid10` (by `rfl`). -/
lemma matroid10_bucket_counts :
    bucketCount [] 0 = 1 ∧ bucketCount [] 1 = 8 ∧ bucketCount [] 2 = 26 ∧
    bucketCount [] 3 = 44 ∧ bucketCount [] 4 = 32 ∧
    bucketCount [0] 0 = 1 ∧ bucketCount [0] 1 = 8 ∧ bucketCount [0] 2 = 20 ∧
    bucketCount [0] 3 = 16 ∧ bucketCount [0] 4 = 0 ∧
    bucketCount [1] 0 = 1 ∧ bucketCount [1] 1 = 8 ∧ bucketCount [1] 2 = 26 ∧
    bucketCount [1] 3 = 36 ∧ bucketCount [1] 4 = 0 ∧
    bucketCount [0, 1] 0 = 1 ∧ bucketCount [0, 1] 1 = 8 ∧ bucketCount [0, 1] 2 = 20 ∧
    bucketCount [0, 1] 3 = 0 ∧ bucketCount [0, 1] 4 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every independent set of `matroid10` has cardinality `≤ 4` (since `matroid10` has rank `≤ 4`). -/
lemma matroid10_indep_card_le_four {I : Finset (Fin 10)} (hI : matroid10.Indep I) : I.card ≤ 4 := by
  have hrk := vectorMatroid_rk_le vec10 I
  unfold FinMatroid.Indep matroid10 at hI
  omega

/-- Partition of all independent sets of `matroid10` into the 20 buckets `(u, k)` (`u ⊆ {0, 1}`, `k ≤ 4`). -/
lemma matroid10_sum_over_indep {β : Type*} [AddCommMonoid β]
    (g : Finset (Fin 10) → ℕ → β) :
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin 10))).filter matroid10.Indep,
      g (I ∩ ({0, 1} : Finset (Fin 10))) (I ∩ tail8Set).card =
    ∑ u ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 10))),
      ∑ k ∈ Finset.range 5,
        ((Finset.univ : Finset (Finset (Fin 10))).filter
          (fun I => matroid10.Indep I ∧ I ∩ ({0, 1} : Finset (Fin 10)) = u ∧
            (I ∩ tail8Set).card = k)).card • g u k := by
  let S_ind := (Finset.univ : Finset (Finset (Fin 10))).filter matroid10.Indep
  have h1 : ∑ I ∈ S_ind, g (I ∩ ({0, 1} : Finset (Fin 10))) (I ∩ tail8Set).card =
      ∑ u ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 10))),
        ∑ k ∈ Finset.range 5,
          ∑ _I ∈ S_ind.filter (fun I => I ∩ ({0, 1} : Finset (Fin 10)) = u ∧ (I ∩ tail8Set).card = k),
            g u k := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := S_ind)
      (t := ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 10))) ×ˢ Finset.range 5)
      (g := fun I => (I ∩ ({0, 1} : Finset (Fin 10)), (I ∩ tail8Set).card))
      (f := fun I => g (I ∩ ({0, 1} : Finset (Fin 10))) (I ∩ tail8Set).card)
      (fun I hI => by
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · have hsub : I ∩ ({0, 1} : Finset (Fin 10)) ⊆ ({0, 1} : Finset (Fin 10)) := Finset.inter_subset_right
          have hpow : ({0, 1} : Finset (Fin 10)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
          rw [← hpow]; exact Finset.mem_powerset.mpr hsub
        · rw [Finset.mem_range]
          have hle := (Finset.card_le_card (Finset.inter_subset_left (s₁ := I) (s₂ := tail8Set))).trans
            (matroid10_indep_card_le_four (Finset.mem_filter.mp hI).2)
          omega)
    rw [← hfib, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
    have hfil : S_ind.filter (fun I => (I ∩ ({0, 1} : Finset (Fin 10)), (I ∩ tail8Set).card) = (u, k)) =
        S_ind.filter (fun I => I ∩ ({0, 1} : Finset (Fin 10)) = u ∧ (I ∩ tail8Set).card = k) := by
      ext I; simp
    rw [hfil]
    refine Finset.sum_congr rfl fun I hI => ?_
    rcases (Finset.mem_filter.mp hI).2 with ⟨hIu, hIk⟩
    rw [hIu, hIk]
  rw [h1]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_const]
  congr 2
  ext I; simp [S_ind]

/-- Exact bucket-sum evaluation lemma for any function of `(I ∩ {0, 1}, |I ∩ {2..9}|)`. -/
lemma matroid10_sum_bucket_eval {β : Type*} [AddCommMonoid β]
    (g : Finset (Fin 10) → ℕ → β) :
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin 10))).filter matroid10.Indep,
      g (I ∩ ({0, 1} : Finset (Fin 10))) (I ∩ tail8Set).card =
    (1 • g ∅ 0 + 8 • g ∅ 1 + 26 • g ∅ 2 + 44 • g ∅ 3 + 32 • g ∅ 4) +
    (1 • g {0} 0 + 8 • g {0} 1 + 20 • g {0} 2 + 16 • g {0} 3) +
    (1 • g {1} 0 + 8 • g {1} 1 + 26 • g {1} 2 + 36 • g {1} 3) +
    (1 • g {0, 1} 0 + 8 • g {0, 1} 1 + 20 • g {0, 1} 2) := by
  rw [matroid10_sum_over_indep]
  have hbc := matroid10_bucket_counts
  have hc0 : ∀ k, ((Finset.univ : Finset (Finset (Fin 10))).filter
      (fun I => matroid10.Indep I ∧ I ∩ ({0, 1} : Finset (Fin 10)) = ∅ ∧ (I ∩ tail8Set).card = k)).card =
      bucketCount [] k := fun k => (bucketCount_eq_card [] (by decide) (by decide) k).symm
  have hc1 : ∀ k, ((Finset.univ : Finset (Finset (Fin 10))).filter
      (fun I => matroid10.Indep I ∧ I ∩ ({0, 1} : Finset (Fin 10)) = {0} ∧ (I ∩ tail8Set).card = k)).card =
      bucketCount [0] k := fun k => (bucketCount_eq_card [0] (by decide) (by decide) k).symm
  have hc2 : ∀ k, ((Finset.univ : Finset (Finset (Fin 10))).filter
      (fun I => matroid10.Indep I ∧ I ∩ ({0, 1} : Finset (Fin 10)) = {1} ∧ (I ∩ tail8Set).card = k)).card =
      bucketCount [1] k := fun k => (bucketCount_eq_card [1] (by decide) (by decide) k).symm
  have hc3 : ∀ k, ((Finset.univ : Finset (Finset (Fin 10))).filter
      (fun I => matroid10.Indep I ∧ I ∩ ({0, 1} : Finset (Fin 10)) = {0, 1} ∧ (I ∩ tail8Set).card = k)).card =
      bucketCount [0, 1] k := fun k => (bucketCount_eq_card [0, 1] (by decide) (by decide) k).symm
  have hsum4 : ∀ f : Finset (Fin 10) → β,
      ∑ u ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 10))), f u =
      f ∅ + f {0} + f {1} + f {0, 1} := by
    intro f
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    abel
  have hsum5 : ∀ f : ℕ → β, ∑ k ∈ Finset.range 5, f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
    intro f; simp [Finset.sum_range_succ]
  rw [hsum4]
  simp_rw [hsum5, hc0, hc1, hc2, hc3, hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2.1, hbc.2.2.2.2.1,
    hbc.2.2.2.2.2.1, hbc.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.2.1,
    hbc.2.2.2.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.2.2.2.2.1,
    hbc.2.2.2.2.2.2.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hbc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hbc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hbc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    zero_smul, add_zero]

/-- Exact trace counts on `A = {2..9}`: `b_A = 111`, `b_{A ∪ {0}} = 156`, `b_{A ∪ {1}} = 182`, `b_E = 256`. -/
theorem delta10_trace_counts :
    delta10.traceCount tail8Set = 111 ∧
    delta10.traceCount (insert 0 tail8Set) = 156 ∧
    delta10.traceCount (insert 1 tail8Set) = 182 ∧
    delta10.traceCount Finset.univ = 256 := by
  have hcount : ∀ U : Finset (Fin 10),
      delta10.traceCount (U ∪ tail8Set) =
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin 10))).filter matroid10.Indep,
          if I ∩ ({0, 1} : Finset (Fin 10)) ⊆ U then 1 else 0 := by
    intro U
    rw [delta10, matroidIndepDeltaMatroid_traceCount]
    have hsub_iff : ∀ I : Finset (Fin 10),
        I ⊆ U ∪ tail8Set ↔ I ∩ ({0, 1} : Finset (Fin 10)) ⊆ U := by
      intro I
      have hpart : ({0, 1} : Finset (Fin 10)) ∪ tail8Set = Finset.univ := by decide
      have hdisj : Disjoint ({0, 1} : Finset (Fin 10)) tail8Set := by decide
      constructor
      · intro hsub x hx
        rcases Finset.mem_inter.mp hx with ⟨hxI, hx01⟩
        exact (Finset.mem_union.mp (hsub hxI)).resolve_right
          (fun hxt => Finset.disjoint_left.mp hdisj hx01 hxt)
      · intro hsub x hxI
        by_cases hx01 : x ∈ ({0, 1} : Finset (Fin 10))
        · exact Finset.mem_union_left _ (hsub (Finset.mem_inter.mpr ⟨hxI, hx01⟩))
        · have hxt : x ∈ tail8Set := by
            have hxU : x ∈ ({0, 1} : Finset (Fin 10)) ∪ tail8Set := by rw [hpart]; exact Finset.mem_univ x
            exact (Finset.mem_union.mp hxU).resolve_left hx01
          exact Finset.mem_union_right _ hxt
    have hfil : (Finset.univ : Finset (Finset (Fin 10))).filter (fun I => matroid10.Indep I ∧ I ⊆ U ∪ tail8Set) =
        ((Finset.univ : Finset (Finset (Fin 10))).filter matroid10.Indep).filter
          (fun I => I ∩ ({0, 1} : Finset (Fin 10)) ⊆ U) := by
      ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsub_iff]
    rw [hfil, Finset.card_eq_sum_ones, Finset.sum_filter]
  have heval : ∀ U : Finset (Fin 10),
      delta10.traceCount (U ∪ tail8Set) =
        (1 • (if (∅ : Finset (Fin 10)) ⊆ U then 1 else 0) +
         8 • (if (∅ : Finset (Fin 10)) ⊆ U then 1 else 0) +
         26 • (if (∅ : Finset (Fin 10)) ⊆ U then 1 else 0) +
         44 • (if (∅ : Finset (Fin 10)) ⊆ U then 1 else 0) +
         32 • (if (∅ : Finset (Fin 10)) ⊆ U then 1 else 0)) +
        (1 • (if ({0} : Finset (Fin 10)) ⊆ U then 1 else 0) +
         8 • (if ({0} : Finset (Fin 10)) ⊆ U then 1 else 0) +
         20 • (if ({0} : Finset (Fin 10)) ⊆ U then 1 else 0) +
         16 • (if ({0} : Finset (Fin 10)) ⊆ U then 1 else 0)) +
        (1 • (if ({1} : Finset (Fin 10)) ⊆ U then 1 else 0) +
         8 • (if ({1} : Finset (Fin 10)) ⊆ U then 1 else 0) +
         26 • (if ({1} : Finset (Fin 10)) ⊆ U then 1 else 0) +
         36 • (if ({1} : Finset (Fin 10)) ⊆ U then 1 else 0)) +
        (1 • (if ({0, 1} : Finset (Fin 10)) ⊆ U then 1 else 0) +
         8 • (if ({0, 1} : Finset (Fin 10)) ⊆ U then 1 else 0) +
         20 • (if ({0, 1} : Finset (Fin 10)) ⊆ U then 1 else 0)) := fun U => by
    rw [hcount U]
    exact matroid10_sum_bucket_eval (fun u _ => if u ⊆ U then 1 else 0)
  have hu0 : (∅ : Finset (Fin 10)) ∪ tail8Set = tail8Set := by simp
  have hu1 : ({0} : Finset (Fin 10)) ∪ tail8Set = insert 0 tail8Set := by simp
  have hu2 : ({1} : Finset (Fin 10)) ∪ tail8Set = insert 1 tail8Set := by simp
  have hu3 : ({0, 1} : Finset (Fin 10)) ∪ tail8Set = Finset.univ := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hu0, heval]; decide
  · rw [← hu1, heval]; decide
  · rw [← hu2, heval]; decide
  · rw [← hu3, heval]; decide

/-- Exact independent-set counts `(a_0, ..., a_10)` of `delta10` (Section 4.2). -/
theorem delta10_indepCounts :
    delta10.indepCount 0 = 1 ∧ delta10.indepCount 1 = 20 ∧
    delta10.indepCount 2 = 178 ∧ delta10.indepCount 3 = 922 ∧
    delta10.indepCount 4 = 3044 ∧ delta10.indepCount 5 = 6602 ∧
    delta10.indepCount 6 = 9470 ∧ delta10.indepCount 7 = 8878 ∧
    delta10.indepCount 8 = 5227 ∧ delta10.indepCount 9 = 1754 ∧
    delta10.indepCount 10 = 256 := by
  have hcard_split : ∀ I : Finset (Fin 10),
      I.card = (I ∩ ({0, 1} : Finset (Fin 10))).card + (I ∩ tail8Set).card := by
    intro I
    have hpart : ({0, 1} : Finset (Fin 10)) ∪ tail8Set = Finset.univ := by decide
    have hdisj : Disjoint (I ∩ ({0, 1} : Finset (Fin 10))) (I ∩ tail8Set) := by
      have hd : Disjoint ({0, 1} : Finset (Fin 10)) tail8Set := by decide
      exact hd.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left, hpart, Finset.inter_univ]
  have hformula : ∀ k : ℕ, delta10.indepCount k =
      let f : Finset (Fin 10) → ℕ → ℕ := fun u m =>
        if u.card + m ≤ k then Nat.choose (10 - (u.card + m)) (k - (u.card + m)) else 0
      (1 • f ∅ 0 + 8 • f ∅ 1 + 26 • f ∅ 2 + 44 • f ∅ 3 + 32 • f ∅ 4) +
      (1 • f {0} 0 + 8 • f {0} 1 + 20 • f {0} 2 + 16 • f {0} 3) +
      (1 • f {1} 0 + 8 • f {1} 1 + 26 • f {1} 2 + 36 • f {1} 3) +
      (1 • f {0, 1} 0 + 8 • f {0, 1} 1 + 20 • f {0, 1} 2) := by
    intro k
    rw [delta10, matroidIndepDeltaMatroid_indepCount]
    refine (Finset.sum_congr rfl fun I _ => by rw [hcard_split I]).trans ?_
    exact matroid10_sum_bucket_eval (fun u m =>
      if u.card + m ≤ k then Nat.choose (10 - (u.card + m)) (k - (u.card + m)) else 0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hformula]; decide)

/-- **Theorem 2(b), derivative obstruction:** Differentiating `selectedPoly delta10` by
`∏_{i ∈ {2..9}} ∂_{w_i}` yields `111 z² + 156 z w_0 + 182 z w_1 + 256 w_0 w_1`, whose `(z, w_0, w_1)`
Hessian has determinant `-12288 < 0` and two positive eigenvalues, so `selectedPoly delta10` is
NOT Lorentzian. -/
theorem delta10_selectedPoly_not_lorentzian :
    let γA : Option (Fin 10) →₀ ℕ := ∑ i ∈ tail8Set, Finsupp.single (Option.some i) 1
    let idx3 : Fin 3 → Option (Fin 10) := ![none, Option.some 0, Option.some 1]
    let H3 := (quadHessian (pderivMulti γA (selectedPoly delta10))).submatrix idx3 idx3
    H3.det = -12288 ∧
    ¬ AtMostOnePosEig (quadHessian (pderivMulti γA (selectedPoly delta10))) ∧
    ¬ IsLorentzian 10 (selectedPoly delta10) := by
  intro γA idx3 H3
  have hγA_none : γA none = 0 := by
    simp only [γA, finsupp_sum_apply]
    exact Finset.sum_eq_zero fun i _ => by simp [Finsupp.single_eq_of_ne]
  have hγA_some : ∀ i : Fin 10, γA (Option.some i) = if i ∈ tail8Set then 1 else 0 := by
    intro i
    simp only [γA, finsupp_sum_apply, Finsupp.single_apply]
    by_cases hi : i ∈ tail8Set
    · rw [ite_eq_left_iff.mpr (fun h => absurd hi h), Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd hi h
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji]
  have hγA_deg : γA.degree = 8 := by
    rw [degree_eq_sum, Fintype.sum_option, hγA_none, zero_add]
    simp_rw [hγA_some]
    have hsum : (∑ i : Fin 10, if i ∈ tail8Set then (1 : ℕ) else 0) = tail8Set.card := by simp
    rw [hsum]; decide
  -- Compute exact `pderivMulti γA` coefficients on monomials with degree 2!
  have hcoeff_quad : ∀ β : Option (Fin 10) →₀ ℕ,
      (pderivMulti γA (selectedPoly delta10)).coeff β =
        (selectedPoly delta10).coeff (β + γA) *
          ∏ i ∈ tail8Set, ((β (Option.some i) + 1 : ℕ) : ℝ) := by
    intro β
    rw [coeff_pderivMulti]
    congr 1
    rw [Fintype.prod_option, hγA_none, Nat.descFactorial_zero, Nat.cast_one, one_mul]
    have hpt : ∀ i : Fin 10,
        (Nat.descFactorial (β (Option.some i) + γA (Option.some i)) (γA (Option.some i)) : ℝ) =
        if i ∈ tail8Set then ((β (Option.some i) + 1 : ℕ) : ℝ) else 1 := by
      intro i; rw [hγA_some i]
      split_ifs <;> simp
    simp_rw [hpt, Finset.prod_ite, Finset.prod_const_one, mul_one]
    have hfil : Finset.univ.filter (fun i : Fin 10 => i ∈ tail8Set) = tail8Set := by ext i; simp
    rw [hfil]
  have hprod_one : ∀ β : Option (Fin 10) →₀ ℕ, (∀ i ∈ tail8Set, β (Option.some i) = 0) →
      ∏ i ∈ tail8Set, ((β (Option.some i) + 1 : ℕ) : ℝ) = 1 := by
    intro β h0
    refine Finset.prod_eq_one fun i hi => by simp [h0 i hi]
  have htr := delta10_trace_counts
  -- Compute all 6 upper-triangular entries of `H3`!
  have h00 : H3 0 0 = 222 := by
    change quadHessian (pderivMulti γA (selectedPoly delta10)) none none = 222
    rw [quadHessian_apply, ite_eq_left_iff.mpr (fun h => absurd rfl h), hcoeff_quad,
      hprod_one _ (fun i _ => by simp), mul_one]
    have hexp : Finsupp.single (none : Option (Fin 10)) 2 + γA = selectedExp (n := 10) tail8Set := by
      ext a; cases a with
      | none => rw [selectedExp_none]; simp [hγA_none]; decide
      | some i => rw [selectedExp_some]; simp [hγA_some]
    rw [hexp, selectedPoly_coeff_selectedExp, htr.1]; norm_num
  have h01 : H3 0 1 = 156 := by
    change quadHessian (pderivMulti γA (selectedPoly delta10)) none (Option.some 0) = 156
    rw [quadHessian_apply, ite_eq_right_iff.mpr (by simp), hcoeff_quad]
    have h0_not : (0 : Fin 10) ∉ tail8Set := by decide
    rw [hprod_one _ (fun i hi => by
      have hne : i ≠ 0 := fun h => h0_not (h ▸ hi)
      simp [hne]), mul_one]
    have hexp : Finsupp.single (none : Option (Fin 10)) 1 + Finsupp.single (Option.some 0) 1 + γA =
        selectedExp (n := 10) (insert 0 tail8Set) := by
      ext a; cases a with
      | none => rw [selectedExp_none]; simp [hγA_none]; decide
      | some i =>
        rw [selectedExp_some]; simp only [Finsupp.add_apply, Finsupp.single_apply, hγA_some,
          Finset.mem_insert]
        by_cases hi0 : i = 0
        · subst hi0; simp [h0_not]
        · simp [hi0, Ne.symm hi0]
    rw [hexp, selectedPoly_coeff_selectedExp, htr.2.1]; norm_num
  have h02 : H3 0 2 = 182 := by
    change quadHessian (pderivMulti γA (selectedPoly delta10)) none (Option.some 1) = 182
    rw [quadHessian_apply, ite_eq_right_iff.mpr (by simp), hcoeff_quad]
    have h1_not : (1 : Fin 10) ∉ tail8Set := by decide
    rw [hprod_one _ (fun i hi => by
      have hne : i ≠ 1 := fun h => h1_not (h ▸ hi)
      simp [hne]), mul_one]
    have hexp : Finsupp.single (none : Option (Fin 10)) 1 + Finsupp.single (Option.some 1) 1 + γA =
        selectedExp (n := 10) (insert 1 tail8Set) := by
      ext a; cases a with
      | none => rw [selectedExp_none]; simp [hγA_none]; decide
      | some i =>
        rw [selectedExp_some]; simp only [Finsupp.add_apply, Finsupp.single_apply, hγA_some,
          Finset.mem_insert]
        by_cases hi1 : i = 1
        · subst hi1; simp [h1_not]
        · simp [hi1, Ne.symm hi1]
    rw [hexp, selectedPoly_coeff_selectedExp, htr.2.2.1]; norm_num
  have h11 : H3 1 1 = 0 := by
    change quadHessian (pderivMulti γA (selectedPoly delta10)) (Option.some 0) (Option.some 0) = 0
    rw [quadHessian_apply, ite_eq_left_iff.mpr (fun h => absurd rfl h), hcoeff_quad]
    have hc0 : (selectedPoly delta10).coeff (Finsupp.single (Option.some 0) 2 + γA) = 0 := by
      unfold selectedPoly; rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun S _ => ?_
      rw [MvPolynomial.coeff_C_mul, selectedExp_monomial, MvPolynomial.coeff_monomial]
      have hne : selectedExp (n := 10) S ≠ Finsupp.single (Option.some 0) 2 + γA := by
        intro heq
        have h0 := congrFun (congrArg DFunLike.coe heq) (Option.some 0)
        rw [selectedExp_some] at h0
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h0
        split_ifs at h0 <;> omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    rw [hc0, zero_mul, mul_zero]
  have h22 : H3 2 2 = 0 := by
    change quadHessian (pderivMulti γA (selectedPoly delta10)) (Option.some 1) (Option.some 1) = 0
    rw [quadHessian_apply, ite_eq_left_iff.mpr (fun h => absurd rfl h), hcoeff_quad]
    have hc0 : (selectedPoly delta10).coeff (Finsupp.single (Option.some 1) 2 + γA) = 0 := by
      unfold selectedPoly; rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun S _ => ?_
      rw [MvPolynomial.coeff_C_mul, selectedExp_monomial, MvPolynomial.coeff_monomial]
      have hne : selectedExp (n := 10) S ≠ Finsupp.single (Option.some 1) 2 + γA := by
        intro heq
        have h1 := congrFun (congrArg DFunLike.coe heq) (Option.some 1)
        rw [selectedExp_some] at h1
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
        split_ifs at h1 <;> omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    rw [hc0, zero_mul, mul_zero]
  have h12 : H3 1 2 = 256 := by
    change quadHessian (pderivMulti γA (selectedPoly delta10)) (Option.some 0) (Option.some 1) = 256
    rw [quadHessian_apply, ite_eq_right_iff.mpr (by simp), hcoeff_quad]
    have h0_not : (0 : Fin 10) ∉ tail8Set := by decide
    have h1_not : (1 : Fin 10) ∉ tail8Set := by decide
    rw [hprod_one _ (fun i hi => by
      have hne0 : i ≠ 0 := fun h => h0_not (h ▸ hi)
      have hne1 : i ≠ 1 := fun h => h1_not (h ▸ hi)
      simp [hne0, hne1]), mul_one]
    have hexp : Finsupp.single (Option.some 0) 1 + Finsupp.single (Option.some 1) 1 + γA =
        selectedExp (n := 10) Finset.univ := by
      ext a; cases a with
      | none => rw [selectedExp_none]; simp [hγA_none]
      | some i =>
        rw [selectedExp_some]; simp only [Finsupp.add_apply, Finsupp.single_apply, hγA_some,
          Finset.mem_univ, ite_true]
        fin_cases i <;> decide
    rw [hexp, selectedPoly_coeff_selectedExp, htr.2.2.2]; norm_num
  have hH3_sym : ∀ i j : Fin 3, H3 j i = H3 i j := fun i j => by
    have hT : (quadHessian (pderivMulti γA (selectedPoly delta10)))ᵀ =
        quadHessian (pderivMulti γA (selectedPoly delta10)) :=
      (isHermitian_iff_transpose_eq _).mp (quadHessian_isHermitian _)
    exact congrFun (congrFun hT (idx3 i)) (idx3 j)
  have h10 : H3 1 0 = 156 := (hH3_sym 0 1).trans h01
  have h20 : H3 2 0 = 182 := (hH3_sym 0 2).trans h02
  have h21 : H3 2 1 = 256 := (hH3_sym 1 2).trans h12
  have hdet : H3.det = -12288 := by
    rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    norm_num
  have hnot_H3 : ¬ AtMostOnePosEig H3 :=
    not_atMostOnePosEig_three_by_three_zero_diag h00 h01 h02 h10 h11 h12 h20 h21 h22
      (by norm_num) (by norm_num)
  have hnot_full : ¬ AtMostOnePosEig (quadHessian (pderivMulti γA (selectedPoly delta10))) :=
    fun h => hnot_H3 (atMostOnePosEig_submatrix h idx3)
  refine ⟨hdet, hnot_full, fun hLor => hnot_full (hLor.2.2.2 (by omega) γA hγA_deg)⟩

/-- **Theorem 2(b), undifferentiated Hessian obstruction at `v10 = (1, 1, 1, 10^4, ..., 10^4)`:**
The `(z, w_0, w_1)` principal minor `[[p, h, r], [h, 0, d], [r, d, 0]]` satisfies exact integer
identities with `d > 0` and
`2 * h * r - p * d = -420765180347936221075035648659601431481738588632691699306474237408 < 0`,
so `hessianAt (selectedPoly delta10) v10` fails `AtMostOnePosEig` (and `ExactlyOnePosEig`). -/
theorem delta10_undifferentiated_hessian_obstruction :
    let v10 : Option (Fin 10) → ℝ := fun a =>
      match a with
      | none => 1
      | Option.some i => if i = 0 ∨ i = 1 then 1 else 10000
    let idx3 : Fin 3 → Option (Fin 10) := ![none, Option.some 0, Option.some 1]
    let H3 := (hessianAt (selectedPoly delta10) v10).submatrix idx3 idx3
    (∀ a, 0 < v10 a) ∧
    H3 0 0 = 22270125487364619537411722874240602 ∧
    H3 0 1 = 15630812256209817792424406607040050 ∧
    H3 0 2 = 18233533126337827292760410807040050 ∧
    H3 1 2 = 25614163316427232921544042800640004 ∧
    H3 1 1 = 0 ∧ H3 2 2 = 0 ∧
    2 * H3 0 1 * H3 0 2 - H3 0 0 * H3 1 2 =
      -420765180347936221075035648659601431481738588632691699306474237408 ∧
    ¬ AtMostOnePosEig (hessianAt (selectedPoly delta10) v10) := by
  intro v10 idx3 H3
  have hv10_pos : ∀ a, 0 < v10 a := by
    intro a; cases a with
    | none => norm_num [v10]
    | some i => dsimp only [v10]; split_ifs <;> norm_num
  -- Factor each summand `T_I = g_{I ∩ {0,1}}(z, w_0, w_1) * F_{I ∩ tail8Set}(z, w_2..9)`!
  let L : ℝ := 10000
  let tailPoly (J : Finset (Fin 10)) : MvPolynomial (Option (Fin 10)) ℝ :=
    (∏ j ∈ J, X (Option.some j)) * ∏ j ∈ tail8Set \ J, (X (none : Option (Fin 10)) + X (Option.some j))
  let headPoly (u : Finset (Fin 10)) : MvPolynomial (Option (Fin 10)) ℝ :=
    (∏ j ∈ u, X (Option.some j)) * ∏ j ∈ ({0, 1} : Finset (Fin 10)) \ u, (X (none : Option (Fin 10)) + X (Option.some j))
  have hfactor : ∀ I : Finset (Fin 10),
      (∏ j ∈ I, (X (Option.some j) : MvPolynomial (Option (Fin 10)) ℝ)) *
        ∏ j ∈ Finset.univ \ I, (X (none : Option (Fin 10)) + X (Option.some j)) =
      headPoly (I ∩ ({0, 1} : Finset (Fin 10))) * tailPoly (I ∩ tail8Set) := by
    intro I
    have hpart : ({0, 1} : Finset (Fin 10)) ∪ tail8Set = Finset.univ := by decide
    have hdisj01 : Disjoint ({0, 1} : Finset (Fin 10)) tail8Set := by decide
    have hI_split : I = (I ∩ ({0, 1} : Finset (Fin 10))) ∪ (I ∩ tail8Set) := by
      rw [← Finset.inter_union_distrib_left, hpart, Finset.inter_univ]
    have hI_disj : Disjoint (I ∩ ({0, 1} : Finset (Fin 10))) (I ∩ tail8Set) :=
      hdisj01.mono Finset.inter_subset_right Finset.inter_subset_right
    have hC_split : Finset.univ \ I =
        (({0, 1} : Finset (Fin 10)) \ (I ∩ ({0, 1} : Finset (Fin 10)))) ∪
        (tail8Set \ (I ∩ tail8Set)) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_inter]
      have hx : x ∈ ({0, 1} : Finset (Fin 10)) ∨ x ∈ tail8Set := by
        rw [← Finset.mem_union, hpart]; exact Finset.mem_univ x
      tauto
    have hC_disj : Disjoint
        (({0, 1} : Finset (Fin 10)) \ (I ∩ ({0, 1} : Finset (Fin 10))))
        (tail8Set \ (I ∩ tail8Set)) :=
      hdisj01.mono Finset.sdiff_subset Finset.sdiff_subset
    rw [show (∏ j ∈ I, (X (Option.some j) : MvPolynomial (Option (Fin 10)) ℝ)) =
        (∏ j ∈ I ∩ ({0, 1} : Finset (Fin 10)), X (Option.some j)) *
        (∏ j ∈ I ∩ tail8Set, X (Option.some j)) by
      rw [← Finset.prod_union hI_disj, ← hI_split]]
    rw [hC_split, Finset.prod_union hC_disj]
    dsimp only [headPoly, tailPoly]; ring
  -- Evaluate `tailPoly J` and its `z`-derivatives at `v10` (depends only on `J.card` when `J ⊆ tail8Set`)!
  have hv10_tail : ∀ j ∈ tail8Set, v10 (Option.some j) = L := by
    intro j hj
    have h0 : j ≠ 0 := by intro h; subst h; exact absurd hj (by decide)
    have h1 : j ≠ 1 := by intro h; subst h; exact absurd hj (by decide)
    simp [v10, L, h0, h1]
  have hpderiv_notmem_prodX : ∀ (a : Fin 10) (S : Finset (Fin 10)), a ∉ S →
      MvPolynomial.pderiv (Option.some a) (∏ j ∈ S, (X (Option.some j) : MvPolynomial (Option (Fin 10)) ℝ)) = 0 := by
    intro a S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert x s hx ih =>
      intro ha
      have hxa : x ≠ a := fun h => ha (h ▸ Finset.mem_insert_self x s)
      have has : a ∉ s := fun h => ha (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hx, MvPolynomial.pderiv_mul, ih has, mul_zero, add_zero,
        MvPolynomial.pderiv_X_of_ne (by simp [hxa]), zero_mul]
  have hpderiv_notmem_prodAdd : ∀ (a : Fin 10) (S : Finset (Fin 10)), a ∉ S →
      MvPolynomial.pderiv (Option.some a)
        (∏ j ∈ S, (X (none : Option (Fin 10)) + X (Option.some j) : MvPolynomial (Option (Fin 10)) ℝ)) = 0 := by
    intro a S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert x s hx ih =>
      intro ha
      have hxa : x ≠ a := fun h => ha (h ▸ Finset.mem_insert_self x s)
      have has : a ∉ s := fun h => ha (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hx, MvPolynomial.pderiv_mul, ih has, mul_zero, add_zero,
        map_add, MvPolynomial.pderiv_X_of_ne (by simp),
        MvPolynomial.pderiv_X_of_ne (by simp [hxa]), add_zero, zero_mul]
  have hpderiv_w01_tail : ∀ (a : Fin 10), a ∈ ({0, 1} : Finset (Fin 10)) →
      ∀ J ⊆ tail8Set, MvPolynomial.pderiv (Option.some a) (tailPoly J) = 0 := by
    intro a ha J hJ
    have ha_not8 : a ∉ tail8Set := by
      have hd : Disjoint ({0, 1} : Finset (Fin 10)) tail8Set := by decide
      exact Finset.disjoint_left.mp hd ha
    have haJ : a ∉ J := fun h => ha_not8 (hJ h)
    have haS : a ∉ tail8Set \ J := fun h => ha_not8 (Finset.mem_sdiff.mp h).1
    dsimp only [tailPoly]
    rw [MvPolynomial.pderiv_mul, hpderiv_notmem_prodX a J haJ, hpderiv_notmem_prodAdd a (tail8Set \ J) haS,
      mul_zero, zero_mul, add_zero]
  -- `z`-derivatives of `tailPoly J`!
  have hpderiv_none_prodX : ∀ (S : Finset (Fin 10)),
      MvPolynomial.pderiv (none : Option (Fin 10))
        (∏ j ∈ S, (X (Option.some j) : MvPolynomial (Option (Fin 10)) ℝ)) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, MvPolynomial.pderiv_mul, ih, mul_zero, add_zero,
        MvPolynomial.pderiv_X_of_ne (by simp), zero_mul]
  have hpderiv_none_prodAdd : ∀ (S : Finset (Fin 10)),
      MvPolynomial.pderiv (none : Option (Fin 10))
        (∏ j ∈ S, (X (none : Option (Fin 10)) + X (Option.some j) : MvPolynomial (Option (Fin 10)) ℝ)) =
      ∑ j ∈ S, ∏ r ∈ S.erase j, (X (none : Option (Fin 10)) + X (Option.some r)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      have hlin : MvPolynomial.pderiv (none : Option (Fin 10))
          (X (none : Option (Fin 10)) + X (Option.some x) : MvPolynomial (Option (Fin 10)) ℝ) = 1 := by
        rw [map_add, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by simp), add_zero]
      rw [Finset.prod_insert hx, MvPolynomial.pderiv_mul, hlin, one_mul, ih,
        Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjx : j ≠ x := fun h => hx (h ▸ hj)
      rw [Finset.erase_insert_of_ne hjx.symm, Finset.prod_insert (fun h => hx (Finset.mem_erase.mp h).2)]
  -- Evaluate `tailPoly J` and its 1st and 2nd `none`-derivatives at `v10`.
  let f0 (k : ℕ) : ℝ := L ^ k * (L + 1) ^ (8 - k)
  let f1 (k : ℕ) : ℝ := L ^ k * ((8 - k : ℕ) : ℝ) * (L + 1) ^ (8 - k - 1)
  let f2 (k : ℕ) : ℝ := L ^ k * ((8 - k : ℕ) : ℝ) * ((8 - k - 1 : ℕ) : ℝ) * (L + 1) ^ (8 - k - 2)
  have heval_prodX : ∀ S ⊆ tail8Set,
      MvPolynomial.eval v10 (∏ j ∈ S, (X (Option.some j) : MvPolynomial (Option (Fin 10)) ℝ)) = L ^ S.card := by
    intro S hS
    rw [map_prod]
    have hpt : ∀ j ∈ S, MvPolynomial.eval v10 (X (Option.some j) : MvPolynomial (Option (Fin 10)) ℝ) = L :=
      fun j hj => by rw [MvPolynomial.eval_X, hv10_tail j (hS hj)]
    rw [Finset.prod_congr rfl hpt, Finset.prod_const]
  have heval_prodAdd : ∀ S ⊆ tail8Set,
      MvPolynomial.eval v10 (∏ j ∈ S, (X (none : Option (Fin 10)) + X (Option.some j) : MvPolynomial (Option (Fin 10)) ℝ)) =
        (L + 1) ^ S.card := by
    intro S hS
    rw [map_prod]
    have hpt : ∀ j ∈ S, MvPolynomial.eval v10
        (X (none : Option (Fin 10)) + X (Option.some j) : MvPolynomial (Option (Fin 10)) ℝ) = L + 1 :=
      fun j hj => by rw [map_add, MvPolynomial.eval_X, MvPolynomial.eval_X, hv10_tail j (hS hj)]; simp [v10]; ring
    rw [Finset.prod_congr rfl hpt, Finset.prod_const]
  have hcard_tail_sdiff : ∀ J ⊆ tail8Set, (tail8Set \ J).card = 8 - J.card := by
    intro J hJ
    have hc := Finset.card_sdiff_add_card_eq_card hJ
    have h8 : tail8Set.card = 8 := by decide
    omega
  have heval_tail0 : ∀ J ⊆ tail8Set, MvPolynomial.eval v10 (tailPoly J) = f0 J.card := by
    intro J hJ
    dsimp only [tailPoly, f0]
    rw [map_mul, heval_prodX J hJ, heval_prodAdd (tail8Set \ J) Finset.sdiff_subset, hcard_tail_sdiff J hJ]
  have heval_tail1 : ∀ J ⊆ tail8Set,
      MvPolynomial.eval v10 (MvPolynomial.pderiv none (tailPoly J)) = f1 J.card := by
    intro J hJ
    dsimp only [tailPoly, f1]
    rw [MvPolynomial.pderiv_mul, hpderiv_none_prodX, zero_mul, zero_add, hpderiv_none_prodAdd,
      map_mul, heval_prodX J hJ, map_sum]
    have hterm : ∀ j ∈ tail8Set \ J,
        MvPolynomial.eval v10 (∏ r ∈ (tail8Set \ J).erase j,
          (X (none : Option (Fin 10)) + X (Option.some r) : MvPolynomial (Option (Fin 10)) ℝ)) =
        (L + 1) ^ (8 - J.card - 1) := by
      intro j hj
      rw [heval_prodAdd _ ((Finset.erase_subset j _).trans Finset.sdiff_subset),
        Finset.card_erase_of_mem hj, hcard_tail_sdiff J hJ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_tail_sdiff J hJ, nsmul_eq_mul]
    ring
  have heval_tail2 : ∀ J ⊆ tail8Set,
      MvPolynomial.eval v10 (MvPolynomial.pderiv none (MvPolynomial.pderiv none (tailPoly J))) = f2 J.card := by
    intro J hJ
    dsimp only [tailPoly, f2]
    rw [MvPolynomial.pderiv_mul, hpderiv_none_prodX, zero_mul, zero_add, MvPolynomial.pderiv_mul,
      hpderiv_none_prodX, zero_mul, zero_add, hpderiv_none_prodAdd, map_sum]
    simp_rw [hpderiv_none_prodAdd]
    rw [map_mul, heval_prodX J hJ, map_sum]
    have hterm : ∀ j ∈ tail8Set \ J,
        MvPolynomial.eval v10 (∑ r ∈ (tail8Set \ J).erase j,
          ∏ t ∈ ((tail8Set \ J).erase j).erase r,
            (X (none : Option (Fin 10)) + X (Option.some t) : MvPolynomial (Option (Fin 10)) ℝ)) =
        ((8 - J.card - 1 : ℕ) : ℝ) * (L + 1) ^ (8 - J.card - 2) := by
      intro j hj
      rw [map_sum]
      have hinner : ∀ r ∈ (tail8Set \ J).erase j,
          MvPolynomial.eval v10 (∏ t ∈ ((tail8Set \ J).erase j).erase r,
            (X (none : Option (Fin 10)) + X (Option.some t) : MvPolynomial (Option (Fin 10)) ℝ)) =
          (L + 1) ^ (8 - J.card - 2) := by
        intro r hr
        rw [heval_prodAdd _ ((Finset.erase_subset r _).trans ((Finset.erase_subset j _).trans Finset.sdiff_subset)),
          Finset.card_erase_of_mem hr, Finset.card_erase_of_mem hj, hcard_tail_sdiff J hJ]
        congr 1
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_erase_of_mem hj,
        hcard_tail_sdiff J hJ, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_tail_sdiff J hJ, nsmul_eq_mul]
    ring
  -- Explicit formulas for `headPoly u` on the 4 subsets `u ∈ {∅, {0}, {1}, {0, 1}}`!
  have hhead_0 : headPoly ∅ = (X none + X (Option.some 0)) * (X none + X (Option.some 1)) := by
    simp [headPoly, Finset.prod_pair (by decide : (0 : Fin 10) ≠ 1)]
  have hhead_1 : headPoly {0} = X (Option.some 0) * (X none + X (Option.some 1)) := by
    have hsd : ({0, 1} : Finset (Fin 10)) \ {0} = {1} := by decide
    simp [headPoly, hsd]
  have hhead_2 : headPoly {1} = X (Option.some 1) * (X none + X (Option.some 0)) := by
    have hsd : ({0, 1} : Finset (Fin 10)) \ {1} = {0} := by decide
    simp [headPoly, hsd]
  have hhead_12 : headPoly {0, 1} = X (Option.some 0) * X (Option.some 1) := by
    simp [headPoly, Finset.prod_pair (by decide : (0 : Fin 10) ≠ 1)]
  -- Value functions of `headPoly u` and its derivatives at `v10`!
  let g0 (u : Finset (Fin 10)) : ℝ := if u = ∅ then 4 else if u = {0} then 2 else if u = {1} then 2 else 1
  let gz (u : Finset (Fin 10)) : ℝ := if u = ∅ then 4 else if u = {0} then 1 else if u = {1} then 1 else 0
  let gzz (u : Finset (Fin 10)) : ℝ := if u = ∅ then 2 else 0
  let gw0 (u : Finset (Fin 10)) : ℝ := if u = ∅ then 2 else if u = {0} then 2 else 1
  let gz0 (u : Finset (Fin 10)) : ℝ := if u = ∅ then 1 else if u = {0} then 1 else 0
  let gw1 (u : Finset (Fin 10)) : ℝ := if u = ∅ then 2 else if u = {0} then 1 else if u = {1} then 2 else 1
  let gz1 (u : Finset (Fin 10)) : ℝ := if u = ∅ then 1 else if u = {1} then 1 else 0
  have hv10_0 : v10 (Option.some 0) = 1 := by simp [v10]
  have hv10_1 : v10 (Option.some 1) = 1 := by simp [v10]
  have hv10_n : v10 none = 1 := by simp [v10]
  have hu_cases : ∀ I : Finset (Fin 10),
      let u := I ∩ ({0, 1} : Finset (Fin 10))
      u = ∅ ∨ u = {0} ∨ u = {1} ∨ u = {0, 1} := by
    intro I
    have hsub : I ∩ ({0, 1} : Finset (Fin 10)) ⊆ ({0, 1} : Finset (Fin 10)) := Finset.inter_subset_right
    have hpow : ({0, 1} : Finset (Fin 10)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
    have hmem : I ∩ ({0, 1} : Finset (Fin 10)) ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 10))) := by
      rw [← hpow]; exact Finset.mem_powerset.mpr hsub
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hne_u :
      ({0} : Finset (Fin 10)) ≠ ∅ ∧ ({1} : Finset (Fin 10)) ≠ ∅ ∧
      ({0, 1} : Finset (Fin 10)) ≠ ∅ ∧ ({1} : Finset (Fin 10)) ≠ {0} ∧
      ({0, 1} : Finset (Fin 10)) ≠ {0} ∧ ({0, 1} : Finset (Fin 10)) ≠ {1} := by decide
  have hhead_evals : ∀ u ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 10))),
      MvPolynomial.eval v10 (headPoly u) = g0 u ∧
      MvPolynomial.eval v10 (MvPolynomial.pderiv none (headPoly u)) = gz u ∧
      MvPolynomial.eval v10 (MvPolynomial.pderiv none (MvPolynomial.pderiv none (headPoly u))) = gzz u ∧
      MvPolynomial.eval v10 (MvPolynomial.pderiv (Option.some 0) (headPoly u)) = gw0 u ∧
      MvPolynomial.eval v10 (MvPolynomial.pderiv none (MvPolynomial.pderiv (Option.some 0) (headPoly u))) = gz0 u ∧
      MvPolynomial.eval v10 (MvPolynomial.pderiv (Option.some 1) (headPoly u)) = gw1 u ∧
      MvPolynomial.eval v10 (MvPolynomial.pderiv none (MvPolynomial.pderiv (Option.some 1) (headPoly u))) = gz1 u ∧
      MvPolynomial.eval v10 (MvPolynomial.pderiv (Option.some 0) (MvPolynomial.pderiv (Option.some 1) (headPoly u))) = 1 ∧
      MvPolynomial.pderiv (Option.some 0) (MvPolynomial.pderiv (Option.some 0) (headPoly u)) = 0 ∧
      MvPolynomial.pderiv (Option.some 1) (MvPolynomial.pderiv (Option.some 1) (headPoly u)) = 0 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [hhead_0]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [g0, gz, gzz, gw0, gz0, gw1, gz1, hv10_0, hv10_1, hv10_n, MvPolynomial.pderiv_X]
      all_goals norm_num
    · rw [hhead_1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [g0, gz, gzz, gw0, gz0, gw1, gz1, hv10_0, hv10_1, hv10_n, hne_u.1,
        MvPolynomial.pderiv_X]
      all_goals norm_num
    · rw [hhead_2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [g0, gz, gzz, gw0, gz0, gw1, gz1, hv10_0, hv10_1, hv10_n,
        hne_u.2.1, hne_u.2.2.2.1, MvPolynomial.pderiv_X]
      all_goals norm_num
    · rw [hhead_12]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [g0, gz, gzz, gw0, gz0, gw1, gz1, hv10_0, hv10_1,
          hne_u.2.2.1, hne_u.2.2.2.2.1, hne_u.2.2.2.2.2,
          MvPolynomial.pderiv_X]
  -- Opaque product-rule helpers so `pderiv_mul` / `eval_mul` never unfold `headPoly` or `tailPoly`.
  have hpderiv_none_none_mul : ∀ P Q : MvPolynomial (Option (Fin 10)) ℝ,
      MvPolynomial.eval v10 (MvPolynomial.pderiv none (MvPolynomial.pderiv none (P * Q))) =
      MvPolynomial.eval v10 (MvPolynomial.pderiv none (MvPolynomial.pderiv none P)) * MvPolynomial.eval v10 Q +
      2 * MvPolynomial.eval v10 (MvPolynomial.pderiv none P) * MvPolynomial.eval v10 (MvPolynomial.pderiv none Q) +
      MvPolynomial.eval v10 P * MvPolynomial.eval v10 (MvPolynomial.pderiv none (MvPolynomial.pderiv none Q)) := by
    intro P Q
    rw [MvPolynomial.pderiv_mul, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.eval_add, MvPolynomial.eval_add, MvPolynomial.eval_add,
      MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul]
    ring
  have hpderiv_none_a_mul : ∀ (a : Fin 10) (P Q : MvPolynomial (Option (Fin 10)) ℝ),
      MvPolynomial.pderiv (Option.some a) Q = 0 →
      MvPolynomial.eval v10 (MvPolynomial.pderiv none (MvPolynomial.pderiv (Option.some a) (P * Q))) =
      MvPolynomial.eval v10 (MvPolynomial.pderiv none (MvPolynomial.pderiv (Option.some a) P)) * MvPolynomial.eval v10 Q +
      MvPolynomial.eval v10 (MvPolynomial.pderiv (Option.some a) P) * MvPolynomial.eval v10 (MvPolynomial.pderiv none Q) := by
    intro a P Q hQ
    rw [MvPolynomial.pderiv_mul, hQ, mul_zero, add_zero, MvPolynomial.pderiv_mul,
      MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_mul]
  -- Express every entry of `H3` as a sum over `matroid10`-independent sets via `selectedPoly_of_matroidIndep`!
  have hP_eq : selectedPoly delta10 =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin 10))).filter matroid10.Indep,
        headPoly (I ∩ ({0, 1} : Finset (Fin 10))) * tailPoly (I ∩ tail8Set) := by
    rw [delta10, selectedPoly_of_matroidIndep]
    exact Finset.sum_congr rfl fun I _ => hfactor I
  have hu_mem : ∀ I : Finset (Fin 10),
      I ∩ ({0, 1} : Finset (Fin 10)) ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 10))) := by
    intro I
    rcases hu_cases I with h | h | h | h <;> simp [h]
  -- Evaluate `H3 0 0`, `H3 0 1`, `H3 0 2`, `H3 1 2`, `H3 1 1`, `H3 2 2`!
  have h00 : H3 0 0 = 22270125487364619537411722874240602 := by
    change MvPolynomial.eval v10 (MvPolynomial.pderiv none (MvPolynomial.pderiv none (selectedPoly delta10))) = _
    rw [hP_eq, map_sum, map_sum, map_sum]
    have hterm : ∀ I ∈ (Finset.univ : Finset (Finset (Fin 10))).filter matroid10.Indep,
        MvPolynomial.eval v10 (MvPolynomial.pderiv none (MvPolynomial.pderiv none
          (headPoly (I ∩ ({0, 1} : Finset (Fin 10))) * tailPoly (I ∩ tail8Set)))) =
        gzz (I ∩ ({0, 1} : Finset (Fin 10))) * f0 (I ∩ tail8Set).card +
        2 * gz (I ∩ ({0, 1} : Finset (Fin 10))) * f1 (I ∩ tail8Set).card +
        g0 (I ∩ ({0, 1} : Finset (Fin 10))) * f2 (I ∩ tail8Set).card := by
      intro I _
      have he := hhead_evals _ (hu_mem I)
      rw [hpderiv_none_none_mul, he.1, he.2.1, he.2.2.1, heval_tail0 _ Finset.inter_subset_right,
        heval_tail1 _ Finset.inter_subset_right, heval_tail2 _ Finset.inter_subset_right]
    rw [Finset.sum_congr rfl hterm,
      matroid10_sum_bucket_eval (fun u k => gzz u * f0 k + 2 * gz u * f1 k + g0 u * f2 k)]
    simp only [gzz, gz, g0, f0, f1, f2, L, hne_u.1, hne_u.2.1, hne_u.2.2.1, hne_u.2.2.2.1,
      hne_u.2.2.2.2.1, hne_u.2.2.2.2.2, ↓reduceIte, nsmul_eq_mul]
    norm_num
  have h01 : H3 0 1 = 15630812256209817792424406607040050 := by
    change MvPolynomial.eval v10 (MvPolynomial.pderiv none (MvPolynomial.pderiv (Option.some 0) (selectedPoly delta10))) = _
    rw [hP_eq, map_sum, map_sum, map_sum]
    have hterm : ∀ I ∈ (Finset.univ : Finset (Finset (Fin 10))).filter matroid10.Indep,
        MvPolynomial.eval v10 (MvPolynomial.pderiv none (MvPolynomial.pderiv (Option.some 0)
          (headPoly (I ∩ ({0, 1} : Finset (Fin 10))) * tailPoly (I ∩ tail8Set)))) =
        gz0 (I ∩ ({0, 1} : Finset (Fin 10))) * f0 (I ∩ tail8Set).card +
        gw0 (I ∩ ({0, 1} : Finset (Fin 10))) * f1 (I ∩ tail8Set).card := by
      intro I _
      have he := hhead_evals _ (hu_mem I)
      rw [hpderiv_none_a_mul 0 _ _ (hpderiv_w01_tail 0 (by simp) _ Finset.inter_subset_right),
        he.2.2.2.1, he.2.2.2.2.1, heval_tail0 _ Finset.inter_subset_right,
        heval_tail1 _ Finset.inter_subset_right]
    rw [Finset.sum_congr rfl hterm,
      matroid10_sum_bucket_eval (fun u k => gz0 u * f0 k + gw0 u * f1 k)]
    simp only [gz0, gw0, f0, f1, L, hne_u.1, hne_u.2.1, hne_u.2.2.1, hne_u.2.2.2.1,
      hne_u.2.2.2.2.1, ↓reduceIte, nsmul_eq_mul]
    norm_num
  have h02 : H3 0 2 = 18233533126337827292760410807040050 := by
    change MvPolynomial.eval v10 (MvPolynomial.pderiv none (MvPolynomial.pderiv (Option.some 1) (selectedPoly delta10))) = _
    rw [hP_eq, map_sum, map_sum, map_sum]
    have hterm : ∀ I ∈ (Finset.univ : Finset (Finset (Fin 10))).filter matroid10.Indep,
        MvPolynomial.eval v10 (MvPolynomial.pderiv none (MvPolynomial.pderiv (Option.some 1)
          (headPoly (I ∩ ({0, 1} : Finset (Fin 10))) * tailPoly (I ∩ tail8Set)))) =
        gz1 (I ∩ ({0, 1} : Finset (Fin 10))) * f0 (I ∩ tail8Set).card +
        gw1 (I ∩ ({0, 1} : Finset (Fin 10))) * f1 (I ∩ tail8Set).card := by
      intro I _
      have he := hhead_evals _ (hu_mem I)
      rw [hpderiv_none_a_mul 1 _ _ (hpderiv_w01_tail 1 (by simp) _ Finset.inter_subset_right),
        he.2.2.2.2.2.1, he.2.2.2.2.2.2.1, heval_tail0 _ Finset.inter_subset_right,
        heval_tail1 _ Finset.inter_subset_right]
    rw [Finset.sum_congr rfl hterm,
      matroid10_sum_bucket_eval (fun u k => gz1 u * f0 k + gw1 u * f1 k)]
    simp only [gz1, gw1, f0, f1, L, hne_u.1, hne_u.2.1, hne_u.2.2.1, hne_u.2.2.2.1,
      hne_u.2.2.2.2.1, hne_u.2.2.2.2.2, ↓reduceIte, nsmul_eq_mul]
    norm_num
  have h12 : H3 1 2 = 25614163316427232921544042800640004 := by
    change MvPolynomial.eval v10 (MvPolynomial.pderiv (Option.some 0) (MvPolynomial.pderiv (Option.some 1) (selectedPoly delta10))) = _
    rw [hP_eq, map_sum, map_sum, map_sum]
    have hterm : ∀ I ∈ (Finset.univ : Finset (Finset (Fin 10))).filter matroid10.Indep,
        MvPolynomial.eval v10 (MvPolynomial.pderiv (Option.some 0) (MvPolynomial.pderiv (Option.some 1)
          (headPoly (I ∩ ({0, 1} : Finset (Fin 10))) * tailPoly (I ∩ tail8Set)))) =
        f0 (I ∩ tail8Set).card := by
      intro I _
      have he := hhead_evals _ (hu_mem I)
      rw [MvPolynomial.pderiv_mul, hpderiv_w01_tail 1 (by simp) _ Finset.inter_subset_right,
        mul_zero, add_zero, MvPolynomial.pderiv_mul,
        hpderiv_w01_tail 0 (by simp) _ Finset.inter_subset_right, mul_zero, add_zero,
        MvPolynomial.eval_mul, he.2.2.2.2.2.2.2.1, one_mul, heval_tail0 _ Finset.inter_subset_right]
    rw [Finset.sum_congr rfl hterm, matroid10_sum_bucket_eval (fun _ k => f0 k)]
    simp only [f0, L, nsmul_eq_mul]
    norm_num
  have h11 : H3 1 1 = 0 := by
    change MvPolynomial.eval v10 (MvPolynomial.pderiv (Option.some 0) (MvPolynomial.pderiv (Option.some 0) (selectedPoly delta10))) = 0
    rw [hP_eq, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    have he := hhead_evals _ (hu_mem I)
    rw [MvPolynomial.pderiv_mul, hpderiv_w01_tail 0 (by simp) _ Finset.inter_subset_right,
      mul_zero, add_zero, MvPolynomial.pderiv_mul,
      hpderiv_w01_tail 0 (by simp) _ Finset.inter_subset_right, mul_zero, add_zero,
      he.2.2.2.2.2.2.2.2.1, zero_mul, map_zero]
  have h22 : H3 2 2 = 0 := by
    change MvPolynomial.eval v10 (MvPolynomial.pderiv (Option.some 1) (MvPolynomial.pderiv (Option.some 1) (selectedPoly delta10))) = 0
    rw [hP_eq, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    have he := hhead_evals _ (hu_mem I)
    rw [MvPolynomial.pderiv_mul, hpderiv_w01_tail 1 (by simp) _ Finset.inter_subset_right,
      mul_zero, add_zero, MvPolynomial.pderiv_mul,
      hpderiv_w01_tail 1 (by simp) _ Finset.inter_subset_right, mul_zero, add_zero,
      he.2.2.2.2.2.2.2.2.2, zero_mul, map_zero]
  have hH3_sym : ∀ i j : Fin 3, H3 j i = H3 i j := fun i j => by
    have hT : (hessianAt (selectedPoly delta10) v10)ᵀ = hessianAt (selectedPoly delta10) v10 :=
      (isHermitian_iff_transpose_eq _).mp (hessianAt_isHermitian _ _)
    exact congrFun (congrFun hT (idx3 i)) (idx3 j)
  have h10 : H3 1 0 = 15630812256209817792424406607040050 := (hH3_sym 0 1).trans h01
  have h20 : H3 2 0 = 18233533126337827292760410807040050 := (hH3_sym 0 2).trans h02
  have h21 : H3 2 1 = 25614163316427232921544042800640004 := (hH3_sym 1 2).trans h12
  have hdisc : 2 * H3 0 1 * H3 0 2 - H3 0 0 * H3 1 2 =
      -420765180347936221075035648659601431481738588632691699306474237408 := by
    rw [h00, h01, h02, h12]; norm_num
  have hnot_H3 : ¬ AtMostOnePosEig H3 :=
    not_atMostOnePosEig_three_by_three_zero_diag h00 h01 h02 h10 h11 h12 h20 h21 h22
      (by norm_num) (by norm_num)
  have hnot_full : ¬ AtMostOnePosEig (hessianAt (selectedPoly delta10) v10) :=
    fun h => hnot_H3 (atMostOnePosEig_submatrix h idx3)
  exact ⟨hv10_pos, h00, h01, h02, h12, h11, h22, hdisc, hnot_full⟩

/-- **Theorem 2(b) (`thm:obstructions` part 2):** Complete bundled statement for the 10-element
enveloped binary matroid obstruction `delta10`: enveloped, exact trace counts and `(a_0, ..., a_10)`,
fails Lorentzianity of `P_D` (derivative determinant `-12288`) AND fails `AtMostOnePosEig` of the
undifferentiated Hessian `∇² P_D` at the strictly positive point `(1, 1, 1, 10^4, ..., 10^4)`, while
still obeying all three inequalities of Larson's Conjecture 1.5. -/
theorem obstruction10_theorem :
    (∃ M : FinMatroid (SignedElem 10), IsEnvelopingMatroid delta10 M) ∧
    (delta10.traceCount tail8Set = 111 ∧
      delta10.traceCount (insert 0 tail8Set) = 156 ∧
      delta10.traceCount (insert 1 tail8Set) = 182 ∧
      delta10.traceCount Finset.univ = 256) ∧
    ¬ IsLorentzian 10 (selectedPoly delta10) ∧
    (∃ v : Option (Fin 10) → ℝ, (∀ a, 0 < v a) ∧
      ¬ AtMostOnePosEig (hessianAt (selectedPoly delta10) v)) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 9 →
      k * (10 - k) * delta10.indepCount k ^ 2 ≥
        (k + 1) * (10 - k + 1) * delta10.indepCount (k - 1) * delta10.indepCount (k + 1)) := by
  refine ⟨delta10_enveloped, delta10_trace_counts, delta10_selectedPoly_not_lorentzian.2.2, ?_, ?_⟩
  · rcases delta10_undifferentiated_hessian_obstruction with ⟨hv, _, _, _, _, _, _, _, hnot⟩
    exact ⟨_, hv, hnot⟩
  · intro k hk1 hk9
    exact larson_conjecture_nat delta10 hk1 hk9

end SelectedForm

end DeltaMatroidULC

end
