module

public import SierksmaTv42.Defs
public import SierksmaTv42.LocalCertificate
public import SierksmaTv42.SharpWitness
public import SierksmaTv42.PlanarWords
public import SierksmaTv42.SegmentCancellation

/-!
# Proof of Theorem 1: Planar Four-Part Tverberg Partitions (`Tv_4(2) = 36`)

This module assembles the complete proof of Theorem 1 (`thm:planar`):

1. **Generic lower bound (`generic_tverbergCount_ge_36`)**: For every generic
   10-point configuration `a : Fin 10 → ℝ^2`, combining the partition classification
   Eq. (2.1), Lemma 2.1 (`lemma_segment_cancellation` applied to `potP` and `potQ`),
   Lemma 3.1 (`lemma_local_point` and `lemma_local_crossing`), floor superadditivity
   (`sum_ediv_twelve_le`), and the floor-rounding exclusion Eq. (3.3)
   (`rounding_exclusion`) yields `36 ≤ tverbergCount 4 a`.
2. **Density of generic configurations (`dense_isGeneric`)**: Expressing every
   noncollinearity and projective nonconcurrence condition as a nonzero multivariate
   polynomial in the 20 point coordinates proves `{ a | IsGeneric a }` is open and
   dense in `(ℝ^2)^{10}`.
3. **Full Theorem 1 (`theorem_planar_lower`, `theorem_planar`)**: By compactness
   (`tverbergCount_lower_of_dense`), `36 ≤ tverbergCount 4 a` holds for every
   10-point configuration `a` (including degeneracies and coincidences). Combined
   with Remark 1.3 (`tverbergCount_simplexBarycenter 2 = 36`), this proves
   `Tv 4 2 = 36`.
-/

@[expose] public section

namespace SierksmaTv42

open scoped BigOperators

/-! ### 1. Lower bound `T ≥ 36` for generic 10-point configurations -/

theorem generic_tverbergCount_ge_36 {a : Fin 10 → Pt} (hgen : IsGeneric a) :
    36 ≤ tverbergCount 4 a := by
  set T : ℕ := tverbergCount 4 a
  -- Step 1: Total count `T = ∑_p B(w_p) + ∑_X B(w_X)`.
  have hT_eq : T =
      (∑ p : Fin 10, birch (pointWord a hgen p)) +
      (∑ X ∈ properCrossings a, birch ((crossingSplit a hgen X).1 ++ (crossingSplit a hgen X).2)) := by
    rw [show T = tverbergCount 4 a from rfl, generic_tverbergCount_eq_sum_triPartCount hgen]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun p _ => triPartCount_point_eq_birch a hgen p
    · refine Finset.sum_congr rfl fun X hX => triPartCount_crossing_eq_birch hgen hX
  -- Step 2: Parity of `T` from Lemma 3.1.
  have hT_even : Even T := by
    rw [hT_eq]
    refine Even.add ?_ ?_
    · refine Finset.even_sum _ fun p _ =>
        (lemma_local_point (pointWord a hgen p) (pointWord_length a hgen p)).1
    · refine Finset.even_sum _ fun X hX =>
        (lemma_local_crossing (crossingSplit a hgen X).1 (crossingSplit a hgen X).2
          (crossingSplit_length hgen hX)).1
  -- Step 3: Segment cancellation for `potP` and `potQ` (Lemma 2.1).
  have hcancel_P := lemma_segment_cancellation potP_flip hgen
  have hcancel_Q := lemma_segment_cancellation potQ_flip hgen
  -- Step 4: Global sums `∑ X = T` and `∑ Y = 9 * T`.
  have hsumX :
      (∑ p : Fin 10, pointX (pointWord a hgen p)) +
      (∑ X ∈ properCrossings a, crossingX (crossingSplit a hgen X).1 (crossingSplit a hgen X).2) =
      (T : ℤ) := by
    have hT_int : (T : ℤ) =
        (∑ p : Fin 10, (birch (pointWord a hgen p) : ℤ)) +
        (∑ X ∈ properCrossings a,
          (birch ((crossingSplit a hgen X).1 ++ (crossingSplit a hgen X).2) : ℤ)) := by
      exact_mod_cast hT_eq
    simp only [pointX, crossingX, Finset.sum_add_distrib]
    linarith [hT_int, hcancel_P]
  have hsumY :
      (∑ p : Fin 10, pointY (pointWord a hgen p)) +
      (∑ X ∈ properCrossings a, crossingY (crossingSplit a hgen X).1 (crossingSplit a hgen X).2) =
      9 * (T : ℤ) := by
    have hT_int : (T : ℤ) =
        (∑ p : Fin 10, (birch (pointWord a hgen p) : ℤ)) +
        (∑ X ∈ properCrossings a,
          (birch ((crossingSplit a hgen X).1 ++ (crossingSplit a hgen X).2) : ℤ)) := by
      exact_mod_cast hT_eq
    simp only [pointY, crossingY, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [hT_int, hcancel_Q]
  -- Step 5: Nonnegativity of every local `Z` gives `340 ≤ 9 * T + 16 * (∑ ⌊X_p/12⌋ + ∑ ⌊X_c/12⌋)`.
  have hZ_pts : (0 : ℤ) ≤ ∑ p : Fin 10, pointZ (pointWord a hgen p) :=
    Finset.sum_nonneg fun p _ =>
      (lemma_local_point (pointWord a hgen p) (pointWord_length a hgen p)).2.2
  have hZ_crs : (0 : ℤ) ≤
      ∑ X ∈ properCrossings a, crossingZ (crossingSplit a hgen X).1 (crossingSplit a hgen X).2 :=
    Finset.sum_nonneg fun X hX =>
      (lemma_local_crossing (crossingSplit a hgen X).1 (crossingSplit a hgen X).2
        (crossingSplit_length hgen hX)).2.2
  have hZ_expand :
      (∑ p : Fin 10, pointZ (pointWord a hgen p)) +
      (∑ X ∈ properCrossings a, crossingZ (crossingSplit a hgen X).1 (crossingSplit a hgen X).2) =
      9 * (T : ℤ) +
        16 * ((∑ p : Fin 10, pointX (pointWord a hgen p) / 12) +
              (∑ X ∈ properCrossings a,
                crossingX (crossingSplit a hgen X).1 (crossingSplit a hgen X).2 / 12)) - 340 := by
    simp only [pointZ, crossingZ, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hconst : (∑ _p : Fin 10, (34 : ℤ)) = 340 := by decide
    rw [hconst]
    linarith [hsumY]
  -- Step 6: Superadditivity of integer division by 12 (`⌊· / 12⌋`).
  have hfl_pts :
      (∑ p : Fin 10, pointX (pointWord a hgen p) / 12) ≤
      (∑ p : Fin 10, pointX (pointWord a hgen p)) / 12 :=
    sum_ediv_twelve_le Finset.univ (fun p => pointX (pointWord a hgen p))
  have hfl_crs :
      (∑ X ∈ properCrossings a,
        crossingX (crossingSplit a hgen X).1 (crossingSplit a hgen X).2 / 12) ≤
      (∑ X ∈ properCrossings a,
        crossingX (crossingSplit a hgen X).1 (crossingSplit a hgen X).2) / 12 :=
    sum_ediv_twelve_le (properCrossings a)
      (fun X => crossingX (crossingSplit a hgen X).1 (crossingSplit a hgen X).2)
  have hfl_comb :
      (∑ p : Fin 10, pointX (pointWord a hgen p)) / 12 +
      (∑ X ∈ properCrossings a,
        crossingX (crossingSplit a hgen X).1 (crossingSplit a hgen X).2) / 12 ≤
      (T : ℤ) / 12 := by
    have hpair : ∀ u v : ℤ, u / 12 + v / 12 ≤ (u + v) / 12 := fun u v => by omega
    rw [← hsumX]
    exact hpair _ _
  have hineq : (340 : ℤ) ≤ 9 * (T : ℤ) + 16 * ((T : ℤ) / 12) := by
    linarith [hZ_pts, hZ_crs, hZ_expand, hfl_pts, hfl_crs, hfl_comb]
  exact rounding_exclusion hT_even hineq

/-! ### 2. Openness and density of generic 10-point configurations -/

/-- Homeomorphism flattening `Fin 10 → Pt` to `Fin 10 × Fin 2 → ℝ`. -/
def planarConfigHomeomorph : (Fin 10 → Pt) ≃ₜ (Fin 10 × Fin 2 → ℝ) where
  toFun a p := a p.1 p.2
  invFun x i c := x (i, c)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)
  continuous_invFun := continuous_pi fun i => continuous_pi fun c => continuous_apply (i, c)

/-- Coordinate variable `X_(i, c)` in `MvPolynomial (Fin 10 × Fin 2) ℝ`. -/
noncomputable def coordX (i : Fin 10) (c : Fin 2) : MvPolynomial (Fin 10 × Fin 2) ℝ :=
  MvPolynomial.X (i, c)

/-- Orientation determinant polynomial `orient (a i) (a j) (a k)`. -/
noncomputable def orientPoly (i j k : Fin 10) : MvPolynomial (Fin 10 × Fin 2) ℝ :=
  (coordX j 0 - coordX i 0) * (coordX k 1 - coordX i 1) -
  (coordX j 1 - coordX i 1) * (coordX k 0 - coordX i 0)

theorem eval_orientPoly (a : Fin 10 → Pt) (i j k : Fin 10) :
    MvPolynomial.eval (planarConfigHomeomorph a) (orientPoly i j k) =
      orient (a i) (a j) (a k) := by
  simp [orientPoly, coordX, planarConfigHomeomorph, orient, det2]

theorem orientPoly_ne_zero {i j k : Fin 10} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    orientPoly i j k ≠ 0 := by
  intro h0
  let a : Fin 10 → Pt := fun t =>
    if t = i then ![0, 0]
    else if t = j then ![1, 0]
    else ![0, 1]
  have hev := congrArg (MvPolynomial.eval (planarConfigHomeomorph a)) h0
  rw [eval_orientPoly, map_zero] at hev
  have hai : a i = ![0, 0] := by simp [a]
  have haj : a j = ![1, 0] := by simp [a, hij.symm]
  have hak : a k = ![0, 1] := by simp [a, hik.symm, hjk.symm]
  rw [hai, haj, hak] at hev
  simp [orient, det2] at hev

/-- Homogeneous line coordinate polynomials for the line through `a i` and `a j`. -/
noncomputable def homLinePoly0 (i j : Fin 10) : MvPolynomial (Fin 10 × Fin 2) ℝ :=
  coordX i 1 - coordX j 1

noncomputable def homLinePoly1 (i j : Fin 10) : MvPolynomial (Fin 10 × Fin 2) ℝ :=
  coordX j 0 - coordX i 0

noncomputable def homLinePoly2 (i j : Fin 10) : MvPolynomial (Fin 10 × Fin 2) ℝ :=
  coordX i 0 * coordX j 1 - coordX i 1 * coordX j 0

/-- Projective concurrence determinant polynomial for three lines `(i1,j1)`, `(i2,j2)`, `(i3,j3)`. -/
noncomputable def concurPoly (i1 j1 i2 j2 i3 j3 : Fin 10) : MvPolynomial (Fin 10 × Fin 2) ℝ :=
  homLinePoly0 i1 j1 * (homLinePoly1 i2 j2 * homLinePoly2 i3 j3 - homLinePoly2 i2 j2 * homLinePoly1 i3 j3) -
  homLinePoly1 i1 j1 * (homLinePoly0 i2 j2 * homLinePoly2 i3 j3 - homLinePoly2 i2 j2 * homLinePoly0 i3 j3) +
  homLinePoly2 i1 j1 * (homLinePoly0 i2 j2 * homLinePoly1 i3 j3 - homLinePoly1 i2 j2 * homLinePoly0 i3 j3)

theorem eval_concurPoly (a : Fin 10 → Pt) (i1 j1 i2 j2 i3 j3 : Fin 10) :
    MvPolynomial.eval (planarConfigHomeomorph a) (concurPoly i1 j1 i2 j2 i3 j3) =
      det3 (homLine (a i1) (a j1)) (homLine (a i2) (a j2)) (homLine (a i3) (a j3)) := by
  simp [concurPoly, homLinePoly0, homLinePoly1, homLinePoly2, coordX, planarConfigHomeomorph,
    det3, homLine, det2]

private lemma notMem_and_card_of_insert_eq {α : Type*} [DecidableEq α] {x : α} {s : Finset α}
    {n : ℕ} (hs : s.card ≤ n) (h : (insert x s).card = n + 1) : x ∉ s ∧ s.card = n := by
  by_cases hx : x ∈ s
  · rw [Finset.insert_eq_of_mem hx] at h; omega
  · rw [Finset.card_insert_of_notMem hx] at h; exact ⟨hx, by omega⟩

theorem concurPoly_ne_zero {i1 j1 i2 j2 i3 j3 : Fin 10}
    (hcard : ({i1, j1, i2, j2, i3, j3} : Finset (Fin 10)).card = 6) :
    concurPoly i1 j1 i2 j2 i3 j3 ≠ 0 := by
  intro h0
  -- Extract pairwise distinctness of all 6 indices from cardinality 6.
  have hc1 : ({j3} : Finset (Fin 10)).card ≤ 1 := by simp
  have hc2 : ({i3, j3} : Finset (Fin 10)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by omega)
  have hc3 : ({j2, i3, j3} : Finset (Fin 10)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (by omega)
  have hc4 : ({i2, j2, i3, j3} : Finset (Fin 10)).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (by omega)
  have hc5 : ({j1, i2, j2, i3, j3} : Finset (Fin 10)).card ≤ 5 :=
    (Finset.card_insert_le _ _).trans (by omega)
  obtain ⟨hi1_not, h5⟩ := notMem_and_card_of_insert_eq hc5 hcard
  obtain ⟨hj1_not, h4⟩ := notMem_and_card_of_insert_eq hc4 h5
  obtain ⟨hi2_not, h3⟩ := notMem_and_card_of_insert_eq hc3 h4
  obtain ⟨hj2_not, h2⟩ := notMem_and_card_of_insert_eq hc2 h3
  obtain ⟨hi3_not, _⟩ := notMem_and_card_of_insert_eq hc1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi1_not hj1_not hi2_not hj2_not hi3_not
  rcases hi1_not with ⟨hi1j1, hi1i2, hi1j2, hi1i3, hi1j3⟩
  rcases hj1_not with ⟨hj1i2, hj1j2, hj1i3, hj1j3⟩
  rcases hi2_not with ⟨hi2j2, hi2i3, hi2j3⟩
  rcases hj2_not with ⟨hj2i3, hj2j3⟩
  have hi3j3 : i3 ≠ j3 := hi3_not
  -- Witness: six points placed two per side on the triangle with sides y=0, x=0, x+y=1.
  let a : Fin 10 → Pt := fun t =>
    if t = i1 then ![0, 0]
    else if t = j1 then ![1, 0]
    else if t = i2 then ![0, 1]
    else if t = j2 then ![0, 2]
    else if t = i3 then ![1, 0]
    else ![0, 1]
  have hev := congrArg (MvPolynomial.eval (planarConfigHomeomorph a)) h0
  rw [eval_concurPoly, map_zero] at hev
  have h1 : a i1 = ![0, 0] := by simp [a]
  have h2 : a j1 = ![1, 0] := by simp [a, Ne.symm hi1j1]
  have h3 : a i2 = ![0, 1] := by simp [a, Ne.symm hi1i2, Ne.symm hj1i2]
  have h4 : a j2 = ![0, 2] := by simp [a, Ne.symm hi1j2, Ne.symm hj1j2, Ne.symm hi2j2]
  have h5 : a i3 = ![1, 0] := by simp [a, Ne.symm hi1i3, Ne.symm hj1i3, Ne.symm hi2i3, Ne.symm hj2i3]
  have h6 : a j3 = ![0, 1] := by simp [a, Ne.symm hi1j3, Ne.symm hj1j3, Ne.symm hi2j3, Ne.symm hj2j3, Ne.symm hi3j3]
  rw [h1, h2, h3, h4, h5, h6] at hev
  simp [det3, homLine, det2] at hev
  norm_num at hev

/-- The set of generic 10-point planar configurations is open and dense in `(ℝ^2)^{10}`. -/
theorem isOpen_and_dense_isGeneric :
    IsOpen { a : Fin 10 → Pt | IsGeneric a } ∧ Dense { a : Fin 10 → Pt | IsGeneric a } := by
  -- Index all finitely many polynomial nonvanishing conditions over `Fin 3 → Fin 10` and `Fin 6 → Fin 10`.
  let U1 : (Fin 3 → Fin 10) → Set (Fin 10 × Fin 2 → ℝ) := fun t =>
    if t 0 ≠ t 1 ∧ t 0 ≠ t 2 ∧ t 1 ≠ t 2 then
      { x | MvPolynomial.eval x (orientPoly (t 0) (t 1) (t 2)) ≠ 0 }
    else Set.univ
  let U2 : (Fin 6 → Fin 10) → Set (Fin 10 × Fin 2 → ℝ) := fun s =>
    if ({s 0, s 1, s 2, s 3, s 4, s 5} : Finset (Fin 10)).card = 6 then
      { x | MvPolynomial.eval x (concurPoly (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)) ≠ 0 }
    else Set.univ
  have h1 := dense_biInter_open (Finset.univ : Finset (Fin 3 → Fin 10)) U1
    (fun t _ => by
      dsimp only [U1]
      split_ifs
      · exact isOpen_mvPolynomial_ne_zero _
      · exact isOpen_univ)
    (fun t _ => by
      dsimp only [U1]
      split_ifs with hcond
      · exact dense_mvPolynomial_ne_zero _ (orientPoly_ne_zero hcond.1 hcond.2.1 hcond.2.2)
      · exact dense_univ)
  have h2 := dense_biInter_open (Finset.univ : Finset (Fin 6 → Fin 10)) U2
    (fun s _ => by
      dsimp only [U2]
      split_ifs
      · exact isOpen_mvPolynomial_ne_zero _
      · exact isOpen_univ)
    (fun s _ => by
      dsimp only [U2]
      split_ifs with hcond
      · exact dense_mvPolynomial_ne_zero _ (concurPoly_ne_zero hcond)
      · exact dense_univ)
  have hcomb_open :
      IsOpen ((⋂ t ∈ (Finset.univ : Finset (Fin 3 → Fin 10)), U1 t) ∩
              (⋂ s ∈ (Finset.univ : Finset (Fin 6 → Fin 10)), U2 s)) :=
    h1.1.inter h2.1
  have hcomb_dense :
      Dense ((⋂ t ∈ (Finset.univ : Finset (Fin 3 → Fin 10)), U1 t) ∩
             (⋂ s ∈ (Finset.univ : Finset (Fin 6 → Fin 10)), U2 s)) :=
    h1.2.inter_of_isOpen_left h2.2 h1.1
  have hpre :
      { a : Fin 10 → Pt | IsGeneric a } =
      planarConfigHomeomorph ⁻¹'
        ((⋂ t ∈ (Finset.univ : Finset (Fin 3 → Fin 10)), U1 t) ∩
         (⋂ s ∈ (Finset.univ : Finset (Fin 6 → Fin 10)), U2 s)) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_univ, true_implies, IsGeneric]
    constructor
    · rintro ⟨hA, hB⟩
      refine ⟨fun t => ?_, fun s => ?_⟩
      · dsimp only [U1]
        split_ifs with hcond
        · rw [Set.mem_ofPred_eq, eval_orientPoly]
          exact hA (t 0) (t 1) (t 2) hcond.1 hcond.2.1 hcond.2.2
        · trivial
      · dsimp only [U2]
        split_ifs with hcond
        · rw [Set.mem_ofPred_eq, eval_concurPoly]
          exact hB (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) hcond
        · trivial
    · rintro ⟨hA, hB⟩
      refine ⟨fun i j k hij hik hjk => ?_, fun i1 j1 i2 j2 i3 j3 hcard => ?_⟩
      · have ht := hA ![i, j, k]
        simp only [U1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hij, hik, hjk, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
          Set.mem_ofPred_eq, eval_orientPoly] at ht
        exact ht
      · have hs := hB ![i1, j1, i2, j2, i3, j3]
        simp only [U2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hcard, ↓reduceIte, Set.mem_ofPred_eq, eval_concurPoly] at hs
        exact hs
  rw [hpre]
  refine ⟨hcomb_open.preimage planarConfigHomeomorph.continuous, ?_⟩
  -- Pull density back through the homeomorphism `planarConfigHomeomorph`.
  have himage :
      planarConfigHomeomorph.symm ''
        ((⋂ t ∈ (Finset.univ : Finset (Fin 3 → Fin 10)), U1 t) ∩
         (⋂ s ∈ (Finset.univ : Finset (Fin 6 → Fin 10)), U2 s)) =
      planarConfigHomeomorph ⁻¹'
        ((⋂ t ∈ (Finset.univ : Finset (Fin 3 → Fin 10)), U1 t) ∩
         (⋂ s ∈ (Finset.univ : Finset (Fin 6 → Fin 10)), U2 s)) := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro ha
      exact ⟨planarConfigHomeomorph a, ha, by simp⟩
  rw [← himage]
  exact planarConfigHomeomorph.symm.surjective.denseRange.dense_image
    planarConfigHomeomorph.symm.continuous hcomb_dense

theorem dense_isGeneric : Dense { a : Fin 10 → Pt | IsGeneric a } :=
  isOpen_and_dense_isGeneric.2

/-! ### 3. Main Theorem 1 (`thm:planar`): `T ≥ 36` for all 10-point configurations and `Tv_4(2) = 36` -/

/-- **Theorem 1 (Lower bound, arbitrary 10-point configurations)**:
Every configuration of `10` labelled points in `ℝ^2` (without any general-position
assumption) admits at least `36` unordered four-part Tverberg partitions. -/
theorem theorem_planar_lower (a : Fin 10 → (Fin 2 → ℝ)) :
    36 ≤ tverbergCount 4 a :=
  tverbergCount_lower_of_dense (r := 4) dense_isGeneric
    (fun _ hb => generic_tverbergCount_ge_36 hb) a

/-- **Theorem 1 (`thm:planar`, Sierksma's Dutch Cheese Conjecture for `(r, d) = (4, 2)`)**:
`Tv_4(2) = 36`. -/
theorem theorem_planar : Tv 4 2 = 36 :=
  Tv_eq_of_bounds theorem_planar_lower
    ⟨simplexBarycenterConfig 2, tverbergCount_simplexBarycenter 2⟩

end SierksmaTv42
