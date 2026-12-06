import Heilbronn.ContactFacets

namespace Heilbronn

open scoped BigOperators

abbrev FormTerm := Fin 11 × Fin 11 × ℤ

private def contactTerms (t : Contact) : List FormTerm :=
  let (i, j, k) := t
  let s := goldbergOrientation i j k
  [(i, j, s), (i, k, -s), (j, k, s), (j, i, -s), (k, i, s), (k, j, -s)]

private def weightedTerms (weights : List ℤ) : List FormTerm :=
  (contacts.zip weights).flatMap fun (t, w) =>
    (contactTerms t).map fun (i, j, value) => (i, j, w * value)

private def indexedTerm (t : FormTerm) (i j : Fin 11) : ℤ :=
  if t.1 = i ∧ t.2.1 = j then t.2.2 else 0

private def indexedSum (l : List FormTerm) (i j : Fin 11) : ℤ :=
  (l.map fun t => indexedTerm t i j).sum

private noncomputable def evaluateForm (terms : List FormTerm) (x y : Fin 11 → ℝ) : ℝ :=
  (terms.map fun (i, j, c) => (c : ℝ) * x i * y j).sum

private theorem evaluateForm_eq_bilinear (terms : List FormTerm) (x y : Fin 11 → ℝ) :
    evaluateForm terms x y = bilinear (indexedSum terms) x y := by
  induction terms with
  | nil => simp [evaluateForm, bilinear, indexedSum]
  | cons t terms ih =>
    obtain ⟨i, j, c⟩ := t
    simp only [evaluateForm, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [bilinear, indexedSum, List.map_cons, List.sum_cons, Int.cast_add, add_mul,
      Finset.sum_add_distrib]
    rw [add_left_inj]
    simp only [indexedTerm, Int.cast_ite, Int.cast_zero, ite_mul, zero_mul]
    have he (k : Fin 11) :
        (∑ l, if i = l ∧ j = k then (c : ℝ) * x l else 0) =
          if j = k then (c : ℝ) * x i else 0 := by
      by_cases h : j = k
      · simp [h]
      · simp [h]
    simp only [he, ite_mul, zero_mul]
    simp

private theorem sum_equiv_fold (l : List ℤ) (start : ℤ) :
    l.foldl (· + ·) start = start + l.sum := by
  induction l generalizing start with
  | nil => simp
  | cons x tail ih => simp [List.foldl, ih, add_assoc]

private theorem indicator_prod (s : ℤ) (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then s else 0) = s * (if p then 1 else 0) * (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem term_entry_contact (t : Contact) (i j : Fin 11) :
    indexedSum (contactTerms t) i j = goldbergOrientation t.1 t.2.1 t.2.2 *
      det ((if i = t.1 then 1 else 0), (if j = t.1 then 1 else 0))
        ((if i = t.2.1 then 1 else 0), (if j = t.2.1 then 1 else 0))
        ((if i = t.2.2 then 1 else 0), (if j = t.2.2 then 1 else 0)) := by
  obtain ⟨a, b, c⟩ := t
  simp only [indexedSum, contactTerms, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
    indexedTerm, indicator_prod, det]
  simp only [eq_comm]
  ring

private theorem indexed_scale (terms : List FormTerm) (w : ℤ) (i j : Fin 11) :
    indexedSum (terms.map fun (a, b, v) => (a, b, w * v)) i j = w * indexedSum terms i j := by
  induction terms with
  | nil => simp [indexedSum]
  | cons t terms ih =>
    obtain ⟨a, b, v⟩ := t
    simp only [indexedSum, List.map_cons, List.sum_cons, indexedTerm] at ih ⊢
    rw [ih, mul_add]
    by_cases h : a = i ∧ b = j <;> simp [h]

private theorem sum_weighted_entries (terms : List (Contact × ℤ)) (i j : Fin 11) :
    indexedSum (terms.flatMap fun (t, w) =>
      (contactTerms t).map fun (a, b, v) => (a, b, w * v)) i j =
      terms.foldl (fun acc (t, w) => acc + w * indexedSum (contactTerms t) i j) 0 := by
  have hsum : ∀ (ls : List (Contact × ℤ)),
      ((ls.map fun (t, w) => w * indexedSum (contactTerms t) i j).sum) =
      ls.foldl (fun acc (t, w) => acc + w * indexedSum (contactTerms t) i j) 0 := by
    intro ls
    have h (z : ℤ) :
        (ls.map fun (t, w) => w * indexedSum (contactTerms t) i j).foldl (· + ·) z =
        ls.foldl (fun acc (t, w) => acc + w * indexedSum (contactTerms t) i j) z := by
      rw [List.foldl_map]
    rw [← h, sum_equiv_fold, zero_add]
  rw [← hsum]
  induction terms with
  | nil => rfl
  | cons t terms ih =>
    obtain ⟨t, w⟩ := t
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    have he (l r : List FormTerm) : indexedSum (l ++ r) i j =
        indexedSum l i j + indexedSum r i j := by simp [indexedSum]
    rw [he, ih, indexed_scale]

private theorem weighted_coefficient (weights : List ℤ) (i j : Fin 11) :
    indexedSum (weightedTerms weights) i j = qcoefficient weights i j := by
  rw [weightedTerms, sum_weighted_entries, qcoefficient]
  congr 1
  funext acc t
  obtain ⟨⟨a, b, c⟩, w⟩ := t
  dsimp only
  rw [term_entry_contact]
  rfl

private theorem evaluateForm_contact (t : Contact) (x y : Fin 11 → ℝ) :
    evaluateForm (contactTerms t) x y = (goldbergOrientation t.1 t.2.1 t.2.2 : ℝ) *
      det (x t.1, y t.1) (x t.2.1, y t.2.1) (x t.2.2, y t.2.2) := by
  obtain ⟨a, b, c⟩ := t
  simp only [evaluateForm, contactTerms, List.map_cons, List.sum_cons, List.map_nil,
    List.sum_nil, Int.cast_neg, det]
  ring

private theorem evaluateForm_scale (terms : List FormTerm) (w : ℤ) (x y : Fin 11 → ℝ) :
    evaluateForm (terms.map fun (a, b, v) => (a, b, w * v)) x y =
      (w : ℝ) * evaluateForm terms x y := by
  induction terms with
  | nil => simp [evaluateForm]
  | cons t terms ih =>
    obtain ⟨a, b, v⟩ := t
    simp only [List.map_cons, evaluateForm, List.sum_cons, Int.cast_mul] at ih ⊢
    rw [ih]
    ring

noncomputable def weightedContactQuadratic (weights : List ℤ) (x y : Fin 11 → ℝ) : ℝ :=
  ((contacts.zip weights).map fun ((i, j, k), w) => (w : ℝ) *
    ((goldbergOrientation i j k : ℝ) * det (x i, y i) (x j, y j) (x k, y k))).sum

private theorem evaluateForm_weighted (weights : List ℤ) (x y : Fin 11 → ℝ) :
    evaluateForm (weightedTerms weights) x y = weightedContactQuadratic weights x y := by
  unfold weightedTerms weightedContactQuadratic
  induction (contacts.zip weights) with
  | nil => rfl
  | cons t tail ih =>
    obtain ⟨⟨a, b, c⟩, w⟩ := t
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    have he (l r : List FormTerm) : evaluateForm (l ++ r) x y =
        evaluateForm l x y + evaluateForm r x y := by simp [evaluateForm]
    rw [he, ih, evaluateForm_scale, evaluateForm_contact]

/-- The numerically checked matrix is the weighted quadratic form on real
horizontal and vertical displacements. -/
theorem ContactFacet.bilinear_identity {d : ContactFacet} (h : d.checkCoefficients = true)
    (x y : Fin 11 → ℝ) :
    bilinear d.matrix x y = weightedContactQuadratic d.weights x y := by
  rw [← evaluateForm_weighted, evaluateForm_eq_bilinear]
  congr 1
  funext i j
  rw [weighted_coefficient]
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i))
    j (List.mem_finRange j))).symm

theorem ContactFacet.weighted_remainder_bound {d : ContactFacet} {x y : Fin 11 → ℝ}
    (hc : d.checkCoefficients = true) (hr : d.checkRemainder = true) (hp : 0 < d.denominator)
    (hx : InFormBox d.xBounds x) (hy : InFormBox d.yBounds y) :
    weightedContactQuadratic d.weights x y / (d.denominator : ℝ) ≤ (1268 : ℝ) / 15 := by
  rw [← ContactFacet.bilinear_identity hc x y]
  exact ContactFacet.remainder_bound hr hp hx hy

#print axioms ContactFacet.bilinear_identity
#print axioms ContactFacet.weighted_remainder_bound

end Heilbronn
