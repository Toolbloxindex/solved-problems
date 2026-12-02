import OMAStatements.S_mo_445167

-- A nonzero multilinear form over the integers attains a divisor of every value.
lemma oma445_minimum_dvd {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℤ (V i)]
    (F : MultilinearMap ℤ V ℤ) (hn : ∃ x, F x ≠ 0) :
    ∃ x, F x ≠ 0 ∧ ∀ y, F x ∣ F y := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x, (F x).natAbs = n := by
    obtain ⟨x, hx⟩ := hn
    exact ⟨_, by omega, x, rfl⟩
  let m := Nat.find hex
  obtain ⟨hm, x, hx⟩ := Nat.find_spec hex
  have hmin (z : ∀ i, V i) (hz : F z ≠ 0) : m ≤ (F z).natAbs :=
    Nat.find_min' hex ⟨by omega, z, rfl⟩
  have fiber (z : ∀ i, V i) (hz : (F z).natAbs = m) (i : ι) (v : V i) :
      F z ∣ F (Function.update z i v) := by
    have hz0 : F z ≠ 0 := by omega
    let a := F (Function.update z i v)
    let w := Function.update z i (v + (-(a / F z)) • z i)
    have hw : F w = a % F z := by
      dsimp only [w]
      rw [F.map_update_add, F.map_update_smul, Function.update_eq_self]
      rw [zsmul_eq_mul, Int.cast_id]
      rw [Int.emod_def, mul_comm (F z)]
      ring
    rw [Int.dvd_iff_emod_eq_zero]
    change a % F z = 0
    by_contra h
    have hn' := hmin w (by rwa [hw])
    have h₀ := Int.emod_nonneg a hz0
    have h₁ := Int.emod_lt a hz0
    rw [hw] at hn'
    omega
  -- Move the minimizing tuple in one coordinate while keeping its value fixed.
  have aux (s : Finset ι) (z y : ∀ i, V i) (hz : (F z).natAbs = m)
      (hy : ∀ j ∉ s, y j = z j) : F z ∣ F y := by
    induction s using Finset.induction_on generalizing z y with
    | empty =>
      have : y = z := funext fun j => hy j (by simp)
      rw [this]
    | @insert i s hi ih =>
      obtain ⟨q, hq⟩ := fiber z hz i (y i)
      let u := y i + (1 - q) • z i
      let z' := Function.update z i u
      have hval : F z' = F z := by
        dsimp only [z', u]
        rw [F.map_update_add, F.map_update_smul, Function.update_eq_self, hq, zsmul_eq_mul, Int.cast_id]
        ring
      have hbase : F z ∣ F (Function.update y i (z i)) :=
        ih z _ hz (by
          intro j hj
          by_cases hji : j = i
          · subst j
            simp
          · rw [Function.update_of_ne hji]
            exact hy j (by simp [hji, hj]))
      have hnew : F z ∣ F (Function.update y i u) := by
        rw [← hval]
        apply ih z' _ (by rwa [hval])
        intro j hj
        by_cases hji : j = i
        · subst j
          simp [z']
        · dsimp only [z']
          rw [Function.update_of_ne hji, Function.update_of_ne hji]
          exact hy j (by simp [hji, hj])
      have hu : F (Function.update y i u) =
          F y + (1 - q) * F (Function.update y i (z i)) := by
        dsimp only [u]
        rw [F.map_update_add, F.map_update_smul, Function.update_eq_self, zsmul_eq_mul, Int.cast_id]
      have hsub := dvd_sub hnew (dvd_mul_of_dvd_right hbase (1 - q))
      rw [hu, add_sub_cancel_right] at hsub
      exact hsub
  exact ⟨x, by omega, fun y => aux Finset.univ x y hx (by simp)⟩

lemma oma445_span_dvd {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℤ (V i)]
    (F : MultilinearMap ℤ V ℤ) (G : ∀ i, Set (V i)) (k : ℤ)
    (h : ∀ v : ∀ i, V i, (∀ i, v i ∈ G i) → k ∣ F v)
    (v : ∀ i, V i) (hv : ∀ i, v i ∈ Submodule.span ℤ (G i)) :
    k ∣ F v := by
  classical
  have aux (s : Finset ι) (x : ∀ i, V i)
      (hx : ∀ j, x j ∈ Submodule.span ℤ (G j))
      (hs : ∀ j ∉ s, x j ∈ G j) : k ∣ F x := by
    induction s using Finset.induction_on generalizing x with
    | empty => exact h x (fun j => hs j (by simp))
    | @insert i s hi ih =>
      let L := F.toLinearMap x i
      have hL : Submodule.span ℤ (G i) ≤ Submodule.comap L (Ideal.span {k}) := by
        apply Submodule.span_le.mpr
        intro a ha
        change L a ∈ Ideal.span {k}
        apply Ideal.mem_span_singleton.mpr
        change k ∣ F (Function.update x i a)
        apply ih
        · intro j
          by_cases hji : j = i
          · subst j
            simpa using Submodule.subset_span ha
          · simpa [Function.update_of_ne hji] using hx j
        · intro j hj
          by_cases hji : j = i
          · subst j
            simpa using ha
          · rw [Function.update_of_ne hji]
            exact hs j (by simp [hji, hj])
      have hdiv := Ideal.mem_span_singleton.mp (hL (hx i))
      change k ∣ F (Function.update x i (x i)) at hdiv
      simpa only [Function.update_eq_self] using hdiv
  exact aux Finset.univ v hv (by simp)

open OMA.S_mo_445167

lemma oma445_criterion (d : ℕ) (g : Fin d → List (Fin d → ℤ)) :
    HasUnimodularColumns d g ↔
      ∀ k : ℕ, 2 ≤ k → ∃ A : Matrix (Fin d) (Fin d) ℤ,
        (∀ i, A i ∈ g i) ∧ ¬ (k : ℤ) ∣ A.det := by
  classical
  let G (i : Fin d) : Submodule ℤ (Fin d → ℤ) := Submodule.span ℤ {v | v ∈ g i}
  let D : MultilinearMap ℤ (fun _ : Fin d => Fin d → ℤ) ℤ :=
    Matrix.detRowAlternating.toMultilinearMap
  have hD (A : Matrix (Fin d) (Fin d) ℤ) : D A = A.det := rfl
  constructor
  · intro ⟨M, hM, hdet⟩ k hk
    by_contra hn
    push Not at hn
    have hspan := oma445_span_dvd D (fun i => {v | v ∈ g i}) (k : ℤ)
      (fun A hA => hn (Matrix.of A) hA) M.transpose hM
    rw [hD, Matrix.det_transpose] at hspan
    have hunit : IsUnit ((k : ℤ)) := isUnit_of_dvd_unit hspan (Int.isUnit_iff.mpr hdet)
    rcases Int.isUnit_iff.mp hunit with h | h <;> omega
  · intro h
    let F : MultilinearMap ℤ (fun i => G i) ℤ :=
      D.compLinearMap (fun i => (G i).subtype)
    have hF (v : ∀ i, G i) : F v = (Matrix.of fun i => (v i).val).det := rfl
    have hn : ∃ v, F v ≠ 0 := by
      obtain ⟨A, hA, hd⟩ := h 2 (by decide)
      let v (i : Fin d) : G i := ⟨A i, Submodule.subset_span (hA i)⟩
      exact ⟨v, fun hv => hd (by change (2 : ℤ) ∣ F v; rw [hv]; exact dvd_zero _)⟩
    obtain ⟨v, hv, hdiv⟩ := oma445_minimum_dvd F hn
    have hsmall : (F v).natAbs < 2 := by
      by_contra! hlarge
      obtain ⟨A, hA, hd⟩ := h (F v).natAbs hlarge
      let w (i : Fin d) : G i := ⟨A i, Submodule.subset_span (hA i)⟩
      apply hd
      change ((F v).natAbs : ℤ) ∣ F w
      exact Int.natCast_dvd.mpr (Int.natAbs_dvd_natAbs.mpr (hdiv w))
    refine ⟨(Matrix.of fun i => (v i).val).transpose, fun i => (v i).property, ?_⟩
    rw [Matrix.det_transpose, ← hF]
    omega

def oma445_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn (fun j => A i j)

-- Each term stores its accumulated weight and the rows of its remaining minor.
abbrev Oma445Term := ℤ × List (List ℤ)

def oma445_expand (t : Oma445Term) : List Oma445Term :=
  (List.range t.2.length).map fun j =>
    (t.1 * ((-1 : ℤ) ^ j * (t.2.getD 0 []).getD j 0),
      t.2.tail.map (fun row => row.eraseIdx j))

def oma445_terms : ℕ → List Oma445Term → List Oma445Term
  | 0, l => l
  | n + 1, l => (oma445_terms n l).flatMap oma445_expand

def oma445_detAux (n : ℕ) (l : List Oma445Term) : ℤ :=
  ((oma445_terms n l).map Prod.fst).sum

def oma445_det (l : List (List ℤ)) : ℤ :=
  oma445_detAux l.length [(1, l)]

lemma oma445_terms_step (n : ℕ) (l : List Oma445Term) :
    oma445_terms (n + 1) l = oma445_terms n (l.flatMap oma445_expand) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (oma445_terms (n + 1) l).flatMap oma445_expand =
      (oma445_terms n (l.flatMap oma445_expand)).flatMap oma445_expand
    rw [ih]

lemma oma445_terms_append (n : ℕ) (l r : List Oma445Term) :
    oma445_terms n (l ++ r) = oma445_terms n l ++ oma445_terms n r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [oma445_terms, ih, List.flatMap_append]

lemma oma445_detAux_sum (n : ℕ) (l : List Oma445Term) :
    oma445_detAux n l = (l.map (fun t => oma445_detAux n [t])).sum := by
  induction l with
  | nil =>
    have h : oma445_terms n [] = [] := by
      induction n with
      | zero => rfl
      | succ n ih => simp [oma445_terms, ih]
    simp [oma445_detAux, h]
  | cons a l ih =>
    have h (x y : List Oma445Term) :
        oma445_detAux n (x ++ y) = oma445_detAux n x + oma445_detAux n y := by
      simp only [oma445_detAux, oma445_terms_append, List.map_append, List.sum_append]
    change oma445_detAux n ([a] ++ l) = _
    rw [h, ih]
    rfl

lemma oma445_get_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (a : α) :
    (List.ofFn f).getD i a = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]

lemma oma445_range (n : ℕ) : List.range n = List.ofFn (fun i : Fin n => i.val) := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp

lemma oma445_erase_ofFn {α : Type*} {n : ℕ} (f : Fin (n + 1) → α)
    (j : Fin (n + 1)) :
    (List.ofFn f).eraseIdx j = List.ofFn (fun i => f (j.succAbove i)) := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx, j.isLt]
  · intro i h₁ h₂
    have hi : i < n := by simpa using h₂
    by_cases h : i < j.val
    · rw [List.getElem_eraseIdx_of_lt h₁ h, List.getElem_ofFn, List.getElem_ofFn]
      rw [Fin.succAbove_of_castSucc_lt j ⟨i, hi⟩ (show (⟨i, hi⟩ : Fin n).castSucc < j from h)]
      rfl
    · rw [List.getElem_eraseIdx_of_ge h₁ (by omega), List.getElem_ofFn, List.getElem_ofFn]
      rw [Fin.succAbove_of_le_castSucc j ⟨i, hi⟩
        (show j ≤ (⟨i, hi⟩ : Fin n).castSucc from Nat.le_of_not_gt h)]
      rfl

lemma oma445_expand_rows {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (w : ℤ) :
    oma445_expand (w, oma445_rows A) =
      List.ofFn (fun j : Fin (n + 1) =>
        (w * ((-1 : ℤ) ^ j.val * A 0 j), oma445_rows (A.submatrix Fin.succ j.succAbove))) := by
  simp only [oma445_expand, oma445_rows, List.length_ofFn, oma445_range, List.map_ofFn]
  congr 1
  funext j
  simp only [Function.comp_apply]
  let rows (i : Fin (n + 1)) := List.ofFn (fun k => A i k)
  change (w * ((-1 : ℤ) ^ j.val * ((List.ofFn rows).getD 0 []).getD j 0),
    (List.ofFn rows).tail.map (fun row => row.eraseIdx j)) = _
  have h₀ : (List.ofFn rows).getD 0 [] = rows 0 := by
    rw [List.ofFn_succ]
    rfl
  have hentry : (rows 0).getD j 0 = A 0 j :=
    oma445_get_ofFn (fun k => A 0 k) j 0
  rw [h₀, hentry]
  congr 1
  rw [List.ofFn_succ, List.tail_cons, List.map_ofFn]
  congr 1
  funext i
  exact oma445_erase_ofFn (fun k => A i.succ k) j

lemma oma445_detAux_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (w : ℤ) :
    oma445_detAux n [(w, oma445_rows A)] = w * A.det := by
  induction n generalizing w with
  | zero => simp [oma445_detAux, oma445_terms, Matrix.det_fin_zero]
  | succ n ih =>
    change (((oma445_terms (n + 1) [(w, oma445_rows A)]).map Prod.fst).sum) = _
    rw [oma445_terms_step]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change oma445_detAux n (oma445_expand (w, oma445_rows A)) = _
    rw [oma445_detAux_sum, oma445_expand_rows, List.map_ofFn, List.sum_ofFn,
      Matrix.det_succ_row_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Function.comp_apply, ih]
    ring

lemma oma445_det_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    oma445_det (oma445_rows A) = A.det := by
  unfold oma445_det
  rw [show (oma445_rows A).length = n by simp [oma445_rows], oma445_detAux_rows, one_mul]

open OMA.S_mo_445167

def oma445_choices {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap (fun x => (oma445_choices xss).map (List.cons x))

lemma oma445_choices_ofFn {α : Type*} {n : ℕ} (g : Fin n → List α) (l : List α) :
    l ∈ oma445_choices (List.ofFn g) ↔
      ∃ v : Fin n → α, l = List.ofFn v ∧ ∀ i, v i ∈ g i := by
  induction n generalizing l with
  | zero =>
    simp only [List.ofFn_zero, oma445_choices, List.mem_singleton]
    constructor
    · intro h
      exact ⟨Fin.elim0, h, fun i => i.elim0⟩
    · rintro ⟨_, h, _⟩
      exact h
  | succ n ih =>
    rw [List.ofFn_succ, oma445_choices, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      obtain ⟨v, rfl, hv⟩ := (ih (fun i => g i.succ) r).mp hr
      refine ⟨Fin.cons x v, by simp [List.ofFn_succ], ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using hv j
    · rintro ⟨v, rfl, hv⟩
      refine ⟨v 0, hv 0, List.mem_map.mpr ⟨List.ofFn (fun j => v j.succ), ?_, ?_⟩⟩
      · exact (ih (fun i => g i.succ) _).mpr ⟨_, rfl, fun i => hv i.succ⟩
      · exact (List.ofFn_succ (f := v)).symm

lemma oma445_choices_encode {d : ℕ} (g : Fin d → List (Fin d → ℤ))
    (l : List (List ℤ)) :
    l ∈ oma445_choices (encodeGenerators g) ↔
      ∃ A : Matrix (Fin d) (Fin d) ℤ, l = oma445_rows A ∧ ∀ i, A i ∈ g i := by
  unfold encodeGenerators
  rw [oma445_choices_ofFn]
  constructor
  · rintro ⟨v, rfl, hv⟩
    have H (i : Fin d) : ∃ f ∈ g i, List.ofFn f = v i := List.mem_map.mp (hv i)
    choose f hf hfv using H
    exact ⟨Matrix.of f, congrArg List.ofFn (funext fun i => (hfv i).symm), hf⟩
  · rintro ⟨A, rfl, hA⟩
    exact ⟨fun i => List.ofFn (A i), rfl, fun i => List.mem_map.mpr ⟨A i, hA i, rfl⟩⟩

def oma445_absDets (l : List (List (List ℤ))) : List ℕ :=
  (oma445_choices l).map (fun A => (oma445_det A).natAbs)

lemma oma445_absDets_encode {d : ℕ} (g : Fin d → List (Fin d → ℤ)) (a : ℕ) :
    a ∈ oma445_absDets (encodeGenerators g) ↔
      ∃ A : Matrix (Fin d) (Fin d) ℤ, (∀ i, A i ∈ g i) ∧ A.det.natAbs = a := by
  unfold oma445_absDets
  rw [List.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨A, rfl, hA⟩ := (oma445_choices_encode g l).mp hl
    exact ⟨A, hA, by rw [oma445_det_rows]⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨oma445_rows A, (oma445_choices_encode g _).mpr ⟨A, rfl, hA⟩,
      by rw [oma445_det_rows]⟩

-- A divisor of any nonzero entry is bounded by the sum. The range always includes 2.
def oma445_test (l : List ℕ) : Bool :=
  (List.range (l.sum + 3)).all fun k =>
    decide (k < 2) || l.any (fun a => decide (a % k ≠ 0))

lemma oma445_test_spec (l : List ℕ) :
    oma445_test l = true ↔ ∀ k : ℕ, 2 ≤ k → ∃ a ∈ l, ¬ k ∣ a := by
  unfold oma445_test
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · intro h k hk
    by_cases hlt : k < l.sum + 3
    · have h' := h k (List.mem_range.mpr hlt)
      rcases h' with h' | ⟨a, ha, hma⟩
      · omega
      · exact ⟨a, ha, fun hd => hma (Nat.dvd_iff_mod_eq_zero.mp hd)⟩
    · obtain hn | ⟨a, ha, hma⟩ := h 2 (List.mem_range.mpr (by omega))
      · omega
      · have hpos : 0 < a := by
          by_contra! h
          have : a = 0 := by omega
          simp [this] at hma
        have hle := List.le_sum_of_mem ha
        exact ⟨a, ha, fun hd => by have := Nat.le_of_dvd hpos hd; omega⟩
  · intro h k _
    by_cases hlt : k < 2
    · exact Or.inl hlt
    · obtain ⟨a, ha, hd⟩ := h k (by omega)
      exact Or.inr ⟨a, ha, fun he => hd (Nat.dvd_iff_mod_eq_zero.mpr he)⟩

lemma oma445_algorithm_spec (d : ℕ) (g : Fin d → List (Fin d → ℤ)) :
    oma445_test (oma445_absDets (encodeGenerators g)) = true ↔ HasUnimodularColumns d g := by
  rw [oma445_test_spec, oma445_criterion]
  constructor
  · intro h k hk
    obtain ⟨a, ha, hd⟩ := h k hk
    obtain ⟨A, hA, rfl⟩ := (oma445_absDets_encode g a).mp ha
    exact ⟨A, hA, fun he => hd (Int.natCast_dvd.mp he)⟩
  · intro h k hk
    obtain ⟨A, hA, hd⟩ := h k hk
    exact ⟨A.det.natAbs, (oma445_absDets_encode g _).mpr ⟨A, hA, rfl⟩,
      fun he => hd (Int.natCast_dvd.mpr he)⟩

lemma oma445_encode_ofNat (n : ℕ) : Encodable.encode (n : ℤ) = 2 * n := by
  rfl

lemma oma445_encode_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  rfl

def oma445_signedParts (z : ℤ) : ℕ × ℕ :=
  let n := Encodable.encode z
  if n % 2 = 0 then (n / 2, 0) else (0, n / 2 + 1)

lemma oma445_signedParts_prim : Primrec oma445_signedParts := by
  let half : ℤ → ℕ := fun z => Encodable.encode z / 2
  have hh : Primrec half := Primrec.nat_div.comp Primrec.encode (Primrec.const 2)
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode
    (Primrec.const 2)) (Primrec.const 0)) (hh.pair (Primrec.const 0))
    ((Primrec.const 0).pair (Primrec.succ.comp hh))

lemma oma445_signedParts_ofNat (n : ℕ) : oma445_signedParts (n : ℤ) = (n, 0) := by
  have h₁ : 2 * n % 2 = 0 := by omega
  have h₂ : 2 * n / 2 = n := by omega
  simp [oma445_signedParts, oma445_encode_ofNat, h₁, h₂]

lemma oma445_signedParts_negSucc (n : ℕ) : oma445_signedParts (Int.negSucc n) = (0, n + 1) := by
  have h₁ : (2 * n + 1) % 2 = 1 := by omega
  have h₂ : (2 * n + 1) / 2 = n := by omega
  simp [oma445_signedParts, oma445_encode_negSucc, h₁, h₂]

lemma oma445_signedParts_val (z : ℤ) :
    ((oma445_signedParts z).1 : ℤ) - (oma445_signedParts z).2 = z := by
  cases z with
  | ofNat n => simp [oma445_signedParts_ofNat]
  | negSucc n =>
    rw [oma445_signedParts_negSucc, Int.negSucc_eq]
    simp

lemma oma445_natAbs_prim : Primrec Int.natAbs := by
  apply (Primrec.nat_add.comp (Primrec.fst.comp oma445_signedParts_prim)
    (Primrec.snd.comp oma445_signedParts_prim)).of_eq
  intro z
  cases z with
  | ofNat n => simp [oma445_signedParts_ofNat]
  | negSucc n => simp [oma445_signedParts_negSucc]

lemma oma445_encode_diff (p q : ℕ) :
    Encodable.encode ((p : ℤ) - (q : ℤ)) =
      if q ≤ p then 2 * (p - q) else 2 * (q - p) - 1 := by
  split_ifs with h
  · rw [← Int.natCast_sub h]
    exact oma445_encode_ofNat _
  · have he : (p : ℤ) - (q : ℤ) = Int.negSucc (q - p - 1) := by
      rw [Int.negSucc_eq]
      omega
    rw [he, oma445_encode_negSucc]
    omega

lemma oma445_diff_prim : Primrec₂ (fun p q : ℕ => (p : ℤ) - (q : ℤ)) := by
  apply Primrec₂.encode_iff.mp
  exact (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (Primrec.pred.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_sub.comp Primrec.snd Primrec.fst)))).of_eq
    (fun p : ℕ × ℕ => (oma445_encode_diff p.1 p.2).symm)

lemma oma445_intAdd_prim : Primrec₂ (fun a b : ℤ => a + b) := by
  have hp := Primrec.fst.comp oma445_signedParts_prim
  have hq := Primrec.snd.comp oma445_signedParts_prim
  apply (oma445_diff_prim.comp₂
    (Primrec.nat_add.comp₂ (hp.comp₂ Primrec₂.left) (hp.comp₂ Primrec₂.right))
    (Primrec.nat_add.comp₂ (hq.comp₂ Primrec₂.left) (hq.comp₂ Primrec₂.right))).of_eq
  intro a b
  push_cast
  linarith [oma445_signedParts_val a, oma445_signedParts_val b]

lemma oma445_intMul_prim : Primrec₂ (fun a b : ℤ => a * b) := by
  have hp := Primrec.fst.comp oma445_signedParts_prim
  have hq := Primrec.snd.comp oma445_signedParts_prim
  have hp₁ := hp.comp₂ (Primrec₂.left (β := ℤ))
  have hp₂ := hp.comp₂ (Primrec₂.right (α := ℤ))
  have hq₁ := hq.comp₂ (Primrec₂.left (β := ℤ))
  have hq₂ := hq.comp₂ (Primrec₂.right (α := ℤ))
  apply (oma445_diff_prim.comp₂
    (Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ hp₁ hp₂) (Primrec.nat_mul.comp₂ hq₁ hq₂))
    (Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ hp₁ hq₂) (Primrec.nat_mul.comp₂ hq₁ hp₂))).of_eq
  intro a b
  calc
    _ = (((oma445_signedParts a).1 : ℤ) - (oma445_signedParts a).2) *
          (((oma445_signedParts b).1 : ℤ) - (oma445_signedParts b).2) := by
      push_cast
      ring
    _ = a * b := by rw [oma445_signedParts_val, oma445_signedParts_val]

lemma oma445_sign_prim : Primrec (fun n : ℕ => (-1 : ℤ) ^ n) := by
  apply (Primrec.nat_rec₁ (1 : ℤ)
    (oma445_intMul_prim.comp₂ Primrec₂.right (Primrec₂.const (-1)))).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.rec (1 : ℤ) (fun _ x => x * -1) n * -1 = (-1 : ℤ) ^ (n + 1)
    rw [ih, pow_succ]

lemma oma445_erase_prim : Primrec₂ (fun (l : List ℤ) j => l.eraseIdx j) :=
  (Primrec.list_append.comp₂
    (Primrec.list_take.comp₂ Primrec₂.right Primrec₂.left)
    (Primrec.list_drop.comp₂ (Primrec.succ.comp₂ Primrec₂.right) Primrec₂.left)).of_eq
    (fun l j => (List.eraseIdx_eq_take_drop_succ l j).symm)

lemma oma445_expand_prim : Primrec oma445_expand := by
  have hlen : Primrec (fun t : Oma445Term => t.2.length) :=
    Primrec.list_length.comp Primrec.snd
  have hrow : Primrec (fun t : Oma445Term => t.2.getD 0 []) :=
    (Primrec.list_getD []).comp Primrec.snd (Primrec.const 0)
  have hentry : Primrec₂ (fun (t : Oma445Term) j => (t.2.getD 0 []).getD j 0) :=
    (Primrec.list_getD 0).comp₂ (hrow.comp₂ Primrec₂.left) Primrec₂.right
  have hweight : Primrec₂ (fun (t : Oma445Term) j =>
      t.1 * ((-1 : ℤ) ^ j * (t.2.getD 0 []).getD j 0)) :=
    oma445_intMul_prim.comp₂ (Primrec.fst.comp₂ Primrec₂.left)
      (oma445_intMul_prim.comp₂ (oma445_sign_prim.comp₂ Primrec₂.right) hentry)
  have hminor : Primrec₂ (fun (t : Oma445Term) (j : ℕ) =>
      t.2.tail.map (fun row => row.eraseIdx j)) := by
    exact Primrec.list_map (Primrec.list_tail.comp (Primrec.snd.comp Primrec.fst))
      (oma445_erase_prim.comp₂ Primrec₂.right (Primrec.snd.comp₂ Primrec₂.left))
  exact Primrec.list_map (Primrec.list_range.comp hlen) (Primrec₂.pair.comp₂ hweight hminor)

lemma oma445_terms_prim : Primrec₂ oma445_terms := by
  have hstep : Primrec (fun l : List Oma445Term => l.flatMap oma445_expand) :=
    Primrec.list_flatMap Primrec.id (oma445_expand_prim.comp₂ Primrec₂.right)
  have h : Primrec₂ (fun (l : List Oma445Term) (n : ℕ) =>
      Nat.rec (motive := fun _ => List Oma445Term) l
        (fun _ r => r.flatMap oma445_expand) n) :=
    Primrec.nat_rec Primrec.id (hstep.comp₂ (Primrec.snd.comp₂ Primrec₂.right))
  apply h.swap.of_eq
  intro n l
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Nat.rec (motive := fun _ => List Oma445Term) l
      (fun _ r => r.flatMap oma445_expand) n).flatMap oma445_expand =
      (oma445_terms n l).flatMap oma445_expand
    exact congrArg (List.flatMap oma445_expand) ih

lemma oma445_sum_prim : Primrec (List.sum : List ℤ → ℤ) := by
  apply (Primrec.list_foldr Primrec.id (Primrec.const (0 : ℤ))
    (oma445_intAdd_prim.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.snd.comp₂ Primrec₂.right))).of_eq
  intro l
  exact List.sum_eq_foldr.symm

lemma oma445_det_prim : Primrec oma445_det := by
  have hinit : Primrec (fun l : List (List ℤ) => ([(1, l)] : List Oma445Term)) :=
    Primrec.list_cons.comp ((Primrec.const 1).pair Primrec.id) (Primrec.const [])
  have hterms := oma445_terms_prim.comp Primrec.list_length hinit
  exact oma445_sum_prim.comp (Primrec.list_map hterms (Primrec.fst.comp₂ Primrec₂.right))

lemma oma445_choices_prim {α : Type*} [Primcodable α] :
    Primrec (oma445_choices : List (List α) → List (List α)) := by
  have hmap : Primrec₂ (fun (p : List α × List (List α) × List (List α)) (x : α) =>
      p.2.2.map (List.cons x)) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  have hstep : Primrec (fun p : List α × List (List α) × List (List α) =>
      p.1.flatMap (fun x => p.2.2.map (List.cons x))) :=
    Primrec.list_flatMap Primrec.fst hmap
  apply (Primrec.list_rec Primrec.id (Primrec.const ([[]] : List (List α)))
    (hstep.comp₂ Primrec₂.right)).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a.flatMap (fun x =>
      (l.recOn (motive := fun _ => List (List α)) [[]]
        (fun b _ r => b.flatMap (fun y => r.map (List.cons y)))).map (List.cons x)) =
      oma445_choices (a :: l)
    exact congrArg (fun r => a.flatMap (fun x => r.map (List.cons x))) ih

lemma oma445_absDets_prim : Primrec oma445_absDets :=
  Primrec.list_map oma445_choices_prim
    ((oma445_natAbs_prim.comp oma445_det_prim).comp₂ Primrec₂.right)

lemma oma445_any_prim {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {f : α → β → Bool} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec (fun a => (l a).any (f a)) := by
  apply (Primrec.list_foldr hl (Primrec.const false)
    (Primrec.or.comp₂ (hf.comp₂ Primrec₂.left (Primrec.fst.comp₂ Primrec₂.right))
      (Primrec.snd.comp₂ Primrec₂.right))).of_eq
  intro a
  induction l a with
  | nil => rfl
  | cons b r ih => simp only [List.foldr_cons, List.any_cons, ih]

lemma oma445_all_prim {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {f : α → β → Bool} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec (fun a => (l a).all (f a)) := by
  apply (Primrec.list_foldr hl (Primrec.const true)
    (Primrec.and.comp₂ (hf.comp₂ Primrec₂.left (Primrec.fst.comp₂ Primrec₂.right))
      (Primrec.snd.comp₂ Primrec₂.right))).of_eq
  intro a
  induction l a with
  | nil => rfl
  | cons b r ih => simp only [List.foldr_cons, List.all_cons, ih]

lemma oma445_test_prim : Primrec oma445_test := by
  have hsum : Primrec (List.sum : List ℕ → ℕ) := by
    apply (Primrec.list_foldr Primrec.id (Primrec.const (0 : ℕ))
      (Primrec.nat_add.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
        (Primrec.snd.comp₂ Primrec₂.right))).of_eq
    intro l
    exact List.sum_eq_foldr.symm
  have hlt : Primrec₂ (fun (_ : List ℕ) (k : ℕ) => decide (k < 2)) :=
    (Primrec.nat_lt.comp₂ Primrec₂.right (Primrec₂.const 2)).decide
  have hmod : Primrec₂ (fun k a : ℕ => decide (a % k ≠ 0)) :=
    (Primrec.eq.comp₂ Primrec.nat_mod.swap (Primrec₂.const 0)).not.decide
  have hany : Primrec₂ (fun (l : List ℕ) (k : ℕ) => l.any (fun a => decide (a % k ≠ 0))) :=
    oma445_any_prim Primrec.fst
      (hmod.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  exact oma445_all_prim (Primrec.list_range.comp (Primrec.nat_add.comp hsum (Primrec.const 3)))
    (Primrec.or.comp₂ hlt hany)

theorem OMA.solution : type_of% @OMA.S_mo_445167.main := by
  refine ⟨fun l => oma445_test (oma445_absDets l), ?_, oma445_algorithm_spec⟩
  exact (oma445_test_prim.comp oma445_absDets_prim).to_comp
